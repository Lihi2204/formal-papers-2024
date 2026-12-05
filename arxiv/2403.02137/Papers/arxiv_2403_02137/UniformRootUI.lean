module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.LocalConvergence
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform-Root Product Space and Degree Uniform Integrability

This module builds the canonical uniform-root product probability space `RootChoice` (`rootLaw`)
for `arXiv:2403.02137v1` (*Are giants in random digraphs `almost' local?* by Remco van der Hofstad
and Manish Pandey), defining the uniformly sampled root degrees `D_{o_n}^-` and `D_{o_n}^+` on
`Ω × RootChoice` and proving tail and integrability consequences of `UniformIntegrable`:

1. **Uniform-root product measure**: `RootChoice`, `rootLaw`, `rootChoiceProj`,
   `integral_rootChoiceProj`, and `uniformRootMeasure`.
2. **Random root degrees and measurability**: `randInDeg`, `randOutDeg`, `measurable_inDegreeSpace`,
   `measurable_outDegreeSpace`, `measurable_randInDeg`, and `measurable_randOutDeg`.
3. **Uniform-integrability tail and limit-integrability bounds**:
   `exists_inDeg_tail_integral_le`, `exists_outDeg_tail_integral_le`,
   `exists_sumDeg_tail_integral_le`, `sumDeg_tail_integral_tendsto`,
   `exists_inDeg_tail_prob_le`, `exists_outDeg_tail_prob_le`, `exists_sumDeg_tail_prob_le`,
   `integrable_inDegreeSpace_of_uniformIntegrable`, and
   `integrable_outDegreeSpace_of_uniformIntegrable`.

## Main declarations

- `Papers.«arxiv-2403.02137».RootChoice`, `Papers.«arxiv-2403.02137».rootLaw`,
  `Papers.«arxiv-2403.02137».rootChoiceProj`, `Papers.«arxiv-2403.02137».uniformRootMeasure`
- `Papers.«arxiv-2403.02137».randInDeg`, `Papers.«arxiv-2403.02137».randOutDeg`
- `Papers.«arxiv-2403.02137».exists_sumDeg_tail_prob_le`,
  `Papers.«arxiv-2403.02137».integrable_inDegreeSpace_of_uniformIntegrable`,
  `Papers.«arxiv-2403.02137».integrable_outDegreeSpace_of_uniformIntegrable`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `thm: given degree vertices in giant` (lines 375-378, 768-783): uniform integrability of
    `D_{o_n}^-` and `D_{o_n}^+`, tail bounds, and limit integrability.
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section UniformRootUI

/-- Canonical product space `Π n, Fin (max n 1)` of independent uniform root choices. -/
abbrev RootChoice : Type := ∀ n : ℕ, Fin (max n 1)

/-- Canonical product probability measure on `RootChoice` with uniform marginals. -/
noncomputable def rootLaw : Measure RootChoice :=
  Measure.infinitePi (fun n ↦ @uniformFinMeasure (max n 1) ⟨by omega⟩)

lemma rootLaw_def :
    rootLaw = Measure.infinitePi (fun n ↦ @uniformFinMeasure (max n 1) ⟨by omega⟩) := by rfl

instance instIsProbabilityMeasureRootLaw : IsProbabilityMeasure rootLaw := by
  rw [rootLaw_def]; infer_instance

/-- Coordinate projection `RootChoice → Fin n` for `n ≠ 0`. -/
def rootChoiceProj (n : ℕ) [NeZero n] (r : RootChoice) : Fin n :=
  ⟨(r n).1, by have h := (r n).isLt; have hne : n ≠ 0 := NeZero.ne n; omega⟩

theorem measurable_rootChoiceProj (n : ℕ) [NeZero n] : Measurable (rootChoiceProj n) := by
  have hne : n ≠ 0 := NeZero.ne n
  change Measurable ((fun x : Fin (max n 1) ↦ (⟨x.1, by have h := x.isLt; omega⟩ : Fin n)) ∘
    fun r : RootChoice ↦ r n)
  exact Measurable.of_discrete.comp (measurable_pi_apply n)

theorem integral_rootChoiceProj {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∫ r, f (rootChoiceProj n r) ∂rootLaw = (n : ℝ)⁻¹ * ∑ v : Fin n, f v := by
  have hmax : max n 1 = n := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne n))
  let e : Fin (max n 1) ≃ Fin n := finCongr hmax
  have hcomp : (fun r : RootChoice ↦ f (rootChoiceProj n r)) = fun r ↦ (f ∘ e) (r n) := by
    ext r; simp only [e, rootChoiceProj, Function.comp_apply, finCongr_apply]; rfl
  have hmap : rootLaw.map (fun r : RootChoice ↦ r n) = @uniformFinMeasure (max n 1) ⟨by omega⟩ :=
    rootLaw_def ▸ Measure.infinitePi_map_eval (fun m ↦ @uniformFinMeasure (max m 1) ⟨by omega⟩) n
  rw [hcomp, ← integral_map (measurable_pi_apply n).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, hmap,
    @integral_uniformFinMeasure (max n 1) ⟨by omega⟩ (f ∘ e)]
  simp only [hmax]; congr 1; exact Fintype.sum_equiv e _ f fun _ ↦ rfl

section RootDegDefs
variable {Ω : Type*}

/-- Canonical product measure `P.prod rootLaw` on `Ω × RootChoice`. -/
noncomputable def uniformRootMeasure [MeasurableSpace Ω] (P : Measure Ω) :
    Measure (Ω × RootChoice) := P.prod rootLaw

lemma uniformRootMeasure_def [MeasurableSpace Ω] (P : Measure Ω) :
    uniformRootMeasure P = P.prod rootLaw := by rfl

instance instIsProbabilityMeasureUniformRootMeasure [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (uniformRootMeasure P) := by
  rw [uniformRootMeasure_def]; infer_instance

/-- Random root in-degree `D_{o_n}^-` on `Ω × RootChoice` (`0` when `n = 0`). -/
noncomputable def randInDeg (G : (n : ℕ) → Ω → Digraph (Fin n)) : ℕ → Ω × RootChoice → ℝ
  | 0, _ => 0
  | n + 1, p => ((G (n + 1) p.1).inDegree (rootChoiceProj (n + 1) p.2) : ℝ)

/-- Random root out-degree `D_{o_n}^+` on `Ω × RootChoice` (`0` when `n = 0`). -/
noncomputable def randOutDeg (G : (n : ℕ) → Ω → Digraph (Fin n)) : ℕ → Ω × RootChoice → ℝ
  | 0, _ => 0
  | n + 1, p => ((G (n + 1) p.1).outDegree (rootChoiceProj (n + 1) p.2) : ℝ)

@[simp] theorem randInDeg_zero (G : (n : ℕ) → Ω → Digraph (Fin n)) (p : Ω × RootChoice) :
    randInDeg G 0 p = 0 := by rfl

@[simp] theorem randOutDeg_zero (G : (n : ℕ) → Ω → Digraph (Fin n)) (p : Ω × RootChoice) :
    randOutDeg G 0 p = 0 := by rfl

@[simp] theorem randInDeg_apply_of_ne_zero (G : (n : ℕ) → Ω → Digraph (Fin n))
    {n : ℕ} [NeZero n] (p : Ω × RootChoice) :
    randInDeg G n p = ((G n p.1).inDegree (rootChoiceProj n p.2) : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩; rfl

@[simp] theorem randOutDeg_apply_of_ne_zero (G : (n : ℕ) → Ω → Digraph (Fin n))
    {n : ℕ} [NeZero n] (p : Ω × RootChoice) :
    randOutDeg G n p = ((G n p.1).outDegree (rootChoiceProj n p.2) : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩; rfl

theorem randInDeg_nonneg (G : (n : ℕ) → Ω → Digraph (Fin n)) (n : ℕ) (p : Ω × RootChoice) :
    0 ≤ randInDeg G n p := by cases n <;> simp [randInDeg]

theorem randOutDeg_nonneg (G : (n : ℕ) → Ω → Digraph (Fin n)) (n : ℕ) (p : Ω × RootChoice) :
    0 ≤ randOutDeg G n p := by cases n <;> simp [randOutDeg]
end RootDegDefs

theorem continuous_natSpace_of_ballClass {r : ℕ} (hr : 1 ≤ r) (f : RootedDigraphSpace → ℕ)
    (hf : ∀ x y, ballClass r hr x = ballClass r hr y → f x = f y) :
    Continuous (fun x ↦ (f x : ℝ)) :=
  localConstContinuous hr _ fun x y hxy ↦ by simp [hf x y hxy]

theorem integrable_min_natSpace {r : ℕ} (hr : 1 ≤ r) (μ : Measure RootedDigraphSpace)
    [IsFiniteMeasure μ] (f : RootedDigraphSpace → ℕ)
    (hf : ∀ x y, ballClass r hr x = ballClass r hr y → f x = f y) (M : ℕ) :
    Integrable (fun x ↦ ((min (f x) M : ℕ) : ℝ)) μ :=
  Integrable.of_bound (continuous_natSpace_of_ballClass hr (fun x ↦ min (f x) M)
    (fun _ _ h ↦ by simp [hf _ _ h])).measurable.aestronglyMeasurable M (Eventually.of_forall
      fun _ ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_right _ M)

theorem measurable_natSpace_of_ballClass {r : ℕ} (hr : 1 ≤ r) (d : RootedDigraphSpace → ℕ)
    (hd : ∀ x y, ballClass r hr x = ballClass r hr y → d x = d y) :
    Measurable (fun x : RootedDigraphSpace ↦ (d x : ℝ)) :=
  measurable_of_tendsto_metrizable (f := fun M x ↦ ((min (d x) M : ℕ) : ℝ))
    (fun M ↦ (continuous_natSpace_of_ballClass hr (fun x ↦ min (d x) M)
      fun x y hxy ↦ by simp [hd x y hxy]).measurable)
    (tendsto_pi_nhds.mpr fun x ↦ tendsto_atTop_of_eventually_const (i₀ := d x)
      fun M hM ↦ by simp [Nat.min_eq_left hM])

theorem measurable_inDegreeSpace :
    Measurable (fun x : RootedDigraphSpace ↦ (inDegreeSpace x : ℝ)) :=
  measurable_natSpace_of_ballClass (r := 2) (by omega) inDegreeSpace
    fun _ _ h ↦ inDegreeSpace_eq_of_ballClass_eq le_rfl h

theorem measurable_outDegreeSpace :
    Measurable (fun x : RootedDigraphSpace ↦ (outDegreeSpace x : ℝ)) :=
  measurable_natSpace_of_ballClass (r := 2) (by omega) outDegreeSpace
    fun _ _ h ↦ outDegreeSpace_eq_of_ballClass_eq le_rfl h

private lemma dig_inDeg_le {n : ℕ} (D : Digraph (Fin n)) (v : Fin n) :
    (D.inDegree v : ℝ) ≤ n := by
  classical
  exact_mod_cast (by rw [Digraph.inDegree_eq_card_filter]; exact Finset.card_filter_le _ _ :
    D.inDegree v ≤ Fintype.card (Fin n)).trans_eq (Fintype.card_fin n)

private lemma dig_outDeg_le {n : ℕ} (D : Digraph (Fin n)) (v : Fin n) :
    (D.outDegree v : ℝ) ≤ n := by
  classical
  exact_mod_cast (by rw [Digraph.outDegree_eq_card_filter]; exact Finset.card_filter_le _ _ :
    D.outDegree v ≤ Fintype.card (Fin n)).trans_eq (Fintype.card_fin n)

private lemma integral_eq_eLpNorm_one_toReal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : Integrable f ν) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂ν = (eLpNorm f 1 ν).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable]
  congr 1; exact lintegral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 x)])

section RootMeasUI
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_rootProj_fun {n : ℕ} [NeZero n] {G : Ω → Digraph (Fin n)}
    (hG : IsRandomDigraph G) (f : Digraph (Fin n) → Fin n → ℝ) :
    Measurable (fun p : Ω × RootChoice ↦ f (G p.1) (rootChoiceProj n p.2)) := by
  classical
  rw [show (fun p : Ω × RootChoice ↦ f (G p.1) (rootChoiceProj n p.2)) =
      fun p ↦ ∑ v : Fin n, if rootChoiceProj n p.2 = v then f (G p.1) v else 0 by ext p; simp]
  exact Finset.measurable_sum Finset.univ fun v _ ↦ Measurable.ite
    (((measurable_rootChoiceProj n).comp measurable_snd) (measurableSet_singleton v))
    ((measurable_of_isRandomDigraph hG fun D ↦ f D v).comp measurable_fst) measurable_const

theorem measurable_randInDeg {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) : ∀ n, Measurable (randInDeg G n)
  | 0 => measurable_const
  | m + 1 => measurable_rootProj_fun (hGm (m + 1)) fun D v ↦ (D.inDegree v : ℝ)

theorem measurable_randOutDeg {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) : ∀ n, Measurable (randOutDeg G n)
  | 0 => measurable_const
  | m + 1 => measurable_rootProj_fun (hGm (m + 1)) fun D v ↦ (D.outDegree v : ℝ)

private lemma integrable_avg_of_bound {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {G : Ω → Digraph (Fin n)} (hG : IsRandomDigraph G) (f : Digraph (Fin n) → Fin n → ℝ)
    (hf0 : ∀ D v, 0 ≤ f D v) {C : ℝ} (hC0 : 0 ≤ C) (hfC : ∀ D v, f D v ≤ C) :
    Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, f (G ω) v) P := by
  refine Integrable.of_bound (measurable_of_isRandomDigraph hG fun D ↦ (n : ℝ)⁻¹ *
    ∑ v : Fin n, f D v).aestronglyMeasurable C (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun v _ ↦ hf0 _ v))]
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [hC0]
  have hsum : ∑ v : Fin n, f (G ω) v ≤ (n : ℝ) * C :=
    (Finset.sum_le_sum fun v _ ↦ hfC _ v).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
    (by field_simp [Nat.cast_ne_zero.mpr hn.ne'])

section TailAndIntegrable
variable {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}

private lemma exists_randDeg_tail_integral_le (hGm : ∀ n, IsRandomDigraph (G n))
    (dFin : ∀ n, Digraph (Fin n) → Fin n → ℕ)
    (hd_le : ∀ n (D : Digraph (Fin n)) (v : Fin n), (dFin n D v : ℝ) ≤ n)
    {X : ℕ → Ω × RootChoice → ℝ} (hUI : UniformIntegrable X 1 (P.prod rootLaw))
    (hX0 : ∀ n p, 0 ≤ X n p) (hXm : ∀ n, Measurable (X n))
    (hX_eq : ∀ n [NeZero n] (p : Ω × RootChoice),
      X n p = (dFin n (G n p.1) (rootChoiceProj n p.2) : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, ∫ ω, ((n : ℝ)⁻¹ * ∑ v : Fin n,
      if (N : ℝ) < (dFin n (G n ω) v : ℝ) then (dFin n (G n ω) v : ℝ) else 0) ∂P ≤ ε := by
  obtain ⟨C, hC⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε)
  refine ⟨Nat.ceil (C : ℝ), fun N hN n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [hε.le]
  have : NeZero n := ⟨hn.ne'⟩
  let sC : Set (Ω × RootChoice) := {p | C ≤ ‖X n p‖₊}
  have hsub : {p : Ω × RootChoice | (N : ℝ) < X n p} ⊆ sC := fun p hp ↦ by
    simp only [sC, Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (hX0 n p)] at hp ⊢
    exact ((Nat.le_ceil (C : ℝ)).trans (by exact_mod_cast hN)).trans hp.le
  have hIntX : Integrable (X n) (P.prod rootLaw) := memLp_one_iff_integrable.mp (hUI.memLp n)
  have hIntC : Integrable (sC.indicator (X n)) (P.prod rootLaw) :=
    hIntX.indicator (measurableSet_le measurable_const (hXm n).nnNorm)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC n)
  rw [ENNReal.toReal_ofReal hε.le,
    ← integral_eq_eLpNorm_one_toReal hIntC (Set.indicator_nonneg fun p _ ↦ hX0 n p)] at htoReal
  let f : Digraph (Fin n) → Fin n → ℝ :=
    fun D v ↦ if (N : ℝ) < (dFin n D v : ℝ) then (dFin n D v : ℝ) else 0
  have hint : Integrable (fun p : Ω × RootChoice ↦ f (G n p.1) (rootChoiceProj n p.2))
      (P.prod rootLaw) := Integrable.of_bound
    (measurable_rootProj_fun (hGm n) f).aestronglyMeasurable n (Eventually.of_forall fun p ↦ by
      dsimp only [f]; split_ifs
      · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hd_le n _ _
      · simp)
  rw [← show ∫ p : Ω × RootChoice, f (G n p.1) (rootChoiceProj n p.2) ∂(P.prod rootLaw) =
      ∫ ω, (n : ℝ)⁻¹ * ∑ v : Fin n, f (G n ω) v ∂P by
    rw [MeasureTheory.integral_prod _ hint]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; exact integral_rootChoiceProj (n := n) _),
    show (fun p : Ω × RootChoice ↦ f (G n p.1) (rootChoiceProj n p.2)) =
      {p : Ω × RootChoice | (N : ℝ) < X n p}.indicator (X n) by
        ext p; simp [f, Set.indicator_apply, hX_eq n p]]
  exact (integral_mono (hIntX.indicator (measurableSet_lt measurable_const (hXm n))) hIntC
    (fun p ↦ Set.indicator_le_indicator_of_subset hsub (fun _ ↦ hX0 n _) p)).trans htoReal

theorem exists_inDeg_tail_integral_le (hGm : ∀ n, IsRandomDigraph (G n))
    (hUI : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, ∫ ω, ((n : ℝ)⁻¹ * ∑ v : Fin n,
      if (N : ℝ) < ((G n ω).inDegree v : ℝ) then ((G n ω).inDegree v : ℝ) else 0) ∂P ≤ ε :=
  exists_randDeg_tail_integral_le hGm (fun _ D v ↦ D.inDegree v) (fun _ ↦ dig_inDeg_le)
    hUI (randInDeg_nonneg G) (measurable_randInDeg hGm)
    (fun _ _ p ↦ randInDeg_apply_of_ne_zero G p) ε hε

theorem exists_outDeg_tail_integral_le (hGm : ∀ n, IsRandomDigraph (G n))
    (hUI : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, ∫ ω, ((n : ℝ)⁻¹ * ∑ v : Fin n,
      if (N : ℝ) < ((G n ω).outDegree v : ℝ) then ((G n ω).outDegree v : ℝ) else 0) ∂P ≤ ε :=
  exists_randDeg_tail_integral_le hGm (fun _ D v ↦ D.outDegree v) (fun _ ↦ dig_outDeg_le)
    hUI (randOutDeg_nonneg G) (measurable_randOutDeg hGm)
    (fun _ _ p ↦ randOutDeg_apply_of_ne_zero G p) ε hε

theorem exists_sumDeg_tail_integral_le (hGm : ∀ n, IsRandomDigraph (G n))
    (hUI_in : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw))
    (hUI_out : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, ∫ ω, ((n : ℝ)⁻¹ * ∑ v : Fin n,
      if (N : ℝ) < ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) then
        ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) else 0) ∂P ≤ ε := by
  obtain ⟨N₁, hN₁⟩ := exists_inDeg_tail_integral_le hGm hUI_in (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_outDeg_tail_integral_le hGm hUI_out (ε / 4) (by positivity)
  refine ⟨2 * max N₁ N₂, fun N hN n ↦ ?_⟩
  let fS : Digraph (Fin n) → Fin n → ℝ := fun D v ↦
    if (N : ℝ) < (D.inDegree v : ℝ) + (D.outDegree v : ℝ) then
      (D.inDegree v : ℝ) + (D.outDegree v : ℝ) else 0
  let fI : Digraph (Fin n) → Fin n → ℝ := fun D v ↦
    if ((N / 2 : ℕ) : ℝ) < (D.inDegree v : ℝ) then (D.inDegree v : ℝ) else 0
  let fO : Digraph (Fin n) → Fin n → ℝ := fun D v ↦
    if ((N / 2 : ℕ) : ℝ) < (D.outDegree v : ℝ) then (D.outDegree v : ℝ) else 0
  have hIntS := integrable_avg_of_bound (P := P) (hGm n) fS
    (fun _ _ ↦ by dsimp only [fS]; split_ifs <;> positivity) (by positivity : (0 : ℝ) ≤ 2 * n)
    fun D v ↦ by dsimp only [fS]; split_ifs <;> linarith [dig_inDeg_le D v, dig_outDeg_le D v]
  have hIntI := integrable_avg_of_bound (P := P) (hGm n) fI
    (fun _ _ ↦ by dsimp only [fI]; split_ifs <;> positivity) (Nat.cast_nonneg n)
    fun D v ↦ by dsimp only [fI]; split_ifs <;> linarith [dig_inDeg_le D v]
  have hIntO := integrable_avg_of_bound (P := P) (hGm n) fO
    (fun _ _ ↦ by dsimp only [fO]; split_ifs <;> positivity) (Nat.cast_nonneg n)
    fun D v ↦ by dsimp only [fO]; split_ifs <;> linarith [dig_outDeg_le D v]
  have hhalf : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
  have hpt : ∀ ω, ((n : ℝ)⁻¹ * ∑ v, fS (G n ω) v) ≤
      2 * ((n : ℝ)⁻¹ * ∑ v, fI (G n ω) v) + 2 * ((n : ℝ)⁻¹ * ∑ v, fO (G n ω) v) := fun ω ↦ by
    have hsum : ∑ v : Fin n, fS (G n ω) v ≤
        2 * ∑ v : Fin n, fI (G n ω) v + 2 * ∑ v : Fin n, fO (G n ω) v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_; dsimp only [fS, fI, fO]; split_ifs
      all_goals linarith [hhalf, (Nat.cast_nonneg ((G n ω).inDegree v) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg ((G n ω).outDegree v) : (0 : ℝ) ≤ _)]
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n)); linarith
  exact ((integral_mono hIntS ((hIntI.const_mul 2).add (hIntO.const_mul 2)) hpt).trans_eq
    ((integral_add (hIntI.const_mul 2) (hIntO.const_mul 2)).trans
      (by rw [integral_const_mul 2, integral_const_mul 2]))).trans
    (by linarith [hN₁ (N / 2) (by omega) n, hN₂ (N / 2) (by omega) n])

theorem sumDeg_tail_integral_tendsto (hGm : ∀ n, IsRandomDigraph (G n))
    (hUI_in : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw))
    (hUI_out : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw)) :
    Tendsto (fun N : ℕ ↦ limsup (fun n : ℕ ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ v : Fin n,
      if (N : ℝ) < ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) then
        ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) else 0) ∂P) atTop) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_sumDeg_tail_integral_le hGm hUI_in hUI_out (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ v : Fin n,
    if (N : ℝ) < ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) then
      ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) else 0) ∂P
  have hnn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ integral_nonneg fun ω ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u :=
    ⟨0, fun _ ha ↦ by obtain ⟨n, hn⟩ := (eventually_map.mp ha).exists; exact (hnn n).trans hn⟩
  have hlim_nn := le_limsup_of_frequently_le (Frequently.of_forall hnn : ∃ᶠ n in atTop, 0 ≤ u n)
    (Filter.isBoundedUnder_of ⟨ε / 2, hN₀ N hN⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlim_nn]
  exact (limsup_le_of_le hcob (Eventually.of_forall (hN₀ N hN))).trans_lt (half_lt_self hε)

private lemma exists_randDeg_tail_prob_le (hGm : ∀ n, IsRandomDigraph (G n))
    (f : ∀ n, Digraph (Fin n) → Fin n → ℕ → ℝ) (hf0 : ∀ n D v N, 0 ≤ f n D v N)
    (C : ℕ → ℝ) (hC0 : ∀ n, 0 ≤ C n) (hfC : ∀ n D v N, f n D v N ≤ C n)
    (hint : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ,
      ∫ ω, ((n : ℝ)⁻¹ * ∑ v : Fin n, f n (G n ω) v N) ∂P ≤ ε)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ,
      P.real {ω | δ ≤ (n : ℝ)⁻¹ * ∑ v : Fin n, f n (G n ω) v N} ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := hint (δ * ε) (mul_pos hδ hε)
  refine ⟨N₀, fun N hN n ↦ (mul_le_mul_iff_right₀ hδ).mp
    ((markov_prob_ge_le (Eventually.of_forall fun ω ↦ mul_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun v _ ↦ hf0 n _ v N))
      (integrable_avg_of_bound (P := P) (hGm n) (fun D v ↦ f n D v N)
        (fun D v ↦ hf0 n D v N) (hC0 n) (fun D v ↦ hfC n D v N)) hδ.le).trans (hN₀ N hN n))⟩

theorem exists_inDeg_tail_prob_le (hGm : ∀ n, IsRandomDigraph (G n))
    (hUI : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw))
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ,
      P.real {ω | δ ≤ (n : ℝ)⁻¹ * ∑ v : Fin n,
        if (N : ℝ) < ((G n ω).inDegree v : ℝ) then ((G n ω).inDegree v : ℝ) else 0} ≤ ε :=
  exists_randDeg_tail_prob_le hGm
    (fun _ D v N ↦ if (N : ℝ) < (D.inDegree v : ℝ) then (D.inDegree v : ℝ) else 0)
    (fun _ _ _ _ ↦ by split_ifs <;> positivity) (fun n ↦ (n : ℝ)) Nat.cast_nonneg
    (fun _ D v _ ↦ by split_ifs <;> linarith [dig_inDeg_le D v])
    (exists_inDeg_tail_integral_le hGm hUI) δ ε hδ hε

theorem exists_outDeg_tail_prob_le (hGm : ∀ n, IsRandomDigraph (G n))
    (hUI : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw))
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ,
      P.real {ω | δ ≤ (n : ℝ)⁻¹ * ∑ v : Fin n,
        if (N : ℝ) < ((G n ω).outDegree v : ℝ) then ((G n ω).outDegree v : ℝ) else 0} ≤ ε :=
  exists_randDeg_tail_prob_le hGm
    (fun _ D v N ↦ if (N : ℝ) < (D.outDegree v : ℝ) then (D.outDegree v : ℝ) else 0)
    (fun _ _ _ _ ↦ by split_ifs <;> positivity) (fun n ↦ (n : ℝ)) Nat.cast_nonneg
    (fun _ D v _ ↦ by split_ifs <;> linarith [dig_outDeg_le D v])
    (exists_outDeg_tail_integral_le hGm hUI) δ ε hδ hε

theorem exists_sumDeg_tail_prob_le (hGm : ∀ n, IsRandomDigraph (G n))
    (hUI_in : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw))
    (hUI_out : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw))
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ,
      P.real {ω | δ ≤ (n : ℝ)⁻¹ * ∑ v : Fin n,
        if (N : ℝ) < ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) then
          ((G n ω).inDegree v : ℝ) + ((G n ω).outDegree v : ℝ) else 0} ≤ ε :=
  exists_randDeg_tail_prob_le hGm
    (fun _ D v N ↦ if (N : ℝ) < (D.inDegree v : ℝ) + (D.outDegree v : ℝ) then
      (D.inDegree v : ℝ) + (D.outDegree v : ℝ) else 0)
    (fun _ _ _ _ ↦ by split_ifs <;> positivity) (fun n ↦ (2 * n : ℝ)) (fun _ ↦ by positivity)
    (fun _ D v _ ↦ by split_ifs <;> linarith [dig_inDeg_le D v, dig_outDeg_le D v])
    (exists_sumDeg_tail_integral_le hGm hUI_in hUI_out) δ ε hδ hε

private lemma integrable_natSpace_of_uniformIntegrable (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    {dSpace : RootedDigraphSpace → ℕ}
    (hd_inv : ∀ x y, ballClass 2 (by omega) x = ballClass 2 (by omega) y → dSpace x = dSpace y)
    (hd_meas : Measurable (fun x ↦ (dSpace x : ℝ))) {dFin : ∀ n, Digraph (Fin n) → Fin n → ℕ}
    (hd_fin : ∀ n (D : Digraph (Fin n)) (v : Fin n),
      dSpace (finToRootedDigraphSpace D v) = dFin n D v)
    {X : ℕ → Ω × RootChoice → ℝ} (hX_UI : UniformIntegrable X 1 (P.prod rootLaw))
    (hX_eq : ∀ n [NeZero n] (p : Ω × RootChoice),
      X n p = (dFin n (G n p.1) (rootChoiceProj n p.2) : ℝ)) :
    Integrable (fun x ↦ (dSpace x : ℝ)) (μ : Measure RootedDigraphSpace) := by
  have ⟨_, h_lt⟩ := hX_UI
  set C : ℝ≥0 := (⨆ i, eLpNorm (X i) 1 (P.prod rootLaw)).toNNReal
  have hC_eq : (C : ℝ≥0∞) = ⨆ i, eLpNorm (X i) 1 (P.prod rootLaw) :=
    ENNReal.coe_toNNReal h_lt.ne
  have hC : ∀ n, eLpNorm (X n) 1 (P.prod rootLaw) ≤ (C : ℝ≥0∞) := fun n ↦
    hC_eq ▸ le_iSup (fun i ↦ eLpNorm (X i) 1 (P.prod rootLaw)) n
  have hsup : ∀ n M : ℕ,
      ∫ ω, empiricalLocalMean (G n ω) (fun x ↦ ((min (dSpace x) M : ℕ) : ℝ)) ∂P ≤ (C : ℝ) := by
    intro n M; rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [empiricalLocalMean_def]
    have : NeZero n := ⟨hn.ne'⟩
    have hXint : Integrable (X n) (P.prod rootLaw) := memLp_one_iff_integrable.mp (hX_UI.memLp n)
    have hX_le_C : ∫ p, X n p ∂(P.prod rootLaw) ≤ (C : ℝ) := by
      rw [integral_eq_eLpNorm_one_toReal hXint fun p ↦ by rw [hX_eq n p]; exact Nat.cast_nonneg _]
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hC n)
    have hX_eq_int : (fun ω ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, (dFin n (G n ω) v : ℝ)) =
        fun ω ↦ ∫ r, X n (ω, r) ∂rootLaw := by
      ext ω; simp_rw [show (fun r ↦ X n (ω, r)) = fun r ↦ (dFin n (G n ω) (rootChoiceProj n r) :
        ℝ) from funext fun r ↦ hX_eq n (ω, r)]
      exact (integral_rootChoiceProj (n := n) _).symm
    have hIntM : Integrable (fun ω ↦ empiricalLocalMean (G n ω)
        (fun x ↦ ((min (dSpace x) M : ℕ) : ℝ))) P :=
      Integrable.of_bound (measurable_of_isRandomDigraph (hGm n) fun D ↦
        empiricalLocalMean D (fun x ↦ ((min (dSpace x) M : ℕ) : ℝ))).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ empiricalLocalMean_abs_le (G n ω) _ (Nat.cast_nonneg M)
          fun x ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_right _ M)
    have hIntD : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ v : Fin n, (dFin n (G n ω) v : ℝ)) P := by
      rw [hX_eq_int]; exact hXint.integral_prod_left
    refine (integral_mono hIntM hIntD fun ω ↦ ?_).trans
      (by rw [hX_eq_int, ← MeasureTheory.integral_prod _ hXint]; exact hX_le_C)
    rw [empiricalLocalMean_def]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [hd_fin n (G n ω) v]; exact_mod_cast min_le_left _ M
  have hlimM : ∀ M : ℕ,
      ∫ x, ((min (dSpace x) M : ℕ) : ℝ) ∂(μ : Measure RootedDigraphSpace) ≤ (C : ℝ) := fun M ↦ by
    let fM := localConstBCF (r := 2) (by omega) (fun x ↦ ((min (dSpace x) M : ℕ) : ℝ))
      (fun x y hxy ↦ by simp [hd_inv x y hxy]) M
      (fun x ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast min_le_right _ M)
    have hw := (tendstoFBLocalWeak_def _ _ _).mp (hconv.toWeak hGm) fM
    rw [show (fun n ↦ ∫ ω, empiricalLocalMean (G n ω) fM ∂P) =
        fun n ↦ ∫ ω, empiricalLocalMean (G n ω) (fun x ↦ ((min (dSpace x) M : ℕ) : ℝ)) ∂P from
      funext fun n ↦ integral_congr_ae (Eventually.of_forall fun ω ↦
        empiricalLocalMean_congr (G n ω) (localConstBCF_apply (r := 2) (by omega) _ _ _ _)),
      integral_congr_ae (Eventually.of_forall (localConstBCF_apply (r := 2) (by omega) _ _ _ _))]
      at hw
    exact le_of_tendsto hw (Eventually.of_forall fun n ↦ hsup n M)
  have hmono_lint : ∫⁻ x, ‖(dSpace x : ℝ)‖ₑ ∂(μ : Measure RootedDigraphSpace) ≤ (C : ℝ≥0∞) := by
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
      (fun M ↦ ((continuous_natSpace_of_ballClass (r := 2) (by omega) (fun x ↦ min (dSpace x) M)
        fun _ _ h ↦ by simp [hd_inv _ _ h]).measurable.ennreal_ofReal).aemeasurable)
      (Eventually.of_forall fun x M₁ M₂ hM ↦
        ENNReal.ofReal_le_ofReal (by exact_mod_cast min_le_min_left (dSpace x) hM))
      (Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const (i₀ := dSpace x)
        fun M hM ↦ by simp [Nat.min_eq_left hM]))
      (Eventually.of_forall fun M ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_min_natSpace (by omega) _ dSpace hd_inv M)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal (hlimM M)).trans_eq ENNReal.ofReal_coe_nnreal
  exact ⟨hd_meas.aestronglyMeasurable, lt_of_le_of_lt hmono_lint ENNReal.coe_lt_top⟩

theorem integrable_inDegreeSpace_of_uniformIntegrable (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hUI : UniformIntegrable (randInDeg G) 1 (P.prod rootLaw)) :
    Integrable (fun x ↦ (inDegreeSpace x : ℝ)) (μ : Measure RootedDigraphSpace) :=
  integrable_natSpace_of_uniformIntegrable hGm hconv
    (fun _ _ h ↦ inDegreeSpace_eq_of_ballClass_eq (r := 2) le_rfl h)
    measurable_inDegreeSpace (fun _ D v ↦ inDegreeSpace_finToRootedDigraphSpace D v)
    hUI (fun _ _ p ↦ randInDeg_apply_of_ne_zero G p)

theorem integrable_outDegreeSpace_of_uniformIntegrable (hGm : ∀ n, IsRandomDigraph (G n))
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hUI : UniformIntegrable (randOutDeg G) 1 (P.prod rootLaw)) :
    Integrable (fun x ↦ (outDegreeSpace x : ℝ)) (μ : Measure RootedDigraphSpace) :=
  integrable_natSpace_of_uniformIntegrable hGm hconv
    (fun _ _ h ↦ outDegreeSpace_eq_of_ballClass_eq (r := 2) le_rfl h)
    measurable_outDegreeSpace (fun _ D v ↦ outDegreeSpace_finToRootedDigraphSpace D v)
    hUI (fun _ _ p ↦ randOutDeg_apply_of_ne_zero G p)

end TailAndIntegrable
end RootMeasUI
end UniformRootUI

end Papers.arxiv_2403_02137
