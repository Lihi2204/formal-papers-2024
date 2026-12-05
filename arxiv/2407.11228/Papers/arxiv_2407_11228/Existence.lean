module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.APrioriEstimates
public import Papers.arxiv_2407_11228.Compactness
public import Papers.arxiv_2407_11228.FixedPoint

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Papers.arxiv_2407_11228.NonlinearLimits
import Papers.arxiv_2407_11228.RotheLimit
import Papers.arxiv_2407_11228.SubsingletonEuler
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Existence of Global Weak Solutions (Theorem 1.2)

Carries out Section 2.3 of Crossley, Pietschmann, and Schmidtchen (`arXiv:2407.11228`) to prove the
main global existence and uniform gradient-bound theorem (`\label{thm:main}`, `\label{eq:a_priori}`)
under standard Lean axioms, together with a concrete non-vacuity instantiation on `(0, 1) ⊂ ℝ¹`.

## Main declarations

* `Papers.«arxiv-2407.11228».exists_weakSolution_apriori`: global weak solution existence satisfying
  the explicit a priori bounds `aprioriBoundGradU` and `aprioriBoundGradM`.
* `Papers.«arxiv-2407.11228».exists_weakSolution`: main existence theorem (`\label{thm:main}`,
  `\label{eq:a_priori}`) on any bounded Lipschitz domain `Ω`.
* `Papers.«arxiv-2407.11228».unitInterval1DOpens`, `Papers.«arxiv-2407.11228».unitInterval1DU0`,
  `Papers.«arxiv-2407.11228».unitInterval1DM0`,
  `Papers.«arxiv-2407.11228».exists_weakSolution_unitInterval`: concrete non-vacuity check on
  `(0, 1) ⊂ EuclideanSpace ℝ (Fin 1)` with `T = 1`, `lam = 1`, `u₀(x) = x₀ / 2`, `m₀ ≡ 1 / 2`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Theorem 1.2 (`\label{thm:main}`, Eq. `\label{eq:a_priori}`) and Section 2.3
    (`\label{sec:exist-weak-sol}`, weak/strong limit passage and initial-data recovery):
    `exists_weakSolution_apriori`, `exists_weakSolution`.

## Formalization notes

* The limit passage uses the `L²(Ω)`-clamped initial cell datum `regularizeInitialU` alongside
  `regularizeInitialM` so that `(u₀, m₀)` stays inside `InAdmissibleBox Ω` for all `τ ≤ 1 / 2`
  while converging to `u_in` in `L²(Ω)` as `τ → 0` (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

section ExistenceCore

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma uniformConvexSpace_w1p (Ω : Opens E) :
    UniformConvexSpace (W1p volume Ω 2) := by
  have _huc : UniformConvexSpace (Sobolev1JetLp volume Ω 2) :=
    MeasureTheory.Lp.uniformConvexSpace ENNReal.one_lt_two ENNReal.ofNat_ne_top
  exact Submodule.uniformConvexSpace _

private lemma uniformConvexSpace_of_parallelogram {X : Type*} [SeminormedAddCommGroup X]
    (hpara : ∀ x y : X, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    UniformConvexSpace X := by
  refine ⟨fun ε hε ↦ ?_⟩
  let η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε one_pos
  have hη_le : η ≤ 1 := min_le_right _ _
  have hlt : Real.sqrt (4 - η ^ 2) < 2 := by
    rw [Real.sqrt_lt' two_pos]; nlinarith [sq_pos_of_pos hη_pos]
  refine ⟨2 - Real.sqrt (4 - η ^ 2), sub_pos.mpr hlt, fun x hx y hy hxy ↦ ?_⟩
  have hxy_ge : η ≤ ‖x - y‖ := (min_le_left _ _).trans hxy
  have hsq : ‖x + y‖ ^ 2 ≤ 4 - η ^ 2 := by
    have hp := hpara x y
    rw [hx, hy] at hp
    have hη_sq : η ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hη_pos.le hxy_ge 2
    linarith
  linarith [Real.le_sqrt_of_sq_le hsq]

private lemma strongDual_parallelogram_of_inner (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (f g : StrongDual ℝ V) :
    ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 = 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  let e := InnerProductSpace.toDual ℝ V
  rw [← e.symm.norm_map (f + g), ← e.symm.norm_map (f - g), ← e.symm.norm_map f,
    ← e.symm.norm_map g, map_add, map_sub]
  exact parallelogram_law_with_norm ℝ (e.symm f) (e.symm g)

private lemma uniformConvexSpace_strongDual_w1p (Ω : Opens E) :
    UniformConvexSpace (StrongDual ℝ (W1p volume Ω 2)) :=
  uniformConvexSpace_of_parallelogram (strongDual_parallelogram_of_inner (W1p volume Ω 2))

private lemma exists_subseq_toWeakSpace_lp_of_uniformConvex {α X : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (huc : UniformConvexSpace X) {f : ℕ → Lp X 2 μ} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ (f_lim : Lp X 2 μ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp X 2 μ) (f (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp X 2 μ) f_lim)) := by
  let : UniformConvexSpace X := huc
  have hSurj := Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := X) (μ := μ)
    ENNReal.one_lt_two ENNReal.ofNat_ne_top
  have hK := isCompact_closure_toWeakSpace_of_isBounded hSurj
    (s := Metric.closedBall (0 : Lp X 2 μ) C) Metric.isBounded_closedBall
  exact tendsto_subseq_toWeakSpace_of_isCompact_closure hK (u := f) (fun n ↦ by simpa using hf n)

private lemma exists_common_subseq_toWeakSpace_four {α V D L G : Type*} [MeasurableSpace α]
    {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (hucV : UniformConvexSpace V)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] (hucD : UniformConvexSpace D)
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] (hucL : UniformConvexSpace L)
    [NormedAddCommGroup G] [NormedSpace ℝ G] (gL : V →L[ℝ] G)
    (f₁ f₂ : ℕ → Lp V 2 μ) (f₃ : ℕ → Lp D 2 μ) (f₄ : ℕ → Lp L 2 μ)
    {C₁ C₂ C₃ C₄ Cg₁ Cg₂ : ℝ}
    (h₁ : ∀ n, ‖f₁ n‖ ≤ C₁) (h₂ : ∀ n, ‖f₂ n‖ ≤ C₂)
    (h₃ : ∀ n, ‖f₃ n‖ ≤ C₃) (h₄ : ∀ n, ‖f₄ n‖ ≤ C₄)
    (hg₁ : ∀ n, ‖gL.compLp (f₁ n)‖ ≤ Cg₁) (hg₂ : ∀ n, ‖gL.compLp (f₂ n)‖ ≤ Cg₂) :
    ∃ (σ : ℕ → ℕ) (v₁ v₂ : Lp V 2 μ) (v₃ : Lp D 2 μ) (v₄ : Lp L 2 μ),
      StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp V 2 μ) (f₁ (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp V 2 μ) v₁)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp V 2 μ) (f₂ (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp V 2 μ) v₂)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp D 2 μ) (f₃ (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp D 2 μ) v₃)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp L 2 μ) (f₄ (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp L 2 μ) v₄)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp G 2 μ) (gL.compLp (f₁ (σ k)))) atTop
        (𝓝 (toWeakSpace ℝ (Lp G 2 μ) (gL.compLp v₁))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp G 2 μ) (gL.compLp (f₂ (σ k)))) atTop
        (𝓝 (toWeakSpace ℝ (Lp G 2 μ) (gL.compLp v₂))) ∧
      ‖gL.compLp v₁‖ ^ 2 ≤ Cg₁ ^ 2 ∧ ‖gL.compLp v₂‖ ^ 2 ≤ Cg₂ ^ 2 := by
  obtain ⟨v₁, σ₁, hσ₁, hw₁⟩ := exists_subseq_toWeakSpace_lp_of_uniformConvex hucV h₁
  obtain ⟨v₂, σ₂, hσ₂, hw₂⟩ := exists_subseq_toWeakSpace_lp_of_uniformConvex hucV
    (f := fun k ↦ f₂ (σ₁ k)) (fun k ↦ h₂ (σ₁ k))
  obtain ⟨v₃, σ₃, hσ₃, hw₃⟩ := exists_subseq_toWeakSpace_lp_of_uniformConvex hucD
    (f := fun k ↦ f₃ (σ₁ (σ₂ k))) (fun k ↦ h₃ (σ₁ (σ₂ k)))
  obtain ⟨v₄, σ₄, hσ₄, hw₄⟩ := exists_subseq_toWeakSpace_lp_of_uniformConvex hucL
    (f := fun k ↦ f₄ (σ₁ (σ₂ (σ₃ k)))) (fun k ↦ h₄ (σ₁ (σ₂ (σ₃ k))))
  let σ : ℕ → ℕ := fun k ↦ σ₁ (σ₂ (σ₃ (σ₄ k)))
  have hσ_mono : StrictMono σ := ((hσ₁.comp hσ₂).comp hσ₃).comp hσ₄
  have hw₁' : Tendsto (fun k ↦ toWeakSpace ℝ (Lp V 2 μ) (f₁ (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp V 2 μ) v₁)) :=
    hw₁.comp ((hσ₂.comp hσ₃).comp hσ₄).tendsto_atTop
  have hw₂' : Tendsto (fun k ↦ toWeakSpace ℝ (Lp V 2 μ) (f₂ (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp V 2 μ) v₂)) :=
    hw₂.comp (hσ₃.comp hσ₄).tendsto_atTop
  have hw₃' : Tendsto (fun k ↦ toWeakSpace ℝ (Lp D 2 μ) (f₃ (σ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp D 2 μ) v₃)) :=
    hw₃.comp hσ₄.tendsto_atTop
  have heq_comp : ∀ v : Lp V 2 μ, gL.compLpL 2 μ v = gL.compLp v :=
    fun v ↦ Lp.ext ((gL.coeFn_compLpL v).trans (gL.coeFn_compLp' v).symm)
  have hgw₁ : Tendsto (fun k ↦ toWeakSpace ℝ (Lp G 2 μ) (gL.compLp (f₁ (σ k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp G 2 μ) (gL.compLp v₁))) := by
    simpa only [heq_comp] using tendsto_toWeakSpace_clm (gL.compLpL 2 μ) hw₁'
  have hgw₂ : Tendsto (fun k ↦ toWeakSpace ℝ (Lp G 2 μ) (gL.compLp (f₂ (σ k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp G 2 μ) (gL.compLp v₂))) := by
    simpa only [heq_comp] using tendsto_toWeakSpace_clm (gL.compLpL 2 μ) hw₂'
  have hnorm₁ : ‖gL.compLp v₁‖ ^ 2 ≤ Cg₁ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_of_tendsto_toWeakSpace (fun k ↦ hg₁ (σ k)) hgw₁) 2
  have hnorm₂ : ‖gL.compLp v₂‖ ^ 2 ≤ Cg₂ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_of_tendsto_toWeakSpace (fun k ↦ hg₂ (σ k)) hgw₂) 2
  exact ⟨σ, v₁, v₂, v₃, v₄, hσ_mono, hw₁', hw₂', hw₃', hw₄, hgw₁, hgw₂, hnorm₁, hnorm₂⟩

private lemma exists_weakSolution_of_rothe_seqs (Ω : Opens E)
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (hτ_small : ∀ n, T / (N n : ℝ) ≤ 1 / (4 * lam))
    (hτ_lim : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0))
    (u₀_n : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀_n : ℕ → W1p volume Ω 2)
    (hu0_lim : Tendsto u₀_n atTop (𝓝 u₀))
    (hm0_lim : Tendsto (fun n ↦ W1p.value (m₀_n n)) atTop (𝓝 (W1p.value m₀)))
    (hm0_n_grad : ∀ n, ‖W1p.gradient (m₀_n n)‖ ^ 2 ≤ ‖W1p.gradient m₀‖ ^ 2)
    (uSeq mSeq wSeq : ℕ → ℕ → W1p volume Ω 2)
    (hSeq : ∀ n, IsImplicitEulerSeq Ω (T / (N n : ℝ)) lam (u₀_n n) (m₀_n n)
      (uSeq n) (mSeq n) (wSeq n)) :
    ∃ (u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
      (m : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))),
      IsWeakSolution Ω T hT lam u₀ m₀ u m dm ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        InAdmissibleBox Ω (W1p.value (EvolutionSpace.value u t)) (W1p.value (m t))) ∧
      ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp (EvolutionSpace.value u)‖ ^ 2 ≤
        aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2) ∧
      ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp m‖ ^ 2 ≤
        aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hU_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (uSeq n)‖ ≤
      Real.sqrt (T * volume.real (Ω : Set E) +
        aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2)) := fun n ↦
    Real.le_sqrt_of_sq_le (norm_piecewiseConst_u_H1_sq_le hT hlam (hN n) (hτ_small n)
      (hm0_n_grad n) (hSeq n))
  have hM_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (mSeq n)‖ ≤
      Real.sqrt (T * volume.real (Ω : Set E) +
        aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2)) := fun n ↦
    Real.le_sqrt_of_sq_le (norm_piecewiseConst_m_H1_sq_le hT hlam (hN n) (hτ_small n)
      (hm0_n_grad n) (hSeq n))
  have hdU_bdd : ∀ n, ‖piecewiseConstLp hT (hN n) (fun j ↦
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (discreteBackwardDiff T (N n) (uValSeq Ω (u₀_n n) (uSeq n)) j))‖ ≤
      Real.sqrt (aprioriBoundTimeDerivU Ω T lam (‖W1p.gradient m₀‖ ^ 2)) := fun n ↦
    Real.le_sqrt_of_sq_le (norm_piecewiseConst_timeDeriv_u_sq_le hT hlam (hN n) (hτ_small n)
      (hm0_n_grad n) (hSeq n))
  have hdM_bdd : ∀ n, ‖piecewiseConstLp hT (hN n)
      (discreteBackwardDiff T (N n) (fun j ↦ W1p.value (mSeq n j)))‖ ≤
      Real.sqrt (aprioriBoundTimeDerivM Ω T lam) := fun n ↦
    Real.le_sqrt_of_sq_le (norm_piecewiseConst_timeDeriv_m_sq_le hT (hN n) (hSeq n))
  have hgU_bdd : ∀ n, ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN n) (uSeq n))‖ ≤
      Real.sqrt (aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2)) := fun n ↦
    Real.le_sqrt_of_sq_le <| by
      rw [show (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN n) (uSeq n)) =
          piecewiseConstLp hT (hN n) (fun k ↦ W1p.gradient (uSeq n k)) by
        simpa only [W1p.gradientL_apply] using
          compLp_piecewiseConstLp hT (hN n) (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
            (uSeq n)]
      exact norm_piecewiseConst_grad_u_sq_le hT hlam (hN n) (hτ_small n) (hm0_n_grad n) (hSeq n)
  have hgM_bdd : ∀ n, ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN n) (mSeq n))‖ ≤
      Real.sqrt (aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2)) := fun n ↦
    Real.le_sqrt_of_sq_le <| by
      rw [show (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (piecewiseConstLp hT (hN n) (mSeq n)) =
          piecewiseConstLp hT (hN n) (fun k ↦ W1p.gradient (mSeq n k)) by
        simpa only [W1p.gradientL_apply] using
          compLp_piecewiseConstLp hT (hN n) (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
            (mSeq n)]
      exact norm_piecewiseConst_grad_m_sq_le hT hlam (hN n) (hτ_small n) (hm0_n_grad n) (hSeq n)
  refine (exists_common_subseq_toWeakSpace_four (uniformConvexSpace_w1p Ω)
      (uniformConvexSpace_strongDual_w1p Ω)
      (MeasureTheory.Lp.uniformConvexSpace (α := E) (E := ℝ)
        (μ := volume.restrict (Ω : Set E)) ENNReal.one_lt_two ENNReal.ofNat_ne_top)
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      (fun n ↦ piecewiseConstLp hT (hN n) (uSeq n))
      (fun n ↦ piecewiseConstLp hT (hN n) (mSeq n))
      (fun n ↦ piecewiseConstLp hT (hN n) (fun j ↦
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T (N n) (uValSeq Ω (u₀_n n) (uSeq n)) j)))
      (fun n ↦ piecewiseConstLp hT (hN n)
        (discreteBackwardDiff T (N n) (fun j ↦ W1p.value (mSeq n j))))
      hU_bdd hM_bdd hdU_bdd hdM_bdd hgU_bdd hgM_bdd).elim fun σ hσ ↦
    hσ.elim fun uVal huVal ↦ huVal.elim fun mLim hmLim ↦ hmLim.elim fun χ hχ ↦
      hχ.elim fun dm hd ↦ ?_
  have hσ_mono := hd.1
  have hu_w := hd.2.1
  have hm_w := hd.2.2.1
  have hdU_w := hd.2.2.2.1
  have hdM_w := hd.2.2.2.2.1
  have hgu_w := hd.2.2.2.2.2.1
  have hgm_w := hd.2.2.2.2.2.2.1
  have hgu_sq := hd.2.2.2.2.2.2.2.1
  have hgm_sq := hd.2.2.2.2.2.2.2.2
  have hgu_lim_bdd : ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal‖ ^ 2 ≤
      aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2) :=
    hgu_sq.trans_eq (Real.sq_sqrt (aprioriBoundGradU_nonneg hlam (sq_nonneg _)))
  have hgm_lim_bdd : ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim‖ ^ 2 ≤
      aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2) :=
    hgm_sq.trans_eq (Real.sq_sqrt (aprioriBoundGradM_nonneg hT.le hlam (sq_nonneg _)))
  let N' : ℕ → ℕ := fun k ↦ N (σ k)
  let hN' : ∀ k, 0 < N' k := fun k ↦ hN (σ k)
  let τ'_lim := hτ_lim.comp hσ_mono.tendsto_atTop
  have hu_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN' k) (uSeq (σ k)))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal)) :=
    tendsto_compLp_piecewiseConstLp_of_isCompactOperator hK (denseRange_w1p_valueL Ω) hT
      hN' τ'_lim (fun k ↦ hU_bdd (σ k)) (fun k ↦ (norm_piecewiseConstLp_ite_one_u_le Ω hT
        (hN' k) (u₀_n (σ k)) (uSeq (σ k))).trans (hdU_bdd (σ k))) hu_w
  have hm_strong : Tendsto (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
      (piecewiseConstLp hT (hN' k) (mSeq (σ k)))) atTop
      (𝓝 ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim)) :=
    tendsto_compLp_piecewiseConstLp_of_isCompactOperator hK (denseRange_w1p_valueL Ω) hT
      hN' τ'_lim (fun k ↦ hM_bdd (σ k)) (fun k ↦ (norm_piecewiseConstLp_ite_one_m_le Ω hT
        (hN' k) (mSeq (σ k))).trans (mul_le_mul_of_nonneg_left (hdM_bdd (σ k))
          (norm_nonneg (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))))) hm_w
  refine (exists_evolutionSpace_of_rothe hT
    hN' τ'_lim (hu0_lim.comp hσ_mono.tendsto_atTop) hu_w (fun k ↦ hdU_bdd (σ k)) hdU_w).elim
    fun uEvo huEvo ↦ ?_
  have huEvo_val := huEvo.1
  have huEvo_td := huEvo.2.1
  have huEvo_init := huEvo.2.2.1
  have hm_weak_val : Tendsto (fun k ↦ toWeakSpace ℝ
      (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T)))
      (piecewiseConstLp hT (hN' k) (fun j ↦ W1p.value (mSeq (σ k) j)))) atTop
      (𝓝 (toWeakSpace ℝ
        (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T)))
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim))) := by
    have h1 := ((toWeakSpaceCLM ℝ
      (Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T)))).continuous.tendsto
        _).comp hm_strong
    refine h1.congr fun k ↦ ?_
    rw [Function.comp_apply, toWeakSpaceCLM_eq_toWeakSpace]
    exact congrArg (toWeakSpace ℝ _) (by
      simpa only [W1p.valueL_apply] using
        compLp_piecewiseConstLp hT (hN' k)
          (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (mSeq (σ k)))
  have hm0_seq_lim : Tendsto (fun k ↦ W1p.value (mSeq (σ k) 0)) atTop (𝓝 (W1p.value m₀)) := by
    refine (hm0_lim.comp hσ_mono.tendsto_atTop).congr fun k ↦ ?_
    exact congrArg W1p.value ((isImplicitEulerSeq_iff _ _ _ _ _ _ _ _).mp (hSeq (σ k))).2.1.symm
  have hm_deriv_pair := rothe_ae_eq_add_intervalIntegral_and_hasWeakLineDerivOn
    hT hN' τ'_lim hm0_seq_lim hm_weak_val (fun k ↦ hdM_bdd (σ k)) hdM_w
  have hm_prim_lp := hm_deriv_pair.1
  have hm_deriv_lp := hm_deriv_pair.2
  have hmLim_val_ae : ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim :
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ W1p.value (mLim t) :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp mLim).mono fun _ ht ↦
      ht.trans (W1p.valueL_apply _)
  have hm_prim : (fun t ↦ W1p.value (mLim t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ W1p.value m₀ + ∫ s in (0 : ℝ)..t, dm s := hmLim_val_ae.symm.trans hm_prim_lp
  have hm_deriv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ W1p.value (mLim t)) dm 1 := hm_deriv_lp.congr_ae hmLim_val_ae
  have hbox_seq : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN' k) (uSeq (σ k)))) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp
        (piecewiseConstLp hT (hN' k) (mSeq (σ k)))) t) := fun k ↦ by
    filter_upwards [(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp
        (piecewiseConstLp hT (hN' k) (uSeq (σ k))),
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp
        (piecewiseConstLp hT (hN' k) (mSeq (σ k))),
      piecewiseConstLp_apply_ae_mem hT (hN' k) (uSeq (σ k)),
      piecewiseConstLp_apply_ae_mem hT (hN' k) (mSeq (σ k)),
      (ae_restrict_iff' measurableSet_Ioo).mpr
        ((iUnion_timeCell_ae_eq_Ioo hT (hN' k)).mono fun _ h ↦ h.mpr)] with t hcu hcm hpu hpm htU
    rcases mem_iUnion₂.mp htU with ⟨j, hj_mem, htj⟩
    have hj := Finset.mem_range.mp hj_mem
    rw [hcu, hcm, W1p.valueL_apply, W1p.valueL_apply, hpu j hj htj, hpm j hj htj]
    simpa only [uValSeq_succ] using (hSeq (σ k)).inAdmissibleBox_step (j + 1)
  have hbox_lim_lp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), InAdmissibleBox Ω
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp uVal) t)
      (((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).compLp mLim) t) :=
    ae_inAdmissibleBox_of_tendsto_bochner_lp hu_strong hm_strong hbox_seq
  have hbox_lim : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      InAdmissibleBox Ω (W1p.value (EvolutionSpace.value uEvo t)) (W1p.value (mLim t)) := by
    filter_upwards [hbox_lim_lp,
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).coeFn_compLp uVal, hmLim_val_ae]
      with t hbt htu htm
    rw [huEvo_val]
    rwa [htu, W1p.valueL_apply, htm] at hbt
  have hm_ode := rothe_limit_m_ode Ω hT hN' (fun k ↦ hSeq (σ k)) huEvo_val hu_strong hm_strong hdM_w
    hbox_seq hbox_lim_lp hmLim_val_ae
  have hpde : ∀ φ : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)),
      (∫ t in Ioo 0 T, EvolutionSpace.timeDeriv uEvo t (φ t)) +
        ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
          ⟪(1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) •
              W1p.gradient (EvolutionSpace.value uEvo t) x +
            W1p.value (EvolutionSpace.value uEvo t) x •
              (W1p.gradient (EvolutionSpace.value uEvo t) x + W1p.gradient (mLim t) x),
            W1p.gradient (φ t) x⟫_ℝ =
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set E),
        W1p.value (EvolutionSpace.value uEvo t) x *
          (1 - W1p.value (EvolutionSpace.value uEvo t) x - W1p.value (mLim t) x) *
          W1p.value (φ t) x :=
    fun φ ↦ rothe_limit_u_pde Ω hT hlam.le hN' τ'_lim (fun k ↦ hSeq (σ k)) huEvo_val huEvo_td
      hu_strong hm_strong (fun k ↦ hgU_bdd (σ k)) (fun k ↦ hgM_bdd (σ k)) hgu_w hgm_w hdU_w
      hbox_seq hbox_lim_lp φ
  have hgu_evo :
      ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (EvolutionSpace.value uEvo)‖ ^ 2 ≤
        aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2) := by
    rw [huEvo_val]; exact hgu_lim_bdd
  refine ⟨uEvo, mLim, dm, ?_, hbox_lim, hgu_evo, hgm_lim_bdd⟩
  exact (isWeakSolution_iff Ω T hT lam u₀ m₀ uEvo mLim dm).mpr
    ⟨hpde, by convert huEvo_init, hm_deriv, hm_prim, hm_ode⟩

private lemma exists_weakSolution_apriori_of_compact_euler (Ω : Opens E)
    (hBounded : Bornology.IsBounded (Ω : Set E)) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀))
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (hEuler : ∀ (τ : ℝ), 0 < τ → τ < 1 / 2 → τ * lam < 1 →
      ∀ (u_in : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m_in : W1p volume Ω 2),
        InAdmissibleBox Ω u_in (W1p.value m_in) →
        (∀ᵐ x ∂volume.restrict (Ω : Set E),
          τ ≤ W1p.value m_in x ∧ W1p.value m_in x ≤ 1 - τ) →
        ∃ uSeq mSeq wSeq : ℕ → W1p volume Ω 2,
          IsImplicitEulerSeq Ω τ lam u_in m_in uSeq mSeq wSeq) :
    ∃ (u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
      (m : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))),
      IsWeakSolution Ω T hT lam u₀ m₀ u m dm ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        InAdmissibleBox Ω (W1p.value (EvolutionSpace.value u t)) (W1p.value (m t))) ∧
      ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp (EvolutionSpace.value u)‖ ^ 2 ≤
        aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2) ∧
      ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp m‖ ^ 2 ≤
        aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2) := by
  let μ_Ω := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ_Ω := isFiniteMeasure_restrict_of_isBounded hBounded
  let N : ℕ → ℕ := fun n ↦ ⌊max (4 * lam * T) (2 * T)⌋₊ + n + 1
  have hN : ∀ n, 0 < N n := fun n ↦ by dsimp only [N]; omega
  have hτ_pos : ∀ n, 0 < T / (N n : ℝ) := fun n ↦ div_pos hT (Nat.cast_pos.mpr (hN n))
  have hτ_small : ∀ n, T / (N n : ℝ) ≤ 1 / (4 * lam) := fun n ↦ by
    have hgt : 4 * lam * T < (N n : ℝ) := by
      have h1 : max (4 * lam * T) (2 * T) < (⌊max (4 * lam * T) (2 * T)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (⌊max (4 * lam * T) (2 * T)⌋₊ : ℝ) + 1 ≤ (N n : ℝ) := by
        dsimp only [N]; exact_mod_cast (by omega : ⌊max (4 * lam * T) (2 * T)⌋₊ + 1 ≤
          ⌊max (4 * lam * T) (2 * T)⌋₊ + n + 1)
      exact (le_max_left _ _).trans_lt (h1.trans_le h2)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hN n)) (by positivity)]
    linarith
  have hτ_half : ∀ n, T / (N n : ℝ) < 1 / 2 := fun n ↦ by
    have hgt : 2 * T < (N n : ℝ) := by
      have h1 : max (4 * lam * T) (2 * T) < (⌊max (4 * lam * T) (2 * T)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (⌊max (4 * lam * T) (2 * T)⌋₊ : ℝ) + 1 ≤ (N n : ℝ) := by
        dsimp only [N]; exact_mod_cast (by omega : ⌊max (4 * lam * T) (2 * T)⌋₊ + 1 ≤
          ⌊max (4 * lam * T) (2 * T)⌋₊ + n + 1)
      exact (le_max_right _ _).trans_lt (h1.trans_le h2)
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (hN n)) two_pos]; linarith
  have hτlam : ∀ n, (T / (N n : ℝ)) * lam < 1 := fun n ↦ by
    have h := mul_le_mul_of_nonneg_right (hτ_small n) hlam.le
    rw [show 1 / (4 * lam) * lam = 1 / 4 by field_simp [hlam.ne']] at h; linarith
  have hτ_lim : Tendsto (fun n ↦ T / (N n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hτ_pos n).le) (fun n ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat T |>.comp (tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_def, N]
    exact div_le_div_of_nonneg_left hT.le (by positivity)
      (by exact_mod_cast (by omega : n + 1 ≤ ⌊max (4 * lam * T) (2 * T)⌋₊ + n + 1))
  let m₀_n : ℕ → W1p volume Ω 2 := fun n ↦ regularizeInitialM Ω (hτ_half n).le m₀
  let u₀_n : ℕ → Lp ℝ 2 μ_Ω := fun n ↦ regularizeInitialU Ω (m₀_n n) u₀
  have h0_n_box : ∀ n, InAdmissibleBox Ω (u₀_n n) (W1p.value (m₀_n n)) :=
    fun n ↦ inAdmissibleBox_regularizeInitial Ω (hτ_pos n).le (hτ_half n).le u₀ m₀
  have hm0_n_bnds : ∀ n, ∀ᵐ x ∂μ_Ω,
      T / (N n : ℝ) ≤ W1p.value (m₀_n n) x ∧ W1p.value (m₀_n n) x ≤ 1 - T / (N n : ℝ) :=
    fun n ↦ regularizeInitialM_bounds_ae Ω (hτ_half n).le m₀
  have hm0_n_grad : ∀ n, ‖W1p.gradient (m₀_n n)‖ ^ 2 ≤ ‖W1p.gradient m₀‖ ^ 2 :=
    fun n ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_regularizeInitialM_le Ω _ m₀) 2
  have hu0_lim : Tendsto u₀_n atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_regularizeInitialU_sub_le Ω
      (hτ_pos n).le (hτ_half n).le h0_box)
      (by simpa only [zero_mul] using hτ_lim.mul_const (Real.sqrt (volume.real (Ω : Set E))))
  have hm0_lim : Tendsto (fun n ↦ W1p.value (m₀_n n)) atTop (𝓝 (W1p.value m₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_value_regularizeInitialM_sub_le Ω (hτ_pos n).le (hτ_half n).le m₀
        ((inAdmissibleBox_def Ω _ _).mp h0_box |>.mono fun _ hx ↦
          ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩))
      (by simpa only [zero_mul] using hτ_lim.mul_const (Real.sqrt (volume.real (Ω : Set E))))
  have hSeq_ex : ∀ n, ∃ uSeq mSeq wSeq : ℕ → W1p volume Ω 2,
      IsImplicitEulerSeq Ω (T / (N n : ℝ)) lam (u₀_n n) (m₀_n n) uSeq mSeq wSeq :=
    fun n ↦ hEuler (T / (N n : ℝ)) (hτ_pos n) (hτ_half n) (hτlam n)
      (u₀_n n) (m₀_n n) (h0_n_box n) (hm0_n_bnds n)
  choose uSeq mSeq wSeq hSeq using hSeq_ex
  exact exists_weakSolution_of_rothe_seqs Ω hT hlam u₀ m₀ hK N hN hτ_small hτ_lim
    u₀_n m₀_n hu0_lim hm0_lim hm0_n_grad uSeq mSeq wSeq hSeq

end ExistenceCore

section MainTheorem

/-- **Global weak-solution existence with explicit a priori gradient bounds** (`Theorem 1.2` and
Eq. `\label{eq:a_priori}` of Crossley, Pietschmann, and Schmidtchen, `arXiv:2407.11228`): for any
bounded Lipschitz domain `Ω`, finite horizon `0 < T`, degradation rate `0 < lam`, and admissible
initial data `(u₀, m₀) ∈ L²(Ω) × H¹(Ω)` satisfying `0 ≤ u₀, m₀` and `u₀ + m₀ ≤ 1` a.e., there
exists a weak solution `(u, m)` in the sense of `IsWeakSolution` satisfying `0 ≤ u, m` and
`u + m ≤ 1` a.e. in `Ω × (0, T)` together with the uniform bounds `aprioriBoundGradU` and
`aprioriBoundGradM`. -/
theorem exists_weakSolution_apriori {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {E₀ : Type*} [MeasurableSpace E₀] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [BorelSpace E₀]
    (Ω : Opens E) (hLip : (Ω : Set E).IsLipschitzDomain E₀)
    (hBounded : Bornology.IsBounded (Ω : Set E))
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) :
    ∃ (u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
      (m : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
      (dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))),
      IsWeakSolution Ω T hT lam u₀ m₀ u m dm ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        InAdmissibleBox Ω (W1p.value (EvolutionSpace.value u t)) (W1p.value (m t))) ∧
      ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
          (EvolutionSpace.value u)‖ ^ 2 ≤
        aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2) ∧
      ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp m‖ ^ 2 ≤
        aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hBounded
  exact (subsingleton_or_nontrivial E).elim
    (fun _ ↦ exists_weakSolution_apriori_of_compact_euler Ω hBounded hT hlam u₀ m₀ h0_box
      (subsingleton_isCompactOperator_w1p_valueL Ω hBounded)
      fun τ hτ hτ_half hτlam u_in m_in hadm hm_bnds ↦
        subsingleton_exists_implicitEulerSeq Ω hBounded hτ hτ_half hlam hτlam u_in m_in
          hadm hm_bnds)
    (fun _ ↦ exists_weakSolution_apriori_of_compact_euler Ω hBounded hT hlam u₀ m₀ h0_box
      (isCompactOperator_w1p_valueL_of_isLipschitzDomain hLip hBounded)
      fun τ hτ hτ_half hτlam u_in m_in hadm hm_bnds ↦
        ⟨_, _, _, eulerStep_isImplicitEulerSeq Ω hLip hBounded hτ hτ_half hlam hτlam u_in m_in
          hadm hm_bnds⟩)

/-- **Main Existence Theorem (Theorem 1.2, `\label{thm:main}`, `\label{eq:a_priori}`)**: for any
bounded Lipschitz domain `Ω`, `0 < T`, `0 < lam`, and admissible initial data `(u₀, m₀)`, there
exist nonnegative constants `C_u, C_m` (depending only on `Ω, T, lam, m₀`) and a weak solution
`(u, m, dm)` satisfying `IsWeakSolution`, the a.e. box constraints `0 ≤ u, m` and `u + m ≤ 1`, and
the energy bounds `‖∇u‖² ≤ C_u` and `‖∇m‖² ≤ C_m` in `L²(0, T; L²(Ω))`. -/
theorem exists_weakSolution {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {E₀ : Type*} [MeasurableSpace E₀] [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [BorelSpace E₀]
    (Ω : Opens E) (hLip : (Ω : Set E).IsLipschitzDomain E₀)
    (hBounded : Bornology.IsBounded (Ω : Set E))
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))) (m₀ : W1p volume Ω 2)
    (h0_box : InAdmissibleBox Ω u₀ (W1p.value m₀)) :
    ∃ (C_u C_m : ℝ), 0 ≤ C_u ∧ 0 ≤ C_m ∧
      ∃ (u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
        (m : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo 0 T)))
        (dm : Lp (Lp ℝ 2 (volume.restrict (Ω : Set E))) 2 (volume.restrict (Ioo 0 T))),
        IsWeakSolution Ω T hT lam u₀ m₀ u m dm ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          InAdmissibleBox Ω (W1p.value (EvolutionSpace.value u t)) (W1p.value (m t))) ∧
        ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp
            (EvolutionSpace.value u)‖ ^ 2 ≤ C_u ∧
        ‖(W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).compLp m‖ ^ 2 ≤ C_m :=
  (exists_weakSolution_apriori Ω hLip hBounded hT hlam u₀ m₀ h0_box).elim fun u hu ↦
    hu.elim fun m hm ↦ hm.elim fun dm h ↦
      ⟨aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2),
        aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2),
        aprioriBoundGradU_nonneg hlam (sq_nonneg _),
        aprioriBoundGradM_nonneg hT.le hlam (sq_nonneg _),
        u, m, dm, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Open unit interval `(0, 1) ⊂ EuclideanSpace ℝ (Fin 1)` realized as the open ball of radius
`1 / 2` centered at `(1 / 2)`. -/
def unitInterval1DOpens : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Metric.ball (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) (1 / 2), Metric.isOpen_ball⟩

private lemma isFiniteMeasure_unitInterval1DOpens :
    IsFiniteMeasure (volume.restrict (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_restrict_of_isBounded Metric.isBounded_ball

attribute [local instance] isFiniteMeasure_unitInterval1DOpens

private def euc1ToWithLpZero :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0)) where
  toFun x := WithLp.toLp 2 (x 0, 0)
  map_add' _ _ := by apply WithLp.ofLp_injective; exact Prod.ext rfl (Subsingleton.elim _ _)
  map_smul' _ _ := by apply WithLp.ofLp_injective; exact Prod.ext rfl (Subsingleton.elim _ _)
  invFun z := WithLp.toLp 2 (fun _ ↦ (WithLp.ofLp z).1)
  left_inv x := by apply WithLp.ofLp_injective; ext i; fin_cases i; rfl
  right_inv _ := by apply WithLp.ofLp_injective; exact Prod.ext rfl (Subsingleton.elim _ _)
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, (0 : EuclideanSpace ℝ (Fin 0)))‖ = ‖x‖
    rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
      WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, Real.zero_rpow two_ne_zero, add_zero,
      Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma isLipschitzDomain_unitInterval1DOpens :
    (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin 0)) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let g := euc1ToWithLpZero.toAffineIsometryEquiv
  have himg : g '' (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.ball (g c) (1 / 2) := by
    ext z
    simp only [Set.mem_image, unitInterval1DOpens, Opens.coe_mk, Metric.mem_ball]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun hz ↦ ⟨g.symm z, ?_, g.apply_symm_apply z⟩⟩
    · subst hxz
      simpa only [g.isometry.dist_eq] using hx
    · rwa [← g.isometry.dist_eq, g.apply_symm_apply]
  have hball := TauCeti.isLipschitzDomainWith_ball (g c) (by norm_num : (0 : ℝ) < 1 / 2) one_pos
  exact (Set.isLipschitzDomain_image_iff g).mp (himg ▸ hball.isLipschitzDomain)

private lemma memLp_unitInterval1DU0 :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 / 2) 2
      (volume.restrict (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1)))) := by
  refine MemLp.of_bound
    ((Continuous.div_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous 2).aestronglyMeasurable)
    1 ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦ ?_)
  have hdist : |x 0 - 1 / 2| < 1 / 2 := by
    simpa [unitInterval1DOpens, Metric.mem_ball, EuclideanSpace.dist_eq, Finset.univ_unique,
      Real.dist_eq, Real.sqrt_sq_eq_abs] using hx
  rw [Real.norm_eq_abs, abs_le]
  rcases abs_lt.mp hdist with ⟨h1, h2⟩
  constructor <;> linarith

/-- Initial cell density `u₀(x) = x₀ / 2` in `L²(unitInterval1DOpens)`. -/
def unitInterval1DU0 :
    Lp ℝ 2 (volume.restrict (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_unitInterval1DU0.toLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 / 2)

/-- Constant initial ECM density `m₀ ≡ 1 / 2` in `H¹(unitInterval1DOpens)`. -/
def unitInterval1DM0 : W1p volume unitInterval1DOpens 2 := W1p.const (1 / 2)

private lemma inAdmissibleBox_unitInterval1DInit :
    InAdmissibleBox unitInterval1DOpens unitInterval1DU0 (W1p.value unitInterval1DM0) := by
  rw [inAdmissibleBox_def]
  have hc : W1p.value unitInterval1DM0 =
      Lp.const 2 (volume.restrict (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1)))) (1 / 2) :=
    W1p.value_const _
  filter_upwards [memLp_unitInterval1DU0.coeFn_toLp,
    hc ▸ Lp.coeFn_const 2 (volume.restrict (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1))))
      (1 / 2 : ℝ),
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hxu hxm hx
  have hdist : |x 0 - 1 / 2| < 1 / 2 := by
    simpa [unitInterval1DOpens, Metric.mem_ball, EuclideanSpace.dist_eq, Finset.univ_unique,
      Real.dist_eq, Real.sqrt_sq_eq_abs] using hx
  rcases abs_lt.mp hdist with ⟨h1, h2⟩
  rw [unitInterval1DU0, hxu, hxm, Function.const_apply]
  exact ⟨by linarith, by norm_num, by linarith⟩

/-- Concrete non-vacuity check on `unitInterval1DOpens = (0, 1) ⊂ ℝ¹` with `T = 1`, `lam = 1`,
`u₀(x) = x₀ / 2` (`unitInterval1DU0`), and `m₀ ≡ 1 / 2` (`unitInterval1DM0`). -/
theorem exists_weakSolution_unitInterval :
    ∃ (C_u C_m : ℝ), 0 ≤ C_u ∧ 0 ≤ C_m ∧
      ∃ (u : EvolutionSpace (W1p.valueL (mu := volume) (Omega := unitInterval1DOpens) (p := 2))
          0 1)
        (m : Lp (W1p volume unitInterval1DOpens 2) 2 (volume.restrict (Ioo 0 1)))
        (dm : Lp (Lp ℝ 2 (volume.restrict (unitInterval1DOpens : Set (EuclideanSpace ℝ (Fin 1)))))
          2 (volume.restrict (Ioo 0 1))),
        IsWeakSolution unitInterval1DOpens 1 one_pos 1 unitInterval1DU0 unitInterval1DM0 u m dm ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 1),
          InAdmissibleBox unitInterval1DOpens (W1p.value (EvolutionSpace.value u t))
            (W1p.value (m t))) ∧
        ‖(W1p.gradientL (mu := volume) (Omega := unitInterval1DOpens) (p := 2)).compLp
            (EvolutionSpace.value u)‖ ^ 2 ≤ C_u ∧
        ‖(W1p.gradientL (mu := volume) (Omega := unitInterval1DOpens) (p := 2)).compLp m‖ ^ 2 ≤
          C_m :=
  exists_weakSolution unitInterval1DOpens isLipschitzDomain_unitInterval1DOpens
    Metric.isBounded_ball one_pos one_pos unitInterval1DU0 unitInterval1DM0
    inAdmissibleBox_unitInterval1DInit

end MainTheorem

end Papers.arxiv_2407_11228
end
