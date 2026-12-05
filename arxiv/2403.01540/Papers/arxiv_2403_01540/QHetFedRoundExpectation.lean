/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "A Hierarchical Federated Learning Approach for the Internet of Things",
   arXiv:2403.01540 (v1), https://arxiv.org/abs/2403.01540. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_01540/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ProbabilityTools

/-!
# One-Round Expected Update and Objective Integrability for `QHetFed`

Establishes exact telescoping sum expansions for `qhetFedIntraTraj` and `qhetFedLocalTraj`,
unbiasedness of nested quantizer and stochastic-gradient round updates, the exact expected
one-round parameter update `integral_qhetFedRoundAt_sub`, and integrability of the `L`-smooth
objective along one round of `QHetFed`.

## Main Results

* `Papers.arxiv_2403_01540.qhetFedIntraTraj_eq_sub`,
  `Papers.arxiv_2403_01540.qhetFedLocalTraj_eq_sub`:
  exact finite-sum telescoping expansions of intra-set and local SGD trajectories.
* `Papers.arxiv_2403_01540.integral_qhetFedRoundAt_sub`:
  exact expected one-round update `E[w_{t+1} - w_t]` in terms of intra-set and local exact
  gradients.
* `Papers.arxiv_2403_01540.integrable_loss_qhetFedRoundAt`:
  integrability of `F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)` over `qhetFedRoundMeasure` for
  any `L`-smooth objective `F`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section TelescopingAndExpectation

private lemma memLp_prod_clusterDev {Ω₀ Ω E : Type*} {C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    {P₀ : Measure Ω₀} {P : ∀ l : Fin C, Fin (N l) → Measure Ω}
    [IsProbabilityMeasure P₀] [∀ l n, IsProbabilityMeasure (P l n)]
    [NormedAddCommGroup E]
    (l : Fin C) (n : Fin (N l)) {f : Ω₀ × Ω → E}
    (hf_meas : StronglyMeasurable f) (hf_L2 : MemLp f 2 (P₀.prod (P l n))) :
    StronglyMeasurable (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) ∧
    MemLp (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) 2
      (P₀.prod (Measure.pi fun l' ↦ Measure.pi fun n' ↦ P l' n')) := by
  have hmp := (MeasurePreserving.id P₀).prod (measurePreserving_clusterDevEval N P l n)
  exact ⟨hf_meas.comp_measurable hmp.measurable, hf_L2.comp_measurePreserving hmp⟩

/-- Exact telescoping expansion of `qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l k hk`. -/
theorem qhetFedIntraTraj_eq_sub {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (l : Fin C) (k : ℕ) (hk : k ≤ τ) :
    qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l k hk =
      w₀ - μ • (N l : ℝ)⁻¹ • ∑ i : Fin τ, if i.1 < k then
        ∑ n : Fin (N l), Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l i.1
          (Nat.le_of_lt i.isLt)) (ξIntra l n i)) (uIntra l n i)
      else 0 := by
  induction k with
  | zero =>
    rw [qhetFedIntraTraj_zero]
    simp
  | succ k ih =>
    have hk' : k ≤ τ := Nat.le_of_succ_le hk
    have ihk := ih hk'
    let kFin : Fin τ := ⟨k, hk⟩
    let term : Fin τ → EuclideanSpace ℝ (Fin d) := fun i ↦
      ∑ n : Fin (N l), Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l i.1
        (Nat.le_of_lt i.isLt)) (ξIntra l n i)) (uIntra l n i)
    have hsum_split :
        (∑ i : Fin τ, if i.1 < k + 1 then term i else 0) =
        (∑ i : Fin τ, if i.1 < k then term i else 0) + term kFin := by
      have hpt : ∀ i : Fin τ,
          (if i.1 < k + 1 then term i else 0) =
            (if i.1 < k then term i else 0) + (if i = kFin then term i else 0) := by
        intro i
        by_cases h1 : i.1 < k
        · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
          have h3 : i ≠ kFin := fun h ↦ by subst h; simp [kFin] at h1
          simp [h1, h2, h3]
        · by_cases h2 : i.1 < k + 1
          · have h3 : i = kFin := by ext; simp [kFin]; omega
            subst h3
            simp [h1, h2]
          · have h3 : i ≠ kFin := fun h ↦ by subst h; simp [kFin] at h2
            simp [h1, h2, h3]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    calc qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l (k + 1) hk
        = qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l k hk' -
            μ • (N l : ℝ)⁻¹ • term kFin := rfl
      _ = (w₀ - μ • (N l : ℝ)⁻¹ • ∑ i : Fin τ, if i.1 < k then term i else 0) -
            μ • (N l : ℝ)⁻¹ • term kFin := by rw [ihk]
      _ = w₀ - μ • (N l : ℝ)⁻¹ •
            ((∑ i : Fin τ, if i.1 < k then term i else 0) + term kFin) := by
          rw [smul_add, smul_add, sub_sub]
      _ = w₀ - μ • (N l : ℝ)⁻¹ • ∑ i : Fin τ, if i.1 < k + 1 then term i else 0 := by
          rw [← hsum_split]

/-- Exact telescoping expansion of `qhetFedLocalTraj sg μ γ wStart ξLoc k hk`. -/
theorem qhetFedLocalTraj_eq_sub {d : ℕ} {Ωξ : Type*}
    (sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (γ : ℕ) (wStart : EuclideanSpace ℝ (Fin d))
    (ξLoc : Fin γ → Ωξ) (k : ℕ) (hk : k ≤ γ) :
    qhetFedLocalTraj sg μ γ wStart ξLoc k hk =
      wStart - μ • ∑ j : Fin γ, if j.1 < k then
        sg (qhetFedLocalTraj sg μ γ wStart ξLoc j.1 (Nat.le_of_lt j.isLt)) (ξLoc j)
      else 0 := by
  induction k with
  | zero =>
    rw [qhetFedLocalTraj_zero]
    simp
  | succ k ih =>
    have hk' : k ≤ γ := Nat.le_of_succ_le hk
    have ihk := ih hk'
    let kFin : Fin γ := ⟨k, hk⟩
    let term : Fin γ → EuclideanSpace ℝ (Fin d) := fun j ↦
      sg (qhetFedLocalTraj sg μ γ wStart ξLoc j.1 (Nat.le_of_lt j.isLt)) (ξLoc j)
    have hsum_split :
        (∑ j : Fin γ, if j.1 < k + 1 then term j else 0) =
        (∑ j : Fin γ, if j.1 < k then term j else 0) + term kFin := by
      have hpt : ∀ j : Fin γ,
          (if j.1 < k + 1 then term j else 0) =
            (if j.1 < k then term j else 0) + (if j = kFin then term j else 0) := by
        intro j
        by_cases h1 : j.1 < k
        · have h2 : j.1 < k + 1 := Nat.lt_succ_of_lt h1
          have h3 : j ≠ kFin := fun h ↦ by subst h; simp [kFin] at h1
          simp [h1, h2, h3]
        · by_cases h2 : j.1 < k + 1
          · have h3 : j = kFin := by ext; simp [kFin]; omega
            subst h3
            simp [h1, h2]
          · have h3 : j ≠ kFin := fun h ↦ by subst h; simp [kFin] at h2
            simp [h1, h2, h3]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    calc qhetFedLocalTraj sg μ γ wStart ξLoc (k + 1) hk
        = qhetFedLocalTraj sg μ γ wStart ξLoc k hk' - μ • term kFin := rfl
      _ = (wStart - μ • ∑ j : Fin γ, if j.1 < k then term j else 0) - μ • term kFin := by
          rw [ihk]
      _ = wStart - μ • ((∑ j : Fin γ, if j.1 < k then term j else 0) + term kFin) := by
          rw [smul_add, sub_sub]
      _ = wStart - μ • ∑ j : Fin γ, if j.1 < k + 1 then term j else 0 := by
          rw [← hsum_split]

/-- Terminal `τ`-step intra-set model deviation `w_τ^l - w_0`. -/
theorem qhetFedIntraTraj_tau_sub {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (l : Fin C) :
    qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l τ le_rfl - w₀ =
      -(μ • (N l : ℝ)⁻¹ • ∑ i : Fin τ, ∑ n : Fin (N l),
        Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀ ξIntra uIntra l i.1
          (Nat.le_of_lt i.isLt)) (ξIntra l n i)) (uIntra l n i)) := by
  rw [qhetFedIntraTraj_eq_sub sg Q₁ μ τ w₀ ξIntra uIntra l τ le_rfl, sub_sub_cancel_left]
  simp only [Fin.isLt, ↓reduceIte]

/-- Terminal `γ`-step local model deviation `w_{n,τ,γ}^l - wStart`. -/
theorem qhetFedLocalTraj_gamma_sub {d : ℕ} {Ωξ : Type*}
    (sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (γ : ℕ) (wStart : EuclideanSpace ℝ (Fin d))
    (ξLoc : Fin γ → Ωξ) :
    qhetFedLocalTraj sg μ γ wStart ξLoc γ le_rfl - wStart =
      -(μ • ∑ j : Fin γ,
        sg (qhetFedLocalTraj sg μ γ wStart ξLoc j.1 (Nat.le_of_lt j.isLt)) (ξLoc j)) := by
  rw [qhetFedLocalTraj_eq_sub sg μ γ wStart ξLoc γ le_rfl, sub_sub_cancel_left]
  simp only [Fin.isLt, ↓reduceIte]

private lemma integral_quantizer_weighted_sum {Ω₀ ΩQ ι : Type*} [Fintype ι]
    {mΩ₀ : MeasurableSpace Ω₀} {mΩQ : MeasurableSpace ΩQ}
    {P₀ : Measure Ω₀} {PQ : Measure ΩQ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure PQ]
    {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hQ : IsUnbiasedQuantizer PQ Q q)
    (B : Ω₀ → EuclideanSpace ℝ (Fin d)) (hB : MemLp B 2 P₀)
    (X : ι → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hX_meas : ∀ i, StronglyMeasurable (X i)) (hX : ∀ i, MemLp (X i) 2 P₀)
    (c : ι → ℝ) :
    ∫ z : Ω₀ × (ι → ΩQ),
      (B z.1 + ∑ i : ι, c i • Q (X i z.1) (z.2 i))
        ∂(P₀.prod (Measure.pi fun _ : ι ↦ PQ)) =
    ∫ ω₀ : Ω₀, (B ω₀ + ∑ i : ι, c i • X i ω₀) ∂P₀ := by
  let PU := Measure.pi fun _ : ι ↦ PQ
  have hQ_comp : ∀ i : ι,
      MemLp (fun z : Ω₀ × (ι → ΩQ) ↦ c i • Q (X i z.1) (z.2 i)) 2 (P₀.prod PU) := by
    intro i
    obtain ⟨_, hq_L2⟩ := memLp_quantizer_comp hQ (hX_meas i) (hX i)
    have hmp : MeasurePreserving (fun z : Ω₀ × (ι → ΩQ) ↦ (z.1, z.2 i))
        (P₀.prod PU) (P₀.prod PQ) :=
      (MeasurePreserving.id P₀).prod (measurePreserving_eval (fun _ : ι ↦ PQ) i)
    exact (hq_L2.comp_measurePreserving hmp).const_smul (c i)
  have hf_int : Integrable (fun z : Ω₀ × (ι → ΩQ) ↦
      B z.1 + ∑ i : ι, c i • Q (X i z.1) (z.2 i)) (P₀.prod PU) :=
    ((hB.comp_fst PU).add (memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ hQ_comp i)).integrable
      one_le_two
  rw [integral_prod _ hf_int]
  refine integral_congr_ae (Eventually.of_forall fun ω₀ ↦ ?_)
  have hint_i : ∀ i : ι, Integrable (fun u : ι → ΩQ ↦ c i • Q (X i ω₀) (u i)) PU := by
    intro i
    have hmp := measurePreserving_eval (fun _ : ι ↦ PQ) i
    exact (hmp.integrable_comp_of_integrable (hQ.2.2.1 (X i ω₀))).smul (c i)
  have hint_sum : Integrable (fun u : ι → ΩQ ↦ ∑ i : ι, c i • Q (X i ω₀) (u i)) PU :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  dsimp only
  rw [integral_add (integrable_const (B ω₀)) hint_sum, integral_const,
    integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp only [probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp := measurePreserving_eval (fun _ : ι ↦ PQ) i
  have hmeas_q : StronglyMeasurable (Q (X i ω₀)) :=
    hQ.2.1.comp_measurable (measurable_const.prodMk measurable_id)
  rw [integral_smul]
  change c i • ∫ u : ι → ΩQ, Q (X i ω₀) (u i) ∂PU = c i • X i ω₀
  rw [← integral_map hmp.measurable.aemeasurable
    (hmp.map_eq ▸ hmeas_q.aestronglyMeasurable), hmp.map_eq, hQ.2.2.2.2.1 (X i ω₀)]

private lemma integral_cluster_quantizer_avg {C : ℕ} (N : Fin C → ℕ)
    {ΩQ₁ : Type*} [MeasurableSpace ΩQ₁] (PQ₁ : Measure ΩQ₁) [IsProbabilityMeasure PQ₁]
    {d : ℕ} {Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)} {q₁ : ℝ}
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (l : Fin C)
    (Y : Fin (N l) → EuclideanSpace ℝ (Fin d)) :
    ∫ uInter : (∀ l' : Fin C, Fin (N l') → ΩQ₁),
      (N l : ℝ)⁻¹ • ∑ n : Fin (N l), Q₁ (Y n) (uInter l n)
      ∂(Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁) =
    (N l : ℝ)⁻¹ • ∑ n : Fin (N l), Y n := by
  let PUInter := Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
  have hint_n : ∀ n : Fin (N l),
      Integrable (fun uInter : ∀ l' : Fin C, Fin (N l') → ΩQ₁ ↦ Q₁ (Y n) (uInter l n))
        PUInter := fun n ↦
    (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n).integrable_comp_of_integrable
      (hQ₁.2.2.1 (Y n))
  rw [integral_smul, integral_finsetSum Finset.univ fun n _ ↦ hint_n n]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmp := measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n
  have hmeas_q : StronglyMeasurable (Q₁ (Y n)) :=
    hQ₁.2.1.comp_measurable (measurable_const.prodMk measurable_id)
  rw [← integral_map hmp.measurable.aemeasurable
    (hmp.map_eq ▸ hmeas_q.aestronglyMeasurable), hmp.map_eq, hQ₁.2.2.2.2.1 (Y n)]

/-- Step `i` quantized stochastic gradient is `MemLp 2` and has unbiased expectation `g l n`. -/
theorem intra_step_memLp_and_integral {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (m : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C) (n : Fin (N l))
    (i : Fin (m + 1)) :
    MemLp (fun ωIntra : Fin (m + 1) → IntraStepSpace C N Ωξ ΩQ₁ ↦
      Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt)) ((ωIntra i).1 l n)) ((ωIntra i).2 l n)) 2
      (Measure.pi fun _ : Fin (m + 1) ↦ intraStepMeasure N Pξ PQ₁) ∧
    ∫ ωIntra : Fin (m + 1) → IntraStepSpace C N Ωξ ΩQ₁,
      Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt)) ((ωIntra i).1 l n)) ((ωIntra i).2 l n)
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ intraStepMeasure N Pξ PQ₁) =
    ∫ ωIntra : Fin (m + 1) → IntraStepSpace C N Ωξ ΩQ₁,
      g l n (qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt))
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ intraStepMeasure N Pξ PQ₁) := by
  let PIntra := Measure.pi fun _ : Fin (m + 1) ↦ intraStepMeasure N Pξ PQ₁
  let X : (Fin (m + 1) → IntraStepSpace C N Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
      (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
      l i.1 (Nat.le_of_lt i.isLt)
  obtain ⟨hAll_meas, hAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) w₀ i.1 (Nat.le_of_lt i.isLt)
  have hX_meas : StronglyMeasurable X := (continuous_apply l).comp_stronglyMeasurable hAll_meas
  have hX_L2 : MemLp X 2 PIntra :=
    hAll_L2.mono hX_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l' i.1 (Nat.le_of_lt i.isLt)) l)
  have hX_indep : ∀ ωIntra step, X (Function.update ωIntra i step) = X ωIntra := by
    intro ωIntra step
    have hfun := qhetFedIntraTraj_indep sg Q₁ μ (m + 1) w₀ i.1 (Nat.le_of_lt i.isLt)
      (Function.update ωIntra i step) ωIntra fun r hr ↦
      Function.update_of_ne (Fin.ne_of_lt hr) step ωIntra
    exact congrFun hfun l
  let K : EuclideanSpace ℝ (Fin d) → IntraStepSpace C N Ωξ ΩQ₁ → EuclideanSpace ℝ (Fin d) :=
    fun w step ↦ Q₁ (sg l n w (step.1 l n)) (step.2 l n)
  have hK_meas : StronglyMeasurable (Function.uncurry K) := by
    have h1 : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × IntraStepSpace C N Ωξ ΩQ₁ ↦
        sg l n p.1 (p.2.1 l n)) :=
      (hsg l n).2.1.comp_measurable
        (measurable_fst.prodMk
          ((measurable_pi_apply n).comp
            ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))))
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × IntraStepSpace C N Ωξ ΩQ₁ ↦
        p.2.2 l n) :=
      (measurable_pi_apply n).comp
        ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))
    exact hQ₁.2.1.comp_measurable (h1.measurable.prodMk h2)
  have hmpStep : MeasurePreserving
      (fun step : IntraStepSpace C N Ωξ ΩQ₁ ↦ (step.1 l n, step.2 l n))
      (intraStepMeasure N Pξ PQ₁) ((Pξ l n).prod PQ₁) :=
    (measurePreserving_clusterDevEval N Pξ l n).prod
      (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
  have hK_L2 : ∀ w, MemLp (K w) 2 (intraStepMeasure N Pξ PQ₁) := by
    intro w
    have h1 := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ (hsg l n)
      (hg_lip l n) stronglyMeasurable_const (memLp_const w)).2
    have h2 : MemLp (fun z : Ωξ × ΩQ₁ ↦ Q₁ (sg l n w z.1) z.2) 2 ((Pξ l n).prod PQ₁) := by
      have hm : Measurable (fun z : Ωξ × ΩQ₁ ↦ ((), z)) := measurable_const.prodMk measurable_id
      have hmp1 : MeasurePreserving (fun z : Ωξ × ΩQ₁ ↦ ((), z))
          ((Pξ l n).prod PQ₁) ((Measure.dirac ()).prod ((Pξ l n).prod PQ₁)) := by
        refine ⟨hm, ?_⟩
        ext s hs
        rw [Measure.map_apply hm hs, Measure.prod_apply hs, lintegral_dirac]
      exact h1.comp_measurePreserving hmp1
    exact h2.comp_measurePreserving hmpStep
  let a₀ : ℝ := (1 + q₁) * (2 * ‖g l n 0‖ ^ 2 + varBound)
  let b₀ : ℝ := (1 + q₁) * (2 * L ^ 2)
  have ha₀ : 0 ≤ a₀ := by have := hQ₁.1; have := (hsg l n).1; positivity
  have hb₀ : 0 ≤ b₀ := by have := hQ₁.1; positivity
  have hK_bound : ∀ w, ∫ step, ‖K w step‖ ^ 2 ∂(intraStepMeasure N Pξ PQ₁) ≤ a₀ + b₀ * ‖w‖ ^ 2 := by
    intro w
    have hsq_int : Integrable
        (fun z : Ωξ × ΩQ₁ ↦ ‖Q₁ (sg l n w z.1) z.2‖ ^ 2) ((Pξ l n).prod PQ₁) := by
      have h1 := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ (hsg l n)
        (hg_lip l n) stronglyMeasurable_const (memLp_const w)).2
      have hm : Measurable (fun z : Ωξ × ΩQ₁ ↦ ((), z)) := measurable_const.prodMk measurable_id
      have hmp1 : MeasurePreserving (fun z : Ωξ × ΩQ₁ ↦ ((), z))
          ((Pξ l n).prod PQ₁) ((Measure.dirac ()).prod ((Pξ l n).prod PQ₁)) := by
        refine ⟨hm, ?_⟩
        ext s hs
        rw [Measure.map_apply hm hs, Measure.prod_apply hs, lintegral_dirac]
      exact (h1.comp_measurePreserving hmp1).integrable_norm_pow (by norm_num)
    have heq_map :
        ∫ step : IntraStepSpace C N Ωξ ΩQ₁, ‖K w step‖ ^ 2 ∂(intraStepMeasure N Pξ PQ₁) =
        ∫ z : Ωξ × ΩQ₁, ‖Q₁ (sg l n w z.1) z.2‖ ^ 2 ∂((Pξ l n).prod PQ₁) := by
      rw [← hmpStep.map_eq, integral_map hmpStep.measurable.aemeasurable
        (hmpStep.map_eq ▸ hsq_int.aestronglyMeasurable)]
    rw [heq_map, integral_prod _ hsq_int]
    have hint_R : Integrable (fun ξ : Ωξ ↦ (1 + q₁) * ‖sg l n w ξ‖ ^ 2) (Pξ l n) :=
      ((memLp_and_sq_norm_stochGrad (hsg l n) w).1.integrable_norm_pow (by norm_num)).const_mul _
    have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
    have h1 : ‖g l n w‖ ≤ ‖g l n 0‖ + ‖g l n w - g l n 0‖ := by
      simpa using norm_add_le (g l n 0) (g l n w - g l n 0)
    have h2 : ‖g l n w - g l n 0‖ ≤ L * ‖w‖ := by simpa using hg_lip l n w 0
    have h3 : ‖g l n w‖ ≤ ‖g l n 0‖ + L * ‖w‖ := h1.trans (add_le_add le_rfl h2)
    have h4 : ‖g l n w‖ ^ 2 ≤ (‖g l n 0‖ + L * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have hgw : ‖g l n w‖ ^ 2 ≤ 2 * ‖g l n 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g l n 0‖ - L * ‖w‖)]
    calc ∫ ξ : Ωξ, ∫ u : ΩQ₁, ‖Q₁ (sg l n w ξ) u‖ ^ 2 ∂PQ₁ ∂(Pξ l n)
        ≤ ∫ ξ : Ωξ, (1 + q₁) * ‖sg l n w ξ‖ ^ 2 ∂(Pξ l n) :=
          integral_mono hsq_int.integral_prod_left hint_R
            fun ξ ↦ (memLp_and_sq_norm_quantizer hQ₁ (sg l n w ξ)).2
      _ = (1 + q₁) * ∫ ξ : Ωξ, ‖sg l n w ξ‖ ^ 2 ∂(Pξ l n) := integral_const_mul _ _
      _ ≤ (1 + q₁) * (‖g l n w‖ ^ 2 + varBound) :=
          mul_le_mul_of_nonneg_left (memLp_and_sq_norm_stochGrad (hsg l n) w).2 h1q
      _ ≤ a₀ + b₀ * ‖w‖ ^ 2 := by
          dsimp only [a₀, b₀]
          nlinarith
  have hcomp := memLp_comp_fin_step i hX_meas hX_L2 hX_indep hK_meas
    (fun w ↦ (hK_L2 w).integrable_norm_pow (by norm_num)) ha₀ hb₀ hK_bound
  refine ⟨hcomp.2, ?_⟩
  have hmean : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫ step : IntraStepSpace C N Ωξ ΩQ₁, K w step ∂(intraStepMeasure N Pξ PQ₁) = g l n w := by
    intro w
    have hint_k : Integrable (fun z : Ωξ × ΩQ₁ ↦ Q₁ (sg l n w z.1) z.2) ((Pξ l n).prod PQ₁) := by
      have h1 := (memLp_quantized_stochGrad_comp (P₀ := Measure.dirac ()) hQ₁ (hsg l n)
        (hg_lip l n) stronglyMeasurable_const (memLp_const w)).2
      have hm : Measurable (fun z : Ωξ × ΩQ₁ ↦ ((), z)) := measurable_const.prodMk measurable_id
      have hmp1 : MeasurePreserving (fun z : Ωξ × ΩQ₁ ↦ ((), z))
          ((Pξ l n).prod PQ₁) ((Measure.dirac ()).prod ((Pξ l n).prod PQ₁)) := by
        refine ⟨hm, ?_⟩
        ext s hs
        rw [Measure.map_apply hm hs, Measure.prod_apply hs, lintegral_dirac]
      exact (h1.comp_measurePreserving hmp1).integrable one_le_two
    have heq_map :
        ∫ step : IntraStepSpace C N Ωξ ΩQ₁, K w step ∂(intraStepMeasure N Pξ PQ₁) =
        ∫ z : Ωξ × ΩQ₁, Q₁ (sg l n w z.1) z.2 ∂((Pξ l n).prod PQ₁) := by
      rw [← hmpStep.map_eq, integral_map hmpStep.measurable.aemeasurable
        (hmpStep.map_eq ▸ hint_k.aestronglyMeasurable)]
    rw [heq_map, integral_prod _ hint_k]
    simp_rw [hQ₁.2.2.2.2.1]
    exact (hsg l n).2.2.2.2.1 w
  exact integral_comp_fin_step i hX_indep (hcomp.2.integrable one_le_two) hmean

private lemma local_step_memLp_and_integral {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    (Pξ : Measure Ωξ) [IsProbabilityMeasure Pξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (m : ℕ) (wStart : EuclideanSpace ℝ (Fin d)) (j : Fin (m + 1)) :
    MemLp (fun ξLoc : Fin (m + 1) → Ωξ ↦
      sg (qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 (Nat.le_of_lt j.isLt)) (ξLoc j)) 2
      (Measure.pi fun _ : Fin (m + 1) ↦ Pξ) ∧
    ∫ ξLoc : Fin (m + 1) → Ωξ,
      sg (qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 (Nat.le_of_lt j.isLt)) (ξLoc j)
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ Pξ) =
    ∫ ξLoc : Fin (m + 1) → Ωξ,
      g (qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 (Nat.le_of_lt j.isLt))
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ Pξ) := by
  let PPi := Measure.pi fun _ : Fin (m + 1) ↦ Pξ
  let X : (Fin (m + 1) → Ωξ) → EuclideanSpace ℝ (Fin d) :=
    fun ξLoc ↦ qhetFedLocalTraj sg μ (m + 1) wStart ξLoc j.1 (Nat.le_of_lt j.isLt)
  obtain ⟨hX_meas, hX_L2⟩ := memLp_qhetFedLocalTraj Pξ hsg hg_lip μ (m + 1) wStart j.1
    (Nat.le_of_lt j.isLt)
  have hX_indep : ∀ ξLoc u, X (Function.update ξLoc j u) = X ξLoc := fun ξLoc u ↦
    qhetFedLocalTraj_indep sg μ (m + 1) wStart j.1 (Nat.le_of_lt j.isLt) _ _ fun p hp ↦
      Function.update_of_ne (Fin.ne_of_lt hp) u ξLoc
  let a₀ : ℝ := 2 * ‖g 0‖ ^ 2 + varBound
  let b₀ : ℝ := 2 * L ^ 2
  have ha₀ : 0 ≤ a₀ := by have := hsg.1; positivity
  have hb₀ : 0 ≤ b₀ := by positivity
  have hK_bound : ∀ w, ∫ ξ, ‖sg w ξ‖ ^ 2 ∂Pξ ≤ a₀ + b₀ * ‖w‖ ^ 2 := by
    intro w
    have h1 : ‖g w‖ ≤ ‖g 0‖ + ‖g w - g 0‖ := by simpa using norm_add_le (g 0) (g w - g 0)
    have h2 : ‖g w - g 0‖ ≤ L * ‖w‖ := by simpa using hg_lip w 0
    have h3 : ‖g w‖ ≤ ‖g 0‖ + L * ‖w‖ := h1.trans (add_le_add le_rfl h2)
    have h4 : ‖g w‖ ^ 2 ≤ (‖g 0‖ + L * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have hgw : ‖g w‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g 0‖ - L * ‖w‖)]
    dsimp only [a₀, b₀]
    linarith [(memLp_and_sq_norm_stochGrad hsg w).2]
  have hcomp := memLp_comp_fin_step j hX_meas hX_L2 hX_indep hsg.2.1
    (fun w ↦ (memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow (by norm_num))
    ha₀ hb₀ hK_bound
  refine ⟨hcomp.2, ?_⟩
  exact integral_comp_fin_step j hX_indep (hcomp.2.integrable one_le_two) (hsg.2.2.2.2.1)

/-- Step `j` local stochastic gradient is `MemLp 2` on the intra-set and local batch product. -/
theorem local_step_batch_memLp {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ m : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (l : Fin C) (n : Fin (N l)) (j : Fin (m + 1)) :
    MemLp (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
      (Fin (m + 1) → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
      sg l n (qhetFedLocalTraj (sg l n) μ (m + 1)
        (qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l τ le_rfl)
        (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)) 2
      ((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
        (Measure.pi fun _ : Fin (m + 1) ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) := by
  let ΩIntra := Fin τ → IntraStepSpace C N Ωξ ΩQ₁
  let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let ΩStep := ∀ l' : Fin C, Fin (N l') → Ωξ
  let PStep : Measure ΩStep := Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PBatch : Measure (Fin (m + 1) → ΩStep) := Measure.pi fun _ : Fin (m + 1) ↦ PStep
  let PRest : Measure (Fin m → ΩStep) := Measure.pi fun _ : Fin m ↦ PStep
  let wTau : ΩIntra → EuclideanSpace ℝ (Fin d) := fun ωIntra ↦
    qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l τ le_rfl
  obtain ⟨hwAll_meas, hwAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hwTau_meas : StronglyMeasurable wTau :=
    (continuous_apply l).comp_stronglyMeasurable hwAll_meas
  have hwTau_L2 : MemLp wTau 2 PIntra :=
    hwAll_L2.mono hwTau_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l' τ le_rfl) l)
  obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
    μ (m + 1) j.1 (Nat.le_of_lt j.isLt) hwTau_meas hwTau_L2
  have hmp_batch : MeasurePreserving
      (fun (b : Fin (m + 1) → ΩStep) (p : Fin (m + 1)) ↦ b p l n)
      PBatch (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n) :=
    measurePreserving_pi
      (μ := fun _ : Fin (m + 1) ↦ PStep)
      (ν := fun _ : Fin (m + 1) ↦ Pξ l n)
      (f := fun _ b ↦ b l n)
      (hf := fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
  have hmp_base : MeasurePreserving
      (fun z : ΩIntra × (Fin (m + 1) → ΩStep) ↦ (z.1, fun p : Fin (m + 1) ↦ z.2 p l n))
      (PIntra.prod PBatch) (PIntra.prod (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n)) :=
    (MeasurePreserving.id PIntra).prod hmp_batch
  let XFull : ΩIntra × (Fin (m + 1) → ΩStep) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ qhetFedLocalTraj (sg l n) μ (m + 1) (wTau z.1) (fun p ↦ z.2 p l n) j.1
      (Nat.le_of_lt j.isLt)
  have hXFull_meas : StronglyMeasurable XFull := hloc_meas.comp_measurable hmp_base.measurable
  have hXFull_L2 : MemLp XFull 2 (PIntra.prod PBatch) := hloc_L2.comp_measurePreserving hmp_base
  let ePi := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ΩStep) j).trans
    MeasurableEquiv.prodComm
  have hmpPi : MeasurePreserving ePi PBatch (PRest.prod PStep) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ PStep) j).trans
      Measure.measurePreserving_swap
  let eAll := ((MeasurableEquiv.refl ΩIntra).prodCongr ePi).trans
    (@MeasurableEquiv.prodAssoc ΩIntra (Fin m → ΩStep) ΩStep _ _ _).symm
  have hmpAll : MeasurePreserving eAll
      (PIntra.prod PBatch) ((PIntra.prod PRest).prod PStep) :=
    ((MeasurePreserving.id PIntra).prod hmpPi).trans
      (measurePreserving_prodAssoc PIntra PRest PStep).symm
  obtain ⟨step₀⟩ := nonempty_of_prob PStep
  let XBase : ΩIntra × (Fin m → ΩStep) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ XFull (q.1, j.insertNth (α := fun _ ↦ ΩStep) step₀ q.2)
  have hXBase_meas : StronglyMeasurable XBase := by
    have hins : Measurable (fun bRest : Fin m → ΩStep ↦
        j.insertNth (α := fun _ ↦ ΩStep) step₀ bRest) := by
      rw [measurable_pi_iff]
      intro r
      by_cases hr : r = j
      · subst hr; simp
      · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hr
        simpa [Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStep)] using measurable_pi_apply p
    exact hXFull_meas.comp_measurable (measurable_id.prodMap hins)
  have hXBase_eq : ∀ (ωIntra : ΩIntra) (bRest : Fin m → ΩStep) (stepJ : ΩStep),
      XFull (ωIntra, j.insertNth (α := fun _ ↦ ΩStep) stepJ bRest) =
        XBase (ωIntra, bRest) := by
    intro ωIntra bRest stepJ
    refine qhetFedLocalTraj_indep (sg l n) μ (m + 1) (wTau ωIntra) j.1
      (Nat.le_of_lt j.isLt) _ _ fun p hp ↦ ?_
    have hp_ne : p ≠ j := Fin.ne_of_lt hp
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hp_ne
    simp [Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStep)]
  have hXBase_L2 : MemLp XBase 2 (PIntra.prod PRest) := by
    have hprod : MemLp (fun w : (ΩIntra × (Fin m → ΩStep)) × ΩStep ↦ XFull (eAll.symm w)) 2
        ((PIntra.prod PRest).prod PStep) :=
      hXFull_L2.comp_measurePreserving hmpAll.symm
    have hrew : (fun w : (ΩIntra × (Fin m → ΩStep)) × ΩStep ↦ XFull (eAll.symm w)) =
        fun w : (ΩIntra × (Fin m → ΩStep)) × ΩStep ↦ XBase w.1 := by
      funext ⟨⟨ωIntra, bRest⟩, stepJ⟩
      exact hXBase_eq ωIntra bRest stepJ
    rw [hrew] at hprod
    have hint_sq := (hprod.integrable_norm_pow (by norm_num)).integral_prod_left
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_sq
    exact (memLp_two_iff_integrable_sq_norm hXBase_meas.aestronglyMeasurable).2 hint_sq
  obtain ⟨hsg_meas, hsg_L2⟩ := memLp_stochGrad_comp (P₀ := PIntra.prod PRest) (hsg l n)
    (hg_lip l n) hXBase_meas hXBase_L2
  have hmpStep : MeasurePreserving
      (fun w : (ΩIntra × (Fin m → ΩStep)) × ΩStep ↦ (w.1, w.2 l n))
      ((PIntra.prod PRest).prod PStep) ((PIntra.prod PRest).prod (Pξ l n)) :=
    (MeasurePreserving.id (PIntra.prod PRest)).prod (measurePreserving_clusterDevEval N Pξ l n)
  have hfinal_eq :
      (fun z : ΩIntra × (Fin (m + 1) → ΩStep) ↦
        sg l n (XFull z) (z.2 j l n)) =
      (fun q : (ΩIntra × (Fin m → ΩStep)) × Ωξ ↦ sg l n (XBase q.1) q.2) ∘
        ((fun w : (ΩIntra × (Fin m → ΩStep)) × ΩStep ↦ (w.1, w.2 l n)) ∘ eAll) := by
    funext ⟨ωIntra, b⟩
    change sg l n (XFull (ωIntra, b)) (b j l n) =
      sg l n (XBase (ωIntra, fun r ↦ b (j.succAbove r))) (b j l n)
    congr 1
    have hins_eq : j.insertNth (α := fun _ ↦ ΩStep) (b j) (fun r ↦ b (j.succAbove r)) = b := by
      ext p
      by_cases hp : p = j
      · subst hp; simp
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hp
        simp [Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStep)]
    rw [← hXBase_eq ωIntra (fun r ↦ b (j.succAbove r)) (b j), hins_eq]
  rw [hfinal_eq]
  exact hsg_L2.comp_measurePreserving (hmpStep.comp hmpAll)

/-- Exact expected one-round update `E[w_{t+1} - w_t]` for `QHetFed`. -/
theorem integral_qhetFedRoundAt_sub {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀)
      ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) =
    -(μ • (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, ∑ n : Fin (N l),
      (∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) +
       ∑ j : Fin γ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ∫ ξLoc : Fin γ → Ωξ,
          g l n (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
              l τ le_rfl)
            ξLoc j.1 (Nat.le_of_lt j.isLt))
          ∂(Measure.pi fun _ : Fin γ ↦ Pξ l n)
        ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁))) := by
  let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PUInter := Measure.pi fun l' ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
  let PUCloud := Measure.pi fun _ : Fin C ↦ PQ₂
  let PBase := PIntra.prod PBatch
  let PStage := PBase.prod PUInter
  let wIntra : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) → (l : Fin C) → (k : ℕ) → k ≤ τ →
      EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l k hk ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l k hk
  let wTau : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) → Fin C → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l ↦ wIntra ωIntra l τ le_rfl
  let wLoc : (l : Fin C) → Fin (N l) →
      ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) →
      (k : ℕ) → k ≤ γ → EuclideanSpace ℝ (Fin d) :=
    fun l n z k hk ↦ qhetFedLocalTraj (sg l n) μ γ (wTau z.1 l) (fun p ↦ z.2 p l n) k hk
  let cMod : Fin C →
      ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
      (∀ l' : Fin C, Fin (N l') → ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun l z ↦ wTau z.1.1 l + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
      Q₁ (wLoc l n z.1 γ le_rfl - wTau z.1.1 l) (z.2 l n)
  let eAll :=
    (@MeasurableEquiv.prodAssoc
      (Fin τ → IntraStepSpace C N Ωξ ΩQ₁)
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)
      ((∀ l' : Fin C, Fin (N l') → ΩQ₁) × (Fin C → ΩQ₂))
      _ _ _).symm.trans
    (@MeasurableEquiv.prodAssoc
      ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ))
      (∀ l' : Fin C, Fin (N l') → ΩQ₁)
      (Fin C → ΩQ₂)
      _ _ _).symm
  have hmpAll : MeasurePreserving eAll
      (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) (PStage.prod PUCloud) :=
    (measurePreserving_prodAssoc PIntra PBatch (PUInter.prod PUCloud)).symm.trans
      (measurePreserving_prodAssoc PBase PUInter PUCloud).symm
  obtain ⟨hwAll_meas, hwAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hcMod_L2 : ∀ l : Fin C, StronglyMeasurable (cMod l) ∧ MemLp (cMod l) 2 PStage := by
    intro l
    have hw_meas : StronglyMeasurable (fun ωIntra ↦ wTau ωIntra l) :=
      (continuous_apply l).comp_stronglyMeasurable hwAll_meas
    have hw_L2 : MemLp (fun ωIntra ↦ wTau ωIntra l) 2 PIntra :=
      hwAll_L2.mono hw_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
        norm_le_pi_norm (fun l' : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
          l' τ le_rfl) l)
    have hwBase_meas : StronglyMeasurable
        (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦ wTau z.1 l) :=
      hw_meas.comp_measurable measurable_fst
    have hwBase_L2 := hw_L2.comp_fst PBatch
    have hterm : ∀ n : Fin (N l),
        StronglyMeasurable
          (fun z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
            (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
            Q₁ (wLoc l n z.1 γ le_rfl - wTau z.1.1 l) (z.2 l n)) ∧
        MemLp
          (fun z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
            (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
            Q₁ (wLoc l n z.1 γ le_rfl - wTau z.1.1 l) (z.2 l n)) 2 PStage := by
      intro n
      obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
        μ γ γ le_rfl hw_meas hw_L2
      have hmp_batch : MeasurePreserving
          (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b p l n)
          PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
        measurePreserving_pi
          (μ := fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
          (ν := fun _ : Fin γ ↦ Pξ l n)
          (f := fun _ b ↦ b l n)
          (hf := fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
      have hmp_base : MeasurePreserving
          (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
            (z.1, fun p : Fin γ ↦ z.2 p l n))
          PBase (PIntra.prod (Measure.pi fun _ : Fin γ ↦ Pξ l n)) :=
        (MeasurePreserving.id PIntra).prod hmp_batch
      obtain ⟨hq_meas, hq_L2⟩ := memLp_quantizer_comp hQ₁
        ((hloc_meas.comp_measurable hmp_base.measurable).sub hwBase_meas)
        ((hloc_L2.comp_measurePreserving hmp_base).sub hwBase_L2)
      exact memLp_prod_clusterDev (P₀ := PBase) l n hq_meas hq_L2
    have hsum_meas := Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ (hterm n).1
    have hsum_L2 := memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ (hterm n).2
    exact ⟨(hwBase_meas.comp_measurable measurable_fst).add (hsum_meas.const_smul (N l : ℝ)⁻¹),
      (hwBase_L2.comp_fst PUInter).add (hsum_L2.const_smul (N l : ℝ)⁻¹)⟩
  have hStep1 :
      ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
        (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀)
        ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) =
      ∫ z, (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) • (cMod l z - w₀) ∂PStage := by
    have hrew :
        (fun ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
          qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) =
        (fun q : (((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
            (∀ l' : Fin C, Fin (N l') → ΩQ₁)) × (Fin C → ΩQ₂) ↦
          (0 : EuclideanSpace ℝ (Fin d)) +
            ∑ l : Fin C, ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
              Q₂ (cMod l q.1 - w₀) (q.2 l)) ∘ eAll := by
      funext ⟨ωIntra, ωBatch, uInter, uCloud⟩
      dsimp only [Function.comp_apply, eAll, cMod, wLoc, wTau, wIntra]
      rw [qhetFedRoundAt_def, qhetFedRound_def]
      simp_rw [qhetFedClusterModel_def]
      rw [add_sub_cancel_left, zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul]
      rfl
    have hmem_Q₂ : MemLp (fun ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) 2 (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) :=
      (memLp_qhetFedRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀).2.sub
        (memLp_const w₀)
    rw [hrew] at hmem_Q₂
    have hint_Q₂ : Integrable (fun q : (((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
        (∀ l' : Fin C, Fin (N l') → ΩQ₁)) × (Fin C → ΩQ₂) ↦
        (0 : EuclideanSpace ℝ (Fin d)) +
          ∑ l : Fin C, ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
            Q₂ (cMod l q.1 - w₀) (q.2 l)) (PStage.prod PUCloud) :=
      (hmem_Q₂.comp_measurePreserving hmpAll.symm).integrable one_le_two
    have heq_map :
        ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
          (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀)
          ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) =
        ∫ q, (0 : EuclideanSpace ℝ (Fin d)) +
          ∑ l : Fin C, ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
            Q₂ (cMod l q.1 - w₀) (q.2 l) ∂(PStage.prod PUCloud) := by
      have hmap := integral_map hmpAll.measurable.aemeasurable
        (hmpAll.map_eq ▸ hint_Q₂.aestronglyMeasurable)
      rw [hmpAll.map_eq] at hmap
      rw [hrew]
      exact hmap.symm
    rw [heq_map]
    have hq2 := integral_quantizer_weighted_sum hQ₂
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (memLp_const 0)
      (fun l z ↦ cMod l z - w₀)
      (fun l ↦ (hcMod_L2 l).1.sub stronglyMeasurable_const)
      (fun l ↦ (hcMod_L2 l).2.sub (memLp_const w₀))
      (fun l ↦ (totalDevices N : ℝ)⁻¹ * (N l : ℝ))
    rw [hq2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]
  have hStep2 :
      ∫ z, (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) • (cMod l z - w₀) ∂PStage =
      ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        -(μ • (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, ∑ n : Fin (N l),
          (∑ i : Fin τ, Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
            ((z.1 i).1 l n)) ((z.1 i).2 l n) +
           ∑ j : Fin γ, sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)))
        ∂PBase := by
    have hint_stage : Integrable
        (fun z ↦ (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) • (cMod l z - w₀)) PStage := by
      refine (MemLp.const_smul (memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
        ((hcMod_L2 l).2.sub (memLp_const w₀)).const_smul (N l : ℝ))
        (totalDevices N : ℝ)⁻¹).integrable one_le_two
    rw [integral_prod _ hint_stage]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hint_l : ∀ l : Fin C,
        Integrable (fun uInter ↦ (N l : ℝ) • (cMod l (z, uInter) - w₀)) PUInter := by
      intro l
      have heq_l : (fun uInter : ∀ l' : Fin C, Fin (N l') → ΩQ₁ ↦
          (N l : ℝ) • (cMod l (z, uInter) - w₀)) =
          fun uInter ↦ (N l : ℝ) • ((wTau z.1 l - w₀) +
            (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
              Q₁ (wLoc l n z γ le_rfl - wTau z.1 l) (uInter l n)) := by
        funext uInter
        dsimp only [cMod]
        abel_nf
      rw [heq_l]
      refine Integrable.smul (N l : ℝ) ((integrable_const (wTau z.1 l - w₀)).add
        (Integrable.smul (N l : ℝ)⁻¹ (integrable_finsetSum Finset.univ fun n _ ↦ ?_)))
      exact (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n).integrable_comp_of_integrable
        (hQ₁.2.2.1 (wLoc l n z γ le_rfl - wTau z.1 l))
    dsimp only
    rw [integral_smul, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
    have hinner_l : ∀ l : Fin C,
        ∫ uInter, (N l : ℝ) • (cMod l (z, uInter) - w₀) ∂PUInter =
        -(μ • ∑ n : Fin (N l),
          (∑ i : Fin τ, Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
            ((z.1 i).1 l n)) ((z.1 i).2 l n) +
           ∑ j : Fin γ, sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n))) := by
      intro l
      have hint_avg : Integrable
          (fun uInter ↦ (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
            Q₁ (wLoc l n z γ le_rfl - wTau z.1 l) (uInter l n)) PUInter :=
        Integrable.smul (N l : ℝ)⁻¹ (integrable_finsetSum Finset.univ fun n _ ↦
          (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n).integrable_comp_of_integrable
            (hQ₁.2.2.1 (wLoc l n z γ le_rfl - wTau z.1 l)))
      have hcmod_rew : (fun uInter ↦ cMod l (z, uInter) - w₀) =
          fun uInter ↦ (wTau z.1 l - w₀) + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
            Q₁ (wLoc l n z γ le_rfl - wTau z.1 l) (uInter l n) := by
        funext uInter
        dsimp only [cMod]
        abel_nf
      rw [integral_smul]
      simp_rw [hcmod_rew]
      rw [integral_add (integrable_const _) hint_avg, integral_const,
        integral_cluster_quantizer_avg N PQ₁ hQ₁ l (fun n ↦ wLoc l n z γ le_rfl - wTau z.1 l)]
      simp only [probReal_univ, one_smul]
      have hNl_ne : (N l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN l).ne'
      have hTau_eq : (N l : ℝ) • (wTau z.1 l - w₀) =
          -(μ • ∑ n : Fin (N l), ∑ i : Fin τ,
            Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
              ((z.1 i).1 l n)) ((z.1 i).2 l n)) := by
        dsimp only [wTau, wIntra]
        rw [qhetFedIntraTraj_tau_sub, smul_neg, smul_comm (N l : ℝ) μ,
          smul_smul (N l : ℝ), mul_inv_cancel₀ hNl_ne, one_smul,
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hLoc_eq : (N l : ℝ) • ((N l : ℝ)⁻¹ • ∑ n : Fin (N l),
            (wLoc l n z γ le_rfl - wTau z.1 l)) =
          -(μ • ∑ n : Fin (N l), ∑ j : Fin γ,
            sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)) := by
        rw [smul_smul, mul_inv_cancel₀ hNl_ne, one_smul]
        have hpt_n : ∀ n : Fin (N l), wLoc l n z γ le_rfl - wTau z.1 l =
            -(μ • ∑ j : Fin γ, sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)) :=
          fun n ↦ qhetFedLocalTraj_gamma_sub (sg l n) μ γ (wTau z.1 l) (fun p ↦ z.2 p l n)
        simp_rw [hpt_n, Finset.sum_neg_distrib, ← Finset.smul_sum]
      rw [smul_add, hTau_eq, hLoc_eq, ← neg_add, ← smul_add, ← Finset.sum_add_distrib]
    simp_rw [hinner_l, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_neg,
      smul_comm (totalDevices N : ℝ)⁻¹ μ]
  rw [hStep1, hStep2]
  have hint_intra : ∀ l : Fin C, ∀ n : Fin (N l), ∀ i : Fin τ,
      Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
          ((z.1 i).1 l n)) ((z.1 i).2 l n)) PBase := by
    intro l n i
    cases τ with
    | zero => exact Fin.elim0 i
    | succ m =>
      have h1 := (intra_step_memLp_and_integral Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ m w₀ l n i).1
      exact (h1.comp_fst PBatch).integrable one_le_two
  have hint_loc : ∀ l : Fin C, ∀ n : Fin (N l), ∀ j : Fin γ,
      Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)) PBase := by
    intro l n j
    cases γ with
    | zero => exact Fin.elim0 j
    | succ m =>
      exact (local_step_batch_memLp Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ m w₀ l n j).integrable
        one_le_two
  have hsum_all :
      ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        (∑ l : Fin C, ∑ n : Fin (N l),
          (∑ i : Fin τ, Q₁ (sg l n (wIntra a.1 l i.1 (Nat.le_of_lt i.isLt))
            ((a.1 i).1 l n)) ((a.1 i).2 l n) +
           ∑ j : Fin γ, sg l n (wLoc l n a j.1 (Nat.le_of_lt j.isLt)) (a.2 j l n)))
        ∂PBase =
      ∑ l : Fin C, ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        (∑ n : Fin (N l),
          (∑ i : Fin τ, Q₁ (sg l n (wIntra a.1 l i.1 (Nat.le_of_lt i.isLt))
            ((a.1 i).1 l n)) ((a.1 i).2 l n) +
           ∑ j : Fin γ, sg l n (wLoc l n a j.1 (Nat.le_of_lt j.isLt)) (a.2 j l n)))
        ∂PBase :=
    integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦
        (integrable_finsetSum Finset.univ fun i _ ↦ hint_intra l n i).add
        (integrable_finsetSum Finset.univ fun j _ ↦ hint_loc l n j)
  rw [integral_neg, integral_smul, integral_smul, hsum_all]
  congr 3
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsum_n :
      ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        (∑ n : Fin (N l),
          (∑ i : Fin τ, Q₁ (sg l n (wIntra a.1 l i.1 (Nat.le_of_lt i.isLt))
            ((a.1 i).1 l n)) ((a.1 i).2 l n) +
           ∑ j : Fin γ, sg l n (wLoc l n a j.1 (Nat.le_of_lt j.isLt)) (a.2 j l n)))
        ∂PBase =
      ∑ n : Fin (N l), ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        (∑ i : Fin τ, Q₁ (sg l n (wIntra a.1 l i.1 (Nat.le_of_lt i.isLt))
          ((a.1 i).1 l n)) ((a.1 i).2 l n) +
         ∑ j : Fin γ, sg l n (wLoc l n a j.1 (Nat.le_of_lt j.isLt)) (a.2 j l n))
        ∂PBase :=
    integral_finsetSum Finset.univ fun n _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_intra l n i).add
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_loc l n j)
  rw [hsum_n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_intra l n i)
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_loc l n j)]
  congr 1
  · have hsum_i :
        ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          (∑ i : Fin τ, Q₁ (sg l n (wIntra a.1 l i.1 (Nat.le_of_lt i.isLt))
            ((a.1 i).1 l n)) ((a.1 i).2 l n)) ∂PBase =
        ∑ i : Fin τ, ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          Q₁ (sg l n (wIntra a.1 l i.1 (Nat.le_of_lt i.isLt))
            ((a.1 i).1 l n)) ((a.1 i).2 l n) ∂PBase :=
      integral_finsetSum Finset.univ fun i _ ↦ hint_intra l n i
    rw [hsum_i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_fun_fst
      (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
          ((ωIntra i).1 l n)) ((ωIntra i).2 l n))]
    simp only [PBatch, probReal_univ, one_smul]
    cases τ with
    | zero => exact Fin.elim0 i
    | succ m => exact (intra_step_memLp_and_integral Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ m w₀ l n i).2
  · have hsum_j :
        ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          (∑ j : Fin γ, sg l n (wLoc l n a j.1 (Nat.le_of_lt j.isLt)) (a.2 j l n))
          ∂PBase =
        ∑ j : Fin γ, ∫ a : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          sg l n (wLoc l n a j.1 (Nat.le_of_lt j.isLt)) (a.2 j l n) ∂PBase :=
      integral_finsetSum Finset.univ fun j _ ↦ hint_loc l n j
    rw [hsum_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_prod _ (hint_loc l n j)]
    refine integral_congr_ae (Eventually.of_forall fun ωIntra ↦ ?_)
    have hmp_batch : MeasurePreserving
        (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b p l n)
        PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
      measurePreserving_pi
        (μ := fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
        (ν := fun _ : Fin γ ↦ Pξ l n)
        (f := fun _ b ↦ b l n)
        (hf := fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
    have heq1 :
        ∫ b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ,
          sg l n (wLoc l n (ωIntra, b) j.1 (Nat.le_of_lt j.isLt)) (b j l n) ∂PBatch =
        ∫ ξLoc : Fin γ → Ωξ,
          sg l n (qhetFedLocalTraj (sg l n) μ γ (wTau ωIntra l) ξLoc j.1
            (Nat.le_of_lt j.isLt)) (ξLoc j)
          ∂(Measure.pi fun _ : Fin γ ↦ Pξ l n) := by
      cases γ with
      | zero => exact Fin.elim0 j
      | succ m =>
        have hint_xi : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            sg l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt)) (ξLoc j))
            (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n) :=
          (local_step_memLp_and_integral (Pξ l n) (hsg l n) (hg_lip l n)
            μ m (wTau ωIntra l) j).1.integrable one_le_two
        rw [← hmp_batch.map_eq, integral_map hmp_batch.measurable.aemeasurable
          (hmp_batch.map_eq ▸ hint_xi.aestronglyMeasurable)]
    refine heq1.trans ?_
    cases γ with
    | zero => exact Fin.elim0 j
    | succ m =>
      exact (local_step_memLp_and_integral (Pξ l n) (hsg l n) (hg_lip l n)
        μ m (wTau ωIntra l) j).2

/-- Integrability of an `L`-smooth objective `F` along one round of `QHetFed`. -/
theorem integrable_loss_qhetFedRoundAt {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {LF : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad LF F gradF)
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
      F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω))
      (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) := by
  let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
  obtain ⟨hw₁_meas, hw₁_L2⟩ := memLp_qhetFedRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hdiff_L2 : MemLp (fun ω ↦ qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) 2 PRound :=
    hw₁_L2.sub (memLp_const w₀)
  have hnorm_int : Integrable (fun ω ↦ ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖) PRound :=
    (hdiff_L2.integrable one_le_two).norm
  have hsq_int : Integrable (fun ω ↦ ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) PRound :=
    hdiff_L2.integrable_norm_pow (by norm_num)
  have hdom : Integrable (fun ω ↦ |F w₀| + ‖gradF w₀‖ * ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ +
      LF / 2 * ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) PRound :=
    ((integrable_const _).add (hnorm_int.const_mul _)).add (hsq_int.const_mul _)
  refine hdom.mono' (hsmoothF.continuous.comp_stronglyMeasurable hw₁_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  let dω := qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀
  have h1 : |F (w₀ + dω) - F w₀ - ⟪gradF w₀, dω⟫_ℝ| ≤ LF / 2 * ‖dω‖ ^ 2 := by
    simpa [dω] using hsmoothF.abs_sub_sub_inner_le w₀ (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
  have h2 : |F (w₀ + dω)| ≤ |F w₀| + |⟪gradF w₀, dω⟫_ℝ| + LF / 2 * ‖dω‖ ^ 2 := by
    have htri := abs_add_le (F (w₀ + dω) - F w₀ - ⟪gradF w₀, dω⟫_ℝ) (F w₀ + ⟪gradF w₀, dω⟫_ℝ)
    have htri2 := abs_add_le (F w₀) ⟪gradF w₀, dω⟫_ℝ
    have heq :
        F (w₀ + dω) - F w₀ - ⟪gradF w₀, dω⟫_ℝ + (F w₀ + ⟪gradF w₀, dω⟫_ℝ) = F (w₀ + dω) := by
      ring
    rw [heq] at htri
    linarith
  have hcs : |⟪gradF w₀, dω⟫_ℝ| ≤ ‖gradF w₀‖ * ‖dω‖ := abs_real_inner_le_norm (gradF w₀) dω
  have hsum : w₀ + dω = qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω := by simp [dω]
  have hsub_dω : w₀ + dω - w₀ = dω := add_sub_cancel_left w₀ dω
  rw [Real.norm_eq_abs, ← hsum, hsub_dω]
  exact h2.trans (add_le_add (add_le_add le_rfl hcs) le_rfl)

end TelescopingAndExpectation

end Papers.arxiv_2403_01540
