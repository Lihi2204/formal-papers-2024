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
public import Papers.arxiv_2403_01540.ProbabilityTools
public import Papers.arxiv_2403_01540.QHetFedMartingale
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.QHetFedRoundExpectation
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stage Martingale Second-Moment Bounds for `QHetFed`

Establishes the intra-set and local-batch stage martingale second-moment bounds
`integral_intra_martingale_sq` and `integral_batch_martingale_sq` for `QHetFed`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section StageMartingales

/-- Cauchy–Schwarz bound for a sum of two finite sums in a normed group. -/
theorem sq_norm_sum_add_sum_le {k₁ k₂ : ℕ} {E : Type*} [NormedAddCommGroup E]
    (u : Fin k₁ → E) (w : Fin k₂ → E) :
    ‖(∑ i : Fin k₁, u i) + (∑ j : Fin k₂, w j)‖ ^ 2 ≤
      ((k₁ : ℝ) + (k₂ : ℝ)) * ((∑ i : Fin k₁, ‖u i‖ ^ 2) + (∑ j : Fin k₂, ‖w j‖ ^ 2)) := by
  have h1 : (∑ x : Fin k₁ ⊕ Fin k₂, Sum.elim u w x) =
      (∑ i : Fin k₁, u i) + (∑ j : Fin k₂, w j) := by rw [Fintype.sum_sum_type]; rfl
  have h2 : (∑ x : Fin k₁ ⊕ Fin k₂, ‖Sum.elim u w x‖ ^ 2) =
      (∑ i : Fin k₁, ‖u i‖ ^ 2) + (∑ j : Fin k₂, ‖w j‖ ^ 2) := by
    rw [Fintype.sum_sum_type]; rfl
  have hcard : (Fintype.card (Fin k₁ ⊕ Fin k₂) : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) := by simp [Nat.cast_add]
  rw [← h1, ← h2, ← hcard]
  exact sq_norm_fintype_sum_le (Sum.elim u w)

private lemma insertNth_succAbove_eq_update {m : ℕ} {Ω : Type*} (kFin : Fin (m + 1)) (u : Ω)
    (ω : Fin (m + 1) → Ω) :
    @Fin.insertNth m (fun _ ↦ Ω) kFin u (fun j ↦ ω (kFin.succAbove j)) =
      Function.update ω kFin u := by
  ext r
  by_cases hr : r = kFin
  · subst hr
    simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
    simp [Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω), Fin.succAbove_ne kFin j]

private lemma pi_norm_sq_le_sum {C : ℕ} {E : Fin C → Type*} [∀ l, NormedAddCommGroup (E l)]
    (v : ∀ l : Fin C, E l) :
    ‖v‖ ^ 2 ≤ ∑ l : Fin C, ‖v l‖ ^ 2 := by
  rcases eq_or_ne C 0 with rfl | hC_ne
  · simp [Subsingleton.elim v 0]
  · have hC_pos : 0 < C := Nat.pos_of_ne_zero hC_ne
    have hnorm_eq : ‖v‖ =
        ((Finset.univ.sup (fun l : Fin C ↦ ‖v l‖₊) : ℝ≥0) : ℝ) :=
      Pi.norm_def v
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      ⟨⟨0, hC_pos⟩, Finset.mem_univ _⟩ (fun l : Fin C ↦ ‖v l‖₊)
    have hsup_eq : Finset.univ.sup (fun l : Fin C ↦ ‖v l‖₊) = ‖v l₀‖₊ := by
      rw [← Finset.sup'_eq_sup ⟨⟨0, hC_pos⟩, Finset.mem_univ _⟩]
      exact hl₀
    rw [hnorm_eq, hsup_eq, coe_nnNorm]
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (‖v l‖)) (Finset.mem_univ l₀)

/-- Swaps cluster-device sums with a truncated step sum over `Fin m`. -/
theorem sum_ite_lt_cluster {C k : ℕ} {N : Fin C → ℕ} {E : Type*} [AddCommMonoid E]
    (m : ℕ) (f : (l : Fin C) → Fin (N l) → Fin m → E) :
    (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin m, if i.1 < k then f l n i else 0) =
    ∑ i : Fin m, if i.1 < k then ∑ l : Fin C, ∑ n : Fin (N l), f l n i else 0 := by
  have h1 : ∀ l : Fin C,
      (∑ n : Fin (N l), ∑ i : Fin m, if i.1 < k then f l n i else 0) =
      ∑ i : Fin m, ∑ n : Fin (N l), if i.1 < k then f l n i else 0 :=
    fun l ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Intra-set stage martingale second-moment and `L^2` bound. -/
theorem integral_intra_martingale_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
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
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (kIntra : ℕ) (hkIntra : kIntra ≤ τ)
    (a : ∀ l : Fin C, Fin (N l) → ℝ) :
    MemLp (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
      ∑ i : Fin τ, if i.1 < kIntra then
        ∑ l : Fin C, ∑ n : Fin (N l), a l n •
          (Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)) ((ωIntra i).1 l n)) ((ωIntra i).2 l n) -
           g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)))
      else 0) 2 (Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) ∧
    ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
      ‖∑ i : Fin τ, if i.1 < kIntra then
        ∑ l : Fin C, ∑ n : Fin (N l), a l n •
          (Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)) ((ωIntra i).1 l n)) ((ωIntra i).2 l n) -
           g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)))
      else 0‖ ^ 2
      ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
        (q₁ * (∑ i : Fin τ, if i.1 < kIntra then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
            ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)
          else 0) +
         (kIntra : ℝ) * (1 + q₁) * varBound) := by
  cases τ with
  | zero =>
    obtain rfl : kIntra = 0 := by omega
    simp
  | succ m =>
    let ΩStepI := IntraStepSpace C N Ωξ ΩQ₁
    let PStepI : Measure ΩStepI := intraStepMeasure N Pξ PQ₁
    let ΩIntra := Fin (m + 1) → ΩStepI
    let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin (m + 1) ↦ PStepI
    let PRest : Measure (Fin m → ΩStepI) := Measure.pi fun _ : Fin m ↦ PStepI
    let wIntra : ΩIntra → (l : Fin C) → (k : ℕ) → k ≤ m + 1 → EuclideanSpace ℝ (Fin d) :=
      fun ωIntra l k hk ↦ qhetFedIntraTraj sg Q₁ μ (m + 1) w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l k hk
    let stepI : Fin (m + 1) → ΩIntra → EuclideanSpace ℝ (Fin d) := fun i ωIntra ↦
      if i.1 < kIntra then
        ∑ l : Fin C, ∑ n : Fin (N l), a l n •
          (Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
            ((ωIntra i).1 l n)) ((ωIntra i).2 l n) -
           g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))
      else 0
    obtain ⟨step₀⟩ := nonempty_of_prob PStepI
    have hStep : ∀ i : Fin (m + 1),
        MemLp (stepI i) 2 PIntra ∧
        (∀ ωIntra : ΩIntra, ∫ x : ΩStepI, stepI i (Function.update ωIntra i x) ∂PStepI = 0) ∧
        ∫ ωIntra : ΩIntra, ‖stepI i ωIntra‖ ^ 2 ∂PIntra ≤
          if i.1 < kIntra then
            ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
              (q₁ * ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
                ∂PIntra + (1 + q₁) * varBound)
          else 0 := by
      intro i
      by_cases hi : i.1 < kIntra
      · let ePi :=
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ΩStepI) i).trans
            MeasurableEquiv.prodComm
        have hmpPi : MeasurePreserving ePi PIntra (PRest.prod PStepI) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ PStepI) i).trans
            Measure.measurePreserving_swap
        let W : (Fin m → ΩStepI) → Fin C → EuclideanSpace ℝ (Fin d) :=
          fun ωRest l ↦ wIntra (i.insertNth step₀ ωRest) l i.1 (Nat.le_of_lt i.isLt)
        have hW_eq : ∀ (ωRest : Fin m → ΩStepI) (x : ΩStepI),
            (fun l : Fin C ↦ wIntra (i.insertNth x ωRest) l i.1 (Nat.le_of_lt i.isLt)) =
            W ωRest := by
          intro ωRest x
          refine qhetFedIntraTraj_indep sg Q₁ μ (m + 1) w₀ i.1 (Nat.le_of_lt i.isLt) _ _
            fun i' hi' ↦ ?_
          have hne : i' ≠ i := Fin.ne_of_lt hi'
          obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
          rw [← hq, Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStepI),
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStepI)]
        have hW_full : ∀ ωIntra : ΩIntra,
            W (fun q ↦ ωIntra (i.succAbove q)) =
              fun l : Fin C ↦ wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) := by
          intro ωIntra
          dsimp only [W]
          rw [insertNth_succAbove_eq_update i step₀ ωIntra]
          exact qhetFedIntraTraj_indep sg Q₁ μ (m + 1) w₀ i.1 (Nat.le_of_lt i.isLt) _ _
            fun i' hi' ↦ Function.update_of_ne (Fin.ne_of_lt hi') step₀ ωIntra
        have hW_meas : StronglyMeasurable W := by
          have hins : Measurable (fun ωRest : Fin m → ΩStepI ↦
              @Fin.insertNth m (fun _ ↦ ΩStepI) i step₀ ωRest) := by
            rw [measurable_pi_iff]
            intro p
            by_cases hp : p = i
            · subst hp; simp
            · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
              simpa [Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStepI)] using
                measurable_pi_apply q
          obtain ⟨hAll_meas, _⟩ := memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) w₀
            i.1 (Nat.le_of_lt i.isLt)
          exact hAll_meas.comp_measurable hins
        have hW_L2 : MemLp W 2 PRest := by
          obtain ⟨_, hAll_L2⟩ := memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ (m + 1) w₀
            i.1 (Nat.le_of_lt i.isLt)
          have hprod_L2 : MemLp
              (fun q : (Fin m → ΩStepI) × ΩStepI ↦
                fun l : Fin C ↦ wIntra (ePi.symm q) l i.1 (Nat.le_of_lt i.isLt))
              2 (PRest.prod PStepI) :=
            hAll_L2.comp_measurePreserving hmpPi.symm
          have hrew :
              (fun q : (Fin m → ΩStepI) × ΩStepI ↦
                fun l : Fin C ↦ wIntra (ePi.symm q) l i.1 (Nat.le_of_lt i.isLt)) =
              fun q : (Fin m → ΩStepI) × ΩStepI ↦ W q.1 := by
            funext ⟨ωRest, x⟩
            exact hW_eq ωRest x
          rw [hrew] at hprod_L2
          have hint_sq := (hprod_L2.integrable_norm_pow (by norm_num)).integral_prod_left
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_sq
          exact (memLp_two_iff_integrable_sq_norm hW_meas.aestronglyMeasurable).2 hint_sq
        obtain ⟨hstep_L2, hstep_bound⟩ := integral_intraStep_weighted_diff_sq Pξ PQ₁ Q₁ hsg hQ₁
          hg_lip hW_meas hW_L2 a
        have hstep_rew : stepI i =
            (fun q : (Fin m → ΩStepI) × ΩStepI ↦
              ∑ l : Fin C, ∑ n : Fin (N l), a l n •
                (Q₁ (sg l n (W q.1 l) (q.2.1 l n)) (q.2.2 l n) - g l n (W q.1 l))) ∘ ePi := by
          funext ωIntra
          dsimp only [stepI, Function.comp_apply]
          simp only [hi, ↓reduceIte]
          have he1_fst : (ePi ωIntra).1 = fun q ↦ ωIntra (i.succAbove q) := rfl
          have he1_snd : (ePi ωIntra).2 = ωIntra i := rfl
          have he2 := hW_full ωIntra
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          rw [he1_fst, he1_snd, congrFun he2 l]
        refine ⟨hstep_rew ▸ hstep_L2.comp_measurePreserving hmpPi, fun ωIntra ↦ ?_, ?_⟩
        · have hupd_rew : (fun x : ΩStepI ↦ stepI i (Function.update ωIntra i x)) =
              fun x : ΩStepI ↦ ∑ l : Fin C, ∑ n : Fin (N l), a l n •
                (Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) (x.1 l n)) (x.2 l n) -
                 g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))) := by
            funext x
            dsimp only [stepI]
            simp only [hi, ↓reduceIte]
            have hw : (fun l : Fin C ↦
                wIntra (Function.update ωIntra i x) l i.1 (Nat.le_of_lt i.isLt)) =
                fun l : Fin C ↦ wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) :=
              qhetFedIntraTraj_indep sg Q₁ μ (m + 1) w₀ i.1 (Nat.le_of_lt i.isLt) _ _
                fun i' hi' ↦ Function.update_of_ne (Fin.ne_of_lt hi') x ωIntra
            have hr_eq : Function.update ωIntra i x i = x := by simp
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
            rw [congrFun hw l, hr_eq]
          change ∫ x : ΩStepI, stepI i (Function.update ωIntra i x) ∂PStepI = 0
          rw [hupd_rew]
          have hln_prep : ∀ (l : Fin C) (n : Fin (N l)),
              StronglyMeasurable (fun z : Ωξ × ΩQ₁ ↦
                Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) z.1) z.2) ∧
              MemLp (fun z : Ωξ × ΩQ₁ ↦
                Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) z.1) z.2) 2
                ((Pξ l n).prod PQ₁) := by
            intro l n
            have h1 : StronglyMeasurable (fun z : Ωξ × ΩQ₁ ↦
                sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) z.1) :=
              (hsg l n).2.1.comp_measurable (measurable_const.prodMk measurable_fst)
            have h2 : StronglyMeasurable (fun z : Ωξ × ΩQ₁ ↦
                Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) z.1) z.2) :=
              hQ₁.2.1.comp_measurable (h1.measurable.prodMk measurable_snd)
            have hK_int : ∀ v, Integrable (fun u ↦ ‖Q₁ v u‖ ^ 2) PQ₁ :=
              fun v ↦ (memLp_and_sq_norm_quantizer hQ₁ v).1.integrable_norm_pow (by norm_num)
            have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
            refine ⟨h2, memLp_two_comp_kernel
              ((hsg l n).2.1.comp_measurable (measurable_const.prodMk measurable_id))
              (memLp_and_sq_norm_stochGrad (hsg l n) _).1 hQ₁.2.1 hK_int le_rfl h1q
              fun v ↦ ?_⟩
            simpa using (memLp_and_sq_norm_quantizer hQ₁ v).2
          have hint_ln : ∀ l : Fin C, ∀ n : Fin (N l),
              Integrable (fun x : ΩStepI ↦ a l n •
                (Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) (x.1 l n)) (x.2 l n) -
                 g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))) PStepI := by
            intro l n
            have hmp := (measurePreserving_clusterDevEval N Pξ l n).prod
              (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
            have hc := memLp_const (p := 2) (μ := (Pξ l n).prod PQ₁)
              (g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))
            exact (hmp.integrable_comp_of_integrable
              (((hln_prep l n).2.sub hc).integrable one_le_two)).smul (a l n)
          rw [integral_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          have hmp : MeasurePreserving (fun s1 : ΩStepI ↦ (s1.1 l n, s1.2 l n))
              PStepI ((Pξ l n).prod PQ₁) :=
            (measurePreserving_clusterDevEval N Pξ l n).prod
              (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
          have hc := memLp_const (p := 2) (μ := (Pξ l n).prod PQ₁)
            (g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))
          have hint0 : Integrable (fun z : Ωξ × ΩQ₁ ↦
              Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) z.1) z.2 -
              g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))) ((Pξ l n).prod PQ₁) :=
            ((hln_prep l n).2.sub hc).integrable one_le_two
          rw [integral_smul]
          change a l n • ∫ s1 : ΩStepI,
            (Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) (s1.1 l n)) (s1.2 l n) -
             g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))) ∂PStepI = 0
          have hae : AEStronglyMeasurable (fun z : Ωξ × ΩQ₁ ↦
              Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) z.1) z.2 -
              g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))
              (Measure.map (fun s1 : ΩStepI ↦ (s1.1 l n, s1.2 l n)) PStepI) :=
            hmp.map_eq ▸ ((hln_prep l n).1.sub stronglyMeasurable_const).aestronglyMeasurable
          have hmap := integral_map hmp.measurable.aemeasurable hae
          rw [hmp.map_eq] at hmap
          rw [← hmap, integral_prod _ hint0]
          have hinner : ∀ ξ : Ωξ,
              ∫ u : ΩQ₁, (Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) ξ) u -
                g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))) ∂PQ₁ =
                sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) ξ -
                g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) := fun ξ ↦ by
            rw [integral_sub (hQ₁.2.2.1 _) (integrable_const _), hQ₁.2.2.2.2.1 _, integral_const]
            simp
          simp_rw [hinner]
          rw [integral_sub ((hsg l n).2.2.1 _) (integrable_const _), (hsg l n).2.2.2.2.1 _,
            integral_const]
          simp
        · simp only [hi, ↓reduceIte]
          rw [hstep_rew]
          dsimp only [Function.comp_apply]
          rw [hmpPi.integral_comp' (g := fun q : (Fin m → ΩStepI) × ΩStepI ↦
            ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
              (Q₁ (sg l n (W q.1 l) (q.2.1 l n)) (q.2.2 l n) - g l n (W q.1 l))‖ ^ 2)]
          refine hstep_bound.trans (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦ ?_)
          have hint_W :
              ∫ ωRest : Fin m → ΩStepI, ‖g l n (W ωRest l)‖ ^ 2 ∂PRest =
              ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
                ∂PIntra := by
            have h1 :
                ∫ ωRest : Fin m → ΩStepI, ‖g l n (W ωRest l)‖ ^ 2 ∂PRest =
                ∫ q : (Fin m → ΩStepI) × ΩStepI, ‖g l n (W q.1 l)‖ ^ 2 ∂(PRest.prod PStepI) := by
              rw [integral_fun_fst (fun ωRest ↦ ‖g l n (W ωRest l)‖ ^ 2)]
              simp
            have hrew_g : (fun q : (Fin m → ΩStepI) × ΩStepI ↦ ‖g l n (W q.1 l)‖ ^ 2) =
                fun q : (Fin m → ΩStepI) × ΩStepI ↦
                  ‖g l n (wIntra (ePi.symm q) l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 := by
              funext ⟨ωRest, x⟩
              have he_symm : ePi.symm (ωRest, x) = @Fin.insertNth m (fun _ ↦ ΩStepI) i x ωRest :=
                rfl
              rw [he_symm, congrFun (hW_eq ωRest x) l]
            rw [h1, hrew_g, hmpPi.symm.integral_comp' (g := fun ωIntra : ΩIntra ↦
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2)]
          rw [hint_W]
      · have hzero : stepI i = 0 := by funext ωIntra; simp [stepI, hi]
        rw [hzero]
        exact ⟨MemLp.zero, fun _ ↦ by simp, by simp [hi]⟩
    have hM_L2 : MemLp (fun ωIntra : ΩIntra ↦ ∑ i : Fin (m + 1), stepI i ωIntra) 2 PIntra :=
      memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ (hStep i).1
    refine ⟨hM_L2, ?_⟩
    have hM_adapt : ∀ i (ω₁ ω₂ : ΩIntra), (∀ r ≤ i, ω₁ r = ω₂ r) → stepI i ω₁ = stepI i ω₂ := by
      intro i ω₁ ω₂ hle
      dsimp only [stepI]
      split_ifs with hi
      · have hw : (fun l : Fin C ↦ wIntra ω₁ l i.1 (Nat.le_of_lt i.isLt)) =
            fun l : Fin C ↦ wIntra ω₂ l i.1 (Nat.le_of_lt i.isLt) :=
          qhetFedIntraTraj_indep sg Q₁ μ (m + 1) w₀ i.1 (Nat.le_of_lt i.isLt) _ _
            fun i' hi' ↦ hle i' hi'.le
        have hstep_eq : ω₁ i = ω₂ i := hle i le_rfl
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [congrFun hw l, hstep_eq]
      · rfl
    have horth := integral_fin_adapted_zero_mean_sum_norm_sq (fun _ : Fin (m + 1) ↦ PStepI)
      stepI (fun i ↦ (hStep i).1) hM_adapt (fun i ↦ (hStep i).2.1)
    have hsum_le : (∑ i : Fin (m + 1), ∫ ωIntra : ΩIntra, ‖stepI i ωIntra‖ ^ 2 ∂PIntra) ≤
        ∑ i : Fin (m + 1), if i.1 < kIntra then
          ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
            (q₁ * ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
              ∂PIntra + (1 + q₁) * varBound)
        else 0 := Finset.sum_le_sum fun i _ ↦ (hStep i).2.2
    have hrearr :
        (∑ i : Fin (m + 1), if i.1 < kIntra then
          ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
            (q₁ * ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
              ∂PIntra + (1 + q₁) * varBound)
         else 0) =
        ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
          (q₁ * (∑ i : Fin (m + 1), if i.1 < kIntra then
            ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
              ∂PIntra
            else 0) +
           (kIntra : ℝ) * (1 + q₁) * varBound) := by
      have hpt_i : ∀ i : Fin (m + 1),
          (if i.1 < kIntra then
            ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
              (q₁ * ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
                ∂PIntra + (1 + q₁) * varBound)
           else 0) =
          ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
            ((if i.1 < kIntra then
              q₁ * ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
                ∂PIntra
              else 0) +
             (if i.1 < kIntra then (1 + q₁) * varBound else 0)) := by
        intro i
        split_ifs <;> simp [mul_add]
      simp_rw [hpt_i]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hq_sum :
          (∑ i : Fin (m + 1), if i.1 < kIntra then
            q₁ * ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
              ∂PIntra
           else 0) =
          q₁ * ∑ i : Fin (m + 1), if i.1 < kIntra then
            ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
              ∂PIntra
          else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      have hv_sum :
          (∑ i : Fin (m + 1), if i.1 < kIntra then (1 + q₁) * varBound else 0) =
          (kIntra : ℝ) * (1 + q₁) * varBound := by
        have hconst : (∑ i : Fin (m + 1), if i.1 < kIntra then (1 + q₁) * varBound else 0) =
            (∑ i : Fin (m + 1), if i.1 < kIntra then (1 : ℝ) else 0) * ((1 + q₁) * varBound) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
        rw [hconst, sum_fin_ite_lt (m + 1) kIntra hkIntra, mul_assoc]
      rw [hq_sum, hv_sum]
    calc ∫ ωIntra : ΩIntra, ‖∑ i : Fin (m + 1), stepI i ωIntra‖ ^ 2 ∂PIntra
        = ∑ i : Fin (m + 1), ∫ ωIntra : ΩIntra, ‖stepI i ωIntra‖ ^ 2 ∂PIntra := horth
      _ ≤ _ := hsum_le.trans_eq hrearr

/-- Local stage batch martingale second-moment bound. -/
theorem integral_batch_martingale_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ : Type*}
    [MeasurableSpace Ωξ] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {varBound L : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (γ : ℕ) (wStart : Fin C → EuclideanSpace ℝ (Fin d))
    (kLoc : ℕ) (hkLoc : kLoc ≤ γ)
    (a : ∀ l : Fin C, Fin (N l) → ℝ) :
    ∫ ωBatch : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ,
      ‖∑ j : Fin γ, if j.1 < kLoc then
        ∑ l : Fin C, ∑ n : Fin (N l), a l n •
          (sg l n (qhetFedLocalTraj (sg l n) μ γ (wStart l)
            (fun p ↦ ωBatch p l n) j.1 (Nat.le_of_lt j.isLt)) (ωBatch j l n) -
           g l n (qhetFedLocalTraj (sg l n) μ γ (wStart l)
            (fun p ↦ ωBatch p l n) j.1 (Nat.le_of_lt j.isLt)))
      else 0‖ ^ 2
      ∂(Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n') ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ((kLoc : ℝ) * varBound) := by
  cases γ with
  | zero =>
    obtain rfl : kLoc = 0 := by omega
    simp
  | succ m =>
    let ΩStep := ∀ l' : Fin C, Fin (N l') → Ωξ
    let PStep : Measure ΩStep := Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
    let ΩBatch := Fin (m + 1) → ΩStep
    let PBatch : Measure ΩBatch := Measure.pi fun _ : Fin (m + 1) ↦ PStep
    let PRest : Measure (Fin m → ΩStep) := Measure.pi fun _ : Fin m ↦ PStep
    let wLoc : (l : Fin C) → Fin (N l) → ΩBatch → (k : ℕ) → k ≤ m + 1 →
        EuclideanSpace ℝ (Fin d) :=
      fun l n ωBatch k hk ↦ qhetFedLocalTraj (sg l n) μ (m + 1) (wStart l)
        (fun p ↦ ωBatch p l n) k hk
    let stepL : Fin (m + 1) → ΩBatch → EuclideanSpace ℝ (Fin d) := fun j ωBatch ↦
      if j.1 < kLoc then
        ∑ l : Fin C, ∑ n : Fin (N l), a l n •
          (sg l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) (ωBatch j l n) -
           g l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)))
      else 0
    obtain ⟨step₀⟩ := nonempty_of_prob PStep
    have hStep : ∀ j : Fin (m + 1),
        MemLp (stepL j) 2 PBatch ∧
        (∀ ωBatch : ΩBatch, ∫ x : ΩStep, stepL j (Function.update ωBatch j x) ∂PStep = 0) ∧
        ∫ ωBatch : ΩBatch, ‖stepL j ωBatch‖ ^ 2 ∂PBatch ≤
          if j.1 < kLoc then ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * varBound else 0 := by
      intro j
      by_cases hj : j.1 < kLoc
      · let ePi :=
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ΩStep) j).trans
            MeasurableEquiv.prodComm
        have hmpPi : MeasurePreserving ePi PBatch (PRest.prod PStep) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ PStep) j).trans
            Measure.measurePreserving_swap
        let W : (Fin m → ΩStep) → ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) :=
          fun bRest l n ↦ wLoc l n (j.insertNth step₀ bRest) j.1 (Nat.le_of_lt j.isLt)
        have hW_eq : ∀ (bRest : Fin m → ΩStep) (x : ΩStep),
            (fun l n ↦ wLoc l n (@Fin.insertNth m (fun _ ↦ ΩStep) j x bRest) j.1
              (Nat.le_of_lt j.isLt)) = W bRest := by
          intro bRest x
          funext l n
          refine qhetFedLocalTraj_indep (sg l n) μ (m + 1) (wStart l) j.1 (Nat.le_of_lt j.isLt)
            _ _ fun j' hj' ↦ ?_
          have hne : j' ≠ j := Fin.ne_of_lt hj'
          obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
          change (@Fin.insertNth m (fun _ ↦ ΩStep) j x bRest j') l n =
            (@Fin.insertNth m (fun _ ↦ ΩStep) j step₀ bRest j') l n
          rw [← hq, Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStep),
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStep)]
        have hW_full : ∀ ωBatch : ΩBatch,
            W (fun q ↦ ωBatch (j.succAbove q)) =
              fun l n ↦ wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt) := by
          intro ωBatch
          funext l n
          dsimp only [W]
          rw [insertNth_succAbove_eq_update j step₀ ωBatch]
          refine qhetFedLocalTraj_indep (sg l n) μ (m + 1) (wStart l) j.1 (Nat.le_of_lt j.isLt)
            _ _ fun j' hj' ↦ ?_
          exact congrFun (congrFun (Function.update_of_ne (Fin.ne_of_lt hj') step₀ ωBatch) l) n
        have hBatch_ln : ∀ l : Fin C, ∀ n : Fin (N l),
            StronglyMeasurable (fun ωBatch : ΩBatch ↦ wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) ∧
            MemLp (fun ωBatch : ΩBatch ↦ wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) 2 PBatch := by
          intro l n
          obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n)
            μ (m + 1) (wStart l) j.1 (Nat.le_of_lt j.isLt)
          have hmp_batch : MeasurePreserving (fun (b : ΩBatch) (p : Fin (m + 1)) ↦ b p l n)
              PBatch (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n) :=
            measurePreserving_pi (fun _ : Fin (m + 1) ↦ PStep) (fun _ : Fin (m + 1) ↦ Pξ l n)
              (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
          exact ⟨hloc_meas.comp_measurable hmp_batch.measurable,
            hloc_L2.comp_measurePreserving hmp_batch⟩
        have hW_meas : StronglyMeasurable W := by
          have hins : Measurable (fun bRest : Fin m → ΩStep ↦
              @Fin.insertNth m (fun _ ↦ ΩStep) j step₀ bRest) := by
            rw [measurable_pi_iff]
            intro p
            by_cases hp : p = j
            · subst hp; simp
            · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
              simpa [Fin.insertNth_apply_succAbove (α := fun _ ↦ ΩStep)] using
                measurable_pi_apply q
          rw [stronglyMeasurable_iff_measurable]
          exact Measurable.of_eval fun l ↦ Measurable.of_eval fun n ↦
            ((hBatch_ln l n).1.comp_measurable hins).measurable
        have hW_L2 : MemLp W 2 PRest := by
          refine (memLp_two_iff_integrable_sq_norm hW_meas.aestronglyMeasurable).2 ?_
          have hW_ln : ∀ l n, MemLp (fun bRest : Fin m → ΩStep ↦ W bRest l n) 2 PRest := by
            intro l n
            have hprod_L2 : MemLp (fun q : (Fin m → ΩStep) × ΩStep ↦
                wLoc l n (ePi.symm q) j.1 (Nat.le_of_lt j.isLt)) 2 (PRest.prod PStep) :=
              (hBatch_ln l n).2.comp_measurePreserving hmpPi.symm
            have hrew : (fun q : (Fin m → ΩStep) × ΩStep ↦
                wLoc l n (ePi.symm q) j.1 (Nat.le_of_lt j.isLt)) =
                fun q : (Fin m → ΩStep) × ΩStep ↦ W q.1 l n := by
              funext ⟨bRest, x⟩
              have he_symm : ePi.symm (bRest, x) = @Fin.insertNth m (fun _ ↦ ΩStep) j x bRest :=
                rfl
              rw [he_symm]
              exact congrFun (congrFun (hW_eq bRest x) l) n
            rw [hrew] at hprod_L2
            have hint_sq := (hprod_L2.integrable_norm_pow (by norm_num)).integral_prod_left
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_sq
            exact (memLp_two_iff_integrable_sq_norm
              ((continuous_apply n).comp_stronglyMeasurable
                ((continuous_apply l).comp_stronglyMeasurable hW_meas)).aestronglyMeasurable).2
              hint_sq
          have hdom : Integrable (fun bRest : Fin m → ΩStep ↦
              ∑ l : Fin C, ∑ n : Fin (N l), ‖W bRest l n‖ ^ 2) PRest :=
            integrable_finsetSum Finset.univ fun l _ ↦
              integrable_finsetSum Finset.univ fun n _ ↦
                (hW_ln l n).integrable_norm_pow (by norm_num)
          refine hdom.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable
            hW_meas.aestronglyMeasurable) (Eventually.of_forall fun bRest ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (pi_norm_sq_le_sum (W bRest)).trans
            (Finset.sum_le_sum fun l _ ↦ pi_norm_sq_le_sum (W bRest l))
        obtain ⟨hstep_L2, hstep_bound⟩ := integral_localStep_weighted_diff_sq Pξ hsg hg_lip
          hW_meas hW_L2 a
        have hstep_rew : stepL j =
            (fun q : (Fin m → ΩStep) × ΩStep ↦
              ∑ l : Fin C, ∑ n : Fin (N l), a l n •
                (sg l n (W q.1 l n) (q.2 l n) - g l n (W q.1 l n))) ∘ ePi := by
          funext ωBatch
          dsimp only [stepL, Function.comp_apply]
          simp only [hj, ↓reduceIte]
          have he1_snd : (ePi ωBatch).2 = ωBatch j := rfl
          have he2 : W (ePi ωBatch).1 = fun l n ↦ wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt) :=
            hW_full ωBatch
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          rw [congrFun (congrFun he2 l) n, he1_snd]
        refine ⟨hstep_rew ▸ hstep_L2.comp_measurePreserving hmpPi, fun ωBatch ↦ ?_, ?_⟩
        · have hupd_rew : (fun x : ΩStep ↦ stepL j (Function.update ωBatch j x)) =
              fun x : ΩStep ↦ ∑ l : Fin C, ∑ n : Fin (N l), a l n •
                (sg l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) (x l n) -
                 g l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt))) := by
            funext x
            dsimp only [stepL]
            simp only [hj, ↓reduceIte]
            have hr_eq : Function.update ωBatch j x j = x := by simp
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
            have hwloc : wLoc l n (Function.update ωBatch j x) j.1 (Nat.le_of_lt j.isLt) =
                wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt) := by
              refine qhetFedLocalTraj_indep (sg l n) μ (m + 1) (wStart l) j.1 (Nat.le_of_lt j.isLt)
                _ _ fun j' hj' ↦ ?_
              change Function.update ωBatch j x j' l n = ωBatch j' l n
              rw [Function.update_of_ne (Fin.ne_of_lt hj')]
            rw [hwloc, hr_eq]
          change ∫ x : ΩStep, stepL j (Function.update ωBatch j x) ∂PStep = 0
          rw [hupd_rew]
          have hint_ln : ∀ l : Fin C, ∀ n : Fin (N l),
              Integrable (fun x : ΩStep ↦ a l n •
                (sg l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) (x l n) -
                 g l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)))) PStep := fun l n ↦
            ((measurePreserving_clusterDevEval N Pξ l n).integrable_comp_of_integrable
              (((hsg l n).2.2.1 _).sub (integrable_const _))).smul (a l n)
          rw [integral_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          have hmp := measurePreserving_clusterDevEval N Pξ l n
          have h1 : StronglyMeasurable
              (sg l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt))) :=
            (hsg l n).2.1.comp_measurable (measurable_const.prodMk measurable_id)
          rw [integral_smul]
          change a l n • ∫ x : ΩStep,
            (sg l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) (x l n) -
             g l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt))) ∂PStep = 0
          have hae : AEStronglyMeasurable (fun ξ : Ωξ ↦
              sg l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) ξ -
              g l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)))
              (Measure.map (fun x : ΩStep ↦ x l n) PStep) := by
            rw [hmp.map_eq]
            exact (h1.sub stronglyMeasurable_const).aestronglyMeasurable
          have hmap := integral_map hmp.measurable.aemeasurable hae
          rw [hmp.map_eq] at hmap
          change a l n • ∫ x : ΩStep, (fun ξ : Ωξ ↦
            sg l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt)) ξ -
            g l n (wLoc l n ωBatch j.1 (Nat.le_of_lt j.isLt))) (x l n) ∂PStep = 0
          rw [← hmap, integral_sub ((hsg l n).2.2.1 _) (integrable_const _),
            (hsg l n).2.2.2.2.1 _, integral_const]
          simp
        · simp only [hj, ↓reduceIte]
          rw [hstep_rew]
          dsimp only [Function.comp_apply]
          rw [hmpPi.integral_comp' (g := fun q : (Fin m → ΩStep) × ΩStep ↦
            ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
              (sg l n (W q.1 l n) (q.2 l n) - g l n (W q.1 l n))‖ ^ 2)]
          exact hstep_bound
      · have hzero : stepL j = 0 := by funext ωBatch; simp [stepL, hj]
        rw [hzero]
        exact ⟨MemLp.zero, fun _ ↦ by simp, by simp [hj]⟩
    have hM_adapt : ∀ j (ω₁ ω₂ : ΩBatch), (∀ r ≤ j, ω₁ r = ω₂ r) → stepL j ω₁ = stepL j ω₂ := by
      intro j ω₁ ω₂ hle
      dsimp only [stepL]
      split_ifs with hj
      · have hstep_eq : ω₁ j = ω₂ j := hle j le_rfl
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        have hwloc : wLoc l n ω₁ j.1 (Nat.le_of_lt j.isLt) =
            wLoc l n ω₂ j.1 (Nat.le_of_lt j.isLt) := by
          refine qhetFedLocalTraj_indep (sg l n) μ (m + 1) (wStart l) j.1 (Nat.le_of_lt j.isLt)
            _ _ fun j' hj' ↦ ?_
          exact congrFun (congrFun (hle j' hj'.le) l) n
        rw [hwloc, hstep_eq]
      · rfl
    have horth := integral_fin_adapted_zero_mean_sum_norm_sq (fun _ : Fin (m + 1) ↦ PStep)
      stepL (fun j ↦ (hStep j).1) hM_adapt (fun j ↦ (hStep j).2.1)
    have hsum_le : (∑ j : Fin (m + 1), ∫ ωBatch : ΩBatch, ‖stepL j ωBatch‖ ^ 2 ∂PBatch) ≤
        ∑ j : Fin (m + 1), if j.1 < kLoc then
          ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * varBound
        else 0 := Finset.sum_le_sum fun j _ ↦ (hStep j).2.2
    have hrearr :
        (∑ j : Fin (m + 1), if j.1 < kLoc then
          ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * varBound
         else 0) =
        ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ((kLoc : ℝ) * varBound) := by
      have hpt_j : ∀ j : Fin (m + 1),
          (if j.1 < kLoc then ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * varBound else 0) =
          ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * (if j.1 < kLoc then varBound else 0) := by
        intro j
        split_ifs <;> simp
      simp_rw [hpt_j]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.mul_sum]
      have hv_sum : (∑ j : Fin (m + 1), if j.1 < kLoc then varBound else 0) =
          (kLoc : ℝ) * varBound := by
        have hconst : (∑ j : Fin (m + 1), if j.1 < kLoc then varBound else 0) =
            (∑ j : Fin (m + 1), if j.1 < kLoc then (1 : ℝ) else 0) * varBound := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hconst, sum_fin_ite_lt (m + 1) kLoc hkLoc]
      rw [hv_sum]
    calc ∫ ωBatch : ΩBatch, ‖∑ j : Fin (m + 1), stepL j ωBatch‖ ^ 2 ∂PBatch
        = ∑ j : Fin (m + 1), ∫ ωBatch : ΩBatch, ‖stepL j ωBatch‖ ^ 2 ∂PBatch := horth
      _ ≤ _ := hsum_le.trans_eq hrearr

end StageMartingales

end Papers.arxiv_2403_01540
