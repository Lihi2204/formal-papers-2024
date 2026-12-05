module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
public import Papers.arxiv_2404_19081.MainAlg
import Papers.arxiv_2404_19081.Prelims
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Event
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# High-Probability Analysis for Small $\Delta$ (Section 4.4, Theorem 4.6)

This module formalizes Theorem 4.6 (`main.tex:1254-1314`) of Flin and Mittal (2024):

* Realization of a uniformly random permutation `π : Equiv.Perm (Fin n)` via i.i.d. uniform
  continuous random variables `X : Fin n → ℝ` on `(0, 1)^n` (`unitIooMeasure`, `unitCubeMeasure`,
  `orderSimplex`), proved via `MeasureTheory.measurePreserving_piCongrLeft`.
* Concentration of `S(π) = ∑ v, log²((Δ + 1) / k_v^π)` around `O(n)` via `prop_bounded_diff`
  (McDiarmid / bounded differences, `main.tex:1264-1297`) with coordinate oscillation bound
  `3 * Δ * log (Δ + 1)`.
* Adapted Hoeffding concentration (`adapted_hoeffding_upper`) of per-step communication given `π`,
  yielding **Theorem 4.6 (`thm_high_prob_small_delta`)**: Algorithm 3 communicates `O(n)` bits
  with probability at least $1 - 2 \exp(-n / (9 \Delta^2 \log^2(\Delta + 1)))$.
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication Cslib.Probability Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Continuous Uniform Realization of a Uniform Random Permutation -/

/-- Uniform probability measure on `(0, 1) ⊆ ℝ`. -/
private noncomputable def unitIooMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

private theorem isProbabilityMeasure_unitIooMeasure :
    IsProbabilityMeasure unitIooMeasure := by
  constructor
  rw [unitIooMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private theorem unitIooMeasure_singleton (x : ℝ) : unitIooMeasure {x} = 0 := by
  rw [unitIooMeasure, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

/-- Product probability measure on `(0, 1)^n ⊆ (Fin n → ℝ)`. -/
private noncomputable def unitCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => unitIooMeasure

private theorem isProbabilityMeasure_unitCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure n) := by
  have := isProbabilityMeasure_unitIooMeasure
  unfold unitCubeMeasure
  infer_instance

/-- The open simplex of vectors `x : Fin n → ℝ` inducing permutation `π`: `x i < x j` whenever
`π i < π j`. -/
private def orderSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i j : Fin n, π i < π j → x i < x j}

private theorem measurableSet_orderSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurableSet (orderSimplex π) := by
  have heq : orderSimplex π =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : π i < π j), {x : Fin n → ℝ | x i < x j} := by
    ext x; simp [orderSimplex]
  rw [heq]
  refine MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem pairwiseDisjoint_orderSimplex (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin n))) orderSimplex := by
  intro π₁ _ π₂ _ hne
  change Disjoint (orderSimplex π₁) (orderSimplex π₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i j : Fin n, π₁ i < π₁ j ∧ π₂ j < π₂ i := by
    by_contra hno
    push Not at hno
    have hmono : ∀ i j : Fin n, π₁ i < π₁ j → π₂ i < π₂ j := by
      intro i j hij
      have hle : π₂ i ≤ π₂ j := hno i j hij
      have hne_ij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      exact lt_of_le_of_ne hle (fun h => hne_ij (π₂.injective h))
    have hcomp : StrictMono (π₂ ∘ π₁.symm) := by
      intro a b hab
      have h1 : π₁ (π₁.symm a) < π₁ (π₁.symm b) := by simpa using hab
      exact hmono (π₁.symm a) (π₁.symm b) h1
    have hid : ∀ a : Fin n, (π₂ ∘ π₁.symm) a = a := by
      have hge_nat : ∀ k (hk : k < n), k ≤ ((π₂ ∘ π₁.symm) ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
            intro hk
            have hlt : ((π₂ ∘ π₁.symm) ⟨k, Nat.lt_of_succ_lt hk⟩).1 <
                ((π₂ ∘ π₁.symm) ⟨k + 1, hk⟩).1 :=
              hcomp (Fin.lt_def.mpr (Nat.lt_succ_self k))
            have hprev := ih (Nat.lt_of_succ_lt hk)
            omega
      have hge (a : Fin n) : a.1 ≤ ((π₂ ∘ π₁.symm) a).1 := hge_nat a.1 a.2
      have hsum_eq : ∑ a : Fin n, ((π₂ ∘ π₁.symm) a).1 = ∑ a : Fin n, a.1 :=
        Fintype.sum_equiv (π₁.symm.trans π₂)
          (fun a => ((π₂ ∘ π₁.symm) a).1) (fun a => a.1) (fun _ => rfl)
      intro a
      by_contra hne_a
      have hlt_a : a.1 < ((π₂ ∘ π₁.symm) a).1 :=
        lt_of_le_of_ne (hge a) (fun h => hne_a (Fin.ext h.symm))
      have hlt_sum : ∑ b : Fin n, b.1 < ∑ b : Fin n, ((π₂ ∘ π₁.symm) b).1 :=
        sum_lt_sum (fun b _ => hge b) ⟨a, mem_univ a, hlt_a⟩
      exact hlt_sum.ne hsum_eq.symm
    apply hne
    apply Equiv.ext
    intro i
    have := hid (π₁ i)
    simpa using this.symm
  obtain ⟨i, j, h1, h2⟩ := hex
  exact lt_asymm (hx₁ i j h1) (hx₂ j i h2)

private theorem mem_orderSimplex_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hinj : Function.Injective x) : ∃ π : Equiv.Perm (Fin n), x ∈ orderSimplex π := by
  classical
  let rankFn (u : Fin n) : Fin n :=
    ⟨(univ.filter fun w : Fin n => x w < x u).card, by
      have hlt : (univ.filter fun w : Fin n => x w < x u).card < (univ : Finset (Fin n)).card :=
        card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨u, mem_univ u, by simp⟩)
      simpa using hlt⟩
  have hlt_iff (u v : Fin n) : x u < x v → rankFn u < rankFn v := by
    intro hlt
    refine Fin.lt_def.mpr ?_
    dsimp only [rankFn]
    refine card_lt_card ?_
    rw [ssubset_iff_of_subset]
    · exact ⟨u, mem_filter.mpr ⟨mem_univ u, hlt⟩, by simp⟩
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.trans hlt⟩
  have hrank_inj : Function.Injective rankFn := by
    intro u v huv
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with hlt | hgt
    · exact (hlt_iff u v hlt).ne huv
    · exact (hlt_iff v u hgt).ne huv.symm
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective rankFn (Finite.injective_iff_bijective.mp hrank_inj)
  refine ⟨π, fun i j hij => ?_⟩
  by_contra hnot
  have hle : x j ≤ x i := not_lt.mp hnot
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : j = i := hinj heq
    subst this; exact lt_irrefl _ hij
  · exact lt_asymm hij (hlt_iff j i hlt)

private theorem unitCubeMeasure_eq_coord_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    unitCubeMeasure n {x : Fin n → ℝ | x i = x j} = 0 := by
  have := isProbabilityMeasure_unitIooMeasure
  let e : (Fin n → ℝ) ≃ᵐ ({k : Fin n // k = i} → ℝ) × ({k : Fin n // k ≠ i} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun k : Fin n => k = i)
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n => unitIooMeasure) (fun k : Fin n => k = i)
  let S : Set (({k : Fin n // k = i} → ℝ) × ({k : Fin n // k ≠ i} → ℝ)) :=
    {p | p.1 ⟨i, rfl⟩ = p.2 ⟨j, hij.symm⟩}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun
      ((measurable_pi_apply (⟨i, rfl⟩ : {k : Fin n // k = i})).comp measurable_fst)
      ((measurable_pi_apply (⟨j, hij.symm⟩ : {k : Fin n // k ≠ i})).comp measurable_snd)
  have hpre : e ⁻¹' S = {x : Fin n → ℝ | x i = x j} := by
    ext x
    simp [S, e]
  simp only [unitCubeMeasure]
  rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
  have hslice (rest : {k : Fin n // k ≠ i} → ℝ) :
      (@Measure.pi {k : Fin n // k = i} (fun _ => ℝ) (Subtype.fintype fun k => k = i)
        _ fun _ => unitIooMeasure) ((fun f => (f, rest)) ⁻¹' S) = 0 := by
    let c : ℝ := rest ⟨j, hij.symm⟩
    have heq : (fun f : {k : Fin n // k = i} → ℝ => (f, rest)) ⁻¹' S =
        Set.univ.pi fun _ : {k : Fin n // k = i} => ({c} : Set ℝ) := by
      ext f
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff, c]
      constructor
      · intro h k
        have hk : k = ⟨i, rfl⟩ := Subtype.ext k.2
        rwa [hk]
      · intro h
        exact h ⟨i, rfl⟩
    rw [heq, @Measure.pi_pi {k : Fin n // k = i} (fun _ => ℝ) (Subtype.fintype fun k => k = i)
      _ (fun _ => unitIooMeasure) (fun _ => inferInstance) _]
    exact Finset.prod_eq_zero (@mem_univ _ (Subtype.fintype fun k => k = i) ⟨i, rfl⟩)
      (unitIooMeasure_singleton c)
  simp [hslice]

private theorem unitCubeMeasure_compl_iUnion_orderSimplex (n : ℕ) :
    unitCubeMeasure n (⋃ π : Equiv.Perm (Fin n), orderSimplex π)ᶜ = 0 := by
  have hsub : (⋃ π : Equiv.Perm (Fin n), orderSimplex π)ᶜ ⊆
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {x : Fin n → ℝ | x i = x j} := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hinj : Function.Injective x := fun i j heq => by
      by_contra hij
      exact hnot i j hij heq
    obtain ⟨π, hπ⟩ := mem_orderSimplex_of_injective hinj
    exact hx (Set.mem_iUnion.mpr ⟨π, hπ⟩)
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
  exact unitCubeMeasure_eq_coord_zero hij

private theorem unitCubeMeasure_orderSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) :
    unitCubeMeasure n (orderSimplex π) = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
  have := isProbabilityMeasure_unitIooMeasure
  have := isProbabilityMeasure_unitCubeMeasure n
  have heq_all (σ : Equiv.Perm (Fin n)) :
      unitCubeMeasure n (orderSimplex σ) =
        unitCubeMeasure n (orderSimplex (Equiv.refl (Fin n))) := by
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin n => unitIooMeasure) σ
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ) ⁻¹'
        orderSimplex (Equiv.refl (Fin n)) = orderSimplex σ := by
      ext x
      simp only [Set.mem_preimage, orderSimplex, Set.mem_ofPred_eq,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.refl_apply,
        eq_rec_constant]
      constructor
      · intro h i j hij
        simpa using h (σ i) (σ j) hij
      · intro h a b hab
        exact h (σ.symm a) (σ.symm b) (by simpa using hab)
    simp only [unitCubeMeasure]
    rw [← hpre, hmp.measure_preimage (measurableSet_orderSimplex _).nullMeasurableSet]
  have hunion : unitCubeMeasure n (⋃ σ : Equiv.Perm (Fin n), orderSimplex σ) = 1 := by
    have hmeas : MeasurableSet (⋃ σ : Equiv.Perm (Fin n), orderSimplex σ) :=
      MeasurableSet.iUnion measurableSet_orderSimplex
    have hcompl := unitCubeMeasure_compl_iUnion_orderSimplex n
    have hadd := measure_add_measure_compl hmeas (μ := unitCubeMeasure n)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hsum :
      ∑ σ : Equiv.Perm (Fin n), unitCubeMeasure n (orderSimplex σ) = 1 := by
    rw [← measure_biUnion_finset (s := (univ : Finset (Equiv.Perm (Fin n))))
      (fun a _ b _ h => pairwiseDisjoint_orderSimplex n trivial trivial h)
      (fun σ _ => measurableSet_orderSimplex σ)]
    simpa using hunion
  simp_rw [heq_all, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hne0 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hneTop : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [heq_all π]
  calc unitCubeMeasure n (orderSimplex (Equiv.refl (Fin n)))
      = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) *
            unitCubeMeasure n (orderSimplex (Equiv.refl (Fin n)))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

/-! ### Bounded-Differences Concentration of $S(\pi)$ (`main.tex:1261-1297`) -/

/-- The permutation-dependent slack sum $S(\pi) = \sum_v \log^2((\Delta + 1) / k_v^\pi)$
(`main.tex:1262`). -/
private noncomputable def slackLogSqSum {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ v : Fin n, (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2

/-- Continuous extension of `slackLogSqSum` to vectors `x : Fin n → ℝ` (`main.tex:1261-1262`). -/
private noncomputable def slackLogSqCont {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (x : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ v : Fin n,
    (Real.log (((Δ + 1 : ℕ) : ℝ) /
      ((Δ + 1 - ((G.neighborFinset v).filter fun u => x u < x v).card : ℕ) : ℝ))) ^ 2

private theorem slackLogSqCont_eq_on_simplex {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ)
    {π : Equiv.Perm (Fin n)} {x : Fin n → ℝ} (hx : x ∈ orderSimplex π) :
    slackLogSqCont G Δ x = slackLogSqSum G Δ π := by
  classical
  refine sum_congr rfl fun v _ => ?_
  have hfilt : (G.neighborFinset v).filter (fun u => x u < x v) =
      (G.neighborFinset v).filter (fun u => π u < π v) := by
    ext u
    simp only [mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have : v = u := π.injective heq
        subst this; exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hx v u hgt)
    · exact fun h => hx u v h
  rw [availSlack_eq, predDegree_eq_card_filter, hfilt]

private theorem measurable_slackLogSqCont {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) :
    Measurable (slackLogSqCont G Δ) := by
  classical
  unfold slackLogSqCont
  refine Finset.measurable_sum univ fun v _ => ?_
  refine Measurable.pow_const (Real.measurable_log.comp ?_) 2
  refine measurable_const.div ?_
  have hcard : Measurable (fun x : Fin n → ℝ =>
      ((G.neighborFinset v).filter fun u => x u < x v).card) := by
    have hrew : (fun x : Fin n → ℝ => ((G.neighborFinset v).filter fun u => x u < x v).card) =
        fun x => ∑ u ∈ G.neighborFinset v, if x u < x v then (1 : ℕ) else 0 := by
      funext x; simp [Finset.sum_boole]
    rw [hrew]
    refine Finset.measurable_sum _ fun u _ => ?_
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v))
      measurable_const measurable_const
  exact (measurable_of_countable (fun c : ℕ => ((Δ + 1 - c : ℕ) : ℝ))).comp hcard

private theorem log_sq_step_diff_le {Δ a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 1 ≤ Δ + 1) :
    |(Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ))) ^ 2 -
      (Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) ^ 2| ≤
      2 * Real.log ((Δ + 1 : ℕ) : ℝ) := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have ha1R : (0 : ℝ) < (a + 1 : ℕ) := by positivity
  have hΔR : (0 : ℝ) < (Δ + 1 : ℕ) := by positivity
  have hdiv1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (a : ℝ) :=
    (one_le_div haR).mpr (Nat.cast_le.mpr (by omega))
  have hdiv2 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) :=
    (one_le_div ha1R).mpr (Nat.cast_le.mpr ha2)
  have hdiv_le : ((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (a : ℝ) :=
    div_le_div_of_nonneg_left hΔR.le haR (Nat.cast_le.mpr (Nat.le_succ a))
  have hl1_nn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ)) := Real.log_nonneg hdiv1
  have hl2_nn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) := Real.log_nonneg hdiv2
  have hl_le : Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ)) := Real.log_le_log (by positivity) hdiv_le
  have hdiff_nn : 0 ≤ (Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ))) ^ 2 -
      (Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) ^ 2 := by nlinarith
  rw [abs_of_nonneg hdiff_nn]
  have hfac :
      (Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ))) ^ 2 -
        (Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) ^ 2 =
      (Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ)) -
        Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) *
      (Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ)) +
        Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) := by ring
  rw [hfac]
  have hsub_eq :
      Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ)) -
        Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) =
      Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) := by
    rw [Real.log_div hΔR.ne' haR.ne', Real.log_div hΔR.ne' ha1R.ne', Real.log_div ha1R.ne' haR.ne']
    ring
  have hsub_le : Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha1R haR)
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ haR]
      have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      push_cast; linarith
    linarith
  have hl1_le : Real.log (((Δ + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ Real.log ((Δ + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (div_le_self hΔR.le (by exact_mod_cast ha1))
  have hl2_le : Real.log (((Δ + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤ Real.log ((Δ + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (div_le_self hΔR.le (by exact_mod_cast (by omega : 1 ≤ a + 1)))
  rw [hsub_eq]
  nlinarith

private theorem slackLogSqCont_bounded_diff {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, vertexDegree G v ≤ Δ) (i : Fin n) (x x' : Fin n → ℝ)
    (hagree : ∀ l, l ≠ i → x l = x' l) :
    |slackLogSqCont G Δ x - slackLogSqCont G Δ x'| ≤
      3 * (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ) := by
  classical
  let kVal (y : Fin n → ℝ) (v : Fin n) : ℕ :=
    Δ + 1 - ((G.neighborFinset v).filter fun u => y u < y v).card
  have hk_bounds (y : Fin n → ℝ) (v : Fin n) : 1 ≤ kVal y v ∧ kVal y v ≤ Δ + 1 := by
    have hle : ((G.neighborFinset v).filter fun u => y u < y v).card ≤ Δ := by
      calc ((G.neighborFinset v).filter fun u => y u < y v).card
          ≤ (G.neighborFinset v).card := card_filter_le _ _
        _ = G.degree v := G.card_neighborFinset_eq_degree v
        _ = vertexDegree G v := (vertexDegree_eq_degree G v).symm
        _ ≤ Δ := hdeg v
    exact ⟨by dsimp only [kVal]; omega, Nat.sub_le _ _⟩
  let g (v : Fin n) (y : Fin n → ℝ) : ℝ :=
    (Real.log (((Δ + 1 : ℕ) : ℝ) / ((kVal y v : ℕ) : ℝ))) ^ 2
  have hsum_diff :
      |slackLogSqCont G Δ x - slackLogSqCont G Δ x'| ≤ ∑ v : Fin n, |g v x - g v x'| := by
    change |∑ v : Fin n, g v x - ∑ v : Fin n, g v x'| ≤ _
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  -- Term `v = i` changes by at most `(log(Δ + 1))²`.
  have hself : |g i x - g i x'| ≤ (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2 := by
    have hbound (y : Fin n → ℝ) : 0 ≤ g i y ∧ g i y ≤ (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2 := by
      have ⟨h1, h2⟩ := hk_bounds y i
      have hΔR : (0 : ℝ) < (Δ + 1 : ℕ) := by positivity
      have hkR : (0 : ℝ) < kVal y i := Nat.cast_pos.mpr (by omega)
      have hdiv_ge : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / ((kVal y i : ℕ) : ℝ) :=
        (one_le_div hkR).mpr (Nat.cast_le.mpr h2)
      have hdiv_le : ((Δ + 1 : ℕ) : ℝ) / ((kVal y i : ℕ) : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) :=
        div_le_self hΔR.le (by exact_mod_cast h1)
      have hl_nn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) / ((kVal y i : ℕ) : ℝ)) :=
        Real.log_nonneg hdiv_ge
      exact ⟨sq_nonneg _, pow_le_pow_left₀ hl_nn (Real.log_le_log (by positivity) hdiv_le) 2⟩
    have ⟨h1, h2⟩ := hbound x
    have ⟨h3, h4⟩ := hbound x'
    rw [abs_le]
    constructor <;> linarith
  -- Terms `v ∉ insert i (G.neighborFinset i)` have difference `0`.
  have hother (v : Fin n) (hv_ne : v ≠ i) (hv_nadj : ¬G.Adj i v) : g v x - g v x' = 0 := by
    have hfilt : (G.neighborFinset v).filter (fun u => x u < x v) =
        (G.neighborFinset v).filter (fun u => x' u < x' v) := by
      ext u
      simp only [mem_filter, and_congr_right_iff]
      intro hu
      have hu_ne : u ≠ i := fun h => by
        subst h
        exact hv_nadj ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).symm
      rw [hagree u hu_ne, hagree v hv_ne]
    simp only [g, kVal, hfilt, sub_self]
  -- Terms `v ∈ G.neighborFinset i` have `|kVal x v - kVal x' v| ≤ 1`, hence `|diff| ≤ 2 log(Δ+1)`.
  have hnbr (v : Fin n) (hv : v ∈ G.neighborFinset i) :
      |g v x - g v x'| ≤ 2 * Real.log ((Δ + 1 : ℕ) : ℝ) := by
    have hv_ne : v ≠ i := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).ne.symm
    let Sx := (G.neighborFinset v).filter fun u => x u < x v
    let Sx' := (G.neighborFinset v).filter fun u => x' u < x' v
    have hagree_erase : Sx.erase i = Sx'.erase i := by
      ext u
      simp only [Sx, Sx', mem_erase, mem_filter]
      constructor
      · rintro ⟨hui, hu, hlt⟩
        exact ⟨hui, hu, by rwa [← hagree u hui, ← hagree v hv_ne]⟩
      · rintro ⟨hui, hu, hlt⟩
        exact ⟨hui, hu, by rwa [hagree u hui, hagree v hv_ne]⟩
    have hcard_x : Sx.card ≤ (Sx.erase i).card + 1 := by
      by_cases hi : i ∈ Sx
      · have := card_erase_add_one hi; omega
      · rw [erase_eq_of_notMem hi]; omega
    have hcard_x' : Sx'.card ≤ (Sx'.erase i).card + 1 := by
      by_cases hi : i ∈ Sx'
      · have := card_erase_add_one hi; omega
      · rw [erase_eq_of_notMem hi]; omega
    have hle_er_x : (Sx.erase i).card ≤ Sx.card := card_erase_le
    have hle_er_x' : (Sx'.erase i).card ≤ Sx'.card := card_erase_le
    have hk_close : kVal x v = kVal x' v ∨ kVal x v + 1 = kVal x' v ∨
        kVal x' v + 1 = kVal x v := by
      have h1 := hk_bounds x v
      have h2 := hk_bounds x' v
      dsimp only [kVal] at h1 h2 ⊢
      change Δ + 1 - Sx.card = Δ + 1 - Sx'.card ∨
        Δ + 1 - Sx.card + 1 = Δ + 1 - Sx'.card ∨
        Δ + 1 - Sx'.card + 1 = Δ + 1 - Sx.card
      have her : (Sx.erase i).card = (Sx'.erase i).card := congrArg card hagree_erase
      omega
    rcases hk_close with heq | h1 | h2
    · simp only [g, heq, sub_self, abs_zero]
      exact mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast Nat.succ_pos Δ))
    · dsimp only [g]
      rw [← h1]
      exact log_sq_step_diff_le (hk_bounds x v).1 (h1 ▸ (hk_bounds x' v).2)
    · dsimp only [g]
      rw [abs_sub_comm, ← h2]
      exact log_sq_step_diff_le (hk_bounds x' v).1 (h2 ▸ (hk_bounds x v).2)
  have hsplit :
      ∑ v : Fin n, |g v x - g v x'| =
        |g i x - g i x'| + ∑ v ∈ G.neighborFinset i, |g v x - g v x'| := by
    have hsub : insert i (G.neighborFinset i) ⊆ univ := subset_univ _
    rw [← sum_subset hsub]
    · rw [sum_insert (SimpleGraph.notMem_neighborFinset_self G i)]
    · intro v _ hvnot
      simp only [mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hvnot
      rw [hother v hvnot.1 hvnot.2, abs_zero]
  have hlog_le_Δ : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (Δ + 1 : ℕ))
    rw [Nat.cast_add, Nat.cast_one] at h ⊢
    linarith
  have hlog_nn : 0 ≤ Real.log ((Δ + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos Δ)
  have hnbr_sum : ∑ v ∈ G.neighborFinset i, |g v x - g v x'| ≤
      2 * (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ) := by
    calc ∑ v ∈ G.neighborFinset i, |g v x - g v x'|
        ≤ ∑ _v ∈ G.neighborFinset i, (2 * Real.log ((Δ + 1 : ℕ) : ℝ)) :=
          sum_le_sum fun v hv => hnbr v hv
      _ = ((G.neighborFinset i).card : ℝ) * (2 * Real.log ((Δ + 1 : ℕ) : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * (2 * Real.log ((Δ + 1 : ℕ) : ℝ)) := by
          have hcard_le : ((G.neighborFinset i).card : ℝ) ≤ (Δ : ℝ) := by
            rw [G.card_neighborFinset_eq_degree, ← vertexDegree_eq_degree]
            exact Nat.cast_le.mpr (hdeg i)
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ) := by ring
  have hsq_le : (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2 ≤ (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ) := by
    nlinarith
  linarith

private theorem integral_slackLogSqCont_le {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, vertexDegree G v ≤ Δ) :
    ∫ x, slackLogSqCont G Δ x ∂unitCubeMeasure n ≤ 10 * (n : ℝ) := by
  have := isProbabilityMeasure_unitCubeMeasure n
  have hunion_ae :
      (⋃ π : Equiv.Perm (Fin n), orderSimplex π) =ᵐ[unitCubeMeasure n] Set.univ := by
    rw [MeasureTheory.ae_eq_univ]
    exact unitCubeMeasure_compl_iUnion_orderSimplex n
  have hpart :
      ∫ x, slackLogSqCont G Δ x ∂unitCubeMeasure n =
        ∑ π : Equiv.Perm (Fin n),
          ∫ x in orderSimplex π, slackLogSqCont G Δ x ∂unitCubeMeasure n := by
    rw [← MeasureTheory.setIntegral_univ, ← setIntegral_congr_set hunion_ae]
    have hfin : (⋃ π ∈ (univ : Finset (Equiv.Perm (Fin n))), orderSimplex π) =
        ⋃ π : Equiv.Perm (Fin n), orderSimplex π := by simp
    rw [← hfin, integral_biUnion_finset univ (fun π _ => measurableSet_orderSimplex π)
      (fun a _ b _ h => pairwiseDisjoint_orderSimplex n trivial trivial h)]
    intro π _
    refine IntegrableOn.congr_fun
      (integrableOn_const (hs := (measure_lt_top _ _).ne))
      (fun x hx => (slackLogSqCont_eq_on_simplex G Δ hx).symm)
      (measurableSet_orderSimplex π)
  rw [hpart]
  have hterm (π : Equiv.Perm (Fin n)) :
      ∫ x in orderSimplex π, slackLogSqCont G Δ x ∂unitCubeMeasure n =
        (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) * slackLogSqSum G Δ π := by
    rw [setIntegral_congr_fun (measurableSet_orderSimplex π)
      (fun x hx => slackLogSqCont_eq_on_simplex G Δ hx),
      setIntegral_const, smul_eq_mul, Measure.real, unitCubeMeasure_orderSimplex,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp_rw [hterm, ← mul_sum]
  calc (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), slackLogSqSum G Δ π
      = ∑ v : Fin n, (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 := by
        simp only [slackLogSqSum]
        rw [sum_comm, mul_sum]
    _ ≤ ∑ _v : Fin n, (10 : ℝ) := sum_le_sum fun v _ => avg_log_sq_availSlack_le_ten hdeg v
    _ = 10 * (n : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private theorem perm_slackLogSqSum_tail_le {n Δ : ℕ} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    {G : SimpleGraph (Fin n)} (hdeg : ∀ v, vertexDegree G v ≤ Δ) :
    ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
      {π | 11 * (n : ℝ) < slackLogSqSum G Δ π}).toReal ≤
      Real.exp (-(n : ℝ) / (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2)) := by
  have := isProbabilityMeasure_unitIooMeasure
  have := isProbabilityMeasure_unitCubeMeasure n
  -- Relate the discrete permutation event to the continuous cube event.
  have hprob_eq :
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
        {π | 11 * (n : ℝ) < slackLogSqSum G Δ π}).toReal =
      (unitCubeMeasure n).real {x | 11 * (n : ℝ) < slackLogSqCont G Δ x} := by
    let E : Set (Fin n → ℝ) := {x | 11 * (n : ℝ) < slackLogSqCont G Δ x}
    let bad : Finset (Equiv.Perm (Fin n)) := univ.filter fun π => 11 * (n : ℝ) < slackLogSqSum G Δ π
    have hE_ae : E =ᵐ[unitCubeMeasure n] ⋃ π ∈ bad, orderSimplex π := by
      have hcompl := unitCubeMeasure_compl_iUnion_orderSimplex n
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hcompl] with x hx
      rw [compl_compl, Set.mem_iUnion] at hx
      obtain ⟨π, hπ⟩ := hx
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, bad, mem_filter, mem_univ, true_and]
      rw [slackLogSqCont_eq_on_simplex G Δ hπ]
      constructor
      · intro hgt; exact ⟨π, hgt, hπ⟩
      · rintro ⟨σ, hgt, hσ⟩
        have heq : σ = π := by
          by_contra hne
          exact Set.disjoint_left.mp (pairwiseDisjoint_orderSimplex n trivial trivial hne) hσ hπ
        exact heq ▸ hgt
    rw [Measure.real, measure_congr hE_ae,
      measure_biUnion_finset (fun a _ b _ h => pairwiseDisjoint_orderSimplex n trivial trivial h)
        (fun π _ => measurableSet_orderSimplex π)]
    simp_rw [unitCubeMeasure_orderSimplex]
    rw [sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [hprob_eq]
  have hint := integral_slackLogSqCont_le hdeg
  have hsub : {x : Fin n → ℝ | 11 * (n : ℝ) < slackLogSqCont G Δ x} ⊆
      {x : Fin n → ℝ | (∫ x', slackLogSqCont G Δ x' ∂unitCubeMeasure n) + (n : ℝ) <
        slackLogSqCont G Δ x} := fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  have hmono : (unitCubeMeasure n).real {x | 11 * (n : ℝ) < slackLogSqCont G Δ x} ≤
      (unitCubeMeasure n).real
        {x | (∫ x', slackLogSqCont G Δ x' ∂unitCubeMeasure n) + (n : ℝ) <
          slackLogSqCont G Δ x} := measureReal_mono hsub
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) (unitCubeMeasure n) :=
    ProbabilityTheory.iIndepFun_pi fun _ => measurable_id.aemeasurable
  have hbd := prop_bounded_diff (Ω := Fin n → ℝ) (P := unitCubeMeasure n)
    (X := fun (i : Fin n) (x : Fin n → ℝ) => x i) hindep
    (fun i => (measurable_pi_apply i).aemeasurable)
    (slackLogSqCont G Δ) (measurable_slackLogSqCont G Δ)
    (fun _ => 3 * (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ))
    (fun _ => by
      have : 0 ≤ Real.log ((Δ + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos Δ)
      positivity)
    (fun i x x' h => slackLogSqCont_bounded_diff hdeg i x x' h)
    (t := (n : ℝ)) (Nat.cast_pos.mpr hn)
  refine hmono.trans (hbd.trans (Real.exp_le_exp.mpr ?_))
  have hsum_d :
      ∑ _i : Fin n, (3 * (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2 =
        (n : ℝ) * (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum_d]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hlog_pos : 0 < Real.log ((Δ + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Δ + 1))
  have hden_pos : 0 < 9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  have hsimp : -2 * (n : ℝ) ^ 2 /
      ((n : ℝ) * (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2)) =
      -2 * (n : ℝ) / (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2) := by
    field_simp
  rw [hsimp]
  rw [div_le_div_iff_of_pos_right hden_pos]
  linarith

/-! ### Per-Step Worst-Case Bound vs. $\Delta \log(\Delta + 1)$ and Theorem 4.6 -/

private theorem step_depth_le_hundred_mul_delta_log {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ) ≤
      100 * (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases eq_or_lt_of_le hΔ with rfl | hΔ2
  · have hclog1 : Nat.clog 2 2 = 1 := by decide
    have hclog2 : Nat.clog 2 3 = 2 := by decide
    simp only [Nat.reduceAdd, hclog1, hclog2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hΔ_ge2 : 2 ≤ Δ := hΔ2
    have htwo_div : 2 / Real.log 2 ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_add4 : Real.log (((Δ + 1 : ℕ) : ℝ) + 3) ≤ 2 * Real.log ((Δ + 1 : ℕ) : ℝ) := by
      have hsq : ((Δ + 1 : ℕ) : ℝ) + 3 ≤ ((Δ + 1 : ℕ) : ℝ) ^ 2 := by
        have hΔR : (2 : ℝ) ≤ Δ := Nat.cast_le.mpr hΔ_ge2
        push_cast; nlinarith
      calc Real.log (((Δ + 1 : ℕ) : ℝ) + 3)
          ≤ Real.log (((Δ + 1 : ℕ) : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log ((Δ + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((Δ + 1 : ℕ) : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he.le
        _ ≤ Real.log ((Δ + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ Δ + 1))
    have hc1 : (Nat.clog 2 (Δ + 1) : ℝ) ≤ 6 * Real.log ((Δ + 1 : ℕ) : ℝ) := by
      have h1 := clog_two_le_log_add_three (Δ + 1)
      have hnn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) + 3) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Δ + 1)])
      have h2 := h1.trans (mul_le_mul_of_nonneg_right htwo_div hnn)
      linarith
    have hc2 : (Nat.clog 2 (Δ + 2) : ℝ) + 1 ≤ 8 * Real.log ((Δ + 1 : ℕ) : ℝ) := by
      have h1 := clog_two_succ_le_log_add_three (Δ + 1)
      have hnn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) + 3) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Δ + 1)])
      have h2 := h1.trans (mul_le_mul_of_nonneg_right htwo_div hnn)
      linarith
    have hprod : ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ) ≤
        96 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2 := by
      have hmul := mul_le_mul hc1 hc2 (by positivity) (by positivity)
      push_cast at hmul ⊢
      nlinarith
    have hlog_le_Δ : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (Δ + 1 : ℕ))
      rw [Nat.cast_add, Nat.cast_one] at h ⊢
      linarith
    nlinarith

/-- **Theorem 4.6 (`main.tex:1254-1314`)**: Algorithm 3 (`algActual`) communicates $O(n)$ bits
with probability at least $1 - 2 \exp(-n / (9 \Delta^2 \log^2(\Delta + 1)))$ on every valid
edge-partitioned $(\Delta + 1)$-coloring instance. -/
theorem thm_high_prob_small_delta :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Δ : ℕ) (G_A G_B : SimpleGraph (Fin n)),
      ValidGraphPartition Δ G_A G_B →
      ((algActual n Δ).toOuterMeasure
        {p | C * (n : ℝ) < (bitsSent p G_A G_B : ℝ)}).toReal ≤
        2 * Real.exp (-(n : ℝ) / (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2)) := by
  let C : ℝ := 12 * setIntConst + 100
  have hC_pos : 0 < C := by dsimp only [C]; linarith [setIntConst_pos]
  refine ⟨C, hC_pos, fun n Δ G_A G_B hvalid => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (algActual 0 Δ).toOuterMeasure
        {p | C * ((0 : ℕ) : ℝ) < (bitsSent p G_A G_B : ℝ)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro p hp hgt
      have hb := algActual_bitsSent_le_worstCase_of_mem_support hp G_A G_B
      simp only [zero_mul, Nat.le_zero] at hb
      rw [Set.mem_ofPred_eq, hb, Nat.cast_zero, mul_zero] at hgt
      exact lt_irrefl _ hgt
    rw [hzero, ENNReal.toReal_zero]
    positivity
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · have hzero : (algActual n 0).toOuterMeasure
        {p | C * (n : ℝ) < (bitsSent p G_A G_B : ℝ)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro p hp hgt
      have hb := algActual_bitsSent_le_worstCase_of_mem_support hp G_A G_B
      simp only [Nat.zero_add, Nat.clog_one_right, mul_zero, zero_mul, Nat.le_zero] at hb
      rw [Set.mem_ofPred_eq, hb, Nat.cast_zero] at hgt
      have : 0 ≤ C * (n : ℝ) := by positivity
      linarith
    rw [hzero, ENNReal.toReal_zero]
    positivity
  -- Main case: `n ≥ 1` and `Δ ≥ 1`.
  set G := G_A ⊔ G_B
  let pTail : ℝ := Real.exp (-(n : ℝ) / (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2))
  have hprob_expand :
      ((algActual n Δ).toOuterMeasure {p | C * (n : ℝ) < (bitsSent p G_A G_B : ℝ)}).toReal =
        (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            ((algActualStepCoinPMF n Δ).toOuterMeasure
              {coins | C * (n : ℝ) < (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal :=
    algActual_toOuterMeasure_toReal _
  let B : ℝ := ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ)
  have hB_pos : 0 < B := by
    dsimp only [B]
    have h1 : 1 ≤ Nat.clog 2 (Δ + 1) := by
      have : 1 < Δ + 1 := by omega
      exact Nat.one_le_iff_ne_zero.mpr (fun h => by
        have := Nat.le_pow_clog one_lt_two (Δ + 1)
        rw [h, pow_zero] at this; omega)
    have : 0 < 2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) := by positivity
    exact_mod_cast this
  have hcond_tail (π : Equiv.Perm (Fin n)) (hgood : slackLogSqSum G Δ π ≤ 11 * (n : ℝ)) :
      ((algActualStepCoinPMF n Δ).toOuterMeasure
        {coins | C * (n : ℝ) < (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal ≤
        pTail := by
    have hsub :
        {coins : Fin n → StepCoins Δ |
          C * (n : ℝ) < (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)} ⊆
        {coins : Fin n → StepCoins Δ |
          setIntConst * (slackLogSqSum G Δ π + (n : ℝ)) + 100 * (n : ℝ) ≤
            (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)} := by
      intro coins hgt
      simp only [Set.mem_ofPred_eq] at hgt ⊢
      have hpos := setIntConst_pos
      dsimp only [C] at hgt
      nlinarith
    have hhoeff := algActual_cond_tail_le π hvalid (t := 100 * (n : ℝ)) (by positivity)
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans (hhoeff.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have hB_le : B ≤ 100 * (Δ : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ) :=
      step_depth_le_hundred_mul_delta_log hΔ
    have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
    have hlog_pos : 0 < Real.log ((Δ + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Δ + 1))
    have hB_sq : B ^ 2 ≤ 10000 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hB_pos.le hB_le 2
      linarith
    have h1 : (n : ℝ) / (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2) ≤
        2 * (100 * (n : ℝ)) ^ 2 / ((n : ℝ) * B ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      nlinarith [sq_nonneg (n : ℝ)]
    change -2 * (100 * (n : ℝ)) ^ 2 / ((n : ℝ) * B ^ 2) ≤
      -(n : ℝ) / (9 * (Δ : ℝ) ^ 2 * (Real.log ((Δ + 1 : ℕ) : ℝ)) ^ 2)
    rw [neg_div, neg_mul, neg_div]
    linarith [h1]
  -- Combine good and bad permutations via a union bound.
  have hbad_perm := perm_slackLogSqSum_tail_le hn hΔ hvalid.degree_le
  have hbad_eq :
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
        {π | 11 * (n : ℝ) < slackLogSqSum G Δ π}).toReal =
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), if 11 * (n : ℝ) < slackLogSqSum G Δ π then (1 : ℝ) else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    by_cases h : 11 * (n : ℝ) < slackLogSqSum G Δ π <;> simp [h]
  rw [hprob_expand]
  have hterm_le (π : Equiv.Perm (Fin n)) :
      ((algActualStepCoinPMF n Δ).toOuterMeasure
        {coins | C * (n : ℝ) < (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal ≤
        (if 11 * (n : ℝ) < slackLogSqSum G Δ π then (1 : ℝ) else 0) + pTail := by
    by_cases hbad : 11 * (n : ℝ) < slackLogSqSum G Δ π
    · simp only [hbad, ↓reduceIte]
      have hle1 : ((algActualStepCoinPMF n Δ).toOuterMeasure
          {coins | C * (n : ℝ) < (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal ≤
          1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
      have hp_nn : 0 ≤ pTail := (Real.exp_pos _).le
      linarith
    · simp only [hbad, ↓reduceIte, zero_add]
      exact hcond_tail π (not_lt.mp hbad)
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            ((algActualStepCoinPMF n Δ).toOuterMeasure
              {coins | C * (n : ℝ) < (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal
      ≤ (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            ((if 11 * (n : ℝ) < slackLogSqSum G Δ π then (1 : ℝ) else 0) + pTail) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => hterm_le π) (by positivity)
    _ = ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
          {π | 11 * (n : ℝ) < slackLogSqSum G Δ π}).toReal + pTail := by
        rw [sum_add_distrib, mul_add, ← hbad_eq, sum_const, card_univ, nsmul_eq_mul]
        congr 1
        field_simp
    _ ≤ 2 * pTail := by linarith

end Papers.arxiv_2404_19081
