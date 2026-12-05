module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Papers.arxiv_2406_10319.RankGenerating
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2406_10319.EdgeSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Integral Formulas and Diagonal Stability Probabilities

Formalizes the multi-dimensional integral formulas and monotonicity for diagonal partial and
complete stable matchings (`arXiv:2406.10319`, Eqs. `(3)`, `(4)`, `(6)`, `(6.6)`):

1. `completeDiagKernel`, `diagStabilityProb`, `partialDiagKernel`, `partialDiagIntegral`.
2. `prob_diagPartialStable_and_totalRankLeft_eq`, `prob_diagCompleteStable_and_totalRankLeft_eq`,
   `sum_prob_isStable_and_totalRankLeft`.
3. `prob_diagPartialStable_eq`, `prob_diagCompleteStable_eq`,
   `prob_galeShapley_eq_diagPartialMatching_le`, `diagStabilityProb_mono`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open MeasureTheory ProbabilityTheory TauCeti.Probability Polynomial
open scoped ENNReal BigOperators

/-! ### 1. Kernels and Integral Definitions -/

/-- Integrand kernel for the stability probability of the diagonal complete matching on
`Fin n × Fin n` at edge probability `p`. -/
def completeDiagKernel (n : ℕ) (p : ℝ) (x y : Fin n → ℝ) : ℝ :=
  p ^ n * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * y j)

theorem completeDiagKernel_def (n : ℕ) (p : ℝ) (x y : Fin n → ℝ) :
    completeDiagKernel n p x y =
      p ^ n * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * y j) := by rfl

@[simp, grind =]
theorem completeDiagKernel_apply (n : ℕ) (p : ℝ) (x y : Fin n → ℝ) :
    completeDiagKernel n p x y =
      p ^ n * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * y j) := by rfl

/-- Multi-dimensional integral `P_n(p)` representing the stability probability of a fixed
complete matching on `Fin n × Fin n` under `constrainedModelLaw n p`. -/
noncomputable def diagStabilityProb (n : ℕ) (p : ℝ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
    ∫ y in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      completeDiagKernel n p x y

theorem diagStabilityProb_def (n : ℕ) (p : ℝ) :
    diagStabilityProb n p =
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        ∫ y in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
          completeDiagKernel n p x y := by rfl

/-- Integrand kernel for the stability probability of the diagonal partial matching of size
`ℓ ≤ n` on `Fin n × Fin n` at edge probability `p`. -/
def partialDiagKernel (n ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) : ℝ :=
  p ^ ℓ * (1 - p) ^ ((n - ℓ) ^ 2) *
    (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * y j)) *
    (∏ i : Fin ℓ, (1 - p * x i) ^ (n - ℓ)) *
    (∏ j : Fin ℓ, (1 - p * y j) ^ (n - ℓ))

theorem partialDiagKernel_def (n ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) :
    partialDiagKernel n ℓ p x y =
      p ^ ℓ * (1 - p) ^ ((n - ℓ) ^ 2) *
        (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * y j)) *
        (∏ i : Fin ℓ, (1 - p * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - p * y j) ^ (n - ℓ)) := by rfl

@[simp, grind =]
theorem partialDiagKernel_apply (n ℓ : ℕ) (p : ℝ) (x y : Fin ℓ → ℝ) :
    partialDiagKernel n ℓ p x y =
      p ^ ℓ * (1 - p) ^ ((n - ℓ) ^ 2) *
        (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - p * x i * y j)) *
        (∏ i : Fin ℓ, (1 - p * x i) ^ (n - ℓ)) *
        (∏ j : Fin ℓ, (1 - p * y j) ^ (n - ℓ)) := by rfl

/-- Multi-dimensional integral representing the stability probability of a fixed partial matching
of size `ℓ ≤ n` under `constrainedModelLaw n p`. -/
noncomputable def partialDiagIntegral (n ℓ : ℕ) (p : ℝ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
    ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
      partialDiagKernel n ℓ p x y

theorem partialDiagIntegral_def (n ℓ : ℕ) (p : ℝ) :
    partialDiagIntegral n ℓ p =
      ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
        ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          partialDiagKernel n ℓ p x y := by rfl

/-! ### 2. Joint Rank-Stability Integral Formulas (Eqs. `(6.6)` and `(4)`) -/

/-- Exact integral formula for the joint probability that `diagPartialMatching n ℓ hℓ` is stable
and has left total rank `k` (`\eqref{6.6}`). -/
theorem prob_diagPartialStable_and_totalRankLeft_eq {n ℓ : ℕ} (hℓ : ℓ ≤ n) {k : ℕ} (hk : ℓ ≤ k)
    (p : unitInterval) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n ℓ hℓ) ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) (diagPartialMatching n ℓ hℓ) = k} =
      (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
            (rankGenPoly ℓ (p : ℝ) x y).coeff (k - ℓ) *
              (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
              (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) := by
  classical
  let Target : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
      (OffDiagPair n ℓ → ℝ × ℝ × Bool)) :=
    {s | (∀ i : Fin ℓ, s.1 i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : Fin ℓ, s.2.1 j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin ℓ, s.2.2.1 i = true) ∧
      (∀ e : OffDiagPair n ℓ, goodOff s.1 s.2.1 e (s.2.2.2 e)) ∧
      (∑ e : OffDiagPair n ℓ, rankBit s.1 e (s.2.2.2 e)) = k - ℓ}
  have hmTarget : MeasurableSet Target := by
    have hm1 : MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
        (OffDiagPair n ℓ → ℝ × ℝ × Bool) | ∀ i : Fin ℓ, s.1 i ∈ Set.Icc (0 : ℝ) 1} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i |>.comp measurable_fst)
        measurableSet_Icc
    have hm2 : MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
        (OffDiagPair n ℓ → ℝ × ℝ × Bool) | ∀ j : Fin ℓ, s.2.1 j ∈ Set.Icc (0 : ℝ) 1} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        (measurable_pi_apply j |>.comp (measurable_fst.comp measurable_snd)) measurableSet_Icc
    have hm3 : MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
        (OffDiagPair n ℓ → ℝ × ℝ × Bool) | ∀ i : Fin ℓ, s.2.2.1 i = true} := by
      rw [show {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
          (OffDiagPair n ℓ → ℝ × ℝ × Bool) | ∀ i : Fin ℓ, s.2.2.1 i = true} =
          ⋂ i : Fin ℓ, (fun s ↦ s.2.2.1 i) ⁻¹' {true} from by ext s; simp]
      exact MeasurableSet.iInter fun i ↦
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
          (measurableSet_singleton true)
    have hm_good_e : ∀ e : OffDiagPair n ℓ,
        MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
          (OffDiagPair n ℓ → ℝ × ℝ × Bool) | goodOff s.1 s.2.1 e (s.2.2.2 e)} := fun e ↦ by
      let mWe : ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
          (OffDiagPair n ℓ → ℝ × ℝ × Bool)) → ℝ × ℝ × Bool := fun s ↦ s.2.2.2 e
      have hmWe : Measurable mWe := (measurable_pi_apply e).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hm_adm : MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
          (OffDiagPair n ℓ → ℝ × ℝ × Bool) | (s.2.2.2 e).2.2 = true} :=
        (measurable_snd.comp (measurable_snd.comp hmWe)) (measurableSet_singleton true)
      simp_rw [goodOff_def]
      split_ifs with hu hv hv
      · have hltX : MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
            (OffDiagPair n ℓ → ℝ × ℝ × Bool) | (s.2.2.2 e).1 < s.1 (⟨e.1.1, hu⟩ : Fin ℓ)} :=
          measurableSet_lt (measurable_fst.comp hmWe)
            ((measurable_pi_apply (⟨e.1.1, hu⟩ : Fin ℓ)).comp measurable_fst)
        have hgtY : MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
            (OffDiagPair n ℓ → ℝ × ℝ × Bool) |
            s.2.1 (⟨e.1.2, hv⟩ : Fin ℓ) < (s.2.2.2 e).2.1} :=
          measurableSet_lt
            ((measurable_pi_apply (⟨e.1.2, hv⟩ : Fin ℓ)).comp (measurable_fst.comp measurable_snd))
            (measurable_fst.comp (measurable_snd.comp hmWe))
        exact (hm_adm.inter hltX).compl.union (hm_adm.inter (hltX.inter hgtY))
      · exact (hm_adm.inter (measurableSet_lt (measurable_fst.comp hmWe)
          ((measurable_pi_apply (⟨e.1.1, hu⟩ : Fin ℓ)).comp measurable_fst))).compl
      · exact (hm_adm.inter (measurableSet_lt (measurable_fst.comp (measurable_snd.comp hmWe))
          ((measurable_pi_apply (⟨e.1.2, hv⟩ : Fin ℓ)).comp
            (measurable_fst.comp measurable_snd)))).compl
      · exact hm_adm.compl
    have hm_bit : Measurable fun s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
        (OffDiagPair n ℓ → ℝ × ℝ × Bool) ↦ ∑ e : OffDiagPair n ℓ, rankBit s.1 e (s.2.2.2 e) :=
      Finset.measurable_sum Finset.univ fun e _ ↦ by
        let mWe : ((Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
            (OffDiagPair n ℓ → ℝ × ℝ × Bool)) → ℝ × ℝ × Bool := fun s ↦ s.2.2.2 e
        have hmWe : Measurable mWe := (measurable_pi_apply e).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
        have hm_adm : MeasurableSet {s : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × (Fin ℓ → Bool) ×
            (OffDiagPair n ℓ → ℝ × ℝ × Bool) | (s.2.2.2 e).2.2 = true} :=
          (measurable_snd.comp (measurable_snd.comp hmWe)) (measurableSet_singleton true)
        simp_rw [rankBit_def]; split_ifs with hu hv
        · exact measurable_const.ite (hm_adm.inter (measurableSet_lt (measurable_fst.comp hmWe)
            ((measurable_pi_apply (⟨e.1.1, hu⟩ : Fin ℓ)).comp measurable_fst))) measurable_const
        · exact measurable_const
        · exact measurable_const
    rw [show Target = {s | ∀ i, s.1 i ∈ Set.Icc 0 1} ∩ ({s | ∀ j, s.2.1 j ∈ Set.Icc 0 1} ∩
        ({s | ∀ i, s.2.2.1 i = true} ∩ ((⋂ e, {s | goodOff s.1 s.2.1 e (s.2.2.2 e)}) ∩
          (fun s ↦ ∑ e, rankBit s.1 e (s.2.2.2 e)) ⁻¹' {k - ℓ}))) from by ext s; simp [Target]]
    exact hm1.inter (hm2.inter (hm3.inter ((MeasurableSet.iInter hm_good_e).inter
      (hm_bit (measurableSet_singleton _)))))
  have hae_eq : constrainedModelLaw n p {z : ModelSpace n |
      StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
          (diagPartialMatching n ℓ hℓ) ∧
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) (diagPartialMatching n ℓ hℓ) = k} =
      splitDiagLaw n ℓ p Target := by
    rw [← (measurePreserving_splitDiagCoords n ℓ hℓ p).measure_preimage hmTarget.nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [ae_tieFree_constrainedModelLaw n p] with z ⟨hX, hY, hXIoc, hYIoc⟩
    simp only [Set.mem_preimage]
    rw [isStable_and_totalRankLeft_iff_split hℓ k hk hX hY]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, h1, h2, h3⟩, fun ⟨_, _, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    · intro i; rw [splitDiagCoords_def]; exact Set.Ioc_subset_Icc_self (hXIoc _ _)
    · intro j; rw [splitDiagCoords_def]; exact Set.Ioc_subset_Icc_self (hYIoc _ _)
  rw [Measure.real, hae_eq, splitDiagLaw_def]
  rw [Measure.prod_apply hmTarget]
  have hinner1 : ∀ x : Fin ℓ → ℝ,
      ((Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1).prod
        ((Measure.pi fun _ : Fin ℓ ↦ bernoulliMeasure true false p).prod
          (Measure.pi fun _ : OffDiagPair n ℓ ↦ edgeLaw p))) (Prod.mk x ⁻¹' Target) =
      ∫⁻ y, (if (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) then
        ENNReal.ofReal ((p : ℝ) ^ ℓ * ((1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
          (rankGenPoly ℓ (p : ℝ) x y).coeff (k - ℓ) *
          (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
          (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))))
        else 0) ∂(Measure.pi fun _ : Fin ℓ ↦ uniformMeasure 0 1) := by
    intro x
    rw [Measure.prod_apply (hmTarget.preimage measurable_prodMk_left)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hxy hnot]
      have hpre_xy : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' Target) =
          (Set.univ.pi fun _ : Fin ℓ ↦ ({true} : Set Bool)) ×ˢ
            {w : OffDiagPair n ℓ → ℝ × ℝ × Bool |
              (∀ e, goodOff x y e (w e)) ∧ (∑ e, rankBit x e (w e)) = k - ℓ} := by
        ext ⟨a, w⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Target, Set.mem_prod, Set.mem_pi,
          Set.mem_univ, Set.mem_singleton_iff, forall_true_left]
        exact ⟨fun ⟨_, _, ha, hg, hs⟩ ↦ ⟨ha, hg, hs⟩,
          fun ⟨ha, hg, hs⟩ ↦ ⟨hxy.1, hxy.2, ha, hg, hs⟩⟩
      rw [hpre_xy, Measure.prod_prod, Measure.pi_pi]
      simp only [bernoulliMeasure_true, Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow p.2.1]
      rw [offDiag_fiber_measure hℓ p hxy.1 hxy.2 (k - ℓ), ← ENNReal.ofReal_mul (pow_nonneg p.2.1 _)]
    · rw [ite_eq_right_iff.mpr fun hyes ↦ absurd hyes hxy]
      have hempty : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' Target) = ∅ := by
        ext ⟨a, w⟩; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hT; exact hxy ⟨hT.1, hT.2.1⟩
      rw [hempty, measure_empty]
  simp_rw [hinner1]
  let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  let K : (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → ℝ := fun x y ↦
    (rankGenPoly ℓ (p : ℝ) x y).coeff (k - ℓ) *
      (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
      (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))
  let C : ℝ := (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2)
  have hC_nn : 0 ≤ C := mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have hK_nn : ∀ {x y}, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) →
      0 ≤ K x y := fun hx hy ↦
    mul_nonneg (mul_nonneg (coeff_rankGenPoly_nonneg ⟨p.2.1, p.2.2⟩ hx hy _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (sub_nonneg.mpr
        (by nlinarith [p.2.1, p.2.2, (hx i).1, (hx i).2])) _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (sub_nonneg.mpr
        (by nlinarith [p.2.1, p.2.2, (hy j).1, (hy j).2])) _)
  have hcontK : Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦ K xy.1 xy.2 := by
    have hc : Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
        (rankGenPoly ℓ (p : ℝ) xy.1 xy.2).coeff (k - ℓ) := by
      simp_rw [coeff_rankGenPoly_eq_sum_powersetCard]; fun_prop
    exact (hc.mul (by fun_prop)).mul (by fun_prop)
  have hcompactCube : IsCompact Cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [pi_uniformMeasure_zero_one_eq_restrict]
  have hl1 : ∫⁻ x, (∫⁻ y,
      (if (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) then
        ENNReal.ofReal ((p : ℝ) ^ ℓ * ((1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
          (rankGenPoly ℓ (p : ℝ) x y).coeff (k - ℓ) *
          (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
          (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))))
        else 0) ∂volume.restrict Cube) ∂volume.restrict Cube =
      ENNReal.ofReal C * ∫⁻ x in Cube, ∫⁻ y in Cube, ENNReal.ofReal (K x y) := by
    rw [← lintegral_const_mul _ (hcontK.measurable.ennreal_ofReal.lintegral_prod_right')]
    refine setLIntegral_congr_fun hmeasCube fun x hx ↦ ?_
    have hx' : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hx i trivial
    have hky : Measurable fun y : Fin ℓ → ℝ ↦ ENNReal.ofReal (K x y) :=
      (hcontK.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    rw [← lintegral_const_mul (ENNReal.ofReal C) hky]
    refine setLIntegral_congr_fun hmeasCube fun y hy ↦ ?_
    have hy' : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hy j trivial
    simp only [hx', hy', and_self]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ ↦ trivial) h), ← ENNReal.ofReal_mul hC_nn]
    congr 1; dsimp only [C, K]; ring
  rw [hl1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem hmeasCube] with x hx
        exact setIntegral_nonneg hmeasCube fun y hy ↦
          hK_nn (fun i ↦ hx i trivial) (fun j ↦ hy j trivial))
    (integrableOn_integral_cube hcontK).aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun hmeasCube fun x hx ↦ ?_
  refine (ofReal_integral_eq_lintegral_ofReal
    ((hcontK.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      hcompactCube) ?_).symm
  filter_upwards [ae_restrict_mem hmeasCube] with y hy
  exact hK_nn (fun i ↦ hx i trivial) (fun j ↦ hy j trivial)

/-- Exact integral formula for the joint probability that the complete diagonal matching is stable
and has left total rank `k` (`\eqref{4}`). -/
theorem prob_diagCompleteStable_and_totalRankLeft_eq {n k : ℕ} (hk : n ≤ k) (p : unitInterval) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n n le_rfl) ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) (diagPartialMatching n n le_rfl) = k} =
      (p : ℝ) ^ n *
        ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
          ∫ y in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            (rankGenPoly n (p : ℝ) x y).coeff (k - n) := by
  have h := prob_diagPartialStable_and_totalRankLeft_eq (le_rfl : n ≤ n) hk p
  simp only [Nat.sub_self, sq, mul_zero, pow_zero, mul_one, Finset.prod_const_one] at h
  exact h

/-- Sum of joint stability and total-rank probabilities over a finite set `T ⊆ [ℓ, ∞)`. -/
theorem sum_prob_isStable_and_totalRankLeft {n ℓ : ℕ} (hℓ : ℓ ≤ n) (p : unitInterval)
    (T : Finset ℕ) (hT : ∀ m ∈ T, ℓ ≤ m) :
    ∑ m ∈ T, (constrainedModelLaw n p).real {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n ℓ hℓ) ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) (diagPartialMatching n ℓ hℓ) = m} =
      (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
          ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
            (∑ m ∈ T, (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ)) *
              (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
              (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ)) := by
  let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  have hcompactCube : IsCompact Cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let Km (m : ℕ) (x y : Fin ℓ → ℝ) : ℝ :=
    (rankGenPoly ℓ (p : ℝ) x y).coeff (m - ℓ) *
      (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
      (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))
  have hcontKm : ∀ m : ℕ, Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦ Km m xy.1 xy.2 := by
    intro m
    have hc : Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
        (rankGenPoly ℓ (p : ℝ) xy.1 xy.2).coeff (m - ℓ) := by
      simp_rw [coeff_rankGenPoly_eq_sum_powersetCard]; fun_prop
    exact (hc.mul (by fun_prop)).mul (by fun_prop)
  have hsum_rw : ∑ m ∈ T, (constrainedModelLaw n p).real {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n ℓ hℓ) ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) (diagPartialMatching n ℓ hℓ) = m} =
      (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        ∑ m ∈ T, ∫ x in Cube, ∫ y in Cube, Km m x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦
      prob_diagPartialStable_and_totalRankLeft_eq hℓ (hT m hm) p
  rw [hsum_rw]
  congr 1
  have hint_outer : ∀ m ∈ T, IntegrableOn (fun x : Fin ℓ → ℝ ↦ ∫ y in Cube, Km m x y) Cube :=
    fun m _ ↦ integrableOn_integral_cube (hcontKm m)
  rw [← integral_finsetSum T hint_outer]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x _ ↦ ?_
  have hint_inner : ∀ m ∈ T, IntegrableOn (fun y : Fin ℓ → ℝ ↦ Km m x y) Cube := fun m _ ↦
    ((hcontKm m).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      hcompactCube
  rw [← integral_finsetSum T hint_inner]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
  simp only [Km, Finset.sum_mul]

/-! ### 3. Marginal Stability Probabilities and Monotonicity -/

/-- Exact integral formula for the stability probability of `diagPartialMatching n ℓ hℓ`. -/
theorem prob_diagPartialStable_eq {n ℓ : ℕ} (hℓ : ℓ ≤ n) (p : unitInterval) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n ℓ hℓ)} =
      partialDiagIntegral n ℓ (p : ℝ) := by
  set D := diagPartialMatching n ℓ hℓ
  have hpart : {z : ModelSpace n |
      StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D} =
      ⋃ m ∈ Finset.Icc ℓ (ℓ ^ 2),
        {z : ModelSpace n |
          StableMatching.IsStable (rowPref (Function.curry z.1))
            (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
          StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) D = m} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hstab ↦ ⟨_, ?_, hstab, rfl⟩, fun ⟨_, _, hstab, _⟩ ↦ hstab⟩
    have hc : D.card = ℓ := card_diagPartialMatching n ℓ hℓ
    rw [← hc]
    exact totalRankLeft_mem_Icc_of_isStable hstab
  have hdisj : Set.PairwiseDisjoint (Finset.Icc ℓ (ℓ ^ 2) : Set ℕ) fun m ↦
      {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) D = m} := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ m ∈ Finset.Icc ℓ (ℓ ^ 2), MeasurableSet {z : ModelSpace n |
      StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) D = m} := fun m _ ↦
    (measurableSet_isStable n D).inter (measurable_totalRankLeft n D (measurableSet_singleton m))
  rw [hpart, measureReal_biUnion_finset hdisj hmeas,
    sum_prob_isStable_and_totalRankLeft hℓ p (Finset.Icc ℓ (ℓ ^ 2))
      (fun m hm ↦ (Finset.mem_Icc.mp hm).1)]
  simp_rw [sum_coeff_rankGenPoly_Icc_sq_eq_eval_one]
  let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  rw [partialDiagIntegral_def]
  have h1 : ∀ x : Fin ℓ → ℝ,
      (p : ℝ) ^ ℓ * (1 - (p : ℝ)) ^ ((n - ℓ) ^ 2) *
        (∫ y in Cube,
          (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j)) *
            (∏ i : Fin ℓ, (1 - (p : ℝ) * x i) ^ (n - ℓ)) *
            (∏ j : Fin ℓ, (1 - (p : ℝ) * y j) ^ (n - ℓ))) =
      ∫ y in Cube, partialDiagKernel n ℓ (p : ℝ) x y := by
    intro x
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
    rw [partialDiagKernel_def]; ring
  rw [← integral_const_mul]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x _ ↦ h1 x

/-- Exact integral formula for the stability probability of the complete diagonal matching
(`\eqref{3}`, part 1). -/
theorem prob_diagCompleteStable_eq (n : ℕ) (p : unitInterval) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n n le_rfl)} =
      diagStabilityProb n (p : ℝ) := by
  rw [prob_diagPartialStable_eq le_rfl p, partialDiagIntegral_def, diagStabilityProb_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x _ ↦ ?_
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
  simp

/-- Upper bound for the probability that Gale–Shapley outputs `diagPartialMatching n ℓ hℓ`
(`\eqref{6}`). -/
theorem prob_galeShapley_eq_diagPartialMatching_le {n ℓ : ℕ} (hℓ : ℓ ≤ n) (p : unitInterval) :
    (constrainedModelLaw n p).real {z : ModelSpace n |
        StableMatching.galeShapley (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) =
          diagPartialMatching n ℓ hℓ} ≤
      partialDiagIntegral n ℓ (p : ℝ) := by
  rw [← prob_diagPartialStable_eq hℓ p]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  rw [Set.mem_ofPred_eq] at hz ⊢
  rw [← hz]
  exact StableMatching.isStable_galeShapley _ _ _

private theorem diagStabilityProb_eq_scaled_integral (n : ℕ) {p : ℝ} (hp : 0 < p) :
    diagStabilityProb n p =
      ∫ u in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (Real.sqrt p)),
        ∫ v in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) (Real.sqrt p)),
          ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - u i * v j) := by
  set r := Real.sqrt p
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r * r = p := Real.mul_self_sqrt hp.le
  have hmap1 : Measure.map (fun t : ℝ ↦ r * t) (uniformMeasure 0 1) =
      ENNReal.ofReal r⁻¹ • volume.restrict (Set.Icc 0 r) := by
    have haff := map_uniformMeasure_affine (a := 0) (b := r) hr
    simp only [zero_add, sub_zero] at haff
    rw [haff, uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_inv_of_pos hr,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hmap_pi : Measure.map (fun (x : Fin n → ℝ) (i : Fin n) ↦ r * x i)
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
      ENNReal.ofReal ((r ^ n)⁻¹) •
        volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Icc 0 r) := by
    have hpi := (Measure.pi_map_pi (μ := fun _ : Fin n ↦ uniformMeasure 0 1)
      (f := fun _ (t : ℝ) ↦ r * t) (fun _ ↦ (measurable_const_mul r).aemeasurable)).symm
    rw [← hpi]
    simp_rw [hmap1]
    have : ∀ _ : Fin n, IsFiniteMeasure (ENNReal.ofReal r⁻¹ • volume.restrict (Set.Icc 0 r)) :=
      fun _ ↦ Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      MeasureTheory.volume_pi,
      (by ext f; simp [Pi.le_def, forall_and] :
        Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 r) =
          Set.univ.pi fun i ↦ s i ∩ Set.Icc 0 r),
      Measure.pi_pi]
    simp [Measure.restrict_apply' measurableSet_Icc, Finset.prod_mul_distrib, Finset.prod_const,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hr.le), inv_pow]
  let Cube1 := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  let Cuber := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) r
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u v ↦
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - u i * v j)
  have hcontG : Continuous fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦ G uv.1 uv.2 := by fun_prop
  have hscale_step : ∀ {f : (Fin n → ℝ) → ℝ},
      AEStronglyMeasurable f (volume.restrict Cuber) →
      (∫ u in Cuber, f u) = r ^ n * ∫ x in Cube1, f (fun i ↦ r * x i) := by
    intro f hf
    have hmeas_scale : AEMeasurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ r * x i)
        (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
      (Measurable.of_eval fun i ↦ (measurable_const_mul r).comp
        (measurable_pi_apply i)).aemeasurable
    have hfm : AEStronglyMeasurable f
        (Measure.map (fun (x : Fin n → ℝ) (i : Fin n) ↦ r * x i)
          (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1)) := by
      rw [hmap_pi]
      exact hf.smul_measure _
    have him := integral_map hmeas_scale hfm
    rw [hmap_pi, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le n)),
      smul_eq_mul, pi_uniformMeasure_zero_one_eq_restrict] at him
    have hpow_ne : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
    calc
      ∫ u in Cuber, f u = r ^ n * ((r ^ n)⁻¹ * ∫ u in Cuber, f u) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
      _ = r ^ n * ∫ x in Cube1, f (fun i ↦ r * x i) := by rw [him]
  have haesm_outer : AEStronglyMeasurable (fun u : Fin n → ℝ ↦ ∫ v in Cuber, G u v)
      (volume.restrict Cuber) :=
    hcontG.aestronglyMeasurable.integral_prod_right'
  rw [hscale_step haesm_outer]
  have hinner : ∀ x : Fin n → ℝ,
      ∫ v in Cuber, G (fun i ↦ r * x i) v =
        r ^ n * ∫ y in Cube1, G (fun i ↦ r * x i) (fun j ↦ r * y j) := fun x ↦
    hscale_step (hcontG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  simp_rw [hinner]
  rw [integral_const_mul, ← mul_assoc, ← mul_pow, hr2,
    diagStabilityProb_def, ← integral_const_mul]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
  rw [completeDiagKernel_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [G]
  calc
    1 - p * x i * y j = 1 - (r * r) * x i * y j := by rw [hr2]
    _ = 1 - r * x i * (r * y j) := by ring

/-- `diagStabilityProb n` is monotone on `[0, 1]`. -/
theorem diagStabilityProb_mono (n : ℕ) : MonotoneOn (diagStabilityProb n) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  have hq_nn : 0 ≤ diagStabilityProb n q := by
    rw [← prob_diagCompleteStable_eq n ⟨q, hq⟩]
    exact measureReal_nonneg
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [diagStabilityProb_def]
    · have hp0 : diagStabilityProb n 0 = 0 := by
        simp [diagStabilityProb_def, zero_pow hn]
      rwa [hp0]
  · have hq_pos : 0 < q := hp_pos.trans_le hpq
    rw [diagStabilityProb_eq_scaled_integral n hp_pos,
      diagStabilityProb_eq_scaled_integral n hq_pos]
    set rp := Real.sqrt p
    set rq := Real.sqrt q
    have hrpq : rp ≤ rq := Real.sqrt_le_sqrt hpq
    have hrq1 : rq ≤ 1 := by
      calc
        rq = Real.sqrt q := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq.2
        _ = 1 := Real.sqrt_one
    let Cubep := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) rp
    let Cubeq := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) rq
    let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u v ↦
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - u i * v j)
    have hcontG : Continuous fun uv : (Fin n → ℝ) × (Fin n → ℝ) ↦ G uv.1 uv.2 := by fun_prop
    have hsub : Cubep ⊆ Cubeq := fun u hu i _ ↦
      ⟨(hu i trivial).1, (hu i trivial).2.trans hrpq⟩
    have hcomp_q : IsCompact Cubeq := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hmeas_p : MeasurableSet Cubep := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hmeas_q : MeasurableSet Cubeq := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hG_nn : ∀ {u v}, u ∈ Cubeq → v ∈ Cubeq → 0 ≤ G u v := by
      intro u v hu hv
      refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ?_
      have hui := hu i trivial; have hvj := hv j trivial
      have hui1 : u i ≤ 1 := hui.2.trans hrq1
      have hvj1 : v j ≤ 1 := hvj.2.trans hrq1
      nlinarith [hui.1, hvj.1, hui1, hvj1]
    have hint_p : IntegrableOn (fun u ↦ ∫ v in Cubep, G u v) Cubep :=
      integrableOn_integral_cube hcontG
    have hint_pq : IntegrableOn (fun u ↦ ∫ v in Cubeq, G u v) Cubeq :=
      integrableOn_integral_cube hcontG
    calc
      ∫ u in Cubep, ∫ v in Cubep, G u v
        ≤ ∫ u in Cubep, ∫ v in Cubeq, G u v := by
          refine setIntegral_mono_on hint_p (hint_pq.mono_set hsub) hmeas_p fun u hu ↦ ?_
          refine setIntegral_mono_set
            ((hcontG.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
              hcomp_q) ?_ (Filter.Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem hmeas_q] with v hv
          exact hG_nn (hsub hu) hv
      _ ≤ ∫ u in Cubeq, ∫ v in Cubeq, G u v := by
          refine setIntegral_mono_set hint_pq ?_ (Filter.Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem hmeas_q] with u hu
          exact setIntegral_nonneg hmeas_q fun v hv ↦ hG_nn hu hv

end Papers.arxiv_2406_10319
