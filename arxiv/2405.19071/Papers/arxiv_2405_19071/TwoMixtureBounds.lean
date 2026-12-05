module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19071.MixturesAndModels
public import Papers.arxiv_2405_19071.TheoreticalLimits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on Two-Algorithm Mixtures for Online Bin Stretching

This module formalizes under standard Lean axioms the lower-bound methodology and `29 / 24`
impossibility bound for randomized online bin stretching algorithms in the two-algorithm mixture
class $\mathcal{M}_2$ developed by Lhomme, Catusse, and Brauner (`arXiv:2405.19071v1`).

## Main declarations

* `Papers.arxiv_2405_19071.twoMixturePayoff`,
  `Papers.arxiv_2405_19071.FiniteMixedStrategy.expectedPayoff`,
  `Papers.arxiv_2405_19071.BehavioralOnlineAlg.IsInMixtureClass`: weighted stretching payoff of a
  two-algorithm pair `(A₁, A₂)` under probability `p`, finite-mixture expected payoffs, and Kuhn
  trajectory characterization of behavioral online algorithms belonging to $\mathcal{M}_k$.
* `Papers.arxiv_2405_19071.twoMixturePayoff_sub_abs_mul_le`,
  `Papers.arxiv_2405_19071.twoMixturePayoff_neighborhood_forall`,
  `Papers.arxiv_2405_19071.twoMixturePayoff_neighborhood_exists`: pointwise `m`-Lipschitz
  perturbation bound in the mixing probability `p`, together with both the universal and
  adversarial neighborhood lower-bound formulations.
* `Papers.arxiv_2405_19071.gridStep`, `Papers.arxiv_2405_19071.gridProb`,
  `Papers.arxiv_2405_19071.exists_gridProb_abs_sub_le`,
  `Papers.arxiv_2405_19071.gridScheme_sound_discretized`: uniform `[0, 1 / 2]` probability grid
  with step `δ = 1 / (4 N)` and soundness of the `N`-point minimax lower-bound verification scheme
  across all `p' ∈ [0, 1]` via `(p', A₁, A₂) ↔ (1 - p', A₂, A₁)` symmetry.
* `Papers.arxiv_2405_19071.AdvTree2`, `Papers.arxiv_2405_19071.checkAdvTree2`,
  `Papers.arxiv_2405_19071.exists_fitsInUnitBins_of_checkAdvTree2`: certified symmetric two-bin
  adversarial decision trees and structural-induction soundness over rational `[p_lo, p_hi]`
  intervals.
* `Papers.arxiv_2405_19071.exists_fitsInUnitBins_two_le_twoMixturePayoff`,
  `Papers.arxiv_2405_19071.FiniteMixedStrategy.exists_instance_le_expectedPayoff_two`,
  `Papers.arxiv_2405_19071.twenty_nine_div_twenty_four_le_randWorstCase_of_isInMixtureClass_two`,
  `Papers.arxiv_2405_19071.not_isCompetitiveRand_of_isInMixtureClass_two`: unconditional `29 / 24`
  lower bound on every algorithm in $\mathcal{M}_2$ when `m = 2` bins are available.

## Source correspondence

* Section 4.3 (`source_2.tex`, lines 783–790): two-algorithm mixture class $\mathcal{M}_2$ and
  parallel two-player payoff `p * f(I, A₁(I)) + (1 - p) * f(I, A₂(I))`.
* Section 4.3, Property 4.4 (`source_2.tex`, lines 791–801): Lipschitz neighborhood lower bound
  `v - |p - p'| * m`.
* Section 4.3, Algorithm 1 (`\label{alg:cap}`, `source_2.tex`, lines 803–866): `N`-point minimax
  grid scheme on `(0, 1 / 2)` with margin `t + m * δ` (`δ = 1 / (4 N)`).
* Section 4.3, Theorem 4.5 (`source_2.tex`, lines 868–925): no randomized algorithm in
  $\mathcal{M}_2$ achieves a competitive ratio smaller than `29 / 24` for `2`-bin online bin
  stretching.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_19071

open MeasureTheory

/-! ### Two-Algorithm Mixture Payoff and Bridge to Finite/Behavioral Mixture Classes -/

/-- Weighted online bin stretching payoff of running deterministic algorithm `A₁` with weight `p`
and `A₂` with weight `1 - p` on item sequence `I` across `m` bins. -/
def twoMixturePayoff (m : ℕ) (p : ℝ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) : ℝ :=
  p * stretchingPayoff m I (A₁.run I) + (1 - p) * stretchingPayoff m I (A₂.run I)

theorem twoMixturePayoff_def (m : ℕ) (p : ℝ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    twoMixturePayoff m p A₁ A₂ I =
      p * stretchingPayoff m I (A₁.run I) + (1 - p) * stretchingPayoff m I (A₂.run I) :=
  rfl

@[simp, grind =]
theorem twoMixturePayoff_zero (m : ℕ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    twoMixturePayoff m 0 A₁ A₂ I = stretchingPayoff m I (A₂.run I) := by
  simp [twoMixturePayoff]

@[simp, grind =]
theorem twoMixturePayoff_one (m : ℕ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    twoMixturePayoff m 1 A₁ A₂ I = stretchingPayoff m I (A₁.run I) := by
  simp [twoMixturePayoff]

@[simp, grind =]
theorem twoMixturePayoff_self (m : ℕ) (p : ℝ) (A : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    twoMixturePayoff m p A A I = stretchingPayoff m I (A.run I) := by
  rw [twoMixturePayoff_def]
  ring

/-- Swapping the two deterministic algorithms while replacing `p` with `1 - p` preserves
`twoMixturePayoff`. -/
theorem twoMixturePayoff_one_sub (m : ℕ) (p : ℝ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    twoMixturePayoff m (1 - p) A₂ A₁ I = twoMixturePayoff m p A₁ A₂ I := by
  rw [twoMixturePayoff_def, twoMixturePayoff_def]
  ring

/-- Nonnegativity of `twoMixturePayoff` on valid `FitsInUnitBins m` instances for `p ∈ [0, 1]`. -/
theorem twoMixturePayoff_nonneg {m : ℕ} [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) {I : List ℝ} (hI : FitsInUnitBins m I) :
    0 ≤ twoMixturePayoff m p A₁ A₂ I := by
  have hf₁ : 0 ≤ stretchingPayoff m I (A₁.run I) := stretchingPayoff_nonneg hI (A₁.run I)
  have hf₂ : 0 ≤ stretchingPayoff m I (A₂.run I) := stretchingPayoff_nonneg hI (A₂.run I)
  rw [twoMixturePayoff_def]
  exact add_nonneg (mul_nonneg hp.1 hf₁) (mul_nonneg (sub_nonneg.mpr hp.2) hf₂)

/-- Upper bound `twoMixturePayoff ≤ m` on valid `FitsInUnitBins m` instances for `p ∈ [0, 1]`. -/
theorem twoMixturePayoff_le_bins {m : ℕ} [NeZero m] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) {I : List ℝ} (hI : FitsInUnitBins m I) :
    twoMixturePayoff m p A₁ A₂ I ≤ (m : ℝ) := by
  have hf₁ : stretchingPayoff m I (A₁.run I) ≤ (m : ℝ) := stretchingPayoff_le_bins hI (A₁.run I)
  have hf₂ : stretchingPayoff m I (A₂.run I) ≤ (m : ℝ) := stretchingPayoff_le_bins hI (A₂.run I)
  rw [twoMixturePayoff_def]
  nlinarith [hp.1, hp.2]

/-- Affine interval property of `twoMixturePayoff`: if a single instance `I` achieves at least `v`
at both endpoints `p_lo` and `p_hi`, then it achieves at least `v` across all `p ∈ [p_lo, p_hi]`. -/
private theorem le_twoMixturePayoff_of_endpoints {m : ℕ} {p p_lo p_hi v : ℝ}
    (hp : p ∈ Set.Icc p_lo p_hi) {A₁ A₂ : DetOnlineAlg ℝ (Fin m)} {I : List ℝ}
    (hlo : v ≤ twoMixturePayoff m p_lo A₁ A₂ I) (hhi : v ≤ twoMixturePayoff m p_hi A₁ A₂ I) :
    v ≤ twoMixturePayoff m p A₁ A₂ I := by
  rw [twoMixturePayoff_def] at hlo hhi ⊢
  rcases le_or_gt (stretchingPayoff m I (A₂.run I)) (stretchingPayoff m I (A₁.run I)) with h | h <;>
    nlinarith [hp.1, hp.2]

/-- Bridge between `twoMixturePayoff` and the behavioral mixture `DetOnlineAlg.mixBehavioral` on
`onlineBinStretchingGame m`. -/
theorem expectedPayoff_mixBehavioral_eq_twoMixturePayoff {m : ℕ}
    (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hmeas₁ : ∀ i : ℕ, Measurable (fun h : StepHistory ℝ (Fin m) i ↦
      A₁.step h.prevReqs h.prevDecs h.currReq))
    (hmeas₂ : ∀ i : ℕ, Measurable (fun h : StepHistory ℝ (Fin m) i ↦
      A₂.step h.prevReqs h.prevDecs h.currReq))
    (hcompat₁ : ∀ i : ℕ, MeasurableSet {h : StepHistory ℝ (Fin m) i |
      h.prevDecs = A₁.run h.prevReqs})
    (hcompat₂ : ∀ i : ℕ, MeasurableSet {h : StepHistory ℝ (Fin m) i |
      h.prevDecs = A₂.run h.prevReqs})
    (I : List ℝ) :
    (onlineBinStretchingGame m).expectedPayoff
        (DetOnlineAlg.mixBehavioral A₁ A₂ p hmeas₁ hmeas₂ hcompat₁ hcompat₂) I =
      twoMixturePayoff m p A₁ A₂ I :=
  (onlineBinStretchingGame m).expectedPayoff_mixBehavioral A₁ A₂ hp₀ hp₁
    hmeas₁ hmeas₂ hcompat₁ hcompat₂ I

/-- Explicit two-point finite mixed strategy picking `x₁` with weight `p` and `x₂` with weight
`1 - p` for `p ∈ [0, 1]`. -/
def FiniteMixedStrategy.twoPoint {X : Type*} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (x₁ x₂ : X) : FiniteMixedStrategy X 2 where
  pure i := if i = 0 then x₁ else x₂
  weight i := if i = 0 then p else 1 - p
  weight_nonneg i := by
    split_ifs
    · exact hp₀
    · linarith
  sum_weight := by
    simp [Fin.sum_univ_two]

/-- Expected payoff of a finite mixed strategy over `k` deterministic online algorithms on instance
`I` of request-answer game `G`. -/
def FiniteMixedStrategy.expectedPayoff {Req Dec : Type*} {k : ℕ}
    (σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k)
    (G : RequestAnswerGame Req Dec) (I : List Req) : ℝ :=
  ∑ i : Fin k, σ.weight i * G.payoff I ((σ.pure i).run I)

theorem FiniteMixedStrategy.expectedPayoff_def {Req Dec : Type*} {k : ℕ}
    (σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k)
    (G : RequestAnswerGame Req Dec) (I : List Req) :
    σ.expectedPayoff G I = ∑ i : Fin k, σ.weight i * G.payoff I ((σ.pure i).run I) :=
  rfl

/-- Worst-case expected payoff of a finite mixed strategy over all valid instances of `G`. -/
noncomputable def FiniteMixedStrategy.worstCase {Req Dec : Type*} {k : ℕ}
    (σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k)
    (G : RequestAnswerGame Req Dec) : ℝ :=
  sSup ((fun I ↦ σ.expectedPayoff G I) '' G.instances)

theorem FiniteMixedStrategy.worstCase_def {Req Dec : Type*} {k : ℕ}
    (σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k)
    (G : RequestAnswerGame Req Dec) :
    σ.worstCase G = sSup ((fun I ↦ σ.expectedPayoff G I) '' G.instances) :=
  rfl

/-- Competitiveness predicate for a finite mixed strategy over deterministic online algorithms. -/
def FiniteMixedStrategy.IsCompetitive {Req Dec : Type*} {k : ℕ}
    (σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k)
    (G : RequestAnswerGame Req Dec) (c : ℝ) : Prop :=
  ∀ I ∈ G.instances, σ.expectedPayoff G I ≤ c

@[simp, grind =]
theorem FiniteMixedStrategy.isCompetitive_iff {Req Dec : Type*} {k : ℕ}
    (σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k)
    (G : RequestAnswerGame Req Dec) (c : ℝ) :
    σ.IsCompetitive G c ↔ ∀ I ∈ G.instances, σ.expectedPayoff G I ≤ c :=
  Iff.rfl

@[simp, grind =]
theorem FiniteMixedStrategy.expectedPayoff_twoPoint_onlineBinStretching {m : ℕ}
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    (FiniteMixedStrategy.twoPoint hp₀ hp₁ A₁ A₂).expectedPayoff (onlineBinStretchingGame m) I =
      twoMixturePayoff m p A₁ A₂ I := by
  simp [FiniteMixedStrategy.expectedPayoff, FiniteMixedStrategy.twoPoint, Fin.sum_univ_two,
    twoMixturePayoff]

/-- Every finite mixed strategy over at most `2` deterministic online bin stretching algorithms
coincides in expected payoff across all instances with `twoMixturePayoff` for some `p ∈ [0, 1]` and
pair `(A₁, A₂)`. -/
theorem FiniteMixedStrategy.exists_twoMixturePayoff_eq_of_le_two {m k : ℕ}
    (σ : FiniteMixedStrategy (DetOnlineAlg ℝ (Fin m)) k) (hk : k ≤ 2) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ A₁ A₂ : DetOnlineAlg ℝ (Fin m),
      ∀ I : List ℝ, σ.expectedPayoff (onlineBinStretchingGame m) I =
        twoMixturePayoff m p A₁ A₂ I := by
  have hpos : 0 < k := σ.pos
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, σ.pure 0, σ.pure 0, fun I ↦ ?_⟩
    have hw : σ.weight 0 = 1 := by
      simpa using σ.sum_weight
    simp [FiniteMixedStrategy.expectedPayoff, hw]
  · have hsum : σ.weight 0 + σ.weight 1 = 1 := by
      simpa [Fin.sum_univ_two] using σ.sum_weight
    have hw₀ : 0 ≤ σ.weight 0 := σ.weight_nonneg 0
    have hw₁ : 0 ≤ σ.weight 1 := σ.weight_nonneg 1
    refine ⟨σ.weight 0, ⟨hw₀, by linarith⟩, σ.pure 0, σ.pure 1, fun I ↦ ?_⟩
    have h1 : σ.weight 1 = 1 - σ.weight 0 := by linarith
    simp [FiniteMixedStrategy.expectedPayoff, Fin.sum_univ_two, twoMixturePayoff, h1]

/-- Bochner integration against `σ.toMeasure` evaluates any real-valued function `f` as the finite
weighted sum `∑ i : Fin k, σ.weight i * f (σ.pure i)` whenever singletons in `X` are measurable. -/
theorem FiniteMixedStrategy.integral_toMeasure_eq_sum {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] {k : ℕ}
    (σ : FiniteMixedStrategy X k) (f : X → ℝ) :
    (∫ x, f x ∂σ.toMeasure) = ∑ i : Fin k, σ.weight i * f (σ.pure i) := by
  classical
  have hae_dirac : ∀ x₀ : X, (fun _ : X ↦ f x₀) =ᵐ[Measure.dirac x₀] f := by
    intro x₀
    change ∀ᵐ x ∂Measure.dirac x₀, f x₀ = f x
    rw [ae_iff]
    refine measure_mono_null (t := ({x₀} : Set X)ᶜ) (fun x hx hmem ↦ hx ?_) ?_
    · rw [Set.mem_singleton_iff.mp hmem]
    · rw [Measure.dirac_apply' _ (measurableSet_singleton x₀).compl]
      simp
  let μ : Fin k → Measure X := fun i ↦ ENNReal.ofReal (σ.weight i) • Measure.dirac (σ.pure i)
  have hterm : ∀ i : Fin k,
      Integrable f (μ i) ∧ (∫ x, f x ∂μ i) = σ.weight i * f (σ.pure i) := by
    intro i
    have hint₀ : Integrable f (Measure.dirac (σ.pure i)) :=
      (integrable_const (f (σ.pure i))).congr (hae_dirac (σ.pure i))
    have hint : Integrable f (μ i) := hint₀.smul_measure ENNReal.ofReal_ne_top
    refine ⟨hint, ?_⟩
    rw [integral_smul_measure, ← integral_congr_ae (hae_dirac (σ.pure i)), integral_const,
      ENNReal.toReal_ofReal (σ.weight_nonneg i)]
    simp [Measure.real]
  have hfinset : ∀ s : Finset (Fin k),
      Integrable f (∑ i ∈ s, μ i) ∧
        (∫ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, σ.weight i * f (σ.pure i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [integrable_zero_measure]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨(hterm a).1.add_measure ih.1,
        (integral_add_measure (hterm a).1 ih.1).trans (congrArg₂ (· + ·) (hterm a).2 ih.2)⟩
  rw [FiniteMixedStrategy.toMeasure_def]
  exact (hfinset Finset.univ).2

/-- A behavioral online algorithm `A` belongs to the finite mixture class $\mathcal{M}_k$ when its
induced trajectory distribution on every request sequence `I` equals that of a `k`-point finite
mixed strategy over deterministic online algorithms. -/
def BehavioralOnlineAlg.IsInMixtureClass {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (k : ℕ) (A : BehavioralOnlineAlg Req Dec) : Prop :=
  ∃ σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k,
    ∀ (I : List Req) (D : List Dec), D.length = I.length →
      sampleStreamMeasure.real {ω : SampleStream | A.run I ω = D} =
        ∑ j : Fin k, ({(σ.pure j).run I} : Set (List Dec)).indicator (fun _ ↦ σ.weight j) D

theorem BehavioralOnlineAlg.isInMixtureClass_def {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (k : ℕ) (A : BehavioralOnlineAlg Req Dec) :
    A.IsInMixtureClass k ↔
      ∃ σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k,
        ∀ (I : List Req) (D : List Dec), D.length = I.length →
          sampleStreamMeasure.real {ω : SampleStream | A.run I ω = D} =
            ∑ j : Fin k,
              ({(σ.pure j).run I} : Set (List Dec)).indicator (fun _ ↦ σ.weight j) D :=
  Iff.rfl

/-- Monotonicity of `BehavioralOnlineAlg.IsInMixtureClass` in the support size `k`. -/
theorem BehavioralOnlineAlg.IsInMixtureClass.mono {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {A : BehavioralOnlineAlg Req Dec} (hA : A.IsInMixtureClass k₁) :
    A.IsInMixtureClass k₂ := by
  obtain ⟨σ, hσ⟩ := hA
  have hpos₁ : 0 < k₁ := σ.pos
  let wNat : ℕ → ℝ := fun n ↦ if hn : n < k₁ then σ.weight ⟨n, hn⟩ else 0
  let σ' : FiniteMixedStrategy (DetOnlineAlg Req Dec) k₂ :=
    { pure := fun j ↦ if hj : j.1 < k₁ then σ.pure ⟨j.1, hj⟩ else σ.pure ⟨0, hpos₁⟩
      weight := fun j ↦ wNat j.1
      weight_nonneg := fun j ↦ by
        dsimp only [wNat]
        split_ifs with hj
        · exact σ.weight_nonneg ⟨j.1, hj⟩
        · exact le_rfl
      sum_weight := by
        rw [Fin.sum_univ_eq_sum_range wNat k₂,
          ← Finset.sum_subset (Finset.range_mono hk) (fun n _ hn ↦
            dite_eq_right (Finset.mem_range.not.mp hn)),
          ← Fin.sum_univ_eq_sum_range wNat k₁, ← σ.sum_weight]
        exact Finset.sum_congr rfl fun j _ ↦ dite_eq_left j.2 }
  refine ⟨σ', fun I D hlen ↦ ?_⟩
  rw [hσ I D hlen]
  let f : ℕ → ℝ := fun n ↦
    if hn : n < k₁ then
      ({(σ.pure ⟨n, hn⟩).run I} : Set (List Dec)).indicator (fun _ ↦ σ.weight ⟨n, hn⟩) D
    else 0
  have hL :
      (∑ j : Fin k₁, ({(σ.pure j).run I} : Set (List Dec)).indicator (fun _ ↦ σ.weight j) D) =
        ∑ n ∈ Finset.range k₁, f n := by
    rw [← Fin.sum_univ_eq_sum_range f k₁]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [dite_eq_left j.2]
  have hR :
      (∑ j : Fin k₂, ({(σ'.pure j).run I} : Set (List Dec)).indicator (fun _ ↦ σ'.weight j) D) =
        ∑ n ∈ Finset.range k₂, f n := by
    rw [← Fin.sum_univ_eq_sum_range f k₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [σ', wNat, f]
    by_cases hj : j.1 < k₁
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
    · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj]
      simp
  rw [hL, hR]
  exact Finset.sum_subset (Finset.range_mono hk) fun n _ hn ↦
    dite_eq_right (Finset.mem_range.not.mp hn)

/-- Every embedded deterministic online algorithm belongs to `IsInMixtureClass 1`. -/
theorem DetOnlineAlg.isInMixtureClass_toBehavioral {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    (A : DetOnlineAlg Req Dec)
    (hmeas : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A.step h.prevReqs h.prevDecs h.currReq)) :
    (A.toBehavioral hmeas).IsInMixtureClass 1 := by
  let σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) 1 :=
    { pure := fun _ ↦ A
      weight := fun _ ↦ 1
      weight_nonneg := fun _ ↦ zero_le_one
      sum_weight := by simp }
  refine ⟨σ, fun I D _ ↦ ?_⟩
  by_cases hEq : D = A.run I
  · have hset : {ω : SampleStream | (A.toBehavioral hmeas).run I ω = D} = Set.univ := by
      ext ω
      simp [hEq]
    rw [hset, sampleStreamMeasure_real_univ]
    simp [σ, hEq]
  · have hset : {ω : SampleStream | (A.toBehavioral hmeas).run I ω = D} = ∅ := by
      ext ω
      simp [Ne.symm hEq]
    rw [hset, measureReal_empty]
    simp [σ, hEq]

/-- Every Kuhn behavioral mixture `DetOnlineAlg.mixBehavioral` belongs to `IsInMixtureClass 2`. -/
theorem DetOnlineAlg.isInMixtureClass_mixBehavioral {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Finite Dec] [DecidableEq Dec]
    [MeasurableSingletonClass Dec]
    (A₁ A₂ : DetOnlineAlg Req Dec) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hmeas₁ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₁.step h.prevReqs h.prevDecs h.currReq))
    (hmeas₂ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₂.step h.prevReqs h.prevDecs h.currReq))
    (hcompat₁ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₁.run h.prevReqs})
    (hcompat₂ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₂.run h.prevReqs}) :
    (DetOnlineAlg.mixBehavioral A₁ A₂ p hmeas₁ hmeas₂ hcompat₁ hcompat₂).IsInMixtureClass 2 := by
  classical
  let B := DetOnlineAlg.mixBehavioral A₁ A₂ p hmeas₁ hmeas₂ hcompat₁ hcompat₂
  refine ⟨FiniteMixedStrategy.twoPoint hp₀ hp₁ A₁ A₂, fun I D _ ↦ ?_⟩
  let G_ind : RequestAnswerGame Req Dec :=
    { instances := Set.univ
      payoff := fun _ D' ↦ if D' = D then 1 else 0 }
  have hexp := G_ind.expectedPayoff_mixBehavioral A₁ A₂ hp₀ hp₁
    hmeas₁ hmeas₂ hcompat₁ hcompat₂ I
  have hL : G_ind.expectedPayoff B I =
      sampleStreamMeasure.real {ω : SampleStream | B.run I ω = D} := by
    rw [RequestAnswerGame.expectedPayoff_def]
    have hfun : (fun ω : SampleStream ↦ G_ind.payoff I (B.run I ω)) =
        ({ω : SampleStream | B.run I ω = D}).indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      simp [G_ind, Set.indicator]
    rw [hfun, integral_indicator (B.measurableSet_run_eq I D), setIntegral_const, smul_eq_mul,
      mul_one]
  rw [hL] at hexp
  rw [hexp, Fin.sum_univ_two]
  dsimp only [G_ind, FiniteMixedStrategy.twoPoint]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h10, ite_eq_right h10]
  have ht₁ : p * (if A₁.run I = D then (1 : ℝ) else 0) =
      ({A₁.run I} : Set (List Dec)).indicator (fun _ ↦ p) D := by
    by_cases h₁ : D = A₁.run I
    · rw [ite_eq_left h₁.symm, Set.indicator_of_mem (Set.mem_singleton_iff.mpr h₁), mul_one]
    · rw [ite_eq_right (Ne.symm h₁),
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using h₁), mul_zero]
  have ht₂ : (1 - p) * (if A₂.run I = D then (1 : ℝ) else 0) =
      ({A₂.run I} : Set (List Dec)).indicator (fun _ ↦ 1 - p) D := by
    by_cases h₂ : D = A₂.run I
    · rw [ite_eq_left h₂.symm, Set.indicator_of_mem (Set.mem_singleton_iff.mpr h₂), mul_one]
    · rw [ite_eq_right (Ne.symm h₂),
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using h₂), mul_zero]
  rw [ht₁, ht₂]

/-- Expected payoff of any behavioral online algorithm in `IsInMixtureClass k` coincides with the
expected payoff of a witnessing `FiniteMixedStrategy` across all instances. -/
theorem BehavioralOnlineAlg.exists_finiteMixedStrategy_expectedPayoff_eq {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Finite Dec] [MeasurableSingletonClass Dec]
    {k : ℕ} {A : BehavioralOnlineAlg Req Dec} (hA : A.IsInMixtureClass k)
    (G : RequestAnswerGame Req Dec) :
    ∃ σ : FiniteMixedStrategy (DetOnlineAlg Req Dec) k,
      ∀ I : List Req, G.expectedPayoff A I = σ.expectedPayoff G I := by
  classical
  cases nonempty_fintype Dec
  obtain ⟨σ, hσ⟩ := hA
  refine ⟨σ, fun I ↦ ?_⟩
  rw [G.expectedPayoff_eq_sum_prod]
  have hprob : ∀ D : Fin I.length → Dec,
      (∏ m : Fin I.length, A.stepProb m.1 (stepHistoryOfFn I D m) (D m)) =
        ∑ j : Fin k,
          ({(σ.pure j).run I} : Set (List Dec)).indicator (fun _ ↦ σ.weight j) (List.ofFn D) := by
    intro D
    rw [← A.sampleStreamMeasure_real_run_eq_ofFn I D]
    exact hσ I (List.ofFn D) List.length_ofFn
  simp_rw [hprob, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [FiniteMixedStrategy.expectedPayoff_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let d_j : Fin I.length → Dec :=
    fun m ↦ ((σ.pure j).run I)[m.1]'(by rw [DetOnlineAlg.run_length]; exact m.2)
  have hd_j : List.ofFn d_j = (σ.pure j).run I := by
    apply List.ext_getElem
    · simp [DetOnlineAlg.run_length]
    · intro m _ _
      simp [d_j]
  rw [Finset.sum_eq_single d_j]
  · simp [hd_j]
  · intro D _ hne
    have hne' : List.ofFn D ≠ (σ.pure j).run I := by
      intro hEq
      apply hne
      funext m
      have h := congrArg (fun l ↦ l[m.1]?) hEq
      rw [List.getElem?_ofFn, dite_eq_left m.2] at h
      have hlen : m.1 < ((σ.pure j).run I).length := by rw [DetOnlineAlg.run_length]; exact m.2
      rw [List.getElem?_eq_getElem hlen] at h
      exact Option.some.inj h
    simp [hne']
  · intro habs
    exact False.elim (habs (Finset.mem_univ d_j))

/-! ### Lipschitz Neighborhood Lower Bounds -/

/-- Exact `m`-Lipschitz perturbation bound on `twoMixturePayoff` with respect to the mixing
probability `p` on any valid `FitsInUnitBins m` instance. -/
theorem abs_twoMixturePayoff_sub_le {m : ℕ} [NeZero m] {I : List ℝ} (hI : FitsInUnitBins m I)
    (p p' : ℝ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) :
    |twoMixturePayoff m p A₁ A₂ I - twoMixturePayoff m p' A₁ A₂ I| ≤ |p - p'| * (m : ℝ) := by
  have hf₁₀ : 0 ≤ stretchingPayoff m I (A₁.run I) := stretchingPayoff_nonneg hI (A₁.run I)
  have hf₁m : stretchingPayoff m I (A₁.run I) ≤ (m : ℝ) := stretchingPayoff_le_bins hI (A₁.run I)
  have hf₂₀ : 0 ≤ stretchingPayoff m I (A₂.run I) := stretchingPayoff_nonneg hI (A₂.run I)
  have hf₂m : stretchingPayoff m I (A₂.run I) ≤ (m : ℝ) := stretchingPayoff_le_bins hI (A₂.run I)
  have hdiff_eq :
      twoMixturePayoff m p A₁ A₂ I - twoMixturePayoff m p' A₁ A₂ I =
        (p - p') * (stretchingPayoff m I (A₁.run I) - stretchingPayoff m I (A₂.run I)) := by
    rw [twoMixturePayoff_def, twoMixturePayoff_def]
    ring
  have habs_f : |stretchingPayoff m I (A₁.run I) - stretchingPayoff m I (A₂.run I)| ≤ (m : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff_eq, abs_mul]
  exact mul_le_mul_of_nonneg_left habs_f (abs_nonneg (p - p'))

/-- Pointwise lower-bound perturbation inequality: changing the mixing probability from `p` to `p'`
decreases `twoMixturePayoff` by at most `|p - p'| * m` on every valid `FitsInUnitBins m`
instance. -/
theorem twoMixturePayoff_sub_abs_mul_le {m : ℕ} [NeZero m] {I : List ℝ} (hI : FitsInUnitBins m I)
    (p p' : ℝ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) :
    twoMixturePayoff m p A₁ A₂ I - |p - p'| * (m : ℝ) ≤ twoMixturePayoff m p' A₁ A₂ I := by
  have h := le_abs_self (twoMixturePayoff m p A₁ A₂ I - twoMixturePayoff m p' A₁ A₂ I)
  have h' := abs_twoMixturePayoff_sub_le hI p p' A₁ A₂
  linarith

/-- Universal neighborhood lower-bound transfer on `(0, 1)`: if `twoMixturePayoff m p A₁ A₂ I ≥ v`
holds for all pairs `(A₁, A₂)` and all valid instances `I`, then `twoMixturePayoff m p' A₁ A₂ I ≥
v - |p - p'| * m` holds for every `p' ∈ (0, 1)`, pair `(A₁, A₂)`, and valid instance `I`. -/
theorem twoMixturePayoff_neighborhood_forall {m : ℕ} [NeZero m] :
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℝ, 0 ≤ v →
      (∀ A₁ A₂ : DetOnlineAlg ℝ (Fin m), ∀ I ∈ (onlineBinStretchingGame m).instances,
        v ≤ twoMixturePayoff m p A₁ A₂ I) →
      ∀ p' ∈ Set.Ioo (0 : ℝ) 1, ∀ A₁ A₂ : DetOnlineAlg ℝ (Fin m),
        ∀ I ∈ (onlineBinStretchingGame m).instances,
          v - |p - p'| * (m : ℝ) ≤ twoMixturePayoff m p' A₁ A₂ I := by
  intro p _ v _ h p' _ A₁ A₂ I hI
  have hvp : v ≤ twoMixturePayoff m p A₁ A₂ I := h A₁ A₂ I hI
  have hlip := twoMixturePayoff_sub_abs_mul_le hI p p' A₁ A₂
  linarith

/-- Adversarial minimax neighborhood lower-bound transfer: if at probability `p` every pair
`(A₁, A₂)` admits a hard instance `I ∈ S` (`S ⊆ (onlineBinStretchingGame m).instances`) with
payoff at least `v`, then at every probability `p' : ℝ` every pair `(A₁, A₂)` admits `I ∈ S` with
payoff at least `v - |p - p'| * m`. -/
theorem twoMixturePayoff_neighborhood_exists {m : ℕ} [NeZero m] {S : Set (List ℝ)}
    (hS : S ⊆ (onlineBinStretchingGame m).instances) {p v : ℝ}
    (h : ∀ A₁ A₂ : DetOnlineAlg ℝ (Fin m), ∃ I ∈ S, v ≤ twoMixturePayoff m p A₁ A₂ I)
    (p' : ℝ) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)) :
    ∃ I ∈ S, v - |p - p'| * (m : ℝ) ≤ twoMixturePayoff m p' A₁ A₂ I := by
  obtain ⟨I, hIS, hvp⟩ := h A₁ A₂
  refine ⟨I, hIS, ?_⟩
  have hlip := twoMixturePayoff_sub_abs_mul_le (hS hIS) p p' A₁ A₂
  linarith

/-! ### Uniform Probability Grid and Soundness of the Minimax Grid Verification Scheme -/

/-- Half-width `δ = 1 / (4 * N)` of each subinterval in the `N`-point probability cover of
`[0, 1 / 2]`. -/
noncomputable def gridStep (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ))

theorem gridStep_def (N : ℕ) : gridStep N = 1 / (4 * (N : ℝ)) :=
  rfl

theorem gridStep_nonneg (N : ℕ) : 0 ≤ gridStep N := by
  rw [gridStep_def]
  positivity

theorem gridStep_pos {N : ℕ} [NeZero N] : 0 < gridStep N := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [gridStep_def]
  positivity

/-- The `i`-th tested probability `δ + 2 * δ * i = (2 * i + 1) / (4 * N)` for `i : Fin N`. -/
noncomputable def gridProb (N : ℕ) (i : Fin N) : ℝ :=
  gridStep N + 2 * gridStep N * (i.1 : ℝ)

theorem gridProb_def (N : ℕ) (i : Fin N) :
    gridProb N i = gridStep N + 2 * gridStep N * (i.1 : ℝ) :=
  rfl

theorem gridProb_eq_div (N : ℕ) (i : Fin N) :
    gridProb N i = (2 * (i.1 : ℝ) + 1) / (4 * (N : ℝ)) := by
  rw [gridProb_def, gridStep_def]
  ring

/-- Every grid test point `gridProb N i` lies strictly inside `(0, 1 / 2)`. -/
theorem gridProb_mem_Ioo (N : ℕ) (i : Fin N) :
    gridProb N i ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt i.2
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hi_lt : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
  rw [gridProb_eq_div]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Covering property on `[0, 1 / 2]`: for `N ≥ 1`, every `p' ∈ [0, 1 / 2]` lies within distance
`gridStep N = 1 / (4 * N)` of some grid point `gridProb N i`. -/
theorem exists_gridProb_abs_sub_le {N : ℕ} [NeZero N] {p' : ℝ}
    (hp' : p' ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ i : Fin N, |gridProb N i - p'| ≤ gridStep N := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let x : ℝ := 2 * (N : ℝ) * p'
  have hx₀ : 0 ≤ x := by dsimp [x]; nlinarith [hp'.1]
  have hxN : x ≤ (N : ℝ) := by dsimp [x]; nlinarith [hp'.2]
  let k : ℕ := min (N - 1) ⌊x⌋₊
  have hk_lt : k < N := by
    have hle : k ≤ N - 1 := min_le_left _ _
    omega
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  have hk_bounds : (k : ℝ) ≤ x ∧ x ≤ (k : ℝ) + 1 := by
    rcases le_or_gt ⌊x⌋₊ (N - 1) with hfl | hfl
    · have hk_eq : k = ⌊x⌋₊ := min_eq_right hfl
      rw [hk_eq]
      exact ⟨Nat.floor_le hx₀, (Nat.lt_floor_add_one x).le⟩
    · have hk_eq : k = N - 1 := min_eq_left hfl.le
      have hN_le_fl : N ≤ ⌊x⌋₊ := by omega
      have hN_le_x : (N : ℝ) ≤ x :=
        le_trans (by exact_mod_cast hN_le_fl) (Nat.floor_le hx₀)
      have hx_eq : x = (N : ℝ) := le_antisymm hxN hN_le_x
      have hk_cast : (k : ℝ) = (N : ℝ) - 1 := by
        rw [hk_eq, Nat.cast_sub hN_pos]
        simp
      rw [hk_cast, hx_eq]
      constructor <;> linarith
  have h4N : (4 * (N : ℝ)) ≠ 0 := by positivity
  rw [gridProb_eq_div, gridStep_def, abs_le]
  have hlo : -1 ≤ (2 * (k : ℝ) + 1) - 4 * (N : ℝ) * p' := by
    have : 2 * x ≤ 2 * (k : ℝ) + 2 := by linarith [hk_bounds.2]
    dsimp [x] at this
    linarith
  have hhi : (2 * (k : ℝ) + 1) - 4 * (N : ℝ) * p' ≤ 1 := by
    have : 2 * (k : ℝ) ≤ 2 * x := by linarith [hk_bounds.1]
    dsimp [x] at this
    linarith
  have hdiff : (2 * (k : ℝ) + 1) / (4 * (N : ℝ)) - p' =
      ((2 * (k : ℝ) + 1) - 4 * (N : ℝ) * p') / (4 * (N : ℝ)) := by
    field_simp [h4N]
  have hneg : -(1 / (4 * (N : ℝ))) = (-1) / (4 * (N : ℝ)) := by ring
  rw [hdiff, hneg, div_le_div_iff_of_pos_right (by positivity),
    div_le_div_iff_of_pos_right (by positivity)]
  exact ⟨hlo, hhi⟩

/-- General subset soundness of the `N`-point minimax grid scheme: if at every grid point
`gridProb N i` (`i : Fin N`) every pair `(A₁, A₂)` incurs payoff at least `t + m * gridStep N` on
some instance in `S ⊆ (onlineBinStretchingGame m).instances`, then for EVERY probability
`p' ∈ [0, 1]` and EVERY pair `(A₁, A₂)` there exists `I ∈ S` with payoff at least `t`. -/
theorem gridScheme_sound_of_subset {m N : ℕ} [NeZero m] [NeZero N] {S : Set (List ℝ)}
    (hS : S ⊆ (onlineBinStretchingGame m).instances) {t : ℝ}
    (hgrid : ∀ (i : Fin N) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)),
      ∃ I ∈ S, t + (m : ℝ) * gridStep N ≤ twoMixturePayoff m (gridProb N i) A₁ A₂ I) :
    ∀ p' ∈ Set.Icc (0 : ℝ) 1, ∀ A₁ A₂ : DetOnlineAlg ℝ (Fin m),
      ∃ I ∈ S, t ≤ twoMixturePayoff m p' A₁ A₂ I := by
  have half_cover : ∀ q ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ B₁ B₂ : DetOnlineAlg ℝ (Fin m),
      ∃ I ∈ S, t ≤ twoMixturePayoff m q B₁ B₂ I := by
    intro q hq B₁ B₂
    obtain ⟨i, hi⟩ := exists_gridProb_abs_sub_le (N := N) hq
    obtain ⟨I, hIS, hpay⟩ :=
      twoMixturePayoff_neighborhood_exists hS (hgrid i) q B₁ B₂
    refine ⟨I, hIS, ?_⟩
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hloss : |gridProb N i - q| * (m : ℝ) ≤ (m : ℝ) * gridStep N := by
      calc
        |gridProb N i - q| * (m : ℝ) ≤ gridStep N * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hi hm_nonneg
        _ = (m : ℝ) * gridStep N := mul_comm _ _
    linarith
  intro p' hp' A₁ A₂
  rcases le_or_gt p' (1 / 2) with hle | hgt
  · exact half_cover p' ⟨hp'.1, hle⟩ A₁ A₂
  · have hsym_mem : 1 - p' ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hp'.2], by linarith⟩
    obtain ⟨I, hIS, hI⟩ := half_cover (1 - p') hsym_mem A₂ A₁
    rw [twoMixturePayoff_one_sub] at hI
    exact ⟨I, hIS, hI⟩

/-- Soundness of the minimax lower-bound grid scheme on `DiscretizedInstances m g`: verifying the
strengthened lower bound `t + m * gridStep N` at the `N` probabilities `gridProb N i` (`i : Fin N`)
certifies the lower bound `t` across all `p' ∈ [0, 1]` on `DiscretizedInstances m g` (and hence on
all valid `FitsInUnitBins m` instances). -/
theorem gridScheme_sound_discretized {m g N : ℕ} [NeZero m] [NeZero N] {t : ℝ}
    (hgrid : ∀ (i : Fin N) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)),
      ∃ I ∈ DiscretizedInstances m g,
        t + (m : ℝ) * gridStep N ≤ twoMixturePayoff m (gridProb N i) A₁ A₂ I) :
    ∀ p' ∈ Set.Icc (0 : ℝ) 1, ∀ A₁ A₂ : DetOnlineAlg ℝ (Fin m),
      ∃ I ∈ DiscretizedInstances m g, t ≤ twoMixturePayoff m p' A₁ A₂ I :=
  gridScheme_sound_of_subset (discretizedInstances_subset m g) hgrid

/-- Behavioral-class corollary of `gridScheme_sound_discretized`: if the `N`-point grid search at
granularity `g` succeeds for target `t`, then every behavioral algorithm in `IsInMixtureClass 2`
has worst-case expected payoff at least `t` on `onlineBinStretchingGame m`. -/
theorem gridScheme_sound_randWorstCase {m g N : ℕ} [NeZero m] [NeZero N] {t : ℝ}
    (hgrid : ∀ (i : Fin N) (A₁ A₂ : DetOnlineAlg ℝ (Fin m)),
      ∃ I ∈ DiscretizedInstances m g,
        t + (m : ℝ) * gridStep N ≤ twoMixturePayoff m (gridProb N i) A₁ A₂ I)
    (A : BehavioralOnlineAlg ℝ (Fin m)) (hA : A.IsInMixtureClass 2) :
    t ≤ (onlineBinStretchingGame m).randWorstCase A := by
  obtain ⟨σ, hσ⟩ := A.exists_finiteMixedStrategy_expectedPayoff_eq hA (onlineBinStretchingGame m)
  obtain ⟨p, hp, A₁, A₂, hpEq⟩ := σ.exists_twoMixturePayoff_eq_of_le_two le_rfl
  obtain ⟨I, hIdisc, ht⟩ := gridScheme_sound_discretized hgrid p hp A₁ A₂
  have hI : I ∈ (onlineBinStretchingGame m).instances := discretizedInstances_subset m g hIdisc
  have hexp : t ≤ (onlineBinStretchingGame m).expectedPayoff A I := by
    rw [hσ I, hpEq I]
    exact ht
  exact hexp.trans (le_csSup (onlineBinStretchingGame_rand_bddAbove A) ⟨I, hI, rfl⟩)

/-! ### Certified Two-Bin Adversarial Decision Trees and `29 / 24` Lower Bound on `ℳ_2` -/

/-- Adversarial decision tree for `m = 2` bins at fixed integer granularity `g`: either a terminal
`.leaf` or `.send x b00 b01 b10 b11` sending an item of size `x / g` and branching on whether `A₁`
and `A₂` place the item into their currently heavier bin or strictly lighter bin. -/
inductive AdvTree2 : Type where
  | leaf : AdvTree2
  | send (x : ℕ) (b00 b01 b10 b11 : AdvTree2) : AdvTree2

/-- Updates the list of reachable offline bin-`0` integer sums in `0, ..., g` upon appending an
item of integer size `x`. -/
def stepSums (g x : ℕ) (sums : List ℕ) : List ℕ :=
  (List.range (g + 1)).filter fun t ↦ decide (t ∈ sums ∨ (x ≤ t ∧ t - x ∈ sums))

/-- Pure Boolean verifier certifying that adversarial decision tree `t` at granularity `g` forces
`twoMixturePayoff 2 p A₁ A₂ I ≥ 29 / 24` simultaneously at both endpoints `lo_num / lo_den` and
`hi_num / hi_den` (hence across `[lo_num / lo_den, hi_num / hi_den]` by affinity) on valid
`DiscretizedInstances 2 g` sequences. -/
def checkAdvTree2 (g lo_num lo_den hi_num hi_den : ℕ) :
    AdvTree2 → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | .leaf, a_hi, a_lo, b_hi, _, sums =>
    sums.any (fun s ↦ decide (s ≤ g ∧ a_hi + a_lo ≤ s + g)) &&
      decide (29 * g * lo_den ≤ 24 * (lo_num * a_hi + (lo_den - lo_num) * b_hi)) &&
      decide (29 * g * hi_den ≤ 24 * (hi_num * a_hi + (hi_den - hi_num) * b_hi))
  | .send x b00 b01 b10 b11, a_hi, a_lo, b_hi, b_lo, sums =>
    let sums' := stepSums g x sums
    let a_hi' := max a_hi (a_lo + x)
    let a_lo' := min a_hi (a_lo + x)
    let b_hi' := max b_hi (b_lo + x)
    let b_lo' := min b_hi (b_lo + x)
    decide (1 ≤ x ∧ x ≤ g) &&
      checkAdvTree2 g lo_num lo_den hi_num hi_den b00 (a_hi + x) a_lo (b_hi + x) b_lo sums' &&
      (if b_hi = b_lo then true
       else checkAdvTree2 g lo_num lo_den hi_num hi_den b01 (a_hi + x) a_lo b_hi' b_lo' sums') &&
      (if a_hi = a_lo then true
       else checkAdvTree2 g lo_num lo_den hi_num hi_den b10 a_hi' a_lo' (b_hi + x) b_lo sums') &&
      (if a_hi = a_lo ∨ b_hi = b_lo then true
       else checkAdvTree2 g lo_num lo_den hi_num hi_den b11 a_hi' a_lo' b_hi' b_lo' sums')

private def intBinLoad (xs : List ℕ) (D : List (Fin 2)) (b : Fin 2) : ℕ :=
  ∑ k : Fin (min xs.length D.length),
    if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
      xs[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _))
    else 0

private noncomputable def scaleItems (g : ℕ) (xs : List ℕ) : List ℝ :=
  xs.map fun x : ℕ ↦ (x : ℝ) / (g : ℝ)

private def HasBinZeroSum (xs : List ℕ) (s : ℕ) : Prop :=
  ∃ assign : Fin xs.length → Fin 2,
    (∑ k : Fin xs.length, if assign k = 0 then xs[k.1] else 0) = s

private theorem intBinLoad_nil (b : Fin 2) : intBinLoad [] [] b = 0 := by
  simp [intBinLoad]

private theorem sum_fin_cast {M : Type*} [AddCommMonoid M] {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (f : Fin n₂ → M) :
    (∑ k : Fin n₁, f (Fin.cast hn k)) = ∑ k : Fin n₂, f k :=
  Finset.sum_bij (fun k _ ↦ Fin.cast hn k) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ ↦ ⟨Fin.cast hn.symm k, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)

private theorem intBinLoad_concat (xs : List ℕ) (D : List (Fin 2)) (hD : D.length = xs.length)
    (x : ℕ) (d b : Fin 2) :
    intBinLoad (xs ++ [x]) (D ++ [d]) b = intBinLoad xs D b + if d = b then x else 0 := by
  rw [intBinLoad, intBinLoad]
  have hm₁ : min xs.length D.length = xs.length := by omega
  have hm₂ : min (xs ++ [x]).length (D ++ [d]).length = xs.length + 1 := by simp [hD]
  have hL := sum_fin_cast hm₂ (fun k : Fin (xs.length + 1) ↦
    if (D ++ [d])[k.1]'(by rw [List.length_append]; simp [hD]; omega) = b then
      (xs ++ [x])[k.1]'(by rw [List.length_append]; simp; omega)
    else 0)
  have hR := sum_fin_cast hm₁ (fun k : Fin xs.length ↦
    if D[k.1]'(by omega) = b then xs[k.1] else 0)
  dsimp only [Fin.val_cast] at hL hR
  rw [hL, hR, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_castSucc]
    have hkD : k.1 < D.length := by omega
    rw [List.getElem_append_left hkD, List.getElem_append_left k.2]
  · simp only [Fin.val_last]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl xs.length)]
    simp [hD]

private theorem sorted_step_cases {u0 u1 a_hi a_lo x : ℕ}
    (hmax : max u0 u1 = a_hi) (hmin : min u0 u1 = a_lo) (d : Fin 2) :
    let u0' := u0 + if d = 0 then x else 0
    let u1' := u1 + if d = 1 then x else 0
    (max u0' u1' = a_hi + x ∧ min u0' u1' = a_lo) ∨
      (a_hi ≠ a_lo ∧ max u0' u1' = max a_hi (a_lo + x) ∧ min u0' u1' = min a_hi (a_lo + x)) := by
  dsimp only
  fin_cases d <;> simp <;> omega

private theorem getElem_scaleItems (g : ℕ) (xs : List ℕ) (i : ℕ)
    (hi : i < (scaleItems g xs).length) :
    (scaleItems g xs)[i]'hi =
      (xs[i]'(by simpa [scaleItems] using hi) : ℝ) / (g : ℝ) := by
  simp [scaleItems]

private theorem binLoad_scaleItems (g : ℕ) (xs : List ℕ) (D : List (Fin 2)) (b : Fin 2) :
    binLoad (scaleItems g xs) D b = (intBinLoad xs D b : ℝ) / (g : ℝ) := by
  rw [binLoad_def, intBinLoad, Nat.cast_sum, Finset.sum_div]
  have hlen : (scaleItems g xs).length = xs.length := List.length_map _
  have hm : min (scaleItems g xs).length D.length = min xs.length D.length := by rw [hlen]
  rw [← sum_fin_cast hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Fin.val_cast]
  by_cases hk : D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b
  · rw [ite_eq_left hk, ite_eq_left hk, getElem_scaleItems]
  · rw [ite_eq_right hk, ite_eq_right hk]
    simp

private theorem stretchingPayoff_two_eq_max (I : List ℝ) (D : List (Fin 2)) :
    stretchingPayoff 2 I D = max (binLoad I D 0) (binLoad I D 1) := by
  apply le_antisymm
  · refine stretchingPayoff_le (m := 2) fun b ↦ ?_
    fin_cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (binLoad_le_stretchingPayoff (m := 2) I D 0)
      (binLoad_le_stretchingPayoff (m := 2) I D 1)

private theorem stretchingPayoff_scaleItems {g : ℕ} (hg : 0 < g) (xs : List ℕ)
    (D : List (Fin 2)) :
    stretchingPayoff 2 (scaleItems g xs) D =
      (((max (intBinLoad xs D 0) (intBinLoad xs D 1) : ℕ) : ℝ)) / (g : ℝ) := by
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  rw [stretchingPayoff_two_eq_max, binLoad_scaleItems, binLoad_scaleItems]
  rcases le_total (intBinLoad xs D 0) (intBinLoad xs D 1) with hle | hle
  · have hleR : (intBinLoad xs D 0 : ℝ) / (g : ℝ) ≤ (intBinLoad xs D 1 : ℝ) / (g : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) hgR.le
    rw [max_eq_right hle, max_eq_right hleR]
  · have hleR : (intBinLoad xs D 1 : ℝ) / (g : ℝ) ≤ (intBinLoad xs D 0 : ℝ) / (g : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) hgR.le
    rw [max_eq_left hle, max_eq_left hleR]

private theorem hasBinZeroSum_stepSums {g x : ℕ} {xs : List ℕ} {sums : List ℕ}
    (hsums : ∀ s ∈ sums, HasBinZeroSum xs s) :
    ∀ t ∈ stepSums g x sums, HasBinZeroSum (xs ++ [x]) t := by
  intro t ht
  rw [stepSums, List.mem_filter] at ht
  have hor : t ∈ sums ∨ (x ≤ t ∧ t - x ∈ sums) := of_decide_eq_true ht.2
  have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
  rcases hor with hmem | ⟨hx_le, hmem⟩
  · obtain ⟨assign, hsum⟩ := hsums t hmem
    refine ⟨fun k ↦ if hk : k.1 < xs.length then assign ⟨k.1, hk⟩ else 1, ?_⟩
    have hreindex := sum_fin_cast hlen (fun k : Fin (xs.length + 1) ↦
      if (if hk : k.1 < xs.length then assign ⟨k.1, hk⟩ else 1) = (0 : Fin 2) then
        (xs ++ [x])[k.1]'(by rw [List.length_append]; simp; omega)
      else 0)
    dsimp only [Fin.val_cast] at hreindex
    rw [hreindex, Fin.sum_univ_castSucc]
    have hinit :
        (∑ k : Fin xs.length,
          if (if hk : (k.castSucc).1 < xs.length then assign ⟨(k.castSucc).1, hk⟩ else 1) =
              (0 : Fin 2) then
            (xs ++ [x])[(k.castSucc).1]'(lt_trans k.2 (by simp))
          else 0) = t := by
      simp only [Fin.val_castSucc]
      rw [← hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dite_eq_left k.2, List.getElem_append_left k.2]
    rw [hinit]
    simp [Fin.val_last]
  · obtain ⟨assign, hsum⟩ := hsums (t - x) hmem
    refine ⟨fun k ↦ if hk : k.1 < xs.length then assign ⟨k.1, hk⟩ else 0, ?_⟩
    have hreindex := sum_fin_cast hlen (fun k : Fin (xs.length + 1) ↦
      if (if hk : k.1 < xs.length then assign ⟨k.1, hk⟩ else 0) = (0 : Fin 2) then
        (xs ++ [x])[k.1]'(by rw [List.length_append]; simp; omega)
      else 0)
    dsimp only [Fin.val_cast] at hreindex
    rw [hreindex, Fin.sum_univ_castSucc]
    have hinit :
        (∑ k : Fin xs.length,
          if (if hk : (k.castSucc).1 < xs.length then assign ⟨(k.castSucc).1, hk⟩ else 0) =
              (0 : Fin 2) then
            (xs ++ [x])[(k.castSucc).1]'(lt_trans k.2 (by simp))
          else 0) = t - x := by
      simp only [Fin.val_castSucc]
      rw [← hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dite_eq_left k.2, List.getElem_append_left k.2]
    rw [hinit]
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte,
      List.getElem_append_right (le_refl xs.length), Nat.sub_self, List.getElem_cons_zero]
    omega

private theorem scaleItems_mem_discretizedInstances {g s : ℕ} (hg : 0 < g) {xs : List ℕ}
    (hs_le : s ≤ g) (htot : (∑ k : Fin xs.length, xs[k.1]) ≤ s + g)
    (hbin0 : HasBinZeroSum xs s) :
    scaleItems g xs ∈ DiscretizedInstances 2 g := by
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  obtain ⟨assign, hsum0⟩ := hbin0
  have hsum1 : (∑ k : Fin xs.length, if assign k = 1 then xs[k.1] else 0) ≤ g := by
    have hsplit : (∑ k : Fin xs.length, xs[k.1]) =
        (∑ k : Fin xs.length, if assign k = 0 then xs[k.1] else 0) +
          (∑ k : Fin xs.length, if assign k = 1 then xs[k.1] else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb : assign k = 0 ∨ assign k = 1 := by omega
      rcases hb with h | h <;> simp [h]
    omega
  have hlen : (scaleItems g xs).length = xs.length := List.length_map _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rw [scaleItems, List.mem_map] at hy
    obtain ⟨x, _, rfl⟩ := hy
    positivity
  · refine ⟨fun k ↦ assign (Fin.cast hlen k), fun b ↦ ?_⟩
    have hrew :
        (∑ k : Fin (scaleItems g xs).length,
          if assign (Fin.cast hlen k) = b then (scaleItems g xs)[k.1] else 0) =
        ((∑ k : Fin xs.length, if assign k = b then xs[k.1] else 0 : ℕ) : ℝ) / (g : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_div, ← sum_fin_cast hlen]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Fin.val_cast]
      by_cases hb : assign (Fin.cast hlen k) = b
      · rw [ite_eq_left hb, ite_eq_left hb, getElem_scaleItems]
      · rw [ite_eq_right hb, ite_eq_right hb]
        simp
    rw [hrew, div_le_one hgR]
    fin_cases b
    · exact_mod_cast (hsum0 ▸ hs_le)
    · exact_mod_cast hsum1
  · intro y hy
    rw [scaleItems, List.mem_map] at hy
    obtain ⟨x, _, rfl⟩ := hy
    exact ⟨x, rfl⟩

private theorem leaf_ratio_bound {g num den a_hi b_hi : ℕ} (hg : 0 < g) (hden : 0 < den)
    (hle : num ≤ den)
    (hcheck : 29 * g * den ≤ 24 * (num * a_hi + (den - num) * b_hi))
    {I : List ℝ} {A₁ A₂ : DetOnlineAlg ℝ (Fin 2)}
    (hf₁ : stretchingPayoff 2 I (A₁.run I) = (a_hi : ℝ) / (g : ℝ))
    (hf₂ : stretchingPayoff 2 I (A₂.run I) = (b_hi : ℝ) / (g : ℝ)) :
    29 / 24 ≤ twoMixturePayoff 2 ((num : ℝ) / (den : ℝ)) A₁ A₂ I := by
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hcast : (29 : ℝ) * (g : ℝ) * (den : ℝ) ≤
      24 * ((num : ℝ) * (a_hi : ℝ) + ((den - num : ℕ) : ℝ) * (b_hi : ℝ)) := by
    exact_mod_cast hcheck
  rw [Nat.cast_sub hle] at hcast
  rw [twoMixturePayoff_def, hf₁, hf₂]
  have hcomb : ((num : ℝ) / (den : ℝ)) * ((a_hi : ℝ) / (g : ℝ)) +
      (1 - (num : ℝ) / (den : ℝ)) * ((b_hi : ℝ) / (g : ℝ)) =
      ((num : ℝ) * (a_hi : ℝ) + ((den : ℝ) - (num : ℝ)) * (b_hi : ℝ)) /
        ((g : ℝ) * (den : ℝ)) := by
    field_simp [hgR.ne', hdenR.ne']
  rw [hcomb, div_le_div_iff₀ (by norm_num) (mul_pos hgR hdenR)]
  linarith

private theorem checkAdvTree2_go {g lo_num lo_den hi_num hi_den : ℕ}
    (hg : 0 < g) (hlo_den : 0 < lo_den) (hlo_le : lo_num ≤ lo_den)
    (hhi_den : 0 < hi_den) (hhi_le : hi_num ≤ hi_den)
    (A₁ A₂ : DetOnlineAlg ℝ (Fin 2)) :
    ∀ (t : AdvTree2) (xs : List ℕ) (a_hi a_lo b_hi b_lo : ℕ) (sums : List ℕ),
      checkAdvTree2 g lo_num lo_den hi_num hi_den t a_hi a_lo b_hi b_lo sums = true →
      (∑ k : Fin xs.length, xs[k.1]) = a_hi + a_lo →
      (∀ s ∈ sums, HasBinZeroSum xs s) →
      max (intBinLoad xs (A₁.run (scaleItems g xs)) 0)
        (intBinLoad xs (A₁.run (scaleItems g xs)) 1) = a_hi →
      min (intBinLoad xs (A₁.run (scaleItems g xs)) 0)
        (intBinLoad xs (A₁.run (scaleItems g xs)) 1) = a_lo →
      max (intBinLoad xs (A₂.run (scaleItems g xs)) 0)
        (intBinLoad xs (A₂.run (scaleItems g xs)) 1) = b_hi →
      min (intBinLoad xs (A₂.run (scaleItems g xs)) 0)
        (intBinLoad xs (A₂.run (scaleItems g xs)) 1) = b_lo →
      ∃ I ∈ DiscretizedInstances 2 g,
        29 / 24 ≤ twoMixturePayoff 2 ((lo_num : ℝ) / (lo_den : ℝ)) A₁ A₂ I ∧
          29 / 24 ≤ twoMixturePayoff 2 ((hi_num : ℝ) / (hi_den : ℝ)) A₁ A₂ I
  | .leaf, xs, a_hi, a_lo, b_hi, _, sums, hchk, htot, hsums, ha_max, _, hb_max, _ => by
    simp only [checkAdvTree2, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨s, hs_mem, hs_g, htot_s⟩, hlo_ineq⟩, hhi_ineq⟩ := hchk
    have hIdisc : scaleItems g xs ∈ DiscretizedInstances 2 g :=
      scaleItems_mem_discretizedInstances hg hs_g (htot ▸ htot_s) (hsums s hs_mem)
    have hf₁ : stretchingPayoff 2 (scaleItems g xs) (A₁.run (scaleItems g xs)) =
        (a_hi : ℝ) / (g : ℝ) := by
      rw [stretchingPayoff_scaleItems hg, ha_max]
    have hf₂ : stretchingPayoff 2 (scaleItems g xs) (A₂.run (scaleItems g xs)) =
        (b_hi : ℝ) / (g : ℝ) := by
      rw [stretchingPayoff_scaleItems hg, hb_max]
    exact ⟨scaleItems g xs, hIdisc,
      leaf_ratio_bound hg hlo_den hlo_le hlo_ineq hf₁ hf₂,
      leaf_ratio_bound hg hhi_den hhi_le hhi_ineq hf₁ hf₂⟩
  | .send x b00 b01 b10 b11, xs, a_hi, a_lo, b_hi, b_lo, sums,
      hchk, htot, hsums, ha_max, ha_min, hb_max, hb_min => by
    simp only [checkAdvTree2, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨_, hc00⟩, hc01⟩, hc10⟩, hc11⟩ := hchk
    let r : ℝ := (x : ℝ) / (g : ℝ)
    let d₁ : Fin 2 := A₁.step (scaleItems g xs) (A₁.run (scaleItems g xs)) r
    let d₂ : Fin 2 := A₂.step (scaleItems g xs) (A₂.run (scaleItems g xs)) r
    have hscale_app : scaleItems g (xs ++ [x]) = scaleItems g xs ++ [r] := by
      simp [scaleItems, r]
    have hrun₁ : A₁.run (scaleItems g (xs ++ [x])) = A₁.run (scaleItems g xs) ++ [d₁] := by
      rw [hscale_app, DetOnlineAlg.run_concat]
    have hrun₂ : A₂.run (scaleItems g (xs ++ [x])) = A₂.run (scaleItems g xs) ++ [d₂] := by
      rw [hscale_app, DetOnlineAlg.run_concat]
    have hlen₁ : (A₁.run (scaleItems g xs)).length = xs.length := by
      rw [DetOnlineAlg.run_length, scaleItems, List.length_map]
    have hlen₂ : (A₂.run (scaleItems g xs)).length = xs.length := by
      rw [DetOnlineAlg.run_length, scaleItems, List.length_map]
    have hu₁_0 : intBinLoad (xs ++ [x]) (A₁.run (scaleItems g (xs ++ [x]))) 0 =
        intBinLoad xs (A₁.run (scaleItems g xs)) 0 + if d₁ = 0 then x else 0 := by
      rw [hrun₁, intBinLoad_concat xs _ hlen₁]
    have hu₁_1 : intBinLoad (xs ++ [x]) (A₁.run (scaleItems g (xs ++ [x]))) 1 =
        intBinLoad xs (A₁.run (scaleItems g xs)) 1 + if d₁ = 1 then x else 0 := by
      rw [hrun₁, intBinLoad_concat xs _ hlen₁]
    have hu₂_0 : intBinLoad (xs ++ [x]) (A₂.run (scaleItems g (xs ++ [x]))) 0 =
        intBinLoad xs (A₂.run (scaleItems g xs)) 0 + if d₂ = 0 then x else 0 := by
      rw [hrun₂, intBinLoad_concat xs _ hlen₂]
    have hu₂_1 : intBinLoad (xs ++ [x]) (A₂.run (scaleItems g (xs ++ [x]))) 1 =
        intBinLoad xs (A₂.run (scaleItems g xs)) 1 + if d₂ = 1 then x else 0 := by
      rw [hrun₂, intBinLoad_concat xs _ hlen₂]
    have hsums' : ∀ t ∈ stepSums g x sums, HasBinZeroSum (xs ++ [x]) t :=
      hasBinZeroSum_stepSums hsums
    have htot_app : (∑ k : Fin (xs ++ [x]).length, (xs ++ [x])[k.1]) = a_hi + a_lo + x := by
      have hlen_app : (xs ++ [x]).length = xs.length + 1 := by simp
      have hre := sum_fin_cast hlen_app (fun k : Fin (xs.length + 1) ↦
        (xs ++ [x])[k.1]'(by rw [List.length_append]; simp; omega))
      dsimp only [Fin.val_cast] at hre
      rw [hre, Fin.sum_univ_castSucc]
      have hpre :
          (∑ k : Fin xs.length,
            (xs ++ [x])[(k.castSucc).1]'(lt_trans k.2 (by simp))) =
          ∑ k : Fin xs.length, xs[k.1] := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]
        exact List.getElem_append_left k.2
      rw [hpre, htot]
      simp [Fin.val_last]
    have hA_cases := sorted_step_cases (x := x) ha_max ha_min d₁
    have hB_cases := sorted_step_cases (x := x) hb_max hb_min d₂
    rw [← hu₁_0, ← hu₁_1] at hA_cases
    rw [← hu₂_0, ← hu₂_1] at hB_cases
    rcases hA_cases with ⟨ha_max', ha_min'⟩ | ⟨ha_ne, ha_max', ha_min'⟩ <;>
      rcases hB_cases with ⟨hb_max', hb_min'⟩ | ⟨hb_ne, hb_max', hb_min'⟩
    · exact checkAdvTree2_go hg hlo_den hlo_le hhi_den hhi_le A₁ A₂ b00 (xs ++ [x])
        (a_hi + x) a_lo (b_hi + x) b_lo (stepSums g x sums) hc00
        (by omega) hsums' ha_max' ha_min' hb_max' hb_min'
    · rw [ite_eq_right hb_ne] at hc01
      exact checkAdvTree2_go hg hlo_den hlo_le hhi_den hhi_le A₁ A₂ b01 (xs ++ [x])
        (a_hi + x) a_lo (max b_hi (b_lo + x)) (min b_hi (b_lo + x)) (stepSums g x sums) hc01
        (by omega) hsums' ha_max' ha_min' hb_max' hb_min'
    · rw [ite_eq_right ha_ne] at hc10
      exact checkAdvTree2_go hg hlo_den hlo_le hhi_den hhi_le A₁ A₂ b10 (xs ++ [x])
        (max a_hi (a_lo + x)) (min a_hi (a_lo + x)) (b_hi + x) b_lo (stepSums g x sums) hc10
        (by omega) hsums' ha_max' ha_min' hb_max' hb_min'
    · have hnot_or : ¬ (a_hi = a_lo ∨ b_hi = b_lo) := fun h ↦ h.elim ha_ne hb_ne
      rw [ite_eq_right hnot_or] at hc11
      exact checkAdvTree2_go hg hlo_den hlo_le hhi_den hhi_le A₁ A₂ b11 (xs ++ [x])
        (max a_hi (a_lo + x)) (min a_hi (a_lo + x))
        (max b_hi (b_lo + x)) (min b_hi (b_lo + x)) (stepSums g x sums) hc11
        (by omega) hsums' ha_max' ha_min' hb_max' hb_min'

/-- General soundness theorem for `checkAdvTree2`: if `checkAdvTree2` returns `true` from the empty
initial state `(0, 0, 0, 0, [0])`, then for EVERY `p ∈ [lo_num / lo_den, hi_num / hi_den]` and
EVERY pair `A₁, A₂ : DetOnlineAlg ℝ (Fin 2)` there exists `I ∈ DiscretizedInstances 2 g` (hence
`FitsInUnitBins 2 I`) achieving `29 / 24 ≤ twoMixturePayoff 2 p A₁ A₂ I`. -/
theorem exists_fitsInUnitBins_of_checkAdvTree2 {g lo_num lo_den hi_num hi_den : ℕ}
    (hg : 0 < g) (hlo_den : 0 < lo_den) (hlo_le : lo_num ≤ lo_den)
    (hhi_den : 0 < hi_den) (hhi_le : hi_num ≤ hi_den)
    {t : AdvTree2}
    (hchk : checkAdvTree2 g lo_num lo_den hi_num hi_den t 0 0 0 0 [0] = true)
    {p : ℝ} (hp : p ∈ Set.Icc ((lo_num : ℝ) / (lo_den : ℝ)) ((hi_num : ℝ) / (hi_den : ℝ)))
    (A₁ A₂ : DetOnlineAlg ℝ (Fin 2)) :
    ∃ I ∈ DiscretizedInstances 2 g, 29 / 24 ≤ twoMixturePayoff 2 p A₁ A₂ I := by
  have hsums0 : ∀ s ∈ ([0] : List ℕ), HasBinZeroSum [] s := by
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨Fin.elim0, by simp⟩
  have hscale0 : scaleItems g [] = [] := rfl
  obtain ⟨I, hIdisc, hlo, hhi⟩ :=
    checkAdvTree2_go hg hlo_den hlo_le hhi_den hhi_le A₁ A₂ t [] 0 0 0 0 [0] hchk
      (by simp) hsums0
      (by simp [hscale0, intBinLoad_nil])
      (by simp [hscale0, intBinLoad_nil])
      (by simp [hscale0, intBinLoad_nil])
      (by simp [hscale0, intBinLoad_nil])
  exact ⟨I, hIdisc, le_twoMixturePayoff_of_endpoints hp hlo hhi⟩

/-! #### Certified Trees Covering `[0, 3/8]`, `[3/8, 7/16]`, and `[7/16, 1/2]` -/

private def advTree2_0_to_3_8 : AdvTree2 :=
  let n0 : AdvTree2 := .leaf
  let n1 := .send 2 n0 n0 n0 n0; let n2 := .send 1 n0 n0 n0 n0
  let n3 := .send 2 n0 n1 n2 n1; let n4 := .send 3 n0 n0 n0 n0
  let n5 := .send 2 n0 n1 n0 n0; let n6 := .send 1 n3 n4 n5 n4
  .send 1 n6 n0 n0 n0

private def advTree2_3_8_to_7_16 : AdvTree2 :=
  let n0 : AdvTree2 := .leaf
  let n1 := .send 10 n0 n0 n0 n0; let n2 := .send 8 n0 n0 n0 n0
  let n3 := .send 12 n0 n0 n0 n0; let n4 := .send 14 n0 n1 n2 n3
  let n5 := .send 13 n0 n0 n0 n0; let n6 := .send 14 n0 n0 n0 n0
  let n7 := .send 14 n0 n5 n3 n6; let n8 := .send 11 n0 n0 n0 n0
  let n9 := .send 14 n0 n3 n8 n5; let n10 := .send 9 n0 n0 n0 n0
  let n11 := .send 12 n0 n1 n10 n8; let n12 := .send 21 n0 n0 n0 n0
  let n13 := .send 19 n0 n0 n0 n0; let n14 := .send 4 n11 n12 n12 n13
  let n15 := .send 3 n4 n7 n9 n14; let n16 := .send 12 n0 n8 n6 n5
  let n17 := .send 12 n0 n8 n8 n3; let n18 := .send 20 n0 n0 n0 n0
  let n19 := .send 2 n17 n12 n12 n18; let n20 := .send 5 n16 n12 n19 n13
  let n21 := .send 14 n0 n6 n6 n6; let n22 := .send 12 n0 n3 n3 n3
  let n23 := .send 3 n22 n18 n12 n13; let n24 := .send 1 n23 n12 n12 n12
  let n25 := .send 3 n9 n14 n21 n24; let n26 := .send 13 n0 n3 n3 n5
  let n27 := .send 18 n0 n0 n0 n0; let n28 := .send 5 n26 n18 n12 n27
  let n29 := .send 3 n15 n20 n25 n28; let n30 := .send 13 n0 n3 n5 n5
  let n31 := .send 8 n30 n0 n18 n0; let n32 := .send 13 n0 n5 n10 n5
  let n33 := .send 8 n32 n18 n0 n0; let n34 := .send 6 n0 n0 n0 n0
  let n35 := .send 12 n0 n2 n34 n1; let n36 := .send 16 n0 n0 n0 n0
  let n37 := .send 6 n35 n27 n18 n36; let n38 := .send 3 n37 n18 n12 n13
  let n39 := .send 3 n38 n0 n0 n0; let n40 := .send 4 n29 n31 n33 n39
  .send 4 n40 n0 n0 n0

private def advTree2_7_16_to_1_2 : AdvTree2 :=
  let n0 : AdvTree2 := .leaf
  let n1 := .send 7 n0 n0 n0 n0; let n2 := .send 7 n0 n1 n1 n1
  let n3 := .send 6 n0 n0 n0 n0; let n4 := .send 6 n0 n3 n3 n3
  let n5 := .send 9 n0 n0 n0 n0; let n6 := .send 2 n4 n0 n5 n0
  let n7 := .send 2 n4 n5 n0 n0; let n8 := .send 2 n2 n6 n7 n5
  let n9 := .send 5 n0 n0 n0 n0; let n10 := .send 6 n0 n9 n9 n3
  let n11 := .send 4 n0 n0 n0 n0; let n12 := .send 5 n0 n11 n9 n9
  let n13 := .send 8 n0 n0 n0 n0; let n14 := .send 2 n12 n5 n5 n13
  let n15 := .send 1 n10 n4 n4 n14; let n16 := .send 5 n0 n9 n11 n9
  let n17 := .send 3 n16 n13 n5 n13; let n18 := .send 3 n15 n0 n17 n0
  let n19 := .send 2 n16 n5 n5 n13; let n20 := .send 1 n10 n4 n4 n19
  let n21 := .send 3 n12 n5 n13 n13; let n22 := .send 3 n20 n21 n0 n0
  let n23 := .send 3 n0 n0 n0 n0; let n24 := .send 2 n0 n0 n0 n0
  let n25 := .send 6 n0 n23 n24 n11; let n26 := .send 3 n25 n5 n5 n1
  let n27 := .send 3 n26 n0 n0 n0; let n28 := .send 1 n8 n18 n22 n27
  .send 1 n28 n0 n0 n0

private theorem checkAdvTree2_0_to_3_8 :
    checkAdvTree2 3 0 1 3 8 advTree2_0_to_3_8 0 0 0 0 [0] = true := by decide

private theorem checkAdvTree2_3_8_to_7_16 :
    checkAdvTree2 21 3 8 7 16 advTree2_3_8_to_7_16 0 0 0 0 [0] = true := by decide

private theorem checkAdvTree2_7_16_to_1_2 :
    checkAdvTree2 9 7 16 1 2 advTree2_7_16_to_1_2 0 0 0 0 [0] = true := by decide

/-- Granularity refinement for `DiscretizedInstances`: if `0 < g₁`, `0 < g₂`, and `g₁ ∣ g₂`, then
every granularity-`g₁` instance is also a granularity-`g₂` instance. -/
theorem DiscretizedInstances.mono_dvd {m g₁ g₂ : ℕ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hdvd : g₁ ∣ g₂) :
    DiscretizedInstances m g₁ ⊆ DiscretizedInstances m g₂ := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc : c ≠ 0 := fun h ↦ by simp [h] at hg₂
  intro I ⟨hI, hdisc⟩
  refine ⟨hI, fun x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hdisc x hx
  refine ⟨k * c, ?_⟩
  have hg₁R : (g₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg₁.ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  push_cast
  field_simp [hg₁R, hcR]

/-! #### Main `29 / 24` Lower Bound Theorems on `ℳ_2` for `m = 2` Bins -/

private theorem exists_discretized_63_half {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (A₁ A₂ : DetOnlineAlg ℝ (Fin 2)) :
    ∃ I ∈ DiscretizedInstances 2 63, 29 / 24 ≤ twoMixturePayoff 2 p A₁ A₂ I := by
  rcases le_or_gt p (3 / 8) with hp₁ | hp₁
  · have hmem : p ∈ Set.Icc (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) := by
      refine ⟨?_, ?_⟩
      · norm_num; exact hp.1
      · norm_num; exact hp₁
    obtain ⟨I, hIdisc, hpay⟩ :=
      exists_fitsInUnitBins_of_checkAdvTree2 (by decide) (by decide) (by decide)
        (by decide) (by decide) checkAdvTree2_0_to_3_8 hmem A₁ A₂
    exact ⟨I, DiscretizedInstances.mono_dvd (by decide) (by decide) ⟨21, rfl⟩ hIdisc, hpay⟩
  · rcases le_or_gt p (7 / 16) with hp₂ | hp₂
    · have hmem :
          p ∈ Set.Icc (((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) (((7 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) := by
        refine ⟨?_, ?_⟩
        · norm_num; linarith
        · norm_num; linarith
      obtain ⟨I, hIdisc, hpay⟩ :=
        exists_fitsInUnitBins_of_checkAdvTree2 (by decide) (by decide) (by decide)
          (by decide) (by decide) checkAdvTree2_3_8_to_7_16 hmem A₁ A₂
      exact ⟨I, DiscretizedInstances.mono_dvd (by decide) (by decide) ⟨3, rfl⟩ hIdisc, hpay⟩
    · have hmem :
          p ∈ Set.Icc (((7 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) := by
        refine ⟨?_, ?_⟩
        · norm_num; linarith
        · norm_num; exact hp.2
      obtain ⟨I, hIdisc, hpay⟩ :=
        exists_fitsInUnitBins_of_checkAdvTree2 (by decide) (by decide) (by decide)
          (by decide) (by decide) checkAdvTree2_7_16_to_1_2 hmem A₁ A₂
      exact ⟨I, DiscretizedInstances.mono_dvd (by decide) (by decide) ⟨7, rfl⟩ hIdisc, hpay⟩

/-- Strengthened discretized `29 / 24` lower bound on `m = 2` bins: for every `p ∈ [0, 1]` and
every pair `A₁, A₂ : DetOnlineAlg ℝ (Fin 2)`, there exists `I ∈ DiscretizedInstances 2 63` on which
`twoMixturePayoff 2 p A₁ A₂ I ≥ 29 / 24`. -/
theorem exists_discretizedInstances_63_le_twoMixturePayoff {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (A₁ A₂ : DetOnlineAlg ℝ (Fin 2)) :
    ∃ I ∈ DiscretizedInstances 2 63, 29 / 24 ≤ twoMixturePayoff 2 p A₁ A₂ I := by
  rcases le_or_gt p (1 / 2) with hle | hgt
  · exact exists_discretized_63_half ⟨hp.1, hle⟩ A₁ A₂
  · have hsym : 1 - p ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hp.2], by linarith⟩
    obtain ⟨I, hI, hpay⟩ := exists_discretized_63_half hsym A₂ A₁
    rw [twoMixturePayoff_one_sub] at hpay
    exact ⟨I, hI, hpay⟩

/-- Unconditional `29 / 24` lower bound for every two-algorithm mixture `(p, A₁, A₂)` on `m = 2`
bins: for every `p ∈ [0, 1]` and every pair `A₁, A₂ : DetOnlineAlg ℝ (Fin 2)`, there exists a valid
`2`-bin instance `I` on which `twoMixturePayoff 2 p A₁ A₂ I ≥ 29 / 24`. -/
theorem exists_fitsInUnitBins_two_le_twoMixturePayoff {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (A₁ A₂ : DetOnlineAlg ℝ (Fin 2)) :
    ∃ I, FitsInUnitBins 2 I ∧ 29 / 24 ≤ twoMixturePayoff 2 p A₁ A₂ I := by
  obtain ⟨I, hIdisc, hpay⟩ := exists_discretizedInstances_63_le_twoMixturePayoff hp A₁ A₂
  exact ⟨I, hIdisc.1, hpay⟩

/-- Finite-mixture `29 / 24` lower bound: every finite mixed strategy over `k ≤ 2` deterministic
online algorithms for `2`-bin stretching incurs expected payoff at least `29 / 24` on some valid
instance. -/
theorem FiniteMixedStrategy.exists_instance_le_expectedPayoff_two {k : ℕ}
    (S : FiniteMixedStrategy (DetOnlineAlg ℝ (Fin 2)) k) (hk : k ≤ 2) :
    ∃ I ∈ (onlineBinStretchingGame 2).instances,
      29 / 24 ≤ S.expectedPayoff (onlineBinStretchingGame 2) I := by
  obtain ⟨p, hp, A₁, A₂, hpEq⟩ := S.exists_twoMixturePayoff_eq_of_le_two hk
  obtain ⟨I, hI, hpay⟩ := exists_fitsInUnitBins_two_le_twoMixturePayoff hp A₁ A₂
  refine ⟨I, hI, ?_⟩
  rw [hpEq I]
  exact hpay

/-- Worst-case expected payoff of every finite mixed strategy over `k ≤ 2` deterministic algorithms
for `2`-bin online bin stretching is at least `29 / 24`. -/
theorem FiniteMixedStrategy.twenty_nine_div_twenty_four_le_worstCase_two {k : ℕ}
    (S : FiniteMixedStrategy (DetOnlineAlg ℝ (Fin 2)) k) (hk : k ≤ 2) :
    29 / 24 ≤ S.worstCase (onlineBinStretchingGame 2) := by
  obtain ⟨I, hI, hpay⟩ := S.exists_instance_le_expectedPayoff_two hk
  have hbdd : BddAbove
      ((fun J ↦ S.expectedPayoff (onlineBinStretchingGame 2) J) ''
        (onlineBinStretchingGame 2).instances) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    dsimp only
    obtain ⟨p, hp, A₁, A₂, hpEq⟩ := S.exists_twoMixturePayoff_eq_of_le_two hk
    rw [hpEq J]
    simpa using twoMixturePayoff_le_bins hp A₁ A₂ hJ
  exact hpay.trans (le_csSup hbdd ⟨I, hI, rfl⟩)

/-- No finite mixed strategy over `k ≤ 2` deterministic algorithms for `2`-bin online bin
stretching is `c`-competitive for any `c < 29 / 24`. -/
theorem FiniteMixedStrategy.not_isCompetitive_of_lt_twenty_nine_div_twenty_four {k : ℕ}
    (S : FiniteMixedStrategy (DetOnlineAlg ℝ (Fin 2)) k) (hk : k ≤ 2)
    {c : ℝ} (hc : c < 29 / 24) :
    ¬ S.IsCompetitive (onlineBinStretchingGame 2) c := by
  intro hcomp
  obtain ⟨I, hI, hpay⟩ := S.exists_instance_le_expectedPayoff_two hk
  linarith [hcomp I hI]

/-- Measure-theoretic `29 / 24` lower bound on `IsInFiniteMixtureClass 2`: for any probability
measure `μ` in $\mathcal{M}_2$ over a measurable parameter space `α` indexing deterministic `2`-bin
algorithms, some valid instance forces expected payoff at least `29 / 24`. -/
theorem exists_instance_le_integral_of_isInFiniteMixtureClass_two {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (alg : α → DetOnlineAlg ℝ (Fin 2)) {μ : Measure α} (hμ : IsInFiniteMixtureClass 2 μ) :
    ∃ I ∈ (onlineBinStretchingGame 2).instances,
      29 / 24 ≤ ∫ a, (onlineBinStretchingGame 2).payoff I ((alg a).run I) ∂μ := by
  obtain ⟨σ, rfl⟩ := hμ
  let S : FiniteMixedStrategy (DetOnlineAlg ℝ (Fin 2)) 2 :=
    { pure := fun i ↦ alg (σ.pure i)
      weight := σ.weight
      weight_nonneg := σ.weight_nonneg
      sum_weight := σ.sum_weight }
  obtain ⟨I, hI, hpay⟩ := S.exists_instance_le_expectedPayoff_two le_rfl
  refine ⟨I, hI, ?_⟩
  rw [σ.integral_toMeasure_eq_sum (fun a ↦ (onlineBinStretchingGame 2).payoff I ((alg a).run I))]
  exact hpay

/-- Behavioral `29 / 24` lower bound on `IsInMixtureClass 2`: for every behavioral online algorithm
`A` in $\mathcal{M}_2$ for `2` bins, there exists a valid instance `I` on which `A`'s expected
stretching payoff is at least `29 / 24`. -/
theorem exists_instance_le_expectedPayoff_of_isInMixtureClass_two
    (A : BehavioralOnlineAlg ℝ (Fin 2)) (hA : A.IsInMixtureClass 2) :
    ∃ I ∈ (onlineBinStretchingGame 2).instances,
      29 / 24 ≤ (onlineBinStretchingGame 2).expectedPayoff A I := by
  obtain ⟨S, hS⟩ := A.exists_finiteMixedStrategy_expectedPayoff_eq hA (onlineBinStretchingGame 2)
  obtain ⟨I, hI, hpay⟩ := S.exists_instance_le_expectedPayoff_two le_rfl
  refine ⟨I, hI, ?_⟩
  rw [hS I]
  exact hpay

/-- Every behavioral online algorithm in $\mathcal{M}_2$ for `2`-bin online bin stretching has
randomized worst-case stretching payoff at least `29 / 24`. -/
theorem twenty_nine_div_twenty_four_le_randWorstCase_of_isInMixtureClass_two
    (A : BehavioralOnlineAlg ℝ (Fin 2)) (hA : A.IsInMixtureClass 2) :
    29 / 24 ≤ (onlineBinStretchingGame 2).randWorstCase A := by
  obtain ⟨I, hI, hpay⟩ := exists_instance_le_expectedPayoff_of_isInMixtureClass_two A hA
  exact hpay.trans (le_csSup (onlineBinStretchingGame_rand_bddAbove A) ⟨I, hI, rfl⟩)

/-- No behavioral online algorithm in $\mathcal{M}_2$ has competitive ratio smaller than `29 / 24`
for `2`-bin online bin stretching. -/
theorem not_isCompetitiveRand_of_isInMixtureClass_two
    (A : BehavioralOnlineAlg ℝ (Fin 2)) (hA : A.IsInMixtureClass 2)
    {c : ℝ} (hc : c < 29 / 24) :
    ¬ (onlineBinStretchingGame 2).IsCompetitiveRand A c := by
  intro hcomp
  obtain ⟨I, hI, hpay⟩ := exists_instance_le_expectedPayoff_of_isInMixtureClass_two A hA
  linarith [hcomp I hI]

/-- Direct corollary for `DetOnlineAlg.mixBehavioral`: no Kuhn behavioral mixture of two
deterministic `2`-bin algorithms has competitive ratio smaller than `29 / 24`. -/
theorem not_isCompetitiveRand_mixBehavioral_two
    (A₁ A₂ : DetOnlineAlg ℝ (Fin 2)) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hmeas₁ : ∀ i : ℕ, Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      A₁.step h.prevReqs h.prevDecs h.currReq))
    (hmeas₂ : ∀ i : ℕ, Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      A₂.step h.prevReqs h.prevDecs h.currReq))
    (hcompat₁ : ∀ i : ℕ, MeasurableSet {h : StepHistory ℝ (Fin 2) i |
      h.prevDecs = A₁.run h.prevReqs})
    (hcompat₂ : ∀ i : ℕ, MeasurableSet {h : StepHistory ℝ (Fin 2) i |
      h.prevDecs = A₂.run h.prevReqs})
    {c : ℝ} (hc : c < 29 / 24) :
    ¬ (onlineBinStretchingGame 2).IsCompetitiveRand
        (DetOnlineAlg.mixBehavioral A₁ A₂ p hmeas₁ hmeas₂ hcompat₁ hcompat₂) c :=
  not_isCompetitiveRand_of_isInMixtureClass_two _
    (DetOnlineAlg.isInMixtureClass_mixBehavioral A₁ A₂ hp₀ hp₁
      hmeas₁ hmeas₂ hcompat₁ hcompat₂) hc

/-- Item-size threshold deterministic algorithm for `2`-bin stretching: places arriving item `r`
into bin `0` when `r ≤ θ` and into bin `1` otherwise. -/
noncomputable def itemThresholdAlg (θ : ℝ) : DetOnlineAlg ℝ (Fin 2) where
  step _ _ r := if r ≤ θ then 0 else 1

private theorem itemThresholdAlg_run (θ : ℝ) (I : List ℝ) :
    (itemThresholdAlg θ).run I = I.map (fun r : ℝ ↦ if r ≤ θ then (0 : Fin 2) else 1) := by
  have hgo : ∀ (I_prev : List ℝ) (D_prev : List (Fin 2)) (J : List ℝ),
      (itemThresholdAlg θ).runFrom I_prev D_prev J =
        J.map (fun r : ℝ ↦ if r ≤ θ then (0 : Fin 2) else 1) := by
    intro I_prev D_prev J
    induction J generalizing I_prev D_prev with
    | nil => rfl
    | cons _ _ ih =>
      rw [DetOnlineAlg.runFrom_cons, List.map_cons]
      dsimp only
      rw [ih]
      rfl
  exact hgo [] [] I

theorem measurable_step_itemThresholdAlg (θ : ℝ) (i : ℕ) :
    Measurable (fun h : StepHistory ℝ (Fin 2) i ↦
      (itemThresholdAlg θ).step h.prevReqs h.prevDecs h.currReq) := by
  dsimp only [itemThresholdAlg]
  simp_rw [StepHistory.currReq_def]
  exact Measurable.ite
    (measurableSet_le ((measurable_pi_apply (Fin.last i)).comp measurable_fst) measurable_const)
    measurable_const measurable_const

theorem measurableSet_compat_itemThresholdAlg (θ : ℝ) (i : ℕ) :
    MeasurableSet {h : StepHistory ℝ (Fin 2) i |
      h.prevDecs = (itemThresholdAlg θ).run h.prevReqs} := by
  have hEq : {h : StepHistory ℝ (Fin 2) i |
      h.prevDecs = (itemThresholdAlg θ).run h.prevReqs} =
      ⋂ j : Fin i,
        ({h | h.1 j.castSucc ≤ θ} ∩ {h | h.2 j = 0}) ∪
          ({h | h.1 j.castSucc ≤ θ}ᶜ ∩ {h | h.2 j = 1}) := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, itemThresholdAlg_run, StepHistory.prevDecs_def, StepHistory.prevReqs_def,
      List.map_ofFn]
    refine ⟨fun hL j ↦ ?_, fun hall ↦ List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_⟩
    · have hj : h.2 j = if h.1 j.castSucc ≤ θ then (0 : Fin 2) else 1 := by
        simpa [j.2] using congrArg (fun l ↦ l[j.1]?) hL
      by_cases hle : h.1 j.castSucc ≤ θ
      · exact Or.inl ⟨hle, by simpa [hle] using hj⟩
      · exact Or.inr ⟨hle, by simpa [hle] using hj⟩
    · simp only [List.length_ofFn] at hk₁
      rw [List.getElem_ofFn, List.getElem_ofFn, Function.comp_apply]
      rcases hall ⟨k, hk₁⟩ with ⟨hle, h0⟩ | ⟨hnle, h1⟩
      · rw [h0, ite_eq_left hle]
      · rw [h1, ite_eq_right hnle]
  rw [hEq]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hmle : MeasurableSet {h : StepHistory ℝ (Fin 2) i | h.1 j.castSucc ≤ θ} :=
    measurableSet_le ((measurable_pi_apply j.castSucc).comp measurable_fst) measurable_const
  have hm0 : MeasurableSet {h : StepHistory ℝ (Fin 2) i | h.2 j = 0} :=
    ((measurable_pi_apply j).comp measurable_snd) (measurableSet_singleton 0)
  have hm1 : MeasurableSet {h : StepHistory ℝ (Fin 2) i | h.2 j = 1} :=
    ((measurable_pi_apply j).comp measurable_snd) (measurableSet_singleton 1)
  exact (hmle.inter hm0).union (hmle.compl.inter hm1)

/-- Concrete two-threshold behavioral mixture in $\mathcal{M}_2$ for `2`-bin online bin stretching,
choosing `itemThresholdAlg θ₁` with probability `p` and `itemThresholdAlg θ₂` with probability
`1 - p`. -/
noncomputable def itemThresholdMixBehavioral (θ₁ θ₂ p : ℝ) : BehavioralOnlineAlg ℝ (Fin 2) :=
  DetOnlineAlg.mixBehavioral (itemThresholdAlg θ₁) (itemThresholdAlg θ₂) p
    (measurable_step_itemThresholdAlg θ₁) (measurable_step_itemThresholdAlg θ₂)
    (measurableSet_compat_itemThresholdAlg θ₁) (measurableSet_compat_itemThresholdAlg θ₂)

/-- Every two-threshold mixture `itemThresholdMixBehavioral θ₁ θ₂ p` (`p ∈ [0, 1]`) belongs to
`BehavioralOnlineAlg.IsInMixtureClass 2` and hence has worst-case stretching payoff `≥ 29 / 24`. -/
theorem isInMixtureClass_itemThresholdMixBehavioral (θ₁ θ₂ : ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (itemThresholdMixBehavioral θ₁ θ₂ p).IsInMixtureClass 2 ∧
      29 / 24 ≤ (onlineBinStretchingGame 2).randWorstCase (itemThresholdMixBehavioral θ₁ θ₂ p) := by
  have hmem := DetOnlineAlg.isInMixtureClass_mixBehavioral
    (itemThresholdAlg θ₁) (itemThresholdAlg θ₂) hp.1 hp.2
    (measurable_step_itemThresholdAlg θ₁) (measurable_step_itemThresholdAlg θ₂)
    (measurableSet_compat_itemThresholdAlg θ₁) (measurableSet_compat_itemThresholdAlg θ₂)
  exact ⟨hmem, twenty_nine_div_twenty_four_le_randWorstCase_of_isInMixtureClass_two _ hmem⟩

end Papers.arxiv_2405_19071
