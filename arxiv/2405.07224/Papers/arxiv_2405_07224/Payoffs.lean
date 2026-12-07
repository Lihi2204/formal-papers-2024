module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.PotentialGame
public import Papers.arxiv_2405_07224.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Strategic Equivalence, Potential Calculus, and Game Classes

This module formalizes Section 2 (strategic equivalence, potential games, harmonic games) and
Appendix B (`App-Reduction.tex`: Lemma B.4, Proposition B.5, Proposition B.6) of
`arXiv:2405.07224v2`.

## Main declarations

- `Papers.arxiv_2405_07224.IsStrategicallyEquivalent`,
  `Papers.arxiv_2405_07224.IsNonStrategic`: strategic equivalence (`eq:strat-equiv`) and
  non-strategic games (`eq:non-strategic-game`).
- `Papers.arxiv_2405_07224.isStrategicallyEquivalent_iff_sub_isNonStrategic`,
  `Papers.arxiv_2405_07224.isNonStrategic_iff_effPayoffField_eq_zero`,
  `Papers.arxiv_2405_07224.isStrategicallyEquivalent_iff_effPayoffField_eq`: Lemma B.4,
  Proposition B.5, and Proposition B.6.
- `Papers.arxiv_2405_07224.hasFDerivAt_multilinearExt`,
  `Papers.arxiv_2405_07224.isExactPotential_iff_differential`: differential characterization
  (`eq:pot-diff`) of `GameTheory.IsExactPotential`.
- `Papers.arxiv_2405_07224.IsHarmonicGame`, `Papers.arxiv_2405_07224.IsNormalizedGame`,
  `Papers.arxiv_2405_07224.IsZeroSumGame`,
  `Papers.arxiv_2405_07224.IsStrictPureNashEquilibrium`: game classes and solution concepts.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Topology

section AlgebraicPayoffFields

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem payoffField_add (u u' : ι → (∀ j, A j) → ℝ) :
    payoffField (fun i a ↦ u i a + u' i a) = payoffField u + payoffField u' := by
  ext x i a
  simp only [Pi.add_apply, payoffField_eq_sum, add_mul, Finset.sum_add_distrib]

theorem payoffField_sub (u u' : ι → (∀ j, A j) → ℝ) :
    payoffField (fun i a ↦ u i a - u' i a) = payoffField u - payoffField u' := by
  ext x i a
  simp only [Pi.sub_apply, payoffField_eq_sum, sub_mul, Finset.sum_sub_distrib]

theorem payoffField_smul (c : ℝ) (u : ι → (∀ j, A j) → ℝ) :
    payoffField (fun i a ↦ c * u i a) = fun x i a ↦ c * payoffField u x i a := by
  ext x i a
  simp only [payoffField_eq_sum, mul_assoc, Finset.mul_sum]

theorem effPayoffField_add (u u' : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    effPayoffField (fun i a ↦ u i a + u' i a) a₀ =
      effPayoffField u a₀ + effPayoffField u' a₀ := by
  ext xe i μ
  simp only [effPayoffField_apply, Pi.add_apply, payoffField_add]
  ring

theorem effPayoffField_sub (u u' : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    effPayoffField (fun i a ↦ u i a - u' i a) a₀ =
      effPayoffField u a₀ - effPayoffField u' a₀ := by
  ext xe i μ
  simp only [effPayoffField_apply, Pi.sub_apply, payoffField_sub]
  ring

theorem effPayoffField_smul (c : ℝ) (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    effPayoffField (fun i a ↦ c * u i a) a₀ =
      fun xe i μ ↦ c * effPayoffField u a₀ xe i μ := by
  ext xe i μ
  simp only [effPayoffField_apply, payoffField_smul]
  ring

theorem multilinearExt_update_eq_sum_mul_payoffField (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (b : A i) (x : Weights ι A) :
    multilinearExt (fun a ↦ u i (Function.update a i b)) x =
      (∑ c : A i, x i c) * payoffField u x i b := by
  rw [multilinearExt_def, payoffField_eq_sum, Finset.sum_mul]
  let F : (∀ j, A j) → ℝ := fun a ↦ u i (Function.update a i b) * ∏ j, x j (a j)
  have hfib : (∑ a : ∀ j, A j, F a) =
      ∑ c : A i, ∑ a : ∀ j, A j with a i = c, F a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j ↦ a i)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hfib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun a _ ↦ Function.update a i b) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, Function.update_self, and_self]
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ i = c := (Finset.mem_filter.mp ha₁).2
    have h2 : a₂ i = c := (Finset.mem_filter.mp ha₂).2
    ext j
    by_cases hji : j = i
    · subst hji; exact h1.trans h2.symm
    · have hj := congrFun heq j
      simpa [Function.update_of_ne hji] using hj
  · intro a ha
    have ha_b : a i = b := (Finset.mem_filter.mp ha).2
    refine ⟨Function.update a i c, by simp, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [ha_b]
    · simp [Function.update_of_ne hji]
  · intro a ha
    have ha_c : a i = c := (Finset.mem_filter.mp ha).2
    dsimp only [F]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j (a j)) (Finset.mem_univ i), ha_c]
    have hprod : (∏ j ∈ Finset.univ.erase i, x j (Function.update a i b j)) =
        ∏ j ∈ Finset.univ.erase i, x j (a j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hprod]
    ring

end AlgebraicPayoffFields

section StrategicEquivalence

variable {ι : Type*} {A : ι → Type*}

/-- Strategic equivalence of finite normal-form games (`eq:strat-equiv`). -/
def IsStrategicallyEquivalent [DecidableEq ι] (u u' : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ i (a : ∀ j, A j) (b : A i),
    u' i (Function.update a i b) - u' i a = u i (Function.update a i b) - u i a

theorem isStrategicallyEquivalent_iff [DecidableEq ι] (u u' : ι → (∀ j, A j) → ℝ) :
    IsStrategicallyEquivalent u u' ↔
      ∀ i (a : ∀ j, A j) (b : A i),
        u' i (Function.update a i b) - u' i a = u i (Function.update a i b) - u i a :=
  Iff.rfl

theorem isStrategicallyEquivalent_iff_forall_profiles [DecidableEq ι]
    (u u' : ι → (∀ j, A j) → ℝ) :
    IsStrategicallyEquivalent u u' ↔
      ∀ i (a a' : ∀ j, A j),
        u' i (Function.update a i (a' i)) - u' i a =
          u i (Function.update a i (a' i)) - u i a :=
  ⟨fun h i a a' ↦ h i a (a' i), fun h i a b ↦ by simpa using h i a (Function.update a i b)⟩

theorem isStrategicallyEquivalent_refl [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) :
    IsStrategicallyEquivalent u u :=
  fun _ _ _ ↦ rfl

theorem isStrategicallyEquivalent_symm [DecidableEq ι] {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsStrategicallyEquivalent u u') : IsStrategicallyEquivalent u' u :=
  fun i a b ↦ (h i a b).symm

theorem isStrategicallyEquivalent_trans [DecidableEq ι] {u₁ u₂ u₃ : ι → (∀ j, A j) → ℝ}
    (h₁₂ : IsStrategicallyEquivalent u₁ u₂) (h₂₃ : IsStrategicallyEquivalent u₂ u₃) :
    IsStrategicallyEquivalent u₁ u₃ :=
  fun i a b ↦ (h₂₃ i a b).trans (h₁₂ i a b)

/-- Non-strategic finite games (`eq:non-strategic-game`): all players are indifferent between all
unilateral choices. -/
def IsNonStrategic [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ i (a : ∀ j, A j) (b : A i), u i (Function.update a i b) = u i a

theorem isNonStrategic_iff [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) :
    IsNonStrategic u ↔ ∀ i (a : ∀ j, A j) (b : A i), u i (Function.update a i b) = u i a :=
  Iff.rfl

/-- Lemma `lemma:strat-equiv-iff-difference-non-strategic`: two finite games are strategically
equivalent iff their difference is non-strategic. -/
theorem isStrategicallyEquivalent_iff_sub_isNonStrategic [DecidableEq ι]
    (u u' : ι → (∀ j, A j) → ℝ) :
    IsStrategicallyEquivalent u u' ↔ IsNonStrategic (fun i a ↦ u' i a - u i a) := by
  constructor
  · intro h i a b
    have := h i a b
    linarith
  · intro h i a b
    have := h i a b
    linarith

theorem isNashEquilibrium_iff_of_isStrategicallyEquivalent [DecidableEq ι]
    {u u' : ι → (∀ j, A j) → ℝ} (h : IsStrategicallyEquivalent u u') (a : ∀ j, A j) :
    GameTheory.IsNashEquilibrium u a ↔ GameTheory.IsNashEquilibrium u' a := by
  simp only [GameTheory.isNashEquilibrium_iff]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  have heq := h i a b
  constructor <;> intro hle <;> linarith

section FiniteGames

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

theorem multilinearPayoff_sub_eq_of_isStrategicallyEquivalent [∀ i, DecidableEq (A i)]
    {u u' : ι → (∀ j, A j) → ℝ} (h : IsStrategicallyEquivalent u u') (i : ι)
    (x : Weights ι A) (b c : A i) :
    payoffField u' x i b - payoffField u' x i c =
      payoffField u x i b - payoffField u x i c := by
  simp only [payoffField_eq_sum]
  have expand (w : ι → (∀ j, A j) → ℝ) :
      (∑ p : ∀ j, A j with p i = b, w i p * ∏ j ∈ Finset.univ.erase i, x j (p j)) -
        ∑ p : ∀ j, A j with p i = c, w i p * ∏ j ∈ Finset.univ.erase i, x j (p j) =
      ∑ p : ∀ j, A j with p i = b,
        (w i p - w i (Function.update p i c)) * ∏ j ∈ Finset.univ.erase i, x j (p j) := by
    have hbij :
        (∑ p : ∀ j, A j with p i = c, w i p * ∏ j ∈ Finset.univ.erase i, x j (p j)) =
          ∑ p : ∀ j, A j with p i = b,
            w i (Function.update p i c) * ∏ j ∈ Finset.univ.erase i, x j (p j) := by
      refine (Finset.sum_bij (fun p _ ↦ Function.update p i c) ?_ ?_ ?_ ?_).symm
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, Function.update_self, and_self]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁ i = b := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂ i = b := (Finset.mem_filter.mp hp₂).2
        ext j
        by_cases hji : j = i
        · subst hji; exact h1.trans h2.symm
        · have hj := congrFun heq j
          simpa [Function.update_of_ne hji] using hj
      · intro p hp
        have hp_c : p i = c := (Finset.mem_filter.mp hp).2
        refine ⟨Function.update p i b, by simp, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hp_c]
        · simp [Function.update_of_ne hji]
      · intro p _
        have hprod : (∏ j ∈ Finset.univ.erase i, x j (Function.update p i c j)) =
            ∏ j ∈ Finset.univ.erase i, x j (p j) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        rw [hprod]
    rw [hbij, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (sub_mul _ _ _).symm
  rw [expand u', expand u]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := h i p c
  have hsub : u' i p - u' i (Function.update p i c) =
      u i p - u i (Function.update p i c) := by linarith
  rw [hsub]

theorem isMixedNashEquilibrium_iff_of_isStrategicallyEquivalent {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsStrategicallyEquivalent u u') (σ : StrategyProfile ι A) :
    GameTheory.IsMixedNashEquilibrium u σ ↔ GameTheory.IsMixedNashEquilibrium u' σ := by
  classical
  simp only [GameTheory.isMixedNashEquilibrium_iff_pure]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  have hdiff (w : ι → (∀ j, A j) → ℝ) :
      GameTheory.mixedPayoff w i (Function.update σ i (.single b)) -
        GameTheory.mixedPayoff w i σ =
      ∑ a : A i, (σ i).weights a *
        (payoffField w (profileWeights σ) i b - payoffField w (profileWeights σ) i a) := by
    have h1 : GameTheory.mixedPayoff w i (Function.update σ i (.single b)) =
        ∑ a : A i, (σ i).weights a * payoffField w (profileWeights σ) i b := by
      have hupd : (fun j ↦ (⇑(Function.update σ i (.single b) j).weights : A j → ℝ)) =
          Function.update (profileWeights σ) i (Pi.single b 1) := by
        ext j c
        by_cases hji : j = i
        · subst hji
          simp [Convexity.StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply,
            eq_comm]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji, profileWeights_apply]
      rw [GameTheory.mixedPayoff_eq_multilinearPayoff, hupd, ← payoffField_apply,
        ← Finset.sum_mul, (σ i).total_of_fintype, one_mul]
    have h2 : GameTheory.mixedPayoff w i σ =
        ∑ a : A i, (σ i).weights a * payoffField w (profileWeights σ) i a := by
      rw [GameTheory.mixedPayoff_eq_multilinearPayoff, multilinearPayoff_eq_sum_payoffField]
      rfl
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (mul_sub _ _ _).symm
  have heq :
      GameTheory.mixedPayoff u' i (Function.update σ i (.single b)) -
        GameTheory.mixedPayoff u' i σ =
      GameTheory.mixedPayoff u i (Function.update σ i (.single b)) -
        GameTheory.mixedPayoff u i σ := by
    rw [hdiff u', hdiff u]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [multilinearPayoff_sub_eq_of_isStrategicallyEquivalent h]
  constructor <;> intro hle <;> linarith

/-- Proposition `prop:non-strategic-iff-vanishing-eff-payfield` (open-cube form): a game is
non-strategic iff its effective payoff field vanishes identically on `openCornerOfCube a₀`. -/
theorem isNonStrategic_iff_effPayoffField_eq_zero_on_openCornerOfCube [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsNonStrategic u ↔ ∀ xe ∈ openCornerOfCube a₀, effPayoffField u a₀ xe = 0 := by
  constructor
  · intro h xe _
    ext i μ
    rw [effPayoffField_apply, payoffField_eq_sum, payoffField_eq_sum]
    have heq := multilinearPayoff_sub_eq_of_isStrategicallyEquivalent
      (u := fun _ _ ↦ 0) (u' := u) (fun j a b ↦ by simp [h j a b])
      i (iotaZero a₀ xe) μ.1 (a₀ i)
    simpa [payoffField_eq_sum, sub_eq_zero] using heq
  · intro h i a b
    have hz_diff : ∀ d : A i, ∀ x ∈ interiorSimplexWeights,
        multilinearExt
          (fun p ↦ u i (Function.update p i d) - u i (Function.update p i (a₀ i))) x = 0 := by
      intro d x hx
      have hxe : effPayoffField u a₀ (piZero a₀ x) = 0 :=
        h _ (piZero_mem_openCornerOfCube_of_mem a₀ hx)
      have hmult :
          multilinearExt
            (fun p ↦ u i (Function.update p i d) - u i (Function.update p i (a₀ i))) x =
          payoffField u x i d - payoffField u x i (a₀ i) := by
        rw [multilinearExt_def]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← multilinearExt_def,
          multilinearExt_update_eq_sum_mul_payoffField, (hx i).2, one_mul]
      rw [hmult]
      by_cases hd : d = a₀ i
      · rw [hd, sub_self]
      · have hμ := congrFun (congrFun hxe i) ⟨d, hd⟩
        rw [Pi.zero_apply, Pi.zero_apply,
          effPayoffField_eq_of_piZero u a₀ fun j ↦ (hx j).2] at hμ
        exact hμ
    have hb_diff := sub_eq_zero.mp (multilinearExt_eq_zero_of_interior (hz_diff b) a)
    have ha_diff := sub_eq_zero.mp (multilinearExt_eq_zero_of_interior (hz_diff (a i)) a)
    simp only [Function.update_eq_self] at ha_diff
    linarith

/-- Proposition `prop:non-strategic-iff-vanishing-eff-payfield` (global effective field form). -/
theorem isNonStrategic_iff_effPayoffField_eq_zero [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsNonStrategic u ↔ effPayoffField u a₀ = 0 := by
  constructor
  · intro h
    ext xe i μ
    have heq := multilinearPayoff_sub_eq_of_isStrategicallyEquivalent
      (u := fun _ _ ↦ 0) (u' := u) (fun j a b ↦ by simp [h j a b])
      i (iotaZero a₀ xe) μ.1 (a₀ i)
    simpa [effPayoffField_apply, payoffField_eq_sum, sub_eq_zero] using heq
  · intro h
    exact (isNonStrategic_iff_effPayoffField_eq_zero_on_openCornerOfCube u a₀).mpr fun xe _ ↦
      by rw [h]; rfl

theorem isNonStrategic_iff_effPayoffField_eq_zero_on_cornerOfCube [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsNonStrategic u ↔ ∀ xe ∈ cornerOfCube a₀, effPayoffField u a₀ xe = 0 :=
  ⟨fun h _ _ ↦ by rw [(isNonStrategic_iff_effPayoffField_eq_zero u a₀).mp h]; rfl,
   fun h ↦ (isNonStrategic_iff_effPayoffField_eq_zero_on_openCornerOfCube u a₀).mpr fun xe hxe ↦
     h xe fun i ↦ ⟨fun μ ↦ ((hxe i).1 μ).le, (hxe i).2.le⟩⟩

/-- Proposition `prop:strategical-equivalence`: two finite games are strategically equivalent iff
they have the same effective payoff field. -/
theorem isStrategicallyEquivalent_iff_effPayoffField_eq [∀ i, DecidableEq (A i)]
    (u u' : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsStrategicallyEquivalent u u' ↔ effPayoffField u a₀ = effPayoffField u' a₀ := by
  rw [isStrategicallyEquivalent_iff_sub_isNonStrategic,
    isNonStrategic_iff_effPayoffField_eq_zero _ a₀, effPayoffField_sub, sub_eq_zero, eq_comm]

theorem isStrategicallyEquivalent_iff_effPayoffField_eqOn_openCornerOfCube [∀ i, DecidableEq (A i)]
    (u u' : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsStrategicallyEquivalent u u' ↔
      ∀ xe ∈ openCornerOfCube a₀, effPayoffField u a₀ xe = effPayoffField u' a₀ xe := by
  rw [isStrategicallyEquivalent_iff_sub_isNonStrategic,
    isNonStrategic_iff_effPayoffField_eq_zero_on_openCornerOfCube _ a₀]
  constructor
  · intro h xe hxe
    have h0 := h xe hxe
    rw [effPayoffField_sub] at h0
    ext i μ
    have := congrFun (congrFun h0 i) μ
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  · intro h xe hxe
    rw [effPayoffField_sub]
    ext i μ
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact (congrFun (congrFun (h xe hxe) i) μ).symm

end FiniteGames

end StrategicEquivalence

section PotentialCalculus

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Explicit Fréchet derivative of the multilinear extension `multilinearExt φ`. -/
theorem hasFDerivAt_multilinearExt [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (φ : (∀ j, A j) → ℝ) (x : Weights ι A) :
    HasFDerivAt (multilinearExt φ)
      (∑ i : ι, ∑ b : A i,
        ContinuousLinearMap.smulRight
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) b).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) i))
          (payoffField (fun _ ↦ φ) x i b))
      x := by
  have hfun : multilinearExt φ = fun w : Weights ι A ↦ ∑ a : ∀ j, A j, φ a * ∏ j, w j (a j) :=
    funext fun w ↦ multilinearExt_def φ w
  rw [hfun]
  have hprod : ∀ a : ∀ j, A j,
      HasFDerivAt (fun w : Weights ι A ↦ ∏ j : ι, w j (a j))
        (∑ j : ι, (∏ k ∈ Finset.univ.erase j, x k (a k)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) (a j)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) j)))
        x := fun a ↦ by
    refine HasFDerivAt.finsetProd (𝕜 := ℝ) (u := Finset.univ) (x := x) fun j _ ↦ ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) (a j)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) j)).hasFDerivAt
  have hsum : HasFDerivAt (fun w : Weights ι A ↦ ∑ a : ∀ j, A j, φ a * ∏ j, w j (a j))
      (∑ a : ∀ j, A j, φ a • ∑ j : ι, (∏ k ∈ Finset.univ.erase j, x k (a k)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) (a j)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) j)))
      x :=
    HasFDerivAt.fun_sum fun a _ ↦ (hprod a).const_mul (φ a)
  refine hsum.congr_fderiv ?_
  ext z
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j ↦ a i)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [payoffField_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2]
  ring

theorem fderiv_multilinearExt_apply [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (φ : (∀ j, A j) → ℝ) (x z : Weights ι A) :
    fderiv ℝ (multilinearExt φ) x z =
      ∑ i : ι, ∑ b : A i, payoffField (fun _ ↦ φ) x i b * z i b := by
  rw [(hasFDerivAt_multilinearExt φ x).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply, Function.comp_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- Right-hand directional derivative (`eq:pot-diff`) of `multilinearExt φ`. -/
theorem tendsto_directional_multilinearExt (φ : (∀ j, A j) → ℝ) (x z : Weights ι A) :
    Filter.Tendsto
      (fun t : ℝ ↦ (multilinearExt φ (x + t • z) - multilinearExt φ x) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (multilinearExt φ) x z)) := by
  classical
  have hline : HasDerivAt (fun t : ℝ ↦ multilinearExt φ (x + t • z))
      (fderiv ℝ (multilinearExt φ) x z) 0 := by
    have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
    rw [one_smul] at hpath
    have hpt : x + (0 : ℝ) • z = x := by simp
    have hf' : HasFDerivAt (multilinearExt φ) (fderiv ℝ (multilinearExt φ) x)
        (x + (0 : ℝ) • z) := by
      rw [hpt]
      exact (hasFDerivAt_multilinearExt φ x).differentiableAt.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 hf' hpath
  simpa only [zero_add, zero_smul, add_zero, sub_zero, div_eq_inv_mul, smul_eq_mul] using
    hline.tendsto_slope_zero_right

theorem isExactPotential_iff_differential [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (φ : (∀ j, A j) → ℝ) :
    GameTheory.IsExactPotential u φ ↔
      ∀ x ∈ simplexWeights, ∀ y ∈ simplexWeights,
        ∑ i : ι, ∑ b : A i, payoffField u x i b * (y i b - x i b) =
          fderiv ℝ (multilinearExt φ) x (y - x) := by
  constructor
  · intro hpot x hx y hy
    rw [fderiv_multilinearExt_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (∑ b : A i, payoffField u x i b * (y i b - x i b)) =
      ∑ b : A i, payoffField (fun _ ↦ φ) x i b * (y i b - x i b)
    by_cases hne : Nonempty (A i)
    · let c : A i := Classical.arbitrary (A i)
      have hzero_sum : ∑ b : A i, (y i b - x i b) = 0 := by
        simp only [Finset.sum_sub_distrib, (hy i).2, (hx i).2, sub_self]
      have hsum_c : ∑ b : A i,
          (payoffField u x i c - payoffField (fun _ ↦ φ) x i c) * (y i b - x i b) = 0 := by
        rw [← Finset.mul_sum, hzero_sum, mul_zero]
      have hzero : ∑ b : A i,
          (payoffField u x i b - payoffField (fun _ ↦ φ) x i b) * (y i b - x i b) = 0 := by
        have hcongr : (∑ b : A i,
            (payoffField u x i b - payoffField (fun _ ↦ φ) x i b) * (y i b - x i b)) =
            (∑ b : A i,
              ((payoffField u x i b - payoffField u x i c) -
                (payoffField (fun _ ↦ φ) x i b - payoffField (fun _ ↦ φ) x i c)) *
                (y i b - x i b)) +
              ∑ b : A i,
                (payoffField u x i c - payoffField (fun _ ↦ φ) x i c) * (y i b - x i b) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hcongr, hsum_c, add_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have heq := multilinearPayoff_sub_eq_of_isStrategicallyEquivalent
          (u := fun _ ↦ φ) (u' := u) (fun j a d ↦ hpot a j d) i x b c
        rw [heq, sub_self, zero_mul]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simpa only [← sub_mul] using hzero
    · have _ := not_nonempty_iff.mp hne
      simp
  · intro hdiff a i b
    let x : Weights ι A := fun j ↦ Pi.single (a j) (1 : ℝ)
    let y : Weights ι A := fun j ↦ Pi.single (Function.update a i b j) (1 : ℝ)
    have hx : x ∈ simplexWeights := fun j ↦ ⟨fun c ↦ by
      by_cases hc : c = a j <;> simp [x, hc], by simp [x]⟩
    have hy : y ∈ simplexWeights := fun j ↦ ⟨fun c ↦ by
      by_cases hc : c = Function.update a i b j <;> simp [y, hc], by simp [y]⟩
    have hd := hdiff x hx y hy
    rw [fderiv_multilinearExt_apply] at hd
    have hside (w : ι → (∀ j, A j) → ℝ) :
        ∑ j : ι, ∑ c : A j, payoffField w x j c * (y j c - x j c) =
          w i (Function.update a i b) - w i a := by
      rw [Finset.sum_eq_single i]
      · simp only [y, x, Function.update_self]
        have hsum_split :
            (∑ c : A i, payoffField w x i c *
              ((Pi.single b (1 : ℝ) : A i → ℝ) c - (Pi.single (a i) (1 : ℝ) : A i → ℝ) c)) =
              payoffField w x i b - payoffField w x i (a i) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hs (d : A i) :
              ∑ c : A i, payoffField w x i c * (Pi.single d (1 : ℝ) : A i → ℝ) c =
                payoffField w x i d := by
            rw [Finset.sum_eq_single d]
            · simp
            · intro c _ hcd; simp [Pi.single_eq_of_ne hcd]
            · intro hmem; exact (hmem (Finset.mem_univ d)).elim
          rw [hs b, hs (a i)]
        rw [hsum_split, payoffField_pure]
        have h2 : payoffField w x i (a i) = w i a := by
          have hp := payoffField_pure w a i (a i)
          rwa [Function.update_eq_self] at hp
        rw [h2]
      · intro j _ hji
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp [y, x, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    change (∑ j : ι, ∑ c : A j, payoffField u x j c * (y j c - x j c)) =
      ∑ j : ι, ∑ c : A j, payoffField (fun _ ↦ φ) x j c * (y j c - x j c) at hd
    rw [hside u, hside (fun _ ↦ φ)] at hd
    exact hd

end PotentialCalculus

section GameClasses

theorem isExactPotential_iff_of_isStrategicallyEquivalent {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} {u u' : ι → (∀ j, A j) → ℝ} (h : IsStrategicallyEquivalent u u')
    (φ : (∀ j, A j) → ℝ) :
    GameTheory.IsExactPotential u φ ↔ GameTheory.IsExactPotential u' φ := by
  simp only [GameTheory.isExactPotential_iff]
  refine forall_congr' fun a ↦ forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  rw [h i a b]

/-- Harmonic residual (`App-Incompressible.tex` function $F(\alpha)$). -/
def harmonicResidual {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (a : ∀ j, A j) : ℝ :=
  ∑ i : ι, ((∑ b : A i, u i (Function.update a i b)) - (Fintype.card (A i) : ℝ) * u i a)

/-- Harmonic finite normal-form games (`eq:harm`). -/
def IsHarmonicGame {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ a : ∀ j, A j, ∑ i : ι, ∑ b : A i, (u i (Function.update a i b) - u i a) = 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

theorem isHarmonicGame_iff (u : ι → (∀ j, A j) → ℝ) :
    IsHarmonicGame u ↔
      ∀ a : ∀ j, A j, ∑ i : ι, ∑ b : A i, (u i (Function.update a i b) - u i a) = 0 :=
  Iff.rfl

theorem isHarmonicGame_iff_harmonicResidual_eq_zero (u : ι → (∀ j, A j) → ℝ) :
    IsHarmonicGame u ↔ ∀ a, harmonicResidual u a = 0 := by
  refine forall_congr' fun a ↦ ?_
  simp only [harmonicResidual, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

theorem isHarmonicGame_iff_of_isStrategicallyEquivalent {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsStrategicallyEquivalent u u') :
    IsHarmonicGame u ↔ IsHarmonicGame u' := by
  refine forall_congr' fun a ↦ ?_
  have heq : (∑ i : ι, ∑ b : A i, (u' i (Function.update a i b) - u' i a)) =
      ∑ i : ι, ∑ b : A i, (u i (Function.update a i b) - u i a) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ h i a b
  rw [heq]

theorem IsHarmonicGame.zero : IsHarmonicGame (fun (_ : ι) (_ : ∀ j, A j) ↦ (0 : ℝ)) := by
  intro a; simp

theorem IsHarmonicGame.add {u₁ u₂ : ι → (∀ j, A j) → ℝ}
    (h₁ : IsHarmonicGame u₁) (h₂ : IsHarmonicGame u₂) :
    IsHarmonicGame (fun i a ↦ u₁ i a + u₂ i a) := by
  intro a
  have h1 := h₁ a
  have h2 := h₂ a
  have heq : (∑ i : ι, ∑ b : A i, ((u₁ i (Function.update a i b) + u₂ i (Function.update a i b)) -
        (u₁ i a + u₂ i a))) =
      (∑ i : ι, ∑ b : A i, (u₁ i (Function.update a i b) - u₁ i a)) +
        ∑ i : ι, ∑ b : A i, (u₂ i (Function.update a i b) - u₂ i a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heq, h1, h2, add_zero]

theorem IsHarmonicGame.smul (c : ℝ) {u : ι → (∀ j, A j) → ℝ} (h : IsHarmonicGame u) :
    IsHarmonicGame (fun i a ↦ c * u i a) := by
  intro a
  have heq : (∑ i : ι, ∑ b : A i, (c * u i (Function.update a i b) - c * u i a)) =
      c * ∑ i : ι, ∑ b : A i, (u i (Function.update a i b) - u i a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heq, h a, mul_zero]

theorem IsHarmonicGame.neg {u : ι → (∀ j, A j) → ℝ} (h : IsHarmonicGame u) :
    IsHarmonicGame (fun i a ↦ -u i a) := by
  simpa using h.smul (-1)

theorem IsHarmonicGame.sub {u₁ u₂ : ι → (∀ j, A j) → ℝ}
    (h₁ : IsHarmonicGame u₁) (h₂ : IsHarmonicGame u₂) :
    IsHarmonicGame (fun i a ↦ u₁ i a - u₂ i a) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Normalized payoffs (`CMOP11` gauge fixing non-strategic shifts):
$\sum_{b} u_i(b; a_{-i}) = 0$. -/
def IsNormalizedGame (u : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ i (a : ∀ j, A j), ∑ b : A i, u i (Function.update a i b) = 0

omit [Fintype ι] in
theorem isNormalizedGame_iff (u : ι → (∀ j, A j) → ℝ) :
    IsNormalizedGame u ↔ ∀ i (a : ∀ j, A j), ∑ b : A i, u i (Function.update a i b) = 0 :=
  Iff.rfl

/-- Zero-sum normal-form games: $\sum_i u_i(a) = 0$ at every pure profile $a$. -/
def IsZeroSumGame (u : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ a : ∀ j, A j, ∑ i : ι, u i a = 0

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
theorem isZeroSumGame_iff (u : ι → (∀ j, A j) → ℝ) :
    IsZeroSumGame u ↔ ∀ a : ∀ j, A j, ∑ i : ι, u i a = 0 :=
  Iff.rfl

/-- Strict pure-strategy Nash equilibrium: every unilateral deviation strictly lowers payoff. -/
def IsStrictPureNashEquilibrium (u : ι → (∀ j, A j) → ℝ) (a : ∀ j, A j) : Prop :=
  ∀ i (b : A i), b ≠ a i → u i (Function.update a i b) < u i a

omit [Fintype ι] [∀ i, Fintype (A i)] in
theorem isStrictPureNashEquilibrium_iff (u : ι → (∀ j, A j) → ℝ) (a : ∀ j, A j) :
    IsStrictPureNashEquilibrium u a ↔
      ∀ i (b : A i), b ≠ a i → u i (Function.update a i b) < u i a :=
  Iff.rfl

omit [Fintype ι] [∀ i, Fintype (A i)] in
theorem IsStrictPureNashEquilibrium.isNashEquilibrium {u : ι → (∀ j, A j) → ℝ}
    {a : ∀ j, A j} (h : IsStrictPureNashEquilibrium u a) :
    GameTheory.IsNashEquilibrium u a := by
  rw [GameTheory.isNashEquilibrium_iff]
  intro i b
  by_cases hba : b = a i
  · subst hba; simp
  · exact (h i b hba).le

end GameClasses

end Papers.arxiv_2405_07224
