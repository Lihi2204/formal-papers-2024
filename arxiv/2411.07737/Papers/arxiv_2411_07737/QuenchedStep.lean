module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Zhiyanov, A. V. Shklyaev, "On
   Asymptotic Behavior of Extinction Moment of Critical Bisexual Branching Process in Random
   Environment", arXiv:2411.07737, https://arxiv.org/abs/2411.07737. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2411_07737.Auxiliary
public import Papers.arxiv_2411_07737.Model

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Quenched Environment Helpers and Single-Step Moment Bounds

Formalizes quenched environment and offspring shift operators, generation-wise product
disintegration under `offspringProductMeasure κ e`, single-step residual moment bounds for
Lemma 4 (`lemma:step-bound`), and single-step superadditive expectation bounds for Lemma 5
(`lemma:bbpre-expectation`) from `arXiv:2411.07737v1`.

Main declarations:
- `rwWalkEnv`, `bbpreResidualEnv`, `shiftEnv`, `shiftOffspring`, `bbpreEnv_add`,
  `bbpreEnv_mono_init`, `offspringProductMeasure_map_shift`, `indepFun_bbpreEnv_eval`,
  `lintegral_bbpreEnv_comp_eval`
- `stepBoundConst`, `integrable_mating_sub_rpow`, `integral_mating_sub_rpow_le`,
  `lintegral_bbpreResidualEnv_rpow_le`
- `integrable_mating_sum`, `integral_mating_sum_le`, `lintegral_bbpreEnv_succ_le`,
  `integrable_bbpreEnv`

Source correspondence (`arXiv:2411.07737v1`):
- `lemma:step-bound`: `stepBoundConst`, `integral_mating_sub_rpow_le`,
  `lintegral_bbpreResidualEnv_rpow_le`
- `lemma:bbpre-expectation`: `integral_mating_sum_le`, `lintegral_bbpreEnv_succ_le`,
  `integrable_bbpreEnv`

Source discrepancies:
- In `lemma:step-bound` (`arXiv:2411.07737v1`), `integral_mating_sub_rpow_le` requires
  `1 / 2 ≤ α` (so `1 < α⁻¹ ≤ 2` for Marcinkiewicz–Zygmund) and carries `exp (2 * zetaFn ...)`
  rather than `exp (zetaFn ...)`, since `ρ^(1+δ) * ω²` and `λ^(1+δ) * ω³` are quadratic in
  `ω¹ + ω² + ω³`.
- `lemma:bbpre-expectation` (`integral_mating_sum_le`) holds for any `0 < α < 1` and `1 < β`
  without requiring `α⁻¹ < β`, by applying Marcinkiewicz–Zygmund at `p = (1 + min 2 β) / 2`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace Papers.arxiv_2411_07737

/-! ### Canonical Environment Helpers and Generation Independence -/

/-- Quenched random walk `S_n(e) = ∑_{i=0}^{n-1} xiFn g κ (e i)` evaluated on a fixed
environment sequence `e : ℕ → ℝ`. -/
def rwWalkEnv (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, xiFn g κ (e i)

/-- Unfolding equality for `rwWalkEnv`. -/
theorem rwWalkEnv_def (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) :
    rwWalkEnv g κ e = fun n ↦ ∑ i ∈ range n, xiFn g κ (e i) := by rfl

/-- Applied unfolding equality for `rwWalkEnv`. -/
theorem rwWalkEnv_apply (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) (n : ℕ) :
    rwWalkEnv g κ e n = ∑ i ∈ range n, xiFn g κ (e i) := by rfl

/-- Initial value `rwWalkEnv g κ e 0 = 0`. -/
@[simp]
theorem rwWalkEnv_zero (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) :
    rwWalkEnv g κ e 0 = 0 := by
  simp [rwWalkEnv_apply]

/-- Recurrence `S_{n + 1}(e) = S_n(e) + xiFn g κ (e n)` for `rwWalkEnv`. -/
theorem rwWalkEnv_succ (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) (n : ℕ) :
    rwWalkEnv g κ e (n + 1) = rwWalkEnv g κ e n + xiFn g κ (e n) := by
  simp [rwWalkEnv_apply, sum_range_succ]

/-- `rwWalk (xi g κ η) n ω` agrees pointwise with `rwWalkEnv g κ (envSeq η ω) n`. -/
theorem rwWalk_eq_rwWalkEnv {Ω : Type*} (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rwWalk (xi g κ η) n ω = rwWalkEnv g κ (envSeq η ω) n := by
  simp [rwWalk_def, rwWalkEnv_apply]

/-- Measurability of `e ↦ rwWalkEnv g κ e n` under `HasLipApproxMating` and `hL`. -/
theorem HasLipApproxMating.measurable_rwWalkEnv {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hL : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) (κ : Kernel ℝ (ℕ × ℕ)) (n : ℕ) :
    Measurable (fun e : ℕ → ℝ ↦ rwWalkEnv g κ e n) := by
  simp_rw [rwWalkEnv_apply]
  exact Finset.measurable_sum _ fun i _ ↦
    (hg.measurable_xiFn hL κ).comp (measurable_pi_apply i)

/-- Quenched step residual `R_{n+1} = N_{n+1} - N_n exp(ξ_n)` on `(e, o)`. -/
def bbpreResidualEnv (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (e : ℕ → ℝ) (N n : ℕ) (o : ℕ → ℕ → ℕ × ℕ) : ℝ :=
  (bbpreEnv L e N (n + 1) o : ℝ) - (bbpreEnv L e N n o : ℝ) * Real.exp (xiFn g κ (e n))

/-- Unfolding equality for `bbpreResidualEnv`. -/
theorem bbpreResidualEnv_def (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (e : ℕ → ℝ) (N n : ℕ) :
    bbpreResidualEnv L g κ e N n = fun o ↦
      (bbpreEnv L e N (n + 1) o : ℝ) -
        (bbpreEnv L e N n o : ℝ) * Real.exp (xiFn g κ (e n)) := by rfl

/-- Applied unfolding equality for `bbpreResidualEnv`. -/
theorem bbpreResidualEnv_apply (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (e : ℕ → ℝ) (N n : ℕ) (o : ℕ → ℕ → ℕ × ℕ) :
    bbpreResidualEnv L g κ e N n o =
      (bbpreEnv L e N (n + 1) o : ℝ) -
        (bbpreEnv L e N n o : ℝ) * Real.exp (xiFn g κ (e n)) := by rfl

/-- `bbpreResidual` agrees pointwise with `bbpreResidualEnv`. -/
theorem bbpreResidual_eq_bbpreResidualEnv {Ω : Type*} (L : ℕ → ℕ → ℝ → ℕ)
    (F M : ℕ → ℕ → Ω → ℕ) (η : ℕ → Ω → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ))
    (N n : ℕ) (ω : Ω) :
    bbpreResidual L F M η g κ N n ω =
      bbpreResidualEnv L g κ (envSeq η ω) N n (offspringArray F M ω) := by
  rw [bbpreResidual_apply, bbpreResidualEnv_apply, bbpre_eq_bbpreEnv, bbpre_eq_bbpreEnv,
    xi_apply, envSeq_apply]

/-- Time-shifted environment sequence `j ↦ e (t + j)`. -/
def shiftEnv (t : ℕ) (e : ℕ → ℝ) : ℕ → ℝ := fun j ↦ e (t + j)

/-- Unfolding equality for `shiftEnv`. -/
theorem shiftEnv_def (t : ℕ) (e : ℕ → ℝ) : shiftEnv t e = fun j ↦ e (t + j) := by rfl

/-- Evaluation of `shiftEnv` at coordinate `j`. -/
@[simp]
theorem shiftEnv_apply (t : ℕ) (e : ℕ → ℝ) (j : ℕ) : shiftEnv t e j = e (t + j) := by rfl

/-- Increment decomposition `S_{t + i}(e) = S_t(e) + S_i(shiftEnv t e)`. -/
theorem rwWalkEnv_add (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) (t i : ℕ) :
    rwWalkEnv g κ e (t + i) = rwWalkEnv g κ e t + rwWalkEnv g κ (shiftEnv t e) i := by
  simp only [rwWalkEnv_apply, sum_range_add, shiftEnv_apply]

/-- Shifted walk identity `S_i(shiftEnv t e) = S_{t + i}(e) - S_t(e)`. -/
theorem rwWalkEnv_shiftEnv (g : ℝ → ℝ → ℝ → ℝ) (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) (t i : ℕ) :
    rwWalkEnv g κ (shiftEnv t e) i = rwWalkEnv g κ e (t + i) - rwWalkEnv g κ e t := by
  linarith [rwWalkEnv_add g κ e t i]

/-- Time-shifted offspring array `j l ↦ o (t + j) l`. -/
def shiftOffspring (t : ℕ) (o : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ := fun j l ↦ o (t + j) l

/-- Unfolding equality for `shiftOffspring`. -/
theorem shiftOffspring_def (t : ℕ) (o : ℕ → ℕ → ℕ × ℕ) :
    shiftOffspring t o = fun j l ↦ o (t + j) l := by rfl

/-- Evaluation of `shiftOffspring` at `(j, l)`. -/
@[simp]
theorem shiftOffspring_apply (t : ℕ) (o : ℕ → ℕ → ℕ × ℕ) (j l : ℕ) :
    shiftOffspring t o j l = o (t + j) l := by rfl

/-- Measurability of `shiftOffspring t`. -/
theorem measurable_shiftOffspring (t : ℕ) : Measurable (shiftOffspring t) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (t + j)

/-- Markov shift property of `bbpreEnv`: running `t + i` steps from `N` equals running `i`
steps on the shifted environment and offspring array starting from `bbpreEnv L e N t o`. -/
theorem bbpreEnv_add (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N t i : ℕ) (o : ℕ → ℕ → ℕ × ℕ) :
    bbpreEnv L e N (t + i) o =
      bbpreEnv L (shiftEnv t e) (bbpreEnv L e N t o) i (shiftOffspring t o) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, bbpreEnv_succ, bbpreEnv_succ, ih, shiftEnv_apply]
    simp_rw [shiftOffspring_apply]

/-- Monotonicity of `bbpreEnv` in the initial population size `N` under superadditivity C1. -/
theorem bbpreEnv_mono_init {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L) (e : ℕ → ℝ)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (n : ℕ) (o : ℕ → ℕ → ℕ × ℕ) :
    bbpreEnv L e N₁ n o ≤ bbpreEnv L e N₂ n o := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
    rw [bbpreEnv_succ, bbpreEnv_succ]
    exact mono_of_isSuperadditiveMating hL
      (sum_le_sum_of_subset (range_mono ih)) (sum_le_sum_of_subset (range_mono ih))

/-- `0` is absorbing for `bbpreEnv` whenever `L 0 0 z = 0` for all `z`. -/
theorem bbpreEnv_eq_zero_of_le {L : ℕ → ℕ → ℝ → ℕ} (hL0 : ∀ z : ℝ, L 0 0 z = 0)
    (e : ℕ → ℝ) {N m n : ℕ} {o : ℕ → ℕ → ℕ × ℕ} (hmn : m ≤ n)
    (hm : bbpreEnv L e N m o = 0) : bbpreEnv L e N n o = 0 := by
  rw [bbpreEnv_def] at hm ⊢
  exact bbpre_eq_zero_of_le hL0 hmn hm

/-- Pushforward of `offspringProductMeasure κ e` under `shiftOffspring t` equals
`offspringProductMeasure κ (shiftEnv t e)`. -/
theorem offspringProductMeasure_map_shift (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ]
    (e : ℕ → ℝ) (t : ℕ) :
    (offspringProductMeasure κ e).map (shiftOffspring t) =
      offspringProductMeasure κ (shiftEnv t e) := by
  have hshift : shiftOffspring t = fun o j ↦ o (t + j) := funext fun _ ↦ rfl
  rw [offspringProductMeasure_apply, offspringProductMeasure_apply, hshift]
  simp_rw [shiftEnv_apply]
  exact Measure.map_infinitePi_infinitePi_of_inj (add_right_injective t)

/-- Marginal distribution of generation `n` under `offspringProductMeasure κ e`. -/
theorem offspringProductMeasure_map_eval (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ]
    (e : ℕ → ℝ) (n : ℕ) :
    (offspringProductMeasure κ e).map (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n) =
      Measure.infinitePi fun _ : ℕ ↦ κ (e n) := by
  rw [offspringProductMeasure_apply]
  exact Measure.infinitePi_map_eval (fun i ↦ Measure.infinitePi fun _ : ℕ ↦ κ (e i)) n

/-- `bbpreEnv L e N n` is measurable with respect to the σ-algebra generated by generations
`< n`. -/
theorem bbpreEnv_measurable_domRestrict (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N n : ℕ) :
    Measurable[MeasurableSpace.comap (Set.Iio n).domRestrict inferInstance]
      (bbpreEnv L e N n) := by
  induction n with
  | zero =>
    rw [show bbpreEnv L e N 0 = fun _ ↦ N from funext (bbpreEnv_zero L e N)]
    exact measurable_const
  | succ n ih =>
    let m : MeasurableSpace (ℕ → ℕ → ℕ × ℕ) :=
      MeasurableSpace.comap (Set.Iio (n + 1)).domRestrict inferInstance
    have hdom : Measurable[m] ((Set.Iio (n + 1)).domRestrict : (ℕ → ℕ → ℕ × ℕ) → _) :=
      comap_measurable _
    have hle : MeasurableSpace.comap (Set.Iio n).domRestrict inferInstance ≤ m := by
      have hres : (Set.Iio n).domRestrict =
          fun (o : ℕ → ℕ → ℕ × ℕ) (i : ↥(Set.Iio n)) ↦
            (Set.Iio (n + 1)).domRestrict o ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
        funext fun _ ↦ funext fun _ ↦ rfl
      have hm_res : Measurable[m] ((Set.Iio n).domRestrict : (ℕ → ℕ → ℕ × ℕ) → _) := by
        rw [hres]
        exact measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ↥(Set.Iio (n + 1)))).comp hdom
      exact hm_res.comap_le
    have hprev : Measurable[m] (bbpreEnv L e N n) := ih.mono hle le_rfl
    have hgen : Measurable[m] (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n) := by
      have heq : (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n) =
          (fun r : ↥(Set.Iio (n + 1)) → (ℕ → ℕ × ℕ) ↦ r ⟨n, Nat.lt_succ_self n⟩) ∘
            (Set.Iio (n + 1)).domRestrict := rfl
      rw [heq]
      exact (measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : ↥(Set.Iio (n + 1)))).comp hdom
    have hcoord1 : ∀ j : ℕ, Measurable[m] (fun o : ℕ → ℕ → ℕ × ℕ ↦ (o n j).1) := fun j ↦
      (measurable_of_countable _).comp ((measurable_pi_apply j).comp hgen)
    have hcoord2 : ∀ j : ℕ, Measurable[m] (fun o : ℕ → ℕ → ℕ × ℕ ↦ (o n j).2) := fun j ↦
      (measurable_of_countable _).comp ((measurable_pi_apply j).comp hgen)
    intro s hs
    have hpre : bbpreEnv L e N (n + 1) ⁻¹' s =
        ⋃ k : ℕ, {o | bbpreEnv L e N n o = k} ∩
          ((fun o : ℕ → ℕ → ℕ × ℕ ↦
              (∑ j ∈ range k, (o n j).1, ∑ j ∈ range k, (o n j).2)) ⁻¹'
            ((fun p : ℕ × ℕ ↦ L p.1 p.2 (e n)) ⁻¹' s)) := by
      ext o
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        bbpreEnv_succ]
      exact ⟨fun ho ↦ ⟨_, rfl, ho⟩, fun ⟨_, hk, ho⟩ ↦ by simpa [hk] using ho⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ (hprev (MeasurableSet.singleton k)).inter ?_
    have hpair : Measurable[m] (fun o : ℕ → ℕ → ℕ × ℕ ↦
        (∑ j ∈ range k, (o n j).1, ∑ j ∈ range k, (o n j).2)) :=
      (Finset.measurable_sum _ fun j _ ↦ hcoord1 j).prodMk
        (Finset.measurable_sum _ fun j _ ↦ hcoord2 j)
    exact hpair ((measurable_of_countable (fun p : ℕ × ℕ ↦ L p.1 p.2 (e n))) hs)

/-- Ambient measurability of `bbpreEnv L e N n` for a fixed environment sequence `e`. -/
theorem bbpreEnv_measurable' (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N n : ℕ) :
    Measurable (bbpreEnv L e N n) :=
  (bbpreEnv_measurable_domRestrict L e N n).mono
    (Set.measurable_restrict (Set.Iio n)).comap_le le_rfl

/-- Independence of generation-`n` population size `bbpreEnv L e N n` and generation-`n`
offspring array `o ↦ o n` under `offspringProductMeasure κ e`. -/
theorem indepFun_bbpreEnv_eval (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ]
    (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N n : ℕ) :
    IndepFun (bbpreEnv L e N n) (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n)
      (offspringProductMeasure κ e) := by
  rw [offspringProductMeasure_apply]
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun i : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ κ (e i))
    (S := Set.Iio n) (T := {n}) (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
  have hU : MeasurableSpace.comap (bbpreEnv L e N n) inferInstance ≤
      MeasurableSpace.comap (Set.Iio n).domRestrict inferInstance :=
    (bbpreEnv_measurable_domRestrict L e N n).comap_le
  have hV : MeasurableSpace.comap (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n) inferInstance ≤
      MeasurableSpace.comap ({n} : Set ℕ).domRestrict inferInstance := by
    have heq : (fun o : ℕ → ℕ → ℕ × ℕ ↦ o n) =
        (fun r : ↥({n} : Set ℕ) → (ℕ → ℕ × ℕ) ↦ r ⟨n, Set.mem_singleton n⟩) ∘
          ({n} : Set ℕ).domRestrict := rfl
    rw [heq]
    exact ((measurable_pi_apply (⟨n, Set.mem_singleton n⟩ : ↥({n} : Set ℕ))).comp
      (comap_measurable (({n} : Set ℕ).domRestrict : (ℕ → ℕ → ℕ × ℕ) → _))).comap_le
  exact ProbabilityTheory.indep_of_indep_of_le hind hU hV

/-- Disintegration of `∫⁻ o, Φ (bbpreEnv L e N n o) (o n) ∂(offspringProductMeasure κ e)`
over the generation-`n` population size `m : ℕ`. -/
theorem lintegral_bbpreEnv_comp_eval (κ : Kernel ℝ (ℕ × ℕ)) [IsMarkovKernel κ]
    (L : ℕ → ℕ → ℝ → ℕ) (e : ℕ → ℝ) (N n : ℕ)
    {Φ : ℕ → (ℕ → ℕ × ℕ) → ℝ≥0∞} (hΦ : ∀ m : ℕ, Measurable (Φ m)) :
    ∫⁻ o, Φ (bbpreEnv L e N n o) (o n) ∂(offspringProductMeasure κ e) =
      ∑' m : ℕ, offspringProductMeasure κ e {o | bbpreEnv L e N n o = m} *
        ∫⁻ g_o, Φ m g_o ∂(Measure.infinitePi fun _ : ℕ ↦ κ (e n)) := by
  have hΦu : Measurable (Function.uncurry Φ) := by
    intro s hs
    have hpre : Function.uncurry Φ ⁻¹' s = ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ (Φ m ⁻¹' s) := by
      ext ⟨m, g_o⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦ (MeasurableSet.singleton m).prod (hΦ m hs)
  let X : (ℕ → ℕ → ℕ × ℕ) → ℕ := bbpreEnv L e N n
  let Y : (ℕ → ℕ → ℕ × ℕ) → (ℕ → ℕ × ℕ) := fun o ↦ o n
  let P_e := offspringProductMeasure κ e
  have hX : Measurable X := bbpreEnv_measurable' L e N n
  have hY : Measurable Y := measurable_pi_apply n
  have hprod : P_e.map (fun o ↦ (X o, Y o)) = (P_e.map X).prod (P_e.map Y) :=
    (indepFun_bbpreEnv_eval κ L e N n).map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  calc
    ∫⁻ o, Φ (X o) (Y o) ∂P_e
      = ∫⁻ p, Function.uncurry Φ p ∂(P_e.map (fun o ↦ (X o, Y o))) :=
          (lintegral_map hΦu (hX.prodMk hY)).symm
    _ = ∫⁻ p, Function.uncurry Φ p ∂((P_e.map X).prod (P_e.map Y)) := by rw [hprod]
    _ = ∫⁻ m, ∫⁻ g_o, Φ m g_o ∂(P_e.map Y) ∂(P_e.map X) := lintegral_prod _ hΦu.aemeasurable
    _ = ∑' m : ℕ, (∫⁻ g_o, Φ m g_o ∂(P_e.map Y)) * (P_e.map X) {m} := lintegral_countable' _
    _ = ∑' m : ℕ, P_e {o | X o = m} *
          ∫⁻ g_o, Φ m g_o ∂(Measure.infinitePi fun _ : ℕ ↦ κ (e n)) := by
          refine tsum_congr fun m ↦ ?_
          rw [mul_comm, Measure.map_apply hX (MeasurableSet.singleton m),
            offspringProductMeasure_map_eval]
          rfl

/-! ### Private Single-Generation Moment and Marcinkiewicz–Zygmund Helpers -/

private theorem lintegral_natCast_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℕ} (hX : Measurable X) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂μ = ∑' m : ℕ, μ {ω | X ω = m} * (m : ℝ≥0∞) := by
  have h1 : ∫⁻ ω, (X ω : ℝ≥0∞) ∂μ = ∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(μ.map X) :=
    (lintegral_map measurable_from_top hX).symm
  rw [h1, lintegral_countable']
  refine tsum_congr fun m ↦ ?_
  rw [mul_comm, Measure.map_apply hX (MeasurableSet.singleton m)]
  rfl

private theorem integrable_rpow_coord {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    (coord : ℕ × ℕ → ℝ) (hnn : ∀ p, 0 ≤ coord p)
    (h_int : Integrable (fun p ↦ coord p ^ r) (κ z)) :
    Integrable (fun p ↦ coord p ^ q) (κ z) := by
  refine ((integrable_const (1 : ℝ)).add h_int).mono'
    (measurable_of_countable (fun p ↦ coord p ^ q)).stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn p) q)]
  rcases le_total (coord p) 1 with h1 | h1
  · exact (Real.rpow_le_one (hnn p) h1 hq).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hnn p) r))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hqr).trans (le_add_of_nonneg_left zero_le_one)

private theorem integrable_coord_of_rpow {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z r : ℝ} (hr : 1 ≤ r) (coord : ℕ × ℕ → ℝ) (hnn : ∀ p, 0 ≤ coord p)
    (h_int : Integrable (fun p ↦ coord p ^ r) (κ z)) :
    Integrable coord (κ z) := by
  simpa only [Real.rpow_one] using integrable_rpow_coord zero_le_one hr coord hnn h_int

private theorem integrable_abs_sub_coord {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z c q r : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r)
    (coord : ℕ × ℕ → ℝ) (hnn : ∀ p, 0 ≤ coord p)
    (h_int : Integrable (fun p ↦ coord p ^ r) (κ z)) :
    Integrable (fun p ↦ |coord p - c| ^ q) (κ z) := by
  have hq_int := integrable_rpow_coord (zero_le_one.trans hq) hqr coord hnn h_int
  refine ((hq_int.add (integrable_const (|c| ^ q))).const_mul ((2 : ℝ) ^ (q - 1))).mono'
    (measurable_of_countable (fun p ↦ |coord p - c| ^ q)).stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    |coord p - c| ^ q ≤ (|coord p| + |c|) ^ q := by gcongr; exact abs_sub _ _
    _ = (coord p + |c|) ^ q := by rw [abs_of_nonneg (hnn p)]
    _ ≤ (2 : ℝ) ^ (q - 1) * (coord p ^ q + |c| ^ q) := sum_two_rpow_le hq (hnn p) (abs_nonneg c)

private theorem integrable_eval_fn {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z : ℝ} (f : ℕ × ℕ → ℝ) (hf : Integrable f (κ z)) (j : ℕ) :
    Integrable (fun g_o : ℕ → ℕ × ℕ ↦ f (g_o j)) (Measure.infinitePi fun _ : ℕ ↦ κ z) := by
  have hm : Measurable (fun g_o : ℕ → ℕ × ℕ ↦ g_o j) := measurable_pi_apply j
  have hae : AEStronglyMeasurable f
      ((Measure.infinitePi fun _ : ℕ ↦ κ z).map (fun g_o ↦ g_o j)) :=
    (measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable
  refine (integrable_map_measure hae hm.aemeasurable).mp ?_
  rwa [Measure.infinitePi_map_eval]

private theorem integral_eval_fn {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    (z : ℝ) (f : ℕ × ℕ → ℝ) (j : ℕ) :
    ∫ g_o : ℕ → ℕ × ℕ, f (g_o j) ∂(Measure.infinitePi fun _ : ℕ ↦ κ z) =
      ∫ p : ℕ × ℕ, f p ∂(κ z) := by
  rw [← integral_map (measurable_pi_apply j).aemeasurable
      (measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable,
    Measure.infinitePi_map_eval]

private theorem integrable_sum_coord {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z : ℝ} (coord : ℕ × ℕ → ℝ) (hf : Integrable coord (κ z)) (m : ℕ) :
    Integrable (fun g_o : ℕ → ℕ × ℕ ↦ ∑ j ∈ range m, coord (g_o j))
      (Measure.infinitePi fun _ : ℕ ↦ κ z) :=
  integrable_finsetSum _ fun j _ ↦ integrable_eval_fn coord hf j

private theorem integral_sum_coord {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z : ℝ} (coord : ℕ × ℕ → ℝ) (hf : Integrable coord (κ z)) (m : ℕ) :
    ∫ g_o : ℕ → ℕ × ℕ, (∑ j ∈ range m, coord (g_o j)) ∂(Measure.infinitePi fun _ : ℕ ↦ κ z) =
      (m : ℝ) * ∫ p : ℕ × ℕ, coord p ∂(κ z) := by
  rw [integral_finsetSum _ fun j _ ↦ integrable_eval_fn coord hf j]
  simp [integral_eval_fn]

private theorem integrable_abs_sum_centered {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z q : ℝ} (hq : 1 ≤ q) (coord : ℕ × ℕ → ℝ) (c : ℝ)
    (hc : Integrable (fun p ↦ |coord p - c| ^ q) (κ z)) (m : ℕ) :
    Integrable (fun g_o : ℕ → ℕ × ℕ ↦ |∑ j ∈ range m, (coord (g_o j) - c)| ^ q)
      (Measure.infinitePi fun _ : ℕ ↦ κ z) :=
  integrable_abs_sum_rpow hq
    (fun j _ ↦ ((measurable_of_countable (fun p : ℕ × ℕ ↦ coord p - c)).comp
      (measurable_pi_apply j)).aemeasurable)
    fun j _ ↦ integrable_eval_fn (fun p ↦ |coord p - c| ^ q) hc j

private theorem integral_abs_sum_centered_rpow_le {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (coord : ℕ × ℕ → ℝ)
    (hf : Integrable coord (κ z))
    (hc : Integrable (fun p ↦ |coord p - ∫ p', coord p' ∂(κ z)| ^ q) (κ z)) (m : ℕ) :
    ∫ g_o : ℕ → ℕ × ℕ,
        |∑ j ∈ range m, (coord (g_o j) - ∫ p', coord p' ∂(κ z))| ^ q
        ∂(Measure.infinitePi fun _ : ℕ ↦ κ z) ≤
      (2 : ℝ) ^ (2 - q) * (m : ℝ) *
        ∫ p : ℕ × ℕ, |coord p - ∫ p', coord p' ∂(κ z)| ^ q ∂(κ z) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ κ z
  let μ_c := ∫ p', coord p' ∂(κ z)
  let X : ℕ → (ℕ → ℕ × ℕ) → ℝ := fun j g_o ↦ coord (g_o j) - μ_c
  have hi : iIndepFun X Q :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ κ z)).comp
      (fun _ p ↦ coord p - μ_c) fun _ ↦ measurable_of_countable _
  have hm_j : ∀ j ∈ range m, AEMeasurable (X j) Q := fun j _ ↦
    ((measurable_of_countable (fun p : ℕ × ℕ ↦ coord p - μ_c)).comp
      (measurable_pi_apply j)).aemeasurable
  have hint_j : ∀ j ∈ range m, Integrable (fun g_o ↦ |X j g_o| ^ q) Q := fun j _ ↦
    integrable_eval_fn (fun p ↦ |coord p - μ_c| ^ q) hc j
  have hmean_j : ∀ j ∈ range m, ∫ g_o, X j g_o ∂Q = 0 := fun j _ ↦ by
    change ∫ g_o, coord (g_o j) - μ_c ∂Q = 0
    rw [integral_eval_fn z (fun p ↦ coord p - μ_c) j,
      integral_sub hf (integrable_const μ_c), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  refine (integral_abs_sum_rpow_le_of_indep hi hq1 hq2 hm_j hint_j hmean_j).trans_eq ?_
  have heq_j : ∀ j : ℕ, ∫ g_o, |X j g_o| ^ q ∂Q = ∫ p, |coord p - μ_c| ^ q ∂(κ z) := fun j ↦
    integral_eval_fn z (fun p ↦ |coord p - μ_c| ^ q) j
  simp only [heq_j, sum_const, card_range, nsmul_eq_mul, μ_c]
  ring

private theorem integral_abs_sum_centered_le {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    {z q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (coord : ℕ × ℕ → ℝ)
    (hf : Integrable coord (κ z))
    (hc : Integrable (fun p ↦ |coord p - ∫ p', coord p' ∂(κ z)| ^ q) (κ z)) (m : ℕ) :
    ∫ g_o : ℕ → ℕ × ℕ,
        |(∑ j ∈ range m, coord (g_o j)) - (m : ℝ) * ∫ p', coord p' ∂(κ z)|
        ∂(Measure.infinitePi fun _ : ℕ ↦ κ z) ≤
      ((2 : ℝ) ^ (2 - q) * ∫ p, |coord p - ∫ p', coord p' ∂(κ z)| ^ q ∂(κ z)) ^ q⁻¹ *
        (m : ℝ) ^ q⁻¹ := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ κ z
  let μ_c := ∫ p', coord p' ∂(κ z)
  have hsum_eq : (fun g_o : ℕ → ℕ × ℕ ↦ |(∑ j ∈ range m, coord (g_o j)) - (m : ℝ) * μ_c|) =
      fun g_o ↦ |∑ j ∈ range m, (coord (g_o j) - μ_c)| := by
    ext g_o
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [hsum_eq]
  have hsum_int := integrable_abs_sum_centered hq1 coord μ_c hc m
  have hjens := abs_integral_rpow_le_integral_abs_rpow hq1 hsum_int
  have hmz := integral_abs_sum_centered_rpow_le hq1 hq2 coord hf hc m
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hM_nn : 0 ≤ ∫ p, |coord p - μ_c| ^ q ∂(κ z) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow : (∫ g_o, |∑ j ∈ range m, (coord (g_o j) - μ_c)| ∂Q) ^ q ≤
      ((2 : ℝ) ^ (2 - q) * ∫ p, |coord p - μ_c| ^ q ∂(κ z)) * (m : ℝ) :=
    hjens.trans (hmz.trans_eq (by ring))
  calc
    ∫ g_o, |∑ j ∈ range m, (coord (g_o j) - μ_c)| ∂Q
      = ((∫ g_o, |∑ j ∈ range m, (coord (g_o j) - μ_c)| ∂Q) ^ q) ^ q⁻¹ :=
          (Real.rpow_rpow_inv (integral_nonneg fun _ ↦ abs_nonneg _) hq_pos.ne').symm
    _ ≤ (((2 : ℝ) ^ (2 - q) * ∫ p, |coord p - μ_c| ^ q ∂(κ z)) * (m : ℝ)) ^ q⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) q)
            hpow (inv_nonneg.mpr hq_pos.le)
    _ = ((2 : ℝ) ^ (2 - q) * ∫ p, |coord p - μ_c| ^ q ∂(κ z)) ^ q⁻¹ * (m : ℝ) ^ q⁻¹ :=
          Real.mul_rpow (by positivity) (Nat.cast_nonneg m)

private theorem measurable_mating_sum (L : ℕ → ℕ → ℝ → ℕ) (z : ℝ) (m : ℕ) :
    Measurable (fun g_o : ℕ → ℕ × ℕ ↦
      (L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ)) := by
  have hpair : Measurable (fun g_o : ℕ → ℕ × ℕ ↦
      (∑ j ∈ range m, (g_o j).1, ∑ j ∈ range m, (g_o j).2)) :=
    (Finset.measurable_sum _ fun j _ ↦
      (measurable_of_countable _).comp (measurable_pi_apply j)).prodMk
      (Finset.measurable_sum _ fun j _ ↦
        (measurable_of_countable _).comp (measurable_pi_apply j))
  exact (measurable_of_countable (fun p : ℕ × ℕ ↦ (L p.1 p.2 z : ℝ))).comp hpair

private theorem mating_sub_rpow_pt {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (κ : Kernel ℝ (ℕ × ℕ)) (z : ℝ) (m : ℕ) (g_o : ℕ → ℕ × ℕ) :
    |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ) -
        (m : ℝ) * g (condMeanFst κ z) (condMeanSnd κ z) z| ^ α⁻¹ ≤
      (2 : ℝ) ^ (α⁻¹ - 1) * ((rho z) ^ α⁻¹ *
          ((∑ j ∈ range m, ((g_o j).1 : ℝ)) + ∑ j ∈ range m, ((g_o j).2 : ℝ)) +
        (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
          (|∑ j ∈ range m, (((g_o j).1 : ℝ) - condMeanFst κ z)| ^ α⁻¹ +
            |∑ j ∈ range m, (((g_o j).2 : ℝ) - condMeanSnd κ z)| ^ α⁻¹)) := by
  have hq_ge : 1 ≤ α⁻¹ := ((one_lt_inv₀ hg.alpha_pos).mpr hg.alpha_lt_one).le
  let S_F : ℕ := ∑ j ∈ range m, (g_o j).1
  let S_M : ℕ := ∑ j ∈ range m, (g_o j).2
  let E_F := condMeanFst κ z
  let E_M := condMeanSnd κ z
  have h1 : |(L S_F S_M z : ℝ) - g S_F S_M z| ^ α⁻¹ ≤
      (rho z) ^ α⁻¹ * ((S_F : ℝ) + S_M) := by
    calc
      |(L S_F S_M z : ℝ) - g S_F S_M z| ^ α⁻¹
        ≤ (rho z * ((S_F : ℝ) + S_M) ^ α) ^ α⁻¹ :=
            Real.rpow_le_rpow (abs_nonneg _) (hg.approx_bound S_F S_M z)
              (inv_nonneg.mpr hg.alpha_pos.le)
      _ = (rho z) ^ α⁻¹ * (((S_F : ℝ) + S_M) ^ α) ^ α⁻¹ :=
            Real.mul_rpow (hg.rho_pos z).le (Real.rpow_nonneg (by positivity) _)
      _ = (rho z) ^ α⁻¹ * ((S_F : ℝ) + S_M) := by
            rw [Real.rpow_rpow_inv (by positivity) hg.alpha_pos.ne']
  have hhom : (m : ℝ) * g E_F E_M z = g ((m : ℝ) * E_F) ((m : ℝ) * E_M) z :=
    (hg.g_homog m E_F E_M z (Nat.cast_nonneg m)
      (condMeanFst_nonneg κ z) (condMeanSnd_nonneg κ z)).symm
  have hsum1 : (S_F : ℝ) - (m : ℝ) * E_F = ∑ j ∈ range m, (((g_o j).1 : ℝ) - E_F) := by
    simp only [S_F, Nat.cast_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hsum2 : (S_M : ℝ) - (m : ℝ) * E_M = ∑ j ∈ range m, (((g_o j).2 : ℝ) - E_M) := by
    simp only [S_M, Nat.cast_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have h2 : |g S_F S_M z - (m : ℝ) * g E_F E_M z| ^ α⁻¹ ≤
      (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
        (|∑ j ∈ range m, (((g_o j).1 : ℝ) - E_F)| ^ α⁻¹ +
          |∑ j ∈ range m, (((g_o j).2 : ℝ) - E_M)| ^ α⁻¹) := by
    have hlip := hg.g_lip S_F S_M ((m : ℝ) * E_F) ((m : ℝ) * E_M) z
      (Nat.cast_nonneg S_F) (Nat.cast_nonneg S_M)
      (mul_nonneg (Nat.cast_nonneg m) (condMeanFst_nonneg κ z))
      (mul_nonneg (Nat.cast_nonneg m) (condMeanSnd_nonneg κ z))
    rw [← hhom] at hlip
    calc
      |g S_F S_M z - (m : ℝ) * g E_F E_M z| ^ α⁻¹
        ≤ (lam z * (|(S_F : ℝ) - m * E_F| + |(S_M : ℝ) - m * E_M|)) ^ α⁻¹ :=
            Real.rpow_le_rpow (abs_nonneg _) hlip (inv_nonneg.mpr hg.alpha_pos.le)
      _ = (lam z) ^ α⁻¹ * (|(S_F : ℝ) - m * E_F| + |(S_M : ℝ) - m * E_M|) ^ α⁻¹ :=
            Real.mul_rpow (hg.lam_pos z).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ (lam z) ^ α⁻¹ * ((2 : ℝ) ^ (α⁻¹ - 1) *
            (|(S_F : ℝ) - m * E_F| ^ α⁻¹ + |(S_M : ℝ) - m * E_M| ^ α⁻¹)) :=
            mul_le_mul_of_nonneg_left (sum_two_rpow_le hq_ge (abs_nonneg _) (abs_nonneg _))
              (Real.rpow_nonneg (hg.lam_pos z).le _)
      _ = (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
            (|∑ j ∈ range m, (((g_o j).1 : ℝ) - E_F)| ^ α⁻¹ +
              |∑ j ∈ range m, (((g_o j).2 : ℝ) - E_M)| ^ α⁻¹) := by
            rw [hsum1, hsum2, mul_assoc]
  have htri : |(L S_F S_M z : ℝ) - (m : ℝ) * g E_F E_M z| ≤
      |(L S_F S_M z : ℝ) - g S_F S_M z| + |g S_F S_M z - (m : ℝ) * g E_F E_M z| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((L S_F S_M z : ℝ) - g S_F S_M z) (g S_F S_M z - (m : ℝ) * g E_F E_M z)
  have hcast : (S_F : ℝ) + S_M =
      (∑ j ∈ range m, ((g_o j).1 : ℝ)) + ∑ j ∈ range m, ((g_o j).2 : ℝ) := by
    simp [S_F, S_M]
  calc
    |(L S_F S_M z : ℝ) - (m : ℝ) * g E_F E_M z| ^ α⁻¹
      ≤ (|(L S_F S_M z : ℝ) - g S_F S_M z| + |g S_F S_M z - (m : ℝ) * g E_F E_M z|) ^ α⁻¹ :=
          Real.rpow_le_rpow (abs_nonneg _) htri (inv_nonneg.mpr hg.alpha_pos.le)
    _ ≤ (2 : ℝ) ^ (α⁻¹ - 1) *
          (|(L S_F S_M z : ℝ) - g S_F S_M z| ^ α⁻¹ +
            |g S_F S_M z - (m : ℝ) * g E_F E_M z| ^ α⁻¹) :=
          sum_two_rpow_le hq_ge (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := by rw [← hcast]; gcongr

/-! ### Lemma 4 (Part I): Single-Step and `ℝ≥0∞` Residual Bounds -/

/-- Explicit multiplicative constant `stepBoundConst α = 2 ^ δ * (1 + 2 ^ δ * 2 ^ (1 - δ))`
with `δ = α⁻¹ - 1` appearing in Lemmas 4 and 6. -/
def stepBoundConst (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (α⁻¹ - 1) * (1 + (2 : ℝ) ^ (α⁻¹ - 1) * (2 : ℝ) ^ (2 - α⁻¹))

/-- Unfolding equality for `stepBoundConst`. -/
theorem stepBoundConst_def (α : ℝ) :
    stepBoundConst α =
      (2 : ℝ) ^ (α⁻¹ - 1) * (1 + (2 : ℝ) ^ (α⁻¹ - 1) * (2 : ℝ) ^ (2 - α⁻¹)) := by rfl

/-- Positivity of `stepBoundConst α` for every `α : ℝ`. -/
theorem stepBoundConst_pos (α : ℝ) : 0 < stepBoundConst α := by
  rw [stepBoundConst_def]
  positivity

/-- Single-step integrability of `|(L (S_F m) (S_M m) z : ℝ) - m * g (E_z φ) (E_z μ) z| ^ α⁻¹`
under `Measure.infinitePi fun _ ↦ κ z` for `0 < α < 1`. -/
theorem integrable_mating_sub_rpow {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {z : ℝ}
    (hκ1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ z))
    (hκ2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ z)) (m : ℕ) :
    Integrable (fun g_o : ℕ → ℕ × ℕ ↦
      |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ) -
        (m : ℝ) * g (condMeanFst κ z) (condMeanSnd κ z) z| ^ α⁻¹)
      (Measure.infinitePi fun _ : ℕ ↦ κ z) := by
  have hq_ge : 1 ≤ α⁻¹ := ((one_lt_inv₀ hg.alpha_pos).mpr hg.alpha_lt_one).le
  have h1 := integrable_coord_of_rpow hq_ge (fun p ↦ (p.1 : ℝ)) (fun p ↦ Nat.cast_nonneg p.1) hκ1
  have h2 := integrable_coord_of_rpow hq_ge (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2) hκ2
  have hc1 := integrable_abs_sub_coord hq_ge le_rfl (fun p ↦ (p.1 : ℝ))
    (fun p ↦ Nat.cast_nonneg p.1) hκ1 (c := condMeanFst κ z)
  have hc2 := integrable_abs_sub_coord hq_ge le_rfl (fun p ↦ (p.2 : ℝ))
    (fun p ↦ Nat.cast_nonneg p.2) hκ2 (c := condMeanSnd κ z)
  have hSF := integrable_sum_coord (fun p ↦ (p.1 : ℝ)) h1 m
  have hSM := integrable_sum_coord (fun p ↦ (p.2 : ℝ)) h2 m
  have hX1 := integrable_abs_sum_centered hq_ge (fun p ↦ (p.1 : ℝ)) (condMeanFst κ z) hc1 m
  have hX2 := integrable_abs_sum_centered hq_ge (fun p ↦ (p.2 : ℝ)) (condMeanSnd κ z) hc2 m
  have hA : Integrable (fun g_o ↦ (rho z) ^ α⁻¹ *
      ((∑ j ∈ range m, ((g_o j).1 : ℝ)) + ∑ j ∈ range m, ((g_o j).2 : ℝ)))
      (Measure.infinitePi fun _ : ℕ ↦ κ z) :=
    (Integrable.add hSF hSM).const_mul ((rho z) ^ α⁻¹)
  have hB : Integrable (fun g_o ↦ (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
      (|∑ j ∈ range m, (((g_o j).1 : ℝ) - condMeanFst κ z)| ^ α⁻¹ +
        |∑ j ∈ range m, (((g_o j).2 : ℝ) - condMeanSnd κ z)| ^ α⁻¹))
      (Measure.infinitePi fun _ : ℕ ↦ κ z) :=
    (Integrable.add hX1 hX2).const_mul ((lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1))
  have hm : Measurable (fun g_o : ℕ → ℕ × ℕ ↦
      |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ) -
        (m : ℝ) * g (condMeanFst κ z) (condMeanSnd κ z) z| ^ α⁻¹) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hg.alpha_pos.le)).measurable.comp
      ((measurable_mating_sum L z m).sub_const _)
  refine ((Integrable.add hA hB).const_mul ((2 : ℝ) ^ (α⁻¹ - 1))).mono'
    hm.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun g_o ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact mating_sub_rpow_pt hg κ z m g_o

/-- Lemma 4 (`lemma:step-bound`), single-step fixed-`m` bound (repaired with `1 / 2 ≤ α` and
`exp (2 * zetaFn ...)`). -/
theorem integral_mating_sub_rpow_le {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hα_half : 1 / 2 ≤ α) {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {z : ℝ}
    (hκ1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ z))
    (hκ2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ z)) (m : ℕ) :
    ∫ g_o : ℕ → ℕ × ℕ,
        |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ) -
          (m : ℝ) * g (condMeanFst κ z) (condMeanSnd κ z) z| ^ α⁻¹
        ∂(Measure.infinitePi fun _ : ℕ ↦ κ z) ≤
      stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α z) * (m : ℝ) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ κ z
  have hq_ge : 1 ≤ α⁻¹ := ((one_lt_inv₀ hg.alpha_pos).mpr hg.alpha_lt_one).le
  have hq_le : α⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) hα_half).trans_eq (by norm_num)
  have h1 := integrable_coord_of_rpow hq_ge (fun p ↦ (p.1 : ℝ)) (fun p ↦ Nat.cast_nonneg p.1) hκ1
  have h2 := integrable_coord_of_rpow hq_ge (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2) hκ2
  have hc1 := integrable_abs_sub_coord hq_ge le_rfl (fun p ↦ (p.1 : ℝ))
    (fun p ↦ Nat.cast_nonneg p.1) hκ1 (c := condMeanFst κ z)
  have hc2 := integrable_abs_sub_coord hq_ge le_rfl (fun p ↦ (p.2 : ℝ))
    (fun p ↦ Nat.cast_nonneg p.2) hκ2 (c := condMeanSnd κ z)
  have hSF := integrable_sum_coord (fun p ↦ (p.1 : ℝ)) h1 m
  have hSM := integrable_sum_coord (fun p ↦ (p.2 : ℝ)) h2 m
  have hX1 := integrable_abs_sum_centered hq_ge (fun p ↦ (p.1 : ℝ)) (condMeanFst κ z) hc1 m
  have hX2 := integrable_abs_sum_centered hq_ge (fun p ↦ (p.2 : ℝ)) (condMeanSnd κ z) hc2 m
  have hA : Integrable (fun g_o ↦ (rho z) ^ α⁻¹ *
      ((∑ j ∈ range m, ((g_o j).1 : ℝ)) + ∑ j ∈ range m, ((g_o j).2 : ℝ))) Q :=
    (Integrable.add hSF hSM).const_mul ((rho z) ^ α⁻¹)
  have hB : Integrable (fun g_o ↦ (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
      (|∑ j ∈ range m, (((g_o j).1 : ℝ) - condMeanFst κ z)| ^ α⁻¹ +
        |∑ j ∈ range m, (((g_o j).2 : ℝ) - condMeanSnd κ z)| ^ α⁻¹)) Q :=
    (Integrable.add hX1 hX2).const_mul ((lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1))
  have hint_mono :
      ∫ g_o, |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ) -
          (m : ℝ) * g (condMeanFst κ z) (condMeanSnd κ z) z| ^ α⁻¹ ∂Q ≤
        (2 : ℝ) ^ (α⁻¹ - 1) * ((rho z) ^ α⁻¹ *
            ((∫ g_o, (∑ j ∈ range m, ((g_o j).1 : ℝ)) ∂Q) +
              ∫ g_o, (∑ j ∈ range m, ((g_o j).2 : ℝ)) ∂Q) +
          (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
            ((∫ g_o, |∑ j ∈ range m, (((g_o j).1 : ℝ) - condMeanFst κ z)| ^ α⁻¹ ∂Q) +
              ∫ g_o, |∑ j ∈ range m, (((g_o j).2 : ℝ) - condMeanSnd κ z)| ^ α⁻¹ ∂Q)) := by
    refine (integral_mono (integrable_mating_sub_rpow hg hκ1 hκ2 m)
      ((Integrable.add hA hB).const_mul ((2 : ℝ) ^ (α⁻¹ - 1)))
      (mating_sub_rpow_pt hg κ z m)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hA hB, integral_const_mul, integral_const_mul,
      integral_add hSF hSM, integral_add hX1 hX2]
  have hSF_eq : ∫ g_o, (∑ j ∈ range m, ((g_o j).1 : ℝ)) ∂Q = (m : ℝ) * condMeanFst κ z := by
    rw [integral_sum_coord (fun p ↦ (p.1 : ℝ)) h1 m, ← condMeanFst_apply]
  have hSM_eq : ∫ g_o, (∑ j ∈ range m, ((g_o j).2 : ℝ)) ∂Q = (m : ℝ) * condMeanSnd κ z := by
    rw [integral_sum_coord (fun p ↦ (p.2 : ℝ)) h2 m, ← condMeanSnd_apply]
  have hX1_mz : ∫ g_o, |∑ j ∈ range m, (((g_o j).1 : ℝ) - condMeanFst κ z)| ^ α⁻¹ ∂Q ≤
      (2 : ℝ) ^ (2 - α⁻¹) * (m : ℝ) *
        ∫ p, |(p.1 : ℝ) - condMeanFst κ z| ^ α⁻¹ ∂(κ z) := by
    simpa only [← condMeanFst_apply] using
      integral_abs_sum_centered_rpow_le hq_ge hq_le (fun p ↦ (p.1 : ℝ)) h1
        (by simpa only [← condMeanFst_apply] using hc1) m
  have hX2_mz : ∫ g_o, |∑ j ∈ range m, (((g_o j).2 : ℝ) - condMeanSnd κ z)| ^ α⁻¹ ∂Q ≤
      (2 : ℝ) ^ (2 - α⁻¹) * (m : ℝ) *
        ∫ p, |(p.2 : ℝ) - condMeanSnd κ z| ^ α⁻¹ ∂(κ z) := by
    simpa only [← condMeanSnd_apply] using
      integral_abs_sum_centered_rpow_le hq_ge hq_le (fun p ↦ (p.2 : ℝ)) h2
        (by simpa only [← condMeanSnd_apply] using hc2) m
  let S := omega1 lam rho α z + omega2 κ z + omega3 κ α z
  have ho1_pos : 0 < omega1 lam rho α z := by
    rw [omega1_apply]
    exact add_pos (Real.rpow_pos_of_pos (hg.lam_pos z) _) (Real.rpow_pos_of_pos (hg.rho_pos z) _)
  have hS_le : S ≤ Real.exp (zetaFn lam rho κ α z) := by
    rw [zetaFn_apply]
    have hS_pos : 0 < S := by linarith [omega2_nonneg κ z, omega3_nonneg κ α z]
    exact (Real.exp_log hS_pos).symm.trans_le (Real.exp_le_exp.mpr (le_max_right _ _))
  have hrho_le : (rho z) ^ α⁻¹ ≤ Real.exp (zetaFn lam rho κ α z) := by
    have : (rho z) ^ α⁻¹ ≤ S := by
      have : (rho z) ^ α⁻¹ ≤ omega1 lam rho α z := by
        rw [omega1_apply]; exact le_add_of_nonneg_left (Real.rpow_nonneg (hg.lam_pos z).le _)
      linarith [omega2_nonneg κ z, omega3_nonneg κ α z]
    exact this.trans hS_le
  have hlam_le : (lam z) ^ α⁻¹ ≤ Real.exp (zetaFn lam rho κ α z) := by
    have : (lam z) ^ α⁻¹ ≤ S := by
      have : (lam z) ^ α⁻¹ ≤ omega1 lam rho α z := by
        rw [omega1_apply]; exact le_add_of_nonneg_right (Real.rpow_nonneg (hg.rho_pos z).le _)
      linarith [omega2_nonneg κ z, omega3_nonneg κ α z]
    exact this.trans hS_le
  have ho2_le : omega2 κ z ≤ Real.exp (zetaFn lam rho κ α z) :=
    (by linarith [ho1_pos, omega3_nonneg κ α z] : omega2 κ z ≤ S).trans hS_le
  have ho3_le : omega3 κ α z ≤ Real.exp (zetaFn lam rho κ α z) :=
    (by linarith [ho1_pos, omega2_nonneg κ z] : omega3 κ α z ≤ S).trans hS_le
  have hprod1 : (rho z) ^ α⁻¹ * omega2 κ z ≤ Real.exp (2 * zetaFn lam rho κ α z) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul hrho_le ho2_le (omega2_nonneg κ z) (Real.exp_pos _).le
  have hprod2 : (lam z) ^ α⁻¹ * omega3 κ α z ≤ Real.exp (2 * zetaFn lam rho κ α z) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul hlam_le ho3_le (omega3_nonneg κ α z) (Real.exp_pos _).le
  have ho2_eq : (m : ℝ) * condMeanFst κ z + (m : ℝ) * condMeanSnd κ z =
      (m : ℝ) * omega2 κ z := by
    rw [omega2_apply]; ring
  have ho3_eq :
      (2 : ℝ) ^ (2 - α⁻¹) * (m : ℝ) * ∫ p, |(p.1 : ℝ) - condMeanFst κ z| ^ α⁻¹ ∂(κ z) +
        (2 : ℝ) ^ (2 - α⁻¹) * (m : ℝ) * ∫ p, |(p.2 : ℝ) - condMeanSnd κ z| ^ α⁻¹ ∂(κ z) =
      (2 : ℝ) ^ (2 - α⁻¹) * (m : ℝ) * omega3 κ α z := by
    rw [omega3_apply]; ring
  refine hint_mono.trans ?_
  rw [hSF_eq, hSM_eq, ho2_eq]
  have hlam_nn : 0 ≤ (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) :=
    mul_nonneg (Real.rpow_nonneg (hg.lam_pos z).le _) (by positivity)
  calc
    (2 : ℝ) ^ (α⁻¹ - 1) * ((rho z) ^ α⁻¹ * ((m : ℝ) * omega2 κ z) +
        (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
          ((∫ g_o, |∑ j ∈ range m, (((g_o j).1 : ℝ) - condMeanFst κ z)| ^ α⁻¹ ∂Q) +
            ∫ g_o, |∑ j ∈ range m, (((g_o j).2 : ℝ) - condMeanSnd κ z)| ^ α⁻¹ ∂Q))
      ≤ (2 : ℝ) ^ (α⁻¹ - 1) * ((rho z) ^ α⁻¹ * ((m : ℝ) * omega2 κ z) +
          (lam z) ^ α⁻¹ * (2 : ℝ) ^ (α⁻¹ - 1) *
            ((2 : ℝ) ^ (2 - α⁻¹) * (m : ℝ) * omega3 κ α z)) := by
          rw [← ho3_eq]; gcongr
    _ = (2 : ℝ) ^ (α⁻¹ - 1) * ((rho z) ^ α⁻¹ * omega2 κ z +
          (2 : ℝ) ^ (α⁻¹ - 1) * (2 : ℝ) ^ (2 - α⁻¹) * ((lam z) ^ α⁻¹ * omega3 κ α z)) *
          (m : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ (α⁻¹ - 1) * (Real.exp (2 * zetaFn lam rho κ α z) +
          (2 : ℝ) ^ (α⁻¹ - 1) * (2 : ℝ) ^ (2 - α⁻¹) * Real.exp (2 * zetaFn lam rho κ α z)) *
          (m : ℝ) := by gcongr
    _ = stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α z) * (m : ℝ) := by
          rw [stepBoundConst_def]; ring

/-- `ℝ≥0∞` quenched step-residual bound (Lemma 4 in `ℝ≥0∞`, prior to integrability of
`bbpreEnv`). -/
theorem lintegral_bbpreResidualEnv_rpow_le {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hα_half : 1 / 2 ≤ α) {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ]
    (e : ℕ → ℝ) (N n : ℕ)
    (hg_pos : 0 < g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n))
    (he1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ (e n)))
    (he2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ (e n))) :
    ∫⁻ o, ENNReal.ofReal (|bbpreResidualEnv L g κ e N n o| ^ α⁻¹)
        ∂(offspringProductMeasure κ e) ≤
      ENNReal.ofReal (stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e n))) *
        ∫⁻ o, (bbpreEnv L e N n o : ℝ≥0∞) ∂(offspringProductMeasure κ e) := by
  let P_e := offspringProductMeasure κ e
  let Q_n := Measure.infinitePi fun _ : ℕ ↦ κ (e n)
  let M_g : ℝ := g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n)
  have h_exp_xi : Real.exp (xiFn g κ (e n)) = M_g := by rw [xiFn_apply, Real.exp_log hg_pos]
  let Φ : ℕ → (ℕ → ℕ × ℕ) → ℝ≥0∞ := fun m g_o ↦
    ENNReal.ofReal (|(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) -
      (m : ℝ) * M_g| ^ α⁻¹)
  have hΦ_meas : ∀ m : ℕ, Measurable (Φ m) := fun m ↦
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hg.alpha_pos.le)).measurable.comp
        ((measurable_mating_sum L (e n) m).sub_const _))
  have h_eq : (fun o ↦ ENNReal.ofReal (|bbpreResidualEnv L g κ e N n o| ^ α⁻¹)) =
      fun o ↦ Φ (bbpreEnv L e N n o) (o n) := by
    ext o; simp only [Φ, bbpreResidualEnv_apply, bbpreEnv_succ, h_exp_xi]
  rw [h_eq, lintegral_bbpreEnv_comp_eval κ L e N n hΦ_meas]
  let C := stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e n))
  have hC_nn : 0 ≤ C := mul_nonneg (stepBoundConst_pos α).le (Real.exp_pos _).le
  have h_term : ∀ m : ℕ, ∫⁻ g_o, Φ m g_o ∂Q_n ≤ ENNReal.ofReal C * (m : ℝ≥0∞) := fun m ↦ by
    have hint := integrable_mating_sub_rpow hg he1 he2 m (z := e n)
    have hnn : 0 ≤ᵐ[Q_n] fun g_o : ℕ → ℕ × ℕ ↦
        |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) -
          (m : ℝ) * M_g| ^ α⁻¹ :=
      Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [show ∫⁻ g_o, Φ m g_o ∂Q_n =
        ENNReal.ofReal (∫ g_o,
          |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) -
            (m : ℝ) * M_g| ^ α⁻¹ ∂Q_n) from (ofReal_integral_eq_lintegral_ofReal hint hnn).symm]
    calc
      ENNReal.ofReal (∫ g_o,
          |(L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) -
            (m : ℝ) * M_g| ^ α⁻¹ ∂Q_n)
        ≤ ENNReal.ofReal (C * (m : ℝ)) :=
            ENNReal.ofReal_le_ofReal (integral_mating_sub_rpow_le hg hα_half he1 he2 m (z := e n))
      _ = ENNReal.ofReal C * (m : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_natCast]
  calc
    ∑' m : ℕ, P_e {o | bbpreEnv L e N n o = m} * ∫⁻ g_o, Φ m g_o ∂Q_n
      ≤ ∑' m : ℕ, P_e {o | bbpreEnv L e N n o = m} * (ENNReal.ofReal C * (m : ℝ≥0∞)) :=
          tsum_le_tsum fun m ↦ by gcongr; exact h_term m
    _ = ENNReal.ofReal C * ∑' m : ℕ, P_e {o | bbpreEnv L e N n o = m} * (m : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun m ↦ by ring
    _ = ENNReal.ofReal C * ∫⁻ o, (bbpreEnv L e N n o : ℝ≥0∞) ∂P_e := by
          rw [lintegral_natCast_eq_tsum P_e (bbpreEnv_measurable' L e N n)]

/-! ### Lemma 5 (`lemma:bbpre-expectation`) and Shifted-Start Extinction Bound -/

/-- Single-step integrability of `(L (S_F m) (S_M m) z : ℝ)` under
`Measure.infinitePi fun _ ↦ κ z` assuming finite conditional `β`-th moments (`1 < β`). -/
theorem integrable_mating_sum {L : ℕ → ℕ → ℝ → ℕ} {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {z : ℝ}
    (hκ1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ z))
    (hκ2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ z)) (m : ℕ) :
    Integrable (fun g_o : ℕ → ℕ × ℕ ↦
      (L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ κ z) := by
  have h1 := integrable_coord_of_rpow hβ.le (fun p ↦ (p.1 : ℝ)) (fun p ↦ Nat.cast_nonneg p.1) hκ1
  have h2 := integrable_coord_of_rpow hβ.le (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2) hκ2
  have hSF := integrable_sum_coord (fun p ↦ (p.1 : ℝ)) h1 m
  have hSM := integrable_sum_coord (fun p ↦ (p.2 : ℝ)) h2 m
  refine ((hSF.add hSM).const_mul (lam z + rho z)).mono'
    (measurable_mating_sum L z m).stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun g_o ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  simpa only [Pi.add_apply, Nat.cast_sum] using mating_linear_upper_bound hg
    (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z

/-- Lemma 5 (`lemma:bbpre-expectation`), single-step form: under C1–C5 (for ANY `0 < α < 1`
and `1 < β`), `∫ g_o, (L (S_F m) (S_M m) z : ℝ) ∂Q ≤ g (E_z φ) (E_z μ) z * m`. -/
theorem integral_mating_sum_le {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] {z : ℝ}
    (hκ1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ z))
    (hκ2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ z)) (m : ℕ) :
    ∫ g_o : ℕ → ℕ × ℕ,
        (L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) z : ℝ)
        ∂(Measure.infinitePi fun _ : ℕ ↦ κ z) ≤
      g (condMeanFst κ z) (condMeanSnd κ z) z * (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [hg.L_zero_zero_eq_zero z]
  set Q := Measure.infinitePi fun _ : ℕ ↦ κ z
  let E_F := condMeanFst κ z
  let E_M := condMeanSnd κ z
  let μ_z := g E_F E_M z
  let b : ℕ → ℝ := fun k ↦
    (∫ g_o : ℕ → ℕ × ℕ,
      (L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) ∂Q) / (k : ℝ)
  have h_double : ∀ k : ℕ, 1 ≤ k → b k ≤ b (2 * k) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hshift_meas : Measurable (fun (g_o : ℕ → ℕ × ℕ) j ↦ g_o (k + j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k + j)
    have hshift_map : Q.map (fun (g_o : ℕ → ℕ × ℕ) j ↦ g_o (k + j)) = Q :=
      Measure.map_infinitePi_infinitePi_of_inj (add_right_injective k)
    have hint_k : Integrable (fun g_o : ℕ → ℕ × ℕ ↦
        (L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ)) Q :=
      integrable_mating_sum hg hβ hκ1 hκ2 k
    have hint_k_map : Integrable (fun g_o : ℕ → ℕ × ℕ ↦
        (L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ))
        (Q.map fun g_o j ↦ g_o (k + j)) := by
      rwa [hshift_map]
    have hint_shift : Integrable (fun g_o : ℕ → ℕ × ℕ ↦
        (L (∑ j ∈ range k, (g_o (k + j)).1) (∑ j ∈ range k, (g_o (k + j)).2) z : ℝ)) Q :=
      (integrable_map_measure hint_k_map.aestronglyMeasurable hshift_meas.aemeasurable).mp
        hint_k_map
    have h_int_shift :
        ∫ g_o, (L (∑ j ∈ range k, (g_o (k + j)).1)
            (∑ j ∈ range k, (g_o (k + j)).2) z : ℝ) ∂Q =
          ∫ g_o, (L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) ∂Q := by
      have hmap := integral_map (f := fun g_o : ℕ → ℕ × ℕ ↦
        (L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ))
        hshift_meas.aemeasurable hint_k_map.aestronglyMeasurable
      rw [hshift_map] at hmap
      exact hmap.symm
    have hpt : ∀ g_o : ℕ → ℕ × ℕ,
        (L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) +
          (L (∑ j ∈ range k, (g_o (k + j)).1) (∑ j ∈ range k, (g_o (k + j)).2) z : ℝ) ≤
          (L (∑ j ∈ range (2 * k), (g_o j).1) (∑ j ∈ range (2 * k), (g_o j).2) z : ℝ) := by
      intro g_o
      have hsup := (isSuperadditiveMating_iff L).mp hL
        (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2)
        (∑ j ∈ range k, (g_o (k + j)).1) (∑ j ∈ range k, (g_o (k + j)).2) z
      rw [two_mul, sum_range_add, sum_range_add]
      exact_mod_cast hsup
    have hle := integral_mono (hint_k.add hint_shift)
      (integrable_mating_sum hg hβ hκ1 hκ2 (2 * k)) hpt
    simp only [Pi.add_apply] at hle
    rw [integral_add hint_k hint_shift, h_int_shift] at hle
    dsimp [b]
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ hk_pos (by positivity)]
    nlinarith
  have h_pow : ∀ j : ℕ, b m ≤ b (2 ^ j * m) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hm_pow : 1 ≤ 2 ^ j * m := Nat.mul_pos (pow_pos (by decide) j) hm_pos
      rw [pow_succ', mul_assoc]
      exact ih.trans (h_double (2 ^ j * m) hm_pow)
  have h1 := integrable_coord_of_rpow hβ.le (fun p ↦ (p.1 : ℝ)) (fun p ↦ Nat.cast_nonneg p.1) hκ1
  have h2 := integrable_coord_of_rpow hβ.le (fun p ↦ (p.2 : ℝ)) (fun p ↦ Nat.cast_nonneg p.2) hκ2
  let p : ℝ := (1 + min 2 β) / 2
  have hp_gt : 1 < p := by dsimp [p]; linarith [lt_min (by norm_num : (1 : ℝ) < 2) hβ]
  have hp_le2 : p ≤ 2 := by dsimp [p]; linarith [min_le_left (2 : ℝ) β]
  have hp_le_beta : p ≤ β := by dsimp [p]; linarith [min_le_right (2 : ℝ) β]
  have hc1_p := integrable_abs_sub_coord hp_gt.le hp_le_beta (fun q' ↦ (q'.1 : ℝ))
    (fun q' ↦ Nat.cast_nonneg q'.1) hκ1 (c := E_F)
  have hc2_p := integrable_abs_sub_coord hp_gt.le hp_le_beta (fun q' ↦ (q'.2 : ℝ))
    (fun q' ↦ Nat.cast_nonneg q'.2) hκ2 (c := E_M)
  let M_F : ℝ := ∫ q', |(q'.1 : ℝ) - E_F| ^ p ∂(κ z)
  let M_M : ℝ := ∫ q', |(q'.2 : ℝ) - E_M| ^ p ∂(κ z)
  let C1 : ℝ := rho z * (E_F + E_M) ^ α
  let C2 : ℝ := lam z * ((2 ^ (2 - p) * M_F) ^ p⁻¹ + (2 ^ (2 - p) * M_M) ^ p⁻¹)
  have h_err : ∀ k : ℕ, 1 ≤ k →
      |b k - μ_z| ≤ C1 * (k : ℝ) ^ (α - 1) + C2 * (k : ℝ) ^ (p⁻¹ - 1) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk_int := integrable_mating_sum hg hβ hκ1 hκ2 k
    have hSF := integrable_sum_coord (fun q' ↦ (q'.1 : ℝ)) h1 k
    have hSM := integrable_sum_coord (fun q' ↦ (q'.2 : ℝ)) h2 k
    have hSF_eq : ∫ g_o, (∑ j ∈ range k, ((g_o j).1 : ℝ)) ∂Q = (k : ℝ) * E_F := by
      rw [integral_sum_coord (fun q' ↦ (q'.1 : ℝ)) h1 k, ← condMeanFst_apply]
    have hSM_eq : ∫ g_o, (∑ j ∈ range k, ((g_o j).2 : ℝ)) ∂Q = (k : ℝ) * E_M := by
      rw [integral_sum_coord (fun q' ↦ (q'.2 : ℝ)) h2 k, ← condMeanSnd_apply]
    have h_diff_eq : b k - μ_z =
        (∫ g_o, ((L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) -
          (k : ℝ) * μ_z) ∂Q) / (k : ℝ) := by
      rw [integral_sub hk_int (integrable_const ((k : ℝ) * μ_z)), integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_div, mul_div_cancel_left₀ _ hk_pos.ne']
    have h_abs_sub : |b k - μ_z| ≤
        (∫ g_o, |(L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) -
          (k : ℝ) * μ_z| ∂Q) / (k : ℝ) := by
      rw [h_diff_eq, abs_div, abs_of_pos hk_pos]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := Q) (fun g_o : ℕ → ℕ × ℕ ↦
          (L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) - (k : ℝ) * μ_z)
    have hSFM : Integrable (fun g_o ↦
        (∑ j ∈ range k, ((g_o j).1 : ℝ)) + ∑ j ∈ range k, ((g_o j).2 : ℝ)) Q :=
      Integrable.add hSF hSM
    have hrpow_int : Integrable (fun g_o : ℕ → ℕ × ℕ ↦
        ((∑ j ∈ range k, ((g_o j).1 : ℝ)) + ∑ j ∈ range k, ((g_o j).2 : ℝ)) ^ α) Q := by
      refine ((integrable_const (1 : ℝ)).add hSFM).mono'
        ((hSFM.aemeasurable.pow_const α).aestronglyMeasurable)
        (Eventually.of_forall fun g_o ↦ ?_)
      have hnn : 0 ≤ (∑ j ∈ range k, ((g_o j).1 : ℝ)) + ∑ j ∈ range k, ((g_o j).2 : ℝ) := by
        positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn α)]
      simp only [Pi.add_apply]
      rcases le_total ((∑ j ∈ range k, ((g_o j).1 : ℝ)) + ∑ j ∈ range k, ((g_o j).2 : ℝ)) 1
        with hle1 | hge1
      · exact (Real.rpow_le_one hnn hle1 hg.alpha_pos.le).trans (le_add_of_nonneg_right hnn)
      · have hp1 := Real.rpow_le_rpow_of_exponent_le hge1 hg.alpha_lt_one.le
        rw [Real.rpow_one] at hp1
        exact hp1.trans (le_add_of_nonneg_left zero_le_one)
    have hF_abs : Integrable (fun g_o ↦ |(∑ j ∈ range k, ((g_o j).1 : ℝ)) - (k : ℝ) * E_F|) Q :=
      (Integrable.sub hSF (integrable_const ((k : ℝ) * E_F))).abs
    have hM_abs : Integrable (fun g_o ↦ |(∑ j ∈ range k, ((g_o j).2 : ℝ)) - (k : ℝ) * E_M|) Q :=
      (Integrable.sub hSM (integrable_const ((k : ℝ) * E_M))).abs
    have hpt_le : ∀ g_o : ℕ → ℕ × ℕ,
        |(L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) - (k : ℝ) * μ_z| ≤
          rho z * ((∑ j ∈ range k, ((g_o j).1 : ℝ)) + ∑ j ∈ range k, ((g_o j).2 : ℝ)) ^ α +
            lam z * (|(∑ j ∈ range k, ((g_o j).1 : ℝ)) - (k : ℝ) * E_F| +
              |(∑ j ∈ range k, ((g_o j).2 : ℝ)) - (k : ℝ) * E_M|) := by
      intro g_o
      let S_F : ℕ := ∑ j ∈ range k, (g_o j).1
      let S_M : ℕ := ∑ j ∈ range k, (g_o j).2
      have hhom : (k : ℝ) * μ_z = g ((k : ℝ) * E_F) ((k : ℝ) * E_M) z :=
        (hg.g_homog k E_F E_M z hk_pos.le
          (condMeanFst_nonneg κ z) (condMeanSnd_nonneg κ z)).symm
      have h2' := hg.g_lip S_F S_M ((k : ℝ) * E_F) ((k : ℝ) * E_M) z
        (Nat.cast_nonneg S_F) (Nat.cast_nonneg S_M)
        (mul_nonneg hk_pos.le (condMeanFst_nonneg κ z))
        (mul_nonneg hk_pos.le (condMeanSnd_nonneg κ z))
      rw [← hhom] at h2'
      have htri : |(L S_F S_M z : ℝ) - (k : ℝ) * μ_z| ≤
          |(L S_F S_M z : ℝ) - g S_F S_M z| + |g S_F S_M z - (k : ℝ) * μ_z| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          ((L S_F S_M z : ℝ) - g S_F S_M z) (g S_F S_M z - (k : ℝ) * μ_z)
      simpa only [S_F, S_M, Nat.cast_sum] using
        htri.trans (add_le_add (hg.approx_bound S_F S_M z) h2')
    have h_int_split :
        ∫ g_o, |(L (∑ j ∈ range k, (g_o j).1) (∑ j ∈ range k, (g_o j).2) z : ℝ) -
            (k : ℝ) * μ_z| ∂Q ≤
          rho z * (∫ g_o, ((∑ j ∈ range k, ((g_o j).1 : ℝ)) +
              ∑ j ∈ range k, ((g_o j).2 : ℝ)) ^ α ∂Q) +
            lam z * ((∫ g_o, |(∑ j ∈ range k, ((g_o j).1 : ℝ)) - (k : ℝ) * E_F| ∂Q) +
              ∫ g_o, |(∑ j ∈ range k, ((g_o j).2 : ℝ)) - (k : ℝ) * E_M| ∂Q) := by
      have hR1 : Integrable (fun g_o ↦ rho z *
          ((∑ j ∈ range k, ((g_o j).1 : ℝ)) + ∑ j ∈ range k, ((g_o j).2 : ℝ)) ^ α) Q :=
        hrpow_int.const_mul (rho z)
      have hR2 : Integrable (fun g_o ↦ lam z *
          (|(∑ j ∈ range k, ((g_o j).1 : ℝ)) - (k : ℝ) * E_F| +
            |(∑ j ∈ range k, ((g_o j).2 : ℝ)) - (k : ℝ) * E_M|)) Q :=
        (Integrable.add hF_abs hM_abs).const_mul (lam z)
      refine (integral_mono (Integrable.sub hk_int (integrable_const ((k : ℝ) * μ_z))).abs
        (Integrable.add hR1 hR2) hpt_le).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add hR1 hR2, integral_const_mul, integral_const_mul, integral_add hF_abs hM_abs]
    have hjensen :
        ∫ g_o, ((∑ j ∈ range k, ((g_o j).1 : ℝ)) + ∑ j ∈ range k, ((g_o j).2 : ℝ)) ^ α ∂Q ≤
          ((k : ℝ) * (E_F + E_M)) ^ α := by
      have hle := (Real.concaveOn_rpow hg.alpha_pos.le hg.alpha_lt_one.le).le_map_integral
        (continuous_id.rpow_const fun _ ↦ Or.inr hg.alpha_pos.le).continuousOn isClosed_Ici
        (Eventually.of_forall fun g_o ↦ Set.mem_Ici.mpr (by positivity)) hSFM hrpow_int
      refine hle.trans_eq ?_
      rw [integral_add hSF hSM, hSF_eq, hSM_eq]; ring_nf
    have hterm1 : rho z * (∫ g_o, ((∑ j ∈ range k, ((g_o j).1 : ℝ)) +
        ∑ j ∈ range k, ((g_o j).2 : ℝ)) ^ α ∂Q) / (k : ℝ) ≤ C1 * (k : ℝ) ^ (α - 1) := by
      have hmul : ((k : ℝ) * (E_F + E_M)) ^ α = (k : ℝ) ^ α * (E_F + E_M) ^ α :=
        Real.mul_rpow hk_pos.le (add_nonneg (condMeanFst_nonneg κ z) (condMeanSnd_nonneg κ z))
      calc
        rho z * (∫ g_o, ((∑ j ∈ range k, ((g_o j).1 : ℝ)) +
            ∑ j ∈ range k, ((g_o j).2 : ℝ)) ^ α ∂Q) / (k : ℝ)
          ≤ rho z * ((k : ℝ) ^ α * (E_F + E_M) ^ α) / (k : ℝ) := by
              rw [← hmul]; gcongr; exact (hg.rho_pos z).le
        _ = C1 * ((k : ℝ) ^ α / (k : ℝ)) := by dsimp [C1]; ring
        _ = C1 * (k : ℝ) ^ (α - 1) := by rw [Real.rpow_sub_one hk_pos.ne']
    have hterm2F : ∫ g_o, |(∑ j ∈ range k, ((g_o j).1 : ℝ)) - (k : ℝ) * E_F| ∂Q ≤
        (2 ^ (2 - p) * M_F) ^ p⁻¹ * (k : ℝ) ^ p⁻¹ := by
      simpa only [← condMeanFst_apply] using
        integral_abs_sum_centered_le hp_gt.le hp_le2 (fun q' ↦ (q'.1 : ℝ)) h1
          (by simpa only [← condMeanFst_apply] using hc1_p) k
    have hterm2M : ∫ g_o, |(∑ j ∈ range k, ((g_o j).2 : ℝ)) - (k : ℝ) * E_M| ∂Q ≤
        (2 ^ (2 - p) * M_M) ^ p⁻¹ * (k : ℝ) ^ p⁻¹ := by
      simpa only [← condMeanSnd_apply] using
        integral_abs_sum_centered_le hp_gt.le hp_le2 (fun q' ↦ (q'.2 : ℝ)) h2
          (by simpa only [← condMeanSnd_apply] using hc2_p) k
    have hterm2 : lam z * ((∫ g_o, |(∑ j ∈ range k, ((g_o j).1 : ℝ)) - (k : ℝ) * E_F| ∂Q) +
        ∫ g_o, |(∑ j ∈ range k, ((g_o j).2 : ℝ)) - (k : ℝ) * E_M| ∂Q) / (k : ℝ) ≤
        C2 * (k : ℝ) ^ (p⁻¹ - 1) := by
      calc
        lam z * ((∫ g_o, |(∑ j ∈ range k, ((g_o j).1 : ℝ)) - (k : ℝ) * E_F| ∂Q) +
            ∫ g_o, |(∑ j ∈ range k, ((g_o j).2 : ℝ)) - (k : ℝ) * E_M| ∂Q) / (k : ℝ)
          ≤ lam z * ((2 ^ (2 - p) * M_F) ^ p⁻¹ * (k : ℝ) ^ p⁻¹ +
              (2 ^ (2 - p) * M_M) ^ p⁻¹ * (k : ℝ) ^ p⁻¹) / (k : ℝ) := by
              gcongr; exact (hg.lam_pos z).le
        _ = C2 * ((k : ℝ) ^ p⁻¹ / (k : ℝ)) := by dsimp [C2]; ring
        _ = C2 * (k : ℝ) ^ (p⁻¹ - 1) := by rw [Real.rpow_sub_one hk_pos.ne']
    exact (h_abs_sub.trans (div_le_div_of_nonneg_right h_int_split hk_pos.le)).trans
      ((add_div _ _ _).le.trans (add_le_add hterm1 hterm2))
  have htend_rhs : Tendsto (fun k : ℕ ↦ C1 * (k : ℝ) ^ (α - 1) + C2 * (k : ℝ) ^ (p⁻¹ - 1))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ (k : ℝ) ^ (α - 1)) = fun k : ℕ ↦ (k : ℝ) ^ (-(1 - α)) from
        funext fun k ↦ by congr 1; ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hg.alpha_lt_one)).comp tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (p⁻¹ - 1)) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ (k : ℝ) ^ (p⁻¹ - 1)) = fun k : ℕ ↦ (k : ℝ) ^ (-(1 - p⁻¹)) from
        funext fun k ↦ by congr 1; ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt))).comp
        tendsto_natCast_atTop_atTop
    simpa using (ht1.const_mul C1).add (ht2.const_mul C2)
  have htend_b : Tendsto b atTop (𝓝 μ_z) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_ htend_rhs
    exact eventually_atTop.mpr ⟨1, fun k hk ↦ by simpa only [Real.norm_eq_abs] using h_err k hk⟩
  have h_sub_tend : Tendsto (fun j : ℕ ↦ b (2 ^ j * m)) atTop (𝓝 μ_z) :=
    htend_b.comp <| tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_right (2 ^ j) hm_pos)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  exact (div_le_iff₀ (by exact_mod_cast hm_pos : (0 : ℝ) < m)).mp
    (ge_of_tendsto h_sub_tend (Eventually.of_forall h_pow))

/-- `ℝ≥0∞` one-step quenched expectation bound for `bbpreEnv` under
`offspringProductMeasure κ e`. -/
theorem lintegral_bbpreEnv_succ_le {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (he1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e n)))
    (he2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e n))) :
    ∫⁻ o, (bbpreEnv L e N (n + 1) o : ℝ≥0∞) ∂(offspringProductMeasure κ e) ≤
      ENNReal.ofReal (g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n)) *
        ∫⁻ o, (bbpreEnv L e N n o : ℝ≥0∞) ∂(offspringProductMeasure κ e) := by
  let P_e := offspringProductMeasure κ e
  let Q_n := Measure.infinitePi fun _ : ℕ ↦ κ (e n)
  let M_g : ℝ := g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n)
  have hM_nn : 0 ≤ M_g := hg.g_nonneg _ _ (e n) (condMeanFst_nonneg κ _) (condMeanSnd_nonneg κ _)
  let Φ : ℕ → (ℕ → ℕ × ℕ) → ℝ≥0∞ := fun m g_o ↦
    ((L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℕ) : ℝ≥0∞)
  have hΦ_meas : ∀ m : ℕ, Measurable (Φ m) := fun m ↦ by
    have hcoe : Φ m = fun g_o ↦ ENNReal.ofReal
        (L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) := by
      ext g_o; simp [Φ]
    rw [hcoe]
    exact ENNReal.measurable_ofReal.comp (measurable_mating_sum L (e n) m)
  have h_eq : (fun o ↦ (bbpreEnv L e N (n + 1) o : ℝ≥0∞)) =
      fun o ↦ Φ (bbpreEnv L e N n o) (o n) := by
    ext o; simp only [Φ, bbpreEnv_succ]
  rw [h_eq, lintegral_bbpreEnv_comp_eval κ L e N n hΦ_meas]
  have h_term : ∀ m : ℕ, ∫⁻ g_o, Φ m g_o ∂Q_n ≤ ENNReal.ofReal M_g * (m : ℝ≥0∞) := fun m ↦ by
    have hint := integrable_mating_sum hg hβ he1 he2 m (z := e n)
    have hnn : 0 ≤ᵐ[Q_n] fun g_o : ℕ → ℕ × ℕ ↦
        (L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) :=
      Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
    have hcoe : (fun g_o ↦ Φ m g_o) = fun g_o ↦ ENNReal.ofReal
        (L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) := by
      ext g_o; simp [Φ]
    rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
    calc
      ENNReal.ofReal (∫ g_o,
          (L (∑ j ∈ range m, (g_o j).1) (∑ j ∈ range m, (g_o j).2) (e n) : ℝ) ∂Q_n)
        ≤ ENNReal.ofReal (M_g * (m : ℝ)) :=
            ENNReal.ofReal_le_ofReal (integral_mating_sum_le hL hg hβ he1 he2 m (z := e n))
      _ = ENNReal.ofReal M_g * (m : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul hM_nn, ENNReal.ofReal_natCast]
  calc
    ∑' m : ℕ, P_e {o | bbpreEnv L e N n o = m} * ∫⁻ g_o, Φ m g_o ∂Q_n
      ≤ ∑' m : ℕ, P_e {o | bbpreEnv L e N n o = m} * (ENNReal.ofReal M_g * (m : ℝ≥0∞)) :=
          tsum_le_tsum fun m ↦ by gcongr; exact h_term m
    _ = ENNReal.ofReal M_g * ∑' m : ℕ, P_e {o | bbpreEnv L e N n o = m} * (m : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun m ↦ by ring
    _ = ENNReal.ofReal M_g * ∫⁻ o, (bbpreEnv L e N n o : ℝ≥0∞) ∂P_e := by
          rw [lintegral_natCast_eq_tsum P_e (bbpreEnv_measurable' L e N n)]

/-- Quenched integrability of `(bbpreEnv L e N n o : ℝ)` under `offspringProductMeasure κ e`. -/
theorem integrable_bbpreEnv {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (he : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i))) :
    Integrable (fun o : ℕ → ℕ → ℕ × ℕ ↦ (bbpreEnv L e N n o : ℝ))
      (offspringProductMeasure κ e) := by
  let P_e := offspringProductMeasure κ e
  have h_lt_top : ∫⁻ o, (bbpreEnv L e N n o : ℝ≥0∞) ∂P_e < ⊤ := by
    induction n with
    | zero =>
      simp only [bbpreEnv_zero, lintegral_const, measure_univ, mul_one, ENNReal.natCast_lt_top]
    | succ n ih =>
      obtain ⟨he1, he2⟩ := he n (Nat.lt_succ_self n)
      exact (lintegral_bbpreEnv_succ_le hL hg hβ e N n he1 he2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ih fun i hi ↦ he i (Nat.lt_succ_of_lt hi)))
  have hmeas : AEStronglyMeasurable (fun o : ℕ → ℕ → ℕ × ℕ ↦ (bbpreEnv L e N n o : ℝ)) P_e :=
    (measurable_from_top.comp (bbpreEnv_measurable' L e N n)).aestronglyMeasurable
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
  simpa only [ENNReal.ofReal_natCast] using h_lt_top

end Papers.arxiv_2411_07737

end
