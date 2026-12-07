module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jesús Lopez-Herrero, Diana Taipe,
   "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", arXiv:2410.14883 (v3),
   https://arxiv.org/abs/2410.14883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14883.Model
public import PaperLib.Probability.MarkovProcess.UnichainErgodicity
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Stochastic SVIRS Outbreak Process: Path Law, Incidence, PGF, and Factorial Moments

Formalization of the uniformized discrete-time Markov chain path law, outbreak duration,
new-infection counting process `L_{(i,s,v)}`, probability mass function `y_{(i,s,v)}^j`, tail
probabilities `x_{(i,s,v)}^k`, probability generating function `φ_{(i,s,v)}(z)`, factorial
moments `m_{(i,s,v)}^k`, first-step linear systems, analyticity around `z = 1`, and `k`-th
derivative identity at `z = 1`, following Section 3 of María Jesús Lopez-Herrero and Diana Taipe,
*Disease Incidence in a Stochastic SVIRS Model with Waning Immunity* (`arXiv:2410.14883v3`).

## Main declarations

* `Papers.«arxiv-2410.14883».svirsUnifMatrix`, `Papers.«arxiv-2410.14883».svirsUnifKernel`,
  `Papers.«arxiv-2410.14883».isStochasticMatrix_svirsUnifMatrix`,
  `Papers.«arxiv-2410.14883».svirsUnifKernel_apply_singleton`: uniformized transition matrix
  `P_Λ = I + Λ⁻¹ Q` and associated Markov kernel on `SVIRSState N`.
* `Papers.«arxiv-2410.14883».diseaseFreeSet`, `Papers.«arxiv-2410.14883».isClosed_diseaseFreeSet`,
  `Papers.«arxiv-2410.14883».reachable_diseaseFreeSet`,
  `Papers.«arxiv-2410.14883».outbreakHittingTime`,
  `Papers.«arxiv-2410.14883».markovChainLaw_outbreakHittingTime_gt_mul_le`,
  `Papers.«arxiv-2410.14883».ae_outbreakHittingTime_lt_top`,
  `Papers.«arxiv-2410.14883».integrable_pow_outbreakHittingTime`: disease-free level `S(0)`,
  closedness and `i`-step reachability under `svirsUnifKernel`, geometric tail decay, almost-sure
  finiteness, and polynomial moment integrability of the outbreak hitting time.
* `Papers.«arxiv-2410.14883».outbreakNewInfections`,
  `Papers.«arxiv-2410.14883».outbreakNewInfections_shift`,
  `Papers.«arxiv-2410.14883».integrable_pow_outbreakNewInfections`,
  `Papers.«arxiv-2410.14883».integrable_descFactorial_outbreakNewInfections`: outbreak
  new-infection counting process `L_{(i,s,v)}` along uniformized sample paths.
* `Papers.«arxiv-2410.14883».outbreakMassProb`, `Papers.«arxiv-2410.14883».outbreakTailProb`,
  `Papers.«arxiv-2410.14883».outbreakPGF`, `Papers.«arxiv-2410.14883».outbreakFactorialMoment`:
  probability mass function `y_{(i,s,v)}^j`, tail probabilities `x_{(i,s,v)}^k`, probability
  generating function `φ_{(i,s,v)}(z)`, and factorial moments `m_{(i,s,v)}^k`, together with
  boundary identities on `S(0)` and at `z = 1` / `k = 0`.
* `Papers.«arxiv-2410.14883».outbreakTailProb_firstStep`,
  `Papers.«arxiv-2410.14883».outbreakPGF_firstStep`,
  `Papers.«arxiv-2410.14883».outbreakFactorialMoment_firstStep`: first-step linear equations for
  tail probabilities, probability generating functions, and factorial moments.
* `Papers.«arxiv-2410.14883».hasSum_outbreakPGF_of_norm_lt`,
  `Papers.«arxiv-2410.14883».analyticAt_outbreakPGF_one`,
  `Papers.«arxiv-2410.14883».outbreakFactorialMoment_eq_iteratedDeriv_outbreakPGF`: power-series
  representation of `φ_{(i,s,v)}` on a disk of radius `R > 1`, analyticity at `z = 1`, and the
  `k`-th derivative identity `m_{(i,s,v)}^k = φ_{(i,s,v)}^{(k)}(1)`.

## Source correspondence

* `Eurocast24LH_DT.tex` (`arXiv:2410.14883v3`), Section 3:
  - Outbreak duration and disease-free level `S(0)`: `diseaseFreeSet`, `outbreakHittingTime`.
  - Auxiliary new-infection variables `L_{(i,s,v)}` and eq. `(\ref{L1})`:
    `outbreakNewInfections`, `outbreakTailProb_totalIncidence`.
  - Mass function `y_{(i,s,v)}^j`, PGF `φ_{(i,s,v)}(z)`, factorial moments `m_{(i,s,v)}^k`, and
    boundary conditions `(\ref{phi0})`–`(\ref{m1})`: `outbreakMassProb`, `outbreakPGF`,
    `outbreakFactorialMoment`, `outbreakPGF_of_i_eq_zero`, `outbreakFactorialMoment_of_i_eq_zero`.
  - Tail probabilities `x_{(i,s,v)}^k`, boundary conditions `(\ref{tp0})`–`(\ref{tp1})`, and
    first-step equations `(\ref{pri})`–`(\ref{prN})` of Theorem `\ref{Teor1}`:
    `outbreakTailProb`, `outbreakTailProb_zero`, `outbreakTailProb_of_i_eq_zero`,
    `outbreakTailProb_firstStep`, `outbreakTailProb_firstStep_top`.
  - First-step equation `(\ref{eqphi})` for `φ_{(i,s,v)}(z)`, identity
    `m_{(i,s,v)}^k = (∂^k φ_{(i,s,v)} / ∂z^k)|_{z=1}`, and first-step equation `(\ref{momat})` of
    Theorem `\ref{Tmo}`: `outbreakPGF_firstStep`, `hasSum_outbreakPGF_of_norm_lt`,
    `analyticAt_outbreakPGF_one`, `outbreakFactorialMoment_eq_iteratedDeriv_outbreakPGF`,
    `outbreakFactorialMoment_firstStep`.
-/

@[expose] public section

namespace Papers.arxiv_2410_14883

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Uniformized Markov Chain and Disease-Free Level `S(0)` -/

/-- Uniformized discrete-time transition matrix `P_Λ = I + Λ⁻¹ Q` of the SVIRS CTMC at
clock rate `Λ`. -/
noncomputable def svirsUnifMatrix (N : ℕ) (rates : SVIRSRates) (Λ : ℝ) :
    Matrix (SVIRSState N) (SVIRSState N) ℝ :=
  Matrix.uniformizedChain (svirsGenerator N rates) Λ

/-- Definitional expansion of `svirsUnifMatrix`. -/
theorem svirsUnifMatrix_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ) :
    svirsUnifMatrix N rates Λ = Matrix.uniformizedChain (svirsGenerator N rates) Λ := rfl

/-- Entrywise evaluation of `svirsUnifMatrix`. -/
@[simp, grind =]
theorem svirsUnifMatrix_apply (N : ℕ) (rates : SVIRSRates) (Λ : ℝ) (x y : SVIRSState N) :
    svirsUnifMatrix N rates Λ x y = Matrix.uniformizedChain (svirsGenerator N rates) Λ x y := rfl

/-- Diagonal entry of `svirsUnifMatrix`: equals `1 + Λ⁻¹ * (-sojournRate rates x)`. -/
theorem svirsUnifMatrix_diag (N : ℕ) (rates : SVIRSRates) (Λ : ℝ) (x : SVIRSState N) :
    svirsUnifMatrix N rates Λ x x = 1 + Λ⁻¹ * (-sojournRate rates x) := by
  rw [svirsUnifMatrix_apply, Matrix.uniformizedChain_diag, svirsGenerator_apply, svirsRate_diag]

/-- Off-diagonal entry of `svirsUnifMatrix`: equals `Λ⁻¹ * svirsRate rates x y` for `x ≠ y`. -/
theorem svirsUnifMatrix_of_ne (N : ℕ) (rates : SVIRSRates) (Λ : ℝ) {x y : SVIRSState N}
    (hxy : x ≠ y) :
    svirsUnifMatrix N rates Λ x y = Λ⁻¹ * svirsRate rates x y := by
  rw [svirsUnifMatrix_apply, Matrix.uniformizedChain_of_ne _ _ hxy, svirsGenerator_apply]

private lemma uniformization_rate_pos {N : ℕ} {rates : SVIRSRates} {Λ : ℝ}
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) : 0 < Λ :=
  (sojournRate_nonneg rates default).trans_lt (hbound default)

/-- When `Λ` strictly dominates every state sojourn rate, `svirsUnifMatrix N rates Λ` is a
row-stochastic matrix. -/
theorem isStochasticMatrix_svirsUnifMatrix (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    IsStochasticMatrix (svirsUnifMatrix N rates Λ) :=
  Matrix.isStochasticMatrix_uniformizedChain (isMarkovGenerator_svirsGenerator N rates)
    (uniformization_rate_pos hbound) fun x ↦ by
      rw [departureRate_svirsGenerator]; exact (hbound x).le

/-- Uniformized discrete-time Markov kernel on `SVIRSState N` at clock rate `Λ` strictly
dominating all state sojourn rates. -/
noncomputable def svirsUnifKernel (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    Kernel (SVIRSState N) (SVIRSState N) :=
  Matrix.rowStochastic.toKernel
    (isStochasticMatrix_svirsUnifMatrix N rates Λ hbound).toRowStochastic

/-- Definitional expansion of `svirsUnifKernel`. -/
theorem svirsUnifKernel_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    svirsUnifKernel N rates Λ hbound =
      Matrix.rowStochastic.toKernel
        (isStochasticMatrix_svirsUnifMatrix N rates Λ hbound).toRowStochastic := rfl

/-- Markov-kernel instance for `svirsUnifKernel`. -/
instance (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    IsMarkovKernel (svirsUnifKernel N rates Λ hbound) :=
  Matrix.rowStochastic.instIsMarkovKernelToKernel _

/-- Singleton transition probability of `svirsUnifKernel`. -/
@[simp, grind =]
theorem svirsUnifKernel_apply_singleton (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x y : SVIRSState N) :
    svirsUnifKernel N rates Λ hbound x {y} = ENNReal.ofReal (svirsUnifMatrix N rates Λ x y) := by
  rw [svirsUnifKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]

/-- Multi-step singleton transition probability of `(svirsUnifKernel N rates Λ hbound) ^ n`. -/
theorem svirsUnifKernel_pow_apply_singleton (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (n : ℕ) (x y : SVIRSState N) :
    ((svirsUnifKernel N rates Λ hbound) ^ n) x {y} =
      ENNReal.ofReal ((svirsUnifMatrix N rates Λ ^ n) x y) := by
  rw [svirsUnifKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
    SubmonoidClass.coe_pow, IsStochasticMatrix.coe_toRowStochastic_pow_apply]

/-- Strict positivity equivalence for one-step singleton transition probabilities. -/
theorem svirsUnifKernel_apply_singleton_pos_iff (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x y : SVIRSState N) :
    0 < svirsUnifKernel N rates Λ hbound x {y} ↔ 0 < svirsUnifMatrix N rates Λ x y := by
  rw [svirsUnifKernel_apply_singleton, ENNReal.ofReal_pos]

/-- Strict positivity equivalence for `n`-step singleton transition probabilities. -/
theorem svirsUnifKernel_pow_apply_singleton_pos_iff (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (n : ℕ) (x y : SVIRSState N) :
    0 < ((svirsUnifKernel N rates Λ hbound) ^ n) x {y} ↔
      0 < (svirsUnifMatrix N rates Λ ^ n) x y := by
  rw [svirsUnifKernel_pow_apply_singleton, ENNReal.ofReal_pos]

/-- Disease-free level `S(0) = {(0, s, v) : s + v ≤ N}` where no infectious individuals remain
and an epidemic outbreak terminates. -/
def diseaseFreeSet (N : ℕ) : Set (SVIRSState N) := {x | x.i = 0}

/-- Definitional expansion of `diseaseFreeSet`. -/
theorem diseaseFreeSet_def (N : ℕ) : diseaseFreeSet N = {x : SVIRSState N | x.i = 0} := rfl

/-- Decidable membership in `diseaseFreeSet N`. -/
instance (N : ℕ) : DecidablePred (· ∈ diseaseFreeSet N) :=
  fun x ↦ inferInstanceAs (Decidable (x.i = 0))

/-- Membership characterization of `diseaseFreeSet N`. -/
@[simp, grind =]
theorem mem_diseaseFreeSet_iff {N : ℕ} (x : SVIRSState N) :
    x ∈ diseaseFreeSet N ↔ x.i = 0 := Iff.rfl

/-- Every absorbing state belongs to the disease-free level `diseaseFreeSet N`. -/
theorem absorbingSet_subset_diseaseFreeSet (N : ℕ) : absorbingSet N ⊆ diseaseFreeSet N :=
  fun x hx ↦ ((mem_absorbingSet_iff x).mp hx).1

/-- Measurability of `diseaseFreeSet N`. -/
theorem measurableSet_diseaseFreeSet (N : ℕ) : MeasurableSet (diseaseFreeSet N) :=
  MeasurableSet.of_discrete

/-- Closedness of `diseaseFreeSet N` under `svirsUnifKernel`: no step from `S(0)` enters
`S(0)ᶜ`. -/
theorem isClosed_diseaseFreeSet (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    ∀ x ∈ diseaseFreeSet N, svirsUnifKernel N rates Λ hbound x (diseaseFreeSet N)ᶜ = 0 := by
  intro x hx
  rw [mem_diseaseFreeSet_iff] at hx
  rw [measure_null_iff_singleton (Set.to_countable (diseaseFreeSet N)ᶜ)]
  intro y hy
  rw [Set.mem_compl_iff, mem_diseaseFreeSet_iff] at hy
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  rw [svirsUnifKernel_apply_singleton, svirsUnifMatrix_of_ne N rates Λ hxy,
    svirsRate_eq_zero_of_i_eq_zero rates hx hy, mul_zero, ENNReal.ofReal_zero]

/-- `Kernel.IsClosedSet` form of `isClosed_diseaseFreeSet`. -/
theorem isClosedSet_diseaseFreeSet (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    (svirsUnifKernel N rates Λ hbound).IsClosedSet (diseaseFreeSet N) :=
  (Kernel.isClosedSet_def _ _).mpr (isClosed_diseaseFreeSet N rates Λ hbound)

private lemma svirsUnifKernel_pow_a3_chain_pos (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    ∀ (k : ℕ) (x : SVIRSState N) (hk : x.i = k),
      0 < ((svirsUnifKernel N rates Λ hbound) ^ k) x
        {⟨0, x.s, x.v, by have := x.sum_le; omega⟩}
  | 0, x, hk => by
    have hx0 : x = ⟨0, x.s, x.v, by have := x.sum_le; omega⟩ := SVIRSState.ext hk rfl rfl
    rw [← hx0, show ((svirsUnifKernel N rates Λ hbound) ^ 0) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton_iff.mpr rfl)]
    exact zero_lt_one
  | k + 1, x, hk => by
    let y : SVIRSState N := ⟨k, x.s, x.v, by have := x.sum_le; omega⟩
    have hxy : x ≠ y := fun h ↦ by have := congrArg SVIRSState.i h; dsimp [y] at this; omega
    have hrate : svirsRate rates x y = rates.γ * x.i :=
      svirsRate_a3 rates (by dsimp [y]; omega) rfl rfl
    have h1 : 0 < ((svirsUnifKernel N rates Λ hbound) ^ 1) x {y} := by
      rw [pow_one, svirsUnifKernel_apply_singleton_pos_iff, svirsUnifMatrix_of_ne N rates Λ hxy,
        hrate]
      exact mul_pos (inv_pos.mpr (uniformization_rate_pos hbound))
        (mul_pos rates.γ_pos (Nat.cast_pos.mpr (by omega)))
    have ih := svirsUnifKernel_pow_a3_chain_pos N rates Λ hbound k y rfl
    have htarget : (⟨0, x.s, x.v, by have := x.sum_le; omega⟩ : SVIRSState N) =
        ⟨0, y.s, y.v, by have := y.sum_le; omega⟩ := rfl
    rw [htarget, show k + 1 = 1 + k by omega]
    exact Kernel.pow_add_apply_pos h1 ih

/-- Every state `x : SVIRSState N` reaches `diseaseFreeSet N` with positive probability in `x.i`
recovery steps. -/
theorem reachable_diseaseFreeSet (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    0 < ((svirsUnifKernel N rates Λ hbound) ^ x.i) x (diseaseFreeSet N) := by
  let z : SVIRSState N := ⟨0, x.s, x.v, by have := x.sum_le; omega⟩
  exact (svirsUnifKernel_pow_a3_chain_pos N rates Λ hbound x.i x rfl).trans_le
    (measure_mono (Set.singleton_subset_iff.mpr rfl))

/-- Existential reachability of `diseaseFreeSet N` from every state. -/
theorem exists_reachable_diseaseFreeSet (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    ∃ n : ℕ, 0 < ((svirsUnifKernel N rates Λ hbound) ^ n) x (diseaseFreeSet N) :=
  ⟨x.i, reachable_diseaseFreeSet N rates Λ hbound x⟩

/-! ### 2. Outbreak Stopping Time and Moment Integrability -/

/-- First hitting time `inf {n ≥ 0 : w n ∈ diseaseFreeSet N}` at which the uniformized chain
enters the disease-free level `S(0)` and the outbreak terminates. -/
noncomputable def outbreakHittingTime (N : ℕ) (w : ℕ → SVIRSState N) : ℕ∞ :=
  hittingAfter (fun n u ↦ u n) (diseaseFreeSet N) 0 w

/-- Definitional expansion of `outbreakHittingTime`. -/
theorem outbreakHittingTime_def (N : ℕ) (w : ℕ → SVIRSState N) :
    outbreakHittingTime N w = hittingAfter (fun n u ↦ u n) (diseaseFreeSet N) 0 w := rfl

/-- Measurability of `outbreakHittingTime N`. -/
theorem measurable_outbreakHittingTime (N : ℕ) : Measurable (outbreakHittingTime N) := by
  have hf : Measurable (hittingAfter (fun n (u : ℕ → SVIRSState N) ↦ u n)
      (diseaseFreeSet N) 0) :=
    ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ SVIRSState N)).isStoppingTime_hittingAfter
      (measurableSet_diseaseFreeSet N)).measurable'
  exact measurable_to_countable fun w ↦
    hf (@MeasurableSet.singleton (WithTop ℕ) _ _ (outbreakHittingTime N w))

/-- Measurability of `w ↦ ENat.toNat (outbreakHittingTime N w)`. -/
theorem measurable_toNat_outbreakHittingTime (N : ℕ) :
    Measurable (fun w ↦ ENat.toNat (outbreakHittingTime N w)) :=
  Measurable.of_discrete.comp (measurable_outbreakHittingTime N)

/-- If a path starts in `diseaseFreeSet N`, its outbreak hitting time is `0`. -/
theorem outbreakHittingTime_eq_zero_of_mem {N : ℕ} {w : ℕ → SVIRSState N}
    (hw : w 0 ∈ diseaseFreeSet N) : outbreakHittingTime N w = 0 :=
  le_antisymm (hittingAfter_le_of_mem (Nat.zero_le 0) hw) bot_le

/-- If a path starts in `diseaseFreeSet N`, the natural-number outbreak duration is `0`. -/
theorem toNat_outbreakHittingTime_eq_zero_of_mem {N : ℕ} {w : ℕ → SVIRSState N}
    (hw : w 0 ∈ diseaseFreeSet N) : ENat.toNat (outbreakHittingTime N w) = 0 := by
  rw [outbreakHittingTime_eq_zero_of_mem hw, ENat.toNat_zero]

/-- One-step shift recurrence for `outbreakHittingTime` when `0 < (w 0).i`. -/
theorem outbreakHittingTime_shift {N : ℕ} {w : ℕ → SVIRSState N} (hw0 : 0 < (w 0).i) :
    outbreakHittingTime N w = outbreakHittingTime N (shift (SVIRSState N) w) + 1 := by
  have hw0_not : w 0 ∉ diseaseFreeSet N := by rw [mem_diseaseFreeSet_iff]; omega
  set τ₁ := outbreakHittingTime N w
  set τ₂ := outbreakHittingTime N (shift (SVIRSState N) w)
  rcases eq_or_ne τ₂ ⊤ with htop | hne
  · rw [htop, top_add]
    have htop' : hittingAfter (fun n u ↦ u n) (diseaseFreeSet N) 0 (shift (SVIRSState N) w) = ⊤ :=
      htop
    rw [hittingAfter_eq_top_iff] at htop'
    change hittingAfter (fun n u ↦ u n) (diseaseFreeSet N) 0 w = (⊤ : WithTop ℕ)
    rw [hittingAfter_eq_top_iff]
    rintro (_ | j) _
    · exact hw0_not
    · simpa [shift_apply] using htop' j (Nat.zero_le j)
  · have hne' :
        hittingAfter (fun n u ↦ u n) (diseaseFreeSet N) 0 (shift (SVIRSState N) w) ≠ ⊤ := hne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne'
    obtain ⟨j, hj, hjA⟩ := hittingAfter_le_iff.mp hm.symm.le
    have hjA' : w (j + 1) ∈ diseaseFreeSet N := by simpa [shift_apply] using hjA
    have hτ₁_le : hittingAfter (fun n u ↦ u n) (diseaseFreeSet N) 0 w ≤ ((m + 1 : ℕ) : WithTop ℕ) :=
      (hittingAfter_le_of_mem (Nat.zero_le (j + 1)) hjA').trans
        (WithTop.coe_le_coe.mpr (Nat.add_le_add_right hj.2 1))
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hτ₁_le)
    obtain ⟨k, hk, hkA⟩ := hittingAfter_le_iff.mp hn.symm.le
    rcases k with _ | j'
    · exact False.elim (hw0_not hkA)
    · have hj'A : shift (SVIRSState N) w j' ∈ diseaseFreeSet N := by simpa [shift_apply] using hkA
      have hm_enat : ((m : ℕ) : ℕ∞) = τ₂ := hm
      have hn_enat : ((n : ℕ) : ℕ∞) = τ₁ := hn
      have hτ₂_le : τ₂ ≤ (j' : ℕ∞) := hittingAfter_le_of_mem (Nat.zero_le j') hj'A
      rw [← hm_enat, Nat.cast_le] at hτ₂_le
      have hmn : ((m + 1 : ℕ) : ℕ∞) ≤ τ₁ := by
        rw [← hn_enat, Nat.cast_le]; exact (Nat.add_le_add_right hτ₂_le 1).trans hk.2
      have hτ₁_enat : τ₁ ≤ ((m + 1 : ℕ) : ℕ∞) := hτ₁_le
      exact le_antisymm (hτ₁_enat.trans_eq (by rw [← hm_enat]; rfl))
        ((by rw [← hm_enat]; rfl : τ₂ + 1 = ((m + 1 : ℕ) : ℕ∞)).trans_le hmn)

/-- Natural-number shift identity for `ENat.toNat (outbreakHittingTime N w)` when `0 < (w 0).i`
and `outbreakHittingTime N w < ⊤`. -/
theorem toNat_outbreakHittingTime_shift {N : ℕ} {w : ℕ → SVIRSState N}
    (hw0 : 0 < (w 0).i) (htop : outbreakHittingTime N w < ⊤) :
    ENat.toNat (outbreakHittingTime N w) =
      ENat.toNat (outbreakHittingTime N (shift (SVIRSState N) w)) + 1 := by
  have hshift := outbreakHittingTime_shift hw0
  cases hm : outbreakHittingTime N (shift (SVIRSState N) w) with
  | top => rw [hm, top_add] at hshift; exact absurd hshift htop.ne
  | coe m => rw [hshift, hm]; rfl

/-- Geometric tail bound for `outbreakHittingTime N`: there exist `M > 0` and `p₀ ∈ (0, 1]` such
that the probability of exceeding `k * M` steps is at most `(1 - p₀) ^ k` from every state. -/
theorem markovChainLaw_outbreakHittingTime_gt_mul_le (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    ∃ M : ℕ, 0 < M ∧ ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧
      ∀ (x : SVIRSState N) (k : ℕ),
        markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)
          {w | (k * M : ℕ∞) < outbreakHittingTime N w} ≤ ENNReal.ofReal ((1 - p₀) ^ k) := by
  obtain ⟨M, hM, p₀, hp₀, hp₁, hstep⟩ := Kernel.exists_uniform_step_pos_of_isClosed
    (svirsUnifKernel N rates Λ hbound) (measurableSet_diseaseFreeSet N)
    (isClosed_diseaseFreeSet N rates Λ hbound) (exists_reachable_diseaseFreeSet N rates Λ hbound)
  exact ⟨M, hM, p₀, hp₀, hp₁, fun x k ↦ Kernel.markovChainLaw_hittingAfter_gt_mul_le
    (svirsUnifKernel N rates Λ hbound) (measurableSet_diseaseFreeSet N) hp₀.le hp₁ hstep x k⟩

/-- Almost-sure finiteness of `outbreakHittingTime N` from every starting state `x`. -/
theorem ae_outbreakHittingTime_lt_top (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound),
      outbreakHittingTime N w < ⊤ :=
  (Kernel.ae_hittingAfter_ne_top_of_finite (svirsUnifKernel N rates Λ hbound)
    (measurableSet_diseaseFreeSet N) (exists_reachable_diseaseFreeSet N rates Λ hbound)
    (Measure.dirac x)).mono fun _ hw ↦ lt_top_iff_ne_top.mpr hw

/-- Polynomial moment integrability of `ENat.toNat (outbreakHittingTime N w)` for every order
`r : ℕ` and every starting state `x`. -/
theorem integrable_pow_outbreakHittingTime (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (r : ℕ) :
    Integrable (fun w ↦ (ENat.toNat (outbreakHittingTime N w) : ℝ) ^ r)
      (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) :=
  Kernel.integrable_pow_hittingAfter_of_finite (svirsUnifKernel N rates Λ hbound)
    (measurableSet_diseaseFreeSet N) (isClosed_diseaseFreeSet N rates Λ hbound)
    (exists_reachable_diseaseFreeSet N rates Λ hbound) (Measure.dirac x) r

/-! ### 3. Outbreak New-Infection Counting Process and Probabilistic Descriptors -/

/-- Number of new infections `L_{(i,s,v)}` occurring before the uniformized chain hits the
disease-free set `S(0)`: counts steps `n < outbreakHittingTime N w` where the infectious count
increases by `1` (events `a₁` and `a₂`). -/
noncomputable def outbreakNewInfections (N : ℕ) (w : ℕ → SVIRSState N) : ℕ :=
  ∑ n ∈ Finset.range (ENat.toNat (outbreakHittingTime N w)),
    if (w (n + 1)).i = (w n).i + 1 then 1 else 0

/-- Definitional expansion of `outbreakNewInfections`. -/
theorem outbreakNewInfections_def (N : ℕ) (w : ℕ → SVIRSState N) :
    outbreakNewInfections N w =
      ∑ n ∈ Finset.range (ENat.toNat (outbreakHittingTime N w)),
        if (w (n + 1)).i = (w n).i + 1 then 1 else 0 := rfl

/-- The new-infection count never exceeds the natural-number outbreak hitting time. -/
theorem outbreakNewInfections_le_toNat_outbreakHittingTime (N : ℕ) (w : ℕ → SVIRSState N) :
    outbreakNewInfections N w ≤ ENat.toNat (outbreakHittingTime N w) := by
  rw [outbreakNewInfections_def]
  calc ∑ n ∈ Finset.range (ENat.toNat (outbreakHittingTime N w)),
        (if (w (n + 1)).i = (w n).i + 1 then 1 else 0)
      ≤ ∑ _ ∈ Finset.range (ENat.toNat (outbreakHittingTime N w)), 1 :=
        Finset.sum_le_sum fun n _ ↦ by split_ifs <;> omega
    _ = ENat.toNat (outbreakHittingTime N w) := by simp

/-- Measurability of `outbreakNewInfections N`. -/
theorem measurable_outbreakNewInfections (N : ℕ) : Measurable (outbreakNewInfections N) := by
  let g : ℕ → (ℕ → SVIRSState N) → ℕ := fun m w ↦
    ∑ n ∈ Finset.range m, if (w (n + 1)).i = (w n).i + 1 then 1 else 0
  have hg : ∀ m : ℕ, Measurable (g m) := fun m ↦
    Finset.measurable_fun_sum (Finset.range m) fun n _ ↦
      Measurable.ite
        (measurableSet_eq_fun
          ((Measurable.of_discrete (f := SVIRSState.i)).comp
            (measurable_pi_apply (n + 1) : Measurable fun w : ℕ → SVIRSState N ↦ w (n + 1)))
          ((Measurable.of_discrete (f := fun s : SVIRSState N ↦ s.i + 1)).comp
            (measurable_pi_apply n : Measurable fun w : ℕ → SVIRSState N ↦ w n)))
        measurable_const measurable_const
  refine measurable_to_countable fun w₀ ↦ ?_
  have hpre : outbreakNewInfections N ⁻¹' {outbreakNewInfections N w₀} =
      ⋃ m : ℕ, ((fun w ↦ ENat.toNat (outbreakHittingTime N w)) ⁻¹' {m}) ∩
        (g m ⁻¹' {outbreakNewInfections N w₀}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
      outbreakNewInfections_def, g]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ ↦ hm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    ((measurable_toNat_outbreakHittingTime N) (measurableSet_singleton m)).inter
      ((hg m) (measurableSet_singleton _))

/-- Starting in the disease-free set `S(0)` yields `0` new infections. -/
theorem outbreakNewInfections_eq_zero_of_i_eq_zero {N : ℕ} {w : ℕ → SVIRSState N}
    (hw : w 0 ∈ diseaseFreeSet N) : outbreakNewInfections N w = 0 := by
  rw [outbreakNewInfections_def, toNat_outbreakHittingTime_eq_zero_of_mem hw, Finset.range_zero,
    Finset.sum_empty]

/-- One-step shift decomposition of `outbreakNewInfections` on paths with `0 < (w 0).i` and finite
hitting time. -/
theorem outbreakNewInfections_shift {N : ℕ} {w : ℕ → SVIRSState N}
    (hw0 : 0 < (w 0).i) (htop : outbreakHittingTime N w < ⊤) :
    outbreakNewInfections N w =
      (if (w 1).i = (w 0).i + 1 then 1 else 0) +
        outbreakNewInfections N (shift (SVIRSState N) w) := by
  rw [outbreakNewInfections_def, toNat_outbreakHittingTime_shift hw0 htop,
    Finset.sum_range_succ', add_comm]
  rfl

/-- Almost-sure one-step shift decomposition of `outbreakNewInfections` under `markovChainLaw`. -/
theorem ae_outbreakNewInfections_shift (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound),
      0 < (w 0).i →
        outbreakNewInfections N w =
          (if (w 1).i = (w 0).i + 1 then 1 else 0) +
            outbreakNewInfections N (shift (SVIRSState N) w) :=
  (ae_outbreakHittingTime_lt_top N rates Λ hbound x).mono fun _ htop hw0 ↦
    outbreakNewInfections_shift hw0 htop

/-- Integrability of all polynomial moments `(outbreakNewInfections N w : ℝ) ^ r` under
`markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)`. -/
theorem integrable_pow_outbreakNewInfections (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (r : ℕ) :
    Integrable (fun w ↦ (outbreakNewInfections N w : ℝ) ^ r)
      (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) := by
  have hm : AEStronglyMeasurable (fun w ↦ (outbreakNewInfections N w : ℝ) ^ r)
      (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) :=
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ r)).comp
      (measurable_outbreakNewInfections N)).aestronglyMeasurable
  refine Kernel.integrable_of_le_pow_hittingAfter (svirsUnifKernel N rates Λ hbound)
    (measurableSet_diseaseFreeSet N) (isClosed_diseaseFreeSet N rates Λ hbound)
    (exists_reachable_diseaseFreeSet N rates Λ hbound) (Measure.dirac x) hm (C := 1) (r := r)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) r), one_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (outbreakNewInfections_le_toNat_outbreakHittingTime N w)) r

private lemma descFactorial_le_pow (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le n k) ih

/-- Integrability of all descending factorial moments
`((outbreakNewInfections N w).descFactorial k : ℝ)` under
`markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)`. -/
theorem integrable_descFactorial_outbreakNewInfections (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    Integrable (fun w ↦ ((outbreakNewInfections N w).descFactorial k : ℝ))
      (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) := by
  have hm : AEStronglyMeasurable (fun w ↦ ((outbreakNewInfections N w).descFactorial k : ℝ))
      (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) :=
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n.descFactorial k : ℝ))).comp
      (measurable_outbreakNewInfections N)).aestronglyMeasurable
  refine Kernel.integrable_of_le_pow_hittingAfter (svirsUnifKernel N rates Λ hbound)
    (measurableSet_diseaseFreeSet N) (isClosed_diseaseFreeSet N rates Λ hbound)
    (exists_reachable_diseaseFreeSet N rates Λ hbound) (Measure.dirac x) hm (C := 1) (r := k)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  change ((outbreakNewInfections N w).descFactorial k : ℝ) ≤
    (ENat.toNat (outbreakHittingTime N w) : ℝ) ^ k
  rw [← Nat.cast_pow]
  exact (Nat.cast_le (α := ℝ)).mpr ((descFactorial_le_pow _ k).trans
    (Nat.pow_le_pow_left (outbreakNewInfections_le_toNat_outbreakHittingTime N w) k))

/-- Probability mass function `y_{(i,s,v)}^j = P(L_{(i,s,v)} = j)` of the outbreak new-infection
count started from state `x : SVIRSState N`. -/
noncomputable def outbreakMassProb (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (j : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac x)
    (svirsUnifKernel N rates Λ hbound)).real {w | outbreakNewInfections N w = j}

/-- Definitional expansion of `outbreakMassProb`. -/
theorem outbreakMassProb_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (j : ℕ) :
    outbreakMassProb N rates Λ hbound x j = (markovChainLaw (Measure.dirac x)
      (svirsUnifKernel N rates Λ hbound)).real {w | outbreakNewInfections N w = j} := rfl

/-- Nonnegativity of `outbreakMassProb`. -/
theorem outbreakMassProb_nonneg (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (j : ℕ) :
    0 ≤ outbreakMassProb N rates Λ hbound x j := measureReal_nonneg

/-- Upper bound `outbreakMassProb N rates Λ hbound x j ≤ 1`. -/
theorem outbreakMassProb_le_one (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (j : ℕ) :
    outbreakMassProb N rates Λ hbound x j ≤ 1 := measureReal_le_one

private lemma ae_outbreakNewInfections_eq_zero_of_i_eq_zero {N : ℕ} (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {x : SVIRSState N} (hx : x.i = 0) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound),
      outbreakNewInfections N w = 0 :=
  (markovChainLaw_dirac_ae_apply_zero (svirsUnifKernel N rates Λ hbound) x).mono fun w hw ↦
    outbreakNewInfections_eq_zero_of_i_eq_zero (by rw [mem_diseaseFreeSet_iff, hw, hx])

/-- Boundary value of `outbreakMassProb` on the disease-free set `S(0)`: `y_{(0,s,v)}^j = δ_{0,j}`.
-/
theorem outbreakMassProb_of_i_eq_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {x : SVIRSState N} (hx : x.i = 0)
    (j : ℕ) :
    outbreakMassProb N rates Λ hbound x j = if j = 0 then 1 else 0 := by
  let μ := markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)
  have hae := ae_outbreakNewInfections_eq_zero_of_i_eq_zero rates Λ hbound hx
  rw [outbreakMassProb_def]
  split_ifs with hj
  · subst hj
    rw [MeasureTheory.measureReal_congr (hae.mono fun w hw ↦ by simp [hw] :
        {w : ℕ → SVIRSState N | outbreakNewInfections N w = 0} =ᵐ[μ] Set.univ),
      MeasureTheory.probReal_univ]
  · rw [MeasureTheory.measureReal_congr (hae.mono fun w hw ↦ by simp [hw, Ne.symm hj] :
        {w : ℕ → SVIRSState N | outbreakNewInfections N w = j} =ᵐ[μ] (∅ : Set _)),
      MeasureTheory.measureReal_empty]

/-- Tail probability `x_{(i,s,v)}^k = P(L_{(i,s,v)} ≥ k)` of observing at least `k` new
infections in the remainder of an outbreak started from state `x : SVIRSState N`. -/
noncomputable def outbreakTailProb (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac x)
    (svirsUnifKernel N rates Λ hbound)).real {w | k ≤ outbreakNewInfections N w}

/-- Definitional expansion of `outbreakTailProb`. -/
theorem outbreakTailProb_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    outbreakTailProb N rates Λ hbound x k = (markovChainLaw (Measure.dirac x)
      (svirsUnifKernel N rates Λ hbound)).real {w | k ≤ outbreakNewInfections N w} := rfl

/-- Nonnegativity of `outbreakTailProb`. -/
theorem outbreakTailProb_nonneg (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    0 ≤ outbreakTailProb N rates Λ hbound x k := measureReal_nonneg

/-- Upper bound `outbreakTailProb N rates Λ hbound x k ≤ 1`. -/
theorem outbreakTailProb_le_one (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    outbreakTailProb N rates Λ hbound x k ≤ 1 := measureReal_le_one

/-- Zero-order tail probability: `x_{(i,s,v)}^0 = 1` for every state `x : SVIRSState N`. -/
theorem outbreakTailProb_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    outbreakTailProb N rates Λ hbound x 0 = 1 := by
  rw [outbreakTailProb_def, show {w : ℕ → SVIRSState N | 0 ≤ outbreakNewInfections N w} = Set.univ
    from Set.eq_univ_of_forall fun _ ↦ Nat.zero_le _, MeasureTheory.probReal_univ]

/-- Decomposition of tail probabilities: `x_{(i,s,v)}^j = y_{(i,s,v)}^j + x_{(i,s,v)}^{j+1}`. -/
theorem outbreakTailProb_eq_add_succ (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (j : ℕ) :
    outbreakTailProb N rates Λ hbound x j =
      outbreakMassProb N rates Λ hbound x j + outbreakTailProb N rates Λ hbound x (j + 1) := by
  have hm₂ : MeasurableSet {w : ℕ → SVIRSState N | j + 1 ≤ outbreakNewInfections N w} :=
    measurableSet_le measurable_const (measurable_outbreakNewInfections N)
  have hdisj : Disjoint {w : ℕ → SVIRSState N | outbreakNewInfections N w = j}
      {w : ℕ → SVIRSState N | j + 1 ≤ outbreakNewInfections N w} :=
    Set.disjoint_left.mpr fun w h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have hunion : {w : ℕ → SVIRSState N | j ≤ outbreakNewInfections N w} =
      {w : ℕ → SVIRSState N | outbreakNewInfections N w = j} ∪
        {w : ℕ → SVIRSState N | j + 1 ≤ outbreakNewInfections N w} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  rw [outbreakTailProb_def, outbreakMassProb_def, outbreakTailProb_def, hunion,
    MeasureTheory.measureReal_union hdisj hm₂]

/-- Mass probability as the difference of consecutive tail probabilities:
`y_{(i,s,v)}^j = x_{(i,s,v)}^j - x_{(i,s,v)}^{j+1}`. -/
theorem outbreakTailProb_succ_eq_sub (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (j : ℕ) :
    outbreakMassProb N rates Λ hbound x j = outbreakTailProb N rates Λ hbound x j -
      outbreakTailProb N rates Λ hbound x (j + 1) := by
  linarith [outbreakTailProb_eq_add_succ N rates Λ hbound x j]

/-- Boundary value of `outbreakTailProb` on the disease-free set `S(0)`: `x_{(0,s,v)}^k = 0` for
`0 < k`. -/
theorem outbreakTailProb_of_i_eq_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {x : SVIRSState N} (hx : x.i = 0)
    {k : ℕ} (hk : 0 < k) : outbreakTailProb N rates Λ hbound x k = 0 := by
  have hae := ae_outbreakNewInfections_eq_zero_of_i_eq_zero rates Λ hbound hx
  have hset : {w : ℕ → SVIRSState N | k ≤ outbreakNewInfections N w} =ᵐ[
      markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)] (∅ : Set _) :=
    hae.mono fun w hw ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, hw]
      exact iff_false_intro (Nat.not_le.mpr hk)
  rw [outbreakTailProb_def, MeasureTheory.measureReal_congr hset, MeasureTheory.measureReal_empty]

/-- Total outbreak incidence relation `P(1 + L_{(1,s₀,v₀)} ≥ k) = x_{(1,s₀,v₀)}^{k-1}` for
`1 ≤ k`. -/
theorem outbreakTailProb_totalIncidence (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N)
    {k : ℕ} (hk : 1 ≤ k) :
    (markovChainLaw (Measure.dirac x₀)
      (svirsUnifKernel N rates Λ hbound)).real {w | k ≤ 1 + outbreakNewInfections N w} =
      outbreakTailProb N rates Λ hbound x₀ (k - 1) := by
  rw [outbreakTailProb_def]; congr 1; ext w; simp only [Set.mem_ofPred_eq]; omega

/-- Probability generating function `φ_{(i,s,v)}(z) = E[z^{L_{(i,s,v)}}]` of the outbreak
new-infection count started from state `x : SVIRSState N`. -/
noncomputable def outbreakPGF (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (z : ℂ) : ℂ :=
  ∫ w, z ^ outbreakNewInfections N w
    ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)

/-- Definitional expansion of `outbreakPGF`. -/
theorem outbreakPGF_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (z : ℂ) :
    outbreakPGF N rates Λ hbound x z = ∫ w, z ^ outbreakNewInfections N w
      ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound) := rfl

/-- Boundary value of `outbreakPGF` on the disease-free set `S(0)`: `φ_{(0,s,v)}(z) = 1` for all
`z : ℂ`. -/
theorem outbreakPGF_of_i_eq_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {x : SVIRSState N} (hx : x.i = 0)
    (z : ℂ) : outbreakPGF N rates Λ hbound x z = 1 := by
  have hae : (fun w ↦ z ^ outbreakNewInfections N w) =ᵐ[
      markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)] fun _ ↦ (1 : ℂ) :=
    (ae_outbreakNewInfections_eq_zero_of_i_eq_zero rates Λ hbound hx).mono fun w hw ↦ by
      dsimp only; rw [hw, pow_zero]
  rw [outbreakPGF_def, integral_congr_ae hae, integral_const,
    MeasureTheory.probReal_univ, one_smul]

/-- Value of `outbreakPGF` at `z = 1`: `φ_{(i,s,v)}(1) = 1` for every state `x : SVIRSState N`. -/
theorem outbreakPGF_one (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    outbreakPGF N rates Λ hbound x 1 = 1 := by
  rw [outbreakPGF_def]; simp only [one_pow, integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Norm bound `‖φ_{(i,s,v)}(z)‖ ≤ 1` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem norm_outbreakPGF_le_one (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖outbreakPGF N rates Λ hbound x z‖ ≤ 1 := by
  rw [outbreakPGF_def]
  calc ‖∫ w, z ^ outbreakNewInfections N w
          ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)‖
      ≤ ∫ w, ‖z ^ outbreakNewInfections N w‖
          ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℕ → SVIRSState N, (1 : ℝ)
          ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const 1) (ae_of_all _ fun w ↦ ?_)
        dsimp only; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
    _ = 1 := by simp

/-- Factorial moment `m_{(i,s,v)}^k = E[L_{(i,s,v)} (L_{(i,s,v)} - 1) ⋯ (L_{(i,s,v)} - k + 1)]`
of order `k : ℕ` started from state `x : SVIRSState N`. -/
noncomputable def outbreakFactorialMoment (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) : ℝ :=
  ∫ w, ((outbreakNewInfections N w).descFactorial k : ℝ)
    ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)

/-- Definitional expansion of `outbreakFactorialMoment`. -/
theorem outbreakFactorialMoment_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    outbreakFactorialMoment N rates Λ hbound x k =
      ∫ w, ((outbreakNewInfections N w).descFactorial k : ℝ)
        ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound) := rfl

/-- Nonnegativity of `outbreakFactorialMoment`. -/
theorem outbreakFactorialMoment_nonneg (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    0 ≤ outbreakFactorialMoment N rates Λ hbound x k := integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Zero-order factorial moment: `m_{(i,s,v)}^0 = 1` for every state `x : SVIRSState N`. -/
theorem outbreakFactorialMoment_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    outbreakFactorialMoment N rates Λ hbound x 0 = 1 := by
  rw [outbreakFactorialMoment_def]
  simp only [Nat.descFactorial_zero, Nat.cast_one, integral_const,
    MeasureTheory.probReal_univ, smul_eq_mul, mul_one]

/-- Boundary value of `outbreakFactorialMoment` on the disease-free set `S(0)`:
`m_{(0,s,v)}^k = 0` for `0 < k`. -/
theorem outbreakFactorialMoment_of_i_eq_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {x : SVIRSState N} (hx : x.i = 0)
    {k : ℕ} (hk : 0 < k) : outbreakFactorialMoment N rates Λ hbound x k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hae : (fun w ↦ ((outbreakNewInfections N w).descFactorial (m + 1) : ℝ)) =ᵐ[
      markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)] fun _ ↦ (0 : ℝ) :=
    (ae_outbreakNewInfections_eq_zero_of_i_eq_zero rates Λ hbound hx).mono fun w hw ↦ by
      dsimp only; rw [hw, Nat.zero_descFactorial_succ, Nat.cast_zero]
  rw [outbreakFactorialMoment_def, integral_congr_ae hae, integral_zero]

/-- First-order factorial moment equals the expected number of new infections `E[L_{(i,s,v)}]`. -/
theorem outbreakFactorialMoment_one_eq_integral (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    outbreakFactorialMoment N rates Λ hbound x 1 = ∫ w, (outbreakNewInfections N w : ℝ)
      ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound) := by
  simp only [outbreakFactorialMoment_def, Nat.descFactorial_one]

/-! ### 4. First-Step Linear Systems -/

private lemma markovChainLaw_shift_one (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    (markovChainLaw (Measure.dirac x)
        (svirsUnifKernel N rates Λ hbound)).map (shift (SVIRSState N)) =
      markovChainLaw (svirsUnifKernel N rates Λ hbound x) (svirsUnifKernel N rates Λ hbound) := by
  have h := Measure.markovChainLaw_map_shift_iterate
    (Measure.dirac x) (svirsUnifKernel N rates Λ hbound) 1
  rw [Function.iterate_one, pow_one,
    Measure.dirac_bind (svirsUnifKernel N rates Λ hbound).measurable] at h
  exact h

private lemma integral_comp_outbreakNewInfections_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (N : ℕ) (rates : SVIRSRates) (Λ : ℝ) (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    {x : SVIRSState N} (hx : 0 < x.i) (Φ : ℕ → E)
    (hInt₀ : ∀ y : SVIRSState N, Integrable (fun u ↦ Φ (outbreakNewInfections N u))
      (markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)))
    (hInt₁ : ∀ y : SVIRSState N, Integrable (fun u ↦ Φ (1 + outbreakNewInfections N u))
      (markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound))) :
    (∫ w, Φ (outbreakNewInfections N w)
      ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) =
      ∑ y : SVIRSState N, svirsUnifMatrix N rates Λ x y •
        (if y.i = x.i + 1 then
          ∫ u, Φ (1 + outbreakNewInfections N u)
            ∂markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)
        else
          ∫ u, Φ (outbreakNewInfections N u)
            ∂markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) := by
  let κ := svirsUnifKernel N rates Λ hbound
  let law : SVIRSState N → Measure (ℕ → SVIRSState N) :=
    fun y ↦ markovChainLaw (Measure.dirac y) κ
  let H : (ℕ → SVIRSState N) → ℕ :=
    fun u ↦ (if (u 0).i = x.i + 1 then 1 else 0) + outbreakNewInfections N u
  have hH_meas : Measurable H :=
    (Measurable.of_discrete (f := fun p : SVIRSState N × ℕ ↦
      (if p.1.i = x.i + 1 then 1 else 0) + p.2)).comp
      ((measurable_pi_apply 0).prodMk (measurable_outbreakNewInfections N))
  have hΦH_meas : Measurable (fun u ↦ Φ (H u)) := measurable_from_top.comp hH_meas
  have hae_x : (fun w ↦ Φ (outbreakNewInfections N w)) =ᵐ[law x]
      fun w ↦ Φ (H (shift (SVIRSState N) w)) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x,
      ae_outbreakNewInfections_shift N rates Λ hbound x] with w hw0 hshift
    rw [hshift (hw0 ▸ hx)]
    simp only [H, shift_apply, Nat.zero_add, hw0]
  have hy_ae (y : SVIRSState N) :
      (fun u ↦ Φ (H u)) =ᵐ[law y]
        if y.i = x.i + 1 then fun u ↦ Φ (1 + outbreakNewInfections N u)
        else fun u ↦ Φ (outbreakNewInfections N u) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ y] with u hu0
    by_cases hy : y.i = x.i + 1
    · simp only [H, hu0, hy, ↓reduceIte]
    · simp only [H, hu0, hy, ↓reduceIte, zero_add]
  have hInt_H (y : SVIRSState N) : Integrable (fun u ↦ Φ (H u)) (law y) := by
    by_cases hy : y.i = x.i + 1
    · refine (hInt₁ y).congr (by filter_upwards [hy_ae y] with u hu; simpa [hy] using hu.symm)
    · refine (hInt₀ y).congr (by filter_upwards [hy_ae y] with u hu; simpa [hy] using hu.symm)
  have hint_H_eq (y : SVIRSState N) :
      (∫ u, Φ (H u) ∂law y) =
        if y.i = x.i + 1 then ∫ u, Φ (1 + outbreakNewInfections N u) ∂law y
        else ∫ u, Φ (outbreakNewInfections N u) ∂law y := by
    by_cases hy : y.i = x.i + 1
    · rw [ite_eq_left hy]; exact integral_congr_ae (by simpa [hy] using hy_ae y)
    · rw [ite_eq_right hy]; exact integral_congr_ae (by simpa [hy] using hy_ae y)
  have hInt_bind : Integrable (fun u ↦ Φ (H u)) ((κ x).bind κ.markovChainKernel) :=
    (Measure.integrable_bind_iff κ.markovChainKernel.measurable
      hΦH_meas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y ↦ by simpa [Kernel.markovChainKernel_apply] using hInt_H y,
        Integrable.of_finite⟩
  calc (∫ w, Φ (outbreakNewInfections N w) ∂law x)
      = ∫ w, Φ (H (shift (SVIRSState N) w)) ∂law x := integral_congr_ae hae_x
    _ = ∫ u, Φ (H u) ∂((law x).map (shift (SVIRSState N))) :=
        (integral_map measurable_shift.aemeasurable hΦH_meas.aestronglyMeasurable).symm
    _ = ∫ u, Φ (H u) ∂((κ x).bind κ.markovChainKernel) := by
        rw [markovChainLaw_shift_one, Measure.markovChainLaw_eq_comp]
    _ = ∫ y, (∫ u, Φ (H u) ∂κ.markovChainKernel y) ∂(κ x) :=
        Measure.integral_bind κ.markovChainKernel.measurable.aemeasurable hInt_bind
    _ = ∑ y : SVIRSState N, (κ x).real {y} • ∫ u, Φ (H u) ∂law y := by
        simp_rw [Kernel.markovChainKernel_apply]
        exact integral_fintype Integrable.of_finite
    _ = ∑ y : SVIRSState N, svirsUnifMatrix N rates Λ x y •
          (if y.i = x.i + 1 then ∫ u, Φ (1 + outbreakNewInfections N u) ∂law y
          else ∫ u, Φ (outbreakNewInfections N u) ∂law y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hint_H_eq y, MeasureTheory.measureReal_def, svirsUnifKernel_apply_singleton,
          ENNReal.toReal_ofReal ((isStochasticMatrix_svirsUnifMatrix N rates Λ hbound).nonneg x y)]

private lemma sum_eventTarget_eq_option {K : Type*} [CommRing K] {N : ℕ}
    (x : SVIRSState N) (e : SVIRSEvent) (c : K) (w : SVIRSState N → K) :
    (∑ y : SVIRSState N, if eventTarget e x = some y then c * w y else 0) =
      Option.elim (eventTarget e x) 0 (fun y ↦ c * w y) := by
  cases h : eventTarget e x <;> simp

private lemma firstStep_linear_eq_of_unif_sum {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    {N : ℕ} (rates : SVIRSRates) (Λ : ℝ) (hΛ : 0 < Λ) (x : SVIRSState N) (hx : 0 < x.i)
    (f g : SVIRSState N → K)
    (hsum : f x = ∑ y : SVIRSState N, algebraMap ℝ K (svirsUnifMatrix N rates Λ x y) *
      (if y.i = x.i + 1 then g y else f y)) :
    -(algebraMap ℝ K (rates.γ * x.i)) * f ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ -
      (if hs : 0 < x.s then algebraMap ℝ K (rates.ρ * x.s) *
        f ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else 0) +
      algebraMap ℝ K (sojournRate rates x) * f x -
      (if hv : 0 < x.v then algebraMap ℝ K (rates.θ * x.v) *
        f ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else 0) -
      (if hr : x.i + x.s + x.v < N then algebraMap ℝ K (rates.ε * x.r) *
        f ⟨x.i, x.s + 1, x.v, by omega⟩ else 0) =
      (if hs : 0 < x.s then algebraMap ℝ K (rates.β * x.i * x.s) *
        g ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ else 0) +
      (if hv : 0 < x.v then algebraMap ℝ K (rates.h * rates.β * x.i * x.v) *
        g ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ else 0) := by
  let φ := algebraMap ℝ K
  let w : SVIRSState N → K := fun y ↦ if y.i = x.i + 1 then g y else f y
  have hsplit : f x = φ (svirsUnifMatrix N rates Λ x x) * f x +
      ∑ y ∈ Finset.univ.erase x, φ (svirsUnifMatrix N rates Λ x y) * w y := by
    conv_lhs => rw [hsum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      (ite_eq_right (by omega) : w x = f x)]
  have herase : ∑ y ∈ Finset.univ.erase x, φ (svirsUnifMatrix N rates Λ x y) * w y =
      φ Λ⁻¹ * ∑ e : SVIRSEvent, ∑ y : SVIRSState N,
        if eventTarget e x = some y then φ (eventRate rates e x) * w y else 0 := by
    have h1 : ∑ y ∈ Finset.univ.erase x, φ (svirsUnifMatrix N rates Λ x y) * w y =
        ∑ y ∈ Finset.univ.erase x, φ Λ⁻¹ * ∑ e : SVIRSEvent,
          if eventTarget e x = some y then φ (eventRate rates e x) * w y else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      rw [svirsUnifMatrix_of_ne N rates Λ hxy, svirsRate_of_ne rates hxy]
      simp only [map_mul, map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
    have hdiag0 : (∑ e : SVIRSEvent,
        if eventTarget e x = some x then φ (eventRate rates e x) * w x else 0) = 0 :=
      Finset.sum_eq_zero fun e _ ↦
        ite_eq_right (fun h ↦ absurd h (fun h' ↦ ne_of_eventTarget_eq_some h' rfl))
    have huniv := Finset.add_sum_erase Finset.univ
      (fun y ↦ ∑ e : SVIRSEvent,
        if eventTarget e x = some y then φ (eventRate rates e x) * w y else 0)
      (Finset.mem_univ x)
    rw [hdiag0, zero_add] at huniv
    conv_rhs at huniv => rw [Finset.sum_comm]
    rw [h1, ← Finset.mul_sum, ← huniv]
  let rhs : K :=
    (if hs : 0 < x.s then
      φ (rates.β * x.i * x.s) * g ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ else 0) +
    (if hv : 0 < x.v then
      φ (rates.h * rates.β * x.i * x.v) * g ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩
      else 0) +
    φ (rates.γ * x.i) * f ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ +
    (if hs : 0 < x.s then
      φ (rates.ρ * x.s) * f ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else 0) +
    (if hv : 0 < x.v then
      φ (rates.θ * x.v) * f ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else 0) +
    (if hr : x.i + x.s + x.v < N then
      φ (rates.ε * x.r) * f ⟨x.i, x.s + 1, x.v, by omega⟩ else 0)
  have hevents : (∑ e : SVIRSEvent, ∑ y : SVIRSState N,
      if eventTarget e x = some y then φ (eventRate rates e x) * w y else 0) = rhs := by
    simp_rw [sum_eventTarget_eq_option]
    rw [sum_svirsEvent]
    have ha1 : Option.elim (eventTarget .a1 x) 0 (fun y ↦ φ (eventRate rates .a1 x) * w y) =
        if hs : 0 < x.s then φ (rates.β * x.i * x.s) *
          g ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ else 0 := by
      rw [eventTarget_a1]; split_ifs <;> simp [w]
    have ha2 : Option.elim (eventTarget .a2 x) 0 (fun y ↦ φ (eventRate rates .a2 x) * w y) =
        if hv : 0 < x.v then φ (rates.h * rates.β * x.i * x.v) *
          g ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ else 0 := by
      rw [eventTarget_a2]; split_ifs <;> simp [w]
    have ha3 : Option.elim (eventTarget .a3 x) 0 (fun y ↦ φ (eventRate rates .a3 x) * w y) =
        φ (rates.γ * x.i) * f ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ := by
      rw [eventTarget_a3, dite_eq_left hx]; simp [w, show x.i - 1 ≠ x.i + 1 by omega]
    have ha4 : Option.elim (eventTarget .a4 x) 0 (fun y ↦ φ (eventRate rates .a4 x) * w y) =
        if hs : 0 < x.s then φ (rates.ρ * x.s) *
          f ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else 0 := by
      rw [eventTarget_a4]; split_ifs <;> simp [w]
    have ha5 : Option.elim (eventTarget .a5 x) 0 (fun y ↦ φ (eventRate rates .a5 x) * w y) =
        if hv : 0 < x.v then φ (rates.θ * x.v) *
          f ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else 0 := by
      rw [eventTarget_a5]; split_ifs <;> simp [w]
    have ha6 : Option.elim (eventTarget .a6 x) 0 (fun y ↦ φ (eventRate rates .a6 x) * w y) =
        if hr : x.i + x.s + x.v < N then φ (rates.ε * x.r) *
          f ⟨x.i, x.s + 1, x.v, by omega⟩ else 0 := by
      rw [eventTarget_a6]; split_ifs <;> simp [w]
    rw [ha1, ha2, ha3, ha4, ha5, ha6]
  rw [svirsUnifMatrix_diag, map_add, map_one, map_mul, map_neg, herase, hevents,
    add_mul, one_mul, mul_neg, neg_mul, mul_assoc, add_assoc] at hsplit
  have hinv_ne : φ Λ⁻¹ ≠ 0 := by rw [map_inv₀]; exact inv_ne_zero ((map_ne_zero φ).mpr hΛ.ne')
  have hcancel : φ Λ⁻¹ * (φ (sojournRate rates x) * f x) = φ Λ⁻¹ * rhs := by
    have hs : f x + 0 = f x + (-(φ Λ⁻¹ * (φ (sojournRate rates x) * f x)) + φ Λ⁻¹ * rhs) := by
      simpa only [add_zero] using hsplit
    have hz : -(φ Λ⁻¹ * (φ (sojournRate rates x) * f x)) + φ Λ⁻¹ * rhs = 0 :=
      (add_left_cancel hs).symm
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hz)).symm
  have hbal := mul_left_cancel₀ hinv_ne hcancel
  dsimp only [φ, rhs] at hbal
  rw [hbal]
  ring

/-- Coordinate first-step linear system for the outbreak tail probabilities `x_{(i,s,v)}^k` for
`0 < x.i` and `1 ≤ k`. -/
theorem outbreakTailProb_firstStep (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    {x : SVIRSState N} (hx : 0 < x.i) {k : ℕ} (hk : 1 ≤ k) :
    -(rates.γ * x.i) *
        outbreakTailProb N rates Λ hbound ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ k -
      (if hs : 0 < x.s then rates.ρ * x.s * outbreakTailProb N rates Λ hbound
        ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ k else 0) +
      sojournRate rates x * outbreakTailProb N rates Λ hbound x k -
      (if hv : 0 < x.v then rates.θ * x.v * outbreakTailProb N rates Λ hbound
        ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ k else 0) -
      (if hr : x.i + x.s + x.v < N then rates.ε * x.r *
        outbreakTailProb N rates Λ hbound ⟨x.i, x.s + 1, x.v, by omega⟩ k else 0) =
      (if hs : 0 < x.s then rates.β * x.i * x.s * outbreakTailProb N rates Λ hbound
        ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ (k - 1) else 0) +
      (if hv : 0 < x.v then rates.h * rates.β * x.i * x.v * outbreakTailProb N rates Λ hbound
        ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ (k - 1) else 0) := by
  let Φ : ℕ → ℝ := fun n ↦ if k ≤ n then 1 else 0
  have hInt : ∀ m (y : SVIRSState N),
      Integrable (fun u ↦ if m ≤ outbreakNewInfections N u then (1 : ℝ) else 0)
        (markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) := fun m y ↦
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun n : ℕ ↦ if m ≤ n then (1 : ℝ) else 0)).comp
        (measurable_outbreakNewInfections N)).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by split_ifs <;> norm_num)
  have hΦ_eval (m : ℕ) (y : SVIRSState N) :
      (∫ u, (if m ≤ outbreakNewInfections N u then (1 : ℝ) else 0)
        ∂markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) =
        outbreakTailProb N rates Λ hbound y m := by
    have hmeas : MeasurableSet {u : ℕ → SVIRSState N | m ≤ outbreakNewInfections N u} :=
      measurableSet_le measurable_const (measurable_outbreakNewInfections N)
    have hind : (fun u ↦ if m ≤ outbreakNewInfections N u then (1 : ℝ) else 0) =
        {u | m ≤ outbreakNewInfections N u}.indicator (1 : (ℕ → SVIRSState N) → ℝ) := by
      funext u; simp [Set.indicator_apply]
    rw [hind, integral_indicator_one hmeas, outbreakTailProb_def, MeasureTheory.measureReal_def]
  have h1 : (fun u ↦ Φ (1 + outbreakNewInfections N u)) =
      fun u ↦ if k - 1 ≤ outbreakNewInfections N u then (1 : ℝ) else 0 := by
    funext u
    have hiff : k ≤ 1 + outbreakNewInfections N u ↔ k - 1 ≤ outbreakNewInfections N u := by omega
    simp only [Φ, hiff]
  have hsum_step := integral_comp_outbreakNewInfections_eq_sum N rates Λ hbound hx Φ
    (hInt k) (by rw [h1]; exact hInt (k - 1))
  rw [h1] at hsum_step; dsimp only [Φ] at hsum_step; simp_rw [hΦ_eval] at hsum_step
  have hlin := firstStep_linear_eq_of_unif_sum rates Λ (uniformization_rate_pos hbound) x hx
    (fun y ↦ outbreakTailProb N rates Λ hbound y k)
    (fun y ↦ outbreakTailProb N rates Λ hbound y (k - 1))
    (by simpa only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] using hsum_step)
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hlin

/-- Top-level boundary equation `-(γ N) x_{(N-1,0,0)}^k + q_{(N,0,0)} x_{(N,0,0)}^k = 0` for
`0 < N`, `x.i = N`, and `1 ≤ k`. -/
theorem outbreakTailProb_firstStep_top (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (hN : 0 < N) {x : SVIRSState N} (hx : x.i = N) {k : ℕ} (hk : 1 ≤ k) :
    -(rates.γ * N) * outbreakTailProb N rates Λ hbound ⟨N - 1, 0, 0, by omega⟩ k +
      sojournRate rates x * outbreakTailProb N rates Λ hbound x k = 0 := by
  have hstep := outbreakTailProb_firstStep N rates Λ hbound (by omega : 0 < x.i) hk
  have h0 : x.s = 0 ∧ x.v = 0 := by have := x.sum_le; omega
  have hprev : (⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ : SVIRSState N) =
      ⟨N - 1, 0, 0, by omega⟩ := SVIRSState.ext (by dsimp; omega) h0.1 h0.2
  rw [hprev] at hstep
  simpa [hx, h0.1, h0.2] using hstep

/-- Coordinate first-step linear system for the outbreak probability generating function
`φ_{(i,s,v)}(z)` for `0 < x.i` and `‖z‖ ≤ 1`. -/
theorem outbreakPGF_firstStep (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    {x : SVIRSState N} (hx : 0 < x.i) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    -((rates.γ * x.i : ℝ) : ℂ) *
        outbreakPGF N rates Λ hbound ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ z -
      (if hs : 0 < x.s then ((rates.ρ * x.s : ℝ) : ℂ) * outbreakPGF N rates Λ hbound
        ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ z else 0) +
      ((sojournRate rates x : ℝ) : ℂ) * outbreakPGF N rates Λ hbound x z -
      (if hv : 0 < x.v then ((rates.θ * x.v : ℝ) : ℂ) * outbreakPGF N rates Λ hbound
        ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ z else 0) -
      (if hr : x.i + x.s + x.v < N then ((rates.ε * x.r : ℝ) : ℂ) *
        outbreakPGF N rates Λ hbound ⟨x.i, x.s + 1, x.v, by omega⟩ z else 0) =
      (if hs : 0 < x.s then ((rates.β * x.i * x.s : ℝ) : ℂ) * z * outbreakPGF N rates Λ hbound
        ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ z else 0) +
      (if hv : 0 < x.v then ((rates.h * rates.β * x.i * x.v : ℝ) : ℂ) * z *
        outbreakPGF N rates Λ hbound ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ z
        else 0) := by
  let Φ : ℕ → ℂ := fun n ↦ z ^ n
  have hInt₀ : ∀ y : SVIRSState N, Integrable (fun u ↦ z ^ outbreakNewInfections N u)
      (markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) := fun y ↦
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun n : ℕ ↦ z ^ n)).comp
        (measurable_outbreakNewInfections N)).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz)
  have hInt₁ : ∀ y : SVIRSState N, Integrable (fun u ↦ z ^ (1 + outbreakNewInfections N u))
      (markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) := fun y ↦ by
    simp_rw [pow_add, pow_one]; exact (hInt₀ y).const_mul z
  have hsum_step := integral_comp_outbreakNewInfections_eq_sum N rates Λ hbound hx Φ hInt₀ hInt₁
  have hint1 (y : SVIRSState N) :
      (∫ u, z ^ (1 + outbreakNewInfections N u)
        ∂markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) =
        z * outbreakPGF N rates Λ hbound y z := by
    simp_rw [pow_add, pow_one, integral_const_mul, outbreakPGF_def]
  simp_rw [Φ, hint1, ← outbreakPGF_def, Complex.real_smul] at hsum_step
  have hlin := firstStep_linear_eq_of_unif_sum (K := ℂ) rates Λ (uniformization_rate_pos hbound)
    x hx (fun y ↦ outbreakPGF N rates Λ hbound y z) (fun y ↦ z * outbreakPGF N rates Λ hbound y z)
    hsum_step
  simpa only [Complex.coe_algebraMap, mul_assoc] using hlin

private lemma nat_succ_descFactorial_succ_eq (n m : ℕ) :
    (n + 1).descFactorial (m + 1) = n.descFactorial (m + 1) + (m + 1) * n.descFactorial m := by
  rw [Nat.descFactorial_succ (n + 1) m, Nat.succ_descFactorial n m]
  rcases le_or_gt m n with hmn | hnm
  · rw [Nat.descFactorial_succ n m, ← Nat.add_mul, ← Nat.add_assoc, Nat.sub_add_cancel hmn]
  · rw [Nat.descFactorial_of_lt hnm, Nat.descFactorial_of_lt (Nat.lt_succ_of_lt hnm),
      mul_zero, mul_zero, add_zero]

/-- Coordinate first-step linear system for the outbreak factorial moments `m_{(i,s,v)}^k` for
`0 < x.i` and `1 ≤ k`. -/
theorem outbreakFactorialMoment_firstStep (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    {x : SVIRSState N} (hx : 0 < x.i) {k : ℕ} (hk : 1 ≤ k) :
    -(rates.γ * x.i) * outbreakFactorialMoment N rates Λ hbound
        ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ k -
      (if hs : 0 < x.s then rates.ρ * x.s * outbreakFactorialMoment N rates Λ hbound
        ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ k else 0) +
      sojournRate rates x * outbreakFactorialMoment N rates Λ hbound x k -
      (if hv : 0 < x.v then rates.θ * x.v * outbreakFactorialMoment N rates Λ hbound
        ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ k else 0) -
      (if hr : x.i + x.s + x.v < N then rates.ε * x.r *
        outbreakFactorialMoment N rates Λ hbound ⟨x.i, x.s + 1, x.v, by omega⟩ k else 0) =
      (if hs : 0 < x.s then rates.β * x.i * x.s * (outbreakFactorialMoment N rates Λ hbound
          ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ k +
        (k : ℝ) * outbreakFactorialMoment N rates Λ hbound
          ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ (k - 1)) else 0) +
      (if hv : 0 < x.v then rates.h * rates.β * x.i * x.v *
        (outbreakFactorialMoment N rates Λ hbound
          ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ k +
        (k : ℝ) * outbreakFactorialMoment N rates Λ hbound
          ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ (k - 1)) else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let Φ : ℕ → ℝ := fun n ↦ (n.descFactorial (m + 1) : ℝ)
  have hInt₀ : ∀ y : SVIRSState N, Integrable (fun u ↦ Φ (outbreakNewInfections N u))
      (markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) :=
    fun y ↦ integrable_descFactorial_outbreakNewInfections N rates Λ hbound y (m + 1)
  have h1_eq (u : ℕ → SVIRSState N) :
      Φ (1 + outbreakNewInfections N u) =
        ((outbreakNewInfections N u).descFactorial (m + 1) : ℝ) +
          ((m + 1 : ℕ) : ℝ) * ((outbreakNewInfections N u).descFactorial m : ℝ) := by
    simp only [Φ, Nat.add_comm 1, nat_succ_descFactorial_succ_eq]; push_cast; ring
  have hInt₁ : ∀ y : SVIRSState N, Integrable (fun u ↦ Φ (1 + outbreakNewInfections N u))
      (markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) := fun y ↦ by
    simp_rw [h1_eq]
    exact (integrable_descFactorial_outbreakNewInfections N rates Λ hbound y (m + 1)).add
      ((integrable_descFactorial_outbreakNewInfections N rates Λ hbound y m).const_mul _)
  have hsum_step := integral_comp_outbreakNewInfections_eq_sum N rates Λ hbound hx Φ hInt₀ hInt₁
  have hint1 (y : SVIRSState N) :
      (∫ u, Φ (1 + outbreakNewInfections N u)
        ∂markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) =
        outbreakFactorialMoment N rates Λ hbound y (m + 1) +
          ((m + 1 : ℕ) : ℝ) * outbreakFactorialMoment N rates Λ hbound y m := by
    simp_rw [h1_eq]
    rw [integral_add (integrable_descFactorial_outbreakNewInfections N rates Λ hbound y (m + 1))
      ((integrable_descFactorial_outbreakNewInfections N rates Λ hbound y m).const_mul _),
      integral_const_mul, outbreakFactorialMoment_def, outbreakFactorialMoment_def]
  have hΦ_eval (y : SVIRSState N) :
      (∫ u, Φ (outbreakNewInfections N u)
        ∂markovChainLaw (Measure.dirac y) (svirsUnifKernel N rates Λ hbound)) =
        outbreakFactorialMoment N rates Λ hbound y (m + 1) := rfl
  simp_rw [hint1, hΦ_eval, smul_eq_mul] at hsum_step
  have hlin := firstStep_linear_eq_of_unif_sum rates Λ (uniformization_rate_pos hbound) x hx
    (fun y ↦ outbreakFactorialMoment N rates Λ hbound y (m + 1))
    (fun y ↦ outbreakFactorialMoment N rates Λ hbound y (m + 1) +
      ((m + 1 : ℕ) : ℝ) * outbreakFactorialMoment N rates Λ hbound y m)
    (by simpa only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] using hsum_step)
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, Nat.succ_sub_one] using hlin

/-! ### 5. Analyticity Around `z = 1` and Factorial Moment Derivative Identity -/

private lemma exists_geom_bound_outbreakMassProb (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 < C ∧
      ∀ (x : SVIRSState N) (j : ℕ), outbreakMassProb N rates Λ hbound x j ≤ C * r ^ j := by
  obtain ⟨M, hM, p₀, hp₀, hp₁, htail⟩ :=
    markovChainLaw_outbreakHittingTime_gt_mul_le N rates Λ hbound
  let p₁ : ℝ := p₀ / 2
  have hp₁_pos : 0 < p₁ := half_pos hp₀
  have hp₁_lt : p₁ < 1 := by dsimp [p₁]; linarith
  let q : ℝ := 1 - p₁
  have hq_pos : 0 < q := sub_pos.mpr hp₁_lt
  have hq_lt : q < 1 := sub_lt_self 1 hp₁_pos
  let r : ℝ := q ^ (1 / (M : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one hq_pos.le hq_lt (by positivity)
  have hr_pow : r ^ M = q := by
    rw [← Real.rpow_natCast r M, ← Real.rpow_mul hq_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hM.ne'), Real.rpow_one]
  let C : ℝ := (r⁻¹) ^ M
  have hC_pos : 0 < C := pow_pos (inv_pos.mpr hr_pos) M
  refine ⟨r, C, hr_pos, hr_lt, hC_pos, fun x j ↦ ?_⟩
  rcases j with _ | m
  · have h1_le_C : 1 ≤ C := one_le_pow₀ ((one_lt_inv₀ hr_pos).mpr hr_lt).le
    simpa [C] using (outbreakMassProb_le_one N rates Λ hbound x 0).trans h1_le_C
  · let k : ℕ := m / M
    have hkm_lt : k * M < m + 1 := Nat.lt_succ_of_le (Nat.div_mul_le_self m M)
    have hm_lt_succ : m + 1 ≤ k * M + M := by
      have hlt : m < (k + 1) * M := by rw [mul_comm]; exact Nat.lt_mul_div_succ m hM
      rw [Nat.add_mul, Nat.one_mul] at hlt
      exact hlt
    have hsub : {w : ℕ → SVIRSState N | outbreakNewInfections N w = m + 1} ⊆
        {w : ℕ → SVIRSState N | (k * M : ℕ∞) < outbreakHittingTime N w} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      have hle : k * M < ENat.toNat (outbreakHittingTime N w) :=
        hkm_lt.trans_le (hw ▸ outbreakNewInfections_le_toNat_outbreakHittingTime N w)
      cases hτ : outbreakHittingTime N w with
      | top => exact WithTop.coe_lt_top _
      | coe n => rw [hτ, ENat.toNat_natCast] at hle; exact WithTop.coe_lt_coe.mpr hle
    have hmeas_le : outbreakMassProb N rates Λ hbound x (m + 1) ≤ q ^ k := by
      have hle1 := (measure_mono hsub).trans (htail x k)
      have hle2 : ENNReal.ofReal ((1 - p₀) ^ k) ≤ ENNReal.ofReal (q ^ k) :=
        ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (by dsimp [q, p₁]; linarith) k)
      have hle3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle1.trans hle2)
      rwa [ENNReal.toReal_ofReal (pow_nonneg hq_pos.le k)] at hle3
    have hpow_le : q ^ k ≤ C * r ^ (m + 1) := by
      have h1 : q ^ k = C * r ^ (k * M + M) := by
        rw [← hr_pow, ← pow_mul, mul_comm M k, pow_add]
        dsimp [C]
        rw [← mul_assoc, mul_comm (r⁻¹ ^ M) (r ^ (k * M)), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr_pos.le hr_lt.le hm_lt_succ) hC_pos.le
    exact hmeas_le.trans hpow_le

private lemma summable_outbreakMassProb_mul_norm_pow_of_geom {N : ℕ} {rates : SVIRSRates} {Λ : ℝ}
    {hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ} {r C : ℝ} (hr_pos : 0 < r)
    (hmass : ∀ (x : SVIRSState N) (j : ℕ), outbreakMassProb N rates Λ hbound x j ≤ C * r ^ j)
    (x : SVIRSState N) {z : ℂ} (hz : ‖z‖ < r⁻¹) :
    Summable (fun j : ℕ ↦ outbreakMassProb N rates Λ hbound x j * ‖z ^ j‖) := by
  have hr_norm : r * ‖z‖ < 1 :=
    (mul_lt_mul_of_pos_left hz hr_pos).trans_eq (mul_inv_cancel₀ hr_pos.ne')
  have hgeom : Summable (fun j : ℕ ↦ C * (r * ‖z‖) ^ j) :=
    (summable_geometric_of_lt_one (mul_nonneg hr_pos.le (norm_nonneg z)) hr_norm).mul_left C
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg
    (outbreakMassProb_nonneg N rates Λ hbound x j) (norm_nonneg _)) (fun j ↦ ?_) hgeom
  rw [norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hmass x j) (pow_nonneg (norm_nonneg z) j)

private lemma hasSum_map_outbreakNewInfections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} {rates : SVIRSRates} {Λ : ℝ}
    {hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ} (x : SVIRSState N) (g : ℕ → E)
    (hsum : Summable (fun j : ℕ ↦ outbreakMassProb N rates Λ hbound x j * ‖g j‖)) :
    HasSum (fun j : ℕ ↦ outbreakMassProb N rates Λ hbound x j • g j)
      (∫ w, g (outbreakNewInfections N w)
        ∂markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) := by
  let μ := markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)
  let ν := μ.map (outbreakNewInfections N)
  have hc : ∀ j : ℕ, ν {j} ≠ ⊤ := fun j ↦ measure_ne_top ν {j}
  have hreal_eq (j : ℕ) : (ν {j}).toReal = outbreakMassProb N rates Λ hbound x j := by
    rw [outbreakMassProb_def, MeasureTheory.measureReal_def,
      Measure.map_apply (measurable_outbreakNewInfections N) (MeasurableSet.singleton j)]
    rfl
  have hs := hasSum_integral_sum_dirac (f := g) hc (hsum.congr fun j ↦ by rw [hreal_eq j])
  rw [Measure.sum_smul_dirac ν, integral_map (measurable_outbreakNewInfections N).aemeasurable
    (measurable_from_top (f := g)).aestronglyMeasurable] at hs
  exact hs.congr_fun fun j ↦ by rw [hreal_eq j]

/-- Integrability of `w ↦ z ^ outbreakNewInfections N w` on an open disk `‖z‖ < R` with
`1 < R`. -/
theorem integrable_pow_complex_outbreakNewInfections_of_norm_lt (N : ℕ) (rates : SVIRSRates)
    (Λ : ℝ) (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    ∃ R : ℝ, 1 < R ∧ ∀ (x : SVIRSState N) (z : ℂ), ‖z‖ < R →
      Integrable (fun w ↦ z ^ outbreakNewInfections N w)
        (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)) := by
  obtain ⟨r, _, hr_pos, hr_lt, _, hmass⟩ := exists_geom_bound_outbreakMassProb N rates Λ hbound
  refine ⟨r⁻¹, (one_lt_inv₀ hr_pos).mpr hr_lt, fun x z hz ↦ ?_⟩
  let ν := (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)).map
    (outbreakNewInfections N)
  have hint_ν : Integrable (fun j : ℕ ↦ z ^ j) ν := by
    rw [← Measure.sum_smul_dirac ν]
    refine integrable_sum_dirac (fun j ↦ measure_ne_top ν {j})
      ((summable_outbreakMassProb_mul_norm_pow_of_geom hr_pos hmass x hz).congr fun j ↦ ?_)
    rw [outbreakMassProb_def, MeasureTheory.measureReal_def,
      Measure.map_apply (measurable_outbreakNewInfections N) (MeasurableSet.singleton j)]
    rfl
  exact (integrable_map_measure hint_ν.aestronglyMeasurable
    (measurable_outbreakNewInfections N).aemeasurable).mp hint_ν

/-- Power-series expansion `HasSum (fun j ↦ (y_{(i,s,v)}^j : ℂ) * z ^ j) (φ_{(i,s,v)}(z))` on an
open disk `‖z‖ < R` with `1 < R`. -/
theorem hasSum_outbreakPGF_of_norm_lt (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    ∃ R : ℝ, 1 < R ∧ ∀ (x : SVIRSState N) (z : ℂ), ‖z‖ < R →
      HasSum (fun j : ℕ ↦ ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) * z ^ j)
        (outbreakPGF N rates Λ hbound x z) := by
  obtain ⟨r, _, hr_pos, hr_lt, _, hmass⟩ := exists_geom_bound_outbreakMassProb N rates Λ hbound
  refine ⟨r⁻¹, (one_lt_inv₀ hr_pos).mpr hr_lt, fun x z hz ↦ ?_⟩
  exact (hasSum_map_outbreakNewInfections x (fun j : ℕ ↦ z ^ j)
    (summable_outbreakMassProb_mul_norm_pow_of_geom hr_pos hmass x hz)).congr_fun
    fun _ ↦ Complex.real_smul

/-- `tsum` form of the power-series representation `φ_{(i,s,v)}(z) = ∑' j, y_{(i,s,v)}^j z^j`
on `‖z‖ < R` (`1 < R`). -/
theorem tsum_outbreakMassProb_mul_pow (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) :
    ∃ R : ℝ, 1 < R ∧ ∀ (x : SVIRSState N) (z : ℂ), ‖z‖ < R →
      ∑' j : ℕ, ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) * z ^ j =
        outbreakPGF N rates Λ hbound x z := by
  obtain ⟨R, hR, hhas⟩ := hasSum_outbreakPGF_of_norm_lt N rates Λ hbound
  exact ⟨R, hR, fun x z hz ↦ (hhas x z hz).tsum_eq⟩

/-- Complex analyticity of `z ↦ outbreakPGF N rates Λ hbound x z` at `z = 1` for every state
`x : SVIRSState N`. -/
theorem analyticAt_outbreakPGF_one (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) :
    AnalyticAt ℂ (outbreakPGF N rates Λ hbound x) 1 := by
  obtain ⟨r, _, hr_pos, hr_lt, _, hmass⟩ := exists_geom_bound_outbreakMassProb N rates Λ hbound
  let R : ℝ := r⁻¹
  have hR : 1 < R := (one_lt_inv₀ hr_pos).mpr hr_lt
  let c : ℕ → ℂ := fun j ↦ ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let r₀ : ℝ≥0 := ⟨(1 + R) / 2, by linarith⟩
  have hr₀_pos : 0 < r₀ := by change (0 : ℝ) < (1 + R) / 2; linarith
  have hr₀_gt_one : (1 : ℝ) < (r₀ : ℝ) := by change (1 : ℝ) < (1 + R) / 2; linarith
  have hr₀_lt_R : (r₀ : ℝ) < R := by change (1 + R) / 2 < R; linarith
  have hrad : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
    have hz₀ : ‖((r₀ : ℝ) : ℂ)‖ < r⁻¹ := by
      simpa [R, Complex.norm_real, Real.norm_of_nonneg r₀.coe_nonneg] using hr₀_lt_R
    have hsum_norm : Summable (fun j : ℕ ↦ ‖c j * (r₀ : ℂ) ^ j‖) := by
      refine (summable_outbreakMassProb_mul_norm_pow_of_geom hr_pos hmass x hz₀).congr fun j ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (outbreakMassProb_nonneg _ _ _ _ _ _)]
    refine hsum_norm.congr fun j ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r₀.coe_nonneg]
  have hfps : HasFPowerSeriesOnBall (outbreakPGF N rates Λ hbound x) p 0 r₀ := by
    refine ((p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hr₀_pos).trans_le hrad)).mono
      (ENNReal.coe_pos.mpr hr₀_pos) hrad).congr fun z hz ↦ ?_
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm] at hz
    change FormalMultilinearSeries.ofScalarsSum c z = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul]
    exact ((hasSum_map_outbreakNewInfections x (fun j : ℕ ↦ z ^ j)
      (summable_outbreakMassProb_mul_norm_pow_of_geom hr_pos hmass x
        (hz.trans hr₀_lt_R))).congr_fun fun _ ↦ Complex.real_smul).tsum_eq
  refine hfps.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right, eNorm_one, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  exact hr₀_gt_one

private lemma iteratedDeriv_const_mul_pow (k n : ℕ) (c z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ c * w ^ n) z = c * (n.descFactorial k : ℂ) * z ^ (n - k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext (ih (z := ·))]
    rcases le_or_gt n k with hnk | hkn
    · have h0 : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      simp [h0]
    · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      have hm' : n - (k + 1) = m := by omega
      rw [hm, hm']
      have hderiv : HasDerivAt (fun w : ℂ ↦ c * (n.descFactorial k : ℂ) * w ^ (m + 1))
          (c * (n.descFactorial k : ℂ) * ((m + 1 : ℕ) : ℂ) * z ^ m) z := by
        simpa [mul_assoc] using ((hasDerivAt_pow (m + 1) z).const_mul (c * (n.descFactorial k : ℂ)))
      rw [hderiv.deriv, Nat.descFactorial_succ]
      have hmk : m + 1 = n - k := hm.symm
      rw [hmk]
      push_cast
      ring

private lemma hasSum_outbreakMassProb_mul_descFactorial (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    HasSum (fun j : ℕ ↦ outbreakMassProb N rates Λ hbound x j * (j.descFactorial k : ℝ))
      (outbreakFactorialMoment N rates Λ hbound x k) := by
  let ν := (markovChainLaw (Measure.dirac x) (svirsUnifKernel N rates Λ hbound)).map
    (outbreakNewInfections N)
  have hint : Integrable (fun j : ℕ ↦ (j.descFactorial k : ℝ)) ν :=
    (integrable_map_measure
      ((Measurable.of_discrete (f := fun j : ℕ ↦ (j.descFactorial k : ℝ))).aestronglyMeasurable)
      (measurable_outbreakNewInfections N).aemeasurable).mpr
      (integrable_descFactorial_outbreakNewInfections N rates Λ hbound x k)
  have hsum_norm : Summable (fun j : ℕ ↦ outbreakMassProb N rates Λ hbound x j *
      ‖(j.descFactorial k : ℝ)‖) := by
    rw [← Measure.sum_smul_dirac ν] at hint
    refine hint.summable_of_dirac.congr fun j ↦ ?_
    rw [outbreakMassProb_def, MeasureTheory.measureReal_def,
      Measure.map_apply (measurable_outbreakNewInfections N) (MeasurableSet.singleton j)]
    rfl
  simpa only [smul_eq_mul, outbreakFactorialMoment_def] using
    hasSum_map_outbreakNewInfections x (fun j : ℕ ↦ (j.descFactorial k : ℝ)) hsum_norm

/-- Series representation of the factorial moments `m_{(i,s,v)}^k = ∑' j, y_{(i,s,v)}^j j^{(k)}`.
-/
theorem tsum_outbreakMassProb_mul_descFactorial (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    ∑' j : ℕ, outbreakMassProb N rates Λ hbound x j * (j.descFactorial k : ℝ) =
      outbreakFactorialMoment N rates Λ hbound x k :=
  (hasSum_outbreakMassProb_mul_descFactorial N rates Λ hbound x k).tsum_eq

/-- Factorial moments equal the iterated derivatives of the PGF at `z = 1`:
`(m_{(i,s,v)}^k : ℂ) = iteratedDeriv k (outbreakPGF N rates Λ hbound x) 1` for every `x` and `k`.
-/
theorem outbreakFactorialMoment_eq_iteratedDeriv_outbreakPGF (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x : SVIRSState N) (k : ℕ) :
    ((outbreakFactorialMoment N rates Λ hbound x k : ℝ) : ℂ) =
      iteratedDeriv k (outbreakPGF N rates Λ hbound x) 1 := by
  obtain ⟨r, C, hr_pos, hr_lt, hC_pos, hmass⟩ :=
    exists_geom_bound_outbreakMassProb N rates Λ hbound
  let R : ℝ := r⁻¹
  have hR : 1 < R := (one_lt_inv₀ hr_pos).mpr hr_lt
  let s : Set ℂ := Metric.ball (0 : ℂ) R
  have hs_open : IsOpen s := Metric.isOpen_ball
  have h1_mem : (1 : ℂ) ∈ s := by simpa [s] using hR
  let f : ℕ → ℂ → ℂ := fun j z ↦ ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) * z ^ j
  have hhas_on (z : ℂ) (hz : z ∈ s) : HasSum (fun j : ℕ ↦ f j z)
      (outbreakPGF N rates Λ hbound x z) :=
    (hasSum_map_outbreakNewInfections x (fun j : ℕ ↦ z ^ j)
      (summable_outbreakMassProb_mul_norm_pow_of_geom hr_pos hmass x
        (by simpa [s] using hz))).congr_fun fun _ ↦ Complex.real_smul
  have hcongr : iteratedDeriv k (outbreakPGF N rates Λ hbound x) 1 =
      iteratedDerivWithin k (fun z ↦ ∑' j : ℕ, f j z) s 1 := by
    rw [← iteratedDerivWithin_of_isOpen hs_open h1_mem]
    exact iteratedDerivWithin_congr (fun z hz ↦ (hhas_on z hz).tsum_eq.symm) h1_mem
  have hit_within (m : ℕ) (j : ℕ) :
      Set.EqOn (iteratedDerivWithin m (f j) s)
        (fun z : ℂ ↦ ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) *
          (j.descFactorial m : ℂ) * z ^ (j - m)) s := by
    intro z hz
    rw [iteratedDerivWithin_of_isOpen hs_open hz]
    exact iteratedDeriv_const_mul_pow m j _ z
  have hloc (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ k) :
      SummableLocallyUniformlyOn (fun j ↦ iteratedDerivWithin m (f j) s) s := by
    refine SummableLocallyUniformlyOn_of_locally_bounded hs_open fun K hKs hKc ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨fun _ ↦ 0, summable_zero, fun _ _ h ↦ False.elim h⟩
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < R := by simpa [s] using hKs hz₀K
      let ρ : ℝ := (‖z₀‖ + R) / 2
      have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z₀]
      have hρ_lt : ρ < R := by dsimp [ρ]; linarith
      have hrρ_lt : r * ρ < 1 :=
        (mul_lt_mul_of_pos_left hρ_lt hr_pos).trans_eq (mul_inv_cancel₀ hr_pos.ne')
      let u : ℕ → ℝ := fun j ↦ (C / ρ ^ m) * (j : ℝ) ^ m * (r * ρ) ^ j
      have hu : Summable u := by
        have hbase := (summable_pow_mul_geometric_of_norm_lt_one m
          (by rw [Real.norm_of_nonneg (mul_nonneg hr_pos.le hρ_pos.le)]; exact hrρ_lt)).mul_left
          (C / ρ ^ m)
        exact hbase.congr fun j ↦ by simp [u, mul_assoc]
      refine ⟨u, hu, fun j z hzK ↦ ?_⟩
      rw [hit_within m j (hKs hzK), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (outbreakMassProb_nonneg _ _ _ _ _ _), Complex.norm_natCast, norm_pow]
      rcases lt_or_ge j m with hjm | hmj
      · rw [Nat.descFactorial_of_lt hjm, Nat.cast_zero, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (div_nonneg hC_pos.le (pow_nonneg hρ_pos.le m))
          (pow_nonneg (Nat.cast_nonneg j) m))
          (pow_nonneg (mul_nonneg hr_pos.le hρ_pos.le) j)
      · have hz_le : ‖z‖ ≤ ρ := (hz₀max hzK).trans (by dsimp [ρ]; linarith)
        have hpow1 : ‖z‖ ^ (j - m) ≤ ρ ^ (j - m) := pow_le_pow_left₀ (norm_nonneg z) hz_le _
        have hpow2 : ρ ^ (j - m) = ρ ^ j / ρ ^ m := by
          rw [eq_div_iff (pow_ne_zero m hρ_pos.ne'), ← pow_add, Nat.sub_add_cancel hmj]
        have hdesc : (j.descFactorial m : ℝ) ≤ (j : ℝ) ^ m := by
          simpa using (Nat.cast_le (α := ℝ)).mpr (descFactorial_le_pow j m)
        calc outbreakMassProb N rates Λ hbound x j * (j.descFactorial m : ℝ) * ‖z‖ ^ (j - m)
            ≤ (C * r ^ j) * (j : ℝ) ^ m * (ρ ^ j / ρ ^ m) := by
              refine mul_le_mul (mul_le_mul (hmass x j) hdesc (Nat.cast_nonneg _)
                (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le j))) (hpow1.trans_eq hpow2)
                (pow_nonneg (norm_nonneg z) _)
                (mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le j))
                  (pow_nonneg (Nat.cast_nonneg j) m))
          _ = u j := by dsimp [u]; rw [mul_pow]; ring
  have hdiff : ∀ j m z, m ≤ k → z ∈ s →
      DifferentiableAt ℂ (iteratedDerivWithin m (f j) s) z := by
    intro j m z _ hz
    have hev : iteratedDerivWithin m (f j) s =ᶠ[𝓝 z]
        fun w : ℂ ↦ ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) *
          (j.descFactorial m : ℂ) * w ^ (j - m) :=
      Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz) fun w hw ↦ hit_within m j hw
    exact (by fun_prop : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) *
        (j.descFactorial m : ℂ) * w ^ (j - m)) z).congr_of_eventuallyEq hev
  have htsum_deriv := iteratedDerivWithin_tsum k hs_open h1_mem
    (fun z hz ↦ (hhas_on z hz).summable) hloc hdiff
  have htsum_eval : (∑' j : ℕ, iteratedDerivWithin k (f j) s 1) =
      ∑' j : ℕ, ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) * (j.descFactorial k : ℂ) :=
    tsum_congr fun j ↦ by rw [hit_within k j h1_mem]; dsimp only; rw [one_pow, mul_one]
  have hhas_c : HasSum
      (fun j : ℕ ↦ ((outbreakMassProb N rates Λ hbound x j : ℝ) : ℂ) * (j.descFactorial k : ℂ))
      ((outbreakFactorialMoment N rates Λ hbound x k : ℝ) : ℂ) := by
    have h1 := (hasSum_outbreakMassProb_mul_descFactorial N rates Λ hbound x k).map
      Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
    exact h1.congr_fun fun j ↦ by simp [Complex.ofRealHom]
  rw [hcongr, htsum_deriv, htsum_eval, hhas_c.tsum_eq]

/-! ### 6. Concrete Benchmark Witness on `N = 100` -/

/-- Uniformization rate strictly dominating all state sojourn rates for the `N = 100` benchmark
model. -/
noncomputable def benchmarkUniformizationRate : ℝ := 1000

/-- Definitional expansion of `benchmarkUniformizationRate`. -/
theorem benchmarkUniformizationRate_def : benchmarkUniformizationRate = 1000 := rfl

/-- Strict uniformization bound `sojournRate benchmarkRates x < benchmarkUniformizationRate` for
all `x : SVIRSState 100`. -/
theorem sojournRate_lt_benchmarkUniformizationRate (x : SVIRSState 100) :
    sojournRate benchmarkRates x < benchmarkUniformizationRate := by
  change (1 / 25 : ℝ) * x.i * (x.s + (1 / 10 : ℝ) * x.v) + 1 * x.i + 1 * x.s +
    (1 / 2 : ℝ) * x.v + (1 / 25 : ℝ) * x.r < 1000
  have hi : (x.i : ℝ) ≤ 100 := Nat.cast_le.mpr x.i_le
  have hs : (x.s : ℝ) ≤ 100 := Nat.cast_le.mpr x.s_le
  have hv : (x.v : ℝ) ≤ 100 := Nat.cast_le.mpr x.v_le
  have hr : (x.r : ℝ) ≤ 100 := Nat.cast_le.mpr x.r_le
  nlinarith [Nat.cast_nonneg (α := ℝ) x.i, Nat.cast_nonneg (α := ℝ) x.s,
    Nat.cast_nonneg (α := ℝ) x.v]

/-- Non-vacuity witness on the benchmark `N = 100` outbreak initial state `(1, 66, 33)`:
verifies strict uniformization, one-step reachability of `diseaseFreeSet 100`, boundary PGF and
tail identities, analyticity at `z = 1`, and the first-moment derivative identity. -/
theorem benchmark_outbreak_witness :
    let x₀ : SVIRSState 100 := ⟨1, 66, 33, by omega⟩
    let Λ := benchmarkUniformizationRate
    let hbound := sojournRate_lt_benchmarkUniformizationRate
    0 < x₀.i ∧ x₀ ∉ diseaseFreeSet 100 ∧
      0 < ((svirsUnifKernel 100 benchmarkRates Λ hbound) ^ 1) x₀ (diseaseFreeSet 100) ∧
      outbreakTailProb 100 benchmarkRates Λ hbound x₀ 0 = 1 ∧
      outbreakPGF 100 benchmarkRates Λ hbound x₀ 1 = 1 ∧
      AnalyticAt ℂ (outbreakPGF 100 benchmarkRates Λ hbound x₀) 1 ∧
      ((outbreakFactorialMoment 100 benchmarkRates Λ hbound x₀ 1 : ℝ) : ℂ) =
        iteratedDeriv 1 (outbreakPGF 100 benchmarkRates Λ hbound x₀) 1 := by
  intro x₀ Λ hbound
  exact ⟨by dsimp [x₀]; omega, by dsimp [x₀]; simp [mem_diseaseFreeSet_iff],
    reachable_diseaseFreeSet 100 benchmarkRates Λ hbound x₀,
    outbreakTailProb_zero 100 benchmarkRates Λ hbound x₀,
    outbreakPGF_one 100 benchmarkRates Λ hbound x₀,
    analyticAt_outbreakPGF_one 100 benchmarkRates Λ hbound x₀,
    outbreakFactorialMoment_eq_iteratedDeriv_outbreakPGF 100 benchmarkRates Λ hbound x₀ 1⟩

end Papers.arxiv_2410_14883
