module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Core Definitions for Reversible Semigroups and Soft-Decomposition SMC

Defines the core-based `ReversibleMarkovSemigroup` structure, generator Dirichlet form pairing
`dirichletFormGen`, and the `SoftMixtureSMCAssumptions` bundle (`Assumption \ref{a}`,
`main.tex:313–327`) for Lee & Santana-Gijzen (`arXiv:2405.19553v1`).

## Main declarations

- `Papers.arxiv_2405_19553.ReversibleMarkovSemigroup`: reversible continuous-time Markov
  semigroup `P : ℝ → Kernel E E` paired with infinitesimal generator `L` on an `L²(π)`-dense,
  semigroup-invariant core `InCore`.
- `Papers.arxiv_2405_19553.dirichletFormGen`: generator Dirichlet pairing `-⟨f, L g⟩_π`.
- `Papers.arxiv_2405_19553.SoftMixtureSMCAssumptions`: soft-decomposition SMC hypothesis bundle.
- `Papers.arxiv_2405_19553.SoftMixtureSMCAssumptions.μ`,
  `Papers.arxiv_2405_19553.SoftMixtureSMCAssumptions.kernelAt`: level mixture measures and
  mutation kernels.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_19553

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- A **core-based continuous-time reversible Markov semigroup** on `(E, π)`
(`main.tex:261–293, 314–317`): consists of a `ProbabilityTheory.IsMarkovSemigroup P` whose
transition kernels `P t` (`t ≥ 0`) are `π`-reversible, paired with an infinitesimal generator
`L : (E → ℝ) → E → ℝ` and an `L²(π)`-dense semigroup-invariant core `InCore` of bounded
measurable observables supporting Kolmogorov forward differentiation, local-in-time integrable
domination of `L(P_t f)`, and `L¹(π)` difference-quotient convergence. -/
structure ReversibleMarkovSemigroup {E : Type*} [MeasurableSpace E] (π : Measure E) where
  /-- Transition kernel family `t ↦ P_t`. -/
  P : ℝ → Kernel E E
  /-- Infinitesimal generator `L`. -/
  L : (E → ℝ) → E → ℝ
  /-- Core of bounded measurable observables in the domain of `L`. -/
  InCore : (E → ℝ) → Prop
  /-- Semigroup property (`P_0 = id`, `P_{s+t} = P_t ∘ₖ P_s`, Markov kernels for `t ≥ 0`). -/
  isMarkovSemigroup : IsMarkovSemigroup P
  /-- Reversibility (detailed balance) of `P_t` with respect to `π` for all `t ≥ 0`. -/
  isReversible : ∀ {t : ℝ}, 0 ≤ t → (P t).IsReversible π
  /-- Every core observable is bounded and measurable. -/
  core_bm : ∀ {f : E → ℝ}, InCore f → IsBoundedMeasurable f
  /-- Constants belong to the core. -/
  core_const : ∀ c : ℝ, InCore (fun _ ↦ c)
  /-- Core is closed under pointwise addition. -/
  core_add : ∀ {f g : E → ℝ}, InCore f → InCore g → InCore (f + g)
  /-- Core is closed under scalar multiplication. -/
  core_smul : ∀ (c : ℝ) {f : E → ℝ}, InCore f → InCore (fun y ↦ c * f y)
  /-- Semigroup preserves the core for all `t ≥ 0`. -/
  core_semigroup : ∀ {t : ℝ}, 0 ≤ t → ∀ {f : E → ℝ}, InCore f → InCore (markovStepOp (P t) f)
  /-- Core is closed under positive real powers of uniformly positive observables. -/
  core_pos_rpow : ∀ {f : E → ℝ} {c q : ℝ}, InCore f → 0 < c → (∀ x, c ≤ f x) → 0 < q →
    InCore (fun x ↦ f x ^ q)
  /-- Core is `L²(π)`-dense in bounded measurable observables with uniform amplitude and sign
  preservation. -/
  core_dense : ∀ {f : E → ℝ} {M : ℝ}, IsBoundedMeasurable f → 0 ≤ M → (∀ x, |f x| ≤ M) →
    ∃ s : ℕ → E → ℝ, (∀ n, InCore (s n)) ∧ (∀ n x, |s n x| ≤ M) ∧
      ((∀ y, 0 ≤ f y) → ∀ n x, 0 ≤ s n x) ∧
      Tendsto (fun n ↦ ∫ x, (s n x - f x) ^ 2 ∂π) atTop (𝓝 0)
  /-- Generator annihilates constants (`L c = 0`). -/
  L_const : ∀ (c : ℝ) (x : E), L (fun _ ↦ c) x = 0
  /-- Generator additivity on core observables. -/
  L_add : ∀ {f g : E → ℝ}, InCore f → InCore g → ∀ x, L (f + g) x = L f x + L g x
  /-- Generator scalar homogeneity on core observables. -/
  L_smul : ∀ (c : ℝ) {f : E → ℝ}, InCore f → ∀ x, L (fun y ↦ c * f y) x = c * L f x
  /-- Generator images of core observables are `π`-integrable. -/
  L_integrable : ∀ {f : E → ℝ}, InCore f → Integrable (L f) π
  /-- Uniform `π`-integrable domination of `|L(P_t f)|` on `[0, T]` for core observables. -/
  L_semigroup_dom : ∀ {f : E → ℝ}, InCore f → ∀ {T : ℝ}, 0 ≤ T →
    ∃ G : E → ℝ, Integrable G π ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, |L (markovStepOp (P t) f) x| ≤ G x
  /-- Pointwise Kolmogorov derivative `d/ds (P_s f)(x)|_{s=t} = (L (P_t f))(x)` on `[0, ∞)`. -/
  hasDerivWithinAt_semigroup : ∀ {f : E → ℝ}, InCore f → ∀ {t : ℝ}, 0 ≤ t → ∀ x,
    HasDerivWithinAt (fun s ↦ markovStepOp (P s) f x)
      (L (markovStepOp (P t) f) x) (Set.Ici 0) t
  /-- Weak `L¹(π)` generator convergence `(P_h f - f) / h → L f` against bounded measurable test
  functions as `h → 0⁺`. -/
  tendsto_diff_quotient : ∀ {f g : E → ℝ}, InCore f → IsBoundedMeasurable g →
    Tendsto (fun h : ℝ ↦ ∫ x, g x * ((markovStepOp (P h) f x - f x) / h) ∂π)
      (𝓝[>] 0) (𝓝 (∫ x, g x * L f x ∂π))

/-- Dirichlet form `\mathscr{E}_L(f, g) = -⟨f, L g⟩_π` associated with a generator `L` and
measure `π` (`main.tex:261, 285`). -/
def dirichletFormGen {E : Type*} [MeasurableSpace E] (π : Measure E)
    (L : (E → ℝ) → E → ℝ) (f g : E → ℝ) : ℝ :=
  -∫ x, f x * L g x ∂π

/-- Definitional unfolding lemma for `dirichletFormGen`. -/
lemma dirichletFormGen_def {E : Type*} [MeasurableSpace E] (π : Measure E)
    (L : (E → ℝ) → E → ℝ) (f g : E → ℝ) :
    dirichletFormGen π L f g = -∫ x, f x * L g x ∂π := by rfl

/-- **Soft-Decomposition SMC Hypothesis Bundle (`Assumption \ref{a}`, `main.tex:313–327`)**:
encodes a sequence of `n = steps + 1` probability mixture distributions
`μ_k = mixtureMeasure (w k) (ν k)` (`w_{k,i} > 0`, `∑_i w_{k,i} = 1`), bounded Radon–Nikodym
density ratios `0 ≤ gBar j ≤ γ`, reversible continuous-time Markov semigroups `S k`
(`μ_k`-stationary) and component semigroups `Scomp k i` (`ν_{k,i}`-stationary) with compatible
cores `(S k).InCore ⊆ (Scomp k i).InCore`, generator soft decompositions
`⟨g, L_k g⟩_{μ_k} ≤ ∑_i w_{k,i} ⟨g, L_{k,i} g⟩_{ν_{k,i}}` on `(S k).InCore`, and component
log-Sobolev inequalities `Ent_{ν_{k,i}}(g²) ≤ 2 C*_k (-⟨g, L_{k,i} g⟩_{ν_{k,i}})` on
`(Scomp k i).InCore`. -/
structure SoftMixtureSMCAssumptions {E : Type*} [MeasurableSpace E] (steps : ℕ) where
  /-- Number of mixture components `M_k` at each level `k ∈ Fin (steps + 1)`. -/
  numComp : Fin (steps + 1) → ℕ
  /-- Positive mixture weights `w_k^{(i)}` at each level `k`. -/
  w : (k : Fin (steps + 1)) → Fin (numComp k) → ℝ
  /-- Strict positivity of every component weight (`w_k^{(i)} > 0`). -/
  w_pos : ∀ k i, 0 < w k i
  /-- Normalization `∑_i w_k^{(i)} = 1` at each level `k`. -/
  w_sum_one : ∀ k, ∑ i : Fin (numComp k), w k i = 1
  /-- Mixture component probability measures `μ_k^{(i)}`. -/
  ν : (k : Fin (steps + 1)) → Fin (numComp k) → Measure E
  /-- Each mixture component is a probability measure. -/
  ν_prob : ∀ k i, IsProbabilityMeasure (ν k i)
  /-- Normalized density ratio `\bar g_{j,j+1} = dμ_{j+1}/dμ_j`. -/
  gBar : Fin steps → E → ℝ
  /-- Density ratios are bounded measurable. -/
  gBar_bm : ∀ j, IsBoundedMeasurable (gBar j)
  /-- Density ratios are nonnegative. -/
  gBar_nn : ∀ j x, 0 ≤ gBar j x
  /-- Uniform density-ratio upper bound `γ` (`Assumption \ref{a}(2)`). -/
  γ : ℝ
  /-- `γ ≥ 1` (automatic for probability density ratios whenever `steps ≥ 1`). -/
  γ_ge_one : 1 ≤ γ
  /-- Pointwise bound `\bar g_{j,j+1}(x) ≤ γ`. -/
  gBar_le : ∀ j x, gBar j x ≤ γ
  /-- Radon–Nikodym integral identity `∫ \bar g_j · h dμ_j = ∫ h dμ_{j+1}`. -/
  gBar_rn : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
    ∫ x, gBar j x * h x ∂(mixtureMeasure (w j.castSucc) (ν j.castSucc)) =
      ∫ x, h x ∂(mixtureMeasure (w j.succ) (ν j.succ))
  /-- Level-`k` reversible Markov semigroup `P_k^t` with stationary measure `μ_k`. -/
  S : (k : Fin (steps + 1)) → ReversibleMarkovSemigroup (mixtureMeasure (w k) (ν k))
  /-- Component reversible Markov semigroups `P_{k,i}^t` with stationary measures `μ_k^{(i)}`. -/
  Scomp : (k : Fin (steps + 1)) → (i : Fin (numComp k)) → ReversibleMarkovSemigroup (ν k i)
  /-- Core inclusion `(S k).InCore ⊆ (Scomp k i).InCore` at each level `k` and mode `i`. -/
  core_le : ∀ (k : Fin (steps + 1)) (i : Fin (numComp k)) {g : E → ℝ},
    (S k).InCore g → (Scomp k i).InCore g
  /-- Generator soft decomposition (`Assumption \ref{a}(3)`). -/
  soft_decomp : ∀ (k : Fin (steps + 1)) {g : E → ℝ}, (S k).InCore g →
    ∫ x, g x * (S k).L g x ∂(mixtureMeasure (w k) (ν k)) ≤
      ∑ i : Fin (numComp k), w k i * ∫ x, g x * (Scomp k i).L g x ∂(ν k i)
  /-- Maximum component log-Sobolev constant `C*_k > 0` at level `k`. -/
  Cstar : Fin (steps + 1) → ℝ
  /-- Strict positivity of `C*_k`. -/
  Cstar_pos : ∀ k, 0 < Cstar k
  /-- Component log-Sobolev inequality (`Assumption \ref{a}(4)`, standard `2 C*_k` convention). -/
  comp_lsi : ∀ (k : Fin (steps + 1)) (i : Fin (numComp k)) {g : E → ℝ},
    (Scomp k i).InCore g → (∀ x, 0 ≤ g x) →
    (ν k i).entropy (fun x ↦ g x ^ 2) ≤
      2 * Cstar k * (-∫ x, g x * (Scomp k i).L g x ∂(ν k i))

/-- Level-`k` mixture measure `μ_k = ∑_i w_k^{(i)} μ_k^{(i)}`. -/
def SoftMixtureSMCAssumptions.μ {E : Type*} [MeasurableSpace E] {steps : ℕ}
    (A : SoftMixtureSMCAssumptions (E := E) steps) (k : Fin (steps + 1)) : Measure E :=
  mixtureMeasure (A.w k) (A.ν k)

/-- Definitional unfolding lemma for `SoftMixtureSMCAssumptions.μ`. -/
lemma SoftMixtureSMCAssumptions.μ_def {E : Type*} [MeasurableSpace E] {steps : ℕ}
    (A : SoftMixtureSMCAssumptions (E := E) steps) (k : Fin (steps + 1)) :
    A.μ k = mixtureMeasure (A.w k) (A.ν k) := by
  rw [SoftMixtureSMCAssumptions.μ]

/-- Step-`k` Markov mutation kernel `P_k = P_k^{t_k}` at mixing times `t : Fin (steps + 1) → ℝ`. -/
def SoftMixtureSMCAssumptions.kernelAt {E : Type*} [MeasurableSpace E] {steps : ℕ}
    (A : SoftMixtureSMCAssumptions (E := E) steps) (t : Fin (steps + 1) → ℝ)
    (k : Fin (steps + 1)) : Kernel E E :=
  (A.S k).P (t k)

/-- Definitional unfolding lemma for `SoftMixtureSMCAssumptions.kernelAt`. -/
lemma SoftMixtureSMCAssumptions.kernelAt_def {E : Type*} [MeasurableSpace E] {steps : ℕ}
    (A : SoftMixtureSMCAssumptions (E := E) steps) (t : Fin (steps + 1) → ℝ) :
    A.kernelAt t = fun k ↦ (A.S k).P (t k) := by
  ext1 k; rw [SoftMixtureSMCAssumptions.kernelAt]

end Papers.arxiv_2405_19553
