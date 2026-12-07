module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg A. Gottwald, Sebastian Reich,
   "Localized Schr\"odinger Bridge Sampler", arXiv:2409.07968 (v3),
   https://arxiv.org/abs/2409.07968v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2409_07968.LocalizedSampler
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temporal Stochastic Processes and Conditional Multi-Scale Lorenz-96 Closure

Formalizes Sections 4 and 5 of Gottwald and Reich
(`arXiv:2409.07968v3`):
1. **Temporal stochastic processes**: augmented trajectory representation
   $x = (Z(t_0), \dots, Z(t_K)) \in \mathbb{R}^{(K+1)s}$, consecutive time-slice localization
   neighborhoods $\Lambda(\alpha)$ (`temporalBlockIndices`, `temporalLocalization`),
   coordinate locality of `localDrift` and `lsbsSplitStep` under `temporalLocalization`,
   Markov conditional independence across non-adjacent time steps
   (`markovChain_past_condIndep_future_prefix`, `markovChain_past_condIndep_succ`,
   `markovChain_nonadj_past_condIndep_succ`), and the bimodal Langevin SDE drift
   $f(z) = -z^3 + z$.
2. **Conditional localized sampler and multi-scale Lorenz-96 closure**: joint state
   concatenation and splitting (`joinState`, `splitStateZ`, `splitStatePsi`), conditional
   localized split-step sampler (`condLsbsSplitStep`, `condLsbsChain`) inserting the
   conditioning assignment $Z(n) \gets z^\ast$ into Algorithm 1 together with sample-box
   confinement (`condLsbsSplitStep_mem_psiSampleBox`, `condLsbsChain_succ_mem_psiSampleBox`),
   variance-scaled joint inner product on $(z, \psi) \in \mathbb{R}^K \times \mathbb{R}^K$
   (`scaledJointInner`, `scaledLocalTransitionMatrix`), nearest-neighbor closure localization
   stencil $\Lambda(\alpha)$ (`lorenz96Localization`, `lorenz96LocalizationFamily`, `line 839`),
   the coupled slow-fast Lorenz-96 vector field, exact quadratic advection energy conservation
   and dissipation-forcing balance, and empirical/conditional closure steps.

## Main declarations

* `Papers.arxiv_2409_07968.temporalBlockIndices`, `temporalLocalization`: time-slice
  localization neighborhoods $\Lambda(\alpha)$ on `Fin (K + 1) × Fin s` and `Fin ((K + 1) * s)`.
* `Papers.arxiv_2409_07968.markovChain_past_condIndep_succ`,
  `markovChain_nonadj_past_condIndep_succ`, `markovChain_past_condIndep_future_prefix`:
  Markov conditional independence of non-adjacent time steps.
* `Papers.arxiv_2409_07968.bimodalDrift`, `bimodalEMStep`: bimodal Langevin SDE drift and
  Euler--Maruyama discretization.
* `Papers.arxiv_2409_07968.condLsbsSplitStep`, `condLsbsChain`,
  `condLsbsSplitStep_mem_psiSampleBox`, `condLsbsChain_succ_mem_psiSampleBox`:
  conditional localized Schrödinger bridge sampler (Section 5, `main.tex:799`) and
  confinement in the target sample hyperrectangle.
* `Papers.arxiv_2409_07968.scaledJointInner`, `scaledLocalTransitionMatrix`,
  `exists_scaledLocalSinkhornWeights`: variance-scaled joint inner product and Sinkhorn scaling.
* `Papers.arxiv_2409_07968.lorenz96SlowField`, `lorenz96MultiscaleSlow`,
  `lorenz96MultiscaleFastCyclic`: resolved slow and coupled slow-fast Lorenz-96 vector fields.
* `Papers.arxiv_2409_07968.lorenz96Slow_quadratic_sum_zero`,
  `lorenz96Fast_quadratic_sum_zero`, `lorenz96Multiscale_energy_balance`: exact energy balance
  and conservative quadratic nonlinearities of the multi-scale Lorenz-96 system.
* `Papers.arxiv_2409_07968.lorenz96EmpiricalClosure`, `lorenz96ClosureEMStep`,
  `lorenz96ConditionalClosureStep`: empirical subgrid closure term and conditional closure step.

## Source correspondence

* Equations `(759)`--`(839)` in `main.tex`.

## Formalization Notes

* In `main.tex:765`, the index range $l = 0, \dots, K - 2$ omits the final time slice
  $k = K$ ($l = K - 1$); `temporalBlockIndices` covers all slices $k \in \mathrm{Fin}(K + 1)$.
* In `main.tex:761`, the Markov conditional independence remark writes that $Z(t_{k+1})$ is
  conditionally independent of $Z(t_l)$ for $l < k$ and $l > k + 1$ without explicitly naming
  the conditioning variable; we formalize the standard Markov conditional independence statements
  both for past vs. future given $Z(t_k)$ and for $Z(t_l)$ ($l < k$) vs. $Z(t_{k+1})$ given
  $Z(t_k)$.
-/

namespace Papers.arxiv_2409_07968

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

public section

/-- Time-slice localization neighborhood $\Lambda(k, r) \subseteq \mathrm{Fin}(K+1) \times
\mathrm{Fin}\,s$ for an augmented trajectory $x = (Z(t_0), \dots, Z(t_K))$:
for $k = 0$ the neighborhood is $\{0\} \times \mathrm{Fin}\,s$, and for $k = l + 1$ it is
$\{l, l + 1\} \times \mathrm{Fin}\,s$. -/
@[nolint defsWithUnderscore]
def temporalBlockIndices (K s : ℕ) (idx : Fin (K + 1) × Fin s) :
    Finset (Fin (K + 1) × Fin s) :=
  if idx.1.1 = 0 then
    Finset.univ.filter fun p ↦ p.1 = idx.1
  else
    Finset.univ.filter fun p ↦ p.1.1 = idx.1.1 - 1 ∨ p.1 = idx.1

/-- Every coordinate `(k, r)` belongs to its own temporal localization neighborhood. -/
theorem mem_temporalBlockIndices_self (K s : ℕ) (idx : Fin (K + 1) × Fin s) :
    idx ∈ temporalBlockIndices K s idx := by
  simp only [temporalBlockIndices]
  split_ifs
  · simp
  · simp

/-- When `s ≥ 1`, every temporal localization neighborhood `temporalBlockIndices K s idx` is
nonempty. -/
theorem temporalBlockIndices_nonempty (K s : ℕ) (idx : Fin (K + 1) × Fin s) :
    (temporalBlockIndices K s idx).Nonempty :=
  ⟨idx, mem_temporalBlockIndices_self K s idx⟩

/-- Any time slice `p` in `temporalBlockIndices K s (k, r)` has time index `p.1.1 ≤ k.1`. -/
theorem temporalBlockIndices_time_le {K s : ℕ} {idx p : Fin (K + 1) × Fin s}
    (hp : p ∈ temporalBlockIndices K s idx) :
    p.1.1 ≤ idx.1.1 := by
  simp only [temporalBlockIndices] at hp
  split_ifs at hp with h0
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with hprev | hcurr
    · omega
    · rw [hcurr]

/-- Drift function $f(z) = -z^3 + z$ of the bimodal overdamped Langevin SDE
$\dot{Z}(t) = -Z(t)^3 + Z(t) + \sqrt{0.2}\,\dot{B}(t)$. -/
@[nolint defsWithUnderscore]
def bimodalDrift (z : ℝ) : ℝ := -z ^ 3 + z

/-- Definitional formula for `bimodalDrift`. -/
theorem bimodalDrift_def (z : ℝ) : bimodalDrift z = -z ^ 3 + z := by
  simp [bimodalDrift]

/-- Equilibria of `bimodalDrift` are `z = 0` and `z = ±1`. -/
theorem bimodalDrift_eq_zero_iff (z : ℝ) :
    bimodalDrift z = 0 ↔ z = 0 ∨ z = 1 ∨ z = -1 := by
  rw [bimodalDrift_def]
  have hfac : -z ^ 3 + z = -z * (z - 1) * (z + 1) := by ring
  rw [hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | hm1
      · exact Or.inl (neg_eq_zero.mp h0)
      · exact Or.inr (Or.inl (sub_eq_zero.mp hm1))
    · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp h2))
  · rintro (rfl | rfl | rfl) <;> ring

/-- Euler--Maruyama step for the bimodal Langevin SDE with time step
`dt` and standard normal increment `ξ`. -/
@[nolint defsWithUnderscore]
def bimodalEMStep (dt z ξ : ℝ) : ℝ :=
  z + bimodalDrift z * dt + Real.sqrt ((1 / 5 : ℝ) * dt) * ξ

/-- Variance-scaled inner product on joint state-closure pairs `(z, ψ)` (`line 839`):
`⟨(z₁, ψ₁), (z₂, ψ₂)⟩_σ = σ_z⁻¹ * ⟪z₁, z₂⟫ + σ_ψ⁻¹ * ⟪ψ₁, ψ₂⟫`. -/
@[nolint defsWithUnderscore]
def scaledJointInner {dz dψ : ℕ} (σz σψ : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ)) : ℝ :=
  σz⁻¹ * ⟪x₁.1, x₂.1⟫ + σψ⁻¹ * ⟪x₁.2, x₂.2⟫

/-- `scaledJointInner` is symmetric. -/
theorem scaledJointInner_comm {dz dψ : ℕ} (σz σψ : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ)) :
    scaledJointInner σz σψ x₁ x₂ = scaledJointInner σz σψ x₂ x₁ := by
  simp only [scaledJointInner, real_inner_comm]

/-- `scaledJointInner` is nonnegative when `0 < σz` and `0 < σψ`. -/
theorem scaledJointInner_self_nonneg {dz dψ : ℕ} {σz σψ : ℝ} (hσz : 0 < σz) (hσψ : 0 < σψ)
    (x : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ)) :
    0 ≤ scaledJointInner σz σψ x x := by
  simp only [scaledJointInner, real_inner_self_eq_norm_sq]
  positivity

/-- `scaledJointInner` is strictly positive on nonzero `(z, ψ)` when `0 < σz` and `0 < σψ`. -/
theorem scaledJointInner_self_pos {dz dψ : ℕ} {σz σψ : ℝ} (hσz : 0 < σz) (hσψ : 0 < σψ)
    {x : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ)} (hx : x ≠ 0) :
    0 < scaledJointInner σz σψ x x := by
  simp only [scaledJointInner, real_inner_self_eq_norm_sq]
  by_cases hx1 : x.1 = 0
  · have hx2 : x.2 ≠ 0 := fun h2 ↦ hx (Prod.ext hx1 h2)
    have hnorm2 : 0 < ‖x.2‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx2)
    have h1 : 0 ≤ σz⁻¹ * ‖x.1‖ ^ 2 := by positivity
    have h2 : 0 < σψ⁻¹ * ‖x.2‖ ^ 2 := mul_pos (inv_pos.mpr hσψ) hnorm2
    linarith
  · have hnorm1 : 0 < ‖x.1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx1)
    have h1 : 0 < σz⁻¹ * ‖x.1‖ ^ 2 := mul_pos (inv_pos.mpr hσz) hnorm1
    have h2 : 0 ≤ σψ⁻¹ * ‖x.2‖ ^ 2 := by positivity
    linarith

/-- Nearest-neighbor closure localization set $\Lambda(\alpha) \subseteq \mathrm{Fin}\,K \oplus
\mathrm{Fin}\,K$ (`line 839`): $\{\alpha - 1, \alpha, \alpha + 1\}$ in both the $z$-block
(`Sum.inl`) and the $\psi$-block (`Sum.inr`). -/
@[nolint defsWithUnderscore]
def lorenz96Localization (K : ℕ) (α : ZMod K) : Finset (ZMod K ⊕ ZMod K) :=
  {Sum.inl (α - 1), Sum.inl α, Sum.inl (α + 1),
   Sum.inr (α - 1), Sum.inr α, Sum.inr (α + 1)}

/-- For `K ≥ 3`, `lorenz96Localization K α` has exact cardinality `6`. -/
theorem card_lorenz96Localization (K : ℕ) (hK : 3 ≤ K) (α : ZMod K) :
    (lorenz96Localization K α).card = 6 := by
  have : Fact (1 < K) := ⟨by omega⟩
  have hne_one : (1 : ZMod K) ≠ 0 := one_ne_zero
  have hne_two : (2 : ZMod K) ≠ 0 := by
    intro h2
    have hdvd : K ∣ 2 := (ZMod.natCast_eq_zero_iff 2 K).mp (by exact_mod_cast h2)
    have hle : K ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h1 : α - 1 ≠ α := fun h0 ↦ hne_one (by linear_combination -h0)
  have h2 : α - 1 ≠ α + 1 := fun h0 ↦ hne_two (by linear_combination -h0)
  have h3 : α ≠ α + 1 := fun h0 ↦ hne_one (by linear_combination -h0)
  simp [lorenz96Localization, h1, h2, h3]

/-- Resolved slow Lorenz-96 vector field $G_k(z) = -z_{k-1}(z_{k-2} - z_{k+1}) - z_k + F$ on
cyclic lattice `ZMod K`. -/
@[nolint defsWithUnderscore]
def lorenz96SlowField {K : ℕ} (F : ℝ) (z : ZMod K → ℝ) (k : ZMod K) : ℝ :=
  -z (k - 1) * (z (k - 2) - z (k + 1)) - z k + F

/-- Coupled multi-scale Lorenz-96 slow tendency (eq. `(82a)`):
$\dot{z}_k = G_k(z) - \frac{hc}{b} \sum_{j \in \mathrm{Fin}\,J} y_{j, k}$. -/
@[nolint defsWithUnderscore]
def lorenz96MultiscaleSlow {K J : ℕ} (F h c b : ℝ)
    (z : ZMod K → ℝ) (y : Fin J → ZMod K → ℝ) (k : ZMod K) : ℝ :=
  lorenz96SlowField F z k - (h * c / b) * ∑ j : Fin J, y j k

/-- Coupled multi-scale Lorenz-96 fast tendency (eq. `(82b)`) with cyclic fast-variable
boundary condition $y_{j+J, k} = y_{j, k+1}$ represented on cyclic index `ZMod (K * J)`:
$\dot{y}_m = -c b \, y_{m+1} (y_{m+2} - y_{m-1}) - c \, y_m + \frac{hc}{b} z_{\mathrm{slow}(m)}$.
-/
@[nolint defsWithUnderscore]
def lorenz96MultiscaleFastCyclic {K M : ℕ} (h c b : ℝ)
    (slowOf : ZMod M → ZMod K) (z : ZMod K → ℝ) (y : ZMod M → ℝ) (m : ZMod M) : ℝ :=
  -c * b * y (m + 1) * (y (m + 2) - y (m - 1)) - c * y m + (h * c / b) * z (slowOf m)

/-- **Energy conservation of the slow Lorenz-96 quadratic advection term**:
$\sum_{k \in \mathrm{ZMod}\,K} z_k \bigl(-z_{k-1}(z_{k-2} - z_{k+1})\bigr) = 0$. -/
theorem lorenz96Slow_quadratic_sum_zero {K : ℕ} [NeZero K] (z : ZMod K → ℝ) :
    ∑ k : ZMod K, z k * (-z (k - 1) * (z (k - 2) - z (k + 1))) = 0 := by
  have hterm : ∀ k : ZMod K,
      z k * (-z (k - 1) * (z (k - 2) - z (k + 1))) =
        z k * z (k - 1) * z (k + 1) - z k * z (k - 1) * z (k - 2) := fun k ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ k : ZMod K, z k * z (k - 1) * z (k + 1) =
      ∑ k : ZMod K, z k * z (k - 1) * z (k - 2) := by
    refine Fintype.sum_bijective (fun k : ZMod K ↦ k + 1) (Equiv.addRight 1).bijective _ _ ?_
    intro k
    have hk1 : k + 1 - 1 = k := add_sub_cancel_right k 1
    have hk2 : k + 1 - 2 = k - 1 := by ring
    rw [hk1, hk2]
    ring
  rw [hshift, sub_self]

/-- **Energy conservation of the fast Lorenz-96 quadratic advection term**:
$\sum_{m \in \mathrm{ZMod}\,M} y_m \bigl(-c b \, y_{m+1}(y_{m+2} - y_{m-1})\bigr) = 0$. -/
theorem lorenz96Fast_quadratic_sum_zero {M : ℕ} [NeZero M] (c b : ℝ) (y : ZMod M → ℝ) :
    ∑ m : ZMod M, y m * (-c * b * y (m + 1) * (y (m + 2) - y (m - 1))) = 0 := by
  have hterm : ∀ m : ZMod M,
      y m * (-c * b * y (m + 1) * (y (m + 2) - y (m - 1))) =
        (c * b) * (y m * y (m + 1) * y (m - 1) - y m * y (m + 1) * y (m + 2)) := fun m ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift : ∑ m : ZMod M, y m * y (m + 1) * y (m - 1) =
      ∑ m : ZMod M, y m * y (m + 1) * y (m + 2) := by
    refine Fintype.sum_bijective (fun m : ZMod M ↦ m - 1) (Equiv.subRight 1).bijective _ _ ?_
    intro m
    have hm1 : m - 1 + 1 = m := sub_add_cancel m 1
    have hm2 : m - 1 + 2 = m + 1 := by ring
    rw [hm1, hm2]
    ring
  rw [hshift, sub_self, mul_zero]

/-- **Exact dissipation-forcing energy balance for the multi-scale Lorenz-96 vector field**: for
any fiber projection `slowOf : ZMod M → ZMod K`, the inner product of
`(z, y)` with the coupled tendency `(dz/dt, dy/dt)` equals
`F * ∑ k, z k - ∑ k, z k ^ 2 - c * ∑ m, y m ^ 2` (all quadratic advection terms and slow-fast
coupling terms cancel identically). -/
theorem lorenz96Multiscale_energy_balance {K M : ℕ} [NeZero K] [NeZero M] (F h c b : ℝ)
    (slowOf : ZMod M → ZMod K) (z : ZMod K → ℝ) (y : ZMod M → ℝ) :
    (∑ k : ZMod K, z k *
        (lorenz96SlowField F z k - (h * c / b) * ∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k),
          y m)) +
      (∑ m : ZMod M, y m * lorenz96MultiscaleFastCyclic h c b slowOf z y m) =
      F * (∑ k : ZMod K, z k) - (∑ k : ZMod K, z k ^ 2) - c * (∑ m : ZMod M, y m ^ 2) := by
  have hslow_expand : ∑ k : ZMod K, z k *
      (lorenz96SlowField F z k -
        (h * c / b) * ∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k), y m) =
      (∑ k : ZMod K, z k * (-z (k - 1) * (z (k - 2) - z (k + 1)))) -
        (∑ k : ZMod K, z k ^ 2) + F * (∑ k : ZMod K, z k) -
        (h * c / b) * ∑ k : ZMod K, z k *
          ∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k), y m := by
    have h1 : ∀ k : ZMod K, z k *
        (lorenz96SlowField F z k -
          (h * c / b) * ∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k), y m) =
        z k * (-z (k - 1) * (z (k - 2) - z (k + 1))) - z k ^ 2 + F * z k -
          (h * c / b) * (z k * ∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k), y m) := by
      intro k
      simp only [lorenz96SlowField]
      ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hfast_expand :
      ∑ m : ZMod M, y m * lorenz96MultiscaleFastCyclic h c b slowOf z y m =
        (∑ m : ZMod M, y m * (-c * b * y (m + 1) * (y (m + 2) - y (m - 1)))) -
          c * (∑ m : ZMod M, y m ^ 2) + (h * c / b) * ∑ m : ZMod M, y m * z (slowOf m) := by
    have h2 : ∀ m : ZMod M, y m * lorenz96MultiscaleFastCyclic h c b slowOf z y m =
        y m * (-c * b * y (m + 1) * (y (m + 2) - y (m - 1))) - c * y m ^ 2 +
          (h * c / b) * (y m * z (slowOf m)) := by
      intro m
      simp only [lorenz96MultiscaleFastCyclic]
      ring
    simp_rw [h2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcoupling :
      (∑ k : ZMod K, z k * ∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k), y m) =
        ∑ m : ZMod M, y m * z (slowOf m) := by
    have hfiber : ∀ k : ZMod K,
        z k * (∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k), y m) =
          ∑ m ∈ Finset.univ.filter (fun m ↦ slowOf m = k), y m * z (slowOf m) := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [hm, mul_comm]
    simp_rw [hfiber]
    exact Finset.sum_fiberwise Finset.univ slowOf (fun m ↦ y m * z (slowOf m))
  rw [hslow_expand, hfast_expand, lorenz96Slow_quadratic_sum_zero,
    lorenz96Fast_quadratic_sum_zero, hcoupling]
  ring

/-- Empirical subgrid closure estimate $\psi^{(j)} = \frac{z^{(j+1)} - z^{(j)}}{\Delta t} -
G(z^{(j)})$ (`eq. (827)`). -/
@[nolint defsWithUnderscore]
def lorenz96EmpiricalClosure {K : ℕ} (F dt : ℝ) (zCurr zNext : ZMod K → ℝ)
    (k : ZMod K) : ℝ :=
  (zNext k - zCurr k) / dt - lorenz96SlowField F zCurr k

/-- Euler discretization step of the slow closure model
$z(m+1) = z(m) + (G(z(m)) + \psi(m \mid z(m))) \, \Delta t$. -/
@[nolint defsWithUnderscore]
def lorenz96ClosureEMStep {K : ℕ} (F dt : ℝ) (z ψ : ZMod K → ℝ) (k : ZMod K) : ℝ :=
  z k + (lorenz96SlowField F z k + ψ k) * dt

/-- Consistency identity: substituting `lorenz96EmpiricalClosure F dt zCurr zNext` into
`lorenz96ClosureEMStep` recovers `zNext` identically whenever `dt ≠ 0`. -/
theorem lorenz96ClosureEMStep_empirical_eq {K : ℕ} (F : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (zCurr zNext : ZMod K → ℝ) :
    lorenz96ClosureEMStep F dt zCurr (lorenz96EmpiricalClosure F dt zCurr zNext) = zNext := by
  ext k
  simp only [lorenz96ClosureEMStep, lorenz96EmpiricalClosure]
  field_simp [hdt]
  ring

/-! ### Section 4: Temporal Localization Family and Markov Conditional Independence -/

/-- Localization family on augmented trajectories $x = (Z(t_0), \dots, Z(t_K)) \in
\mathbb{R}^{(K+1)s}$ obtained by transporting `temporalBlockIndices K s` along
`finProdFinEquiv : Fin (K + 1) × Fin s ≃ Fin ((K + 1) * s)` (`main.tex:761-765`). -/
@[nolint defsWithUnderscore]
def temporalLocalization (K s : ℕ) : LocalizationFamily ((K + 1) * s) :=
  fun α ↦ (temporalBlockIndices K s (finProdFinEquiv.symm α)).map finProdFinEquiv.toEmbedding

/-- Membership characterization for `temporalLocalization`. -/
theorem mem_temporalLocalization_iff (K s : ℕ) (α β : Fin ((K + 1) * s)) :
    β ∈ temporalLocalization K s α ↔
      finProdFinEquiv.symm β ∈ temporalBlockIndices K s (finProdFinEquiv.symm α) := by
  simp [temporalLocalization]

/-- **Temporal locality of `localDrift`**: under `temporalLocalization K s`, the `(k, r)`-th
component of $m_{\mathrm{loc}}(x; \epsilon)$ depends on the augmented trajectory $x$ solely
through the current time slice $Z(t_k)$ (and the previous time slice $Z(t_{k-1})$ when
$k \ge 1$). -/
theorem localDrift_temporalLocalization_depends_only_on_adjacent {K s M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin ((K + 1) * s))) (ε : ℝ)
    (v : Fin ((K + 1) * s) → Fin M → ℝ) (k : Fin (K + 1)) (r : Fin s)
    {x y : EuclideanSpace ℝ (Fin ((K + 1) * s))}
    (hadj : ∀ p : Fin (K + 1) × Fin s,
      (p.1 = k ∨ (k.1 ≠ 0 ∧ p.1.1 = k.1 - 1)) →
        x (finProdFinEquiv p) = y (finProdFinEquiv p)) :
    localDrift X (temporalLocalization K s) ε v x (finProdFinEquiv (k, r)) =
      localDrift X (temporalLocalization K s) ε v y (finProdFinEquiv (k, r)) := by
  refine localDrift_depends_only_on_local X (temporalLocalization K s) ε v
    (finProdFinEquiv (k, r)) ?_
  ext ⟨β, hβ⟩
  rw [restrictCoord_apply, restrictCoord_apply]
  rw [mem_temporalLocalization_iff, Equiv.symm_apply_apply] at hβ
  have hxy : x (finProdFinEquiv (finProdFinEquiv.symm β)) =
      y (finProdFinEquiv (finProdFinEquiv.symm β)) := by
    refine hadj (finProdFinEquiv.symm β) ?_
    simp only [temporalBlockIndices] at hβ
    split_ifs at hβ with hk0
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      exact Or.inl hβ
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      rcases hβ with hprev | hcurr
      · exact Or.inr ⟨hk0, hprev⟩
      · exact Or.inl hcurr
  simpa only [Equiv.apply_symm_apply] using hxy

/-- **Temporal locality of `lsbsSplitStep`**: under `temporalLocalization K s`, the `(k, r)`-th
component of the Algorithm 1 split-step update depends on `(x, ξ)` solely through the adjacent
time slices $Z(t_k)$ (and $Z(t_{k-1})$ when $k \ge 1$). -/
theorem lsbsSplitStep_temporalLocalization_depends_only_on_adjacent {K s M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin ((K + 1) * s))) (ε : ℝ)
    (v : Fin ((K + 1) * s) → Fin M → ℝ) (k : Fin (K + 1)) (r : Fin s)
    {x y ξ η : EuclideanSpace ℝ (Fin ((K + 1) * s))}
    (hx : ∀ p : Fin (K + 1) × Fin s,
      (p.1 = k ∨ (k.1 ≠ 0 ∧ p.1.1 = k.1 - 1)) →
        x (finProdFinEquiv p) = y (finProdFinEquiv p))
    (hξ : ∀ p : Fin (K + 1) × Fin s,
      (p.1 = k ∨ (k.1 ≠ 0 ∧ p.1.1 = k.1 - 1)) →
        ξ (finProdFinEquiv p) = η (finProdFinEquiv p)) :
    lsbsSplitStep X (temporalLocalization K s) ε v x ξ (finProdFinEquiv (k, r)) =
      lsbsSplitStep X (temporalLocalization K s) ε v y η (finProdFinEquiv (k, r)) := by
  simp only [lsbsSplitStep_apply, ← localDrift_apply]
  refine localDrift_temporalLocalization_depends_only_on_adjacent X ε v k r ?_
  intro p hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx p hp, hξ p hp]

private lemma map_compProd_comap {α α' β : Type*} [MeasurableSpace α] [MeasurableSpace α']
    [MeasurableSpace β] (η : Measure α) [IsFiniteMeasure η] (κ : Kernel α' β) [IsMarkovKernel κ]
    {f : α → α'} (hf : Measurable f) :
    (η ⊗ₘ (κ.comap f hf)).map (Prod.map f id) = (η.map f) ⊗ₘ κ := by
  refine Measure.ext_prod fun {A' B} hA' hB ↦ ?_
  have hpre : Prod.map f id ⁻¹' (A' ×ˢ B) = (f ⁻¹' A') ×ˢ B := by
    ext ⟨x, y⟩
    simp
  rw [Measure.map_apply (hf.prodMap measurable_id) (hA'.prod hB), hpre,
    Measure.compProd_apply (hf hA' |>.prod hB),
    Measure.compProd_apply (hA'.prod hB)]
  have h1 : ∀ a : α, (κ.comap f hf a) (Prod.mk a ⁻¹' ((f ⁻¹' A') ×ˢ B)) =
      (f ⁻¹' A').indicator (fun x ↦ κ (f x) B) a := by
    intro a
    by_cases ha : f a ∈ A'
    · simp [ha, Kernel.comap_apply]
    · simp [ha]
  have h2 : ∀ a' : α', (κ a') (Prod.mk a' ⁻¹' (A' ×ˢ B)) =
      A'.indicator (fun x ↦ κ x B) a' := by
    intro a'
    by_cases ha' : a' ∈ A'
    · simp [ha']
    · simp [ha']
  simp_rw [h1, h2]
  rw [lintegral_indicator (hf hA'), lintegral_indicator hA',
    setLIntegral_map hA' (κ.measurable_coe hB) hf]

private lemma map_compProd_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (η : Measure α) [IsFiniteMeasure η] (κ : Kernel α β) [IsMarkovKernel κ]
    {g : β → γ} (hg : Measurable g) :
    (η ⊗ₘ κ).map (Prod.map id g) = η ⊗ₘ (κ.map g) := by
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  have hpre : Prod.map id g ⁻¹' (A ×ˢ C) = A ×ˢ (g ⁻¹' C) := by
    ext ⟨x, y⟩
    simp
  rw [Measure.map_apply (measurable_id.prodMap hg) (hA.prod hC), hpre,
    Measure.compProd_apply (hA.prod (hg hC)),
    Measure.compProd_apply (hA.prod hC)]
  have h1 : ∀ a : α, κ a (Prod.mk a ⁻¹' (A ×ˢ (g ⁻¹' C))) =
      A.indicator (fun x ↦ κ x (g ⁻¹' C)) a := by
    intro a
    by_cases ha : a ∈ A <;> simp [ha]
  have h2 : ∀ a : α, (κ.map g a) (Prod.mk a ⁻¹' (A ×ˢ C)) =
      A.indicator (fun x ↦ κ x (g ⁻¹' C)) a := by
    intro a
    by_cases ha : a ∈ A <;> simp [ha, Kernel.map_apply' _ hg _ hC]
  simp_rw [h1, h2]

private lemma compProd_deterministic_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : Measure α) [IsFiniteMeasure η] {f : α → β} (hf : Measurable f) :
    η ⊗ₘ Kernel.deterministic f hf = η.map (fun a ↦ (a, f a)) := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply (hA.prod hB),
    Measure.map_apply (by fun_prop : Measurable fun a ↦ (a, f a)) (hA.prod hB)]
  have h1 : ∀ a : α, Kernel.deterministic f hf a (Prod.mk a ⁻¹' (A ×ˢ B)) =
      (A ∩ f ⁻¹' B).indicator (fun _ ↦ (1 : ENNReal)) a := by
    intro a
    by_cases ha : a ∈ A <;> by_cases hb : f a ∈ B <;>
      simp [ha, hb, Kernel.deterministic_apply' _ _ hB]
  simp_rw [h1, lintegral_indicator (hA.inter (hf hB)), setLIntegral_const, one_mul]
  rfl

private def futureStepStep {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (m : ℕ) : Kernel (S × (Fin m → S)) S :=
  match m with
  | 0 => κ.comap Prod.fst measurable_fst
  | m' + 1 => κ.comap (fun p : S × (Fin (m' + 1) → S) ↦ p.2 (Fin.last m'))
      ((measurable_pi_apply (Fin.last m')).comp measurable_snd)

private instance isMarkovKernel_futureStepStep {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) : IsMarkovKernel (futureStepStep κ m) := by
  cases m <;> dsimp [futureStepStep] <;> infer_instance

private lemma measurable_finSnoc {S : Type*} [MeasurableSpace S] (m : ℕ) :
    Measurable (fun p : (Fin m → S) × S ↦ Fin.snoc (α := fun _ ↦ S) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro i
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst

private def futureStepKernel {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) : (m : ℕ) → Kernel S (Fin m → S)
  | 0 => Kernel.deterministic (fun _ ↦ Fin.elim0) (by fun_prop)
  | m + 1 => (futureStepKernel κ m ⊗ₖ futureStepStep κ m).map
      (fun p : (Fin m → S) × S ↦ Fin.snoc (α := fun _ ↦ S) p.1 p.2)

private instance isMarkovKernel_futureStepKernel {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (m : ℕ) : IsMarkovKernel (futureStepKernel κ m) := by
  induction m with
  | zero => dsimp [futureStepKernel]; infer_instance
  | succ m ih =>
    have : IsMarkovKernel (futureStepKernel κ m) := ih
    dsimp [futureStepKernel]
    exact Kernel.IsMarkovKernel.map _ (measurable_finSnoc m)

private lemma hasLaw_prefix_of_markovChainLaw {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} [IsFiniteMeasure ν]
    {κ : Kernel S S} [IsMarkovKernel κ] {Z : ℕ → Ω → S} (hZ : ∀ n, Measurable (Z n))
    (h_law : HasLaw (fun ω n ↦ Z n ω) (TauCeti.Probability.markovChainLaw ν κ) μ) (n : ℕ) :
    μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ Z i.1 ω), Z (n + 1) ω)) =
      (μ.map fun ω (i : Fin (n + 1)) ↦ Z i.1 ω) ⊗ₘ
        κ.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
  have h1 := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ n
  have hmeas_path : Measurable (fun ω (m : ℕ) ↦ Z m ω) := measurable_pi_iff.mpr hZ
  have hmeas_pref : Measurable (fun w : ℕ → S ↦ fun i : Fin (n + 1) ↦ w i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmap1 : μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ Z i.1 ω), Z (n + 1) ω)) =
      (TauCeti.Probability.markovChainLaw ν κ).map
        (fun w ↦ ((fun i : Fin (n + 1) ↦ w i.1), w (n + 1))) := by
    rw [← h_law.map_eq,
      Measure.map_map (hmeas_pref.prodMk (measurable_pi_apply (n + 1))) hmeas_path]
    rfl
  have hmap2 : μ.map (fun ω (i : Fin (n + 1)) ↦ Z i.1 ω) =
      (TauCeti.Probability.markovChainLaw ν κ).map (fun w (i : Fin (n + 1)) ↦ w i.1) := by
    rw [← h_law.map_eq, Measure.map_map hmeas_pref hmeas_path]
    rfl
  rw [hmap1, hmap2, h1]

private lemma map_past_curr_future_eq_compProd {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure S} [IsFiniteMeasure ν]
    {κ : Kernel S S} [IsMarkovKernel κ] {Z : ℕ → Ω → S} (hZ : ∀ n, Measurable (Z n))
    (h_law : HasLaw (fun ω n ↦ Z n ω) (TauCeti.Probability.markovChainLaw ν κ) μ) (k : ℕ) :
    ∀ m : ℕ,
      μ.map (fun ω ↦ ((Z k ω, fun i : Fin k ↦ Z i.1 ω), fun j : Fin m ↦ Z (k + 1 + j.1) ω)) =
        (μ.map fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω)) ⊗ₘ
          ((futureStepKernel κ m).prodMkRight (Fin k → S)) := by
  intro m
  induction m with
  | zero =>
    have hker : (futureStepKernel κ 0).prodMkRight (Fin k → S) =
        Kernel.deterministic (fun _ : S × (Fin k → S) ↦ (Fin.elim0 : Fin 0 → S))
          (by fun_prop) := by
      ext p s hs
      simp [futureStepKernel, Kernel.prodMkRight_apply, Kernel.deterministic_apply' _ _ hs]
    have hconst_meas : Measurable (fun a : S × (Fin k → S) ↦ (a, (Fin.elim0 : Fin 0 → S))) :=
      measurable_id.prodMk measurable_const
    have hpc_meas : Measurable (fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω)) :=
      (hZ k).prodMk (measurable_pi_iff.mpr fun i : Fin k ↦ hZ i.1)
    rw [hker, compProd_deterministic_eq_map, Measure.map_map hconst_meas hpc_meas]
    congr 1
    funext ω
    exact Prod.ext rfl (Subsingleton.elim _ _)
  | succ m ih =>
    have hpref := hasLaw_prefix_of_markovChainLaw hZ h_law (k + m)
    let splitFn : (Fin (k + m + 1) → S) → (S × (Fin k → S)) × (Fin m → S) :=
      fun w ↦ ((w ⟨k, by omega⟩, fun i : Fin k ↦ w ⟨i.1, by omega⟩),
        fun j : Fin m ↦ w ⟨k + 1 + j.1, by omega⟩)
    have hsplit_meas : Measurable splitFn := by fun_prop
    let η : Kernel ((S × (Fin k → S)) × (Fin m → S)) S :=
      ((futureStepStep κ m).prodMkRight (Fin k → S)).comap
        (fun q : (S × (Fin k → S)) × (Fin m → S) ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop)
    have hη_eq : κ.comap (fun w : Fin (k + m + 1) → S ↦ w (Fin.last (k + m)))
        (measurable_pi_apply (Fin.last (k + m))) = η.comap splitFn hsplit_meas := by
      ext w s hs
      cases m with
      | zero =>
        simp [η, futureStepStep, splitFn, Kernel.comap_apply, Kernel.prodMkRight_apply, Fin.last]
      | succ m' =>
        simp only [η, futureStepStep, splitFn, Kernel.comap_apply, Kernel.prodMkRight_apply]
        exact congr_arg (fun i : Fin (k + (m' + 1) + 1) ↦ κ (w i) s)
          (Fin.ext (by dsimp [Fin.last]; omega))
    have hη_eq2 : η = (futureStepStep κ m).comap
        (fun q : (S × (Fin k → S)) × (Fin m → S) ↦ (q.1.1, q.2)) (by fun_prop) := by
      ext q s hs
      simp [η, Kernel.comap_apply, Kernel.prodMkRight_apply]
    rw [hη_eq] at hpref
    have hstep1 := congr_arg (Measure.map (Prod.map splitFn id)) hpref
    rw [map_compProd_comap _ η hsplit_meas] at hstep1
    have hmap_lhs :
        (μ.map (fun ω ↦ ((fun i : Fin (k + m + 1) ↦ Z i.1 ω), Z (k + m + 1) ω))).map
          (Prod.map splitFn id) =
          μ.map (fun ω ↦ (((Z k ω, fun i : Fin k ↦ Z i.1 ω),
            fun j : Fin m ↦ Z (k + 1 + j.1) ω), Z (k + m + 1) ω)) := by
      rw [Measure.map_map (hsplit_meas.prodMap measurable_id)
        ((measurable_pi_iff.mpr fun i : Fin (k + m + 1) ↦ hZ i.1).prodMk (hZ (k + m + 1)))]
      rfl
    have hmap_pref :
        (μ.map fun ω (i : Fin (k + m + 1)) ↦ Z i.1 ω).map splitFn =
          μ.map (fun ω ↦ ((Z k ω, fun i : Fin k ↦ Z i.1 ω),
            fun j : Fin m ↦ Z (k + 1 + j.1) ω)) := by
      rw [Measure.map_map hsplit_meas (measurable_pi_iff.mpr fun i : Fin (k + m + 1) ↦ hZ i.1)]
      rfl
    rw [hmap_lhs, hmap_pref, ih, hη_eq2] at hstep1
    let snocFn : (Fin m → S) × S → (Fin (m + 1) → S) :=
      fun p ↦ Fin.snoc (α := fun _ ↦ S) p.1 p.2
    have hsnoc_meas : Measurable snocFn := measurable_finSnoc m
    have hstep2 := congr_arg (Measure.map (Prod.map id snocFn ∘ MeasurableEquiv.prodAssoc)) hstep1
    have hmeas_omega : Measurable (fun ω ↦ (((Z k ω, fun i : Fin k ↦ Z i.1 ω),
        fun j : Fin m ↦ Z (k + 1 + j.1) ω), Z (k + m + 1) ω)) :=
      (((hZ k).prodMk (measurable_pi_iff.mpr fun i : Fin k ↦ hZ i.1)).prodMk
        (measurable_pi_iff.mpr fun j : Fin m ↦ hZ (k + 1 + j.1))).prodMk (hZ (k + m + 1))
    rw [Measure.map_map ((measurable_id.prodMap hsnoc_meas).comp
        MeasurableEquiv.prodAssoc.measurable) hmeas_omega] at hstep2
    have hlhs_fin :
        (fun ω ↦ (Prod.map id snocFn ∘ MeasurableEquiv.prodAssoc)
          (((Z k ω, fun i : Fin k ↦ Z i.1 ω), fun j : Fin m ↦ Z (k + 1 + j.1) ω),
            Z (k + m + 1) ω)) =
          fun ω ↦ ((Z k ω, fun i : Fin k ↦ Z i.1 ω),
            fun j : Fin (m + 1) ↦ Z (k + 1 + j.1) ω) := by
      funext ω
      refine Prod.ext (Prod.ext rfl rfl) ?_
      ext j
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq, snocFn,
        MeasurableEquiv.prodAssoc]
      refine Fin.lastCases ?_ ?_ j
      · dsimp only [Equiv.prodAssoc]
        change Fin.snoc (α := fun _ ↦ S) (fun j : Fin m ↦ Z (k + 1 + j.1) ω)
          (Z (k + m + 1) ω) (Fin.last m) = Z (k + 1 + m) ω
        rw [Fin.snoc_last]
        congr 1
        omega
      · intro i
        simp [Equiv.prodAssoc]
    have hstep2_rhs :
        ((μ.map fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω)) ⊗ₘ
          ((futureStepKernel κ m).prodMkRight (Fin k → S)) ⊗ₘ
          (futureStepStep κ m).comap
            (fun q : (S × (Fin k → S)) × (Fin m → S) ↦ (q.1.1, q.2)) (by fun_prop)).map
          (Prod.map id snocFn ∘ MeasurableEquiv.prodAssoc) =
          (μ.map fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω)) ⊗ₘ
            ((futureStepKernel κ (m + 1)).prodMkRight (Fin k → S)) := by
      rw [← Measure.map_map (measurable_id.prodMap hsnoc_meas) MeasurableEquiv.prodAssoc.measurable,
        Measure.compProd_assoc', map_compProd_snd _ _ hsnoc_meas]
      congr 1
      ext p s hs
      dsimp only [futureStepKernel]
      rw [Kernel.prodMkRight_apply, Kernel.map_apply' _ hsnoc_meas _ hs,
        Kernel.map_apply' _ hsnoc_meas _ hs,
        Kernel.compProd_apply (hsnoc_meas hs),
        Kernel.compProd_apply (hsnoc_meas hs)]
      simp only [Kernel.prodMkRight_apply, Kernel.comap_apply]
    rw [← hstep2_rhs, ← hstep2]
    exact congr_arg (fun f ↦ μ.map f) hlhs_fin.symm

/-- **Markov past-vs-future conditional independence (`main.tex:761`)**:
for any homogeneous Markov chain $Z$ on a standard Borel space $S$, at every time index $k$ and
for every future horizon $m$, the entire past $(Z_0, \dots, Z_{k-1})$ and the future block
$(Z_{k+1}, \dots, Z_{k+m})$ are conditionally independent given $Z_k$. -/
theorem markovChain_past_condIndep_future_prefix {Ω S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure S} [IsFiniteMeasure ν]
    {κ : Kernel S S} [IsMarkovKernel κ] {Z : ℕ → Ω → S} (hZ : ∀ n, Measurable (Z n))
    (h_law : HasLaw (fun ω n ↦ Z n ω) (TauCeti.Probability.markovChainLaw ν κ) μ) (k m : ℕ) :
    (fun ω (i : Fin k) ↦ Z i.1 ω) ⟂ᵢ[Z k, hZ k; μ] (fun ω (j : Fin m) ↦ Z (k + 1 + j.1) ω) := by
  have hmeas_past : Measurable (fun ω (i : Fin k) ↦ Z i.1 ω) :=
    measurable_pi_iff.mpr fun i ↦ hZ i.1
  have hmeas_fut : Measurable (fun ω (j : Fin m) ↦ Z (k + 1 + j.1) ω) :=
    measurable_pi_iff.mpr fun j ↦ hZ (k + 1 + j.1)
  rw [ProbabilityTheory.condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    hmeas_fut hmeas_past (hZ k)]
  have hjoint := map_past_curr_future_eq_compProd hZ h_law k m
  have hcd_joint :
      condDistrib (fun ω (j : Fin m) ↦ Z (k + 1 + j.1) ω)
        (fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω)) μ =ᵐ[
          μ.map (fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω))]
        (futureStepKernel κ m).prodMkRight (Fin k → S) :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      ((hZ k).prodMk hmeas_past) hmeas_fut hjoint
  have hmarg :
      μ.map (fun ω ↦ (Z k ω, fun j : Fin m ↦ Z (k + 1 + j.1) ω)) =
        (μ.map (Z k)) ⊗ₘ futureStepKernel κ m := by
    have hp := congr_arg (Measure.map (Prod.map Prod.fst id)) hjoint
    rw [Measure.map_map (measurable_fst.prodMap measurable_id)
        (((hZ k).prodMk hmeas_past).prodMk hmeas_fut)] at hp
    have hmap_curr :
        (μ.map fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω)).map Prod.fst = μ.map (Z k) := by
      rw [Measure.map_map measurable_fst ((hZ k).prodMk hmeas_past)]
      rfl
    have hrhs :
        ((μ.map fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω)) ⊗ₘ
          ((futureStepKernel κ m).prodMkRight (Fin k → S))).map (Prod.map Prod.fst id) =
          (μ.map (Z k)) ⊗ₘ futureStepKernel κ m := by
      rw [← hmap_curr]
      have heq : (futureStepKernel κ m).prodMkRight (Fin k → S) =
          (futureStepKernel κ m).comap Prod.fst measurable_fst := rfl
      rw [heq, map_compProd_comap _ (futureStepKernel κ m) measurable_fst]
    rw [hrhs] at hp
    exact hp
  have hcd_curr :
      condDistrib (fun ω (j : Fin m) ↦ Z (k + 1 + j.1) ω) (Z k) μ =ᵐ[μ.map (Z k)]
        futureStepKernel κ m :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hZ k) hmeas_fut hmarg
  have hcd_curr_prod :
      (condDistrib (fun ω (j : Fin m) ↦ Z (k + 1 + j.1) ω) (Z k) μ).prodMkRight (Fin k → S) =ᵐ[
          μ.map (fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω))]
        (futureStepKernel κ m).prodMkRight (Fin k → S) := by
    have hmap_fst :
        (μ.map (fun ω ↦ (Z k ω, fun i : Fin k ↦ Z i.1 ω))).map Prod.fst = μ.map (Z k) := by
      rw [Measure.map_map measurable_fst ((hZ k).prodMk hmeas_past)]
      rfl
    rw [← hmap_fst] at hcd_curr
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hcd_curr] with p hp
    simp only [Kernel.prodMkRight_apply, hp]
  exact hcd_joint.trans hcd_curr_prod.symm

/-- **One-step Markov past conditional independence (`main.tex:761`)**:
for any homogeneous Markov chain $Z$ on a standard Borel space $S$, the past trajectory
$(Z_0, \dots, Z_{k-1})$ and $Z_{k+1}$ are conditionally independent given $Z_k$. -/
theorem markovChain_past_condIndep_succ {Ω S : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure S} [IsFiniteMeasure ν]
    {κ : Kernel S S} [IsMarkovKernel κ] {Z : ℕ → Ω → S} (hZ : ∀ n, Measurable (Z n))
    (h_law : HasLaw (fun ω n ↦ Z n ω) (TauCeti.Probability.markovChainLaw ν κ) μ) (k : ℕ) :
    (fun ω (i : Fin k) ↦ Z i.1 ω) ⟂ᵢ[Z k, hZ k; μ] Z (k + 1) := by
  have h := markovChain_past_condIndep_future_prefix hZ h_law k 1
  exact h.comp measurable_id (measurable_pi_apply 0)

/-- **Pairwise non-adjacent Markov conditional independence (`main.tex:761`)**:
for any $l < k$, $Z(t_l)$ and $Z(t_{k+1})$ are conditionally independent given $Z(t_k)$. -/
theorem markovChain_nonadj_past_condIndep_succ {Ω S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure S} [IsFiniteMeasure ν]
    {κ : Kernel S S} [IsMarkovKernel κ] {Z : ℕ → Ω → S} (hZ : ∀ n, Measurable (Z n))
    (h_law : HasLaw (fun ω n ↦ Z n ω) (TauCeti.Probability.markovChainLaw ν κ) μ)
    {l k : ℕ} (hlk : l < k) :
    Z l ⟂ᵢ[Z k, hZ k; μ] Z (k + 1) := by
  have hc := (markovChain_past_condIndep_succ hZ h_law k).comp
    (measurable_pi_apply ⟨l, hlk⟩) measurable_id
  exact hc

/-- **Future non-adjacent Markov conditional independence (`main.tex:761`)**:
for any $r > k + 1$, $(Z(t_0), \dots, Z(t_k))$ and $Z(t_r)$ are conditionally independent
given $Z(t_{k+1})$. -/
theorem markovChain_past_condIndep_future {Ω S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure S} [IsFiniteMeasure ν]
    {κ : Kernel S S} [IsMarkovKernel κ] {Z : ℕ → Ω → S} (hZ : ∀ n, Measurable (Z n))
    (h_law : HasLaw (fun ω n ↦ Z n ω) (TauCeti.Probability.markovChainLaw ν κ) μ)
    {k r : ℕ} (hkr : k + 1 < r) :
    (fun ω (i : Fin (k + 1)) ↦ Z i.1 ω) ⟂ᵢ[Z (k + 1), hZ (k + 1); μ] Z r := by
  have hm := markovChain_past_condIndep_future_prefix hZ h_law (k + 1) (r - (k + 1))
  have hproj := hm.comp measurable_id (measurable_pi_apply ⟨r - (k + 1) - 1, by omega⟩)
  dsimp only [Function.comp_def, id_eq] at hproj
  have hr : (fun ω ↦ Z (k + 1 + 1 + (r - (k + 1) - 1)) ω) = Z r := by
    funext ω
    congr 1
    omega
  simpa only [hr] using hproj

/-! ### Section 5: Conditional Localized Schrödinger Bridge Sampler -/

/-- Concatenate a conditioning block $z \in \mathbb{R}^{d_z}$ and a target block
$\psi \in \mathbb{R}^{d_\psi}$ into a joint state vector $(z, \psi) \in \mathbb{R}^{d_z + d_\psi}$
via `finSumFinEquiv`. -/
@[nolint defsWithUnderscore]
def joinState {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) : EuclideanSpace ℝ (Fin (dz + dψ)) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ z i) (fun j ↦ ψ j) ∘ finSumFinEquiv.symm)

/-- Extract the conditioning block $z \in \mathbb{R}^{d_z}$ from a joint state
$x \in \mathbb{R}^{d_z + d_\psi}$. -/
@[nolint defsWithUnderscore]
def splitStateZ {dz dψ : ℕ} (x : EuclideanSpace ℝ (Fin (dz + dψ))) :
    EuclideanSpace ℝ (Fin dz) :=
  WithLp.toLp 2 fun i ↦ x (finSumFinEquiv (Sum.inl i))

/-- Extract the target block $\psi \in \mathbb{R}^{d_\psi}$ from a joint state
$x \in \mathbb{R}^{d_z + d_\psi}$. -/
@[nolint defsWithUnderscore]
def splitStatePsi {dz dψ : ℕ} (x : EuclideanSpace ℝ (Fin (dz + dψ))) :
    EuclideanSpace ℝ (Fin dψ) :=
  WithLp.toLp 2 fun j ↦ x (finSumFinEquiv (Sum.inr j))

theorem joinState_apply_inl {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) (i : Fin dz) :
    joinState z ψ (finSumFinEquiv (Sum.inl i)) = z i := by
  simp only [joinState, PiLp.toLp_apply, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

theorem joinState_apply_inr {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) (j : Fin dψ) :
    joinState z ψ (finSumFinEquiv (Sum.inr j)) = ψ j := by
  simp only [joinState, PiLp.toLp_apply, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

@[simp]
theorem joinState_apply_castAdd {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) (i : Fin dz) :
    joinState z ψ (Fin.castAdd dψ i) = z i := by
  rw [← finSumFinEquiv_apply_left]
  exact joinState_apply_inl z ψ i

@[simp]
theorem joinState_apply_natAdd {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) (j : Fin dψ) :
    joinState z ψ (Fin.natAdd dz j) = ψ j := by
  rw [← finSumFinEquiv_apply_right]
  exact joinState_apply_inr z ψ j

@[simp]
theorem splitStateZ_apply {dz dψ : ℕ} (x : EuclideanSpace ℝ (Fin (dz + dψ))) (i : Fin dz) :
    splitStateZ x i = x (finSumFinEquiv (Sum.inl i)) := by
  simp [splitStateZ]

@[simp]
theorem splitStatePsi_apply {dz dψ : ℕ} (x : EuclideanSpace ℝ (Fin (dz + dψ))) (j : Fin dψ) :
    splitStatePsi x j = x (finSumFinEquiv (Sum.inr j)) := by
  simp [splitStatePsi]

@[simp]
theorem splitStateZ_joinState {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) :
    splitStateZ (joinState z ψ) = z := by
  ext i
  exact joinState_apply_inl z ψ i

@[simp]
theorem splitStatePsi_joinState {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) :
    splitStatePsi (joinState z ψ) = ψ := by
  ext j
  exact joinState_apply_inr z ψ j

theorem joinState_splitState {dz dψ : ℕ} (x : EuclideanSpace ℝ (Fin (dz + dψ))) :
    joinState (splitStateZ x) (splitStatePsi x) = x := by
  ext α
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective α
  rcases s with i | j
  · exact (joinState_apply_inl (splitStateZ x) (splitStatePsi x) i).trans (splitStateZ_apply x i)
  · exact (joinState_apply_inr (splitStateZ x) (splitStatePsi x) j).trans (splitStatePsi_apply x j)

theorem joinState_sub {dz dψ : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin dz))
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin dψ)) :
    joinState z₁ ψ₁ - joinState z₂ ψ₂ = joinState (z₁ - z₂) (ψ₁ - ψ₂) := by
  ext α
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective α
  rcases s with i | j
  · change (joinState z₁ ψ₁ - joinState z₂ ψ₂) (finSumFinEquiv (Sum.inl i)) =
      joinState (z₁ - z₂) (ψ₁ - ψ₂) (finSumFinEquiv (Sum.inl i))
    simp only [PiLp.sub_apply, joinState_apply_inl]
  · change (joinState z₁ ψ₁ - joinState z₂ ψ₂) (finSumFinEquiv (Sum.inr j)) =
      joinState (z₁ - z₂) (ψ₁ - ψ₂) (finSumFinEquiv (Sum.inr j))
    simp only [PiLp.sub_apply, joinState_apply_inr]

theorem norm_sq_joinState {dz dψ : ℕ} (z : EuclideanSpace ℝ (Fin dz))
    (ψ : EuclideanSpace ℝ (Fin dψ)) :
    ‖joinState z ψ‖ ^ 2 = ‖z‖ ^ 2 + ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin dz, (joinState z ψ).ofLp (finSumFinEquiv (Sum.inl i)) = z.ofLp i :=
    joinState_apply_inl z ψ
  have h2 : ∀ j : Fin dψ, (joinState z ψ).ofLp (finSumFinEquiv (Sum.inr j)) = ψ.ofLp j :=
    joinState_apply_inr z ψ
  simp_rw [h1, h2]

/-- **Step 1 of the conditional localized sampler (`main.tex:799`)**: for any ensemble of joint
training samples $X^{(j)} = (z^{(j)}, \psi^{(j)}) \in \mathbb{R}^{d_z + d_\psi}$, there exist
strictly positive localized Sinkhorn weights $v_\alpha$ making each localized Markov matrix
$P_\alpha = D(v_\alpha) T_\alpha D(v_\alpha)$ symmetric and bistochastic. -/
theorem exists_jointLocalSinkhornWeights {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ) :
    ∃ v : Fin (dz + dψ) → Fin M → ℝ,
      (∀ α j, 0 < v α j) ∧
      (∀ α, Matrix.IsSymmetricDiagonalScaling
        (localMarkovMatrix X Λ ε v α) (localTransitionMatrix X Λ ε α) (v α)) ∧
      (∀ α, localMarkovMatrix X Λ ε v α *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :=
  exists_localSinkhornWeights X Λ ε

/-- **Conditional localized split-step update (`main.tex:799`)**:
inserting the conditioning assignment $Z(n) \gets z^\ast$ between lines 11 and 12 of Algorithm 1,
one clamps the $z$-component to $z^\ast$, runs `lsbsSplitStep` on `(zAst, ψ)` with joint noise
`ξ`, and extracts the updated $\psi$-component. -/
@[nolint defsWithUnderscore]
def condLsbsSplitStep {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    (v : Fin (dz + dψ) → Fin M → ℝ)
    (zAst : EuclideanSpace ℝ (Fin dz)) (ψ : EuclideanSpace ℝ (Fin dψ))
    (ξ : EuclideanSpace ℝ (Fin (dz + dψ))) : EuclideanSpace ℝ (Fin dψ) :=
  splitStatePsi (lsbsSplitStep X Λ ε v (joinState zAst ψ) ξ)

/-- Coordinatewise formula for `condLsbsSplitStep`. -/
@[simp]
theorem condLsbsSplitStep_apply {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    (v : Fin (dz + dψ) → Fin M → ℝ)
    (zAst : EuclideanSpace ℝ (Fin dz)) (ψ : EuclideanSpace ℝ (Fin dψ))
    (ξ : EuclideanSpace ℝ (Fin (dz + dψ))) (β : Fin dψ) :
    condLsbsSplitStep X Λ ε v zAst ψ ξ β =
      localCondMean X Λ ε v (finSumFinEquiv (Sum.inr β))
        (joinState zAst ψ + Real.sqrt (2 * ε) • ξ) := by
  simp [condLsbsSplitStep]

/-- **Coordinate locality of `condLsbsSplitStep`**: the $\beta$-th component of the conditional
localized update depends on `(zAst, ψ)` and `ξ` solely through their restrictions onto the
neighborhood $\Lambda(d_z + \beta)$. -/
theorem condLsbsSplitStep_depends_only_on_local {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    (v : Fin (dz + dψ) → Fin M → ℝ) (β : Fin dψ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin dz)} {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin dψ)}
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (dz + dψ))}
    (hzψ : restrictCoord (Λ (finSumFinEquiv (Sum.inr β))) (joinState z₁ ψ₁) =
      restrictCoord (Λ (finSumFinEquiv (Sum.inr β))) (joinState z₂ ψ₂))
    (hξ : restrictCoord (Λ (finSumFinEquiv (Sum.inr β))) ξ₁ =
      restrictCoord (Λ (finSumFinEquiv (Sum.inr β))) ξ₂) :
    condLsbsSplitStep X Λ ε v z₁ ψ₁ ξ₁ β = condLsbsSplitStep X Λ ε v z₂ ψ₂ ξ₂ β := by
  simp only [condLsbsSplitStep, splitStatePsi_apply]
  exact lsbsSplitStep_coord_depends_only_on_local X Λ ε v (finSumFinEquiv (Sum.inr β)) hzψ hξ

/-- Multi-step conditional localized Markov chain (`main.tex:799, 837`):
iterates `condLsbsSplitStep` for $n_c$ decorrelation steps conditioned on $z^\ast$. -/
@[nolint defsWithUnderscore]
def condLsbsChain {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    (v : Fin (dz + dψ) → Fin M → ℝ)
    (zAst : EuclideanSpace ℝ (Fin dz)) (ψ₀ : EuclideanSpace ℝ (Fin dψ))
    (ξ : ℕ → EuclideanSpace ℝ (Fin (dz + dψ))) : ℕ → EuclideanSpace ℝ (Fin dψ)
  | 0 => ψ₀
  | n + 1 => condLsbsSplitStep X Λ ε v zAst (condLsbsChain X Λ ε v zAst ψ₀ ξ n) (ξ n)

@[simp]
theorem condLsbsChain_zero {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    (v : Fin (dz + dψ) → Fin M → ℝ)
    (zAst : EuclideanSpace ℝ (Fin dz)) (ψ₀ : EuclideanSpace ℝ (Fin dψ))
    (ξ : ℕ → EuclideanSpace ℝ (Fin (dz + dψ))) :
    condLsbsChain X Λ ε v zAst ψ₀ ξ 0 = ψ₀ := by
  simp [condLsbsChain]

@[simp]
theorem condLsbsChain_succ {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    (v : Fin (dz + dψ) → Fin M → ℝ)
    (zAst : EuclideanSpace ℝ (Fin dz)) (ψ₀ : EuclideanSpace ℝ (Fin dψ))
    (ξ : ℕ → EuclideanSpace ℝ (Fin (dz + dψ))) (n : ℕ) :
    condLsbsChain X Λ ε v zAst ψ₀ ξ (n + 1) =
      condLsbsSplitStep X Λ ε v zAst (condLsbsChain X Λ ε v zAst ψ₀ ξ n) (ξ n) := by
  simp [condLsbsChain]

/-- Target-coordinate sample supremum $|\Psi_\beta|_\infty = \max_{1 \le j \le M}
|\psi_\beta^{(j)}|$. -/
@[nolint defsWithUnderscore]
def psiSampleCoordBound {dz dψ M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ))) (β : Fin dψ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin M ↦
    |splitStatePsi (X j) β|

/-- Target-coordinate sample bounding hyperrectangle
$\mathcal{C}_M^{(\psi)} = \{\psi \in \mathbb{R}^{d_\psi} : \forall \beta,\ |\psi_\beta| \le
|\Psi_\beta|_\infty\}$. -/
@[nolint defsWithUnderscore]
def psiSampleBox {dz dψ M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ))) : Set (EuclideanSpace ℝ (Fin dψ)) :=
  {ψ | ∀ β : Fin dψ, |ψ β| ≤ psiSampleCoordBound X β}

/-- **Stability of conditional localized sampling**: for every $\epsilon$, positive weights $v$,
conditioning value $z^\ast$, state $\psi$, and noise $\xi$, the conditional split-step update
lies inside the target sample bounding hyperrectangle $\mathcal{C}_M^{(\psi)}$. -/
theorem condLsbsSplitStep_mem_psiSampleBox {dz dψ M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    {v : Fin (dz + dψ) → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (zAst : EuclideanSpace ℝ (Fin dz)) (ψ : EuclideanSpace ℝ (Fin dψ))
    (ξ : EuclideanSpace ℝ (Fin (dz + dψ))) :
    condLsbsSplitStep X Λ ε v zAst ψ ξ ∈ psiSampleBox X := by
  intro β
  let α : Fin (dz + dψ) := finSumFinEquiv (Sum.inr β)
  let x := joinState zAst ψ + Real.sqrt (2 * ε) • ξ
  rw [condLsbsSplitStep_apply, localCondMean_def]
  have hsum : ∑ j : Fin M, localWeights X Λ ε v α x j = 1 :=
    sum_localWeights X Λ ε hv α x
  have hnonneg : ∀ j : Fin M, 0 ≤ localWeights X Λ ε v α x j :=
    fun j ↦ (localWeights_pos X Λ ε hv α x j).le
  calc
    |∑ j : Fin M, localWeights X Λ ε v α x j * X j α|
      ≤ ∑ j : Fin M, |localWeights X Λ ε v α x j * X j α| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M, localWeights X Λ ε v α x j * |X j α| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hnonneg j)]
    _ ≤ ∑ j : Fin M, localWeights X Λ ε v α x j * psiSampleCoordBound X β := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hnonneg j)
        exact Finset.le_sup' (fun k : Fin M ↦ |splitStatePsi (X k) β|) (Finset.mem_univ j)
    _ = psiSampleCoordBound X β := by
        rw [← Finset.sum_mul, hsum, one_mul]

/-- Every positive iterate of `condLsbsChain` remains inside $\mathcal{C}_M^{(\psi)}$. -/
theorem condLsbsChain_succ_mem_psiSampleBox {dz dψ M : ℕ} [NeZero M]
    (X : Fin M → EuclideanSpace ℝ (Fin (dz + dψ)))
    (Λ : LocalizationFamily (dz + dψ)) (ε : ℝ)
    {v : Fin (dz + dψ) → Fin M → ℝ} (hv : ∀ α j, 0 < v α j)
    (zAst : EuclideanSpace ℝ (Fin dz)) (ψ₀ : EuclideanSpace ℝ (Fin dψ))
    (ξ : ℕ → EuclideanSpace ℝ (Fin (dz + dψ))) (n : ℕ) :
    condLsbsChain X Λ ε v zAst ψ₀ ξ (n + 1) ∈ psiSampleBox X :=
  condLsbsSplitStep_mem_psiSampleBox X Λ ε hv zAst _ (ξ n)

/-- Canonical equivalence `ZMod K ≃ Fin K` for `K ≥ 1`. -/
@[nolint defsWithUnderscore]
def zmodEquivFin (K : ℕ) [NeZero K] : ZMod K ≃ Fin K where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun i := (i : ZMod K)
  left_inv a := ZMod.natCast_zmod_val a
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)

/-- Nearest-neighbor Lorenz-96 closure localization family (`main.tex:839`) lifted to
`Fin (K + K)`: each slow or closure coordinate `α` attends to the 6-point stencil
`{k - 1, k, k + 1}` in both the $z$-block and the $\psi$-block. -/
@[nolint defsWithUnderscore]
def lorenz96LocalizationFamily (K : ℕ) [NeZero K] : LocalizationFamily (K + K) :=
  fun α ↦
    let e : Fin (K + K) ≃ ZMod K ⊕ ZMod K :=
      finSumFinEquiv.symm.trans ((zmodEquivFin K).symm.sumCongr (zmodEquivFin K).symm)
    let k : ZMod K := match e α with | Sum.inl a => a | Sum.inr b => b
    (lorenz96Localization K k).map e.symm.toEmbedding

/-- Rescale a joint state `(z, ψ)` by `(σ_z^{-1/2}, σ_ψ^{-1/2})` so that the variance-scaled
inner product (`main.tex:839`) reduces to the standard Euclidean inner product on
`ℝ^{d_z + d_ψ}`. -/
@[nolint defsWithUnderscore]
def rescaleJointState {dz dψ : ℕ} (σz σψ : ℝ)
    (x : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ)) :
    EuclideanSpace ℝ (Fin (dz + dψ)) :=
  joinState ((Real.sqrt σz)⁻¹ • x.1) ((Real.sqrt σψ)⁻¹ • x.2)

/-- **Variance-scaled norm identity (`main.tex:839`)**: for `0 < σz` and `0 < σψ`, the squared
Euclidean norm of `rescaleJointState σz σψ x₁ - rescaleJointState σz σψ x₂` equals
`scaledJointInner σz σψ (x₁ - x₂) (x₁ - x₂)`. -/
theorem norm_sq_rescaleJointState_sub {dz dψ : ℕ} {σz σψ : ℝ} (hσz : 0 < σz) (hσψ : 0 < σψ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ)) :
    ‖rescaleJointState σz σψ x₁ - rescaleJointState σz σψ x₂‖ ^ 2 =
      scaledJointInner σz σψ (x₁ - x₂) (x₁ - x₂) := by
  rw [rescaleJointState, rescaleJointState, joinState_sub, norm_sq_joinState,
    ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt hσz.le, Real.sq_sqrt hσψ.le, scaledJointInner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rfl

/-- Variance-scaled localized transition matrix (`main.tex:839`) with entries
$(T_\alpha)_{jk} = \exp\bigl(-\frac{1}{4\epsilon}
\langle (x^{(j)} - x^{(k)})_{[\alpha]}, (x^{(j)} - x^{(k)})_{[\alpha]} \rangle_\sigma\bigr)$. -/
@[nolint defsWithUnderscore]
def scaledLocalTransitionMatrix {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ))
    (Λ : LocalizationFamily (dz + dψ)) (ε σz σψ : ℝ) (α : Fin (dz + dψ)) :
    Matrix (Fin M) (Fin M) ℝ :=
  localTransitionMatrix (fun j ↦ rescaleJointState σz σψ (X j)) Λ ε α

/-- Existence of strictly positive Sinkhorn weights for the variance-scaled localized transition
matrices of Section 5.1 (`main.tex:839`). -/
theorem exists_scaledLocalSinkhornWeights {dz dψ M : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dψ))
    (Λ : LocalizationFamily (dz + dψ)) (ε σz σψ : ℝ) :
    ∃ v : Fin (dz + dψ) → Fin M → ℝ,
      (∀ α j, 0 < v α j) ∧
      (∀ α, Matrix.IsSymmetricDiagonalScaling
        (localMarkovMatrix (fun j ↦ rescaleJointState σz σψ (X j)) Λ ε v α)
        (scaledLocalTransitionMatrix X Λ ε σz σψ α) (v α)) ∧
      (∀ α, localMarkovMatrix (fun j ↦ rescaleJointState σz σψ (X j)) Λ ε v α *ᵥ
        (fun _ ↦ 1) = fun _ ↦ 1) :=
  exists_localSinkhornWeights (fun j ↦ rescaleJointState σz σψ (X j)) Λ ε

/-- Conditional closure Euler step (`main.tex:834-839`): given unscaled joint
training samples `X` with scaling variances/weights `(σz, σψ)`, Sinkhorn weights `v`, current slow
state `z`, initial closure state `ψ₀`, decorrelation step count `n_c`, and noise sequence `ξ`,
draw a conditional closure sample $\psi(m \mid z(m))$ via `n_c` steps of `condLsbsChain` on the
rescaled coordinates and advance `lorenz96ClosureEMStep`. -/
@[nolint defsWithUnderscore]
def lorenz96ConditionalClosureStep {K M : ℕ} [NeZero K]
    (F dt ε σz σψ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))
    (v : Fin (K + K) → Fin M → ℝ) (z : ZMod K → ℝ) (ψ₀ : EuclideanSpace ℝ (Fin K))
    (ξ : ℕ → EuclideanSpace ℝ (Fin (K + K))) (n_c : ℕ) : ZMod K → ℝ :=
  let XScaled : Fin M → EuclideanSpace ℝ (Fin (K + K)) :=
    fun j ↦ rescaleJointState σz σψ (X j)
  let zScaled : EuclideanSpace ℝ (Fin K) :=
    WithLp.toLp 2 fun i ↦ (Real.sqrt σz)⁻¹ * z ((zmodEquivFin K).symm i)
  let ψ₀Scaled : EuclideanSpace ℝ (Fin K) := (Real.sqrt σψ)⁻¹ • ψ₀
  let ψSample := condLsbsChain XScaled (lorenz96LocalizationFamily K) ε v zScaled ψ₀Scaled ξ n_c
  let ψZMod : ZMod K → ℝ := fun k ↦ Real.sqrt σψ * ψSample (zmodEquivFin K k)
  lorenz96ClosureEMStep F dt z ψZMod

end

end

end Papers.arxiv_2409_07968
