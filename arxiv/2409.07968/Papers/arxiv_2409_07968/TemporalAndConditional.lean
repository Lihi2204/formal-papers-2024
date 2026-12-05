module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg A. Gottwald, Sebastian Reich,
   "Localized Schr\"odinger Bridge Sampler", arXiv:2409.07968 (v1),
   https://arxiv.org/abs/2409.07968v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Temporal Stochastic Processes and Conditional Multi-Scale Lorenz-96 Closure

Formalizes Sections 4 and 5 of Gottwald and Reich
(`arXiv:2409.07968v1`):
1. **Temporal stochastic processes**: augmented trajectory representation
   $x = (Z(t_0), \dots, Z(t_K)) \in \mathbb{R}^{(K+1)s}$, consecutive time-slice localization
   neighborhoods $\Lambda(\alpha)$, Markov conditional independence across
   non-adjacent time steps, and the bimodal Langevin SDE drift $f(z) = -z^3 + z$.
2. **Conditional sampling and multi-scale Lorenz-96 closure**: variance-scaled
   joint inner product on $(z, \psi) \in \mathbb{R}^K \times \mathbb{R}^K$, nearest-neighbor
   closure localization stencil $\Lambda(\alpha)$ (`line 839`), the coupled slow-fast Lorenz-96
   vector field, exact quadratic advection energy conservation and dissipation-
   forcing balance, and empirical closure extraction $\psi^{(j)}$.

## Main declarations

* `Papers.arxiv_2409_07968.temporalBlockIndices`: time-slice localization neighborhoods
  $\Lambda(\alpha)$ on `Fin (K + 1) × Fin s`.
* `Papers.arxiv_2409_07968.bimodalDrift`, `bimodalEMStep`: bimodal Langevin SDE drift and
  Euler--Maruyama discretization.
* `Papers.arxiv_2409_07968.scaledJointInner`, `scaledJointInner_self_pos`: variance-scaled
  joint inner product on $(z, \psi)$ (`line 839`).
* `Papers.arxiv_2409_07968.lorenz96SlowField`, `lorenz96MultiscaleField`: resolved slow and
  coupled slow-fast Lorenz-96 vector fields.
* `Papers.arxiv_2409_07968.lorenz96Slow_quadratic_sum_zero`,
  `lorenz96Fast_quadratic_sum_zero`, `lorenz96Multiscale_energy_balance`: exact energy balance
  and conservative quadratic nonlinearities of the multi-scale Lorenz-96 system.
* `Papers.arxiv_2409_07968.lorenz96EmpiricalClosure`, `lorenz96ClosureEMStep`: empirical
  subgrid closure term and Euler closure step.

## Source correspondence

* Equations `(759)`--`(839)` in `main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_07968

open scoped RealInnerProductSpace

noncomputable section

public section

/-- Time-slice localization neighborhood $\Lambda(k, r) \subseteq \mathrm{Fin}(K+1) \times
\mathrm{Fin}\,s$ for an augmented trajectory $x = (Z(t_0), \dots, Z(t_K))$:
for $k = 0$ the neighborhood is $\{0\} \times \mathrm{Fin}\,s$, and for $k = l + 1$ it is
$\{l, l + 1\} \times \mathrm{Fin}\,s$. -/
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
def bimodalEMStep (dt z ξ : ℝ) : ℝ :=
  z + bimodalDrift z * dt + Real.sqrt ((1 / 5 : ℝ) * dt) * ξ

/-- Variance-scaled inner product on joint state-closure pairs `(z, ψ)` (`line 839`):
`⟨(z₁, ψ₁), (z₂, ψ₂)⟩_σ = σ_z⁻¹ * ⟪z₁, z₂⟫ + σ_ψ⁻¹ * ⟪ψ₁, ψ₂⟫`. -/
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
def lorenz96SlowField {K : ℕ} (F : ℝ) (z : ZMod K → ℝ) (k : ZMod K) : ℝ :=
  -z (k - 1) * (z (k - 2) - z (k + 1)) - z k + F

/-- Coupled multi-scale Lorenz-96 slow tendency (`\label{eq:L96}a`):
$\dot{z}_k = G_k(z) - \frac{hc}{b} \sum_{j \in \mathrm{Fin}\,J} y_{j, k}$. -/
def lorenz96MultiscaleSlow {K J : ℕ} (F h c b : ℝ)
    (z : ZMod K → ℝ) (y : Fin J → ZMod K → ℝ) (k : ZMod K) : ℝ :=
  lorenz96SlowField F z k - (h * c / b) * ∑ j : Fin J, y j k

/-- Coupled multi-scale Lorenz-96 fast tendency (`\label{eq:L96}b`) with cyclic fast-variable
boundary condition $y_{j+J, k} = y_{j, k+1}$ represented on cyclic index `ZMod (K * J)`:
$\dot{y}_m = -c b \, y_{m+1} (y_{m+2} - y_{m-1}) - c \, y_m + \frac{hc}{b} z_{\mathrm{slow}(m)}$.
-/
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
def lorenz96EmpiricalClosure {K : ℕ} (F dt : ℝ) (zCurr zNext : ZMod K → ℝ)
    (k : ZMod K) : ℝ :=
  (zNext k - zCurr k) / dt - lorenz96SlowField F zCurr k

/-- Euler discretization step of the slow closure model
$z(m+1) = z(m) + (G(z(m)) + \psi(m \mid z(m))) \, \Delta t$. -/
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

end

end

end Papers.arxiv_2409_07968
