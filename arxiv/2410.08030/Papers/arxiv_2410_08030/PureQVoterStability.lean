module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, Tyll Krüger, Karol
   Niedzielewski, Radomir Pestow, Moritz Schäfer, Jan Schneider, "Chaos in opinion-driven
   disease dynamics", arXiv:2410.08030 (v1), https://arxiv.org/abs/2410.08030, DOI:
   https://doi.org/10.3390/e26040298. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2410_08030.Models
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximum Preservation and Equilibrium Stability in the Pure $q$-Voter Model

Formalizes Propositions `\ref{lem1}` and `\ref{lem2}` from Appendices A and B of
Götz et al., *Chaos in opinion-driven disease dynamics* (`arXiv:2410.08030v1`).

## Main declarations

- `Papers.«arxiv-2410.08030».pureQVoterRhs`, `Papers.«arxiv-2410.08030».IsPureQVoter`:
  continuous-opinion $q$-voter integro-differential equation from Appendix A.
- `Papers.«arxiv-2410.08030».pureQVoterRhs_sub_lt_zero`: strict derivative inequality
  $\frac{d}{dt}(u(t, x') - u(t, \tilde{x})) < 0$ at any non-maximal point $x'$ relative to
  a spatial maximum $\tilde{x}$ for $q \ge 2$.
- `Papers.«arxiv-2410.08030».pureQVoter_diff_exp_formula`,
  `Papers.«arxiv-2410.08030».pureQVoter_strict_order_preserved`,
  `Papers.«arxiv-2410.08030».pureQVoter_argmax_preserved`: Proposition `\ref{lem1}` —
  spatial order and global maximizers $\tilde{x} \in \mathrm{argmax}_{x \in [0,1]} u(t, x)$
  are preserved for all $t \ge 0$ and all $q \ge 2$.
- `Papers.«arxiv-2410.08030».pureQVoterLinearOp`,
  `Papers.«arxiv-2410.08030».hasDerivAt_pureQVoterWithNoiseRhs_perturbation`,
  `Papers.«arxiv-2410.08030».pureQVoterLinearOp_eigenvalue`: Proposition `\ref{lem2}` —
  exact linearization around the uniform equilibrium $u \equiv 1$ on zero-mean perturbations
  $v$ ($\int_0^1 v(y)\,dy = 0$), yielding eigenvalue $\lambda = (q - 1)a - \epsilon < 0$ for
  $\epsilon > (q - 1)a$ (and $\lambda = a - \epsilon < 0$ for $q = 2$, $\epsilon > a$).
- `Papers.«arxiv-2410.08030».continuousTwoVoterLinearOp_dissipative`: $L^2$-dissipativity
  of the linearized operator for any symmetric non-negative interaction kernel $k(x, y)$
  whenever $\epsilon > a$.
- `Papers.«arxiv-2410.08030».pureTwoVoter_uniform_lyapunov_decay`: nonlinear $L^2$ Lyapunov
  exponential decay toward the uniform equilibrium $u \equiv 1$ when $\epsilon > a > 0$.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2410.08030v1`), Appendix A
  (`Proposition \ref{lem1}`) and Appendix B (`Proposition \ref{lem2}`).

## Formalization notes

In Appendix A (`main_arxiv.tex`, proof of Proposition 1), the binomial expansion
of $u^{*q} - \tilde{u}^q$ in powers of $\Delta u = \tilde{u} - u^*$ omits binomial
coefficients $\binom{q}{k}$ and introduces a sign typo $(u^* - \tilde{u})^{k-1}$ in the
$q = 2$ display. Using the exact telescoping factorization
$u^{*q} - \tilde{u}^q = -\Delta u \sum_{k=0}^{q-1} \tilde{u}^k u^{*q-1-k}$, both the
derivative comparison (`pureQVoterRhs_sub_lt_zero`) and the invariance of $\mathrm{argmax}$
(`pureQVoter_argmax_preserved`) hold for every integer $q \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2410_08030

noncomputable section

open scoped Interval
open MeasureTheory intervalIntegral

/-! ### Appendix A: Preservation of Spatial Maxima in the $q$-Voter Model (`\ref{lem1}`) -/

/-- Right-hand side of the continuous-opinion $q$-voter integro-differential equation
in Appendix A (`Proposition \ref{lem1}`):
$u(x)^q \int_0^1 u(y)\,dy - u(x) \int_0^1 u(y)^q\,dy$. -/
def pureQVoterRhs (q : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u x) ^ q * (∫ y in (0 : ℝ)..1, u y) - u x * (∫ y in (0 : ℝ)..1, (u y) ^ q)

lemma pureQVoterRhs_def (q : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    pureQVoterRhs q u x =
      (u x) ^ q * (∫ y in (0 : ℝ)..1, u y) - u x * (∫ y in (0 : ℝ)..1, (u y) ^ q) := rfl

/-- A time-dependent density $u(t, x)$ solves the continuous-opinion $q$-voter model
of Appendix A on $x \in [0, 1]$. -/
def IsPureQVoter (q : ℕ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s ↦ u s x) (pureQVoterRhs q (u t) x) t

/-- Telescoping factorization of the difference of right-hand sides for any $q \ge 1$:
$f_q(u)(x') - f_q(u)(\tilde{x}) =
(u(x') - u(\tilde{x})) \left[ \left(\sum_{k=0}^{q-1} u(x')^k u(\tilde{x})^{q-1-k}\right)
\int_0^1 u(y)\,dy - \int_0^1 u(y)^q\,dy \right]$. -/
theorem pureQVoterRhs_sub_eq {q : ℕ} (hq : 1 ≤ q) (u : ℝ → ℝ) (x' xMax : ℝ) :
    pureQVoterRhs q u x' - pureQVoterRhs q u xMax =
      (u x' - u xMax) *
        ((∑ k ∈ Finset.range q, (u x') ^ k * (u xMax) ^ (q - 1 - k)) *
          (∫ y in (0 : ℝ)..1, u y) - (∫ y in (0 : ℝ)..1, (u y) ^ q)) := by
  have hpow : (u x') ^ q - (u xMax) ^ q =
      (u x' - u xMax) * ∑ k ∈ Finset.range q, (u x') ^ k * (u xMax) ^ (q - 1 - k) := by
    have h1 := geom_sum₂_mul (u x') (u xMax) q
    have _ := hq
    rw [← h1, mul_comm]
  simp only [pureQVoterRhs]
  calc
    (u x') ^ q * (∫ y in (0 : ℝ)..1, u y) - u x' * (∫ y in (0 : ℝ)..1, (u y) ^ q) -
        ((u xMax) ^ q * (∫ y in (0 : ℝ)..1, u y) - u xMax * (∫ y in (0 : ℝ)..1, (u y) ^ q))
      = ((u x') ^ q - (u xMax) ^ q) * (∫ y in (0 : ℝ)..1, u y) -
          (u x' - u xMax) * (∫ y in (0 : ℝ)..1, (u y) ^ q) := by ring
    _ = (u x' - u xMax) *
          ((∑ k ∈ Finset.range q, (u x') ^ k * (u xMax) ^ (q - 1 - k)) *
            (∫ y in (0 : ℝ)..1, u y) - (∫ y in (0 : ℝ)..1, (u y) ^ q)) := by
        rw [hpow]
        ring

/-- Key derivative inequality in Appendix A (`Proposition \ref{lem1}`):
for $q \ge 2$, if $u$ is continuous and non-negative on $[0, 1]$ with $\int_0^1 u(y)\,dy > 0$,
$\tilde{x} \in [0, 1]$ maximizes $u$ on $[0, 1]$, and $x' \in [0, 1]$ satisfies
$u(x') < u(\tilde{x})$, then $f_q(u)(x') < f_q(u)(\tilde{x})$. -/
theorem pureQVoterRhs_sub_lt_zero {q : ℕ} (hq : 2 ≤ q) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u y)
    {xMax x' : ℝ} (hxMax_mem : xMax ∈ Set.Icc (0 : ℝ) 1)
    (hxMax : ∀ y ∈ Set.Icc (0 : ℝ) 1, u y ≤ u xMax)
    (hx'_mem : x' ∈ Set.Icc (0 : ℝ) 1) (hlt : u x' < u xMax)
    (hint_pos : 0 < ∫ y in (0 : ℝ)..1, u y) :
    pureQVoterRhs q u x' < pureQVoterRhs q u xMax := by
  have hxMax_pos : 0 < u xMax := lt_of_le_of_lt (hu_nonneg x' hx'_mem) hlt
  have hq1 : 1 ≤ q := by omega
  have h_le : ∀ y ∈ Set.Icc (0 : ℝ) 1, (u y) ^ q ≤ (u xMax) ^ (q - 1) * u y := by
    intro y hy
    rcases q with _ | m
    · omega
    · simp only [Nat.succ_sub_one, pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hu_nonneg y hy) (hxMax y hy) m) (hu_nonneg y hy)
  have h_strict_point : ∃ z ∈ Set.Icc (0 : ℝ) 1, (u z) ^ q < (u xMax) ^ (q - 1) * u z := by
    have hstrict_of_pos : ∀ z : ℝ, 0 < u z → u z < u xMax →
        (u z) ^ q < (u xMax) ^ (q - 1) * u z := by
      intro z hz_pos hz_lt
      rcases q with _ | m
      · omega
      · simp only [Nat.succ_sub_one, pow_succ]
        have hm0 : m ≠ 0 := by omega
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hz_lt hz_pos.le hm0) hz_pos
    rcases eq_or_lt_of_le (hu_nonneg x' hx'_mem) with hx'0 | hx'pos
    · rcases le_total x' xMax with hle | hge
      · have hsub : Set.Icc x' xMax ⊆ Set.Icc (0 : ℝ) 1 :=
          Set.Icc_subset_Icc hx'_mem.1 hxMax_mem.2
        obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hle (hu_cont.mono hsub)
          (⟨by linarith, by linarith⟩ : u xMax / 2 ∈ Set.Icc (u x') (u xMax))
        exact ⟨z, hsub hz_mem, hstrict_of_pos z (by linarith) (by linarith)⟩
      · have hsub : Set.Icc xMax x' ⊆ Set.Icc (0 : ℝ) 1 :=
          Set.Icc_subset_Icc hxMax_mem.1 hx'_mem.2
        obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hge (hu_cont.mono hsub)
          (⟨by linarith, by linarith⟩ : u xMax / 2 ∈ Set.Icc (u x') (u xMax))
        exact ⟨z, hsub hz_mem, hstrict_of_pos z (by linarith) (by linarith)⟩
    · exact ⟨x', hx'_mem, hstrict_of_pos x' hx'pos hlt⟩
  obtain ⟨z, hz_mem, hz_strict⟩ := h_strict_point
  have hint_lt : (∫ y in (0 : ℝ)..1, (u y) ^ q) <
      (u xMax) ^ (q - 1) * (∫ y in (0 : ℝ)..1, u y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (hu_cont.pow q) (continuousOn_const.mul hu_cont) ?_ ⟨z, hz_mem, hz_strict⟩
    intro y hy
    exact h_le y ⟨le_of_lt hy.1, hy.2⟩
  have hsum_ge : (u xMax) ^ (q - 1) ≤
      ∑ k ∈ Finset.range q, (u x') ^ k * (u xMax) ^ (q - 1 - k) := by
    have h0_mem : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ k ∈ Finset.range q, 0 ≤ (u x') ^ k * (u xMax) ^ (q - 1 - k) :=
      fun k _ ↦ mul_nonneg (pow_nonneg (hu_nonneg x' hx'_mem) k) (pow_nonneg hxMax_pos.le _)
    have hsingle := Finset.single_le_sum hnonneg h0_mem
    simpa using hsingle
  have hprod_ge : (u xMax) ^ (q - 1) * (∫ y in (0 : ℝ)..1, u y) ≤
      (∑ k ∈ Finset.range q, (u x') ^ k * (u xMax) ^ (q - 1 - k)) *
        (∫ y in (0 : ℝ)..1, u y) :=
    mul_le_mul_of_nonneg_right hsum_ge hint_pos.le
  rw [← sub_lt_zero, pureQVoterRhs_sub_eq hq1]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith)

/-- Exact exponential integrating-factor identity for the difference of two trajectories
$u(t, x_2) - u(t, x_1)$ of the continuous $q$-voter model (`Proposition \ref{lem1}`). -/
theorem pureQVoter_diff_exp_formula {q : ℕ} (hq : 1 ≤ q) {u : ℝ → ℝ → ℝ}
    (hu : IsPureQVoter q u) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hcont_int₁ : Continuous (fun t ↦ ∫ y in (0 : ℝ)..1, u t y))
    (hcont_intq : Continuous (fun t ↦ ∫ y in (0 : ℝ)..1, (u t y) ^ q)) (t : ℝ) :
    let α : ℝ → ℝ := fun s ↦
      (∑ k ∈ Finset.range q, (u s x₂) ^ k * (u s x₁) ^ (q - 1 - k)) *
        (∫ y in (0 : ℝ)..1, u s y) - (∫ y in (0 : ℝ)..1, (u s y) ^ q)
    u t x₂ - u t x₁ = (u 0 x₂ - u 0 x₁) * Real.exp (∫ s in (0 : ℝ)..t, α s) := by
  intro α
  have hcont₁ : Continuous (fun s ↦ u s x₁) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hu s x₁ hx₁).continuousAt
  have hcont₂ : Continuous (fun s ↦ u s x₂) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hu s x₂ hx₂).continuousAt
  have hα_cont : Continuous α := by
    dsimp [α]
    fun_prop
  have hΔ_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ u τ x₂ - u τ x₁) (α s * (u s x₂ - u s x₁)) s := by
    intro s
    have hd := (hu s x₂ hx₂).fun_sub (hu s x₁ hx₁)
    have heq := pureQVoterRhs_sub_eq hq (u s) x₂ x₁
    rw [heq] at hd
    convert hd using 1
    ring
  have hprim : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, α r) (α s) s :=
    fun s ↦ integral_hasDerivAt_right (hα_cont.intervalIntegrable 0 s)
      (hα_cont.stronglyMeasurableAtFilter volume (nhds s)) hα_cont.continuousAt
  have hexp_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ (u τ x₂ - u τ x₁) * Real.exp (-∫ r in (0 : ℝ)..τ, α r)) 0 s := by
    intro s
    have h1 := ((hprim s).neg).exp
    have h2 := (hΔ_deriv s).fun_mul h1
    convert h2 using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hexp_deriv s).differentiableAt)
    (fun s ↦ (hexp_deriv s).deriv) t 0
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
  calc
    u t x₂ - u t x₁
      = ((u t x₂ - u t x₁) * Real.exp (-∫ r in (0 : ℝ)..t, α r)) *
          Real.exp (∫ r in (0 : ℝ)..t, α r) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = (u 0 x₂ - u 0 x₁) * Real.exp (∫ r in (0 : ℝ)..t, α r) := by rw [hconst]

/-- Strict spatial ordering $u(0, x_1) < u(0, x_2)$ is preserved for all times $t \in \mathbb{R}$
along solutions of the $q$-voter model (`Proposition \ref{lem1}`). -/
theorem pureQVoter_strict_order_preserved {q : ℕ} (hq : 1 ≤ q) {u : ℝ → ℝ → ℝ}
    (hu : IsPureQVoter q u) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hcont_int₁ : Continuous (fun t ↦ ∫ y in (0 : ℝ)..1, u t y))
    (hcont_intq : Continuous (fun t ↦ ∫ y in (0 : ℝ)..1, (u t y) ^ q))
    (hlt : u 0 x₁ < u 0 x₂) (t : ℝ) :
    u t x₁ < u t x₂ := by
  have heq := pureQVoter_diff_exp_formula hq hu hx₁ hx₂ hcont_int₁ hcont_intq t
  rw [← sub_pos] at hlt ⊢
  rw [heq]
  exact mul_pos hlt (Real.exp_pos _)

/-- Proposition `\ref{lem1}` (Appendix A): if $\tilde{x} \in [0, 1]$ maximizes the initial
opinion density $x \mapsto u(0, x)$ on $[0, 1]$, then $\tilde{x}$ remains a global maximizer
of $x \mapsto u(t, x)$ for all times $t \ge 0$ (and uniquely if unique at $t = 0$). -/
theorem pureQVoter_argmax_preserved {q : ℕ} (hq : 1 ≤ q) {u : ℝ → ℝ → ℝ}
    (hu : IsPureQVoter q u) {xMax : ℝ} (hxMax_mem : xMax ∈ Set.Icc (0 : ℝ) 1)
    (hxMax : ∀ x ∈ Set.Icc (0 : ℝ) 1, u 0 x ≤ u 0 xMax)
    (hcont_int₁ : Continuous (fun t ↦ ∫ y in (0 : ℝ)..1, u t y))
    (hcont_intq : Continuous (fun t ↦ ∫ y in (0 : ℝ)..1, (u t y) ^ q)) (t : ℝ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, u t x ≤ u t xMax) ∧
      ((∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xMax → u 0 x < u 0 xMax) →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xMax → u t x < u t xMax) := by
  refine ⟨fun x hx ↦ ?_, fun huniq x hx hne ↦ ?_⟩
  · have heq := pureQVoter_diff_exp_formula hq hu hx hxMax_mem hcont_int₁ hcont_intq t
    have h0 : 0 ≤ u 0 xMax - u 0 x := sub_nonneg.mpr (hxMax x hx)
    rw [← sub_nonneg, heq]
    exact mul_nonneg h0 (Real.exp_pos _).le
  · exact pureQVoter_strict_order_preserved hq hu hx hxMax_mem hcont_int₁ hcont_intq
      (huniq x hx hne) t

/-! ### Appendix B: Stability of the Uniform Equilibrium (`\ref{lem2}`) -/

/-- Right-hand side of the spatially homogeneous pure $q$-voter model with spontaneous
opinion-change noise $\epsilon$ (Appendix B, `\eqref{eq:opi}` with $k \equiv 1$):
$(a u(x)^q + \epsilon) \int_0^1 u(y)\,dy - u(x) \int_0^1 (a u(y)^q + \epsilon)\,dy$. -/
def pureQVoterWithNoiseRhs (a ε : ℝ) (q : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a * (u x) ^ q + ε) * (∫ y in (0 : ℝ)..1, u y) -
    u x * (∫ y in (0 : ℝ)..1, (a * (u y) ^ q + ε))

/-- For $q = 2$, `pureQVoterWithNoiseRhs` coincides with `continuousTwoVoterRhs` with
uniform interaction kernel $k(x, y) \equiv 1$. -/
theorem pureQVoterWithNoiseRhs_two_eq (a ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    pureQVoterWithNoiseRhs a ε 2 u x = continuousTwoVoterRhs a ε (fun _ _ ↦ 1) u x := by
  simp [pureQVoterWithNoiseRhs, continuousTwoVoterRhs]

/-- The uniform density $u(x) \equiv 1$ is a stationary state of `pureQVoterWithNoiseRhs`
for all $a, \epsilon \in \mathbb{R}$ and $q \in \mathbb{N}$. -/
@[simp]
theorem pureQVoterWithNoiseRhs_one_eq_zero (a ε : ℝ) (q : ℕ) (x : ℝ) :
    pureQVoterWithNoiseRhs a ε q (fun _ ↦ 1) x = 0 := by
  simp [pureQVoterWithNoiseRhs]

/-- Linearized operator of the pure $q$-voter model around the uniform equilibrium
$u \equiv 1$ (Appendix B):
$L_{a,\epsilon,q}(v)(x) = ((q - 1)a - \epsilon) v(x) +
(\epsilon - (q - 1)a) \int_0^1 v(y)\,dy$. -/
def pureQVoterLinearOp (a ε : ℝ) (q : ℕ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (((q : ℝ) - 1) * a - ε) * v x + (ε - ((q : ℝ) - 1) * a) * (∫ y in (0 : ℝ)..1, v y)

/-- Exact Gâteaux linearization of `pureQVoterWithNoiseRhs` at the uniform equilibrium
$u \equiv 1$ along a continuous perturbation $v$ (`Proposition \ref{lem2}`):
$\left.\frac{d}{d\delta}\right|_{\delta=0} F_{a,\epsilon,q}(1 + \delta v)(x) =
L_{a,\epsilon,q}(v)(x)$. -/
theorem hasDerivAt_pureQVoterWithNoiseRhs_perturbation (a ε : ℝ) (q : ℕ)
    {v : ℝ → ℝ} (hv : Continuous v) (x : ℝ) :
    HasDerivAt (fun δ : ℝ ↦ pureQVoterWithNoiseRhs a ε q (fun y ↦ 1 + δ * v y) x)
      (pureQVoterLinearOp a ε q v x) 0 := by
  have hint_lin : ∀ δ : ℝ,
      (∫ y in (0 : ℝ)..1, (1 + δ * v y)) = 1 + δ * (∫ y in (0 : ℝ)..1, v y) := by
    intro δ
    rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hv.const_mul δ).intervalIntegrable 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp
  have h_int_deriv : HasDerivAt (fun δ : ℝ ↦ ∫ y in (0 : ℝ)..1, (1 + δ * v y))
      (∫ y in (0 : ℝ)..1, v y) 0 := by
    simp_rw [hint_lin]
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (∫ y in (0 : ℝ)..1, v y))
  have h_pow_x : HasDerivAt (fun δ : ℝ ↦ (1 + δ * v x) ^ q) ((q : ℝ) * v x) 0 := by
    have hbase : HasDerivAt (fun δ : ℝ ↦ 1 + δ * v x) (v x) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v x))
    convert hbase.fun_pow q using 1
    simp
  have h_term1 : HasDerivAt (fun δ : ℝ ↦ (a * (1 + δ * v x) ^ q + ε) *
      (∫ y in (0 : ℝ)..1, (1 + δ * v y)))
      ((a * ((q : ℝ) * v x)) * 1 + (a + ε) * (∫ y in (0 : ℝ)..1, v y)) 0 := by
    have hleft : HasDerivAt (fun δ : ℝ ↦ a * (1 + δ * v x) ^ q + ε) (a * ((q : ℝ) * v x)) 0 := by
      simpa using (h_pow_x.const_mul a).fun_add (hasDerivAt_const (0 : ℝ) ε)
    have hm := hleft.fun_mul h_int_deriv
    simp only [zero_mul, add_zero, one_pow, mul_one, hint_lin, intervalIntegral.integral_const,
      sub_zero, one_smul] at hm ⊢
    exact hm
  have h_int_pow_deriv : HasDerivAt
      (fun δ : ℝ ↦ ∫ y in (0 : ℝ)..1, (a * (1 + δ * v y) ^ q + ε))
      (∫ y in (0 : ℝ)..1, a * ((q : ℝ) * v y)) 0 := by
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
      (F := fun δ y ↦ a * (1 + δ * v y) ^ q + ε)
      (F' := fun δ y ↦ a * ((q : ℝ) * (1 + δ * v y) ^ (q - 1) * v y))
      (bound := fun y ↦ |a| * ((q : ℝ) * (1 + |v y|) ^ (q - 1) * |v y|))
      (Metric.ball_mem_nhds 0 zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · convert hd using 2
      simp
    · filter_upwards with δ
      exact (by fun_prop : Continuous fun y ↦ a * (1 + δ * v y) ^ q + ε).aestronglyMeasurable
    · exact (by fun_prop : Continuous fun y ↦ a * (1 + 0 * v y) ^ q + ε).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun y ↦
        a * ((q : ℝ) * (1 + 0 * v y) ^ (q - 1) * v y)).aestronglyMeasurable
    · filter_upwards with y _
      intro δ hδ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
      simp only [Real.norm_eq_abs, abs_mul, abs_pow]
      have hbase_le : |1 + δ * v y| ≤ 1 + |v y| := by
        calc
          |1 + δ * v y| ≤ |(1 : ℝ)| + |δ * v y| := abs_add_le _ _
          _ = 1 + |δ| * |v y| := by rw [abs_one, abs_mul]
          _ ≤ 1 + 1 * |v y| := by gcongr
          _ = 1 + |v y| := by ring
      have hq_nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hpow_le : |1 + δ * v y| ^ (q - 1) ≤ (1 + |v y|) ^ (q - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hbase_le _
      rw [abs_of_nonneg hq_nonneg]
      gcongr
    · exact (by fun_prop : Continuous fun y ↦
        |a| * ((q : ℝ) * (1 + |v y|) ^ (q - 1) * |v y|)).intervalIntegrable 0 1
    · filter_upwards with y _
      intro δ _
      have hb : HasDerivAt (fun τ : ℝ ↦ 1 + τ * v y) (v y) δ := by
        simpa using (hasDerivAt_const δ (1 : ℝ)).fun_add
          ((hasDerivAt_id δ).mul_const (v y))
      convert ((hb.fun_pow q).const_mul a).fun_add (hasDerivAt_const δ ε) using 1
      simp
  have h_term2 : HasDerivAt
      (fun δ : ℝ ↦ (1 + δ * v x) * ∫ y in (0 : ℝ)..1, (a * (1 + δ * v y) ^ q + ε))
      (v x * (a + ε) + 1 * (∫ y in (0 : ℝ)..1, a * ((q : ℝ) * v y))) 0 := by
    have hb : HasDerivAt (fun δ : ℝ ↦ 1 + δ * v x) (v x) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v x))
    have hm := hb.fun_mul h_int_pow_deriv
    simp only [zero_mul, add_zero, one_pow, mul_one, intervalIntegral.integral_const,
      sub_zero, one_smul] at hm
    exact hm
  unfold pureQVoterWithNoiseRhs
  have htot := h_term1.fun_sub h_term2
  convert htot using 1
  simp only [pureQVoterLinearOp, intervalIntegral.integral_const_mul]
  ring

/-- Proposition `\ref{lem2}` (Appendix B — eigenvalue of zero-mean perturbations):
for any perturbation $v$ preserving total mass ($\int_0^1 v(y)\,dy = 0$), $v$ is an
eigenfunction of the linearized $q$-voter operator with eigenvalue $\lambda = (q - 1)a - \epsilon$.
In particular, $\lambda < 0$ whenever $\epsilon > (q - 1)a$ (and $\lambda = a - \epsilon < 0$ for
$q = 2$ whenever $\epsilon > a$). -/
theorem pureQVoterLinearOp_eigenvalue (a ε : ℝ) (q : ℕ) {v : ℝ → ℝ}
    (hv_zero : (∫ y in (0 : ℝ)..1, v y) = 0) (x : ℝ) :
    pureQVoterLinearOp a ε q v x = (((q : ℝ) - 1) * a - ε) * v x := by
  simp [pureQVoterLinearOp, hv_zero]

/-- Negative eigenvalue corollary for $q = 2$ (`Proposition \ref{lem2}`): when $\epsilon > a$,
$\lambda = a - \epsilon < 0$. -/
theorem pureQVoterLinearOp_two_eigenvalue_neg {a ε : ℝ} (hε : a < ε) {v : ℝ → ℝ}
    (hv_zero : (∫ y in (0 : ℝ)..1, v y) = 0) (x : ℝ) :
    pureQVoterLinearOp a ε 2 v x = (a - ε) * v x ∧ a - ε < 0 := by
  refine ⟨?_, sub_neg.mpr hε⟩
  rw [pureQVoterLinearOp_eigenvalue a ε 2 hv_zero x]
  norm_num

/-- Linearized operator of `\eqref{eq:opi}` around $u \equiv 1$ for a general symmetric
interaction kernel $k(x, y) = k(y, x)$:
$L_k(v)(x) = (a - \epsilon) \int_0^1 k(x, y)(v(x) - v(y))\,dy$. -/
def continuousTwoVoterLinearOp (a ε : ℝ) (k : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a - ε) * (∫ y in (0 : ℝ)..1, k x y * (v x - v y))

/-- For ANY symmetric non-negative continuous kernel $k(x, y) = k(y, x) \ge 0$ and $\epsilon > a$,
the linearized $2$-voter operator is $L^2$-dissipative:
$\int_0^1 v(x) L_k(v)(x)\,dx =
\frac{a - \epsilon}{2} \int_0^1 \int_0^1 k(x,y)(v(x)-v(y))^2\,dy\,dx \le 0$. -/
theorem continuousTwoVoterLinearOp_dissipative {a ε : ℝ} (hε : a < ε)
    {k : ℝ → ℝ → ℝ} (hk_symm : ∀ x y, k x y = k y x)
    (hk_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ k x y)
    (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2))
    {v : ℝ → ℝ} (hv_cont : Continuous v) :
    (∫ x in (0 : ℝ)..1, v x * continuousTwoVoterLinearOp a ε k v x) ≤ 0 := by
  have hF : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2 * (v p.1 - v p.2) * v p.1) := by fun_prop
  have hG : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2 * (v p.1 - v p.2) * v p.2) := by fun_prop
  have h1 : ∀ x : ℝ, v x * continuousTwoVoterLinearOp a ε k v x =
      (a - ε) * ∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v x := by
    intro x
    simp only [continuousTwoVoterLinearOp, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun y _ ↦ by ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have hF_int : IntegrableOn
      (Function.uncurry fun x y ↦ k x y * (v x - v y) * v x)
      (Set.uIoc 0 1 ×ˢ Set.uIoc 0 1) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v x) =
      -(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v y) := by
    rw [intervalIntegral_intervalIntegral_swap hF_int, ← intervalIntegral.integral_neg]
    refine integral_congr fun x _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun y _ ↦ ?_
    rw [hk_symm y x]
    ring
  have hdouble : 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v x) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) ^ 2 := by
    have hsum : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v x) +
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v x) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) ^ 2 := by
      conv_rhs =>
        arg 1
        ext x
        rw [show (∫ y in (0 : ℝ)..1, k x y * (v x - v y) ^ 2) =
            (∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v x) -
              (∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v y) by
          rw [← intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun y ↦ k x y * (v x - v y) * v x).intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun y ↦ k x y * (v x - v y) * v y).intervalIntegrable 0 1)]
          refine integral_congr fun y _ ↦ by ring]
      rw [intervalIntegral.integral_sub (intervalIntegrable_integral_of_continuous hF)
            (intervalIntegrable_integral_of_continuous hG), hswap]
      ring
    linarith
  have hpos_int : 0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) ^ 2 := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ ?_
    refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
    exact mul_nonneg (hk_nonneg x hx y hy) (sq_nonneg _)
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y * (v x - v y) * v x := by
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε.le) hint_nonneg

/-- Exact nonlinear $L^2$-energy dissipation identity for mass-preserving solutions
($\int_0^1 u(t, y)\,dy = 1$) of the pure $2$-voter model (`Proposition \ref{lem2}`):
$\frac{1}{2} \frac{d}{dt} \int_0^1 (u(t,x) - 1)^2\,dx =
(a - \epsilon) \int_0^1 (u(t,x) - 1)^2\,dx + a \int_0^1 (u(t,x) - 1)^3\,dx -
a \left(\int_0^1 (u(t,x) - 1)^2\,dx\right)^2$. -/
theorem pureTwoVoter_l2_energy_deriv (a ε : ℝ) {u : ℝ → ℝ → ℝ}
    (hu_sol : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ u s x) (pureQVoterWithNoiseRhs a ε 2 (u t) x) t)
    (hu_joint_cont : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hu_mass : ∀ t : ℝ, (∫ y in (0 : ℝ)..1, u t y) = 1) (t : ℝ) :
    let w : ℝ → ℝ := fun x ↦ u t x - 1
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, (u s x - 1) ^ 2)
      (2 * ((a - ε) * (∫ x in (0 : ℝ)..1, (w x) ^ 2) +
        a * (∫ x in (0 : ℝ)..1, (w x) ^ 3) -
        a * (∫ x in (0 : ℝ)..1, (w x) ^ 2) ^ 2)) t := by
  intro w
  have hu_cont : ∀ s : ℝ, Continuous (u s) :=
    fun s ↦ hu_joint_cont.comp (continuous_const.prodMk continuous_id)
  have hw_int_zero : (∫ x in (0 : ℝ)..1, w x) = 0 := by
    simp only [w]
    rw [intervalIntegral.integral_sub ((hu_cont t).intervalIntegrable 0 1) intervalIntegrable_const,
      hu_mass t, intervalIntegral.integral_const]
    simp
  have h_u_eq : ∀ x : ℝ, u t x = 1 + w x := fun x ↦ by simp [w]
  have h_int_u2 : (∫ y in (0 : ℝ)..1, (u t y) ^ 2) = 1 + ∫ y in (0 : ℝ)..1, (w y) ^ 2 := by
    have h1 : ∀ y : ℝ, (u t y) ^ 2 = (1 + 2 * w y) + (w y) ^ 2 := fun y ↦ by rw [h_u_eq]; ring
    simp_rw [h1]
    have hw_c : Continuous w := (hu_cont t).sub continuous_const
    have hint1 : IntervalIntegrable (fun y ↦ 1 + 2 * w y) volume 0 1 :=
      intervalIntegrable_const.add ((hw_c.const_mul 2).intervalIntegrable 0 1)
    have hint2 : IntervalIntegrable (fun y ↦ (w y) ^ 2) volume 0 1 :=
      (hw_c.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ 2 * w y)
          intervalIntegrable_const ((hw_c.const_mul 2).intervalIntegrable 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hw_int_zero]
    simp
  have h_rhs_w : ∀ x : ℝ, 2 * w x * pureQVoterWithNoiseRhs a ε 2 (u t) x =
      2 * (((a - ε) * (w x) ^ 2 + a * (w x) ^ 3 -
        a * (∫ y in (0 : ℝ)..1, (w y) ^ 2) * w x) -
        a * (∫ y in (0 : ℝ)..1, (w y) ^ 2) * (w x) ^ 2) := by
    intro x
    unfold pureQVoterWithNoiseRhs
    rw [hu_mass t, mul_one,
        intervalIntegral.integral_add (f := fun y ↦ a * (u t y) ^ 2) (g := fun _ ↦ ε)
          (((hu_cont t).pow 2 |>.const_mul a).intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        h_int_u2, h_u_eq x]
    simp only [sub_zero, one_smul]
    ring
  have h_int_id : (∫ x in (0 : ℝ)..1, 2 * w x * pureQVoterWithNoiseRhs a ε 2 (u t) x) =
      2 * ((a - ε) * (∫ x in (0 : ℝ)..1, (w x) ^ 2) +
        a * (∫ x in (0 : ℝ)..1, (w x) ^ 3) -
        a * (∫ x in (0 : ℝ)..1, (w x) ^ 2) ^ 2) := by
    have hw_c : Continuous w := (hu_cont t).sub continuous_const
    simp_rw [h_rhs_w]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have i1 : IntervalIntegrable (fun x ↦ (a - ε) * (w x) ^ 2) volume 0 1 :=
      ((hw_c.pow 2).const_mul (a - ε)).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun x ↦ a * (w x) ^ 3) volume 0 1 :=
      ((hw_c.pow 3).const_mul a).intervalIntegrable 0 1
    have i3 : IntervalIntegrable
        (fun x ↦ a * (∫ y in (0 : ℝ)..1, (w y) ^ 2) * w x) volume 0 1 :=
      (hw_c.const_mul _).intervalIntegrable 0 1
    have i4 : IntervalIntegrable
        (fun x ↦ a * (∫ y in (0 : ℝ)..1, (w y) ^ 2) * (w x) ^ 2) volume 0 1 :=
      ((hw_c.pow 2).const_mul _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub
          (f := fun x ↦ (a - ε) * (w x) ^ 2 + a * (w x) ^ 3 -
            a * (∫ y in (0 : ℝ)..1, (w y) ^ 2) * w x)
          (g := fun x ↦ a * (∫ y in (0 : ℝ)..1, (w y) ^ 2) * (w x) ^ 2)
          ((i1.add i2).sub i3) i4,
        intervalIntegral.integral_sub
          (f := fun x ↦ (a - ε) * (w x) ^ 2 + a * (w x) ^ 3)
          (g := fun x ↦ a * (∫ y in (0 : ℝ)..1, (w y) ^ 2) * w x)
          (i1.add i2) i3,
        intervalIntegral.integral_add
          (f := fun x ↦ (a - ε) * (w x) ^ 2)
          (g := fun x ↦ a * (w x) ^ 3)
          i1 i2]
    simp only [intervalIntegral.integral_const_mul, hw_int_zero, mul_zero, sub_zero]
    ring
  rw [← h_int_id]
  have h_int_pow_cont : Continuous (fun s : ℝ ↦ ∫ y in (0 : ℝ)..1, (a * (u s y) ^ 2 + ε)) := by
    have hg : Continuous (fun p : ℝ × ℝ ↦ a * (u p.1 p.2) ^ 2 + ε) := by fun_prop
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [Metric.continuousAt_iff]
    intro η hη
    have hK0 : IsCompact ((Set.Icc (s₀ - 1) (s₀ + 1)) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod isCompact_Icc
    have hunif := hK0.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (η / 2) (half_pos hη)
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs
    have hs1 : |s - s₀| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : |s - s₀| < δ₁ := lt_of_lt_of_le hs (min_le_right _ _)
    have hdiff_eq : (∫ y in (0 : ℝ)..1, (a * (u s y) ^ 2 + ε)) -
        (∫ y in (0 : ℝ)..1, (a * (u s₀ y) ^ 2 + ε)) =
        ∫ y in (0 : ℝ)..1, ((a * (u s y) ^ 2 + ε) - (a * (u s₀ y) ^ 2 + ε)) :=
      (intervalIntegral.integral_sub
        (((hu_cont s).pow 2 |>.const_mul a |>.add continuous_const).intervalIntegrable 0 1)
        (((hu_cont s₀).pow 2 |>.const_mul a |>.add continuous_const).intervalIntegrable 0 1)).symm
    rw [Real.dist_eq, hdiff_eq]
    have habs_le : |∫ y in (0 : ℝ)..1, ((a * (u s y) ^ 2 + ε) - (a * (u s₀ y) ^ 2 + ε))| ≤
        ∫ y in (0 : ℝ)..1, |(a * (u s y) ^ 2 + ε) - (a * (u s₀ y) ^ 2 + ε)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hpt_le : (∫ y in (0 : ℝ)..1, |(a * (u s y) ^ 2 + ε) - (a * (u s₀ y) ^ 2 + ε)|) ≤
        ∫ _ in (0 : ℝ)..1, (η / 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((((hu_cont s).pow 2 |>.const_mul a |>.add continuous_const).sub
          ((hu_cont s₀).pow 2 |>.const_mul a |>.add continuous_const)).abs.intervalIntegrable 0 1)
        intervalIntegrable_const fun y hy ↦ ?_
      have hmem₁ : (s, y) ∈ (Set.Icc (s₀ - 1) (s₀ + 1)) ×ˢ (Set.Icc (0 : ℝ) 1) :=
        ⟨⟨by linarith [(abs_lt.mp hs1).1], by linarith [(abs_lt.mp hs1).2]⟩, hy⟩
      have hmem₂ : (s₀, y) ∈ (Set.Icc (s₀ - 1) (s₀ + 1)) ×ˢ (Set.Icc (0 : ℝ) 1) :=
        ⟨⟨by linarith, by linarith⟩, hy⟩
      have hdist : dist (s, y) (s₀, y) < δ₁ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
        exact hs2
      have hbound := hδ₁ (s, y) hmem₁ (s₀, y) hmem₂ hdist
      rw [Real.dist_eq] at hbound
      exact hbound.le
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hpt_le
    linarith
  have hK : IsCompact ((Set.Icc (t - 1) (t + 1)) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hF'_cont : Continuous (fun p : ℝ × ℝ ↦
      2 * (u p.1 p.2 - 1) * pureQVoterWithNoiseRhs a ε 2 (u p.1) p.2) := by
    have h1 : Continuous (fun s : ℝ ↦ ∫ y in (0 : ℝ)..1, u s y) := by
      simpa [hu_mass] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
    unfold pureQVoterWithNoiseRhs
    fun_prop
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
    (F := fun s x ↦ (u s x - 1) ^ 2)
    (F' := fun s x ↦ 2 * (u s x - 1) * pureQVoterWithNoiseRhs a ε 2 (u s) x)
    (bound := fun _ ↦ max B 0)
    (Metric.ball_mem_nhds t zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards with s
    exact (((hu_cont s).sub continuous_const).pow 2).aestronglyMeasurable
  · exact (((hu_cont t).sub continuous_const).pow 2).intervalIntegrable 0 1
  · exact ((((hu_cont t).sub continuous_const).const_mul 2).mul
      (by unfold pureQVoterWithNoiseRhs; have _ := hu_cont t; fun_prop)).aestronglyMeasurable
  · filter_upwards with x hx
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hmem : (s, x) ∈ (Set.Icc (t - 1) (t + 1)) ×ˢ (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨by linarith, by linarith⟩, ⟨le_of_lt hx.1, hx.2⟩⟩
    exact (hB (s, x) hmem).trans (le_max_left B 0)
  · exact intervalIntegrable_const
  · filter_upwards with x hx
    intro s _
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hd := ((hu_sol s x ⟨le_of_lt hx.1, hx.2⟩).fun_sub (hasDerivAt_const s (1 : ℝ))).fun_pow 2
    convert hd using 1
    simp only [Nat.cast_ofNat]
    ring

/-- Nonlinear $L^2$ Lyapunov stability of the uniform equilibrium $u \equiv 1$ in the pure
$2$-voter model (`Proposition \ref{lem2}`): when $\epsilon > a > 0$, any mass-preserving
solution satisfying $|u(t, x) - 1| \le r$ with $a r < \epsilon - a$ decays exponentially in
$L^2([0, 1])$ at rate $2\mu = 2(\epsilon - a - a r) > 0$. -/
theorem pureTwoVoter_uniform_lyapunov_decay {a ε r T : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (h_stab : a * r < ε - a) {u : ℝ → ℝ → ℝ}
    (hu_sol : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ u s x) (pureQVoterWithNoiseRhs a ε 2 (u t) x) t)
    (hu_joint_cont : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hu_mass : ∀ t : ℝ, (∫ y in (0 : ℝ)..1, u t y) = 1)
    (hu_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u t x - 1| ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let E : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..1, (u s x - 1) ^ 2
    let μ : ℝ := ε - a - a * r
    E t ≤ Real.exp (-2 * μ * t) * E 0 := by
  intro E μ
  have _ := hr
  have _ := h_stab
  have hu_cont : ∀ s : ℝ, Continuous (u s) :=
    fun s ↦ hu_joint_cont.comp (continuous_const.prodMk continuous_id)
  have hE_nonneg : ∀ s : ℝ, 0 ≤ E s := by
    intro s
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
    exact sq_nonneg _
  have hE_ineq : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt E (2 * ((a - ε) * E s + a * (∫ x in (0 : ℝ)..1, (u s x - 1) ^ 3) -
        a * (E s) ^ 2)) s ∧
      2 * ((a - ε) * E s + a * (∫ x in (0 : ℝ)..1, (u s x - 1) ^ 3) -
        a * (E s) ^ 2) ≤ -2 * μ * E s := by
    intro s hs
    refine ⟨pureTwoVoter_l2_energy_deriv a ε hu_sol hu_joint_cont hu_mass s, ?_⟩
    have hw_c : Continuous (fun x ↦ u s x - 1) := (hu_cont s).sub continuous_const
    have hcube_le : (∫ x in (0 : ℝ)..1, (u s x - 1) ^ 3) ≤ r * E s := by
      have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, (u s x - 1) ^ 3 ≤ r * (u s x - 1) ^ 2 := by
        intro x hx
        have hb := hu_bound s hs x hx
        have habs : (u s x - 1) ^ 3 ≤ |u s x - 1| * (u s x - 1) ^ 2 := by
          calc
            (u s x - 1) ^ 3 = (u s x - 1) * (u s x - 1) ^ 2 := by ring
            _ ≤ |u s x - 1| * (u s x - 1) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        exact habs.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      have hmul_int : r * E s = ∫ x in (0 : ℝ)..1, r * (u s x - 1) ^ 2 :=
        (intervalIntegral.integral_const_mul r (fun x ↦ (u s x - 1) ^ 2)).symm
      rw [hmul_int]
      refine intervalIntegral.integral_mono_on zero_le_one ((hw_c.pow 3).intervalIntegrable 0 1)
        (((hw_c.pow 2).const_mul r).intervalIntegrable 0 1) h1
    have hsq_nonneg : 0 ≤ a * (E s) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have ha_cube : a * (∫ x in (0 : ℝ)..1, (u s x - 1) ^ 3) ≤ a * r * E s := by
      nlinarith [mul_le_mul_of_nonneg_left hcube_le ha.le]
    dsimp [μ]
    linarith [hE_nonneg s]
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * E s
  have hΦ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∃ d : ℝ, HasDerivAt Φ d s ∧ d ≤ 0 := by
    intro s hs
    obtain ⟨hEd, hEd_le⟩ := hE_ineq s hs
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * μ * τ))
        (Real.exp (2 * μ * s) * (2 * μ)) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * μ * τ) (2 * μ) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * μ)
      exact hlin.exp
    refine ⟨Real.exp (2 * μ * s) * (2 * μ) * E s +
        Real.exp (2 * μ * s) * (2 * ((a - ε) * E s +
          a * (∫ x in (0 : ℝ)..1, (u s x - 1) ^ 3) - a * (E s) ^ 2)),
      hexp.fun_mul hEd, ?_⟩
    have hexp_pos : 0 < Real.exp (2 * μ * s) := Real.exp_pos _
    have hfac : Real.exp (2 * μ * s) * (2 * μ) * E s +
        Real.exp (2 * μ * s) * (2 * ((a - ε) * E s +
          a * (∫ x in (0 : ℝ)..1, (u s x - 1) ^ 3) - a * (E s) ^ 2)) =
        Real.exp (2 * μ * s) * (2 * μ * E s +
          2 * ((a - ε) * E s + a * (∫ x in (0 : ℝ)..1, (u s x - 1) ^ 3) - a * (E s) ^ 2)) := by
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
  have hΦ_diff : ∀ s : ℝ, DifferentiableAt ℝ Φ s := by
    intro s
    have hEd := (pureTwoVoter_l2_energy_deriv a ε hu_sol hu_joint_cont hu_mass s).differentiableAt
    have hexp : DifferentiableAt ℝ (fun τ : ℝ ↦ Real.exp (2 * μ * τ)) s :=
      (differentiableAt_id.const_mul (2 * μ)).exp
    exact hexp.fun_mul hEd
  have hΦ_anti : AntitoneOn Φ (Set.Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) T)
      (continuous_iff_continuousAt.mpr fun s ↦ (hΦ_diff s).continuousAt).continuousOn
      (fun s _ ↦ (hΦ_diff s).differentiableWithinAt) ?_
    intro s hs
    obtain ⟨d, hd, hd_le⟩ := hΦ_deriv s (interior_subset hs)
    rw [hd.deriv]
    exact hd_le
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle := hΦ_anti h0_mem ht ht.1
  simp only [Φ, mul_zero, Real.exp_zero, one_mul] at hle
  calc
    E t = Real.exp (-2 * μ * t) * (Real.exp (2 * μ * t) * E t) := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ ≤ Real.exp (-2 * μ * t) * E 0 :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity check for `pureQVoterRhs_sub_lt_zero`: for $q = 2$ and the strictly increasing
non-negative density $u_0(x) = \frac{1}{2} + x$ on $[0, 1]$, the unique global maximizer is
$\tilde{x} = 1$, and at $x' = 0 < 1$ the drift satisfies
$f_2(u_0)(0) < f_2(u_0)(1)$. -/
theorem nonvacuity_pureQVoter_drift_ineq :
    let u₀ : ℝ → ℝ := fun x ↦ 1 / 2 + x
    ContinuousOn u₀ (Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u₀ y) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, u₀ y ≤ u₀ 1) ∧
      u₀ 0 < u₀ 1 ∧
      0 < (∫ y in (0 : ℝ)..1, u₀ y) ∧
      pureQVoterRhs 2 u₀ 0 < pureQVoterRhs 2 u₀ 1 := by
  intro u₀
  have hcont : ContinuousOn u₀ (Set.Icc (0 : ℝ) 1) := by
    unfold u₀
    fun_prop
  have hnonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u₀ y := fun y hy ↦ by
    simp only [u₀]
    linarith [hy.1]
  have hmax : ∀ y ∈ Set.Icc (0 : ℝ) 1, u₀ y ≤ u₀ 1 := fun y hy ↦ by
    simp only [u₀]
    linarith [hy.2]
  have hlt : u₀ 0 < u₀ 1 := by simp [u₀]
  have hint : 0 < ∫ y in (0 : ℝ)..1, u₀ y := by
    have hmono : (∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ)) ≤ ∫ y in (0 : ℝ)..1, u₀ y :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hcont.intervalIntegrable_of_Icc zero_le_one) fun y hy ↦ by
          simp only [u₀]
          linarith [hy.1]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    linarith
  exact ⟨hcont, hnonneg, hmax, hlt, hint,
    pureQVoterRhs_sub_lt_zero (by omega) hcont hnonneg ⟨zero_le_one, le_rfl⟩ hmax
      ⟨le_rfl, zero_le_one⟩ hlt hint⟩

/-- Non-vacuity check for `pureTwoVoter_uniform_lyapunov_decay`: at the paper's conformist
rate $a = 0.6$ and spontaneous opinion-change rate $\epsilon = 0.8 > a$, the uniform density
$u(t, x) \equiv 1$ satisfies every hypothesis of `pureTwoVoter_uniform_lyapunov_decay` with
radius $r = 1/4$ and decay rate $\mu = 0.8 - 0.6 - 0.6 \cdot (1/4) = 0.05 > 0$. -/
theorem nonvacuity_uniform_stability_witness :
    let a : ℝ := 3 / 5
    let ε : ℝ := 4 / 5
    let r : ℝ := 1 / 4
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    0 < a ∧ 0 ≤ r ∧ a * r < ε - a ∧
      (∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ u s x) (pureQVoterWithNoiseRhs a ε 2 (u t) x) t) ∧
      Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      (∀ t : ℝ, (∫ y in (0 : ℝ)..1, u t y) = 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, |u t x - 1| ≤ r) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, continuous_const, fun _ ↦ by simp, ?_⟩
  · intro t x _
    rw [pureQVoterWithNoiseRhs_one_eq_zero]
    exact hasDerivAt_const t 1
  · intro _ _ _ _
    norm_num

end

end Papers.arxiv_2410_08030
