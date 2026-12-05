module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Paolo Frasca, Elena
   Panteley, "SIS epidemics on open networks: A replacement-based approximation",
   arXiv:2403.16727 (v1), https://arxiv.org/abs/2403.16727. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16727.FirstMoment
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Second-Moment Analysis and Asymptotic Variance Bound

Formalizes Section VI of Vizuete, Frasca, and Panteley (`arXiv:2403.16727v1`) using standard Lean
axioms, proving the second-moment and variance bounds directly on the coupled replacement SIS PDMP
`sisReplacementTrajectory` under `pureReplacementMeasure ρ₀ μ ρ_Θ`:
* **Lemma 1 (Itô's Lemma for jump processes)** (`SIS.tex:418–424`): single-interval, piecewise,
  and general PDMP pathwise Itô formulas (`ito_lemma_pdmp_pathwise`), the almost-sure pathwise
  decomposition of $V(x(t))^2$ (`ae_sisReplacement_sq_aggregateV_decomp`), and the drift bound
  (`\label{eq:SDE_inequality_second_moment}`, `SIS.tex:473–477`).
* **Lemma 2 (Second-moment jump bound)** (`\label{lemma:jumps_V2}`, `SIS.tex:428–457`): proved for
  genuine random variables $(x^-, J, \Theta)$ (`lemma_jumps_V2`) and for the PDMP jump kernel
  `replacementMarkMeasure` (`integral_replacementMarkMeasure_sq_aggregateV_sub_le`).
* **Proposition 4** (`\label{prop:second_moment}`, `\label{eq:second_moment}`, `SIS.tex:461–505`)
  and **Asymptotic Variance Bound** (`SIS.tex:510–515`): second-moment Dynkin equation,
  differential inequality (`\label{eq:ODE_second moment}`), transient bound
  (`\label{eq:solution_ODE_SIS_second_moment}`), and asymptotic second-moment and variance bounds
  directly on `sisReplacementTrajectory`.

## Main declarations

* `Papers.«arxiv-2403.16727».ito_lemma_jump_interval`,
  `Papers.«arxiv-2403.16727».ito_lemma_piecewise_jump`,
  `Papers.«arxiv-2403.16727».ito_lemma_pdmp_pathwise`,
  `Papers.«arxiv-2403.16727».ae_sisReplacement_sq_aggregateV_decomp`: Lemma 1 and $V^2$ Itô formula.
* `Papers.«arxiv-2403.16727».sq_aggregateV_replaceAgent`,
  `Papers.«arxiv-2403.16727».condExp_sq_aggregateV_replaceAgent_le`,
  `Papers.«arxiv-2403.16727».integral_replacementMarkMeasure_sq_aggregateV_sub_le`,
  `Papers.«arxiv-2403.16727».lemma_jumps_V2`: Lemma 2 (`\label{lemma:jumps_V2}`).
* `Papers.«arxiv-2403.16727».hasDerivWithinAt_integral_sq_aggregateV_sisReplacement`,
  `Papers.«arxiv-2403.16727».hasDerivAt_integral_sq_aggregateV_sisReplacement`,
  `Papers.«arxiv-2403.16727».expected_sisReplacement_secondMoment_deriv_le`,
  `Papers.«arxiv-2403.16727».expectation_sq_aggregateV_le_transient`,
  `Papers.«arxiv-2403.16727».prop_second_moment`: Proposition 4 (`\label{prop:second_moment}`).
* `Papers.«arxiv-2403.16727».limsup_variance_aggregateV_le_of_bounded`,
  `Papers.«arxiv-2403.16727».limsup_variance_aggregateV_le`: asymptotic variance bound.

## Source correspondence

* `SIS.tex`, Section VI (`lines 414–516`): Lemma 1,
  `\label{lemma:jumps_V2}`, `\label{prop:second_moment}`, `\label{eq:second_moment}`,
  `\label{eq:SDE_inequality_second_moment}`, `\label{eq:ODE_second moment}`,
  `\label{eq:solution_ODE_SIS_second_moment}`, variance inequality (`lines 511–514`).

## Formalization Notes

* None in Section VI.
-/

public section

namespace Papers.arxiv_2403_16727

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### Section VI: Lemma 1 (Itô's Lemma for Jump Processes) -/

section ItoLemma

variable {n₀ : ℕ}

/-- **Lemma 1 (Itô's Lemma on a single inter-jump interval with jump at $T_2$)**
(`SIS.tex:418–424`): for $\phi : \mathbb{R} \to \mathbb{R}$ differentiable and $V$ with drift
$\dot{V}(\tau) = f(\tau)$ on $[T_1, T_2]$ and jump $g$ at $T_2$,
$\phi(V(T_2) + g) - \phi(V(T_1)) = \int_{T_1}^{T_2} \phi'(V(\tau)) f(\tau)\, d\tau +
(\phi(V(T_2) + g) - \phi(V(T_2)))$. -/
theorem ito_lemma_jump_interval {φ φ' V f : ℝ → ℝ} {T₁ T₂ g : ℝ} (hT : T₁ ≤ T₂)
    (hφ : ∀ v : ℝ, HasDerivAt φ (φ' v) v)
    (hV : ∀ τ ∈ Icc T₁ T₂, HasDerivAt V (f τ) τ)
    (hint : IntervalIntegrable (fun τ ↦ φ' (V τ) * f τ) volume T₁ T₂) :
    φ (V T₂ + g) - φ (V T₁) =
      (∫ τ in T₁..T₂, φ' (V τ) * f τ) + (φ (V T₂ + g) - φ (V T₂)) := by
  have hcomp : ∀ τ ∈ uIcc T₁ T₂, HasDerivAt (fun s ↦ φ (V s)) (φ' (V τ) * f τ) τ := by
    rw [uIcc_of_le hT]; intro τ hτ; exact (hφ (V τ)).comp τ (hV τ hτ)
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint]

/-- **Lemma 1 (Piecewise Itô's Lemma across $N$ Poisson jump intervals)** (`SIS.tex:418–424`). -/
theorem ito_lemma_piecewise_jump {φ φ' : ℝ → ℝ} {T : ℕ → ℝ} {V f : ℕ → ℝ → ℝ} (N : ℕ)
    (hφ : ∀ v : ℝ, HasDerivAt φ (φ' v) v) (hT : ∀ k < N, T k ≤ T (k + 1))
    (hV : ∀ k < N, ∀ τ ∈ Icc (T k) (T (k + 1)), HasDerivAt (V k) (f k τ) τ)
    (hint : ∀ k < N,
      IntervalIntegrable (fun τ ↦ φ' (V k τ) * f k τ) volume (T k) (T (k + 1))) :
    let g : ℕ → ℝ := fun k ↦ V (k + 1) (T (k + 1)) - V k (T (k + 1))
    φ (V N (T N)) =
      φ (V 0 (T 0)) +
        (∑ k ∈ Finset.range N, ∫ τ in T k..T (k + 1), φ' (V k τ) * f k τ) +
        (∑ k ∈ Finset.range N, (φ (V k (T (k + 1)) + g k) - φ (V k (T (k + 1))))) := by
  intro g
  induction N with
  | zero => simp
  | succ N ih =>
    have hrec := ih (fun k hk ↦ hT k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hV k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hint k (Nat.lt_succ_of_lt hk))
    have hstep := ito_lemma_jump_interval (g := g N)
      (hT N (Nat.lt_succ_self N)) hφ (hV N (Nat.lt_succ_self N)) (hint N (Nat.lt_succ_self N))
    have hadd : V N (T (N + 1)) + g N = V (N + 1) (T (N + 1)) := by dsimp only [g]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [congrArg φ hadd]

/-- **Lemma 1 (Pathwise Itô's Lemma along a Poisson-driven PDMP trajectory)** (`SIS.tex:418–424`):
for a differentiable test function $\phi : \mathbb{R} \to \mathbb{R}$ and scalar observable
$V : E \to \mathbb{R}$ with drift $f_V$ along $\Phi$, every non-explosive PDMP sample path obeys
$$\phi(V(X_t(\omega))) - \phi(V(X_0(\omega))) =
  \int_0^t \phi'(V(X_s(\omega))) f_V(X_s(\omega))\, ds +
  \sum_{k=0}^{N_t(\omega)-1}
    \bigl(\phi(V(Y_{k+1}(\omega))) - \phi(V(\Phi(\tau_k(\omega), Y_k(\omega))))\bigr).$$ -/
theorem ito_lemma_pdmp_pathwise {E : Type*} {M : Type*}
    {Φ : ℝ → E → E} {ψ : E → M → E} {S : Set E}
    {φ φ' : ℝ → ℝ} {V fV : E → ℝ} {ω : PoissonPDMPSample E M}
    (hmono : StrictMono (poissonPDMPJumpTime ω))
    (htend : Tendsto (poissonPDMPJumpTime ω) atTop atTop)
    (hΦ0 : ∀ x ∈ S, Φ 0 x = x)
    (hY : ∀ k : ℕ, poissonPDMPPostJump Φ ψ ω k ∈ S)
    (hφ : ∀ v : ℝ, HasDerivAt φ (φ' v) v)
    (hV : ∀ x ∈ S, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ V (Φ u x)) (fV (Φ s x)) (Ici 0) s)
    (hint : ∀ x ∈ S, ∀ τ : ℝ, 0 ≤ τ →
      IntervalIntegrable (fun u ↦ φ' (V (Φ u x)) * fV (Φ u x)) volume 0 τ)
    {t : ℝ} (ht : 0 ≤ t) :
    φ (V (poissonPDMPTrajectory Φ ψ t ω)) - φ (V (poissonPDMPTrajectory Φ ψ 0 ω)) =
      (∫ s in (0 : ℝ)..t,
        φ' (V (poissonPDMPTrajectory Φ ψ s ω)) * fV (poissonPDMPTrajectory Φ ψ s ω)) +
        ∑ k ∈ Finset.range (poissonPDMPCount ω t),
          (φ (V (poissonPDMPPostJump Φ ψ ω (k + 1))) -
            φ (V (Φ ((ω.2 k).1 : ℝ) (poissonPDMPPostJump Φ ψ ω k)))) :=
  poissonPDMPTrajectory_pathwise_decomp (f := fun x ↦ φ (V x))
    (Df := fun x ↦ φ' (V x) * fV x) hmono htend hΦ0 hY
    (fun x hx s hs ↦ (hφ (V (Φ s x))).comp_hasDerivWithinAt s (hV x hx s hs)) hint ht

/-- Inter-jump derivative of $V(x(t))^2$ via Itô's Lemma with $\phi(V) = V^2$
(`SIS.tex:473–476`): $\frac{d}{dt} (V(x(t))^2) = 2 V(x(t)) \omega(x(t))$. -/
theorem hasDerivAt_sq_aggregateV_along_sis {A : Matrix (Fin n₀) (Fin n₀) ℝ} {β δ : ℝ}
    {x : ℝ → Fin n₀ → ℝ} {t : ℝ}
    (hx : ∀ i : Fin n₀, HasDerivAt (fun s ↦ x s i) (sisVectorField A β δ (x t) i) t) :
    HasDerivAt (fun s ↦ (aggregateV (x s)) ^ 2)
      (2 * aggregateV (x t) * sisDriftV A β δ (x t)) t := by
  have hV := hasDerivAt_aggregateV_along_sis hx
  simp_rw [sq]; convert hV.mul hV using 1; ring

/-- Continuous-time drift bound for $V(x)^2$ (`\label{eq:SDE_inequality_second_moment}`,
`SIS.tex:475–476`):
for $x \in [0, 1]^{n_0}$, $2 V(x) \omega(x) \le 4 (\beta \bar{\lambda}_1 - \delta) V(x)^2$. -/
theorem two_mul_aggregateV_mul_sisDriftV_le [NeZero n₀] {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n₀, 0 ≤ A i j)
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) {x : Fin n₀ → ℝ} (hx : ∀ i : Fin n₀, x i ∈ Icc (0 : ℝ) 1) :
    2 * aggregateV x * sisDriftV A β δ x ≤
      4 * (β * hA.maxEigenvalue - δ) * (aggregateV x) ^ 2 := by
  have hdrift := sisDriftV_le hA hA_nonneg hβ δ hx
  calc 2 * aggregateV x * sisDriftV A β δ x
      ≤ 2 * aggregateV x * (2 * (β * hA.maxEigenvalue - δ) * aggregateV x) :=
        mul_le_mul_of_nonneg_left hdrift (mul_nonneg two_pos.le (aggregateV_nonneg x))
    _ = 4 * (β * hA.maxEigenvalue - δ) * (aggregateV x) ^ 2 := by ring

end ItoLemma

/-! ### Section VI: Lemma 2 (Change of $\mathbb{E}[V^2]$ During an Agent Replacement) -/

section Lemma2

variable {n₀ : ℕ}

/-- Pointwise square expansion of $V(x^+)^2$ when agent $j$ is replaced by $\theta$
(`SIS.tex:440–441`). -/
theorem sq_aggregateV_replaceAgent (xMinus : Fin n₀ → ℝ) (j : Fin n₀) (θ : ℝ) :
    (aggregateV (replaceAgent xMinus j θ)) ^ 2 =
      (aggregateV xMinus) ^ 2 + θ ^ 4 / (n₀ : ℝ) ^ 2 + (xMinus j) ^ 4 / (n₀ : ℝ) ^ 2 +
        (2 * θ ^ 2 * aggregateV xMinus) / (n₀ : ℝ) -
        (2 * (xMinus j) ^ 2 * aggregateV xMinus) / (n₀ : ℝ) -
        (2 * θ ^ 2 * (xMinus j) ^ 2) / (n₀ : ℝ) ^ 2 := by
  rw [aggregateV_replaceAgent]; ring

/-- Exact average of $V(\mathrm{replaceAgent}\, x^-\, j\, \theta)^2$ over all
$j \in \mathrm{Fin}\, n_0$ (`SIS.tex:448–449`). -/
theorem condExp_sq_aggregateV_replaceAgent_eq (hn₀ : 0 < n₀)
    (xMinus : Fin n₀ → ℝ) (θ : ℝ) :
    (1 / (n₀ : ℝ)) * (∑ j : Fin n₀, (aggregateV (replaceAgent xMinus j θ)) ^ 2) =
      (((n₀ : ℝ) - 2) / (n₀ : ℝ)) * (aggregateV xMinus) ^ 2 +
        θ ^ 4 / (n₀ : ℝ) ^ 2 +
        (1 / (n₀ : ℝ) ^ 3) * (∑ j : Fin n₀, (xMinus j) ^ 4) +
        ((2 * θ ^ 2 * ((n₀ : ℝ) - 1)) / (n₀ : ℝ) ^ 2) * aggregateV xMinus := by
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  simp_rw [sq_aggregateV_replaceAgent]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  have hsum_sq : (∑ j : Fin n₀, (xMinus j) ^ 2) = (n₀ : ℝ) * aggregateV xMinus := by
    rw [aggregateV_def, ← mul_assoc, mul_one_div_cancel hn', one_mul]
  have hterm1 : (∑ j : Fin n₀, 2 * (xMinus j) ^ 2 * aggregateV xMinus) =
      2 * ((n₀ : ℝ) * aggregateV xMinus) * aggregateV xMinus := by
    rw [← hsum_sq, Finset.mul_sum, Finset.sum_mul]
  have hterm2 : (∑ j : Fin n₀, 2 * θ ^ 2 * (xMinus j) ^ 2) =
      2 * θ ^ 2 * ((n₀ : ℝ) * aggregateV xMinus) := by
    rw [← hsum_sq, Finset.mul_sum]
  rw [hterm1, hterm2]; field_simp [hn']; ring

/-- For $x^- \in [0, 1]^{n_0}$, $\sum_{j=1}^{n_0} (x_j^-)^4 \le n_0 V(x^-)$ (`SIS.tex:450`). -/
theorem sum_pow_four_le_mul_aggregateV {xMinus : Fin n₀ → ℝ}
    (hx : ∀ j : Fin n₀, xMinus j ∈ Icc (0 : ℝ) 1) :
    (∑ j : Fin n₀, (xMinus j) ^ 4) ≤ (n₀ : ℝ) * aggregateV xMinus := by
  by_cases hn₀ : n₀ = 0
  · subst hn₀; simp [aggregateV_def]
  · have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
    rw [show (n₀ : ℝ) * aggregateV xMinus = ∑ j : Fin n₀, (xMinus j) ^ 2 by
      rw [aggregateV_def, ← mul_assoc, mul_one_div_cancel hn', one_mul]]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq_le : (xMinus j) ^ 2 ≤ 1 := by nlinarith [(hx j).1, (hx j).2]
    rw [show (xMinus j) ^ 4 = (xMinus j) ^ 2 * (xMinus j) ^ 2 by ring]
    nlinarith [sq_nonneg (xMinus j)]

/-- Conditional expectation bound for $(V^+)^2$ given $(x^-, \theta)$ (`SIS.tex:448–454`). -/
theorem condExp_sq_aggregateV_replaceAgent_le (hn₀ : 0 < n₀)
    {xMinus : Fin n₀ → ℝ} (hx : ∀ j : Fin n₀, xMinus j ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    (1 / (n₀ : ℝ)) * (∑ j : Fin n₀, (aggregateV (replaceAgent xMinus j θ)) ^ 2) ≤
      (((n₀ : ℝ) - 2) / (n₀ : ℝ)) * (aggregateV xMinus) ^ 2 +
        θ ^ 4 / (n₀ : ℝ) ^ 2 +
        ((2 * θ ^ 2 * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) * aggregateV xMinus := by
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  rw [condExp_sq_aggregateV_replaceAgent_eq hn₀ xMinus θ]
  have h4_div : (1 / (n₀ : ℝ) ^ 3) * (∑ j : Fin n₀, (xMinus j) ^ 4) ≤
      (1 / (n₀ : ℝ) ^ 2) * aggregateV xMinus :=
    (mul_le_mul_of_nonneg_left (sum_pow_four_le_mul_aggregateV hx) (by positivity)).trans_eq
      (by field_simp [hn'])
  have hcomb : (1 / (n₀ : ℝ) ^ 2) * aggregateV xMinus +
        ((2 * θ ^ 2 * ((n₀ : ℝ) - 1)) / (n₀ : ℝ) ^ 2) * aggregateV xMinus =
      ((2 * θ ^ 2 * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) * aggregateV xMinus := by ring
  linarith

private lemma integrable_pow_of_ae_Icc (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ]
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) (k : ℕ) : Integrable (fun θ : ℝ ↦ θ ^ k) ρ_Θ := by
  refine Integrable.of_bound (measurable_id.pow_const k).aestronglyMeasurable 1 ?_
  filter_upwards [hρΘ] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hθ.1 k)]; exact pow_le_one₀ hθ.1 hθ.2

private lemma integral_replacementMarkMeasure_sq_aggregateV_sub_eq [NeZero n₀]
    (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ]
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) (x : Fin n₀ → ℝ) :
    (∫ m, ((aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2)
        ∂replacementMarkMeasure n₀ ρ_Θ) =
      -(2 / (n₀ : ℝ)) * (aggregateV x) ^ 2 + (∫ θ, θ ^ 4 ∂ρ_Θ) / (n₀ : ℝ) ^ 2 +
        (1 / (n₀ : ℝ) ^ 3) * (∑ j : Fin n₀, (x j) ^ 4) +
        ((2 * (∫ θ, θ ^ 2 ∂ρ_Θ) * ((n₀ : ℝ) - 1)) / (n₀ : ℝ) ^ 2) * aggregateV x := by
  have hn₀ : 0 < n₀ := NeZero.pos n₀
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have : Nonempty (Fin n₀) := ⟨⟨0, hn₀⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n₀))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hΘ₂ := integrable_pow_of_ae_Icc ρ_Θ hρΘ 2
  have hΘ₄ := integrable_pow_of_ae_Icc ρ_Θ hρΘ 4
  rw [replacementMarkMeasure_def]
  have hmeas_g : Measurable
      (fun m : Fin n₀ × ℝ ↦ (aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2) :=
    (((continuous_aggregateV n₀).pow 2).measurable.comp
      (measurable_replacementJump.comp (measurable_const.prodMk measurable_id))).sub
      measurable_const
  have hint_g : Integrable
      (fun m : Fin n₀ × ℝ ↦ (aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2)
      ((uniformOn (Set.univ : Set (Fin n₀))).prod ρ_Θ) := by
    refine Integrable.of_bound hmeas_g.aestronglyMeasurable ((aggregateV x + 1) ^ 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hρΘ] with m hm
    rw [replacementJump_def, Real.norm_eq_abs, abs_le]
    have hV0 := aggregateV_nonneg x; have hVp0 := aggregateV_nonneg (replaceAgent x m.1 m.2)
    have hVp_le : aggregateV (replaceAgent x m.1 m.2) ≤ aggregateV x + 1 := by
      rw [aggregateV_replaceAgent]
      have hdiv1 : m.2 ^ 2 / (n₀ : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hn₀)]
        nlinarith [hm.1, hm.2, Nat.one_le_cast (α := ℝ).mpr hn₀]
      have hxj : 0 ≤ (x m.1) ^ 2 / (n₀ : ℝ) := by positivity
      linarith
    constructor <;> nlinarith [sq_nonneg (aggregateV (replaceAgent x m.1 m.2)),
      sq_nonneg (aggregateV x)]
  rw [integral_prod_symm _ hint_g]
  have hinner : ∀ θ : ℝ,
      (∫ j, ((aggregateV (replacementJump x (j, θ))) ^ 2 - (aggregateV x) ^ 2)
          ∂uniformOn (Set.univ : Set (Fin n₀))) =
        (-(2 / (n₀ : ℝ)) * (aggregateV x) ^ 2 + (1 / (n₀ : ℝ) ^ 3) * (∑ j : Fin n₀, (x j) ^ 4)) +
          (1 / (n₀ : ℝ) ^ 2) * θ ^ 4 +
          ((2 * ((n₀ : ℝ) - 1) * aggregateV x) / (n₀ : ℝ) ^ 2) * θ ^ 2 := fun θ ↦ by
    simp_rw [replacementJump_def]
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul, ← one_div,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, condExp_sq_aggregateV_replaceAgent_eq hn₀ x θ]
    field_simp [hn']; ring
  simp_rw [hinner]
  have h1 : Integrable (fun θ : ℝ ↦ (-(2 / (n₀ : ℝ)) * (aggregateV x) ^ 2 +
      (1 / (n₀ : ℝ) ^ 3) * (∑ j : Fin n₀, (x j) ^ 4)) + (1 / (n₀ : ℝ) ^ 2) * θ ^ 4) ρ_Θ :=
    (integrable_const _).add (hΘ₄.const_mul _)
  rw [integral_add h1 (hΘ₂.const_mul _), integral_add (integrable_const _) (hΘ₄.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  ring

/-- Jump-generator inequality for $(V^+)^2 - (V^-)^2$ under `replacementMarkMeasure n₀ ρ_Θ`
(`\label{lemma:jumps_V2}`, `SIS.tex:428–457`): for every $x \in [0, 1]^{n_0}$ and every
replacement distribution $\rho_\Theta$ supported on $[0, 1]$. -/
theorem integral_replacementMarkMeasure_sq_aggregateV_sub_le [NeZero n₀]
    (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ]
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) {x : Fin n₀ → ℝ} (hx : x ∈ unitCube n₀) :
    (∫ m, ((aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2)
        ∂replacementMarkMeasure n₀ ρ_Θ) ≤
      -(2 / (n₀ : ℝ)) * (aggregateV x) ^ 2 + (∫ θ, θ ^ 4 ∂ρ_Θ) / (n₀ : ℝ) ^ 2 +
        ((2 * (∫ θ, θ ^ 2 ∂ρ_Θ) * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) * aggregateV x := by
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos n₀).ne'
  rw [integral_replacementMarkMeasure_sq_aggregateV_sub_eq ρ_Θ hρΘ x]
  have h4_div : (1 / (n₀ : ℝ) ^ 3) * (∑ j : Fin n₀, (x j) ^ 4) ≤
      (1 / (n₀ : ℝ) ^ 2) * aggregateV x :=
    (mul_le_mul_of_nonneg_left (sum_pow_four_le_mul_aggregateV (mem_unitCube.mp hx))
      (by positivity)).trans_eq (by field_simp [hn'])
  have hcomb : (1 / (n₀ : ℝ) ^ 2) * aggregateV x +
        ((2 * (∫ θ, θ ^ 2 ∂ρ_Θ) * ((n₀ : ℝ) - 1)) / (n₀ : ℝ) ^ 2) * aggregateV x =
      ((2 * (∫ θ, θ ^ 2 ∂ρ_Θ) * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) * aggregateV x := by ring
  linarith

private lemma integral_indep_uniformOn_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn₀ : 0 < n₀)
    {xMinus : Ω → Fin n₀ → ℝ} (hx_meas : AEMeasurable xMinus P)
    {J : Ω → Fin n₀} (hJ_law : HasLaw J (uniformOn (Set.univ : Set (Fin n₀))) P)
    (hxJ_indep : IndepFun xMinus J P) {F : (Fin n₀ → ℝ) × Fin n₀ → ℝ} (hF_meas : Measurable F)
    (hF_int : Integrable (fun ω ↦ F (xMinus ω, J ω)) P) :
    (∫ ω, F (xMinus ω, J ω) ∂P) = (1 / (n₀ : ℝ)) * ∫ ω, (∑ j : Fin n₀, F (xMinus ω, j)) ∂P := by
  have : Nonempty (Fin n₀) := ⟨⟨0, hn₀⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n₀))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (P.map xMinus) :=
    (Measure.isProbabilityMeasure_map_iff hx_meas).mpr inferInstance
  have hpair_meas : AEMeasurable (fun ω ↦ (xMinus ω, J ω)) P :=
    hx_meas.prodMk hJ_law.aemeasurable
  have hmap_prod : P.map (fun ω ↦ (xMinus ω, J ω)) =
      (P.map xMinus).prod (uniformOn (Set.univ : Set (Fin n₀))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx_meas hJ_law.aemeasurable).mp hxJ_indep,
      hJ_law.map_eq]
  have hF_int_prod : Integrable F ((P.map xMinus).prod (uniformOn (Set.univ : Set (Fin n₀)))) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hpair_meas).mpr hF_int
  have hsum_meas : Measurable (fun x : Fin n₀ → ℝ ↦ ∑ j : Fin n₀, F (x, j)) :=
    Finset.measurable_sum _ fun j _ ↦ hF_meas.comp (measurable_id.prodMk measurable_const)
  calc (∫ ω, F (xMinus ω, J ω) ∂P)
      = ∫ q, F q ∂(P.map (fun ω ↦ (xMinus ω, J ω))) :=
        (integral_map hpair_meas hF_meas.aestronglyMeasurable).symm
    _ = ∫ q, F q ∂((P.map xMinus).prod (uniformOn (Set.univ : Set (Fin n₀)))) := by rw [hmap_prod]
    _ = ∫ x, (∫ j, F (x, j) ∂uniformOn (Set.univ : Set (Fin n₀))) ∂(P.map xMinus) :=
        integral_prod F hF_int_prod
    _ = ∫ x, ((1 / (n₀ : ℝ)) * ∑ j : Fin n₀, F (x, j)) ∂(P.map xMinus) := by
        congr 1; ext x
        rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul, one_div]
    _ = (1 / (n₀ : ℝ)) * ∫ x, (∑ j : Fin n₀, F (x, j)) ∂(P.map xMinus) := integral_const_mul _ _
    _ = (1 / (n₀ : ℝ)) * ∫ ω, (∑ j : Fin n₀, F (xMinus ω, j)) ∂P := by
        rw [integral_map hx_meas hsum_meas.aestronglyMeasurable]

/-- **Lemma 2 (Second-moment jump bound during replacement)** (`\label{lemma:jumps_V2}`,
`SIS.tex:428–457`): for a pre-jump state $x^- \in [0, 1]^{n_0}$, an independent uniformly chosen
replaced agent $J \in \mathrm{Fin}\, n_0$, and an arriving infection state $\Theta$ independent of
$(x^-, J)$ with finite second and fourth moments,
$$\mathbb{E}[V^2(x(t^+))] - \mathbb{E}[V^2(x(t^-))] \le
  -\frac{2}{n_0}\mathbb{E}[V^2(x(t^-))] + \frac{\mathbb{E}[\Theta^4]}{n_0^2} +
  \left(\frac{2\mathbb{E}[\Theta^2](n_0 - 1) + 1}{n_0^2}\right)\mathbb{E}[V(x(t^-))].$$ -/
theorem lemma_jumps_V2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn₀ : 0 < n₀)
    {xMinus : Ω → Fin n₀ → ℝ} (hx_meas : AEMeasurable xMinus P)
    (hx_Icc : ∀ ω : Ω, ∀ j : Fin n₀, xMinus ω j ∈ Icc (0 : ℝ) 1)
    {J : Ω → Fin n₀} (hJ_law : HasLaw J (uniformOn (Set.univ : Set (Fin n₀))) P)
    (hxJ_indep : IndepFun xMinus J P)
    {Θ : Ω → ℝ} (hΘ₂ : Integrable (fun ω ↦ (Θ ω) ^ 2) P)
    (hΘ₄ : Integrable (fun ω ↦ (Θ ω) ^ 4) P)
    (hΘ_indep : IndepFun (fun ω ↦ (xMinus ω, J ω)) Θ P) :
    (∫ ω, (aggregateV (replaceAgent (xMinus ω) (J ω) (Θ ω))) ^ 2 ∂P) -
        (∫ ω, (aggregateV (xMinus ω)) ^ 2 ∂P) ≤
      -(2 / (n₀ : ℝ)) * (∫ ω, (aggregateV (xMinus ω)) ^ 2 ∂P) +
        (∫ ω, (Θ ω) ^ 4 ∂P) / (n₀ : ℝ) ^ 2 +
        ((2 * (∫ ω, (Θ ω) ^ 2 ∂P) * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) *
          (∫ ω, aggregateV (xMinus ω) ∂P) := by
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have hpair_meas : AEMeasurable (fun ω ↦ (xMinus ω, J ω)) P :=
    hx_meas.prodMk hJ_law.aemeasurable
  have hφV_meas : Measurable (fun q : (Fin n₀ → ℝ) × Fin n₀ ↦ aggregateV q.1) :=
    (continuous_aggregateV n₀).measurable.comp measurable_fst
  have hφ2_meas : Measurable (fun q : (Fin n₀ → ℝ) × Fin n₀ ↦ (q.1 q.2) ^ 2) :=
    measurable_from_prod_countable_left fun j ↦ (measurable_pi_apply j).pow_const 2
  have hφ4_meas : Measurable (fun q : (Fin n₀ → ℝ) × Fin n₀ ↦ (q.1 q.2) ^ 4) :=
    measurable_from_prod_countable_left fun j ↦ (measurable_pi_apply j).pow_const 4
  have hφ2V_meas : Measurable (fun q : (Fin n₀ → ℝ) × Fin n₀ ↦ (q.1 q.2) ^ 2 * aggregateV q.1) :=
    hφ2_meas.mul hφV_meas
  have hV_Icc : ∀ ω, aggregateV (xMinus ω) ∈ Icc (0 : ℝ) 1 :=
    fun ω ↦ aggregateV_mem_Icc hn₀ (hx_Icc ω)
  have hbdd_int : ∀ {g : Ω → ℝ}, AEStronglyMeasurable g P → (∀ ω, g ω ∈ Icc (0 : ℝ) 1) →
      Integrable g P := fun hg hIcc ↦
    Integrable.of_bound hg 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hIcc ω).1]; exact (hIcc ω).2)
  have hmulΘ_int : ∀ {g : Ω → ℝ}, AEStronglyMeasurable g P → (∀ ω, g ω ∈ Icc (0 : ℝ) 1) →
      Integrable (fun ω ↦ g ω * (Θ ω) ^ 2) P := fun hg hIcc ↦
    hΘ₂.mono' (hg.mul hΘ₂.aestronglyMeasurable) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hIcc ω).1, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(hIcc ω).2, sq_nonneg (Θ ω)])
  have hV_meas : AEStronglyMeasurable (fun ω ↦ aggregateV (xMinus ω)) P :=
    (hφV_meas.comp_aemeasurable hpair_meas).aestronglyMeasurable
  have hx2_meas : AEStronglyMeasurable (fun ω ↦ (xMinus ω (J ω)) ^ 2) P :=
    (hφ2_meas.comp_aemeasurable hpair_meas).aestronglyMeasurable
  have hx2_Icc : ∀ ω, (xMinus ω (J ω)) ^ 2 ∈ Icc (0 : ℝ) 1 := fun ω ↦
    ⟨sq_nonneg _, by nlinarith [(hx_Icc ω (J ω)).1, (hx_Icc ω (J ω)).2]⟩
  have hV_int : Integrable (fun ω ↦ aggregateV (xMinus ω)) P := hbdd_int hV_meas hV_Icc
  have hVsq_int : Integrable (fun ω ↦ (aggregateV (xMinus ω)) ^ 2) P :=
    hbdd_int (hV_meas.pow 2) fun ω ↦ ⟨sq_nonneg _, by nlinarith [(hV_Icc ω).1, (hV_Icc ω).2]⟩
  have hx2_int : Integrable (fun ω ↦ (xMinus ω (J ω)) ^ 2) P := hbdd_int hx2_meas hx2_Icc
  have hx4_int : Integrable (fun ω ↦ (xMinus ω (J ω)) ^ 4) P :=
    hbdd_int (hφ4_meas.comp_aemeasurable hpair_meas).aestronglyMeasurable fun ω ↦
      ⟨pow_nonneg (hx_Icc ω (J ω)).1 4, pow_le_one₀ (hx_Icc ω (J ω)).1 (hx_Icc ω (J ω)).2⟩
  have hx2V_int : Integrable (fun ω ↦ (xMinus ω (J ω)) ^ 2 * aggregateV (xMinus ω)) P :=
    hbdd_int (hφ2V_meas.comp_aemeasurable hpair_meas).aestronglyMeasurable fun ω ↦
      ⟨mul_nonneg (hx2_Icc ω).1 (hV_Icc ω).1,
        by nlinarith [(hx2_Icc ω).1, (hx2_Icc ω).2, (hV_Icc ω).1, (hV_Icc ω).2]⟩
  have hVΘ2_int : Integrable (fun ω ↦ aggregateV (xMinus ω) * (Θ ω) ^ 2) P :=
    hmulΘ_int hV_meas hV_Icc
  have hx2Θ2_int : Integrable (fun ω ↦ (xMinus ω (J ω)) ^ 2 * (Θ ω) ^ 2) P :=
    hmulΘ_int hx2_meas hx2_Icc
  have hpoint : ∀ ω : Ω,
      (aggregateV (replaceAgent (xMinus ω) (J ω) (Θ ω))) ^ 2 =
        ((aggregateV (xMinus ω)) ^ 2 + (Θ ω) ^ 4 / (n₀ : ℝ) ^ 2 +
            (xMinus ω (J ω)) ^ 4 / (n₀ : ℝ) ^ 2) +
          ((2 / (n₀ : ℝ)) * (aggregateV (xMinus ω) * (Θ ω) ^ 2) -
            (2 / (n₀ : ℝ)) * ((xMinus ω (J ω)) ^ 2 * aggregateV (xMinus ω)) -
            (2 / (n₀ : ℝ) ^ 2) * ((xMinus ω (J ω)) ^ 2 * (Θ ω) ^ 2)) := fun ω ↦ by
    rw [sq_aggregateV_replaceAgent]; ring
  simp_rw [hpoint]
  have h1a : Integrable (fun ω ↦ (aggregateV (xMinus ω)) ^ 2 + (Θ ω) ^ 4 / (n₀ : ℝ) ^ 2) P :=
    hVsq_int.add (hΘ₄.div_const _)
  have h1 : Integrable (fun ω ↦ (aggregateV (xMinus ω)) ^ 2 + (Θ ω) ^ 4 / (n₀ : ℝ) ^ 2 +
      (xMinus ω (J ω)) ^ 4 / (n₀ : ℝ) ^ 2) P := h1a.add (hx4_int.div_const _)
  have h2a : Integrable (fun ω ↦ (2 / (n₀ : ℝ)) * (aggregateV (xMinus ω) * (Θ ω) ^ 2) -
      (2 / (n₀ : ℝ)) * ((xMinus ω (J ω)) ^ 2 * aggregateV (xMinus ω))) P :=
    (hVΘ2_int.const_mul _).sub (hx2V_int.const_mul _)
  have h2 : Integrable (fun ω ↦ (2 / (n₀ : ℝ)) * (aggregateV (xMinus ω) * (Θ ω) ^ 2) -
      (2 / (n₀ : ℝ)) * ((xMinus ω (J ω)) ^ 2 * aggregateV (xMinus ω)) -
      (2 / (n₀ : ℝ) ^ 2) * ((xMinus ω (J ω)) ^ 2 * (Θ ω) ^ 2)) P :=
    h2a.sub (hx2Θ2_int.const_mul _)
  rw [integral_add h1 h2, integral_add h1a (hx4_int.div_const _),
    integral_add hVsq_int (hΘ₄.div_const _), integral_sub h2a (hx2Θ2_int.const_mul _),
    integral_sub (hVΘ2_int.const_mul _) (hx2V_int.const_mul _),
    integral_div, integral_div, integral_const_mul, integral_const_mul, integral_const_mul]
  have hVΘ2_eq : (∫ ω, aggregateV (xMinus ω) * (Θ ω) ^ 2 ∂P) =
      (∫ ω, aggregateV (xMinus ω) ∂P) * (∫ ω, (Θ ω) ^ 2 ∂P) :=
    (hΘ_indep.comp hφV_meas (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      hV_meas hΘ₂.aestronglyMeasurable
  have hx2Θ2_eq : (∫ ω, (xMinus ω (J ω)) ^ 2 * (Θ ω) ^ 2 ∂P) =
      (∫ ω, (xMinus ω (J ω)) ^ 2 ∂P) * (∫ ω, (Θ ω) ^ 2 ∂P) :=
    (hΘ_indep.comp hφ2_meas (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      hx2_meas hΘ₂.aestronglyMeasurable
  have hx2_eq : (∫ ω, (xMinus ω (J ω)) ^ 2 ∂P) = ∫ ω, aggregateV (xMinus ω) ∂P := by
    rw [integral_indep_uniformOn_eq hn₀ hx_meas hJ_law hxJ_indep hφ2_meas hx2_int,
      ← integral_const_mul]
    simp_rw [← aggregateV_def]
  have hx2V_eq : (∫ ω, (xMinus ω (J ω)) ^ 2 * aggregateV (xMinus ω) ∂P) =
      ∫ ω, (aggregateV (xMinus ω)) ^ 2 ∂P := by
    rw [integral_indep_uniformOn_eq hn₀ hx_meas hJ_law hxJ_indep hφ2V_meas hx2V_int,
      ← integral_const_mul]
    congr 1; ext ω; dsimp only; rw [← Finset.sum_mul, ← mul_assoc, ← aggregateV_def, sq]
  have hx4_le : (∫ ω, (xMinus ω (J ω)) ^ 4 ∂P) ≤ ∫ ω, aggregateV (xMinus ω) ∂P := by
    rw [integral_indep_uniformOn_eq hn₀ hx_meas hJ_law hxJ_indep hφ4_meas hx4_int,
      ← integral_const_mul]
    have hpt : ∀ ω, (1 / (n₀ : ℝ)) * ∑ j : Fin n₀, (xMinus ω j) ^ 4 ≤ aggregateV (xMinus ω) :=
      fun ω ↦ (mul_le_mul_of_nonneg_left (sum_pow_four_le_mul_aggregateV (hx_Icc ω))
        (by positivity)).trans_eq (by field_simp [hn'])
    have hsum4_int := hbdd_int
      (((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 4).comp_aemeasurable
        hx_meas).aestronglyMeasurable.const_mul (1 / (n₀ : ℝ)))
      fun ω ↦ ⟨mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hx_Icc ω j).1 4), (hpt ω).trans (hV_Icc ω).2⟩
    exact integral_mono hsum4_int hV_int hpt
  rw [hVΘ2_eq, hx2Θ2_eq, hx2_eq, hx2V_eq]
  have hx4_div : (∫ ω, (xMinus ω (J ω)) ^ 4 ∂P) / (n₀ : ℝ) ^ 2 ≤
      (∫ ω, aggregateV (xMinus ω) ∂P) / (n₀ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hx4_le (sq_nonneg _)
  have halg : (∫ ω, (Θ ω) ^ 4 ∂P) / (n₀ : ℝ) ^ 2 + (∫ ω, aggregateV (xMinus ω) ∂P) / (n₀ : ℝ) ^ 2 +
        ((2 / (n₀ : ℝ)) * ((∫ ω, aggregateV (xMinus ω) ∂P) * (∫ ω, (Θ ω) ^ 2 ∂P)) -
          (2 / (n₀ : ℝ)) * (∫ ω, (aggregateV (xMinus ω)) ^ 2 ∂P) -
          (2 / (n₀ : ℝ) ^ 2) * ((∫ ω, aggregateV (xMinus ω) ∂P) * (∫ ω, (Θ ω) ^ 2 ∂P))) =
      -(2 / (n₀ : ℝ)) * (∫ ω, (aggregateV (xMinus ω)) ^ 2 ∂P) +
        (∫ ω, (Θ ω) ^ 4 ∂P) / (n₀ : ℝ) ^ 2 +
        ((2 * (∫ ω, (Θ ω) ^ 2 ∂P) * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) *
          (∫ ω, aggregateV (xMinus ω) ∂P) := by field_simp [hn']; ring
  linarith

end Lemma2

/-! ### Section VI: Algebraic Coefficients, Transient Envelope, and Scalar Comparison -/

section SecondMomentRates

variable {n₀ : ℕ}

/-- Coefficient $a_V = 2 \left(\frac{2 n_0 \beta \bar{\lambda}_1 - 2 n_0 \delta - \mu}{n_0}\right)$
in the second-moment differential inequality (`\label{eq:ODE_second moment}`, `SIS.tex:484`). -/
noncomputable def secondMomentCoeffA (n₀ : ℕ) (β δ lam₁ μ : ℝ) : ℝ :=
  2 * firstMomentRate n₀ β δ lam₁ μ
theorem secondMomentCoeffA_def (n₀ : ℕ) (β δ lam₁ μ : ℝ) :
    secondMomentCoeffA n₀ β δ lam₁ μ = 2 * firstMomentRate n₀ β δ lam₁ μ := by
  unfold secondMomentCoeffA; rfl

/-- Coefficient $b_V = \mu \left(\frac{2 \mathbb{E}[\Theta^2](n_0 - 1) + 1}{n_0^2}\right)$
in the second-moment differential inequality (`\label{eq:ODE_second moment}`, `SIS.tex:484`). -/
noncomputable def secondMomentCoeffB (n₀ : ℕ) (μ EΘ₂ : ℝ) : ℝ :=
  μ * ((2 * EΘ₂ * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2)
theorem secondMomentCoeffB_def (n₀ : ℕ) (μ EΘ₂ : ℝ) :
    secondMomentCoeffB n₀ μ EΘ₂ = μ * ((2 * EΘ₂ * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) := by
  unfold secondMomentCoeffB; rfl

/-- Coefficient $c_V = \frac{\mu \mathbb{E}[\Theta^4]}{n_0^2}$ in the second-moment differential
inequality (`\label{eq:ODE_second moment}`, `SIS.tex:484`). -/
noncomputable def secondMomentCoeffC (n₀ : ℕ) (μ EΘ₄ : ℝ) : ℝ :=
  (μ * EΘ₄) / (n₀ : ℝ) ^ 2
theorem secondMomentCoeffC_def (n₀ : ℕ) (μ EΘ₄ : ℝ) :
    secondMomentCoeffC n₀ μ EΘ₄ = (μ * EΘ₄) / (n₀ : ℝ) ^ 2 := by
  unfold secondMomentCoeffC; rfl

theorem secondMomentCoeffA_neg (hn₀ : 0 < n₀) {β δ lam₁ μ : ℝ}
    (hstab : β * lam₁ - δ < 0) (hμ : 0 < μ) : secondMomentCoeffA n₀ β δ lam₁ μ < 0 := by
  rw [secondMomentCoeffA_def]; linarith [firstMomentRate_neg hn₀ hstab hμ]

theorem secondMomentCoeffB_nonneg (hn₀ : 0 < n₀) {μ EΘ₂ : ℝ} (hμ : 0 ≤ μ) (hEΘ₂ : 0 ≤ EΘ₂) :
    0 ≤ secondMomentCoeffB n₀ μ EΘ₂ := by
  rw [secondMomentCoeffB_def]
  have hn1 : (0 : ℝ) ≤ (n₀ : ℝ) - 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn₀]
  positivity

/-- Transient upper bound for $\mathbb{E}[V^2(x(t))]$ given by the right-hand side of
`\label{eq:solution_ODE_SIS_second_moment}` (`SIS.tex:501–502`). -/
noncomputable def secondMomentTransientBound (EV₀Sq aV bV cV dV mV t : ℝ) : ℝ :=
  (EV₀Sq + cV / aV + (2 * bV * dV) / aV + (bV * mV) / aV) * Real.exp (aV * t) -
    ((2 * bV * dV) / aV) * Real.exp ((aV / 2) * t) - (cV / aV + (bV * mV) / aV)
theorem secondMomentTransientBound_def (EV₀Sq aV bV cV dV mV t : ℝ) :
    secondMomentTransientBound EV₀Sq aV bV cV dV mV t =
      (EV₀Sq + cV / aV + (2 * bV * dV) / aV + (bV * mV) / aV) * Real.exp (aV * t) -
        ((2 * bV * dV) / aV) * Real.exp ((aV / 2) * t) - (cV / aV + (bV * mV) / aV) := by
  unfold secondMomentTransientBound; rfl
@[simp] theorem secondMomentTransientBound_zero (EV₀Sq aV bV cV dV mV : ℝ) :
    secondMomentTransientBound EV₀Sq aV bV cV dV mV 0 = EV₀Sq := by
  rw [secondMomentTransientBound_def]; simp; ring

/-- `secondMomentTransientBound` is the exact solution of the inhomogeneous linear ODE
$U_2'(t) = a_V U_2(t) + b_V (d_V e^{\frac{a_V}{2} t} + m_V) + c_V$ (`SIS.tex:499–503`). -/
theorem hasDerivAt_secondMomentTransientBound (EV₀Sq : ℝ) {aV : ℝ} (haV : aV ≠ 0)
    (bV cV dV mV t : ℝ) :
    HasDerivAt (secondMomentTransientBound EV₀Sq aV bV cV dV mV)
      (aV * secondMomentTransientBound EV₀Sq aV bV cV dV mV t +
        bV * (dV * Real.exp ((aV / 2) * t) + mV) + cV) t := by
  rw [show secondMomentTransientBound EV₀Sq aV bV cV dV mV = _ from
    funext (secondMomentTransientBound_def EV₀Sq aV bV cV dV mV)]
  have hexp1 : HasDerivAt (fun s ↦ Real.exp (aV * s)) (Real.exp (aV * t) * aV) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul aV).exp
  have hexp2 : HasDerivAt (fun s ↦ Real.exp ((aV / 2) * s))
      (Real.exp ((aV / 2) * t) * (aV / 2)) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (aV / 2)).exp
  have hd := ((hexp1.const_mul (EV₀Sq + cV / aV + (2 * bV * dV) / aV + (bV * mV) / aV)).sub
      (hexp2.const_mul ((2 * bV * dV) / aV))).sub_const (cV / aV + (bV * mV) / aV)
  convert hd using 1; field_simp [haV]; ring

/-- Asymptotic upper bound on $\limsup_{t \to \infty} \mathbb{E}[V^2(x(t))]$ and
$\limsup_{t \to \infty} \mathrm{Var}(V(x(t)))$ (`\label{eq:second_moment}`, `SIS.tex:467`). -/
noncomputable def secondMomentAsymptoticBound (n₀ : ℕ) (βBar δBar p μ EΘ₂ EΘ₄ : ℝ) : ℝ :=
  (μ * EΘ₄ * (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)) +
      μ ^ 2 * EΘ₂ * (2 * EΘ₂ * ((n₀ : ℝ) - 1) + 1)) /
    (2 * (n₀ : ℝ) * (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)) ^ 2)
theorem secondMomentAsymptoticBound_def (n₀ : ℕ) (βBar δBar p μ EΘ₂ EΘ₄ : ℝ) :
    secondMomentAsymptoticBound n₀ βBar δBar p μ EΘ₂ EΘ₄ =
      (μ * EΘ₄ * (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)) +
          μ ^ 2 * EΘ₂ * (2 * EΘ₂ * ((n₀ : ℝ) - 1) + 1)) /
        (2 * (n₀ : ℝ) * (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)) ^ 2) := by
  unfold secondMomentAsymptoticBound; rfl

/-- Algebraic identity (`SIS.tex:502–504`) equating $-(\frac{c_V}{a_V} + \frac{b_V m_V}{a_V})$
with `\label{eq:second_moment}` when $\bar{\lambda}_1 = p(n_0 - 1)$, $\delta = \bar{\delta}$,
$\beta = n_0^{-1} \bar{\beta}$, and $\mathbb{E}[\Theta^2] = \sigma^2 + m^2$. -/
theorem neg_div_add_div_eq_secondMomentAsymptoticBound [NeZero n₀]
    {βBar δBar p μ σSq m EΘ₂ EΘ₄ : ℝ} (hp : 0 ≤ p) (hEΘ₂ : EΘ₂ = σSq + m ^ 2) :
    let β : ℝ := scaledInfectionRate βBar n₀; let δ : ℝ := scaledRecoveryRate δBar n₀
    let lam₁ : ℝ := (expectedAdjacency_isHermitian n₀ p).maxEigenvalue
    let aV : ℝ := secondMomentCoeffA n₀ β δ lam₁ μ
    let bV : ℝ := secondMomentCoeffB n₀ μ EΘ₂; let cV : ℝ := secondMomentCoeffC n₀ μ EΘ₄
    let mV : ℝ := firstMomentEquilibrium n₀ β δ lam₁ μ σSq m;
    -(cV / aV + (bV * mV) / aV) = secondMomentAsymptoticBound n₀ βBar δBar p μ EΘ₂ EΘ₄ := by
  intro β δ lam₁ aV bV cV mV
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀_pos.ne'
  have hmV : mV = (μ * EΘ₂) / (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1)) := by
    dsimp only [mV, β, δ, lam₁]
    rw [firstMomentEquilibrium_eq_asymptoticBound hp βBar δBar μ σSq m,
      firstMomentAsymptoticBound_def, ← hEΘ₂]
  have haV : aV =
      -(2 * (μ + 2 * (n₀ : ℝ) * δBar - 2 * βBar * p * ((n₀ : ℝ) - 1))) / (n₀ : ℝ) := by
    dsimp only [aV, β, δ, lam₁]
    rw [secondMomentCoeffA_def, firstMomentRate_def, maxEigenvalue_expectedAdjacency hp,
      scaledRecoveryRate_apply]
    have hmul : 2 * (n₀ : ℝ) * scaledInfectionRate βBar n₀ * (p * ((n₀ : ℝ) - 1)) =
        2 * βBar * p * ((n₀ : ℝ) - 1) := by
      calc 2 * (n₀ : ℝ) * scaledInfectionRate βBar n₀ * (p * ((n₀ : ℝ) - 1))
          = 2 * ((n₀ : ℝ) * scaledInfectionRate βBar n₀) * (p * ((n₀ : ℝ) - 1)) := by ring
        _ = 2 * βBar * p * ((n₀ : ℝ) - 1) := by rw [mul_scaledInfectionRate hn₀_pos]; ring
    rw [hmul]; ring
  rw [hmV, haV]; dsimp only [bV, cV]
  rw [secondMomentCoeffB_def, secondMomentCoeffC_def, secondMomentAsymptoticBound_def]
  field_simp [hn']; ring

/-- Scalar comparison bound on an open interval for the coupled second-moment differential
inequality (`\label{eq:solution_ODE_SIS_second_moment}`, `SIS.tex:499–503`). -/
theorem scalar_second_moment_comparison_of_Ioo {u₁ u₂ u₂' : ℝ → ℝ}
    {aV bV cV dV mV t : ℝ} (ht : 0 ≤ t) (haV : aV < 0) (hbV : 0 ≤ bV)
    (hu₂_cont : ContinuousOn u₂ (Icc 0 t)) (hu₂'_cont : ContinuousOn u₂' (Icc 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt u₂ (u₂' τ) τ)
    (hODE₂ : ∀ τ ∈ Ioo 0 t, u₂' τ ≤ aV * u₂ τ + bV * u₁ τ + cV)
    (hODE₁ : ∀ τ ∈ Ioo 0 t, u₁ τ ≤ dV * Real.exp ((aV / 2) * τ) + mV) :
    u₂ t ≤ secondMomentTransientBound (u₂ 0) aV bV cV dV mV t := by
  let U : ℝ → ℝ := secondMomentTransientBound (u₂ 0) aV bV cV dV mV
  let U' : ℝ → ℝ := fun τ ↦ aV * U τ + bV * (dV * Real.exp ((aV / 2) * τ) + mV) + cV
  let w : ℝ → ℝ := fun τ ↦ u₂ τ - U τ; let w' : ℝ → ℝ := fun τ ↦ u₂' τ - U' τ
  have hU_deriv : ∀ τ : ℝ, HasDerivAt U (U' τ) τ := fun τ ↦
    hasDerivAt_secondMomentTransientBound (u₂ 0) haV.ne bV cV dV mV τ
  have hU_cont : ContinuousOn U (Icc 0 t) := fun τ _ ↦
    (hU_deriv τ).continuousAt.continuousWithinAt
  have hU'_cont : ContinuousOn U' (Icc 0 t) :=
    ((continuousOn_const.mul hU_cont).add (continuousOn_const.mul
      ((continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_id.const_mul (aV / 2))).continuousOn).add continuousOn_const))).add
      continuousOn_const
  have hw_cont : ContinuousOn w (Icc 0 t) := hu₂_cont.sub hU_cont
  have hint : IntervalIntegrable (fun τ ↦ (w' τ - aV * w τ) * Real.exp (-aV * τ)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht]
    exact ((hu₂'_cont.sub hU'_cont).sub (continuousOn_const.mul hw_cont)).mul
      (Real.continuous_exp.comp (continuous_id.const_mul (-aV))).continuousOn
  have hcomp := homogeneous_ode_comparison_of_Ioo ht hw_cont
    (fun τ hτ ↦ (hderiv τ hτ).sub (hU_deriv τ))
    (fun τ hτ ↦ by
      have h1 := hODE₂ τ hτ; have h2 := mul_le_mul_of_nonneg_left (hODE₁ τ hτ) hbV
      dsimp only [w', w, U']; linarith) hint
  have hw0 : w 0 = 0 := by dsimp only [w, U]; rw [secondMomentTransientBound_zero, sub_self]
  rw [hw0, zero_mul] at hcomp; exact sub_nonpos.mp hcomp

/-- Scalar comparison bound on a closed interval for the coupled second-moment differential
inequality (`\label{eq:solution_ODE_SIS_second_moment}`, `SIS.tex:499–503`). -/
theorem scalar_second_moment_comparison {u₁ u₂ u₂' : ℝ → ℝ}
    {aV bV cV dV mV t : ℝ} (ht : 0 ≤ t) (haV : aV < 0) (hbV : 0 ≤ bV)
    (hu₂_cont : ContinuousOn u₂ (Icc 0 t)) (hu₂'_cont : ContinuousOn u₂' (Icc 0 t))
    (hderiv : ∀ τ ∈ Icc 0 t, HasDerivAt u₂ (u₂' τ) τ)
    (hODE₂ : ∀ τ ∈ Icc 0 t, u₂' τ ≤ aV * u₂ τ + bV * u₁ τ + cV)
    (hODE₁ : ∀ τ ∈ Icc 0 t, u₁ τ ≤ dV * Real.exp ((aV / 2) * τ) + mV) :
    u₂ t ≤ secondMomentTransientBound (u₂ 0) aV bV cV dV mV t :=
  scalar_second_moment_comparison_of_Ioo ht haV hbV hu₂_cont hu₂'_cont
    (fun τ hτ ↦ hderiv τ (Ioo_subset_Icc_self hτ)) (fun τ hτ ↦ hODE₂ τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ ↦ hODE₁ τ (Ioo_subset_Icc_self hτ))

end SecondMomentRates

/-! ### Section VI: Second-Moment Dynkin Equation, Proposition 4, and Variance Bound -/

section SisReplacementSecondMoment

variable {n₀ : ℕ}

private lemma continuous_replacementJump_left' (m : Fin n₀ × ℝ) :
    Continuous (fun x : Fin n₀ → ℝ ↦ replacementJump x m) := by
  rw [show (fun x : Fin n₀ → ℝ ↦ replacementJump x m) = fun x ↦ replaceAgent x m.1 m.2 from
    funext fun x ↦ replacementJump_def x m]
  refine continuous_pi fun i ↦ ?_
  by_cases h : i = m.1
  · subst h; simp only [replaceAgent_self]; exact continuous_const
  · simp only [replaceAgent_of_ne _ _ h]; exact continuous_apply i

private lemma ae_replacementJump_mem_unitCube' {ρ_Θ : Measure ℝ}
    (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ unitCube n₀,
      ∀ᵐ m ∂replacementMarkMeasure n₀ ρ_Θ, replacementJump x m ∈ unitCube n₀ := by
  intro x hx; rw [replacementMarkMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hρΘ] with m hm
  rw [replacementJump_def, mem_unitCube]; exact replaceAgent_mem_Icc (mem_unitCube.mp hx) m.1 hm

private lemma continuousOn_sisFlow_time' {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hA : ∀ i j : Fin n₀, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∀ x ∈ unitCube n₀, ContinuousOn (fun s ↦ sisFlow A β δ s x) (Ici 0) := fun _ hx ↦
  (continuousOn_sisFlow hA hβ hδ).comp (continuous_id.prodMk continuous_const).continuousOn
    fun s _ ↦ ⟨Set.mem_univ s, hx⟩

private lemma hasDerivWithinAt_aggregateV_sisFlow' {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hA : ∀ i j : Fin n₀, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∀ x ∈ unitCube n₀, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ aggregateV (sisFlow A β δ u x))
        (sisDriftV A β δ (sisFlow A β δ s x)) (Ici 0) s := fun _ hx _ hs ↦
  hasDerivWithinAt_aggregateV_along_sis fun i ↦
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_sisFlow hA hβ hδ hx hs)) i

private lemma hasDerivWithinAt_sq_aggregateV_sisFlow {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    (hA : ∀ i j : Fin n₀, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∀ x ∈ unitCube n₀, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ (aggregateV (sisFlow A β δ u x)) ^ 2)
        (2 * aggregateV (sisFlow A β δ s x) * sisDriftV A β δ (sisFlow A β δ s x)) (Ici 0) s :=
  fun x hx s hs ↦
    (by simpa using hasDerivAt_pow 2 (aggregateV (sisFlow A β δ s x)) :
      HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * aggregateV (sisFlow A β δ s x)) _).comp_hasDerivWithinAt
      s (hasDerivWithinAt_aggregateV_sisFlow' hA hβ hδ x hx s hs)

private lemma norm_sq_aggregateV_le_one_of_mem_unitCube [NeZero n₀] :
    ∀ x ∈ unitCube n₀, ‖(aggregateV x) ^ 2‖ ≤ (1 : ℝ) := fun _ hx ↦ by
  have hmem := aggregateV_mem_Icc (NeZero.pos n₀) (mem_unitCube.mp hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hmem.1, hmem.2]

private lemma norm_two_mul_aggregateV_mul_sisDriftV_le [NeZero n₀]
    {A : Matrix (Fin n₀) (Fin n₀) ℝ} (hA : ∀ i j : Fin n₀, 0 ≤ A i j)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    ∀ x ∈ unitCube n₀, ‖2 * aggregateV x * sisDriftV A β δ x‖ ≤
      4 * (δ + β * ∑ i : Fin n₀, ∑ j : Fin n₀, A i j) := fun x hx ↦ by
  have hV := aggregateV_mem_Icc (NeZero.pos n₀) (mem_unitCube.mp hx)
  have hD := abs_sisDriftV_le_on_Icc hA hβ hδ (mem_unitCube.mp hx)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hV.1]
  calc 2 * aggregateV x * |sisDriftV A β δ x|
      ≤ 2 * 1 * (2 * (δ + β * ∑ i : Fin n₀, ∑ j : Fin n₀, A i j)) :=
        mul_le_mul (by linarith [hV.2]) hD (abs_nonneg _) (by norm_num)
    _ = 4 * (δ + β * ∑ i : Fin n₀, ∑ j : Fin n₀, A i j) := by ring

private lemma continuous_sq_aggregateV_drift (A : Matrix (Fin n₀) (Fin n₀) ℝ) (β δ : ℝ) :
    Continuous (fun x : Fin n₀ → ℝ ↦ 2 * aggregateV x * sisDriftV A β δ x) :=
  (continuous_const.mul (continuous_aggregateV n₀)).mul (continuous_sisDriftV A β δ)

private lemma continuous_jumpGen_sq_aggregateV [NeZero n₀]
    (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ] (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    Continuous (fun x : Fin n₀ → ℝ ↦
      ∫ m, ((aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2)
        ∂replacementMarkMeasure n₀ ρ_Θ) := by
  rw [show (fun x : Fin n₀ → ℝ ↦ ∫ m, ((aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2)
        ∂replacementMarkMeasure n₀ ρ_Θ) = _ from
      funext (integral_replacementMarkMeasure_sq_aggregateV_sub_eq ρ_Θ hρΘ)]
  have hsum4 : Continuous (fun x : Fin n₀ → ℝ ↦ ∑ j : Fin n₀, (x j) ^ 4) := by
    classical
    have h : ∀ s : Finset (Fin n₀), Continuous (fun x : Fin n₀ → ℝ ↦ ∑ j ∈ s, (x j) ^ 4) :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]; exact ((continuous_apply a).pow 4).add ih
    exact h Finset.univ
  exact (((continuous_const.mul ((continuous_aggregateV n₀).pow 2)).add continuous_const).add
    (continuous_const.mul hsum4)).add (continuous_const.mul (continuous_aggregateV n₀))

private lemma norm_jumpGen_sq_aggregateV_le_one [NeZero n₀]
    (ρ_Θ : Measure ℝ) [IsProbabilityMeasure ρ_Θ] (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ unitCube n₀,
      ‖∫ m, ((aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2)
          ∂replacementMarkMeasure n₀ ρ_Θ‖ ≤ (1 : ℝ) := by
  intro x hx
  have hV := aggregateV_mem_Icc (NeZero.pos n₀) (mem_unitCube.mp hx)
  have hbound : ∀ᵐ m ∂replacementMarkMeasure n₀ ρ_Θ,
      ‖(aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_replacementJump_mem_unitCube' hρΘ x hx] with m hm
    have hVp := aggregateV_mem_Icc (NeZero.pos n₀) (mem_unitCube.mp hm)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hV.1, hV.2, hVp.1, hVp.2]
  have : Nonempty (Fin n₀) := ⟨⟨0, NeZero.pos n₀⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n₀))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (replacementMarkMeasure n₀ ρ_Θ) := by
    rw [replacementMarkMeasure_def]; infer_instance
  have hmeas : Measurable
      (fun m : Fin n₀ × ℝ ↦ (aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2) :=
    (((continuous_aggregateV n₀).pow 2).measurable.comp
      (measurable_replacementJump.comp (measurable_const.prodMk measurable_id))).sub
      measurable_const
  calc ‖∫ m, ((aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2)
          ∂replacementMarkMeasure n₀ ρ_Θ‖
      ≤ ∫ m, ‖(aggregateV (replacementJump x m)) ^ 2 - (aggregateV x) ^ 2‖
          ∂replacementMarkMeasure n₀ ρ_Θ := norm_integral_le_integral_norm _
    _ ≤ ∫ _m, (1 : ℝ) ∂replacementMarkMeasure n₀ ρ_Θ :=
        integral_mono_ae (Integrable.of_bound hmeas.aestronglyMeasurable 1 hbound).norm
          (integrable_const 1) hbound
    _ = 1 := by simp

private lemma continuousOn_integral_sisReplacement_of_continuous [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {g : (Fin n₀ → ℝ) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x ∈ unitCube n₀, ‖g x‖ ≤ M) :
    ContinuousOn
      (fun t ↦ ∫ ω, g (sisReplacementTrajectory n₀ p βBar δBar t ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ) (Ici 0) := by
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ scaledInfectionRate βBar n₀ := by rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ scaledRecoveryRate δBar n₀ := by rw [scaledRecoveryRate_apply]; exact hδBar
  rw [show (fun t ↦ ∫ ω, g (sisReplacementTrajectory n₀ p βBar δBar t ω)
        ∂pureReplacementMeasure ρ₀ μ ρ_Θ) =
      fun t ↦ ∫ ω, g (poissonPDMPTrajectory (sisFlow (expectedAdjacency n₀ p)
        (scaledInfectionRate βBar n₀) (scaledRecoveryRate δBar n₀)) replacementJump t ω)
        ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) from
    funext fun t ↦ by simp only [sisReplacementTrajectory_def, pureReplacementMeasure_def]]
  exact continuousOn_integral_poissonPDMPTrajectory_of_continuousOn ρ₀ hμ
    (replacementMarkMeasure n₀ ρ_Θ) (measurableSet_unitCube n₀) (measurable_sisFlow _ _ _)
    measurable_replacementJump hρ₀ (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s)
    (ae_replacementJump_mem_unitCube' hρΘ) (continuousOn_sisFlow_time' hA hβ hδ)
    hg.measurable hM hg.continuousOn

/-- **Almost-sure pathwise Itô decomposition of $V(x(t))^2$ on `sisReplacementTrajectory`**
(`SIS.tex:418–424, 473–476`). -/
theorem ae_sisReplacement_sq_aggregateV_decomp [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) (μ : ℝ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1) :
    let A := expectedAdjacency n₀ p; let β := scaledInfectionRate βBar n₀
    let δ := scaledRecoveryRate δBar n₀; let Φ := sisFlow A β δ
    let X := sisReplacementTrajectory n₀ p βBar δBar
    ∀ᵐ ω ∂pureReplacementMeasure ρ₀ μ ρ_Θ, ∀ t : ℝ, 0 ≤ t →
      (aggregateV (X t ω)) ^ 2 - (aggregateV (X 0 ω)) ^ 2 =
        (∫ s in (0 : ℝ)..t, 2 * aggregateV (X s ω) * sisDriftV A β δ (X s ω)) +
          ∑ k ∈ Finset.range (poissonPDMPCount ω t),
            ((aggregateV (poissonPDMPPostJump Φ replacementJump ω (k + 1))) ^ 2 -
              (aggregateV (Φ ((ω.2 k).1 : ℝ)
                (poissonPDMPPostJump Φ replacementJump ω k))) ^ 2) := by
  intro A β δ Φ X
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ β := by dsimp only [β]; rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have hint : ∀ x ∈ unitCube n₀, ∀ τ : ℝ, 0 ≤ τ →
      IntervalIntegrable (fun u ↦ 2 * aggregateV (Φ u x) * sisDriftV A β δ (Φ u x))
        volume 0 τ := fun x hx τ hτ ↦
    ((continuous_sq_aggregateV_drift A β δ).comp_continuousOn
      ((continuousOn_sisFlow_time' hA hβ hδ x hx).mono
        Icc_subset_Ici_self)).intervalIntegrable_of_Icc hτ
  rw [pureReplacementMeasure_def]
  filter_upwards [ae_strictMono_and_tendsto_poissonPDMPJumpTime ρ₀ μ
      (replacementMarkMeasure n₀ ρ_Θ),
    ae_poissonPDMPPostJump_mem ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) (measurableSet_unitCube n₀)
      (measurable_sisFlow A β δ) measurable_replacementJump hρ₀
      (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s)
      (ae_replacementJump_mem_unitCube' hρΘ)] with ω ⟨hmono, htend⟩ hY t ht
  dsimp only [X]; simp_rw [sisReplacementTrajectory_def]
  exact ito_lemma_pdmp_pathwise (φ := fun v : ℝ ↦ v ^ 2) (φ' := fun v : ℝ ↦ 2 * v)
    (V := aggregateV) (fV := sisDriftV A β δ) hmono htend
    (fun x hx ↦ sisFlow_zero hA hβ hδ hx) hY (fun v ↦ by simpa using hasDerivAt_pow 2 v)
    (hasDerivWithinAt_aggregateV_sisFlow' hA hβ hδ) hint ht

/-- **Exact second-moment Dynkin differential equation** on $[0, \infty)$ for the coupled
replacement-approximated SIS PDMP (`SIS.tex:478–485`). -/
theorem hasDerivWithinAt_integral_sq_aggregateV_sisReplacement [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let A := expectedAdjacency n₀ p; let β := scaledInfectionRate βBar n₀
    let δ := scaledRecoveryRate δBar n₀; let P := pureReplacementMeasure ρ₀ μ ρ_Θ
    let X := sisReplacementTrajectory n₀ p βBar δBar
    HasDerivWithinAt (fun s ↦ ∫ ω, (aggregateV (X s ω)) ^ 2 ∂P)
      ((∫ ω, (2 * aggregateV (X t ω) * sisDriftV A β δ (X t ω)) ∂P) +
        μ * ∫ ω, (∫ m, ((aggregateV (replacementJump (X t ω) m)) ^ 2 -
            (aggregateV (X t ω)) ^ 2) ∂replacementMarkMeasure n₀ ρ_Θ) ∂P) (Ici 0) t := by
  intro A β δ P X
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ β := by dsimp only [β]; rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have hψ := ae_replacementJump_mem_unitCube' (n₀ := n₀) hρΘ
  have hψ_cont : ∀ᵐ m ∂replacementMarkMeasure n₀ ρ_Θ,
      ContinuousOn (fun x ↦ replacementJump x m) (unitCube n₀) :=
    ae_of_all _ fun m ↦ (continuous_replacementJump_left' m).continuousOn
  have hf₂_cont : Continuous (fun x : Fin n₀ → ℝ ↦ (aggregateV x) ^ 2) :=
    (continuous_aggregateV n₀).pow 2
  have hdynkin := hasDerivWithinAt_integral_poissonPDMPTrajectory ρ₀ hμ
    (replacementMarkMeasure n₀ ρ_Θ) (measurableSet_unitCube n₀)
    (measurable_sisFlow A β δ) measurable_replacementJump hρ₀
    (fun x hx s _ ↦ sisFlow_mem_unitCube hA hβ hδ hx s) hψ
    (fun x hx ↦ sisFlow_zero hA hβ hδ hx) (continuousOn_sisFlow_time' hA hβ hδ) hψ_cont
    (f := fun x ↦ (aggregateV x) ^ 2) (Df := fun x ↦ 2 * aggregateV x * sisDriftV A β δ x)
    hf₂_cont.measurable (continuous_sq_aggregateV_drift A β δ).measurable
    norm_sq_aggregateV_le_one_of_mem_unitCube (norm_two_mul_aggregateV_mul_sisDriftV_le hA hβ hδ)
    hf₂_cont.continuousOn (continuous_sq_aggregateV_drift A β δ).continuousOn
    (hasDerivWithinAt_sq_aggregateV_sisFlow hA hβ hδ) ht
  rw [show (fun s ↦ ∫ ω, (aggregateV (X s ω)) ^ 2 ∂P) =
      fun s ↦ ∫ ω, (aggregateV (poissonPDMPTrajectory (sisFlow A β δ) replacementJump s ω)) ^ 2
        ∂poissonPDMPMeasure ρ₀ μ (replacementMarkMeasure n₀ ρ_Θ) from
    funext fun s ↦ by
      simp only [X, P, A, β, δ, sisReplacementTrajectory_def, pureReplacementMeasure_def]]
  simpa only [X, P, A, β, δ, sisReplacementTrajectory_def, pureReplacementMeasure_def] using hdynkin

/-- **Exact second-moment Dynkin differential equation** on $(0, \infty)$ for the coupled
replacement-approximated SIS PDMP (`SIS.tex:478–485`). -/
theorem hasDerivAt_integral_sq_aggregateV_sisReplacement [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 < μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    let A := expectedAdjacency n₀ p; let β := scaledInfectionRate βBar n₀
    let δ := scaledRecoveryRate δBar n₀; let P := pureReplacementMeasure ρ₀ μ ρ_Θ
    let X := sisReplacementTrajectory n₀ p βBar δBar
    HasDerivAt (fun s ↦ ∫ ω, (aggregateV (X s ω)) ^ 2 ∂P)
      ((∫ ω, (2 * aggregateV (X t ω) * sisDriftV A β δ (X t ω)) ∂P) +
        μ * ∫ ω, (∫ m, ((aggregateV (replacementJump (X t ω) m)) ^ 2 -
            (aggregateV (X t ω)) ^ 2) ∂replacementMarkMeasure n₀ ρ_Θ) ∂P) t :=
  (hasDerivWithinAt_integral_sq_aggregateV_sisReplacement ρ₀ hμ ρ_Θ hp hβBar hδBar hρ₀ hρΘ
    ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Expected second-moment differential inequality along `sisReplacementTrajectory`**
(`\label{eq:ODE_second moment}`, `SIS.tex:478–486`). -/
theorem expected_sisReplacement_secondMoment_deriv_le [NeZero n₀]
    (ρ₀ : Measure (Fin n₀ → ℝ)) {μ : ℝ} (hμ : 0 ≤ μ) (ρ_Θ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ_Θ]
    {p βBar δBar : ℝ} (hp : 0 ≤ p) (hβBar : 0 ≤ βBar) (hδBar : 0 ≤ δBar)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let A := expectedAdjacency n₀ p; let β := scaledInfectionRate βBar n₀
    let δ := scaledRecoveryRate δBar n₀
    let lam₁ := (expectedAdjacency_isHermitian n₀ p).maxEigenvalue
    let EΘ₂ : ℝ := ∫ θ, θ ^ 2 ∂ρ_Θ; let EΘ₄ : ℝ := ∫ θ, θ ^ 4 ∂ρ_Θ
    let P := pureReplacementMeasure ρ₀ μ ρ_Θ; let X := sisReplacementTrajectory n₀ p βBar δBar
    (∫ ω, (2 * aggregateV (X t ω) * sisDriftV A β δ (X t ω)) ∂P) +
        μ * ∫ ω, (∫ m, ((aggregateV (replacementJump (X t ω) m)) ^ 2 -
            (aggregateV (X t ω)) ^ 2) ∂replacementMarkMeasure n₀ ρ_Θ) ∂P ≤
      secondMomentCoeffA n₀ β δ lam₁ μ * (∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) +
        secondMomentCoeffB n₀ μ EΘ₂ * (∫ ω, aggregateV (X t ω) ∂P) +
        secondMomentCoeffC n₀ μ EΘ₄ := by
  intro A β δ lam₁ EΘ₂ EΘ₄ P X
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  have hn' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀_pos.ne'
  have hA := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ β := by dsimp only [β]; rw [scaledInfectionRate_def]; positivity
  have hδ : 0 ≤ δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have hae : ∀ᵐ ω ∂P, X t ω ∈ unitCube n₀ :=
    (ae_sisReplacementTrajectory_mem_unitCube ρ₀ μ ρ_Θ hp hβBar hδBar hρ₀ hρΘ).mono
      fun ω hω ↦ hω t ht
  have hX_meas := measurable_sisReplacementTrajectory n₀ p βBar δBar t
  have hV_int : Integrable (fun ω ↦ aggregateV (X t ω)) P :=
    Integrable.of_bound ((continuous_aggregateV n₀).measurable.comp hX_meas).aestronglyMeasurable 1
      (hae.mono fun ω hω ↦ by
        have hmem := aggregateV_mem_Icc hn₀_pos (mem_unitCube.mp hω)
        rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2)
  have hVsq_int : Integrable (fun ω ↦ (aggregateV (X t ω)) ^ 2) P :=
    Integrable.of_bound
      (((continuous_aggregateV n₀).pow 2).measurable.comp hX_meas).aestronglyMeasurable 1
      (hae.mono fun ω hω ↦ norm_sq_aggregateV_le_one_of_mem_unitCube _ hω)
  have hD2_int : Integrable (fun ω ↦ 2 * aggregateV (X t ω) * sisDriftV A β δ (X t ω)) P :=
    Integrable.of_bound
      ((continuous_sq_aggregateV_drift A β δ).measurable.comp hX_meas).aestronglyMeasurable
      (4 * (δ + β * ∑ i : Fin n₀, ∑ j : Fin n₀, A i j))
      (hae.mono fun ω hω ↦ norm_two_mul_aggregateV_mul_sisDriftV_le hA hβ hδ _ hω)
  have hJ2_int : Integrable (fun ω ↦ ∫ m, ((aggregateV (replacementJump (X t ω) m)) ^ 2 -
      (aggregateV (X t ω)) ^ 2) ∂replacementMarkMeasure n₀ ρ_Θ) P :=
    Integrable.of_bound
      ((continuous_jumpGen_sq_aggregateV ρ_Θ hρΘ).measurable.comp hX_meas).aestronglyMeasurable 1
      (hae.mono fun ω hω ↦ norm_jumpGen_sq_aggregateV_le_one ρ_Θ hρΘ _ hω)
  have hdrift_le :
      (∫ ω, (2 * aggregateV (X t ω) * sisDriftV A β δ (X t ω)) ∂P) ≤
        4 * (β * lam₁ - δ) * (∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hD2_int (hVsq_int.const_mul _) (hae.mono fun ω hω ↦
      two_mul_aggregateV_mul_sisDriftV_le (expectedAdjacency_isHermitian n₀ p) hA hβ δ
        (mem_unitCube.mp hω))
  have hjump_le :
      (∫ ω, (∫ m, ((aggregateV (replacementJump (X t ω) m)) ^ 2 -
            (aggregateV (X t ω)) ^ 2) ∂replacementMarkMeasure n₀ ρ_Θ) ∂P) ≤
        -(2 / (n₀ : ℝ)) * (∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) + EΘ₄ / (n₀ : ℝ) ^ 2 +
          ((2 * EΘ₂ * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) * (∫ ω, aggregateV (X t ω) ∂P) := by
    let r1 := fun ω ↦ -(2 / (n₀ : ℝ)) * (aggregateV (X t ω)) ^ 2 + EΘ₄ / (n₀ : ℝ) ^ 2
    let r2 := fun ω ↦ ((2 * EΘ₂ * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) * aggregateV (X t ω)
    have hr1_int : Integrable r1 P := (hVsq_int.const_mul _).add (integrable_const _)
    have hr2_int : Integrable r2 P := hV_int.const_mul _
    have hmono :
        (∫ ω, (∫ m, ((aggregateV (replacementJump (X t ω) m)) ^ 2 -
              (aggregateV (X t ω)) ^ 2) ∂replacementMarkMeasure n₀ ρ_Θ) ∂P) ≤
          ∫ ω, (r1 ω + r2 ω) ∂P :=
      integral_mono_ae hJ2_int (hr1_int.add hr2_int)
        (hae.mono fun ω hω ↦ integral_replacementMarkMeasure_sq_aggregateV_sub_le ρ_Θ hρΘ hω)
    rw [integral_add hr1_int hr2_int] at hmono
    dsimp only [r1, r2] at hmono
    rwa [integral_add (hVsq_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  have hμ_jump := mul_le_mul_of_nonneg_left hjump_le hμ
  have hrew :
      4 * (β * lam₁ - δ) * (∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) +
          μ * (-(2 / (n₀ : ℝ)) * (∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) + EΘ₄ / (n₀ : ℝ) ^ 2 +
            ((2 * EΘ₂ * ((n₀ : ℝ) - 1) + 1) / (n₀ : ℝ) ^ 2) * (∫ ω, aggregateV (X t ω) ∂P)) =
        secondMomentCoeffA n₀ β δ lam₁ μ * (∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) +
          secondMomentCoeffB n₀ μ EΘ₂ * (∫ ω, aggregateV (X t ω) ∂P) +
          secondMomentCoeffC n₀ μ EΘ₄ := by
    rw [secondMomentCoeffA_def, secondMomentCoeffB_def, secondMomentCoeffC_def, firstMomentRate_def]
    field_simp [hn']; ring
  linarith

/-- **Transient Second-Moment Upper Bound** (`\label{eq:solution_ODE_SIS_second_moment}`,
`SIS.tex:499–503`): directly on `sisReplacementTrajectory` under `pureReplacementMeasure ρ₀ μ ρ_Θ`,
under $\bar{\lambda}_1 \frac{\beta}{\delta} < 1$ and $\mu > 0$, for every $t \ge 0$. -/
theorem expectation_sq_aggregateV_le_transient [NeZero n₀]
    {ρ₀ : Measure (Fin n₀ → ℝ)} [IsProbabilityMeasure ρ₀]
    {ρ_Θ : Measure ℝ} [IsProbabilityMeasure ρ_Θ]
    {βBar δBar p μ : ℝ} (hβBar : 0 ≤ βBar) (hδBar : 0 < δBar) (hp : 0 ≤ p) (hμ : 0 < μ)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    (hstab : (expectedAdjacency_isHermitian n₀ p).maxEigenvalue *
        (scaledInfectionRate βBar n₀ / scaledRecoveryRate δBar n₀) < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let P := pureReplacementMeasure ρ₀ μ ρ_Θ; let X := sisReplacementTrajectory n₀ p βBar δBar
    let β := scaledInfectionRate βBar n₀; let δ := scaledRecoveryRate δBar n₀
    let lam₁ := (expectedAdjacency_isHermitian n₀ p).maxEigenvalue
    let EV₀ : ℝ := ∫ x₀, aggregateV x₀ ∂ρ₀; let EV₀Sq : ℝ := ∫ x₀, (aggregateV x₀) ^ 2 ∂ρ₀
    let m : ℝ := ∫ θ, θ ∂ρ_Θ; let σSq : ℝ := variance id ρ_Θ
    let EΘ₂ : ℝ := ∫ θ, θ ^ 2 ∂ρ_Θ; let EΘ₄ : ℝ := ∫ θ, θ ^ 4 ∂ρ_Θ
    let aV : ℝ := secondMomentCoeffA n₀ β δ lam₁ μ
    let bV : ℝ := secondMomentCoeffB n₀ μ EΘ₂
    let cV : ℝ := secondMomentCoeffC n₀ μ EΘ₄
    let mV : ℝ := firstMomentEquilibrium n₀ β δ lam₁ μ σSq m; let dV : ℝ := EV₀ - mV
    (∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) ≤
      secondMomentTransientBound EV₀Sq aV bV cV dV mV t := by
  intro P X β δ lam₁ EV₀ EV₀Sq m σSq EΘ₂ EΘ₄ aV bV cV mV dV
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  have hA_nonneg := expectedAdjacency_nonneg n₀ hp
  have hβ : 0 ≤ β := by dsimp only [β]; rw [scaledInfectionRate_def]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have hstab' : β * lam₁ - δ < 0 :=
    (stability_condition_iff (expectedAdjacency_isHermitian n₀ p) hδ).mp hstab
  have haV : aV < 0 := secondMomentCoeffA_neg hn₀_pos hstab' hμ
  have hbV : 0 ≤ bV := secondMomentCoeffB_nonneg hn₀_pos hμ.le (integral_nonneg fun θ ↦ sq_nonneg θ)
  let A := expectedAdjacency n₀ p
  let u₁ : ℝ → ℝ := fun s ↦ ∫ ω, aggregateV (X s ω) ∂P
  let u₂ : ℝ → ℝ := fun s ↦ ∫ ω, (aggregateV (X s ω)) ^ 2 ∂P
  let u₂' : ℝ → ℝ := fun s ↦
    (∫ ω, (2 * aggregateV (X s ω) * sisDriftV A β δ (X s ω)) ∂P) +
      μ * ∫ ω, (∫ mk, ((aggregateV (replacementJump (X s ω) mk)) ^ 2 -
          (aggregateV (X s ω)) ^ 2) ∂replacementMarkMeasure n₀ ρ_Θ) ∂P
  have hu₂_cont_Ici : ContinuousOn u₂ (Ici 0) := fun τ hτ ↦
    (hasDerivWithinAt_integral_sq_aggregateV_sisReplacement ρ₀ hμ ρ_Θ hp hβBar hδBar.le hρ₀ hρΘ
      hτ).continuousWithinAt
  have hD2_cont := continuousOn_integral_sisReplacement_of_continuous ρ₀ hμ ρ_Θ hp hβBar hδBar.le
    hρ₀ hρΘ (continuous_sq_aggregateV_drift A β δ)
    (norm_two_mul_aggregateV_mul_sisDriftV_le hA_nonneg hβ hδ.le)
  have hJ2_cont := continuousOn_integral_sisReplacement_of_continuous ρ₀ hμ ρ_Θ hp hβBar hδBar.le
    hρ₀ hρΘ (continuous_jumpGen_sq_aggregateV ρ_Θ hρΘ)
    (norm_jumpGen_sq_aggregateV_le_one ρ_Θ hρΘ)
  have hu₂'_cont : ContinuousOn u₂' (Icc 0 t) :=
    (hD2_cont.mono Icc_subset_Ici_self).add
      (continuousOn_const.mul (hJ2_cont.mono Icc_subset_Ici_self))
  have hcomp := scalar_second_moment_comparison_of_Ioo ht haV hbV
    (hu₂_cont_Ici.mono Icc_subset_Ici_self) hu₂'_cont
    (fun τ hτ ↦ hasDerivAt_integral_sq_aggregateV_sisReplacement ρ₀ hμ ρ_Θ hp hβBar hδBar.le
      hρ₀ hρΘ hτ.1)
    (fun τ hτ ↦ expected_sisReplacement_secondMoment_deriv_le ρ₀ hμ.le ρ_Θ hp hβBar hδBar.le
      hρ₀ hρΘ hτ.1.le)
    (fun τ hτ ↦ by
      have h1 := expectation_aggregateV_le_transient hβBar hδBar hp hμ hρ₀ hρΘ hstab hτ.1.le
      dsimp only at h1; rw [firstMomentTransientBound_def] at h1
      have haV_half : aV / 2 = firstMomentRate n₀ β δ lam₁ μ := by
        dsimp only [aV]; rw [secondMomentCoeffA_def]; ring
      rwa [haV_half])
  have hu₂0 : u₂ 0 = EV₀Sq :=
    integral_sisReplacementTrajectory_zero ρ₀ μ ρ_Θ hp hβBar hδBar.le hρ₀
      ((continuous_aggregateV n₀).pow 2).measurable
  rwa [hu₂0] at hcomp

/-- **Proposition 4 (Second moment)** (`\label{prop:second_moment}`, `\label{eq:second_moment}`,
`SIS.tex:461–505`): directly on `sisReplacementTrajectory` under
`pureReplacementMeasure ρ₀ μ ρ_Θ`,
$$\limsup_{t \to \infty} \mathbb{E}[V^2(x(t))] \le
  \frac{\mu \mathbb{E}[\Theta^4] (\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1)) +
    \mu^2 \mathbb{E}[\Theta^2] (2 \mathbb{E}[\Theta^2] (n_0 - 1) + 1)}{2 n_0
    (\mu + 2 n_0 \bar{\delta} - 2 \bar{\beta} p (n_0 - 1))^2}.$$ -/
theorem prop_second_moment [NeZero n₀]
    {ρ₀ : Measure (Fin n₀ → ℝ)} [IsProbabilityMeasure ρ₀]
    {ρ_Θ : Measure ℝ} [IsProbabilityMeasure ρ_Θ]
    {βBar δBar p μ : ℝ} (hβBar : 0 ≤ βBar) (hδBar : 0 < δBar) (hp : 0 ≤ p) (hμ : 0 < μ)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    (hstab : (expectedAdjacency_isHermitian n₀ p).maxEigenvalue *
        (scaledInfectionRate βBar n₀ / scaledRecoveryRate δBar n₀) < 1) :
    let P := pureReplacementMeasure ρ₀ μ ρ_Θ; let X := sisReplacementTrajectory n₀ p βBar δBar
    let EΘ₂ : ℝ := ∫ θ, θ ^ 2 ∂ρ_Θ; let EΘ₄ : ℝ := ∫ θ, θ ^ 4 ∂ρ_Θ
    atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ ∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ ∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) ∧
      limsup (fun t ↦ ∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) atTop ≤
        secondMomentAsymptoticBound n₀ βBar δBar p μ EΘ₂ EΘ₄ := by
  intro P X EΘ₂ EΘ₄
  have hn₀_pos : 0 < n₀ := NeZero.pos n₀
  let β : ℝ := scaledInfectionRate βBar n₀; let δ : ℝ := scaledRecoveryRate δBar n₀
  let lam₁ : ℝ := (expectedAdjacency_isHermitian n₀ p).maxEigenvalue
  let m : ℝ := ∫ θ, θ ∂ρ_Θ; let σSq : ℝ := variance id ρ_Θ
  let EV₀ : ℝ := ∫ x₀, aggregateV x₀ ∂ρ₀; let EV₀Sq : ℝ := ∫ x₀, (aggregateV x₀) ^ 2 ∂ρ₀
  let aV : ℝ := secondMomentCoeffA n₀ β δ lam₁ μ
  let bV : ℝ := secondMomentCoeffB n₀ μ EΘ₂; let cV : ℝ := secondMomentCoeffC n₀ μ EΘ₄
  let mV : ℝ := firstMomentEquilibrium n₀ β δ lam₁ μ σSq m; let dV : ℝ := EV₀ - mV
  have hδ : 0 < δ := by dsimp only [δ]; rw [scaledRecoveryRate_apply]; exact hδBar
  have haV : aV < 0 := secondMomentCoeffA_neg hn₀_pos
    ((stability_condition_iff (expectedAdjacency_isHermitian n₀ p) hδ).mp hstab) hμ
  have hΘ_lp : MemLp (id : ℝ → ℝ) 2 ρ_Θ :=
    MemLp.of_bound measurable_id.aestronglyMeasurable 1 (by
      filter_upwards [hρΘ] with θ hθ
      rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hθ.1]; exact hθ.2)
  have hEΘ₂_eq : EΘ₂ = σSq + m ^ 2 := by
    have hvar : σSq = EΘ₂ - m ^ 2 := by
      dsimp only [σSq, EΘ₂, m]; simpa [Pi.pow_apply] using variance_eq_sub hΘ_lp
    linarith
  have hconst_eq := neg_div_add_div_eq_secondMomentAsymptoticBound (n₀ := n₀) (βBar := βBar)
    (δBar := δBar) (μ := μ) (EΘ₄ := EΘ₄) hp hEΘ₂_eq
  dsimp only [β, δ, lam₁, aV, bV, cV, mV] at hconst_eq
  have hv_tendsto :
      Tendsto (secondMomentTransientBound EV₀Sq aV bV cV dV mV) atTop
        (𝓝 (secondMomentAsymptoticBound n₀ βBar δBar p μ EΘ₂ EΘ₄)) := by
    rw [← hconst_eq, show secondMomentTransientBound EV₀Sq aV bV cV dV mV = _ from
      funext (secondMomentTransientBound_def EV₀Sq aV bV cV dV mV)]
    have hexp1 : Tendsto (fun t ↦ Real.exp (aV * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg haV tendsto_id)
    have hexp2 : Tendsto (fun t ↦ Real.exp ((aV / 2) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    convert ((hexp1.const_mul (EV₀Sq + cV / aV + (2 * bV * dV) / aV + (bV * mV) / aV)).sub
      (hexp2.const_mul ((2 * bV * dV) / aV))).sub_const (cV / aV + (bV * mV) / aV) using 2
    ring
  exact limsup_le_of_nonneg_of_le_tendsto
    (fun t _ ↦ integral_nonneg fun ω ↦ sq_nonneg (aggregateV (X t ω)))
    (fun t ht ↦ expectation_sq_aggregateV_le_transient hβBar hδBar hp hμ hρ₀ hρΘ hstab ht)
    hv_tendsto

/-- General asymptotic variance comparison helper (`SIS.tex:510–515`): whenever
$V(x(t)) \in L^2(P)$ and $t \mapsto \mathbb{E}[V^2(x(t))]$ is bounded above as $t \to \infty$,
$\limsup_{t \to \infty} \mathrm{Var}(V(x(t))) \le \limsup_{t \to \infty} \mathbb{E}[V^2(x(t))]$. -/
theorem limsup_variance_aggregateV_le_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : ℝ → Ω → Fin n₀ → ℝ}
    (hV_memLp : ∀ t ≥ 0, MemLp (fun ω ↦ aggregateV (x t ω)) 2 P)
    (h_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ ∫ ω, (aggregateV (x t ω)) ^ 2 ∂P)) :
    atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ variance (fun ω ↦ aggregateV (x t ω)) P) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ variance (fun ω ↦ aggregateV (x t ω)) P) ∧
      limsup (fun t ↦ variance (fun ω ↦ aggregateV (x t ω)) P) atTop ≤
        limsup (fun t ↦ ∫ ω, (aggregateV (x t ω)) ^ 2 ∂P) atTop := by
  have hvar_le : ∀ t ≥ 0,
      variance (fun ω ↦ aggregateV (x t ω)) P ≤ ∫ ω, (aggregateV (x t ω)) ^ 2 ∂P := fun t ht ↦ by
    have hsub := variance_eq_sub (hV_memLp t ht)
    simp only [Pi.pow_apply] at hsub
    linarith [sq_nonneg (∫ ω, aggregateV (x t ω) ∂P)]
  have hvar_ge : atTop.IsBoundedUnder (· ≥ ·)
      (fun t ↦ variance (fun ω ↦ aggregateV (x t ω)) P) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun t ↦ variance_nonneg _ P)⟩
  have hvar_cobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun t ↦ variance (fun ω ↦ aggregateV (x t ω)) P) := hvar_ge.isCoboundedUnder_le
  have ⟨B, hB⟩ := h_bdd
  have hvar_bdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun t ↦ variance (fun ω ↦ aggregateV (x t ω)) P) := by
    refine ⟨B, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_map.mp hB] with t ht hBt
    exact (hvar_le t ht).trans hBt
  have hev : ∀ᶠ t in atTop,
      variance (fun ω ↦ aggregateV (x t ω)) P ≤ ∫ ω, (aggregateV (x t ω)) ^ 2 ∂P := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hvar_le t ht
  exact ⟨hvar_bdd, hvar_cobdd, limsup_le_limsup hev hvar_cobdd h_bdd⟩

/-- **Asymptotic Variance Upper Bound on `sisReplacementTrajectory`** (`SIS.tex:510–515`):
under the hypotheses of Proposition 4, the variance of $V(x(t))$ along `sisReplacementTrajectory`
satisfies both $\limsup_{t \to \infty} \mathrm{Var}(V(x(t))) \le \limsup_{t \to \infty}
\mathbb{E}[V^2(x(t))]$ and the explicit asymptotic bound of `\label{eq:second_moment}`. -/
theorem limsup_variance_aggregateV_le [NeZero n₀]
    {ρ₀ : Measure (Fin n₀ → ℝ)} [IsProbabilityMeasure ρ₀]
    {ρ_Θ : Measure ℝ} [IsProbabilityMeasure ρ_Θ]
    {βBar δBar p μ : ℝ} (hβBar : 0 ≤ βBar) (hδBar : 0 < δBar) (hp : 0 ≤ p) (hμ : 0 < μ)
    (hρ₀ : ∀ᵐ x₀ ∂ρ₀, x₀ ∈ unitCube n₀) (hρΘ : ∀ᵐ θ ∂ρ_Θ, θ ∈ Icc (0 : ℝ) 1)
    (hstab : (expectedAdjacency_isHermitian n₀ p).maxEigenvalue *
        (scaledInfectionRate βBar n₀ / scaledRecoveryRate δBar n₀) < 1) :
    let P := pureReplacementMeasure ρ₀ μ ρ_Θ; let X := sisReplacementTrajectory n₀ p βBar δBar
    let EΘ₂ : ℝ := ∫ θ, θ ^ 2 ∂ρ_Θ; let EΘ₄ : ℝ := ∫ θ, θ ^ 4 ∂ρ_Θ
    atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ variance (fun ω ↦ aggregateV (X t ω)) P) ∧
      atTop.IsCoboundedUnder (· ≤ ·) (fun t ↦ variance (fun ω ↦ aggregateV (X t ω)) P) ∧
      limsup (fun t ↦ variance (fun ω ↦ aggregateV (X t ω)) P) atTop ≤
        limsup (fun t ↦ ∫ ω, (aggregateV (X t ω)) ^ 2 ∂P) atTop ∧
      limsup (fun t ↦ variance (fun ω ↦ aggregateV (X t ω)) P) atTop ≤
        secondMomentAsymptoticBound n₀ βBar δBar p μ EΘ₂ EΘ₄ := by
  intro P X EΘ₂ EΘ₄
  have hprop4 := prop_second_moment hβBar hδBar hp hμ hρ₀ hρΘ hstab
  dsimp only at hprop4
  have hV_memLp : ∀ t ≥ 0, MemLp (fun ω ↦ aggregateV (X t ω)) 2 P := fun t ht ↦ by
    refine MemLp.of_bound
      ((continuous_aggregateV n₀).measurable.comp
        (measurable_sisReplacementTrajectory n₀ p βBar δBar t)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_sisReplacementTrajectory_mem_unitCube ρ₀ μ ρ_Θ hp hβBar hδBar.le hρ₀ hρΘ]
      with ω hω
    have hmem := aggregateV_mem_Icc (NeZero.pos n₀) (mem_unitCube.mp (hω t ht))
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
  have hvar := limsup_variance_aggregateV_le_of_bounded hV_memLp hprop4.1
  exact ⟨hvar.1, hvar.2.1, hvar.2.2, hvar.2.2.trans hprop4.2.2⟩

end SisReplacementSecondMoment

end Papers.arxiv_2403_16727
