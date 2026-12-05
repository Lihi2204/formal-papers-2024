module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Rincón-Zapatero, "What does a
   dynamic oligopoly maximize? The continuous time Markov case", arXiv:2407.20810 (v1),
   https://arxiv.org/abs/2407.20810. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2407_20810.SymmetricOligopoly
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Applications: Oligopoly Pricing and Multiplicative Externalities

This module formalizes Section 6 (Applications) of Juan Pablo Rincón-Zapatero, *"What does a
dynamic oligopoly maximize? The continuous time Markov case"* (`arXiv:2407.20810v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_20810.totalExtraction`, `Papers.arxiv_2407_20810.oligopolyPricingProfit`,
  `Papers.arxiv_2407_20810.ownRiskIndex_oligopolyPricingProfit`,
  `Papers.arxiv_2407_20810.externalityIndex_oligopolyPricingProfit`: industry total extraction
  $Q = \sum_{j=1}^N u^j$, player profit $L^i(u^i, u_{-i}) = u^i p(Q) - c(u^i)$, symmetry in
  competitors' extraction rates, first and second partial derivatives, and $E_i$, $E_{-i}$.
* `Papers.arxiv_2407_20810.isoelasticDemand`,
  `Papers.arxiv_2407_20810.symmetricOwnRiskIndex_isoelasticDemand`,
  `Papers.arxiv_2407_20810.symmetricExternalityIndex_isoelasticDemand`,
  `Papers.arxiv_2407_20810.isoelasticMonopolyPayoff`,
  `Papers.arxiv_2407_20810.isoelasticMonopolyPayoff_eq_mul_inverseDemand`: isoelastic demand
  $p(Q) = A Q^{-q}$, symmetric indices $e_1(u) = \frac{1}{q} u$ and
  $e_{-1}(u) = -\frac{N}{2N - q - 1 + (N-1)(N-q-1)} u = -\frac{1}{N-q} u$, monopoly dynamics
  $f(u) = k_2 u$, closed-form payoff
  $\ell(u) = C k_2 \left(1 + \frac{q\rho/r}{1 - q\rho/r}\right) u^{1 - q\rho/r}$, and profit
  factorization $\ell(u) = u \cdot p_{\mathrm{mon}}(u)$.
* `Papers.arxiv_2407_20810.multiplicativeUtility`,
  `Papers.arxiv_2407_20810.ownRiskIndex_multiplicativeUtility`,
  `Papers.arxiv_2407_20810.externalityIndex_multiplicativeUtility`,
  `Papers.arxiv_2407_20810.symmetricOwnRiskIndex_multiplicativeUtility`,
  `Papers.arxiv_2407_20810.symmetricExternalityIndex_multiplicativeUtility`: multiplicative
  preferences $L^i(u) = m_i(u^i)\prod_{l \ne i} k(u^l)$, partial derivatives, and general and
  symmetric risk and externality indices.
* `Papers.arxiv_2407_20810.cobbDouglasOwn`, `Papers.arxiv_2407_20810.cobbDouglasExt`,
  `Papers.arxiv_2407_20810.cobbDouglasUtility`, `Papers.arxiv_2407_20810.cobbDouglasEta1`,
  `Papers.arxiv_2407_20810.cobbDouglasEta2`,
  `Papers.arxiv_2407_20810.cobbDouglasMonopolyPayoff`,
  `Papers.arxiv_2407_20810.cobbDouglas_competitionIndex`,
  `Papers.arxiv_2407_20810.competitionIndexCobbDouglas_two`: Cobb-Douglas preferences, linear
  indices $e_1(u) = \eta_1 u$ and $e_{-1}(u) = \eta_2 u$, HARA monopoly payoff with marginal utility
  elasticity $m = \rho / (\eta_1 r)$, and Competition Index analysis.

## Source correspondence

* Section 6.1 (lines 412–464): `totalExtraction`, `oligopolyPricingProfit`,
  `isSymmetricInOthers_oligopolyPricingProfit`, `partialU_oligopolyPricingProfit_self`,
  `partialU_oligopolyPricingProfit_ne`, `partialUU_oligopolyPricingProfit_self`,
  `partialUU_oligopolyPricingProfit_ne`, `ownRiskIndex_oligopolyPricingProfit`,
  `externalityIndex_oligopolyPricingProfit`, `isoelasticDemand`,
  `symmetricOwnRiskIndex_isoelasticDemand`, `symmetricExternalityIndex_isoelasticDemand`,
  `fictitiousMonopolyDynamics_isoelastic`, `hasDerivAt_isoelasticAntideriv`,
  `isoelasticMonopolyPayoff`, `isoelasticMonopolyPayoff_eq_mul_inverseDemand`,
  `hasDerivAt_isoelasticMonopolyPayoff`.
* Section 6.2, `\label{externalities}` (lines 467–495): `multiplicativeUtility`,
  `isSymmetricInOthers_multiplicativeUtility`, `partialU_multiplicativeUtility_self`,
  `partialU_multiplicativeUtility_ne`, `partialUU_multiplicativeUtility_self`,
  `partialUU_multiplicativeUtility_ne`, `ownRiskIndex_multiplicativeUtility`,
  `externalityIndex_multiplicativeUtility`, `symmetricOwnRiskIndex_multiplicativeUtility`,
  `symmetricExternalityIndex_multiplicativeUtility`.
* Section 6.2.1, `\label{CDpref}` (lines 507–542): `cobbDouglasOwn`, `cobbDouglasExt`,
  `cobbDouglasUtility`, `cobbDouglasEta1`, `cobbDouglasEta2`, `cobbDouglas_e1_eq`,
  `cobbDouglas_e_minus1_eq`, `cobbDouglas_fictitiousMonopolyDynamics`, `cobbDouglasMonopolyPayoff`,
  `marginalUtilityElasticity_cobbDouglasMonopolyPayoff`, `cobbDouglas_competitionIndex`,
  `competitionIndexCobbDouglas_two`, `competitionIndexCobbDouglas_two_pos_iff`,
  `competitionIndexCobbDouglas_two_neg_iff`, `competitionIndexCobbDouglas_two_strictMono_beta`.

## Formalization Notes

* In Section 6.1 (line 441 of `arXiv:2407.20810v1`), $k_1$ in $e_{-1}(u) = k_1 u$ for
  $p(Q) = A Q^{-q}$ ($c \equiv 0$) is printed as $k_1 = -\frac{N}{-q - 1 + (N-1)(N - q - 1)}$,
  omitting the $2N$ term from $2p'(Q)$ in $L^i_{u^i u^i}$. Restoring $2N$ gives
  $k_1 = -\frac{N}{2N - q - 1 + (N-1)(N - q - 1)} = -\frac{1}{N - q}$
  (`symmetricExternalityIndex_isoelasticDemand`, `isoelastic_k1_printed_counterexample`).
* In Section 6.2.1 (line 540 of `arXiv:2407.20810v1`), the duopoly ($N = 2$) Competition Index for
  Cobb-Douglas preferences is printed as $\frac{1}{2}\frac{\beta - \alpha}{\alpha + \beta - 1}$,
  omitting the factor $(1 - \alpha)^{-1}$ from $-1 + \frac{1-\beta}{1-\alpha} =
  \frac{\alpha - \beta}{1 - \alpha}$ on line 538. The exact duopoly formula is
  $\mathrm{CI} = \frac{1}{2}\frac{\beta - \alpha}{(1 - \alpha)(\alpha + \beta - 1)}$
  (`competitionIndexCobbDouglas_two`, `cobbDouglas_duopoly_ci_printed_counterexample`).
-/
public section
namespace Papers.arxiv_2407_20810
open Finset Filter
open scoped Topology
/-! ### Section 6.1: Oligopoly Pricing -/
/-- Total extraction effort $Q = \sum_{j=1}^N u^j$ in the $N$-player oligopoly industry. -/
def totalExtraction {N : ℕ} (u : Fin N → ℝ) : ℝ := ∑ j : Fin N, u j
@[simp, grind =] theorem totalExtraction_apply {N : ℕ} (u : Fin N → ℝ) :
    totalExtraction u = ∑ j : Fin N, u j := by rfl
/-- Total extraction $Q$ is the negation of the resource depletion rate `oligopolyDynamics`. -/
theorem totalExtraction_eq_neg_oligopolyDynamics {N : ℕ} (u : Fin N → ℝ) :
    totalExtraction u = - oligopolyDynamics u := by simp [totalExtraction_apply]
/-- Under a symmetric strategy profile $(u, \ldots, u)$, total extraction is $Q = Nu$. -/
theorem totalExtraction_symmetricProfile (N : ℕ) (u : ℝ) :
    totalExtraction (symmetricProfile N u) = (N : ℝ) * u := by simp [totalExtraction_apply]
/-- Decomposition of total extraction after updating player $j$'s extraction rate to $z$. -/
theorem totalExtraction_update {N : ℕ} (u : Fin N → ℝ) (j : Fin N) (z : ℝ) :
    totalExtraction (Function.update u j z) = z + ∑ k ∈ univ.erase j, u k := by
  rw [totalExtraction_apply, ← add_sum_erase univ (Function.update u j z) (mem_univ j),
    Function.update_self]
  exact congrArg (z + ·) (sum_congr rfl fun k hk ↦ Function.update_of_ne (ne_of_mem_erase hk) z u)
/-- Updating player $j$'s extraction rate in `totalExtraction` has derivative $1$. -/
theorem hasDerivAt_totalExtraction_update {N : ℕ} (u : Fin N → ℝ) (j : Fin N) (z : ℝ) :
    HasDerivAt (fun w ↦ totalExtraction (Function.update u j w)) 1 z := by
  rw [funext (totalExtraction_update u j)]; exact (hasDerivAt_id z).add_const _
private theorem totalExtraction_update_self {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    totalExtraction (Function.update u i (u i)) = totalExtraction u := by
      rw [Function.update_eq_self]
private theorem hasDerivAt_totalExtraction_comp {N : ℕ} {g : ℝ → ℝ} {g' : ℝ} (u : Fin N → ℝ)
    (j : Fin N) (hg : HasDerivAt g g' (totalExtraction u)) :
    HasDerivAt (fun w ↦ g (totalExtraction (Function.update u j w))) (g' * 1) (u j) :=
  HasDerivAt.comp (u j) ((totalExtraction_update_self u j).symm ▸ hg)
    (hasDerivAt_totalExtraction_update u j (u j))
/-- Instantaneous profit $L^i(u^i, u_{-i}) = u^i p(Q) - c(u^i)$ of oligopolist $i$. -/
def oligopolyPricingProfit {N : ℕ} (p c : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) : ℝ :=
  u i * p (totalExtraction u) - c (u i)
@[simp, grind =] theorem oligopolyPricingProfit_apply {N : ℕ} (p c : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) : oligopolyPricingProfit p c i u = u i * p (totalExtraction u) - c (u i) := by
      rfl
/-- The oligopoly pricing profit is symmetric with respect to competitors' extraction rates. -/
theorem isSymmetricInOthers_oligopolyPricingProfit {N : ℕ} (p c : ℝ → ℝ) (i : Fin N) :
    IsSymmetricInOthers (oligopolyPricingProfit p c i) i := by
  rw [isSymmetricInOthers_iff]; intro u π hπ
  simp only [oligopolyPricingProfit_apply, Function.comp_apply, hπ, totalExtraction_apply]
  rw [Equiv.sum_comp π u]
/-- First own partial derivative $L^i_{u^i}(u) = p(Q) + u^i p'(Q) - c'(u^i)$. -/
theorem partialU_oligopolyPricingProfit_self {N : ℕ} {p c : ℝ → ℝ} {p' c' : ℝ} (i : Fin N)
    (u : Fin N → ℝ) (hp : HasDerivAt p p' (totalExtraction u)) (hc : HasDerivAt c c' (u i)) :
    partialU (oligopolyPricingProfit p c i) i u = p (totalExtraction u) + u i * p' - c' := by
  have h1 : HasDerivAt (fun ui ↦ ui * p (totalExtraction (Function.update u i ui)) - c ui)
      (1 * p (totalExtraction (Function.update u i (u i))) + u i * (p' * 1) - c') (u i) :=
    ((hasDerivAt_id (u i)).mul (hasDerivAt_totalExtraction_comp u i hp)).sub hc
  have hfun : (fun ui ↦ oligopolyPricingProfit p c i (Function.update u i ui)) =
      fun ui ↦ ui * p (totalExtraction (Function.update u i ui)) - c ui := by
    ext ui; simp [oligopolyPricingProfit]
  rw [partialU_apply, hfun]
  exact (h1.congr_deriv (by simp only [totalExtraction_update_self, one_mul, mul_one])).deriv
/-- First cross partial derivative $L^i_{u^j}(u) = u^i p'(Q)$ ($j \ne i$). -/
theorem partialU_oligopolyPricingProfit_ne {N : ℕ} {p : ℝ → ℝ} (c : ℝ → ℝ) {p' : ℝ}
    {i j : Fin N} (hji : j ≠ i) (u : Fin N → ℝ) (hp : HasDerivAt p p' (totalExtraction u)) :
    partialU (oligopolyPricingProfit p c i) j u = u i * p' := by
  have hfun : (fun uj ↦ oligopolyPricingProfit p c i (Function.update u j uj)) =
      fun uj ↦ u i * p (totalExtraction (Function.update u j uj)) - c (u i) := by
    ext uj; simp [oligopolyPricingProfit, Function.update_of_ne hji.symm]
  rw [partialU_apply, hfun]
  exact ((((hasDerivAt_totalExtraction_comp u j hp).const_mul (u i)).sub_const
    (c (u i))).congr_deriv (by ring)).deriv
/-- Sum of competitors' first partials $\sum_{j \ne i} L^i_{u^j}(u) = (N - 1) u^i p'(Q)$. -/
theorem sum_erase_partialU_oligopolyPricingProfit {N : ℕ} {p : ℝ → ℝ} (c : ℝ → ℝ) {p' : ℝ}
    (i : Fin N) (u : Fin N → ℝ) (hp : HasDerivAt p p' (totalExtraction u)) :
    (∑ j ∈ univ.erase i, partialU (oligopolyPricingProfit p c i) j u) =
      ((N : ℝ) - 1) * (u i * p') := by
  rw [sum_congr rfl (fun j hj ↦ partialU_oligopolyPricingProfit_ne c (ne_of_mem_erase hj) u hp),
    sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : 1 ≤ N := Fin.pos i; push_cast [hpos]; rfl
/-- Second own partial derivative $L^i_{u^i u^i}(u) = 2p'(Q) + u^i p''(Q) - c''(u^i)$. -/
theorem partialUU_oligopolyPricingProfit_self {N : ℕ} {p p' c c' : ℝ → ℝ} {p'' c'' : ℝ}
    (i : Fin N) (u : Fin N → ℝ) (hp : ∀ᶠ Q in 𝓝 (totalExtraction u), HasDerivAt p (p' Q) Q)
    (hc : ∀ᶠ z in 𝓝 (u i), HasDerivAt c (c' z) z)
    (hp' : HasDerivAt p' p'' (totalExtraction u)) (hc' : HasDerivAt c' c'' (u i)) :
    partialUU (oligopolyPricingProfit p c i) i i u =
      2 * p' (totalExtraction u) + u i * p'' - c'' := by
  have htarget : HasDerivAt (fun ui ↦ p (totalExtraction (Function.update u i ui)) +
        ui * p' (totalExtraction (Function.update u i ui)) - c' ui)
      (2 * p' (totalExtraction u) + u i * p'' - c'') (u i) :=
    (((hasDerivAt_totalExtraction_comp u i hp.self_of_nhds).add
      ((hasDerivAt_id (u i)).mul (hasDerivAt_totalExtraction_comp u i hp'))).sub hc').congr_deriv
      (by dsimp only [id]; rw [totalExtraction_update_self]; ring)
  have hQ_ev := (hasDerivAt_totalExtraction_update u i (u i)).continuousAt.eventually
    (by dsimp only; rwa [totalExtraction_update_self])
  have hev : ∀ᶠ ui in 𝓝 (u i), partialU (oligopolyPricingProfit p c i) i (Function.update u i ui) =
      p (totalExtraction (Function.update u i ui)) +
        ui * p' (totalExtraction (Function.update u i ui)) - c' ui := by
    filter_upwards [hQ_ev, hc] with ui hpi hci
    simpa [Function.update_self] using partialU_oligopolyPricingProfit_self i
      (Function.update u i ui) hpi (by simpa [Function.update_self] using hci)
  rw [partialUU_apply]; exact (htarget.congr_of_eventuallyEq hev).deriv
/-- Second cross partial derivative $L^i_{u^i u^j}(u) = p'(Q) + u^i p''(Q)$ ($j \ne i$). -/
theorem partialUU_oligopolyPricingProfit_ne {N : ℕ} {p p' c : ℝ → ℝ} {p'' c' : ℝ}
    {i j : Fin N} (hji : j ≠ i) (u : Fin N → ℝ)
    (hp : ∀ᶠ Q in 𝓝 (totalExtraction u), HasDerivAt p (p' Q) Q) (hc : HasDerivAt c c' (u i))
    (hp' : HasDerivAt p' p'' (totalExtraction u)) :
    partialUU (oligopolyPricingProfit p c i) i j u = p' (totalExtraction u) + u i * p'' := by
  have htarget : HasDerivAt (fun uj ↦ p (totalExtraction (Function.update u j uj)) +
        u i * p' (totalExtraction (Function.update u j uj)) - c')
      (p' (totalExtraction u) + u i * p'') (u j) :=
    (((hasDerivAt_totalExtraction_comp u j hp.self_of_nhds).add
      ((hasDerivAt_totalExtraction_comp u j hp').const_mul (u i))).sub_const c').congr_deriv
      (by ring)
  have hQ_ev := (hasDerivAt_totalExtraction_update u j (u j)).continuousAt.eventually
    (by dsimp only; rwa [totalExtraction_update_self])
  have hev : ∀ᶠ uj in 𝓝 (u j), partialU (oligopolyPricingProfit p c i) i (Function.update u j uj) =
      p (totalExtraction (Function.update u j uj)) +
        u i * p' (totalExtraction (Function.update u j uj)) - c' := by
    filter_upwards [hQ_ev] with uj hpj
    simpa [Function.update_of_ne hji.symm] using partialU_oligopolyPricingProfit_self i
      (Function.update u j uj) hpj (by simpa [Function.update_of_ne hji.symm] using hc)
  rw [partialUU_apply]; exact (htarget.congr_of_eventuallyEq hev).deriv
/-- Total second-derivative sum
$\sum_{j=1}^N L^i_{u^i u^j}(u) = 2p'(Q) + u^i p''(Q) - c''(u^i) + (N - 1)(p'(Q) + u^i p''(Q))$. -/
theorem sum_partialUU_oligopolyPricingProfit {N : ℕ} {p p' c c' : ℝ → ℝ} {p'' c'' : ℝ}
    (i : Fin N) (u : Fin N → ℝ) (hp : ∀ᶠ Q in 𝓝 (totalExtraction u), HasDerivAt p (p' Q) Q)
    (hc : ∀ᶠ z in 𝓝 (u i), HasDerivAt c (c' z) z)
    (hp' : HasDerivAt p' p'' (totalExtraction u)) (hc' : HasDerivAt c' c'' (u i)) :
    (∑ j : Fin N, partialUU (oligopolyPricingProfit p c i) i j u) =
      2 * p' (totalExtraction u) + u i * p'' - c'' +
        ((N : ℝ) - 1) * (p' (totalExtraction u) + u i * p'') := by
  rw [← add_sum_erase univ (fun j ↦ partialUU (oligopolyPricingProfit p c i) i j u) (mem_univ i),
    partialUU_oligopolyPricingProfit_self i u hp hc hp' hc', sum_congr rfl (fun j hj ↦
      partialUU_oligopolyPricingProfit_ne (ne_of_mem_erase hj) u hp hc.self_of_nhds hp'),
    sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : 1 ≤ N := Fin.pos i; push_cast [hpos]; rfl
/-- Own-risk index $E_i(u^1, \ldots, u^N)$ in the oligopoly pricing model. -/
theorem ownRiskIndex_oligopolyPricingProfit {N : ℕ} {p p' c c' : ℝ → ℝ} {p'' c'' : ℝ}
    (i : Fin N) (u : Fin N → ℝ) (hp : ∀ᶠ Q in 𝓝 (totalExtraction u), HasDerivAt p (p' Q) Q)
    (hc : ∀ᶠ z in 𝓝 (u i), HasDerivAt c (c' z) z)
    (hp' : HasDerivAt p' p'' (totalExtraction u)) (hc' : HasDerivAt c' c'' (u i)) :
    ownRiskIndex (oligopolyPricingProfit p c i) i u =
      - (p (totalExtraction u) + u i * p' (totalExtraction u) - c' (u i)) /
        (2 * p' (totalExtraction u) + u i * p'' - c'' +
          ((N : ℝ) - 1) * (p' (totalExtraction u) + u i * p'')) := by
  rw [ownRiskIndex_apply, partialU_oligopolyPricingProfit_self i u hp.self_of_nhds hc.self_of_nhds,
    sum_partialUU_oligopolyPricingProfit i u hp hc hp' hc']
/-- Externality index $E_{-i}(u^1, \ldots, u^N)$ for $N > 1$ in the oligopoly pricing model. -/
theorem externalityIndex_oligopolyPricingProfit {N : ℕ} (hN : 1 < N)
    {p p' c c' : ℝ → ℝ} {p'' c'' : ℝ} (i : Fin N) (u : Fin N → ℝ)
    (hp : ∀ᶠ Q in 𝓝 (totalExtraction u), HasDerivAt p (p' Q) Q)
    (hc : ∀ᶠ z in 𝓝 (u i), HasDerivAt c (c' z) z)
    (hp' : HasDerivAt p' p'' (totalExtraction u)) (hc' : HasDerivAt c' c'' (u i)) :
    externalityIndex (oligopolyPricingProfit p c i) i u = - (u i * p' (totalExtraction u)) /
        (2 * p' (totalExtraction u) + u i * p'' - c'' +
          ((N : ℝ) - 1) * (p' (totalExtraction u) + u i * p'')) := by
  rw [externalityIndex_of_gt_one hN,
    sum_erase_partialU_oligopolyPricingProfit c i u hp.self_of_nhds,
    sum_partialUU_oligopolyPricingProfit i u hp hc hp' hc']
  have hN1 : (N : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.one_lt_cast.mpr hN))
  rw [neg_mul_eq_mul_neg, mul_div_mul_left _ _ hN1]
/-! ### Isoelastic Inverse Demand Specialization $p(Q) = A Q^{-q}$ ($c \equiv 0$) -/
/-- Isoelastic inverse demand function $p(Q) = A Q^{-q}$. -/
noncomputable def isoelasticDemand (A q Q : ℝ) : ℝ := A * Q ^ (-q)
@[simp, grind =] theorem isoelasticDemand_apply (A q Q : ℝ) :
    isoelasticDemand A q Q = A * Q ^ (-q) := by rfl
/-- First derivative $p'(Q) = -A q Q^{-q - 1}$ of isoelastic inverse demand. -/
noncomputable def isoelasticDemandDeriv (A q Q : ℝ) : ℝ := - A * q * Q ^ (-q - 1)
@[simp, grind =] theorem isoelasticDemandDeriv_apply (A q Q : ℝ) :
    isoelasticDemandDeriv A q Q = - A * q * Q ^ (-q - 1) := by rfl
/-- Second derivative $p''(Q) = A q (q + 1) Q^{-q - 2}$ of isoelastic inverse demand. -/
noncomputable def isoelasticDemandSecondDeriv (A q Q : ℝ) : ℝ := A * q * (q + 1) * Q ^ (-q - 2)
@[simp, grind =] theorem isoelasticDemandSecondDeriv_apply (A q Q : ℝ) :
    isoelasticDemandSecondDeriv A q Q = A * q * (q + 1) * Q ^ (-q - 2) := by rfl
/-- At a symmetric strategy profile $(u, \ldots, u)$ ($u > 0$), $p(Nu) = A N^{-q} u^{-q}$. -/
theorem isoelasticDemand_symmetricProfile (N : ℕ) (A q : ℝ) {u : ℝ} (hu : 0 < u) :
    isoelasticDemand A q (totalExtraction (symmetricProfile N u)) =
      A * (N : ℝ) ^ (-q) * u ^ (-q) := by
  rw [totalExtraction_symmetricProfile, isoelasticDemand_apply,
    Real.mul_rpow (Nat.cast_nonneg N) hu.le]; ring
/-- For $Q > 0$, `isoelasticDemand A q` has derivative `-A * q * Q ^ (-q - 1)`. -/
theorem hasDerivAt_isoelasticDemand (A q : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt (isoelasticDemand A q) (isoelasticDemandDeriv A q Q) Q :=
  ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hQ.ne')).const_mul A).congr_deriv (by
    simp [isoelasticDemandDeriv]; ring)
/-- For $Q > 0$, `isoelasticDemandDeriv A q` has derivative `A * q * (q + 1) * Q ^ (-q - 2)`. -/
theorem hasDerivAt_isoelasticDemandDeriv (A q : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt (isoelasticDemandDeriv A q) (isoelasticDemandSecondDeriv A q Q) Q :=
  ((Real.hasDerivAt_rpow_const (p := -q - 1) (Or.inl hQ.ne')).const_mul (- A * q)).congr_deriv (by
    simp [isoelasticDemandSecondDeriv, show -q - 1 - 1 = -q - 2 by ring]; ring)
private theorem rpow_one_sub_eq_mul {Q : ℝ} (hQ : 0 < Q) (q : ℝ) : Q ^ (1 - q) = Q * Q ^ (-q) := by
  rw [show (1 - q : ℝ) = 1 + (-q) by ring, Real.rpow_add hQ, Real.rpow_one]
private theorem rpow_neg_q_eq_mul {Q : ℝ} (hQ : 0 < Q) (q : ℝ) : Q ^ (-q) = Q * Q ^ (-q - 1) := by
  nth_rw 1 [show (-q : ℝ) = 1 + (-q - 1) by ring]
  rw [Real.rpow_add hQ, Real.rpow_one]
private theorem rpow_neg_q_sub_one_eq_mul {Q : ℝ} (hQ : 0 < Q) (q : ℝ) :
    Q ^ (-q - 1) = Q * Q ^ (-q - 2) := by
  rw [show (-q - 1 : ℝ) = 1 + (-q - 2) by ring, Real.rpow_add hQ, Real.rpow_one]
private theorem eventually_hasDerivAt_isoelasticDemand (A q : ℝ) {Q₀ : ℝ} (hQ₀ : 0 < Q₀) :
    ∀ᶠ Q in 𝓝 Q₀, HasDerivAt (isoelasticDemand A q) (isoelasticDemandDeriv A q Q) Q := by
  filter_upwards [lt_mem_nhds hQ₀] with Q hQ using hasDerivAt_isoelasticDemand A q hQ
private theorem totalExtraction_sym_pos {N : ℕ} (i : Fin N) {u : ℝ} (hu : 0 < u) :
    0 < totalExtraction (symmetricProfile N u) := by
  rw [totalExtraction_symmetricProfile]; exact mul_pos (Nat.cast_pos.mpr (Fin.pos i)) hu
/-- First own partial derivative of isoelastic oligopoly profit ($c \equiv 0$) at $(u, \ldots, u)$
($u > 0$): $L^i_{u^i}(u, \ldots, u) = A (Nu)^{-q-1} u (N - q)$. -/
theorem partialU_isoelasticDemand_symmetricProfile_self {N : ℕ} (A q : ℝ) (i : Fin N)
    {u : ℝ} (hu : 0 < u) : partialU (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) i
      (symmetricProfile N u) = A * ((N : ℝ) * u) ^ (-q - 1) * u * ((N : ℝ) - q) := by
  have hQ : 0 < (N : ℝ) * u := mul_pos (Nat.cast_pos.mpr (Fin.pos i)) hu
  rw [partialU_oligopolyPricingProfit_self i (symmetricProfile N u)
    (hasDerivAt_isoelasticDemand A q (totalExtraction_sym_pos i hu)) (hasDerivAt_const _ (0 : ℝ))]
  simp only [totalExtraction_symmetricProfile, symmetricProfile_apply, isoelasticDemand_apply,
    isoelasticDemandDeriv_apply]; rw [rpow_neg_q_eq_mul hQ q]; ring
/-- First cross partial derivative of isoelastic oligopoly profit ($c \equiv 0$) at $(u, \ldots, u)$
($u > 0$, $j \ne i$): $L^i_{u^j}(u, \ldots, u) = -A q u (Nu)^{-q-1}$. -/
theorem partialU_isoelasticDemand_symmetricProfile_ne {N : ℕ} (A q : ℝ) {i j : Fin N}
    (hji : j ≠ i) {u : ℝ} (hu : 0 < u) :
    partialU (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) j
      (symmetricProfile N u) = - A * q * u * ((N : ℝ) * u) ^ (-q - 1) := by
  rw [partialU_oligopolyPricingProfit_ne (fun _ ↦ 0) hji (symmetricProfile N u)
    (hasDerivAt_isoelasticDemand A q (totalExtraction_sym_pos i hu))]
  simp only [totalExtraction_symmetricProfile, symmetricProfile_apply, isoelasticDemandDeriv_apply]
  ring
/-- Second own partial derivative of isoelastic oligopoly profit ($c \equiv 0$) at $(u, \ldots, u)$
($u > 0$): $L^i_{u^i u^i}(u, \ldots, u) = A q (Nu)^{-q-2} u (-2N + q + 1)$. -/
theorem partialUU_isoelasticDemand_symmetricProfile_self {N : ℕ} (A q : ℝ) (i : Fin N)
    {u : ℝ} (hu : 0 < u) :
    partialUU (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) i i
      (symmetricProfile N u) = A * q * ((N : ℝ) * u) ^ (-q - 2) * u * (- 2 * (N : ℝ) + q + 1) := by
  have hQ : 0 < (N : ℝ) * u := mul_pos (Nat.cast_pos.mpr (Fin.pos i)) hu
  have hQ_ext := totalExtraction_sym_pos i hu
  rw [partialUU_oligopolyPricingProfit_self (c' := fun _ ↦ 0) i (symmetricProfile N u)
    (eventually_hasDerivAt_isoelasticDemand A q hQ_ext)
    (Eventually.of_forall fun z ↦ hasDerivAt_const z (0 : ℝ))
    (hasDerivAt_isoelasticDemandDeriv A q hQ_ext) (hasDerivAt_const _ (0 : ℝ))]
  simp only [totalExtraction_symmetricProfile, symmetricProfile_apply, isoelasticDemandDeriv_apply,
    isoelasticDemandSecondDeriv_apply]; rw [rpow_neg_q_sub_one_eq_mul hQ q]; ring
/-- Total second-derivative sum of isoelastic oligopoly profit ($c \equiv 0$) at $(u, \ldots, u)$
($u > 0$). -/
theorem sum_partialUU_isoelasticDemand_symmetricProfile {N : ℕ} (A q : ℝ) (i : Fin N)
    {u : ℝ} (hu : 0 < u) :
    (∑ j : Fin N, partialUU (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) i j
      (symmetricProfile N u)) = - A * q * ((N : ℝ) * u) ^ (-q - 2) * u *
        (2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1)) := by
  have hQ : 0 < (N : ℝ) * u := mul_pos (Nat.cast_pos.mpr (Fin.pos i)) hu
  have hQ_ext := totalExtraction_sym_pos i hu
  rw [sum_partialUU_oligopolyPricingProfit (c' := fun _ ↦ 0) i (symmetricProfile N u)
    (eventually_hasDerivAt_isoelasticDemand A q hQ_ext)
    (Eventually.of_forall fun z ↦ hasDerivAt_const z (0 : ℝ))
    (hasDerivAt_isoelasticDemandDeriv A q hQ_ext) (hasDerivAt_const _ (0 : ℝ))]
  simp only [totalExtraction_symmetricProfile, symmetricProfile_apply, isoelasticDemandDeriv_apply,
    isoelasticDemandSecondDeriv_apply]; rw [rpow_neg_q_sub_one_eq_mul hQ q]; ring
/-- Under isoelastic inverse demand $p(Q) = A Q^{-q}$ ($A \ne 0, q \ne 0, N \ne q$) with zero cost,
the symmetric own-risk index is $e_1(u) = \frac{1}{q} u$ for all $u > 0$. -/
theorem symmetricOwnRiskIndex_isoelasticDemand {N : ℕ} {A q : ℝ} (hA : A ≠ 0) (hq : q ≠ 0)
    (hNq : (N : ℝ) ≠ q) (i : Fin N) {u : ℝ} (hu : 0 < u) :
    symmetricOwnRiskIndex N (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) i u =
      (1 / q) * u := by
  have hQ : 0 < (N : ℝ) * u := mul_pos (Nat.cast_pos.mpr (Fin.pos i)) hu
  rw [symmetricOwnRiskIndex_apply, ownRiskIndex_apply,
    partialU_isoelasticDemand_symmetricProfile_self A q i hu,
    sum_partialUU_isoelasticDemand_symmetricProfile A q i hu,
    show - A * q * ((N : ℝ) * u) ^ (-q - 2) * u *
        (2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1)) =
      - A * q * ((N : ℝ) * u) ^ (-q - 1) * ((N : ℝ) - q) by
        rw [rpow_neg_q_sub_one_eq_mul hQ q]; ring]
  field_simp [hA, hq, (Real.rpow_pos_of_pos hQ (-q - 1)).ne', sub_ne_zero.mpr hNq]
/-- Repaired externality slope $k_1 = -\frac{N}{2N - q - 1 + (N - 1)(N - q - 1)}$ in
$e_{-1}(u) = k_1 u$ for the isoelastic inverse demand oligopoly pricing model. -/
noncomputable def isoelasticK1Repaired (N : ℕ) (q : ℝ) : ℝ :=
  - (N : ℝ) / (2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1))
@[simp, grind =] theorem isoelasticK1Repaired_apply (N : ℕ) (q : ℝ) : isoelasticK1Repaired N q =
      - (N : ℝ) / (2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1)) := by rfl
/-- Because $2N - q - 1 + (N - 1)(N - q - 1) = N(N - q)$, the repaired isoelastic externality slope
simplifies to $k_1 = -\frac{1}{N - q}$ for $N \ne 0$. -/
theorem isoelasticK1Repaired_eq {N : ℕ} (hN : N ≠ 0) (q : ℝ) :
    isoelasticK1Repaired N q = - 1 / ((N : ℝ) - q) := by
  rw [isoelasticK1Repaired_apply, show 2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1) =
    (N : ℝ) * ((N : ℝ) - q) by ring, show -(N : ℝ) / ((N : ℝ) * ((N : ℝ) - q)) =
      ((N : ℝ) * (-1)) / ((N : ℝ) * ((N : ℝ) - q)) by ring,
    mul_div_mul_left (-1) ((N : ℝ) - q) (Nat.cast_ne_zero.mpr hN)]
/-- Printed externality slope $k_{1,\mathrm{printed}} = -\frac{N}{-q - 1 + (N - 1)(N - q - 1)}$,
which omits the $2N$ term in the denominator. -/
noncomputable def isoelasticK1Printed (N : ℕ) (q : ℝ) : ℝ :=
  - (N : ℝ) / (- q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1))
theorem isoelasticK1Printed_def (N : ℕ) (q : ℝ) :
    isoelasticK1Printed N q = - (N : ℝ) / (- q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1)) := by rfl
/-- Under isoelastic inverse demand $p(Q) = A Q^{-q}$ ($N > 1, A \ne 0, q \ne 0, N \ne q$) with
zero cost, the symmetric externality index is
$e_{-1}(u) = -\frac{N}{2N - q - 1 + (N - 1)(N - q - 1)} u = -\frac{1}{N - q} u$ for all $u > 0$. -/
theorem symmetricExternalityIndex_isoelasticDemand {N : ℕ} (hN : 1 < N) {A q : ℝ}
    (hA : A ≠ 0) (hq : q ≠ 0) (hNq : (N : ℝ) ≠ q) (i : Fin N) {u : ℝ} (hu : 0 < u) :
    symmetricExternalityIndex N (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) i u =
      isoelasticK1Repaired N q * u ∧
    symmetricExternalityIndex N (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) i u =
      (- 1 / ((N : ℝ) - q)) * u := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN)
  have hQ : 0 < (N : ℝ) * u := mul_pos hNpos hu
  have hQ_ext := totalExtraction_sym_pos i hu
  have hext : symmetricExternalityIndex N
      (oligopolyPricingProfit (isoelasticDemand A q) (fun _ ↦ 0) i) i u =
      isoelasticK1Repaired N q * u := by
    rw [symmetricExternalityIndex_apply,
      externalityIndex_oligopolyPricingProfit (c' := fun _ ↦ 0) hN i (symmetricProfile N u)
        (eventually_hasDerivAt_isoelasticDemand A q hQ_ext)
        (Eventually.of_forall fun z ↦ hasDerivAt_const z (0 : ℝ))
        (hasDerivAt_isoelasticDemandDeriv A q hQ_ext) (hasDerivAt_const _ (0 : ℝ)),
      isoelasticK1Repaired_apply]
    simp only [totalExtraction_symmetricProfile, symmetricProfile_apply,
      isoelasticDemandDeriv_apply, isoelasticDemandSecondDeriv_apply]
    rw [rpow_neg_q_sub_one_eq_mul hQ q]
    have hpoly : 2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1) ≠ 0 := by
      rw [show 2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1) =
        (N : ℝ) * ((N : ℝ) - q) by ring]
      exact mul_ne_zero hNpos.ne' (sub_ne_zero.mpr hNq)
    rw [show 2 * (- A * q * ((N : ℝ) * u * ((N : ℝ) * u) ^ (-q - 2))) +
        u * (A * q * (q + 1) * ((N : ℝ) * u) ^ (-q - 2)) - 0 +
        ((N : ℝ) - 1) * (- A * q * ((N : ℝ) * u * ((N : ℝ) * u) ^ (-q - 2)) +
          u * (A * q * (q + 1) * ((N : ℝ) * u) ^ (-q - 2))) =
        - (A * q * u * ((N : ℝ) * u) ^ (-q - 2)) *
          (2 * (N : ℝ) - q - 1 + ((N : ℝ) - 1) * ((N : ℝ) - q - 1)) by ring]
    field_simp [hA, hq, hu.ne', (Real.rpow_pos_of_pos hQ (-q - 2)).ne', hpoly]
  exact ⟨hext, by rw [hext, isoelasticK1Repaired_eq (by omega)]⟩
/-- Counterexample demonstrating the $k_1$ denominator discrepancy on the isoelastic oligopoly
pricing model with $N = 2$, $A = 1$, $q = 1/2$, $c \equiv 0$, $u = 1$. -/
theorem isoelastic_k1_printed_counterexample :
    let L₀ := oligopolyPricingProfit (isoelasticDemand 1 (1 / 2)) (fun _ ↦ 0) (0 : Fin 2)
    IsIncreasingConcaveInOwn L₀ (0 : Fin 2) (symmetricProfile 2 1) ∧
      symmetricOwnRiskIndex 2 L₀ (0 : Fin 2) 1 = 2 ∧
      symmetricExternalityIndex 2 L₀ (0 : Fin 2) 1 = - 2 / 3 ∧
      isoelasticK1Printed 2 (1 / 2) * 1 = 2 ∧
      symmetricExternalityIndex 2 L₀ (0 : Fin 2) 1 ≠ isoelasticK1Printed 2 (1 / 2) * 1 := by
  dsimp only
  have hu : (0 : ℝ) < 1 := zero_lt_one; have hA : (1 : ℝ) ≠ 0 := one_ne_zero
  have hq : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hNq : ((2 : ℕ) : ℝ) ≠ (1 / 2 : ℝ) := by norm_num
  have hinc : IsIncreasingConcaveInOwn
      (oligopolyPricingProfit (isoelasticDemand 1 (1 / 2)) (fun _ ↦ 0) (0 : Fin 2))
      (0 : Fin 2) (symmetricProfile 2 1) := by
    rw [isIncreasingConcaveInOwn_iff,
      partialU_isoelasticDemand_symmetricProfile_self 1 (1 / 2) (0 : Fin 2) hu,
      partialUU_isoelasticDemand_symmetricProfile_self 1 (1 / 2) (0 : Fin 2) hu]
    have h1 : (0 : ℝ) < ((2 : ℝ) * 1) ^ (- (1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < ((2 : ℝ) * 1) ^ (- (1 / 2 : ℝ) - 2) := Real.rpow_pos_of_pos (by norm_num) _
    constructor <;> push_cast <;> linarith
  have he1 : symmetricOwnRiskIndex 2
      (oligopolyPricingProfit (isoelasticDemand 1 (1 / 2)) (fun _ ↦ 0) (0 : Fin 2))
      (0 : Fin 2) 1 = 2 := by
    rw [symmetricOwnRiskIndex_isoelasticDemand hA hq hNq (0 : Fin 2) hu]; norm_num
  have he_minus1 : symmetricExternalityIndex 2
      (oligopolyPricingProfit (isoelasticDemand 1 (1 / 2)) (fun _ ↦ 0) (0 : Fin 2))
      (0 : Fin 2) 1 = - 2 / 3 := by
    rw [(symmetricExternalityIndex_isoelasticDemand (by decide) hA hq hNq (0 : Fin 2) hu).2]
    norm_num
  have hprinted : isoelasticK1Printed 2 (1 / 2) * 1 = 2 := by rw [isoelasticK1Printed_def]; norm_num
  exact ⟨hinc, he1, he_minus1, hprinted, by rw [he_minus1, hprinted]; norm_num⟩
/-- Slope $k_2 = -N + (N - 1)(q^{-1} - k_1)$ of $f(u) = k_2 u$ in isoelastic oligopoly pricing. -/
noncomputable def isoelasticK2 (N : ℕ) (q k₁ : ℝ) : ℝ := - (N : ℝ) + ((N : ℝ) - 1) * (q⁻¹ - k₁)
@[simp, grind =] theorem isoelasticK2_apply (N : ℕ) (q k₁ : ℝ) :
    isoelasticK2 N q k₁ = - (N : ℝ) + ((N : ℝ) - 1) * (q⁻¹ - k₁) := by rfl
/-- Fictitious monopoly dynamics $f(u) = -Nu + (N - 1)(q^{-1} - k_1) u = k_2 u$ for isoelastic
inverse demand. -/
theorem fictitiousMonopolyDynamics_isoelastic (N : ℕ) (q k₁ u : ℝ) :
    fictitiousMonopolyDynamics N (fun z ↦ (1 / q) * z) (fun z ↦ k₁ * z) u =
      - (N : ℝ) * u + ((N : ℝ) - 1) * (q⁻¹ - k₁) * u ∧
    fictitiousMonopolyDynamics N (fun z ↦ (1 / q) * z) (fun z ↦ k₁ * z) u =
      isoelasticK2 N q k₁ * u := by
  simp only [fictitiousMonopolyDynamics_apply, isoelasticK2_apply, one_div]; constructor <;> ring
/-- Logarithmic antiderivative $\frac{d}{du}(q \ln u) = \frac{1}{(1/q) u}$ for $q \ne 0, u > 0$. -/
theorem hasDerivAt_isoelasticAntideriv {q u : ℝ} (hq : q ≠ 0) (hu : 0 < u) :
    HasDerivAt (fun z ↦ q * Real.log z) (1 / ((1 / q) * u)) u :=
  ((Real.hasDerivAt_log hu.ne').const_mul q).congr_deriv (by field_simp [hq, hu.ne'])
/-- Closed-form fictitious monopoly payoff
$\ell(u) = C k_2 \left(1 + \frac{q(\rho/r)}{1 - q(\rho/r)}\right) u^{1 - q(\rho/r)}$. -/
noncomputable def isoelasticMonopolyPayoff (C k₂ q ρ r u : ℝ) : ℝ :=
  C * k₂ * (1 + (q * (ρ / r)) / (1 - q * (ρ / r))) * u ^ (1 - q * (ρ / r))
@[simp, grind =] theorem isoelasticMonopolyPayoff_apply (C k₂ q ρ r u : ℝ) :
    isoelasticMonopolyPayoff C k₂ q ρ r u =
      C * k₂ * (1 + (q * (ρ / r)) / (1 - q * (ρ / r))) * u ^ (1 - q * (ρ / r)) := by rfl
/-- `isoelasticMonopolyPayoff` equals `fictitiousMonopolyPayoff` evaluated with $f(u) = k_2 u$,
$M(u) = q \ln u$, and antiderivative $I(u) = \frac{q k_2}{1 - q(\rho/r)} u^{1 - q(\rho/r)}$. -/
theorem isoelasticMonopolyPayoff_eq_fictitiousMonopolyPayoff (C k₂ q ρ r : ℝ) {u : ℝ} (hu : 0 < u) :
    isoelasticMonopolyPayoff C k₂ q ρ r u =
      fictitiousMonopolyPayoff C ρ r (fun z ↦ k₂ * z) (fun z ↦ q * Real.log z)
        (fun z ↦ ((q * k₂) / (1 - q * (ρ / r))) * z ^ (1 - q * (ρ / r))) u := by
  rw [isoelasticMonopolyPayoff_apply, fictitiousMonopolyPayoff_apply,
    show Real.exp (- (ρ / r) * (q * Real.log u)) = u ^ (-(q * (ρ / r))) by
      rw [Real.rpow_def_of_pos hu]; congr 1; ring,
    show C * (k₂ * u) * u ^ (-(q * (ρ / r))) = C * k₂ * (u * u ^ (-(q * (ρ / r)))) by ring,
    ← rpow_one_sub_eq_mul hu (q * (ρ / r))]; ring
/-- Fictitious monopoly profit factorization $\ell(u) = u \cdot p_{\mathrm{mon}}(u)$ with
isoelastic monopoly inverse demand $p_{\mathrm{mon}}(u) =
\frac{C k_2}{1 - q(\rho/r)} u^{-q(\rho/r)}$ for $u > 0$ and $1 - q(\rho/r) \ne 0$. -/
theorem isoelasticMonopolyPayoff_eq_mul_inverseDemand (C k₂ q ρ r : ℝ) {u : ℝ} (hu : 0 < u)
    (hqr : 1 - q * (ρ / r) ≠ 0) :
    isoelasticMonopolyPayoff C k₂ q ρ r u =
      u * isoelasticDemand (C * k₂ / (1 - q * (ρ / r))) (q * (ρ / r)) u := by
  rw [isoelasticMonopolyPayoff_apply, isoelasticDemand_apply, rpow_one_sub_eq_mul hu (q * (ρ / r))]
  set m := q * (ρ / r); have hm : 1 - m ≠ 0 := hqr; field_simp [hm]; ring
/-- Derivative of `isoelasticMonopolyPayoff` for $u > 0$ and $1 - q(\rho/r) \ne 0$:
$\ell'(u) = C k_2 u^{-q(\rho/r)}$, proportional to inverse demand $u^{-q(\rho/r)}$. -/
theorem hasDerivAt_isoelasticMonopolyPayoff (C k₂ q ρ r : ℝ) {u : ℝ} (hu : 0 < u)
    (hqr : 1 - q * (ρ / r) ≠ 0) :
    HasDerivAt (isoelasticMonopolyPayoff C k₂ q ρ r) (C * k₂ * u ^ (- q * (ρ / r))) u := by
  unfold isoelasticMonopolyPayoff; set m := q * (ρ / r); have hm : 1 - m ≠ 0 := hqr
  refine ((Real.hasDerivAt_rpow_const (p := 1 - m) (Or.inl hu.ne')).const_mul
    (C * k₂ * (1 + m / (1 - m)))).congr_deriv ?_
  rw [show 1 - m - 1 = - q * (ρ / r) by dsimp [m]; ring]; field_simp [hm]; ring
/-! ### Section 6.2: Multiplicative Preferences with Externalities -/
/-- Multiplicative utility function $L^i(u^i, u_{-i}) = m_i(u^i) \prod_{l \ne i} k(u^l)$. -/
def multiplicativeUtility {N : ℕ} (m_i k : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) : ℝ :=
  m_i (u i) * ∏ l ∈ univ.erase i, k (u l)
@[simp, grind =] theorem multiplicativeUtility_apply {N : ℕ} (m_i k : ℝ → ℝ) (i : Fin N)
    (u : Fin N → ℝ) : multiplicativeUtility m_i k i u = m_i (u i) * ∏ l ∈ univ.erase i, k (u l) :=
      by rfl
/-- Multiplicative utility is symmetric with respect to competitors' consumption rates $u_{-i}$. -/
theorem isSymmetricInOthers_multiplicativeUtility {N : ℕ} (m_i k : ℝ → ℝ) (i : Fin N) :
    IsSymmetricInOthers (multiplicativeUtility m_i k i) i := by
  rw [isSymmetricInOthers_iff]; intro u π hπ
  simp only [multiplicativeUtility_apply, Function.comp_apply, hπ]; congr 1
  refine prod_bij (fun l _ ↦ π l)
    (fun l hl ↦ mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hl).1 (π.injective (h.trans hπ.symm)),
      mem_univ _⟩) (fun _ _ _ _ h ↦ π.injective h)
    (fun l hl ↦ ⟨π.symm l, mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hl).1
      (by rw [← π.apply_symm_apply l, h, hπ]), mem_univ _⟩, π.apply_symm_apply l⟩) (fun _ _ ↦ rfl)
private theorem prod_erase_update_self {N : ℕ} (k : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ) (z : ℝ) :
    (∏ l ∈ univ.erase i, k (Function.update u i z l)) = ∏ l ∈ univ.erase i, k (u l) :=
  prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (ne_of_mem_erase hl)]
private theorem prod_erase_update_ne {N : ℕ} (k : ℝ → ℝ) {i j : Fin N} (hji : j ≠ i)
    (u : Fin N → ℝ) (z : ℝ) : (∏ l ∈ univ.erase i, k (Function.update u j z l)) =
      (∏ l ∈ (univ.erase i).erase j, k (u l)) * k z := by
  rw [← mul_prod_erase (univ.erase i) (fun l ↦ k (Function.update u j z l))
    (mem_erase.mpr ⟨hji, mem_univ j⟩), Function.update_self, mul_comm]
  exact congrArg (· * k z)
    (prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (ne_of_mem_erase hl)])
/-- First own partial derivative $L^i_{u^i}(u) = m_i'(u^i) \prod_{l \ne i} k(u^l)$. -/
theorem partialU_multiplicativeUtility_self {N : ℕ} {m_i : ℝ → ℝ} {m_i' : ℝ} (k : ℝ → ℝ)
    (i : Fin N) (u : Fin N → ℝ) (hm : HasDerivAt m_i m_i' (u i)) :
    partialU (multiplicativeUtility m_i k i) i u = m_i' * ∏ l ∈ univ.erase i, k (u l) := by
  have hfun : (fun ui ↦ multiplicativeUtility m_i k i (Function.update u i ui)) =
      fun ui ↦ m_i ui * ∏ l ∈ univ.erase i, k (u l) := by
    ext ui; simp [multiplicativeUtility, prod_erase_update_self]
  rw [partialU_apply, hfun]; exact (hm.mul_const (∏ l ∈ univ.erase i, k (u l))).deriv
/-- First cross partial derivative $L^i_{u^j}(u) = m_i(u^i) (\prod_{l \ne i, j} k(u^l)) k'(u^j)$
($j \ne i$). -/
theorem partialU_multiplicativeUtility_ne {N : ℕ} (m_i : ℝ → ℝ) {k : ℝ → ℝ} {k' : ℝ}
    {i j : Fin N} (hji : j ≠ i) (u : Fin N → ℝ) (hk : HasDerivAt k k' (u j)) :
    partialU (multiplicativeUtility m_i k i) j u =
      m_i (u i) * (∏ l ∈ (univ.erase i).erase j, k (u l)) * k' := by
  have hfun : (fun uj ↦ multiplicativeUtility m_i k i (Function.update u j uj)) =
      fun uj ↦ (m_i (u i) * ∏ l ∈ (univ.erase i).erase j, k (u l)) * k uj := by
    ext uj; simp only [multiplicativeUtility_apply, Function.update_of_ne hji.symm,
      prod_erase_update_ne k hji u uj, mul_assoc]
  rw [partialU_apply, hfun]; exact (hk.const_mul _).deriv
/-- Second own partial derivative $L^i_{u^i u^i}(u) = m_i''(u^i) \prod_{l \ne i} k(u^l)$. -/
theorem partialUU_multiplicativeUtility_self {N : ℕ} {m_i m_i' : ℝ → ℝ} {m_i'' : ℝ}
    (k : ℝ → ℝ) (i : Fin N) (u : Fin N → ℝ)
    (hm : ∀ᶠ z in 𝓝 (u i), HasDerivAt m_i (m_i' z) z) (hm' : HasDerivAt m_i' m_i'' (u i)) :
    partialUU (multiplicativeUtility m_i k i) i i u = m_i'' * ∏ l ∈ univ.erase i, k (u l) := by
  have hev : ∀ᶠ ui in 𝓝 (u i), partialU (multiplicativeUtility m_i k i) i (Function.update u i ui) =
        m_i' ui * ∏ l ∈ univ.erase i, k (u l) := by
    filter_upwards [hm] with ui hmi
    rw [partialU_multiplicativeUtility_self k i (Function.update u i ui)
      (by simpa [Function.update_self] using hmi)]; simp [prod_erase_update_self]
  rw [partialUU_apply]; exact ((hm'.mul_const _).congr_of_eventuallyEq hev).deriv
/-- Second cross partial derivative
$L^i_{u^i u^j}(u) = m_i'(u^i) (\prod_{l \ne i, j} k(u^l)) k'(u^j)$ ($j \ne i$). -/
theorem partialUU_multiplicativeUtility_ne {N : ℕ} {m_i k : ℝ → ℝ} {m_i' k' : ℝ}
    {i j : Fin N} (hji : j ≠ i) (u : Fin N → ℝ)
    (hm : HasDerivAt m_i m_i' (u i)) (hk : HasDerivAt k k' (u j)) :
    partialUU (multiplicativeUtility m_i k i) i j u =
      m_i' * (∏ l ∈ (univ.erase i).erase j, k (u l)) * k' := by
  have hfun : (fun uj ↦ partialU (multiplicativeUtility m_i k i) i (Function.update u j uj)) =
      fun uj ↦ (m_i' * ∏ l ∈ (univ.erase i).erase j, k (u l)) * k uj := by
    ext uj; rw [partialU_multiplicativeUtility_self k i (Function.update u j uj)
      (by simpa [Function.update_of_ne hji.symm] using hm)]
    simp [prod_erase_update_ne k hji u uj, mul_assoc]
  rw [partialUU_apply, hfun]; exact (hk.const_mul _).deriv
/-- Total second-derivative sum $\sum_{j=1}^N L^i_{u^i u^j}(u)$ for multiplicative preferences. -/
theorem sum_partialUU_multiplicativeUtility {N : ℕ} {m_i m_i' k k' : ℝ → ℝ} {m_i'' : ℝ}
    (i : Fin N) (u : Fin N → ℝ) (hm : ∀ᶠ z in 𝓝 (u i), HasDerivAt m_i (m_i' z) z)
    (hm' : HasDerivAt m_i' m_i'' (u i)) (hk : ∀ j ∈ univ.erase i, HasDerivAt k (k' (u j)) (u j)) :
    (∑ j : Fin N, partialUU (multiplicativeUtility m_i k i) i j u) =
      m_i'' * (∏ l ∈ univ.erase i, k (u l)) +
        m_i' (u i) * ∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j, k (u l)) * k' (u j) := by
  rw [← add_sum_erase univ (fun j ↦ partialUU (multiplicativeUtility m_i k i) i j u) (mem_univ i),
    partialUU_multiplicativeUtility_self k i u hm hm', mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj ↦ by
    rw [partialUU_multiplicativeUtility_ne (ne_of_mem_erase hj) u hm.self_of_nhds (hk j hj),
      mul_assoc])
/-- General own-risk index $E_i(u)$ for multiplicative preferences with externalities. -/
theorem ownRiskIndex_multiplicativeUtility {N : ℕ} {m_i m_i' k k' : ℝ → ℝ} {m_i'' : ℝ}
    (i : Fin N) (u : Fin N → ℝ) (hm : ∀ᶠ z in 𝓝 (u i), HasDerivAt m_i (m_i' z) z)
    (hm' : HasDerivAt m_i' m_i'' (u i)) (hk : ∀ j ∈ univ.erase i, HasDerivAt k (k' (u j)) (u j)) :
    ownRiskIndex (multiplicativeUtility m_i k i) i u =
      (- m_i' (u i) * ∏ l ∈ univ.erase i, k (u l)) / (m_i'' * (∏ l ∈ univ.erase i, k (u l)) +
          m_i' (u i) * ∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j, k (u l)) * k' (u j)) := by
  rw [ownRiskIndex_apply, partialU_multiplicativeUtility_self k i u hm.self_of_nhds,
    sum_partialUU_multiplicativeUtility i u hm hm' hk, neg_mul]
/-- General externality index $E_{-i}(u)$ ($N > 1$) for multiplicative preferences. -/
theorem externalityIndex_multiplicativeUtility {N : ℕ} (hN : 1 < N)
    {m_i m_i' k k' : ℝ → ℝ} {m_i'' : ℝ} (i : Fin N) (u : Fin N → ℝ)
    (hm : ∀ᶠ z in 𝓝 (u i), HasDerivAt m_i (m_i' z) z) (hm' : HasDerivAt m_i' m_i'' (u i))
    (hk : ∀ j ∈ univ.erase i, HasDerivAt k (k' (u j)) (u j)) :
    externalityIndex (multiplicativeUtility m_i k i) i u =
      (- m_i (u i) * ∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j, k (u l)) * k' (u j)) /
        (((N : ℝ) - 1) * (m_i'' * (∏ l ∈ univ.erase i, k (u l)) + m_i' (u i) *
            ∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j, k (u l)) * k' (u j))) := by
  rw [externalityIndex_of_gt_one hN, sum_partialUU_multiplicativeUtility i u hm hm' hk]; congr 1
  have hsum : (∑ j ∈ univ.erase i, partialU (multiplicativeUtility m_i k i) j u) =
      m_i (u i) * ∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j, k (u l)) * k' (u j) := by
    rw [mul_sum]; exact sum_congr rfl fun j hj ↦ by
      rw [partialU_multiplicativeUtility_ne m_i (ne_of_mem_erase hj) u (hk j hj), mul_assoc]
  rw [hsum, neg_mul]
private theorem sum_erase_pow_card_erase {N : ℕ} (hN : 1 < N) (i : Fin N) (ku k'u : ℝ) :
    (∑ j ∈ univ.erase i, ku ^ ((univ.erase i).erase j).card * k'u) =
      ((N : ℝ) - 1) * (ku ^ (N - 2) * k'u) := by
  have hcongr : ∀ j ∈ univ.erase i, ku ^ ((univ.erase i).erase j).card * k'u = ku ^ (N - 2) * k'u :=
    fun j hj ↦ by
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        Nat.sub_sub]
  rw [sum_congr rfl hcongr, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hpos : 1 ≤ N := le_of_lt hN; push_cast [hpos]; rfl
/-- Symmetric own-risk index $e_1(u) = \frac{-m'(u) k(u)}{m''(u) k(u) + (N - 1) m'(u) k'(u)}$ for
multiplicative preferences when $k(u) \ne 0$. -/
theorem symmetricOwnRiskIndex_multiplicativeUtility {N : ℕ} {m m' k : ℝ → ℝ} {m'' k' : ℝ}
    (i : Fin N) {u : ℝ} (hku : k u ≠ 0) (hm : ∀ᶠ z in 𝓝 u, HasDerivAt m (m' z) z)
    (hm' : HasDerivAt m' m'' u) (hk : HasDerivAt k k' u) :
    symmetricOwnRiskIndex N (multiplicativeUtility m k i) i u =
      (- m' u * k u) / (m'' * k u + ((N : ℝ) - 1) * m' u * k') := by
  rw [symmetricOwnRiskIndex_apply, ownRiskIndex_multiplicativeUtility (k' := fun _ ↦ k') i
    (symmetricProfile N u) (by simpa [symmetricProfile_apply] using hm)
    (by simpa [symmetricProfile_apply] using hm')
    (fun _ _ ↦ by simpa [symmetricProfile_apply] using hk)]
  simp only [symmetricProfile_apply, prod_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.pos i)) with hN1 | hNgt
  · subst hN1
    have hempty : (univ : Finset (Fin 1)).erase i = ∅ := card_eq_zero.mp (by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin])
    rw [hempty, sum_empty]; simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, sub_self,
      zero_mul, mul_zero, add_zero]; rw [mul_div_mul_right (- m' u) m'' hku]
  · rw [sum_erase_pow_card_erase hNgt i (k u) k', show k u ^ (N - 1) = k u ^ (N - 2) * k u by
        rw [← pow_succ, show N - 2 + 1 = N - 1 by omega],
      show - m' u * (k u ^ (N - 2) * k u) = k u ^ (N - 2) * (- m' u * k u) by ring,
      show m'' * (k u ^ (N - 2) * k u) + m' u * (((N : ℝ) - 1) * (k u ^ (N - 2) * k')) =
        k u ^ (N - 2) * (m'' * k u + ((N : ℝ) - 1) * m' u * k') by ring,
      mul_div_mul_left _ _ (pow_ne_zero (N - 2) hku)]
/-- Unreduced power form of `symmetricOwnRiskIndex` for multiplicative preferences when $N > 1$:
$e_1(u) = \frac{-m'(u) k(u)^{N-1}}{m''(u) k(u)^{N-1} + (N - 1) m'(u) k(u)^{N-2} k'(u)}$. -/
theorem symmetricOwnRiskIndex_multiplicativeUtility_unreduced {N : ℕ} (hN : 1 < N)
    {m m' k : ℝ → ℝ} {m'' k' : ℝ} (i : Fin N) {u : ℝ}
    (hm : ∀ᶠ z in 𝓝 u, HasDerivAt m (m' z) z) (hm' : HasDerivAt m' m'' u) (hk : HasDerivAt k k' u) :
    symmetricOwnRiskIndex N (multiplicativeUtility m k i) i u = (- m' u * k u ^ (N - 1)) /
        (m'' * k u ^ (N - 1) + ((N : ℝ) - 1) * m' u * k u ^ (N - 2) * k') := by
  rw [symmetricOwnRiskIndex_apply, ownRiskIndex_multiplicativeUtility (k' := fun _ ↦ k') i
    (symmetricProfile N u) (by simpa [symmetricProfile_apply] using hm)
    (by simpa [symmetricProfile_apply] using hm')
    (fun _ _ ↦ by simpa [symmetricProfile_apply] using hk)]
  simp only [symmetricProfile_apply, prod_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, sum_erase_pow_card_erase hN i (k u) k']; congr 1; ring
/-- Unreduced and reduced expressions for the symmetric externality index $e_{-1}(u)$ ($N > 1$) of
multiplicative preferences when $k(u) \ne 0$. -/
theorem symmetricExternalityIndex_multiplicativeUtility {N : ℕ} (hN : 1 < N)
    {m m' k : ℝ → ℝ} {m'' k' : ℝ} (i : Fin N) {u : ℝ} (hku : k u ≠ 0)
    (hm : ∀ᶠ z in 𝓝 u, HasDerivAt m (m' z) z) (hm' : HasDerivAt m' m'' u) (hk : HasDerivAt k k' u) :
    symmetricExternalityIndex N (multiplicativeUtility m k i) i u =
      (- ((N : ℝ) - 1) * m u * k u ^ (N - 2) * k') /
        (((N : ℝ) - 1) * (m'' * k u ^ (N - 1) + ((N : ℝ) - 1) * m' u * k u ^ (N - 2) * k')) ∧
    symmetricExternalityIndex N (multiplicativeUtility m k i) i u =
      (- m u * k') / (m'' * k u + ((N : ℝ) - 1) * m' u * k') := by
  have hunred : symmetricExternalityIndex N (multiplicativeUtility m k i) i u =
      (- ((N : ℝ) - 1) * m u * k u ^ (N - 2) * k') /
        (((N : ℝ) - 1) * (m'' * k u ^ (N - 1) + ((N : ℝ) - 1) * m' u * k u ^ (N - 2) * k')) := by
    rw [symmetricExternalityIndex_apply, externalityIndex_multiplicativeUtility
      (k' := fun _ ↦ k') hN i (symmetricProfile N u) (by simpa [symmetricProfile_apply] using hm)
      (by simpa [symmetricProfile_apply] using hm')
      (fun _ _ ↦ by simpa [symmetricProfile_apply] using hk)]
    simp only [symmetricProfile_apply, prod_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, sum_erase_pow_card_erase hN i (k u) k']; congr 1 <;> ring
  refine ⟨hunred, ?_⟩
  rw [hunred, show k u ^ (N - 1) = k u ^ (N - 2) * k u by rw [← pow_succ, show N - 2 + 1 =
    N - 1 by omega]]
  have hfac : ((N : ℝ) - 1) * k u ^ (N - 2) ≠ 0 :=
    mul_ne_zero (ne_of_gt (sub_pos.mpr (Nat.one_lt_cast.mpr hN))) (pow_ne_zero (N - 2) hku)
  rw [show - ((N : ℝ) - 1) * m u * k u ^ (N - 2) * k' =
      (((N : ℝ) - 1) * k u ^ (N - 2)) * (- m u * k') by ring,
    show ((N : ℝ) - 1) * (m'' * (k u ^ (N - 2) * k u) + ((N : ℝ) - 1) * m' u * k u ^ (N - 2) * k') =
      (((N : ℝ) - 1) * k u ^ (N - 2)) * (m'' * k u + ((N : ℝ) - 1) * m' u * k') by ring,
    mul_div_mul_left _ _ hfac]
/-! ### Section 6.2.1: Cobb-Douglas Preferences -/
/-- Own-consumption factor $m(u) = \frac{1}{1 - \alpha} u^{1 - \alpha}$ in Cobb-Douglas utility. -/
noncomputable def cobbDouglasOwn (α u : ℝ) : ℝ := (1 / (1 - α)) * u ^ (1 - α)
@[simp, grind =] theorem cobbDouglasOwn_apply (α u : ℝ) :
    cobbDouglasOwn α u = (1 / (1 - α)) * u ^ (1 - α) := by rfl
/-- Externality factor $k(u) = u^{1 - \beta}$ in Cobb-Douglas utility. -/
noncomputable def cobbDouglasExt (β u : ℝ) : ℝ := u ^ (1 - β)
@[simp, grind =] theorem cobbDouglasExt_apply (β u : ℝ) : cobbDouglasExt β u = u ^ (1 - β) := by rfl
/-- Cobb-Douglas multiplicative utility
$L^i(u) = \frac{1}{1 - \alpha} (u^i)^{1 - \alpha} \prod_{l \ne i} (u^l)^{1 - \beta}$. -/
noncomputable def cobbDouglasUtility {N : ℕ} (α β : ℝ) (i : Fin N) (u : Fin N → ℝ) : ℝ :=
  multiplicativeUtility (cobbDouglasOwn α) (cobbDouglasExt β) i u
theorem cobbDouglasUtility_def {N : ℕ} (α β : ℝ) (i : Fin N) :
    cobbDouglasUtility α β i = multiplicativeUtility (cobbDouglasOwn α) (cobbDouglasExt β) i := by
  rfl
@[simp, grind =] theorem cobbDouglasUtility_apply {N : ℕ} (α β : ℝ) (i : Fin N) (u : Fin N → ℝ) :
    cobbDouglasUtility α β i u =
      (1 / (1 - α)) * (u i) ^ (1 - α) * ∏ l ∈ univ.erase i, (u l) ^ (1 - β) := by rfl
/-- For $u > 0$ and $\alpha \ne 1$, `cobbDouglasOwn α` has derivative $u^{-\alpha}$. -/
theorem hasDerivAt_cobbDouglasOwn {α u : ℝ} (hα : α ≠ 1) (hu : 0 < u) :
    HasDerivAt (cobbDouglasOwn α) (u ^ (- α)) u :=
  ((Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hu.ne')).const_mul (1 / (1 - α))).congr_deriv
    (by rw [show 1 - α - 1 = - α by ring]; field_simp [sub_ne_zero.mpr hα.symm])
/-- For $u > 0$, $u \mapsto u^{-\alpha}$ has derivative $-\alpha u^{-\alpha - 1}$. -/
theorem hasDerivAt_cobbDouglasOwn_deriv (α : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun z : ℝ ↦ z ^ (- α)) (- α * u ^ (- α - 1)) u :=
  (Real.hasDerivAt_rpow_const (p := - α) (Or.inl hu.ne')).congr_deriv (by ring)
/-- For $u > 0$, `cobbDouglasExt β` has derivative $(1 - \beta) u^{-\beta}$. -/
theorem hasDerivAt_cobbDouglasExt (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (cobbDouglasExt β) ((1 - β) * u ^ (- β)) u :=
  (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hu.ne')).congr_deriv (by
    rw [show 1 - β - 1 = - β by ring])
private theorem hasDerivAt_cobbDouglasOwn_nhds {α u : ℝ} (hα : α ≠ 1) (hu : 0 < u) :
    ∀ᶠ z in 𝓝 u, HasDerivAt (cobbDouglasOwn α) (z ^ (- α)) z := by
  filter_upwards [lt_mem_nhds hu] with z hz using hasDerivAt_cobbDouglasOwn hα hz
/-- Own-risk slope $\eta_1 = \frac{-1}{-\alpha + (N - 1)(1 - \beta)}$ in $e_1(u) = \eta_1 u$. -/
noncomputable def cobbDouglasEta1 (N : ℕ) (α β : ℝ) : ℝ := - 1 / (- α + ((N : ℝ) - 1) * (1 - β))
@[simp, grind =] theorem cobbDouglasEta1_apply (N : ℕ) (α β : ℝ) :
    cobbDouglasEta1 N α β = - 1 / (- α + ((N : ℝ) - 1) * (1 - β)) := by rfl
/-- Externality slope $\eta_2 = \frac{-(1 - \beta)/(1 - \alpha)}{-\alpha + (N - 1)(1 - \beta)}$ in
$e_{-1}(u) = \eta_2 u$. -/
noncomputable def cobbDouglasEta2 (N : ℕ) (α β : ℝ) : ℝ :=
  - ((1 - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β))
@[simp, grind =] theorem cobbDouglasEta2_apply (N : ℕ) (α β : ℝ) :
    cobbDouglasEta2 N α β = - ((1 - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β)) := by rfl
private theorem cobbDouglas_den_eq (N : ℕ) (α β u : ℝ) :
    - α * u ^ (- α - 1) * (u * u ^ (- β)) +
      ((N : ℝ) - 1) * (u * u ^ (- α - 1)) * ((1 - β) * u ^ (- β)) =
      (u * u ^ (- α - 1) * u ^ (- β)) * (- α + ((N : ℝ) - 1) * (1 - β)) := by ring
private theorem cobbDouglas_fac_ne (α β : ℝ) {u : ℝ} (hu : 0 < u) :
    u * u ^ (- α - 1) * u ^ (- β) ≠ 0 := mul_ne_zero
  (mul_ne_zero hu.ne' (Real.rpow_pos_of_pos hu (- α - 1)).ne') (Real.rpow_pos_of_pos hu (- β)).ne'
/-- For Cobb-Douglas preferences with $u > 0$ and $\alpha \ne 1$, $e_1(u) = \eta_1 u$. -/
theorem cobbDouglas_e1_eq {N : ℕ} {α β : ℝ} (hα : α ≠ 1) (i : Fin N) {u : ℝ} (hu : 0 < u) :
    symmetricOwnRiskIndex N (cobbDouglasUtility α β i) i u = cobbDouglasEta1 N α β * u := by
  have hku : cobbDouglasExt β u ≠ 0 := (Real.rpow_pos_of_pos hu (1 - β)).ne'
  rw [cobbDouglasUtility_def, symmetricOwnRiskIndex_multiplicativeUtility i hku
    (hasDerivAt_cobbDouglasOwn_nhds hα hu) (hasDerivAt_cobbDouglasOwn_deriv α hu)
    (hasDerivAt_cobbDouglasExt β hu), cobbDouglasExt_apply, cobbDouglasEta1_apply,
    rpow_neg_q_eq_mul hu α, rpow_one_sub_eq_mul hu β, cobbDouglas_den_eq,
    show - (u * u ^ (- α - 1)) * (u * u ^ (- β)) = (u * u ^ (- α - 1) * u ^ (- β)) * (- u) by ring,
    mul_div_mul_left _ _ (cobbDouglas_fac_ne α β hu)]; ring
/-- For Cobb-Douglas preferences with $N > 1$, $u > 0$, and $\alpha \ne 1$,
$e_{-1}(u) = \eta_2 u$. -/
theorem cobbDouglas_e_minus1_eq {N : ℕ} (hN : 1 < N) {α β : ℝ} (hα : α ≠ 1) (i : Fin N)
    {u : ℝ} (hu : 0 < u) :
    symmetricExternalityIndex N (cobbDouglasUtility α β i) i u = cobbDouglasEta2 N α β * u := by
  have hku : cobbDouglasExt β u ≠ 0 := (Real.rpow_pos_of_pos hu (1 - β)).ne'
  rw [cobbDouglasUtility_def, (symmetricExternalityIndex_multiplicativeUtility hN i hku
    (hasDerivAt_cobbDouglasOwn_nhds hα hu) (hasDerivAt_cobbDouglasOwn_deriv α hu)
    (hasDerivAt_cobbDouglasExt β hu)).2, cobbDouglasOwn_apply, cobbDouglasExt_apply,
    cobbDouglasEta2_apply, rpow_one_sub_eq_mul hu α, rpow_neg_q_eq_mul hu α,
    rpow_one_sub_eq_mul hu β, cobbDouglas_den_eq,
    show - (1 / (1 - α) * (u * (u * u ^ (- α - 1)))) * ((1 - β) * u ^ (- β)) =
      (u * u ^ (- α - 1) * u ^ (- β)) * (- ((1 - β) / (1 - α)) * u) by ring,
    mul_div_mul_left _ _ (cobbDouglas_fac_ne α β hu)]; ring
/-- Fictitious monopoly dynamics for Cobb-Douglas preferences:
$f(u) = -Nu + (N - 1)(\eta_1 u - \eta_2 u)$. -/
theorem cobbDouglas_fictitiousMonopolyDynamics (N : ℕ) (α β u : ℝ) :
    fictitiousMonopolyDynamics N (fun z ↦ cobbDouglasEta1 N α β * z)
      (fun z ↦ cobbDouglasEta2 N α β * z) u = - (N : ℝ) * u +
        ((N : ℝ) - 1) * (cobbDouglasEta1 N α β * u - cobbDouglasEta2 N α β * u) := by
  rw [fictitiousMonopolyDynamics_apply]
/-- Closed-form HARA fictitious monopoly payoff for Cobb-Douglas preferences with
$m = \rho / (\eta_1 r)$. -/
noncomputable def cobbDouglasMonopolyPayoff (N : ℕ) (C ρ r α β u : ℝ) : ℝ :=
  let η₁ := cobbDouglasEta1 N α β; let η₂ := cobbDouglasEta2 N α β; let m := ρ / (η₁ * r)
  C * u ^ (- m) * (- (N : ℝ) * u + ((N : ℝ) - 1) * (η₁ * u - η₂ * u)) +
    C * (ρ / r) * (((- (N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂)) / η₁) * (u ^ (1 - m) / (1 - m)))
theorem cobbDouglasMonopolyPayoff_def (N : ℕ) (C ρ r α β u : ℝ) :
    cobbDouglasMonopolyPayoff N C ρ r α β u =
      (let η₁ := cobbDouglasEta1 N α β; let η₂ := cobbDouglasEta2 N α β; let m := ρ / (η₁ * r);
       C * u ^ (- m) * (- (N : ℝ) * u + ((N : ℝ) - 1) * (η₁ * u - η₂ * u)) +
         C * (ρ / r) * (((- (N : ℝ) +
           ((N : ℝ) - 1) * (η₁ - η₂)) / η₁) * (u ^ (1 - m) / (1 - m)))) := by rfl
/-- For $u > 0$ and $m = \rho / (\eta_1 r) \ne 1$, `cobbDouglasMonopolyPayoff` simplifies to the
HARA power utility $\frac{C (-N + (N - 1)(\eta_1 - \eta_2))}{1 - m} u^{1 - m}$. -/
theorem cobbDouglasMonopolyPayoff_eq_power (N : ℕ) (C ρ r α β : ℝ) {u : ℝ} (hu : 0 < u)
    (hm : 1 - ρ / (cobbDouglasEta1 N α β * r) ≠ 0) : cobbDouglasMonopolyPayoff N C ρ r α β u =
      (C * (- (N : ℝ) + ((N : ℝ) - 1) * (cobbDouglasEta1 N α β - cobbDouglasEta2 N α β)) /
        (1 - ρ / (cobbDouglasEta1 N α β * r))) * u ^ (1 - ρ / (cobbDouglasEta1 N α β * r)) := by
  rw [cobbDouglasMonopolyPayoff_def]; dsimp only
  set η₁ := cobbDouglasEta1 N α β; set η₂ := cobbDouglasEta2 N α β; set m := ρ / (η₁ * r)
  rw [show C * u ^ (- m) * (- (N : ℝ) * u + ((N : ℝ) - 1) * (η₁ * u - η₂ * u)) =
      C * (- (N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂)) * (u * u ^ (- m)) by ring,
    ← rpow_one_sub_eq_mul hu m,
    show C * (ρ / r) * (((- (N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂)) / η₁) * (u ^ (1 - m) / (1 - m))) =
      C * (m * (- (N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂)) * (u ^ (1 - m) / (1 - m))) by
        dsimp [m]; ring]
  field_simp [hm]; ring
/-- First derivative of `cobbDouglasMonopolyPayoff` for $u > 0$ and $m = \rho / (\eta_1 r) \ne 1$:
$\ell'(u) = C (-N + (N - 1)(\eta_1 - \eta_2)) u^{-m}$. -/
theorem hasDerivAt_cobbDouglasMonopolyPayoff (N : ℕ) (C ρ r α β : ℝ) {u : ℝ} (hu : 0 < u)
    (hm : 1 - ρ / (cobbDouglasEta1 N α β * r) ≠ 0) :
    HasDerivAt (cobbDouglasMonopolyPayoff N C ρ r α β)
      (C * (- (N : ℝ) + ((N : ℝ) - 1) * (cobbDouglasEta1 N α β - cobbDouglasEta2 N α β)) *
        u ^ (- (ρ / (cobbDouglasEta1 N α β * r)))) u := by
  set η₁ := cobbDouglasEta1 N α β; set η₂ := cobbDouglasEta2 N α β; set m := ρ / (η₁ * r)
  have htarget : HasDerivAt
      (fun z : ℝ ↦ (C * (- (N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂)) / (1 - m)) * z ^ (1 - m))
      (C * (- (N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂)) * u ^ (- m)) u :=
    ((Real.hasDerivAt_rpow_const (p := 1 - m) (Or.inl hu.ne')).const_mul
      (C * (- (N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂)) / (1 - m))).congr_deriv (by
        rw [show 1 - m - 1 = - m by ring]; field_simp [hm])
  refine htarget.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hu] with z hz using
    cobbDouglasMonopolyPayoff_eq_power N C ρ r α β hz hm
/-- The Cobb-Douglas fictitious monopoly payoff $\ell(u)$ is a HARA utility whose elasticity of
marginal utility `-u * ℓ''(u) / ℓ'(u)` equals $m = \rho / (\eta_1 r)$. -/
theorem marginalUtilityElasticity_cobbDouglasMonopolyPayoff (N : ℕ) {C ρ r α β u : ℝ}
    (hu : 0 < u) (hC : C ≠ 0)
    (hslope : -(N : ℝ) + ((N : ℝ) - 1) * (cobbDouglasEta1 N α β - cobbDouglasEta2 N α β) ≠ 0)
    (hm : 1 - ρ / (cobbDouglasEta1 N α β * r) ≠ 0) :
    marginalUtilityElasticity (cobbDouglasMonopolyPayoff N C ρ r α β) u =
      ρ / (cobbDouglasEta1 N α β * r) := by
  set η₁ := cobbDouglasEta1 N α β; set η₂ := cobbDouglasEta2 N α β; set m := ρ / (η₁ * r)
  set K := C * (-(N : ℝ) + ((N : ℝ) - 1) * (η₁ - η₂))
  have hK : K ≠ 0 := mul_ne_zero hC hslope
  have h1 : deriv (cobbDouglasMonopolyPayoff N C ρ r α β) u = K * u ^ (- m) :=
    (hasDerivAt_cobbDouglasMonopolyPayoff N C ρ r α β hu hm).deriv
  have hev1 : ∀ᶠ z in 𝓝 u, deriv (cobbDouglasMonopolyPayoff N C ρ r α β) z = K * z ^ (- m) := by
    filter_upwards [lt_mem_nhds hu] with z hz using
      (hasDerivAt_cobbDouglasMonopolyPayoff N C ρ r α β hz hm).deriv
  have h2 : deriv (deriv (cobbDouglasMonopolyPayoff N C ρ r α β)) u = K * (- m * u ^ (- m - 1)) :=
    (((hasDerivAt_cobbDouglasOwn_deriv m hu).const_mul K).congr_of_eventuallyEq hev1).deriv
  rw [marginalUtilityElasticity_apply, h1, h2, rpow_neg_q_eq_mul hu m]
  field_simp [hK, hu.ne', (Real.rpow_pos_of_pos hu (- m - 1)).ne']
/-- Competition Index for Cobb-Douglas preferences ($N \ne 0, u \ne 0$):
$\mathrm{CI} = \frac{N - 1}{N}\left(\frac{-1 + \frac{1 - \beta}{1 - \alpha}}
{-\alpha + (N - 1)(1 - \beta)}\right) = \mathrm{competitionIndexCobbDouglas}\,N\,\alpha\,\beta$. -/
theorem cobbDouglas_competitionIndex {N : ℕ} (hN : N ≠ 0) {α β u : ℝ} (hα : α ≠ 1) (hu : u ≠ 0) :
    competitionIndex N (fun z ↦ cobbDouglasEta1 N α β * z) (fun z ↦ cobbDouglasEta2 N α β * z) u =
      (((N : ℝ) - 1) / (N : ℝ)) * ((- 1 + (1 - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β))) ∧
    competitionIndex N (fun z ↦ cobbDouglasEta1 N α β * z) (fun z ↦ cobbDouglasEta2 N α β * z) u =
      competitionIndexCobbDouglas N α β := by
  have h1 : competitionIndex N (fun z ↦ cobbDouglasEta1 N α β * z)
      (fun z ↦ cobbDouglasEta2 N α β * z) u = (((N : ℝ) - 1) / (N : ℝ)) *
        ((- 1 + (1 - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β))) := by
    rw [competitionIndex_eq hN _ _ hu, cobbDouglasEta1_apply, cobbDouglasEta2_apply,
      show (- 1 / (- α + ((N : ℝ) - 1) * (1 - β)) * u -
          - ((1 - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β)) * u) / u =
        ((- 1 + (1 - β) / (1 - α)) / (- α + ((N : ℝ) - 1) * (1 - β))) * (u / u) by ring,
      div_self hu, mul_one]
  exact ⟨h1, by rw [h1, competitionIndexCobbDouglas_apply,
    show - 1 + (1 - β) / (1 - α) = (α - β) / (1 - α) by field_simp [sub_ne_zero.mpr hα.symm]; ring]⟩
/-- Exact repaired duopoly ($N = 2$) Competition Index for Cobb-Douglas preferences:
$\mathrm{CI} = \frac{1}{2}\frac{\beta - \alpha}{(1 - \alpha)(\alpha + \beta - 1)}$. -/
theorem competitionIndexCobbDouglas_two (α β : ℝ) : competitionIndexCobbDouglas 2 α β =
      (1 / 2 : ℝ) * ((β - α) / ((1 - α) * (α + β - 1))) := by
  rw [competitionIndexCobbDouglas_apply, div_div, show (α - β : ℝ) = - (β - α) by ring,
    show (1 - α) * (- α + ((2 : ℕ) - 1) * (1 - β)) = - ((1 - α) * (α + β - 1)) by push_cast; ring,
    neg_div_neg_eq]; push_cast; ring
/-- Printed duopoly ($N = 2$) Competition Index
$\mathrm{CI}_{\mathrm{printed}} = \frac{1}{2}\frac{\beta - \alpha}{\alpha + \beta - 1}$, which omits
$(1 - \alpha)^{-1}$. -/
noncomputable def cobbDouglasDuopolyCIPrinted (α β : ℝ) : ℝ := (1 / 2 : ℝ) * ((β - α) / (α + β - 1))
theorem cobbDouglasDuopolyCIPrinted_def (α β : ℝ) :
    cobbDouglasDuopolyCIPrinted α β = (1 / 2 : ℝ) * ((β - α) / (α + β - 1)) := by rfl
/-- Counterexample demonstrating the duopoly Competition Index discrepancy at $N = 2, \alpha = 3/4,
\beta = 1/2, u = 1$ (and sign reversal at $\alpha = 2, \beta = 3$). -/
theorem cobbDouglas_duopoly_ci_printed_counterexample :
    let L₀ := cobbDouglasUtility (3 / 4) (1 / 2) (0 : Fin 2)
    (- (3 / 4 : ℝ) + ((2 : ℕ) - 1) * (1 - (1 / 2 : ℝ)) < 0) ∧
      IsIncreasingConcaveInOwn L₀ (0 : Fin 2) (symmetricProfile 2 1) ∧
      symmetricOwnRiskIndex 2 L₀ (0 : Fin 2) 1 = 4 ∧
      competitionIndexCobbDouglas 2 (3 / 4) (1 / 2) = - 2 ∧
      cobbDouglasDuopolyCIPrinted (3 / 4) (1 / 2) = - 1 / 2 ∧
      competitionIndexCobbDouglas 2 (3 / 4) (1 / 2) ≠ cobbDouglasDuopolyCIPrinted (3 / 4) (1 / 2) ∧
      competitionIndexCobbDouglas 2 2 3 = - 1 / 8 ∧ cobbDouglasDuopolyCIPrinted 2 3 = 1 / 8 := by
  dsimp only
  have hu_sym : (0 : ℝ) < symmetricProfile 2 1 (0 : Fin 2) := by simp
  have hm := hasDerivAt_cobbDouglasOwn_nhds (by norm_num : (3 / 4 : ℝ) ≠ 1) hu_sym
  have hinc : IsIncreasingConcaveInOwn
      (cobbDouglasUtility (3 / 4) (1 / 2) (0 : Fin 2)) (0 : Fin 2) (symmetricProfile 2 1) := by
    rw [isIncreasingConcaveInOwn_iff, cobbDouglasUtility_def,
      partialU_multiplicativeUtility_self (cobbDouglasExt (1 / 2)) (0 : Fin 2)
        (symmetricProfile 2 1) hm.self_of_nhds,
      partialUU_multiplicativeUtility_self (cobbDouglasExt (1 / 2)) (0 : Fin 2)
        (symmetricProfile 2 1) hm (hasDerivAt_cobbDouglasOwn_deriv (3 / 4) hu_sym)]
    simp [cobbDouglasExt_apply]
  have he1 : symmetricOwnRiskIndex 2
      (cobbDouglasUtility (3 / 4) (1 / 2) (0 : Fin 2)) (0 : Fin 2) 1 = 4 := by
    rw [cobbDouglas_e1_eq (by norm_num) (0 : Fin 2) zero_lt_one, cobbDouglasEta1_apply]
    push_cast; norm_num
  refine ⟨by push_cast; norm_num, hinc, he1, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [competitionIndexCobbDouglas_two, cobbDouglasDuopolyCIPrinted_def]; norm_num)
/-- For $0 < \alpha < 1$ and $\alpha + \beta > 1$, $\mathrm{CI} > 0 \iff \beta > \alpha$. -/
theorem competitionIndexCobbDouglas_two_pos_iff {α β : ℝ} (hα : α < 1) (hαβ : 1 < α + β) :
    0 < competitionIndexCobbDouglas 2 α β ↔ α < β := by
  rw [competitionIndexCobbDouglas_two]
  have hden : 0 < (1 - α) * (α + β - 1) := mul_pos (sub_pos.mpr hα) (sub_pos.mpr hαβ)
  refine ⟨fun h ↦ ?_, fun h ↦ by have := div_pos (sub_pos.mpr h) hden; linarith⟩
  have h2 : 0 < β - α := (div_pos_iff_of_pos_right hden).mp (by linarith); linarith
/-- For $0 < \alpha < 1$ and $\alpha + \beta > 1$, $\mathrm{CI} < 0 \iff \beta < \alpha$. -/
theorem competitionIndexCobbDouglas_two_neg_iff {α β : ℝ} (hα : α < 1) (hαβ : 1 < α + β) :
    competitionIndexCobbDouglas 2 α β < 0 ↔ β < α := by
  rw [competitionIndexCobbDouglas_two]
  have hden : 0 < (1 - α) * (α + β - 1) := mul_pos (sub_pos.mpr hα) (sub_pos.mpr hαβ)
  refine ⟨fun h ↦ ?_, fun h ↦ by have := div_neg_of_neg_of_pos (sub_neg.mpr h) hden; linarith⟩
  rcases div_neg_iff.mp (by linarith : (β - α) / ((1 - α) * (α + β - 1)) < 0) with
    ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> linarith
/-- Derivative of `competitionIndexCobbDouglas 2 α β` with respect to $\beta$:
$\frac{\partial \mathrm{CI}}{\partial \beta} =
\frac{2\alpha - 1}{2(1 - \alpha)(\alpha + \beta - 1)^2}$. -/
theorem hasDerivAt_competitionIndexCobbDouglas_two_beta {α β : ℝ} (hα : α ≠ 1)
    (hαβ : α + β - 1 ≠ 0) : HasDerivAt (fun b ↦ competitionIndexCobbDouglas 2 α b)
      ((2 * α - 1) / (2 * (1 - α) * (α + β - 1) ^ 2)) β := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hfun : (fun b ↦ competitionIndexCobbDouglas 2 α b) =
      fun b ↦ (1 / (2 * (1 - α))) * ((b - α) / (α + b - 1)) := by
    ext b; rw [competitionIndexCobbDouglas_two]; field_simp [h1α]
  rw [hfun]
  have hden : HasDerivAt (fun b ↦ α + b - 1) 1 β := by
    rw [show (fun b ↦ α + b - 1) = fun b ↦ b + (α - 1) by ext b; ring]
    exact (hasDerivAt_id β).add_const (α - 1)
  exact (((hasDerivAt_id β).sub_const α).div hden hαβ |>.const_mul
    (1 / (2 * (1 - α)))).congr_deriv (by dsimp only [id]; field_simp [h1α, hαβ]; ring)
/-- When $1/2 < \alpha < 1$ and $\alpha + \beta > 1$, the derivative with respect to $\beta$ is
strictly positive. -/
theorem deriv_competitionIndexCobbDouglas_two_beta_pos {α β : ℝ} (hα_half : 1 / 2 < α)
    (hα1 : α < 1) (hαβ : 1 < α + β) : 0 < deriv (fun b ↦ competitionIndexCobbDouglas 2 α b) β := by
  have h2 : α + β - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hαβ)
  rw [(hasDerivAt_competitionIndexCobbDouglas_two_beta hα1.ne h2).deriv]
  have : 0 < 2 * α - 1 := by linarith
  have : 0 < 1 - α := sub_pos.mpr hα1
  have : 0 < (α + β - 1) ^ 2 := sq_pos_of_ne_zero h2
  positivity
/-- When $1/2 < \alpha < 1$, `competitionIndexCobbDouglas 2 α β` is strictly increasing in $\beta$
on $(1 - \alpha, \infty)$. -/
theorem competitionIndexCobbDouglas_two_strictMono_beta {α β₁ β₂ : ℝ} (hα_half : 1 / 2 < α)
    (hα1 : α < 1) (hβ₁ : 1 - α < β₁) (hβ : β₁ < β₂) :
    competitionIndexCobbDouglas 2 α β₁ < competitionIndexCobbDouglas 2 α β₂ := by
  rw [competitionIndexCobbDouglas_two, competitionIndexCobbDouglas_two]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hprod1 : 0 < (1 - α) * (α + β₁ - 1) := mul_pos h1α (by linarith)
  have hprod2 : 0 < (1 - α) * (α + β₂ - 1) := mul_pos h1α (by linarith)
  have hlt : (β₁ - α) / ((1 - α) * (α + β₁ - 1)) < (β₂ - α) / ((1 - α) * (α + β₂ - 1)) := by
    rw [div_lt_div_iff₀ hprod1 hprod2]
    have hpos : 0 < (1 - α) * (2 * α - 1) * (β₂ - β₁) :=
      mul_pos (mul_pos h1α (by linarith)) (sub_pos.mpr hβ)
    linarith [show (β₂ - α) * ((1 - α) * (α + β₁ - 1)) - (β₁ - α) * ((1 - α) * (α + β₂ - 1)) =
      (1 - α) * (2 * α - 1) * (β₂ - β₁) by ring]
  linarith
end Papers.arxiv_2407_20810
