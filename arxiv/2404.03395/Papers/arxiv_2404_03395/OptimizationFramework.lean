module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2404_03395.SystemModel
public import TauCeti.Probability.Distributions.Gamma.Quantile

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Section IV-A Optimization Framework, Bisection Search, and Concave Examples

This module formalizes Section IV-A of `arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure
Transmission Without Eavesdroppers' Instantaneous CSI*).

## Main declarations

- `Papers.arxiv_2404_03395.approxOutageProb_le_iff`,
  `Papers.arxiv_2404_03395.isMinOn_approxOutageProb_iff_isMaxOn_regularizedGamma`: order and
  optimality equivalence between (P1) and (P3).
- `Papers.arxiv_2404_03395.IsFeasibleP31`, `Papers.arxiv_2404_03395.isMaxOn_P3_iff_isMaxOn_P31`,
  `Papers.arxiv_2404_03395.isMinOn_P1_iff_isMaxOn_P31`,
  `Papers.arxiv_2404_03395.sSup_P31_eq_sSup_P3`: epigraph slack reformulation (P3.1) and exact
  equivalence with (P3) and (P1).
- `Papers.arxiv_2404_03395.regularizedGamma_ge_iff_inverseRegularizedGamma_le`,
  `Papers.arxiv_2404_03395.gammaShape_regularizedGamma_ge_iff`, boundary lemmas at `0` and `1`:
  equivalence between constraints (24b) and (25) via `TauCeti.inverseRegularizedGamma`.
- `Papers.arxiv_2404_03395.approxFeasibilityGap`, `Papers.arxiv_2404_03395.feasibilityObj`,
  `Papers.arxiv_2404_03395.approxFeasibilityGap_eq_feasibilityObj_div`, and sign equivalences:
  the linearized feasibility gap (P3.4), the polynomial-gain objective $f_3$ of (P3.5), and the
  denominator transformation of Eq. (30).
- `Papers.arxiv_2404_03395.IsFeasibleP32`, `Papers.arxiv_2404_03395.optValP32`,
  `Papers.arxiv_2404_03395.IsFeasibleP33`,
  `Papers.arxiv_2404_03395.le_optValP32_of_isFeasibleP33`,
  `Papers.arxiv_2404_03395.optValP32_le_of_not_isFeasibleP33`,
  `Papers.arxiv_2404_03395.exists_isMaxOn_P32`: linearized problem (P3.2), bracketing by
  (P3.3) feasibility, compactness attainment, antitonicity, and repaired `= 0` boundary lemma.
- `Papers.arxiv_2404_03395.bisectStep`, `Papers.arxiv_2404_03395.bisectState`,
  `Papers.arxiv_2404_03395.tendsto_bisectState_optValP32`, and `bisect_p32_nonvacuity_witness`:
  Algorithm 1 convergence to `optValP32` and concrete `N = 2, M = 2` non-vacuity witness.
- `Papers.arxiv_2404_03395.example1Obj`, `Papers.arxiv_2404_03395.example2Obj`,
  `Papers.arxiv_2404_03395.concaveOn_example1Obj`,
  `Papers.arxiv_2404_03395.concaveOn_example2Obj`: concavity of the linearized subproblems in
  Examples 1 and 2.

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section IV, Eq. (23): equivalence of (P1) and (P3).
  - Section IV-A, Eqs. (24a)–(25): equivalence of (P3) and (P3.1) and equivalence of
    $\gamma(f_1, f_2) \ge \varepsilon$ with $f_2 \ge \gamma^{-1}(\varepsilon, f_1)$.
  - Section IV-A, Eqs. (27)–(29): linearized problem (P3.2), feasibility problem (P3.3), and
    gap maximization (P3.4).
  - Section IV-A, Algorithm 1: bisection over $\varepsilon \in [0, 1]$ solving (P3.2).
  - Section IV-A, Examples 1–2: concavity of the 1D and 2D (P3.4) objectives.
  - Section IV-B, Eqs. (30)–(32): quotient identity relating (P3.4) and $f_3$ in (P3.5).

## Formalization Notes

- In Section IV-A (line 498) and Section IV-B (line 572), the text states that if the optimal
  value of (P3.4) or (P3.5) is not larger than zero (`≤ 0`), then (P3.3) is infeasible. Because
  constraint (27b) in (P3.3) is non-strict ($f_2 \ge \kappa(\varepsilon) f_1 + \rho(\varepsilon)$)
  and the feasible region is compact and nonempty with continuous objective, an optimal value of
  `0` is attained by a feasible $(\mathbf{w}, \mathbf{x})$, so (P3.3) is feasible when the
  optimum is `0` and infeasible iff the optimum is strictly negative (`< 0`, matching Algorithm 1
  line 514).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03395

open Filter Real Set
open scoped BigOperators Topology

/-! ### Reformulations (P1) ↔ (P3) and quantile equivalence -/

/-- Minimizing the approximated secrecy outage probability is order-equivalent to maximizing the
regularized lower incomplete gamma value. -/
theorem approxOutageProb_le_iff {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w w' : EuclideanSpace ℂ (Fin N))
    (x x' : EuclideanSpace ℝ (Fin N)) :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x' ≤
        approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ↔
      TauCeti.regularizedGamma (gammaShape K beta lam theta w x)
          (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) ≤
        TauCeti.regularizedGamma (gammaShape K beta lam theta w' x')
          (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w' x') := by
  simp only [approxOutageProb_def, sub_le_sub_iff_left]

/-- A pair is a minimizer of the approximated secrecy outage probability on a feasible set iff it
is a maximizer of the regularized lower incomplete gamma value on that set. -/
theorem isMinOn_approxOutageProb_iff_isMaxOn_regularizedGamma {N M : ℕ}
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    IsMinOn (fun q ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2) S p ↔
      IsMaxOn (fun q ↦ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)) S p := by
  constructor <;> intro h q hq
  · exact (approxOutageProb_le_iff Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 p.1 q.2 p.2).1
      (h hq)
  · exact (approxOutageProb_le_iff Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 p.1 q.2 p.2).2
      (h hq)

/-- Galois equivalence between the regularized gamma lower bound and the inverse regularized gamma
threshold for positive shape and interior level `eps ∈ Ioo 0 1`. -/
theorem regularizedGamma_ge_iff_inverseRegularizedGamma_le {f1 f2 eps : ℝ} (hf1 : 0 < f1)
    (heps : eps ∈ Ioo (0 : ℝ) 1) :
    eps ≤ TauCeti.regularizedGamma f1 f2 ↔ TauCeti.inverseRegularizedGamma f1 eps ≤ f2 :=
  (TauCeti.inverseRegularizedGamma_le_iff hf1 heps).symm

/-- Specialization of the quantile equivalence to the moment-matched Gamma parameters `gammaShape`
and `gammaArg` for `1 ≤ M`, `0 ≤ K i`, `0 < beta i`, and `eps ∈ Ioo 0 1`. -/
theorem gammaShape_regularizedGamma_ge_iff {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    {eps : ℝ} (heps : eps ∈ Ioo (0 : ℝ) 1) :
    eps ≤ TauCeti.regularizedGamma (gammaShape K beta lam theta w x)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x) ↔
      TauCeti.inverseRegularizedGamma (gammaShape K beta lam theta w x) eps ≤
        gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x :=
  regularizedGamma_ge_iff_inverseRegularizedGamma_le (gammaShape_pos hM hK hb lam theta w x) heps

/-- At `eps = 0`, `0 ≤ TauCeti.regularizedGamma f1 f2` always holds regardless of `f2`. -/
theorem zero_le_regularizedGamma (f1 f2 : ℝ) : 0 ≤ TauCeti.regularizedGamma f1 f2 :=
  TauCeti.regularizedGamma_nonneg f1 f2

/-- At `eps = 0`, `TauCeti.inverseRegularizedGamma f1 0 ≤ f2` reduces to `0 ≤ f2`. -/
theorem inverseRegularizedGamma_zero_le_iff (f1 f2 : ℝ) :
    TauCeti.inverseRegularizedGamma f1 0 ≤ f2 ↔ 0 ≤ f2 := by
  rw [TauCeti.inverseRegularizedGamma_eq_zero_of_nonpos_right f1 le_rfl]

/-- For `eps ∈ Ico 0 1`, `0 < f1`, and nonnegative `0 ≤ f2`, the regularized gamma bound is
equivalent to the inverse gamma bound. -/
theorem regularizedGamma_ge_iff_of_mem_Ico {f1 f2 eps : ℝ} (hf1 : 0 < f1) (hf2 : 0 ≤ f2)
    (heps : eps ∈ Ico (0 : ℝ) 1) :
    eps ≤ TauCeti.regularizedGamma f1 f2 ↔ TauCeti.inverseRegularizedGamma f1 eps ≤ f2 := by
  rcases eq_or_lt_of_le heps.1 with rfl | hpos
  · simp [zero_le_regularizedGamma, hf2]
  · exact regularizedGamma_ge_iff_inverseRegularizedGamma_le hf1 ⟨hpos, heps.2⟩

/-- At `eps = 1`, `1 ≤ TauCeti.regularizedGamma f1 f2` never holds for finite `f1, f2`. -/
theorem not_one_le_regularizedGamma (f1 f2 : ℝ) : ¬ 1 ≤ TauCeti.regularizedGamma f1 f2 :=
  not_le_of_gt (TauCeti.regularizedGamma_lt_one f1 f2)

/-- For any `f1, f2 : ℝ`, `TauCeti.regularizedGamma f1 f2` lies in `[0, 1)`. -/
theorem regularizedGamma_mem_Ico (f1 f2 : ℝ) :
    TauCeti.regularizedGamma f1 f2 ∈ Ico (0 : ℝ) 1 :=
  ⟨TauCeti.regularizedGamma_nonneg f1 f2, TauCeti.regularizedGamma_lt_one f1 f2⟩

/-- The regularized gamma feasibility condition `eps ≤ regularizedGamma f1 f2` is antitone in
`eps`. -/
theorem regularizedGamma_ge_antitone (f1 f2 : ℝ) :
    Antitone (fun eps : ℝ ↦ eps ≤ TauCeti.regularizedGamma f1 f2) :=
  fun _ _ hle h ↦ hle.trans h

/-- Feasibility predicate for the epigraph slack reformulation `(P3.1)` (Eqs. (24a)–(24c)) over
a feasible domain `S` for `(w, x)`. -/
def IsFeasibleP31 {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ)
    (theta : Fin M → ℝ) (S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (q : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) : Prop :=
  q.1 ∈ S ∧
    q.2 ≤ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1.1 q.1.2)
      (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1.1 q.1.2)

/-- Membership unfolding of `IsFeasibleP31`. -/
@[simp, grind =]
theorem isFeasibleP31_iff {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (q : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) :
    IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q ↔
      q.1 ∈ S ∧
        q.2 ≤ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1.1 q.1.2)
          (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1.1 q.1.2) :=
  Iff.rfl

/-- Quantile equivalence for `(P3.1)` constraint (24b) ↔ (25) on `q.2 ∈ Ico 0 1` when
`0 ≤ gammaArg`. -/
theorem isFeasibleP31_iff_inverseRegularizedGamma_le {N M : ℕ} (hM : 0 < M)
    {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)))
    {q : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ}
    (hq2 : q.2 ∈ Ico (0 : ℝ) 1)
    (harg : 0 ≤ gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1.1 q.1.2) :
    IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q ↔
      q.1 ∈ S ∧
        TauCeti.inverseRegularizedGamma (gammaShape K beta lam theta q.1.1 q.1.2) q.2 ≤
          gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1.1 q.1.2 := by
  simp only [isFeasibleP31_iff]
  exact and_congr_right fun _ ↦
    regularizedGamma_ge_iff_of_mem_Ico (gammaShape_pos hM hK hb lam theta q.1.1 q.1.2) harg hq2

/-- A point `p` maximizes `(P3)` on `S` iff `(p, γ(f₁(p), f₂(p)))` maximizes the slack `ε` in
`(P3.1)`. -/
theorem isMaxOn_P3_iff_isMaxOn_P31 {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    IsMaxOn (fun q ↦ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)) S p ↔
      IsMaxOn Prod.snd {q | IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q}
        (p, TauCeti.regularizedGamma (gammaShape K beta lam theta p.1 p.2)
          (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2)) := by
  constructor
  · intro hmax q hq
    exact hq.2.trans (hmax hq.1)
  · intro hmax q hq
    exact @hmax (q, TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
      (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)) ⟨hq, le_rfl⟩

/-- Complete maximizer equivalence between `(P3.1)` and `(P3)`: any maximizer `(p, eps)` of `(P3.1)`
satisfies `eps = γ(f₁(p), f₂(p))` and `p` maximizes `(P3)`. -/
theorem isMaxOn_P31_iff {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) (eps : ℝ) :
    (IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S (p, eps) ∧
      IsMaxOn Prod.snd {q | IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q}
        (p, eps)) ↔
      p ∈ S ∧
        eps = TauCeti.regularizedGamma (gammaShape K beta lam theta p.1 p.2)
          (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ∧
        IsMaxOn (fun q ↦ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
          (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)) S p := by
  constructor
  · rintro ⟨⟨hpS, heps_le⟩, hmax⟩
    have hge : TauCeti.regularizedGamma (gammaShape K beta lam theta p.1 p.2)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ≤ eps :=
      @hmax (p, TauCeti.regularizedGamma (gammaShape K beta lam theta p.1 p.2)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2)) ⟨hpS, le_rfl⟩
    have heq : eps = TauCeti.regularizedGamma (gammaShape K beta lam theta p.1 p.2)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) :=
      le_antisymm heps_le hge
    refine ⟨hpS, heq, ?_⟩
    rw [isMaxOn_P3_iff_isMaxOn_P31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S p, ← heq]
    exact hmax
  · rintro ⟨hpS, rfl, hmax⟩
    refine ⟨⟨hpS, le_rfl⟩, ?_⟩
    exact (isMaxOn_P3_iff_isMaxOn_P31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S p).mp hmax

/-- Direct optimality equivalence `(P1) ↔ (P3.1)`. -/
theorem isMinOn_P1_iff_isMaxOn_P31 {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    IsMinOn (fun q ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2) S p ↔
      IsMaxOn Prod.snd {q | IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q}
        (p, TauCeti.regularizedGamma (gammaShape K beta lam theta p.1 p.2)
          (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2)) :=
  (isMinOn_approxOutageProb_iff_isMaxOn_regularizedGamma Pa sigmaSq Rs beta0 theta0 lam K beta
    theta S p).trans
    (isMaxOn_P3_iff_isMaxOn_P31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S p)

/-- Optimal value equivalence between `(P3.1)` and `(P3)` for any nonempty domain `S`. -/
theorem sSup_P31_eq_sSup_P3 {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    {S : Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N))} (hS : S.Nonempty) :
    sSup (Prod.snd '' {q | IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q}) =
      sSup ((fun q ↦ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
        (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)) '' S) := by
  have hBddP3 : BddAbove ((fun q ↦ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
      (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)) '' S) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact (TauCeti.regularizedGamma_lt_one _ _).le
  have hBddP31 : BddAbove (Prod.snd ''
      {q | IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2.trans (TauCeti.regularizedGamma_lt_one _ _).le
  obtain ⟨p₀, hp₀⟩ := hS
  let g₀ : ℝ := TauCeti.regularizedGamma (gammaShape K beta lam theta p₀.1 p₀.2)
    (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p₀.1 p₀.2)
  have hNeP31 : (Prod.snd ''
      {q | IsFeasibleP31 Pa sigmaSq Rs beta0 theta0 lam K beta theta S q}).Nonempty :=
    ⟨g₀, (p₀, g₀), ⟨hp₀, le_rfl⟩, rfl⟩
  have hNeP3 : ((fun q ↦ TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
      (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)) '' S).Nonempty :=
    ⟨_, ⟨p₀, hp₀, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hNeP31 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2.trans (le_csSup hBddP3 ⟨q.1, hq.1, rfl⟩)
  · refine csSup_le hNeP3 ?_
    rintro _ ⟨q, hq, rfl⟩
    let gq : ℝ := TauCeti.regularizedGamma (gammaShape K beta lam theta q.1 q.2)
      (gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1 q.2)
    exact le_csSup hBddP31 ⟨(q, gq), ⟨hq, le_rfl⟩, rfl⟩

/-! ### Linearized gap, `feasibilityObj`, and denominator reduction -/

/-- Linearized feasibility gap $f_2(\mathbf{w}, \mathbf{x}) - \kappa f_1(\mathbf{w}, \mathbf{x})
- \rho$. -/
def approxFeasibilityGap {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x -
    kappa * gammaShape K beta lam theta w x - rho

/-- Definitional unfolding of `approxFeasibilityGap`. -/
theorem approxFeasibilityGap_def {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x -
        kappa * gammaShape K beta lam theta w x - rho := rfl

/-- Scaled polynomial-gain feasibility objective $f_3(\mathbf{w}, \mathbf{x})$ obtained by
clearing the Gamma variance denominator. -/
def feasibilityObj {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i : Fin M, beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) *
      outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x -
    kappa *
      (∑ i : Fin M,
        beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) ^ 2 -
    rho *
      (∑ i : Fin M,
        (beta i / (K i + 1)) ^ 2 * (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1))

/-- Definitional unfolding of `feasibilityObj`. -/
theorem feasibilityObj_def {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      (∑ i : Fin M, beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) *
          outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x -
        kappa *
          (∑ i : Fin M,
            beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)) ^ 2 -
        rho *
          (∑ i : Fin M,
            (beta i / (K i + 1)) ^ 2 *
              (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) := rfl

/-- Quotient identity expressing `approxFeasibilityGap` as `feasibilityObj` divided by the
strictly positive Gamma variance denominator. -/
theorem approxFeasibilityGap_eq_feasibilityObj_div {N M : ℕ} (hM : 0 < M)
    {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x /
        (∑ i : Fin M,
          (beta i / (K i + 1)) ^ 2 *
            (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) := by
  have hden := gammaDenom_pos hM hK hb lam theta w x
  rw [approxFeasibilityGap_def, feasibilityObj_def]
  set A : ℝ := ∑ i : Fin M,
    beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1)
  set D : ℝ := ∑ i : Fin M,
    (beta i / (K i + 1)) ^ 2 * (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)
  set T : ℝ := outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x
  change A / D * T - kappa * (A ^ 2 / D) - rho = (A * T - kappa * A ^ 2 - rho * D) / D
  have hD : D ≠ 0 := hden.ne'
  field_simp [hD]

/-- Nonnegativity equivalence between `approxFeasibilityGap` and `feasibilityObj`. -/
theorem approxFeasibilityGap_nonneg_iff {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ↔
      0 ≤ feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x := by
  rw [approxFeasibilityGap_eq_feasibilityObj_div hM hK hb,
    le_div_iff₀ (gammaDenom_pos hM hK hb lam theta w x), zero_mul]

/-- Strict positivity equivalence between `approxFeasibilityGap` and `feasibilityObj`. -/
theorem approxFeasibilityGap_pos_iff {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ↔
      0 < feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x := by
  rw [approxFeasibilityGap_eq_feasibilityObj_div hM hK hb]
  exact div_pos_iff_of_pos_right (gammaDenom_pos hM hK hb lam theta w x)

/-- Strict negativity equivalence between `approxFeasibilityGap` and `feasibilityObj`. -/
theorem approxFeasibilityGap_neg_iff {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x < 0 ↔
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x < 0 := by
  rw [approxFeasibilityGap_eq_feasibilityObj_div hM hK hb,
    div_lt_iff₀ (gammaDenom_pos hM hK hb lam theta w x), zero_mul]

/-- `approxFeasibilityGap` is antitone in the linear model parameters `(kappa, rho)`. -/
theorem approxFeasibilityGap_le_of_le {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    {kappa₁ kappa₂ rho₁ rho₂ : ℝ} (hk : kappa₁ ≤ kappa₂) (hr : rho₁ ≤ rho₂)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    approxFeasibilityGap kappa₂ rho₂ Pa sigmaSq Rs beta0 theta0 lam K beta theta w x ≤
      approxFeasibilityGap kappa₁ rho₁ Pa sigmaSq Rs beta0 theta0 lam K beta theta w x := by
  simp only [approxFeasibilityGap_def]
  have hmul : kappa₁ * gammaShape K beta lam theta w x ≤
      kappa₂ * gammaShape K beta lam theta w x :=
    mul_le_mul_of_nonneg_right hk (gammaShape_pos hM hK hb lam theta w x).le
  linarith

/-! ### Continuity, compactness attainment, monotonicity, and boundary repair for (P3.3) -/

/-- Feasibility of the linearized subproblem for given parameters `kappa` and `rho`. -/
def IsFeasibleP33 {N M : ℕ} (L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) : Prop :=
  ∃ (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)),
    ‖w‖ = 1 ∧ x ∈ movingRegion L dMin ∧
      0 ≤ approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x

/-- Equivalence between `IsFeasibleP33` and nonnegativity of `feasibilityObj` at some feasible
pair. -/
theorem isFeasibleP33_iff_exists_feasibilityObj {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    IsFeasibleP33 (N := N) L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ↔
      ∃ (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)),
        ‖w‖ = 1 ∧ x ∈ movingRegion L dMin ∧
          0 ≤ feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta w x := by
  simp only [IsFeasibleP33, approxFeasibilityGap_nonneg_iff hM hK hb]

private theorem continuous_steeringVec_apply {N : ℕ} (lam angle : ℝ) (n : Fin N) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ steeringVec lam angle x n) := by
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact (continuous_const.mul (PiLp.continuous_apply 2 _ n)).mul continuous_const

private theorem continuous_beamGain_steeringVec {N : ℕ} (lam angle : ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      beamGain (steeringVec lam angle p.2) p.1) := by
  refine (Continuous.norm (continuous_finsetSum _ fun n _ ↦ ?_)).pow 2
  exact ((continuous_steeringVec_apply lam angle n).comp continuous_snd).mul
    ((PiLp.continuous_apply 2 _ n).comp continuous_fst)

private theorem continuous_outageThreshold {N : ℕ} (Pa sigmaSq Rs beta0 lam theta0 : ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      outageThreshold Pa sigmaSq Rs beta0 lam theta0 p.1 p.2) := by
  have hmain : Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      beamGain (mainChannel beta0 lam theta0 p.2) p.1) := by
    refine (Continuous.norm (continuous_finsetSum _ fun n _ ↦ ?_)).pow 2
    exact (continuous_const.mul
      ((continuous_steeringVec_apply lam theta0 n).comp continuous_snd)).mul
      ((PiLp.continuous_apply 2 _ n).comp continuous_fst)
  exact continuous_const.mul
    ((((continuous_const.mul hmain).div_const _).add continuous_const).sub continuous_const)

private theorem continuous_eavesTotalPowerSum {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ)
    (theta : Fin M → ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      ∑ i : Fin M, beta i / (K i + 1) *
        (K i * beamGain (steeringVec lam (theta i) p.2) p.1 + 1)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((continuous_const.mul (continuous_beamGain_steeringVec lam (theta i))).add continuous_const)

private theorem continuous_gammaDenom {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ)
    (theta : Fin M → ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec lam (theta i) p.2) p.1 + 1)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((continuous_const.mul (continuous_beamGain_steeringVec lam (theta i))).add continuous_const)

/-- Continuity of `feasibilityObj` on `EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_feasibilityObj {N M : ℕ} (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) := by
  have hs1 := continuous_eavesTotalPowerSum (N := N) K beta lam theta
  have hs2 := continuous_gammaDenom (N := N) K beta lam theta
  exact ((hs1.mul (continuous_outageThreshold Pa sigmaSq Rs beta0 lam theta0)).sub
    (continuous_const.mul (hs1.pow 2))).sub (continuous_const.mul hs2)

/-- Continuity of `approxFeasibilityGap` on `EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)`
when `1 ≤ M`, `0 ≤ K i`, and `0 < beta i`. -/
theorem continuous_approxFeasibilityGap {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) := by
  have hdiv : Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2 /
        ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) p.2) p.1 + 1)) :=
    (continuous_feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta).div
      (continuous_gammaDenom K beta lam theta)
      fun p ↦ (gammaDenom_pos hM hK hb lam theta p.1 p.2).ne'
  refine hdiv.congr fun p ↦ ?_
  exact (approxFeasibilityGap_eq_feasibilityObj_div hM hK hb kappa rho Pa sigmaSq Rs beta0
    theta0 lam theta p.1 p.2).symm

private theorem isCompact_feasibleDomain (N : ℕ) (L dMin : ℝ) :
    IsCompact {p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) |
      ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin} := by
  have : ProperSpace (EuclideanSpace ℂ (Fin N)) := FiniteDimensional.proper ℝ _
  have heq : {p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) |
      ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin} =
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ movingRegion L dMin := by
    ext ⟨w, x⟩; simp
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℂ (Fin N)) 1).prod (isCompact_movingRegion L dMin)

private theorem nonempty_feasibleDomain {N : ℕ} (hN : 0 < N) {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin ≤ L) :
    ({p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) |
      ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin}).Nonempty := by
  let i0 : Fin N := ⟨0, hN⟩
  let w0 : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 (fun i : Fin N ↦ if i = i0 then (1 : ℂ) else 0)
  have hw0sq : ‖w0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ)]
    have ht : ∀ i : Fin N, ‖w0 i‖ ^ 2 = if i = i0 then (1 : ℝ) else 0 := fun i ↦ by
      change ‖if i = i0 then (1 : ℂ) else 0‖ ^ 2 = if i = i0 then (1 : ℝ) else 0
      split_ifs <;> simp
    simp_rw [ht]; simp
  obtain ⟨x0, hx0⟩ := movingRegion_nonempty (N := N) hL
  exact ⟨(w0, x0), by nlinarith [norm_nonneg w0], hx0⟩

/-- Extreme-value attainment for `approxFeasibilityGap` over the compact feasible domain when
`0 < N`, `0 < M`, and `(N - 1) * dMin ≤ L`. -/
theorem exists_isMaxOn_approxFeasibilityGap {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    ∃ (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)),
      ‖w‖ = 1 ∧ x ∈ movingRegion L dMin ∧
        IsMaxOn (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2)
          {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin} (w, x) := by
  obtain ⟨⟨w, x⟩, ⟨hw, hx⟩, hmax⟩ := (isCompact_feasibleDomain N L dMin).exists_isMaxOn
    (nonempty_feasibleDomain hN hL) (continuous_approxFeasibilityGap hM hK hb kappa rho Pa sigmaSq
      Rs beta0 theta0 lam theta).continuousOn
  exact ⟨w, x, hw, hx, hmax⟩

/-- Extreme-value attainment for `feasibilityObj` over the compact feasible domain when `0 < N`
and `(N - 1) * dMin ≤ L`. -/
theorem exists_isMaxOn_feasibilityObj {N M : ℕ} (hN : 0 < N) {L dMin : ℝ}
    (hL : ((N : ℝ) - 1) * dMin ≤ L) (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) :
    ∃ (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)),
      ‖w‖ = 1 ∧ x ∈ movingRegion L dMin ∧
        IsMaxOn (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2)
          {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin} (w, x) := by
  obtain ⟨⟨w, x⟩, ⟨hw, hx⟩, hmax⟩ := (isCompact_feasibleDomain N L dMin).exists_isMaxOn
    (nonempty_feasibleDomain hN hL) (continuous_feasibilityObj kappa rho Pa sigmaSq Rs beta0
      theta0 lam K beta theta).continuousOn
  exact ⟨w, x, hw, hx, hmax⟩

private theorem exists_nonneg_iff_sSup_nonneg {α : Type*} [TopologicalSpace α]
    {S : Set α} (hSc : IsCompact S) (hSne : S.Nonempty) {f : α → ℝ} (hf : ContinuousOn f S) :
    (∃ p ∈ S, 0 ≤ f p) ↔ 0 ≤ sSup (f '' S) := by
  obtain ⟨p, hpS, hpmax⟩ := hSc.exists_isMaxOn hSne hf
  have hsup : sSup (f '' S) = f p := IsGreatest.csSup_eq
    ⟨mem_image_of_mem f hpS, by rintro _ ⟨q, hqS, rfl⟩; exact hpmax hqS⟩
  rw [hsup]
  exact ⟨fun ⟨q, hqS, hq0⟩ ↦ hq0.trans (hpmax hqS), fun h0 ↦ ⟨p, hpS, h0⟩⟩

/-- Characterization of feasibility of (P3.3) via the supremum of `approxFeasibilityGap` over
the compact feasible domain. -/
theorem isFeasibleP33_iff_sSup_approxFeasibilityGap_nonneg {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    IsFeasibleP33 (N := N) L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ↔
      0 ≤ sSup ((fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ''
          {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin}) := by
  have hiff := exists_nonneg_iff_sSup_nonneg (isCompact_feasibleDomain N L dMin)
    (nonempty_feasibleDomain hN hL) (continuous_approxFeasibilityGap hM hK hb kappa rho Pa sigmaSq
      Rs beta0 theta0 lam theta).continuousOn
  rw [← hiff]
  exact ⟨fun ⟨w, x, hw, hx, hg⟩ ↦ ⟨(w, x), ⟨hw, hx⟩, hg⟩,
    fun ⟨⟨w, x⟩, ⟨hw, hx⟩, hg⟩ ↦ ⟨w, x, hw, hx, hg⟩⟩

/-- Characterization of feasibility of (P3.3) via the supremum of `feasibilityObj` over the
compact feasible domain. -/
theorem isFeasibleP33_iff_sSup_feasibilityObj_nonneg {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    IsFeasibleP33 (N := N) L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ↔
      0 ≤ sSup ((fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ''
          {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin}) := by
  have hiff := exists_nonneg_iff_sSup_nonneg (isCompact_feasibleDomain N L dMin)
    (nonempty_feasibleDomain hN hL) (continuous_feasibilityObj kappa rho Pa sigmaSq Rs beta0
      theta0 lam K beta theta).continuousOn
  rw [← hiff, isFeasibleP33_iff_exists_feasibilityObj hM hK hb]
  exact ⟨fun ⟨w, x, hw, hx, hf⟩ ↦ ⟨(w, x), ⟨hw, hx⟩, hf⟩,
    fun ⟨⟨w, x⟩, ⟨hw, hx⟩, hf⟩ ↦ ⟨w, x, hw, hx, hf⟩⟩

/-- Repaired boundary case: when the optimal value of (P3.4) equals `0`, (P3.3) is feasible
because the compact feasible domain attains the maximum `0`. -/
theorem isFeasibleP33_of_sSup_approxFeasibilityGap_eq_zero {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (hzero : sSup ((fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ''
        {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin}) = 0) :
    IsFeasibleP33 (N := N) L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta :=
  (isFeasibleP33_iff_sSup_approxFeasibilityGap_nonneg hN hM hL hK hb kappa rho Pa sigmaSq Rs beta0
    theta0 lam theta).2 hzero.ge

/-- Repaired boundary case: when the optimal value of (P3.5) equals `0`, (P3.3) is feasible. -/
theorem isFeasibleP33_of_sSup_feasibilityObj_eq_zero {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (hzero : sSup ((fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ''
        {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin}) = 0) :
    IsFeasibleP33 (N := N) L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta :=
  (isFeasibleP33_iff_sSup_feasibilityObj_nonneg hN hM hL hK hb kappa rho Pa sigmaSq Rs beta0
    theta0 lam theta).2 hzero.ge

/-- Infeasibility characterization: (P3.3) is infeasible iff the optimal value of (P3.4) is
strictly negative. -/
theorem not_isFeasibleP33_iff_sSup_approxFeasibilityGap_lt_zero {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    ¬ IsFeasibleP33 (N := N) L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ↔
      sSup ((fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        approxFeasibilityGap kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ''
          {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin}) < 0 := by
  rw [isFeasibleP33_iff_sSup_approxFeasibilityGap_nonneg hN hM hL hK hb, not_le]

/-- Infeasibility characterization: (P3.3) is infeasible iff the optimal value of (P3.5) is
strictly negative. -/
theorem not_isFeasibleP33_iff_sSup_feasibilityObj_lt_zero {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) {L dMin : ℝ} (hL : ((N : ℝ) - 1) * dMin ≤ L) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (kappa rho Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    ¬ IsFeasibleP33 (N := N) L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ↔
      sSup ((fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        feasibilityObj kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) ''
          {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin}) < 0 := by
  rw [isFeasibleP33_iff_sSup_feasibilityObj_nonneg hN hM hL hK hb, not_le]

/-- When `kappa` and `rho` are monotone in `eps`, feasibility of (P3.3) is antitone in `eps`. -/
theorem antitone_isFeasibleP33 {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) {kappa rho : ℝ → ℝ}
    (hk : Monotone kappa) (hr : Monotone rho)
    (L dMin Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ) :
    Antitone (fun eps : ℝ ↦
      IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
        K beta theta) := by
  intro e1 e2 he ⟨w, x, hw, hx, hg⟩
  exact ⟨w, x, hw, hx, hg.trans (approxFeasibilityGap_le_of_le hM hK hb (hk he) (hr he)
    Pa sigmaSq Rs beta0 theta0 lam theta w x)⟩

/-! ### Bisection search (Algorithm 1) -/

/-- One bisection step updating the search interval `[l, r]` according to predicate `P` at the
midpoint `(l + r) / 2`. -/
def bisectStep (P : ℝ → Prop) (lr : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if P ((lr.1 + lr.2) / 2) then ((lr.1 + lr.2) / 2, lr.2) else (lr.1, (lr.1 + lr.2) / 2)

/-- Bisection update when `P` holds at the midpoint. -/
theorem bisectStep_of_true {P : ℝ → Prop} {lr : ℝ × ℝ} (h : P ((lr.1 + lr.2) / 2)) :
    bisectStep P lr = ((lr.1 + lr.2) / 2, lr.2) := by
  classical
  simp [bisectStep, h]

/-- Bisection update when `P` fails at the midpoint. -/
theorem bisectStep_of_false {P : ℝ → Prop} {lr : ℝ × ℝ} (h : ¬ P ((lr.1 + lr.2) / 2)) :
    bisectStep P lr = (lr.1, (lr.1 + lr.2) / 2) := by
  classical
  simp [bisectStep, h]

/-- State `(eps_L, eps_R)` after `n` iterations of bisection initialized at `(0, 1)`. -/
def bisectState (P : ℝ → Prop) (n : ℕ) : ℝ × ℝ :=
  (bisectStep P)^[n] (0, 1)

/-- Initial bisection interval is `(0, 1)`. -/
@[simp]
theorem bisectState_zero (P : ℝ → Prop) : bisectState P 0 = (0, 1) := rfl

/-- Step recurrence for `bisectState`. -/
theorem bisectState_succ (P : ℝ → Prop) (n : ℕ) :
    bisectState P (n + 1) = bisectStep P (bisectState P n) :=
  Function.iterate_succ_apply' (bisectStep P) n (0, 1)

private theorem bisectState_rec {P : ℝ → Prop} (Q : ℝ × ℝ → Prop) (hinit : Q (0, 1))
    (htrue : ∀ lr, Q lr → P ((lr.1 + lr.2) / 2) → Q ((lr.1 + lr.2) / 2, lr.2))
    (hfalse : ∀ lr, Q lr → ¬ P ((lr.1 + lr.2) / 2) → Q (lr.1, (lr.1 + lr.2) / 2))
    (n : ℕ) : Q (bisectState P n) := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    rw [bisectState_succ]
    classical
    by_cases h : P (((bisectState P n).1 + (bisectState P n).2) / 2)
    · simpa only [bisectStep_of_true h] using htrue _ ih h
    · simpa only [bisectStep_of_false h] using hfalse _ ih h

/-- At every iteration `n`, the bisection endpoints satisfy `0 ≤ l ≤ r ≤ 1`. -/
theorem bisectState_bounds (P : ℝ → Prop) (n : ℕ) :
    0 ≤ (bisectState P n).1 ∧ (bisectState P n).1 ≤ (bisectState P n).2 ∧
      (bisectState P n).2 ≤ 1 :=
  bisectState_rec (fun lr ↦ 0 ≤ lr.1 ∧ lr.1 ≤ lr.2 ∧ lr.2 ≤ 1) (by norm_num)
    (fun _ h _ ↦ ⟨by linarith, by linarith, h.2.2⟩)
    (fun _ h _ ↦ ⟨h.1, by linarith, by linarith⟩) n

/-- The bisection interval width halves at every step: `r_n - l_n = (1 / 2) ^ n`. -/
theorem bisectState_width (P : ℝ → Prop) (n : ℕ) :
    (bisectState P n).2 - (bisectState P n).1 = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [bisectState_succ]
    classical
    by_cases h : P (((bisectState P n).1 + (bisectState P n).2) / 2)
    · rw [bisectStep_of_true h, pow_succ]; linarith
    · rw [bisectStep_of_false h, pow_succ]; linarith

/-- Whenever `P 0` holds, `P` holds at every lower endpoint `(bisectState P n).1`. -/
theorem bisectState_left_holds {P : ℝ → Prop} (h0 : P 0) (n : ℕ) : P (bisectState P n).1 :=
  bisectState_rec (fun lr ↦ P lr.1) h0 (fun _ _ hp ↦ hp) (fun _ h _ ↦ h) n

/-- Whenever `¬ P 1` holds, `P` fails at every upper endpoint `(bisectState P n).2`. -/
theorem bisectState_right_fails {P : ℝ → Prop} (h1 : ¬ P 1) (n : ℕ) : ¬ P (bisectState P n).2 :=
  bisectState_rec (fun lr ↦ ¬ P lr.2) h1 (fun _ h _ ↦ h) (fun _ _ hp ↦ hp) n

/-- The lower endpoint sequence `(bisectState P n).1` is monotone increasing. -/
theorem monotone_bisectState_fst (P : ℝ → Prop) : Monotone (fun n ↦ (bisectState P n).1) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [bisectState_succ]
  have hb := bisectState_bounds P n
  classical
  by_cases h : P (((bisectState P n).1 + (bisectState P n).2) / 2)
  · rw [bisectStep_of_true h]; linarith [hb.2.1]
  · rw [bisectStep_of_false h]

/-- The upper endpoint sequence `(bisectState P n).2` is antitone (monotone decreasing). -/
theorem antitone_bisectState_snd (P : ℝ → Prop) : Antitone (fun n ↦ (bisectState P n).2) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [bisectState_succ]
  have hb := bisectState_bounds P n
  classical
  by_cases h : P (((bisectState P n).1 + (bisectState P n).2) / 2)
  · rw [bisectStep_of_true h]
  · rw [bisectStep_of_false h]; linarith [hb.2.1]

/-- For an antitone predicate `P` with `P 0` and `¬ P 1`, the supremum `sSup {eps ∈ Icc 0 1 |
P eps}` is bracketed by `[(bisectState P n).1, (bisectState P n).2]` at every step `n`. -/
theorem bisectState_brackets_sSup {P : ℝ → Prop} (hanti : Antitone P) (h0 : P 0) (h1 : ¬ P 1)
    (n : ℕ) :
    (bisectState P n).1 ≤ sSup {eps ∈ Icc (0 : ℝ) 1 | P eps} ∧
      sSup {eps ∈ Icc (0 : ℝ) 1 | P eps} ≤ (bisectState P n).2 := by
  let S : Set ℝ := {eps ∈ Icc (0 : ℝ) 1 | P eps}
  have hb := bisectState_bounds P n
  refine ⟨le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨⟨hb.1, hb.2.1.trans hb.2.2⟩,
      bisectState_left_holds h0 n⟩,
    csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, h0⟩⟩ fun x hx ↦ ?_⟩
  by_contra hlt
  exact bisectState_right_fails h1 n (hanti (not_le.mp hlt).le hx.2)

/-- Convergence of the bisection lower endpoints to `sSup {eps ∈ Icc 0 1 | P eps}`. -/
theorem tendsto_bisectState_fst {P : ℝ → Prop} (hanti : Antitone P) (h0 : P 0) (h1 : ¬ P 1) :
    Tendsto (fun n ↦ (bisectState P n).1) atTop
      (𝓝 (sSup {eps ∈ Icc (0 : ℝ) 1 | P eps})) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlo : Tendsto (fun n : ℕ ↦ sSup {eps ∈ Icc (0 : ℝ) 1 | P eps} - (1 / 2 : ℝ) ^ n) atTop
      (𝓝 (sSup {eps ∈ Icc (0 : ℝ) 1 | P eps})) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_) fun n ↦
    (bisectState_brackets_sSup hanti h0 h1 n).1
  linarith [bisectState_brackets_sSup hanti h0 h1 n, bisectState_width P n]

/-- Convergence of the bisection upper endpoints to `sSup {eps ∈ Icc 0 1 | P eps}`. -/
theorem tendsto_bisectState_snd {P : ℝ → Prop} (hanti : Antitone P) (h0 : P 0) (h1 : ¬ P 1) :
    Tendsto (fun n ↦ (bisectState P n).2) atTop
      (𝓝 (sSup {eps ∈ Icc (0 : ℝ) 1 | P eps})) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum : Tendsto (fun n ↦ (bisectState P n).1 + (1 / 2 : ℝ) ^ n) atTop
      (𝓝 (sSup {eps ∈ Icc (0 : ℝ) 1 | P eps})) := by
    simpa only [add_zero] using (tendsto_bisectState_fst hanti h0 h1).add hpow
  exact hsum.congr fun n ↦ by linarith [bisectState_width P n]

/-- Convergence of the bisection midpoints `((bisectState P n).1 + (bisectState P n).2) / 2` to
`sSup {eps ∈ Icc 0 1 | P eps}`. -/
theorem tendsto_bisectState_midpoint {P : ℝ → Prop} (hanti : Antitone P) (h0 : P 0)
    (h1 : ¬ P 1) :
    Tendsto (fun n ↦ ((bisectState P n).1 + (bisectState P n).2) / 2) atTop
      (𝓝 (sSup {eps ∈ Icc (0 : ℝ) 1 | P eps})) := by
  have havg := ((tendsto_bisectState_fst hanti h0 h1).add
    (tendsto_bisectState_snd hanti h0 h1)).div_const 2
  have hhalf : (sSup {eps ∈ Icc (0 : ℝ) 1 | P eps} + sSup {eps ∈ Icc (0 : ℝ) 1 | P eps}) / 2 =
      sSup {eps ∈ Icc (0 : ℝ) 1 | P eps} := by ring
  rwa [hhalf] at havg

/-- Convergence of bisection midpoints when applied to `IsFeasibleP33` with monotone `kappa` and
`rho`. -/
theorem tendsto_bisectState_isFeasibleP33 {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) {kappa rho : ℝ → ℝ}
    (hk : Monotone kappa) (hr : Monotone rho)
    (L dMin Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (h0 : IsFeasibleP33 (N := N) L dMin (kappa 0) (rho 0) Pa sigmaSq Rs beta0 theta0 lam
      K beta theta)
    (h1 : ¬ IsFeasibleP33 (N := N) L dMin (kappa 1) (rho 1) Pa sigmaSq Rs beta0 theta0 lam
      K beta theta) :
    Tendsto (fun n ↦ ((bisectState (fun eps : ℝ ↦
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta) n).1 + (bisectState (fun eps : ℝ ↦
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta) n).2) / 2) atTop
      (𝓝 (sSup {eps ∈ Icc (0 : ℝ) 1 |
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta})) :=
  tendsto_bisectState_midpoint
    (antitone_isFeasibleP33 hM hK hb hk hr L dMin Pa sigmaSq Rs beta0 theta0 lam theta) h0 h1

/-! ### Linearized problem `(P3.2)`, optimality bracketing, attainment, and witness -/

/-- Feasibility predicate for the linearized epigraph problem `(P3.2)` (Eqs. (27a)–(27c)) over
`(w, x, ε)` with `ε ∈ [0, 1]`. -/
def IsFeasibleP32 {N M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (q : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) : Prop :=
  q.2 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1.1‖ = 1 ∧ q.1.2 ∈ movingRegion L dMin ∧
    kappa q.2 * gammaShape K beta lam theta q.1.1 q.1.2 + rho q.2 ≤
      gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1.1 q.1.2

/-- Membership unfolding of `IsFeasibleP32`. -/
@[simp, grind =]
theorem isFeasibleP32_iff {N M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (q : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) :
    IsFeasibleP32 L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta q ↔
      q.2 ∈ Icc (0 : ℝ) 1 ∧ ‖q.1.1‖ = 1 ∧ q.1.2 ∈ movingRegion L dMin ∧
        kappa q.2 * gammaShape K beta lam theta q.1.1 q.1.2 + rho q.2 ≤
          gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1.1 q.1.2 :=
  Iff.rfl

/-- Set of achievable `ε` values in `(P3.2)`. -/
def p32EpsSet (N : ℕ) {M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ) : Set ℝ :=
  Prod.snd '' {q : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ |
    IsFeasibleP32 L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta q}

/-- Membership in `p32EpsSet` reduces to `ε ∈ [0, 1]` and feasibility of `(P3.3)`. -/
theorem mem_p32EpsSet_iff {N M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    {eps : ℝ} :
    eps ∈ p32EpsSet N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ↔
      eps ∈ Icc (0 : ℝ) 1 ∧
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta := by
  constructor
  · rintro ⟨⟨⟨w, x⟩, e⟩, ⟨he, hw, hx, hle⟩, rfl⟩
    refine ⟨he, w, x, hw, hx, ?_⟩
    rw [approxFeasibilityGap_def]
    linarith
  · rintro ⟨he, w, x, hw, hx, hgap⟩
    refine ⟨((w, x), eps), ⟨he, hw, hx, ?_⟩, rfl⟩
    rw [approxFeasibilityGap_def] at hgap
    linarith

/-- Exact identification of `p32EpsSet` with `{eps ∈ Icc 0 1 | IsFeasibleP33 ... eps}`. -/
theorem p32EpsSet_eq (N : ℕ) {M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ) :
    p32EpsSet N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta =
      {eps ∈ Icc (0 : ℝ) 1 |
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta} := by
  ext eps
  exact mem_p32EpsSet_iff L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta

/-- Optimal objective value `ε*` of `(P3.2)`. -/
def optValP32 (N : ℕ) {M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ) : ℝ :=
  sSup (p32EpsSet N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta)

/-- `optValP32` equals the supremum of feasible `ε ∈ [0, 1]` for `(P3.3)`. -/
theorem optValP32_eq_sSup_isFeasibleP33 (N : ℕ) {M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ) :
    optValP32 N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta =
      sSup {eps ∈ Icc (0 : ℝ) 1 |
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta} := by
  rw [optValP32, p32EpsSet_eq]

/-- Line 491 lower bracket: if `(P3.3)` is feasible at `eps ∈ [0, 1]`, then `eps ≤ optValP32`. -/
theorem le_optValP32_of_isFeasibleP33 {N M : ℕ} (L dMin : ℝ) (kappa rho : ℝ → ℝ)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    {eps : ℝ} (heps : eps ∈ Icc (0 : ℝ) 1)
    (hfeas : IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
      K beta theta) :
    eps ≤ optValP32 N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta := by
  rw [optValP32_eq_sSup_isFeasibleP33]
  exact le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ⟨heps, hfeas⟩

/-- Line 491 upper bracket: if `(P3.3)` is infeasible at `eps` (under monotone `kappa, rho` and
feasibility at `0`), then `optValP32 ≤ eps`. -/
theorem optValP32_le_of_not_isFeasibleP33 {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) {kappa rho : ℝ → ℝ}
    (hk : Monotone kappa) (hr : Monotone rho)
    (L dMin Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (h0 : IsFeasibleP33 (N := N) L dMin (kappa 0) (rho 0) Pa sigmaSq Rs beta0 theta0 lam
      K beta theta)
    {eps : ℝ}
    (hinfeas : ¬ IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0
      theta0 lam K beta theta) :
    optValP32 N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta ≤ eps := by
  rw [optValP32_eq_sSup_isFeasibleP33]
  refine csSup_le ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩ fun e he ↦ ?_
  by_contra hlt
  exact hinfeas (antitone_isFeasibleP33 hM hK hb hk hr L dMin Pa sigmaSq Rs beta0 theta0 lam
    theta (not_le.mp hlt).le he.2)

/-- Algorithm 1 bisection convergence directly to `optValP32`. -/
theorem tendsto_bisectState_optValP32 {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) {kappa rho : ℝ → ℝ}
    (hk : Monotone kappa) (hr : Monotone rho)
    (L dMin Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (h0 : IsFeasibleP33 (N := N) L dMin (kappa 0) (rho 0) Pa sigmaSq Rs beta0 theta0 lam
      K beta theta)
    (h1 : ¬ IsFeasibleP33 (N := N) L dMin (kappa 1) (rho 1) Pa sigmaSq Rs beta0 theta0 lam
      K beta theta) :
    Tendsto (fun n ↦ ((bisectState (fun eps : ℝ ↦
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta) n).1 + (bisectState (fun eps : ℝ ↦
        IsFeasibleP33 (N := N) L dMin (kappa eps) (rho eps) Pa sigmaSq Rs beta0 theta0 lam
          K beta theta) n).2) / 2) atTop
      (𝓝 (optValP32 N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta)) := by
  rw [optValP32_eq_sSup_isFeasibleP33]
  exact tendsto_bisectState_isFeasibleP33 hM hK hb hk hr L dMin Pa sigmaSq Rs beta0 theta0 lam
    theta h0 h1

/-- Compactness attainment for `(P3.2)` when `kappa` and `rho` are continuous on `[0, 1]` and
`(P3.3)` is feasible at `0`. -/
theorem exists_isMaxOn_P32 {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) {kappa rho : ℝ → ℝ}
    (hk : ContinuousOn kappa (Icc (0 : ℝ) 1)) (hr : ContinuousOn rho (Icc (0 : ℝ) 1))
    (L dMin Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (h0 : IsFeasibleP33 (N := N) L dMin (kappa 0) (rho 0) Pa sigmaSq Rs beta0 theta0 lam
      K beta theta) :
    ∃ q : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ,
      IsFeasibleP32 L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta q ∧
      IsMaxOn Prod.snd
        {r | IsFeasibleP32 L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta r} q ∧
      q.2 = optValP32 N L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta := by
  let D : Set ((EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) :=
    {p | ‖p.1‖ = 1 ∧ p.2 ∈ movingRegion L dMin} ×ˢ Icc (0 : ℝ) 1
  let F : Set ((EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ) :=
    {r | IsFeasibleP32 L dMin kappa rho Pa sigmaSq Rs beta0 theta0 lam K beta theta r}
  have hD_comp : IsCompact D := (isCompact_feasibleDomain N L dMin).prod isCompact_Icc
  let g : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N)) × ℝ → ℝ := fun q ↦
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta q.1.1 q.1.2 -
      kappa q.2 * gammaShape K beta lam theta q.1.1 q.1.2 - rho q.2
  have hs1 := continuous_eavesTotalPowerSum (N := N) K beta lam theta
  have hden := continuous_gammaDenom (N := N) K beta lam theta
  have hshape : Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gammaShape K beta lam theta p.1 p.2) :=
    ((hs1.pow 2).div hden fun p ↦ (gammaDenom_pos hM hK hb lam theta p.1 p.2).ne').congr
      fun _ ↦ rfl
  have harg : Continuous (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta p.1 p.2) :=
    ((hs1.div hden fun p ↦ (gammaDenom_pos hM hK hb lam theta p.1 p.2).ne').mul
      (continuous_outageThreshold Pa sigmaSq Rs beta0 lam theta0)).congr fun _ ↦ rfl
  have hg_cont : ContinuousOn g D :=
    ((harg.comp continuous_fst).continuousOn.sub
      ((hk.comp continuousOn_snd fun _ hq ↦ (mem_prod.mp hq).2).mul
        (hshape.comp continuous_fst).continuousOn)).sub
      (hr.comp continuousOn_snd fun _ hq ↦ (mem_prod.mp hq).2)
  have hF_eq : F = D ∩ {q | 0 ≤ g q} := by
    ext ⟨⟨w, x⟩, eps⟩
    simp only [F, D, mem_inter_iff, mem_ofPred_eq, isFeasibleP32_iff, g]
    constructor
    · rintro ⟨he, hw, hx, hle⟩
      exact ⟨⟨⟨hw, hx⟩, he⟩, by linarith⟩
    · rintro ⟨⟨⟨hw, hx⟩, he⟩, hge⟩
      exact ⟨he, hw, hx, by linarith⟩
  have hF_comp : IsCompact F := by
    rw [hF_eq]
    exact hD_comp.of_isClosed_subset
      (hg_cont.preimage_isClosed_of_isClosed hD_comp.isClosed isClosed_Ici) inter_subset_left
  obtain ⟨w₀, x₀, hw₀, hx₀, hg₀⟩ := h0
  have hF_ne : F.Nonempty := by
    refine ⟨((w₀, x₀), 0), ⟨le_rfl, zero_le_one⟩, hw₀, hx₀, ?_⟩
    rw [approxFeasibilityGap_def] at hg₀
    linarith
  obtain ⟨q, hqF, hqmax⟩ := hF_comp.exists_isMaxOn hF_ne continuous_snd.continuousOn
  refine ⟨q, hqF, hqmax, ?_⟩
  rw [optValP32, p32EpsSet]
  have hgreat : IsGreatest (Prod.snd '' F) q.2 := by
    refine ⟨⟨q, hqF, rfl⟩, ?_⟩
    rintro _ ⟨r, hrF, rfl⟩
    exact hqmax hrF
  exact hgreat.csSup_eq.symm

/-- Concrete `N = 2, M = 2` witness jointly inhabiting `IsFeasibleP33 ... 0`,
`¬ IsFeasibleP33 ... 1`, monotonicity, and continuity for `tendsto_bisectState_optValP32` and
`exists_isMaxOn_P32`. -/
theorem bisect_p32_nonvacuity_witness :
    let kappa : ℝ → ℝ := fun _ ↦ 1
    let rho : ℝ → ℝ := fun eps ↦ 20 * eps - 10
    let theta : Fin 2 → ℝ := ![0, Real.pi / 2]
    let K : Fin 2 → ℝ := ![1, 1]
    let beta : Fin 2 → ℝ := ![1, 1]
    Monotone kappa ∧ Monotone rho ∧
      ContinuousOn kappa (Icc (0 : ℝ) 1) ∧ ContinuousOn rho (Icc (0 : ℝ) 1) ∧
      IsFeasibleP33 (N := 2) 2 (1 / 2) (kappa 0) (rho 0) 1 1 1 1 0 1 K beta theta ∧
      ¬ IsFeasibleP33 (N := 2) 2 (1 / 2) (kappa 1) (rho 1) 1 1 1 1 0 1 K beta theta := by
  intro kappa rho theta K beta
  have hK : ∀ i : Fin 2, 0 ≤ K i := fun i ↦ by fin_cases i <;> norm_num [K]
  have hb : ∀ i : Fin 2, 0 < beta i := fun i ↦ by fin_cases i <;> norm_num [beta]
  refine ⟨monotone_const, fun a b hab ↦ by dsimp [rho]; linarith, continuousOn_const,
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn, ?_, ?_⟩
  · let w₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 2]
    have hw₀ : ‖w₀‖ = 1 := by
      have hsq : ‖w₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ), Fin.sum_univ_two]
        simp [w₀]
      nlinarith [norm_nonneg w₀]
    have hx₀ : x₀ ∈ movingRegion (N := 2) 2 (1 / 2) := by
      rw [mem_movingRegion_iff]
      intro i; fin_cases i <;> simp only [movingLower_def, movingUpper_def, x₀] <;> norm_num
    have hbg_main : beamGain (mainChannel 1 1 0 x₀) w₀ = 1 := by
      have hd : mainChannel 1 1 0 x₀ ⬝ᵥ (w₀ : Fin 2 → ℂ) = 1 := by
        rw [dotProduct, Fin.sum_univ_two]
        simp [mainChannel_apply, steeringVec_apply, w₀, x₀]
      rw [beamGain_def, hd, norm_one, one_pow]
    have hth : outageThreshold 1 1 1 1 1 0 w₀ x₀ = 0 := by
      rw [outageThreshold_def, hbg_main]; norm_num
    have hbg_eave : ∀ i : Fin 2, beamGain (steeringVec 1 (theta i) x₀) w₀ = 1 := fun i ↦ by
      have hd : steeringVec 1 (theta i) x₀ ⬝ᵥ (w₀ : Fin 2 → ℂ) = 1 := by
        rw [dotProduct, Fin.sum_univ_two]
        simp [steeringVec_apply, w₀, x₀]
      rw [beamGain_def, hd, norm_one, one_pow]
    have hshape : gammaShape K beta 1 theta w₀ x₀ = 8 / 3 := by
      simp only [gammaShape_def, eavesTotalPower_def, Fin.sum_univ_two, K, beta, hbg_eave]
      norm_num
    have harg : gammaArg 1 1 1 1 0 1 K beta theta w₀ x₀ = 0 := by
      simp [gammaArg_def, hth]
    refine ⟨w₀, x₀, hw₀, hx₀, ?_⟩
    rw [approxFeasibilityGap_def, harg, hshape]
    norm_num [kappa, rho]
  · rintro ⟨w, x, hw, -, hgap⟩
    have hw2 : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
    have hmain : beamGain (mainChannel 1 1 0 x) w ≤ 2 := by
      have h := beamGain_mainChannel_le (by norm_num : (0 : ℝ) ≤ 1) 1 0 x w
      rw [hw2] at h; norm_num at h; exact h
    have hth : outageThreshold 1 1 1 1 1 0 w x ≤ 1 / 2 := by
      rw [outageThreshold_def]; linarith
    have heaves : ∀ i : Fin 2, beamGain (steeringVec 1 (theta i) x) w ≤ 2 := fun i ↦ by
      have h := beamGain_steeringVec_le 1 (theta i) x w
      rw [hw2] at h; norm_num at h; exact h
    have hsum_le : ∑ i : Fin 2, eavesTotalPower K beta 1 theta w x i ≤ 3 := by
      rw [Fin.sum_univ_two]
      have h0 := heaves 0; have h1 := heaves 1
      simp only [eavesTotalPower_def, K, beta, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have hden_ge : (1 / 2 : ℝ) ≤ ∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec 1 (theta i) x) w + 1) := by
      rw [Fin.sum_univ_two]
      have h0 := beamGain_nonneg (steeringVec 1 (theta 0) x) w
      have h1 := beamGain_nonneg (steeringVec 1 (theta 1) x) w
      simp only [K, beta, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have hden_pos : 0 < ∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec 1 (theta i) x) w + 1) := by linarith
    have hsum_nn : 0 ≤ ∑ i : Fin 2, eavesTotalPower K beta 1 theta w x i := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hbg := beamGain_nonneg (steeringVec 1 (theta i) x) w
      have hKi := hK i; have hbi := hb i
      rw [eavesTotalPower_def]
      positivity
    have hratio : (∑ i : Fin 2, eavesTotalPower K beta 1 theta w x i) /
        (∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec 1 (theta i) x) w + 1)) ≤ 6 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have harg_le : gammaArg 1 1 1 1 0 1 K beta theta w x ≤ 3 := by
      rw [gammaArg_def]
      have hq_nn : 0 ≤ (∑ i : Fin 2, eavesTotalPower K beta 1 theta w x i) /
          (∑ i : Fin 2, (beta i / (K i + 1)) ^ 2 *
            (2 * K i * beamGain (steeringVec 1 (theta i) x) w + 1)) :=
        div_nonneg hsum_nn hden_pos.le
      nlinarith
    have hshape_ge : 1 ≤ gammaShape K beta 1 theta w x :=
      one_le_gammaShape (by norm_num) hK hb 1 theta w x
    rw [approxFeasibilityGap_def] at hgap
    dsimp only [kappa, rho] at hgap
    linarith

/-! ### Concavity of Examples 1 and 2 -/

/-- One-dimensional linearized objective of the first illustrative optimization example. -/
def example1Obj (kappa rho x : ℝ) : ℝ :=
  2 * Real.sqrt x - kappa * (x + 1) - rho

/-- Definitional unfolding of `example1Obj`. -/
theorem example1Obj_def (kappa rho x : ℝ) :
    example1Obj kappa rho x = 2 * Real.sqrt x - kappa * (x + 1) - rho := rfl

/-- Concavity of `example1Obj kappa rho` on `[0, 2]` whenever `0 ≤ kappa`. -/
theorem concaveOn_example1Obj {kappa : ℝ} (hk : 0 ≤ kappa) (rho : ℝ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 2) (example1Obj kappa rho) := by
  have hsqrt : ConcaveOn ℝ (Icc (0 : ℝ) 2) (fun x : ℝ ↦ 2 * Real.sqrt x) :=
    (Real.strictConcaveOn_sqrt.concaveOn.subset Icc_subset_Ici_self
      (convex_Icc (0 : ℝ) 2)).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hlin : ConvexOn ℝ (Icc (0 : ℝ) 2) (fun x : ℝ ↦ kappa * (x + 1)) :=
    ((convexOn_id (convex_Icc (0 : ℝ) 2)).add_const (1 : ℝ)).smul hk
  exact ((hsqrt.sub hlin).sub (convexOn_const rho (convex_Icc (0 : ℝ) 2))).congr
    fun _ _ ↦ rfl

/-- Two-dimensional linearized objective of the second illustrative optimization example. -/
def example2Obj (kappa rho : ℝ) (p : ℝ × ℝ) : ℝ :=
  2.1 * Real.sqrt p.1 + 1.8 * Real.sqrt p.2 + 0.2 - kappa * (2 * p.1 + 1.6 * p.2 + 2.1) - rho

/-- Definitional unfolding of `example2Obj`. -/
theorem example2Obj_def (kappa rho : ℝ) (p : ℝ × ℝ) :
    example2Obj kappa rho p =
      2.1 * Real.sqrt p.1 + 1.8 * Real.sqrt p.2 + 0.2 - kappa * (2 * p.1 + 1.6 * p.2 + 2.1) -
        rho := rfl

/-- Concavity of `example2Obj kappa rho` on `[0, 2] × [0, 2]` whenever `0 ≤ kappa`. -/
theorem concaveOn_example2Obj {kappa : ℝ} (hk : 0 ≤ kappa) (rho : ℝ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) (example2Obj kappa rho) := by
  have hbox : Convex ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) :=
    (convex_Icc (0 : ℝ) 2).prod (convex_Icc (0 : ℝ) 2)
  have hsqrt1 : ConcaveOn ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) (fun p : ℝ × ℝ ↦ Real.sqrt p.1) :=
    (Real.strictConcaveOn_sqrt.concaveOn.comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).subset
      (fun _ hp ↦ hp.1.1) hbox
  have hsqrt2 : ConcaveOn ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2) (fun p : ℝ × ℝ ↦ Real.sqrt p.2) :=
    (Real.strictConcaveOn_sqrt.concaveOn.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)).subset
      (fun _ hp ↦ hp.2.1) hbox
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)
      (fun p : ℝ × ℝ ↦ 2.1 * Real.sqrt p.1 + 1.8 * Real.sqrt p.2 + 0.2) :=
    ((hsqrt1.smul (by norm_num : (0 : ℝ) ≤ 2.1)).add
      (hsqrt2.smul (by norm_num : (0 : ℝ) ≤ 1.8))).add_const (0.2 : ℝ)
  have hlin : ConvexOn ℝ (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)
      (fun p : ℝ × ℝ ↦ kappa * (2 * p.1 + 1.6 * p.2 + 2.1)) :=
    ((((LinearMap.fst ℝ ℝ ℝ).convexOn hbox |>.smul (by norm_num : (0 : ℝ) ≤ 2)).add
      ((LinearMap.snd ℝ ℝ ℝ).convexOn hbox |>.smul (by norm_num : (0 : ℝ) ≤ 1.6))).add_const
        (2.1 : ℝ)).smul hk
  exact ((hconc.sub hlin).sub (convexOn_const rho hbox)).congr fun _ _ ↦ rfl

end Papers.arxiv_2404_03395

end

end
