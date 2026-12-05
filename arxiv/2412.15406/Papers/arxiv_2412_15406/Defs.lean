module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eilyan Bitar, "Distributionally Robust
   Regret Minimization", arXiv:2412.15406, https://arxiv.org/abs/2412.15406v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Core Definitions for Distributionally Robust Regret Minimization

Foundational definitions and basic calculus for Eilyan Bitar, *Distributionally Robust Regret
Minimization* (`arXiv:2412.15406v1`):

1. **Dual norm (`dualNorm`)**: given an arbitrary norm on $\mathbb{R}^n$ represented by a
   finite-dimensional real normed space `W` linearly equivalent to `Fin n → ℝ` via
   `e : W ≃ₗ[ℝ] (Fin n → ℝ)`, the dual norm $\|x\|_* := \sup \{ w^\top x \mid \|w\| \le 1 \}$,
   attainment on the closed unit ball, homogeneity, subadditivity, Cauchy--Schwarz pairing bound,
   and the Fenchel conjugate of $\lambda \|\cdot\|$.
2. **Support function (`supportFun`) and ex-post regret (`regret`)**:
   $\sigma_{\mathcal{X}}(y) := \sup_{x \in \mathcal{X}} x^\top y$ and
   $R(x, w) := w^\top x - \inf_{y \in \mathcal{X}} w^\top y =
   \sup_{y \in \mathcal{X}} w^\top (x - y)$, together with nonnegativity, convexity, Lipschitz
   continuity, and integrability on compact feasible sets $\mathcal{X} \subseteq \mathbb{R}^n$.
3. **Type-1 Wasserstein ambiguity ball (`FiniteFirstMomentMeasures`, `wassersteinOneDist`,
   `wassersteinBall`)**: Borel probability measures on `W` with finite first moment, the type-1
   Wasserstein distance `TauCeti.wassersteinEDist 1`, the ambiguity ball
   $\mathcal{P} = \{ P \in \mathcal{M}(W) \mid W_1(P, P_0) \le r \}$, and zero-radius collapse.
4. **Extended-real expectation (`erealExpectation`) and Conditional Value-at-Risk (`cvar`)**:
   $\mathrm{CVaR}_\alpha^P(Z) := \inf_{\tau \in \mathbb{R}} \{ \tau + (1 - \alpha)^{-1}
   \mathbb{E}_P[\max\{Z - \tau, 0\}] \}$ and its equivalence with
   `ProbabilityTheory.rvExpectedShortfall`.

## Main declarations

- `Papers.arxiv_2412_15406.dualNorm`,
  `Papers.arxiv_2412_15406.exists_norm_le_one_dotProduct_eq`,
  `Papers.arxiv_2412_15406.abs_dotProduct_le_norm_mul_dualNorm`,
  `Papers.arxiv_2412_15406.fenchelConjugate_mul_norm_eq`.
- `Papers.arxiv_2412_15406.supportFun`, `Papers.arxiv_2412_15406.regret`,
  `Papers.arxiv_2412_15406.regret_eq_sSup`, `Papers.arxiv_2412_15406.lipschitzWith_regret`,
  `Papers.arxiv_2412_15406.integrable_regret`.
- `Papers.arxiv_2412_15406.FiniteFirstMomentMeasures`,
  `Papers.arxiv_2412_15406.wassersteinOneDist`, `Papers.arxiv_2412_15406.wassersteinBall`,
  `Papers.arxiv_2412_15406.wassersteinBall_zero_eq_singleton`.
- `Papers.arxiv_2412_15406.erealExpectation`, `Papers.arxiv_2412_15406.cvar`,
  `Papers.arxiv_2412_15406.cvar_eq_rvExpectedShortfall`.

## Source correspondence

- `introduction.tex` (Section 1.3, Notation): `dualNorm`, `supportFun`.
- `introduction.tex` (Eq. 2): `regret`.
- `formulation.tex` (Section 2.1, Definition 1 `defn:wass_dist`, Eq. 5 `eq:amb_set`):
  `FiniteFirstMomentMeasures`, `wassersteinOneDist`, `wassersteinBall`.
- `formulation.tex` (Eqs. 65--69 in proof of `thm:DRRO`): `fenchelConjugate_mul_norm_eq`.
- `formulation.tex` (Section 3, Eq. 16 `eq:cvar_regret`): `cvar`, `cvar_eq_rvExpectedShortfall`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_15406

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Dual norm on `ℝⁿ` induced by an arbitrary norm on `W` -/

section DualNorm

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The dual norm `‖x‖_* := sup { wᵀ x | ‖w‖ ≤ 1 }` of `x : Fin n → ℝ` associated to a norm on
`W` identified with `Fin n → ℝ` via `e : W ≃ₗ[ℝ] (Fin n → ℝ)`. -/
noncomputable def dualNorm (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun w : W ↦ dotProduct (e w) x) '' Metric.closedBall (0 : W) 1)

/-- Definitional unfolding of `dualNorm`. -/
theorem dualNorm_def (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    dualNorm e x = sSup ((fun w : W ↦ dotProduct (e w) x) '' Metric.closedBall (0 : W) 1) :=
  rfl

/-- `dualNorm e 0 = 0`. -/
@[simp]
theorem dualNorm_zero (e : W ≃ₗ[ℝ] (Fin n → ℝ)) : dualNorm e 0 = 0 := by
  have himg : ((fun w : W ↦ dotProduct (e w) (0 : Fin n → ℝ)) '' Metric.closedBall (0 : W) 1) =
      {0} := by
    ext r
    simp only [mem_image, Metric.mem_closedBall, dist_zero_right, dotProduct_zero,
      mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by simp, hr.symm⟩⟩
  rw [dualNorm_def, himg, csSup_singleton]

section FiniteDim

variable [FiniteDimensional ℝ W]

private lemma continuous_dotProduct_left (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    Continuous (fun w : W ↦ dotProduct (e w) x) := by
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ dotProduct (e w) x
      map_add' := fun u v ↦ by simp [map_add, add_dotProduct]
      map_smul' := fun c u ↦ by simp [map_smul, smul_dotProduct] }
  exact L.continuous_of_finiteDimensional

/-- In finite dimensions, the dual norm supremum over the closed unit ball is attained. -/
theorem exists_norm_le_one_dotProduct_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ w : W, ‖w‖ ≤ 1 ∧ dotProduct (e w) x = dualNorm e x := by
  have hcomp : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : W) 1).Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_dotProduct_left e x).continuousOn
  refine ⟨w, by simpa [Metric.mem_closedBall] using hw, ?_⟩
  have hbdd : BddAbove ((fun u : W ↦ dotProduct (e u) x) '' Metric.closedBall (0 : W) 1) :=
    (hcomp.image (continuous_dotProduct_left e x)).bddAbove
  refine le_antisymm (le_csSup hbdd ⟨w, hw, rfl⟩) ?_
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hmax hu

/-- `dualNorm e x` is nonnegative. -/
theorem dualNorm_nonneg (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) : 0 ≤ dualNorm e x := by
  have hcomp : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
  have hbdd : BddAbove ((fun u : W ↦ dotProduct (e u) x) '' Metric.closedBall (0 : W) 1) :=
    (hcomp.image (continuous_dotProduct_left e x)).bddAbove
  have h0 : dotProduct (e 0) x ≤ dualNorm e x := by
    rw [dualNorm_def]
    exact le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  simpa using h0

/-- Signed dual-norm inequality `wᵀ x ≤ ‖w‖ * ‖x‖_*`. -/
theorem dotProduct_le_norm_mul_dualNorm (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (w : W) (x : Fin n → ℝ) :
    dotProduct (e w) x ≤ ‖w‖ * dualNorm e x := by
  by_cases hw : w = 0
  · simp [hw]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu_mem : (‖w‖⁻¹ • w) ∈ Metric.closedBall (0 : W) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hw_pos]
      rw [inv_mul_cancel₀ hw_pos.ne']
    have hcomp : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
    have hbdd : BddAbove ((fun u : W ↦ dotProduct (e u) x) '' Metric.closedBall (0 : W) 1) :=
      (hcomp.image (continuous_dotProduct_left e x)).bddAbove
    have hle : dotProduct (e (‖w‖⁻¹ • w)) x ≤ dualNorm e x :=
      le_csSup hbdd ⟨‖w‖⁻¹ • w, hu_mem, rfl⟩
    simp only [map_smul, smul_dotProduct, smul_eq_mul] at hle
    exact (inv_mul_le_iff₀ hw_pos).mp hle

/-- Absolute dual-norm inequality `|wᵀ x| ≤ ‖w‖ * ‖x‖_*`. -/
theorem abs_dotProduct_le_norm_mul_dualNorm (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (w : W) (x : Fin n → ℝ) :
    |dotProduct (e w) x| ≤ ‖w‖ * dualNorm e x := by
  rw [abs_le]
  refine ⟨?_, dotProduct_le_norm_mul_dualNorm e w x⟩
  have hneg := dotProduct_le_norm_mul_dualNorm e (-w) x
  simp only [map_neg, neg_dotProduct, norm_neg] at hneg
  linarith

/-- Positive homogeneity of `dualNorm`: for `0 ≤ c`, `‖c • x‖_* = c * ‖x‖_*`. -/
theorem dualNorm_smul_of_nonneg (e : W ≃ₗ[ℝ] (Fin n → ℝ)) {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    dualNorm e (c • x) = c * dualNorm e x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · refine le_antisymm ?_ ?_
    · refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [dotProduct_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      calc dotProduct (e w) x ≤ ‖w‖ * dualNorm e x := dotProduct_le_norm_mul_dualNorm e w x
        _ ≤ 1 * dualNorm e x :=
          mul_le_mul_of_nonneg_right (by simpa [Metric.mem_closedBall] using hw)
            (dualNorm_nonneg e x)
        _ = dualNorm e x := one_mul _
    · obtain ⟨w, hw, hmax⟩ := exists_norm_le_one_dotProduct_eq e x
      rw [← hmax, ← smul_eq_mul, ← dotProduct_smul]
      have hcomp : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
      have hbdd :
          BddAbove ((fun u : W ↦ dotProduct (e u) (c • x)) '' Metric.closedBall (0 : W) 1) :=
        (hcomp.image (continuous_dotProduct_left e (c • x))).bddAbove
      exact le_csSup hbdd ⟨w, by simpa [Metric.mem_closedBall] using hw, rfl⟩

/-- Negation invariance `‖-x‖_* = ‖x‖_*`. -/
@[simp]
theorem dualNorm_neg (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    dualNorm e (-x) = dualNorm e x := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    have h1 : dotProduct (e w) (-x) = dotProduct (e (-w)) x := by
      simp [map_neg, dotProduct_neg, neg_dotProduct]
    rw [h1]
    have hcomp : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
    have hbdd : BddAbove ((fun u : W ↦ dotProduct (e u) x) '' Metric.closedBall (0 : W) 1) :=
      (hcomp.image (continuous_dotProduct_left e x)).bddAbove
    exact le_csSup hbdd ⟨-w, by simpa [Metric.mem_closedBall] using hw, rfl⟩
  · obtain ⟨w, hw, hmax⟩ := exists_norm_le_one_dotProduct_eq e x
    rw [← hmax]
    have h1 : dotProduct (e w) x = dotProduct (e (-w)) (-x) := by
      simp [map_neg, dotProduct_neg, neg_dotProduct]
    rw [h1]
    have hcomp : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
    have hbdd : BddAbove ((fun u : W ↦ dotProduct (e u) (-x)) '' Metric.closedBall (0 : W) 1) :=
      (hcomp.image (continuous_dotProduct_left e (-x))).bddAbove
    exact le_csSup hbdd ⟨-w, by simpa [Metric.mem_closedBall] using hw, rfl⟩

/-- Triangle inequality `‖x + y‖_* ≤ ‖x‖_* + ‖y‖_*`. -/
theorem dualNorm_add_le (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x y : Fin n → ℝ) :
    dualNorm e (x + y) ≤ dualNorm e x + dualNorm e y := by
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  rw [dotProduct_add]
  have hx := (dotProduct_le_norm_mul_dualNorm e w x).trans
    (mul_le_mul_of_nonneg_right hw1 (dualNorm_nonneg e x))
  have hy := (dotProduct_le_norm_mul_dualNorm e w y).trans
    (mul_le_mul_of_nonneg_right hw1 (dualNorm_nonneg e y))
  linarith

/-- Reverse triangle inequality `|‖x‖_* - ‖y‖_*| ≤ ‖x - y‖_*`. -/
theorem abs_dualNorm_sub_dualNorm_le (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x y : Fin n → ℝ) :
    |dualNorm e x - dualNorm e y| ≤ dualNorm e (x - y) := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : y = x + (y - x) := by abel
    have h2 := dualNorm_add_le e x (y - x)
    rw [← h1, show y - x = -(x - y) by abel, dualNorm_neg] at h2
    linarith
  · have h1 : x = y + (x - y) := by abel
    have h2 := dualNorm_add_le e y (x - y)
    rw [← h1] at h2
    linarith

/-- Continuity of `dualNorm e` on `Fin n → ℝ`. -/
theorem continuous_dualNorm (e : W ≃ₗ[ℝ] (Fin n → ℝ)) : Continuous (dualNorm e) := by
  have hcomp : IsCompact (Metric.closedBall (0 : W) 1) := isCompact_closedBall 0 1
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hdot_cont : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct q.1 q.2) := by
    change Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, q.1 i * q.2 i)
    fun_prop
  have hf_cont : Continuous (fun p : (Fin n → ℝ) × W ↦ dotProduct (e p.2) p.1) :=
    hdot_cont.comp ((he_cont.comp continuous_snd).prodMk continuous_fst)
  exact hcomp.continuous_sSup hf_cont

/-- **Fenchel conjugate of `λ ‖·‖`** (`formulation.tex`, Eqs. 65--69): for `0 ≤ lam` and
`ξ : Fin n → ℝ`, `⨆ z : W, ((dotProduct (e z) ξ - lam * ‖z‖ : ℝ) : EReal)` equals `0` if
`dualNorm e ξ ≤ lam` and `⊤` otherwise. -/
theorem fenchelConjugate_mul_norm_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (ξ : Fin n → ℝ) :
    (⨆ z : W, ((dotProduct (e z) ξ - lam * ‖z‖ : ℝ) : EReal)) =
      if dualNorm e ξ ≤ lam then (0 : EReal) else ⊤ := by
  split_ifs with hle
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr ?_
      have h1 := dotProduct_le_norm_mul_dualNorm e z ξ
      have h2 : ‖z‖ * dualNorm e ξ ≤ ‖z‖ * lam := mul_le_mul_of_nonneg_left hle (norm_nonneg z)
      linarith
    · refine le_iSup_of_le (0 : W) ?_
      simp
  · push Not at hle
    obtain ⟨w, hw1, hmax⟩ := exists_norm_le_one_dotProduct_eq e ξ
    have hw_pos : 0 < ‖w‖ := by
      by_contra h0
      have hw0 : w = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
      rw [hw0, map_zero, zero_dotProduct] at hmax
      linarith
    have hgap : 0 < dotProduct (e w) ξ - lam * ‖w‖ := by
      have : lam * ‖w‖ ≤ lam * 1 := mul_le_mul_of_nonneg_left hw1 hlam
      linarith
    rw [eq_top_iff, top_le_iff, iSup_eq_top]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      refine ⟨0, ?_⟩
      simp only [map_zero, zero_dotProduct, norm_zero, mul_zero, sub_self, EReal.coe_zero]
      exact EReal.bot_lt_coe 0
    | coe r =>
      let t : ℝ := max 0 ((r + 1) / (dotProduct (e w) ξ - lam * ‖w‖))
      have ht_nonneg : 0 ≤ t := le_max_left 0 _
      refine ⟨t • w, EReal.coe_lt_coe_iff.mpr ?_⟩
      simp only [map_smul, smul_dotProduct, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_nonneg]
      have hlin : t * dotProduct (e w) ξ - lam * (t * ‖w‖) =
          t * (dotProduct (e w) ξ - lam * ‖w‖) := by ring
      rw [hlin]
      have hge : (r + 1) / (dotProduct (e w) ξ - lam * ‖w‖) ≤ t := le_max_right 0 _
      have hmul := mul_le_mul_of_nonneg_right hge hgap.le
      rw [div_mul_cancel₀ _ hgap.ne'] at hmul
      linarith
    | top => exact absurd hb (lt_irrefl _)

end FiniteDim

end DualNorm

/-! ### Support function and ex-post regret -/

section SupportAndRegret

variable {n : ℕ}

/-- The support function `σ_X(y) := sup { xᵀ y | x ∈ X }` (`introduction.tex`, Section 1.3). -/
noncomputable def supportFun (X : Set (Fin n → ℝ)) (y : Fin n → ℝ) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ dotProduct x y) '' X)

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def (X : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    supportFun X y = sSup ((fun x : Fin n → ℝ ↦ dotProduct x y) '' X) :=
  rfl

/-- Negation duality `-supportFun X (-y) = sInf ((fun x ↦ dotProduct x y) '' X)` on nonempty
compact sets `X`. -/
theorem neg_supportFun_neg_eq_sInf {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (y : Fin n → ℝ) :
    -supportFun X (-y) = sInf ((fun x : Fin n → ℝ ↦ dotProduct x y) '' X) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ dotProduct x y) := by
    change Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * y i)
    fun_prop
  have hcont_neg : Continuous (fun x : Fin n → ℝ ↦ dotProduct x (-y)) := by
    change Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * (-y i))
    fun_prop
  have hbdd_below : BddBelow ((fun x : Fin n → ℝ ↦ dotProduct x y) '' X) :=
    (hX_comp.image hcont).bddBelow
  have hbdd_above : BddAbove ((fun x : Fin n → ℝ ↦ dotProduct x (-y)) '' X) :=
    (hX_comp.image hcont_neg).bddAbove
  rw [supportFun_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf (hX_ne.image (fun x : Fin n → ℝ ↦ dotProduct x y)) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [neg_le]
    exact le_csSup hbdd_above ⟨x, hx, by simp [dotProduct_neg]⟩
  · rw [le_neg]
    refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [dotProduct_neg, neg_le_neg_iff]
    exact csInf_le hbdd_below ⟨x, hx, rfl⟩

/-- Ex-post regret `R(x, w) := wᵀ x - inf_{y ∈ X} wᵀ y` (`introduction.tex`, Eq. 2). -/
noncomputable def regret (X : Set (Fin n → ℝ)) (x w : Fin n → ℝ) : ℝ :=
  dotProduct w x - sInf ((fun y : Fin n → ℝ ↦ dotProduct w y) '' X)

/-- Definitional unfolding of `regret`. -/
theorem regret_def (X : Set (Fin n → ℝ)) (x w : Fin n → ℝ) :
    regret X x w = dotProduct w x - sInf ((fun y : Fin n → ℝ ↦ dotProduct w y) '' X) :=
  rfl

/-- Supremum representation `R(x, w) = sup_{y ∈ X} wᵀ (x - y)` on nonempty compact `X`. -/
theorem regret_eq_sSup {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (x w : Fin n → ℝ) :
    regret X x w = sSup ((fun y : Fin n → ℝ ↦ dotProduct w (x - y)) '' X) := by
  have hcont : Continuous (fun y : Fin n → ℝ ↦ dotProduct w y) := by
    change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, w i * y i)
    fun_prop
  have hbdd_below : BddBelow ((fun y : Fin n → ℝ ↦ dotProduct w y) '' X) :=
    (hX_comp.image hcont).bddBelow
  have hcont_sub : Continuous (fun y : Fin n → ℝ ↦ dotProduct w (x - y)) := by
    change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, w i * (x i - y i))
    fun_prop
  have hbdd_above : BddAbove ((fun y : Fin n → ℝ ↦ dotProduct w (x - y)) '' X) :=
    (hX_comp.image hcont_sub).bddAbove
  rw [regret_def]
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_csInf (hX_ne.image (fun y : Fin n → ℝ ↦ dotProduct w y)) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add, ← dotProduct_sub]
    exact le_csSup hbdd_above ⟨y, hy, rfl⟩
  · refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [dotProduct_sub]
    exact sub_le_sub_left (csInf_le hbdd_below ⟨y, hy, rfl⟩) _

/-- `regret X x w` is nonnegative for `x ∈ X` when `X` is compact. -/
theorem regret_nonneg {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) {x : Fin n → ℝ} (hx : x ∈ X)
    (w : Fin n → ℝ) :
    0 ≤ regret X x w := by
  have hcont : Continuous (fun y : Fin n → ℝ ↦ dotProduct w y) := by
    change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, w i * y i)
    fun_prop
  have hbdd : BddBelow ((fun y : Fin n → ℝ ↦ dotProduct w y) '' X) :=
    (hX_comp.image hcont).bddBelow
  rw [regret_def, sub_nonneg]
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- `w ↦ regret X x w` is convex on `Set.univ` for nonempty compact `X`
(`formulation.tex`, p. 3). -/
theorem convexOn_regret {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (x : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun w : Fin n → ℝ ↦ regret X x w) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [regret_eq_sSup hX_ne hX_comp, regret_eq_sSup hX_ne hX_comp, regret_eq_sSup hX_ne hX_comp]
  refine csSup_le (hX_ne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  have hcont (w : Fin n → ℝ) : Continuous (fun u : Fin n → ℝ ↦ dotProduct w (x - u)) := by
    change Continuous (fun u : Fin n → ℝ ↦ ∑ i : Fin n, w i * (x i - u i))
    fun_prop
  have hbdd (w : Fin n → ℝ) : BddAbove ((fun u : Fin n → ℝ ↦ dotProduct w (x - u)) '' X) :=
    (hX_comp.image (hcont w)).bddAbove
  have hlin : dotProduct (a • w₁ + b • w₂) (x - y) =
      a * dotProduct w₁ (x - y) + b * dotProduct w₂ (x - y) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd w₁) ⟨y, hy, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd w₂) ⟨y, hy, rfl⟩) hb)

/-- The radius `sup_{v ∈ X} ‖x - v‖_*` of the smallest dual-norm ball centered at `x` containing
`X` (`formulation.tex`, Eq. 4). -/
noncomputable def supDualNormDist {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun v : Fin n → ℝ ↦ dualNorm e (x - v)) '' X)

/-- Definitional unfolding of `supDualNormDist`. -/
theorem supDualNormDist_def {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    supDualNormDist e X x = sSup ((fun v : Fin n → ℝ ↦ dualNorm e (x - v)) '' X) :=
  rfl

section RegretNormBounds

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Attainment of `supDualNormDist e X x` on nonempty compact `X`. -/
theorem exists_mem_dualNorm_eq_supDualNormDist (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    ∃ v ∈ X, dualNorm e (x - v) = supDualNormDist e X x := by
  have hcont : Continuous (fun v : Fin n → ℝ ↦ dualNorm e (x - v)) :=
    (continuous_dualNorm e).comp (continuous_const.sub continuous_id)
  obtain ⟨v, hv, hmax⟩ := hX_comp.exists_isMaxOn hX_ne hcont.continuousOn
  refine ⟨v, hv, le_antisymm (le_csSup (hX_comp.image hcont).bddAbove ⟨v, hv, rfl⟩) ?_⟩
  refine csSup_le (hX_ne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hmax hu

/-- `supDualNormDist e X x` is nonnegative on nonempty compact `X`. -/
theorem supDualNormDist_nonneg (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    0 ≤ supDualNormDist e X x := by
  obtain ⟨v, _, hv⟩ := exists_mem_dualNorm_eq_supDualNormDist e hX_ne hX_comp x
  rw [← hv]
  exact dualNorm_nonneg e (x - v)

/-- `w ↦ regret X x (e w)` is Lipschitz with constant `⟨supDualNormDist e X x, ...⟩`. -/
theorem lipschitzWith_regret (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    LipschitzWith ⟨supDualNormDist e X x, supDualNormDist_nonneg e hX_ne hX_comp x⟩
      (fun w : W ↦ regret X x (e w)) := by
  refine LipschitzWith.of_le_add_mul _ fun w₁ w₂ ↦ ?_
  have hcont (w : W) : Continuous (fun y : Fin n → ℝ ↦ dotProduct (e w) (x - y)) := by
    change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, e w i * (x i - y i))
    fun_prop
  have hbdd (w : W) : BddAbove ((fun y : Fin n → ℝ ↦ dotProduct (e w) (x - y)) '' X) :=
    (hX_comp.image (hcont w)).bddAbove
  have hbdd_dist : BddAbove ((fun v : Fin n → ℝ ↦ dualNorm e (x - v)) '' X) :=
    (hX_comp.image ((continuous_dualNorm e).comp (continuous_const.sub continuous_id))).bddAbove
  rw [regret_eq_sSup hX_ne hX_comp, regret_eq_sSup hX_ne hX_comp]
  refine csSup_le (hX_ne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  have hsplit : dotProduct (e w₁) (x - y) =
      dotProduct (e w₂) (x - y) + dotProduct (e (w₁ - w₂)) (x - y) := by
    rw [map_sub, sub_dotProduct]
    ring
  have h1 : dotProduct (e w₂) (x - y) ≤
      sSup ((fun u : Fin n → ℝ ↦ dotProduct (e w₂) (x - u)) '' X) :=
    le_csSup (hbdd w₂) ⟨y, hy, rfl⟩
  have h2 : dotProduct (e (w₁ - w₂)) (x - y) ≤ ‖w₁ - w₂‖ * dualNorm e (x - y) :=
    dotProduct_le_norm_mul_dualNorm e (w₁ - w₂) (x - y)
  have h3 : dualNorm e (x - y) ≤ supDualNormDist e X x :=
    le_csSup hbdd_dist ⟨y, hy, rfl⟩
  have h4 : ‖w₁ - w₂‖ * dualNorm e (x - y) ≤ ‖w₁ - w₂‖ * supDualNormDist e X x :=
    mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  rw [← dist_eq_norm] at h2 h4
  rw [mul_comm (dist w₁ w₂)] at h4
  change _ ≤ _ + supDualNormDist e X x * dist w₁ w₂
  linarith

/-- Pointwise bound `|regret X x (e w)| ≤ supDualNormDist e X x * ‖w‖`. -/
theorem abs_regret_le (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) (w : W) :
    |regret X x (e w)| ≤ supDualNormDist e X x * ‖w‖ := by
  have h0 : regret X x (e 0) = 0 := by
    rw [regret_eq_sSup hX_ne hX_comp]
    have himg : ((fun y : Fin n → ℝ ↦ dotProduct (e 0) (x - y)) '' X) = {0} := by
      ext r
      simp only [mem_image, map_zero, zero_dotProduct, mem_singleton_iff]
      obtain ⟨y₀, hy₀⟩ := hX_ne
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨y₀, hy₀, hr.symm⟩⟩
    rw [himg, csSup_singleton]
  have hlip := (lipschitzWith_regret e hX_ne hX_comp x).dist_le_mul w 0
  rw [Real.dist_eq, h0, sub_zero, dist_zero_right] at hlip
  exact hlip

/-- Integrability of `w ↦ regret X x (e w)` under any probability measure `P` with finite first
moment (`formulation.tex`, p. 3). -/
theorem integrable_regret [MeasurableSpace W] [OpensMeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ)
    {P : Measure W} [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 1 P) :
    Integrable (fun w : W ↦ regret X x (e w)) P := by
  have hcont : Continuous (fun w : W ↦ regret X x (e w)) :=
    (lipschitzWith_regret e hX_ne hX_comp x).continuous
  have hnorm_int : Integrable (fun w : W ↦ ‖w‖) P := (hP.memLp_id.integrable le_rfl).norm
  refine Integrable.mono' (hnorm_int.const_mul (supDualNormDist e X x))
    hcont.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs]
  exact abs_regret_le e hX_ne hX_comp x w

end RegretNormBounds

end SupportAndRegret

/-! ### Type-1 Wasserstein ambiguity ball -/

section WassersteinBall

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W]

/-- The collection `ℳ(W)` of Borel probability measures `P` on `W` with finite first moment
`𝔼_P[‖w‖] < ∞` (`formulation.tex`, Section 2.1). -/
def FiniteFirstMomentMeasures : Set (Measure W) :=
  {P : Measure W | IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 1 P}

/-- Definitional unfolding of `FiniteFirstMomentMeasures`. -/
theorem finiteFirstMomentMeasures_def :
    FiniteFirstMomentMeasures (W := W) =
      {P : Measure W | IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 1 P} :=
  rfl

/-- Membership characterization for `FiniteFirstMomentMeasures`. -/
@[simp, grind =]
theorem mem_finiteFirstMomentMeasures_iff {P : Measure W} :
    P ∈ FiniteFirstMomentMeasures (W := W) ↔
      IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 1 P :=
  Iff.rfl

/-- Type-1 Wasserstein distance `W₁(P₁, P₂)` (`formulation.tex`, Definition 1 `defn:wass_dist`),
represented by `TauCeti.wassersteinEDist 1 P₁ P₂`. -/
noncomputable def wassersteinOneDist (P₁ P₂ : Measure W) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 P₁ P₂

/-- Definitional unfolding of `wassersteinOneDist`. -/
theorem wassersteinOneDist_def (P₁ P₂ : Measure W) :
    wassersteinOneDist P₁ P₂ = TauCeti.wassersteinEDist 1 P₁ P₂ :=
  rfl

/-- The type-1 Wasserstein ambiguity ball `𝒫 := { P ∈ ℳ(W) | W₁(P, P₀) ≤ r }`
(`formulation.tex`, Eq. 5 `eq:amb_set`). -/
def wassersteinBall (P₀ : Measure W) (r : ℝ) : Set (Measure W) :=
  {P : Measure W | P ∈ FiniteFirstMomentMeasures (W := W) ∧
    wassersteinOneDist P P₀ ≤ ENNReal.ofReal r}

/-- Definitional unfolding of `wassersteinBall`. -/
theorem wassersteinBall_def (P₀ : Measure W) (r : ℝ) :
    wassersteinBall P₀ r =
      {P : Measure W | P ∈ FiniteFirstMomentMeasures (W := W) ∧
        wassersteinOneDist P P₀ ≤ ENNReal.ofReal r} :=
  rfl

/-- Membership characterization for `wassersteinBall`. -/
@[simp, grind =]
theorem mem_wassersteinBall_iff {P₀ P : Measure W} {r : ℝ} :
    P ∈ wassersteinBall P₀ r ↔
      IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 1 P ∧
        TauCeti.wassersteinEDist 1 P P₀ ≤ ENNReal.ofReal r := by
  simp only [wassersteinBall_def, Set.mem_ofPred_eq, mem_finiteFirstMomentMeasures_iff,
    wassersteinOneDist_def, and_assoc]

/-- Bridge connecting `wassersteinBall` to `ChanceConstrained.wassersteinAmbiguityBall`. -/
theorem wassersteinBall_eq_inter_wassersteinAmbiguityBall (P₀ : Measure W) (r : ℝ) :
    wassersteinBall P₀ r =
      {P : Measure W | TauCeti.HasFiniteMoment 1 P} ∩
        ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P₀ r := by
  ext P
  simp [ChanceConstrained.mem_wassersteinAmbiguityBall_iff, and_left_comm]

/-- The nominal distribution `P₀ ∈ ℳ(W)` belongs to `wassersteinBall P₀ r` for any `r : ℝ`. -/
theorem self_mem_wassersteinBall [SecondCountableTopology W] [OpensMeasurableSpace W]
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W)) (r : ℝ) :
    P₀ ∈ wassersteinBall P₀ r := by
  rcases hP₀ with ⟨hprob, hmom⟩
  refine mem_wassersteinBall_iff.mpr ⟨hprob, hmom, ?_⟩
  rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
  exact bot_le

/-- At radius `r = 0` on a finite-dimensional Borel space, `wassersteinBall P₀ 0 = {P₀}`. -/
theorem wassersteinBall_zero_eq_singleton [NormedSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W]
    (P₀ : Measure W) (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W)) :
    wassersteinBall P₀ 0 = {P₀} := by
  ext P
  simp only [mem_wassersteinBall_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hW⟩ ↦ TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero P P₀ hW, ?_⟩
  rintro rfl
  rcases hP₀ with ⟨hprob, hmom⟩
  exact ⟨hprob, hmom, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist 1 P⟩

end WassersteinBall

/-! ### Extended-real expectation and Conditional Value-at-Risk (`CVaR`) -/

section ExpectationAndCVaR

variable {W : Type*} [MeasurableSpace W]

/-- Extended-real expectation `𝔼_P[f]` defined for arbitrary measurable functions `f : W → ℝ` via
`(∫⁻ w, ENNReal.ofReal (f w) ∂P : EReal) - (∫⁻ w, ENNReal.ofReal (-f w) ∂P : EReal)`. -/
noncomputable def erealExpectation (P : Measure W) (f : W → ℝ) : EReal :=
  ((∫⁻ w, ENNReal.ofReal (f w) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ w, ENNReal.ofReal (-f w) ∂P : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealExpectation`. -/
theorem erealExpectation_def (P : Measure W) (f : W → ℝ) :
    erealExpectation P f =
      ((∫⁻ w, ENNReal.ofReal (f w) ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ w, ENNReal.ofReal (-f w) ∂P : ℝ≥0∞) : EReal) :=
  rfl

/-- When `f` is `P`-integrable, `erealExpectation P f` coincides with `(∫ w, f w ∂P : EReal)`. -/
theorem erealExpectation_eq_coe_integral {P : Measure W} {f : W → ℝ} (hf : Integrable f P) :
    erealExpectation P f = ((∫ w, f w ∂P : ℝ) : EReal) := by
  rw [erealExpectation_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub]
  congr 1
  · exact (EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne).symm
  · exact (EReal.coe_ennreal_toReal hf.neg.lintegral_lt_top.ne).symm

/-- Conditional Value-at-Risk `CVaR_α^P(Z)` at confidence level `α ∈ [0, 1)`
(`formulation.tex`, Eq. 16 `eq:cvar_regret`). -/
noncomputable def cvar (P : Measure W) (α : ℝ) (Z : W → ℝ) : ℝ :=
  ⨅ τ : ℝ, (τ + (1 - α)⁻¹ * ∫ w, max (Z w - τ) 0 ∂P)

/-- Definitional unfolding of `cvar`. -/
theorem cvar_def (P : Measure W) (α : ℝ) (Z : W → ℝ) :
    cvar P α Z = ⨅ τ : ℝ, (τ + (1 - α)⁻¹ * ∫ w, max (Z w - τ) 0 ∂P) :=
  rfl

/-- Bridge connecting `cvar` with `ProbabilityTheory.rockafellarUryasevObj` when `Z` is
`P`-integrable. -/
theorem cvar_eq_iInf_rockafellarUryasevObj {P : Measure W} {Z : W → ℝ} (hZ : Integrable Z P)
    (α : ℝ) :
    cvar P α Z = ⨅ τ : ℝ, ProbabilityTheory.rockafellarUryasevObj (P.map Z) α τ := by
  rw [cvar_def]
  refine iInf_congr fun τ ↦ ?_
  rw [ProbabilityTheory.rockafellarUryasevObj_apply,
    integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- For `α ∈ Set.Ioo 0 1` and `P`-integrable `Z`, `cvar P α Z` coincides with
`ProbabilityTheory.rvExpectedShortfall P α Z`. -/
theorem cvar_eq_rvExpectedShortfall {P : Measure W} [IsProbabilityMeasure P]
    {Z : W → ℝ} (hZ : Integrable Z P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    cvar P α Z = ProbabilityTheory.rvExpectedShortfall P α Z := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  have hZ_id : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  rw [cvar_eq_iInf_rockafellarUryasevObj hZ α, ProbabilityTheory.rvExpectedShortfall_apply,
    ← sInf_range]
  exact (ProbabilityTheory.isLeast_range_rockafellarUryasevObj hZ_id hα).csInf_eq

end ExpectationAndCVaR

end Papers.arxiv_2412_15406
