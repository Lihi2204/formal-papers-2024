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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2412_15406.Defs
public import Papers.arxiv_2412_15406.StrongDuality
public import Papers.arxiv_2412_15406.TractableReformulations

/-!
# Worst-Case Expected Regret and DRO Comparison

Formalization of Section 2.1 (Theorem 2 `thm:DRRO`, Eqs. 7--8 `eq:worst_case_expec_reform` and
`eq:DRRO_reduction`, Remark 1 `Regularization`, Remark 2 `Interpolation`, Eq. 10
`eq:interpolate`) and Section 2.3 (`Comparison to Distributionally Robust Optimization`, Eq. 15
`eq:DRO_reform`, and Figure 1 `fig:simple_example`) of Eilyan Bitar, *Distributionally Robust
Regret Minimization* (`arXiv:2412.15406v1`), proved 100% unconditionally under standard Lean
axioms:

1. **Fenchel conjugate of ex-post regret (`dualInner_regret_eq`)**:
   $\sup_{z \in W} \{ R(x, z) - \lambda \|z - w\| \} = R(x, w)$ if
   $\sup_{v \in \mathcal{X}} \|x - v\|_* \le \lambda$, and $+\infty$ otherwise.
2. **Worst-case expected regret and optimal solution equivalence
   (`worstCaseExpectedRegret_ereal_eq`, `worstCaseExpectedRegret_eq`,
   `isMinOn_worstCaseExpectedRegret_iff`, Theorem 2)**:
   for $r \ge 0$ and nonempty compact $\mathcal{X} \subseteq \mathbb{R}^n$,
   $\sup_{P \in \mathcal{P}} \mathbb{E}_P[R(x, \mathbf{w})] =
   \mathbb{E}_{P_0}[R(x, \mathbf{w})] + r \sup_{v \in \mathcal{X}} \|x - v\|_*$, and minimizing
   worst-case expected regret over $\mathcal{X}$ is equivalent to minimizing
   $\mathbb{E}_{P_0}[\mathbf{w}^\top x] + r \sup_{v \in \mathcal{X}} \|x - v\|_*$.
3. **Regularization characterizations (`isLeast_lipschitzWith_regret`,
   `isLeast_enclosing_dualNormBall_radius`, Remark 1)**: $\sup_{v \in \mathcal{X}} \|x - v\|_*$
   is both the exact Lipschitz modulus of $w \mapsto R(x, w)$ and the radius of the smallest
   dual-norm ball centered at $x$ enclosing $\mathcal{X}$.
4. **Norm-bounded interpolation (`sSup_regret_closedBall_eq_supDualNormDist`,
   `drroReducedObj_eq_interpolation`, Remark 2)**:
   $\sup_{\|w\| \le 1} R(x, w) = \sup_{v \in \mathcal{X}} \|x - v\|_*$.
5. **Comparison to distributionally robust optimization (`worstCaseExpectedCost_eq`, Eq. 15,
   and Figure 1 two-dimensional Euclidean disk witness `fig1Disk`)**:
   $\sup_{P \in \mathcal{P}} \mathbb{E}_P[\mathbf{w}^\top x] = \mathbb{E}_{P_0}[\mathbf{w}^\top x]
   + r \|x\|_*$, together with the two-dimensional unit disk around $(1, 1)$ under $\ell_1$
   Wasserstein ambiguity separating the DRRO regularizer center $(1, 1)$ from DRO shrinkage
   toward the origin.

## Main declarations

- `Papers.arxiv_2412_15406.dualInner_regret_eq`.
- `Papers.arxiv_2412_15406.worstCaseExpectedRegret`,
  `Papers.arxiv_2412_15406.worstCaseExpectedRegret_ereal_eq`,
  `Papers.arxiv_2412_15406.worstCaseExpectedRegret_eq`,
  `Papers.arxiv_2412_15406.worstCaseExpectedRegret_eq_drroReducedObj_sub`,
  `Papers.arxiv_2412_15406.isMinOn_worstCaseExpectedRegret_iff`.
- `Papers.arxiv_2412_15406.isLeast_lipschitzWith_regret`,
  `Papers.arxiv_2412_15406.isLeast_enclosing_dualNormBall_radius`.
- `Papers.arxiv_2412_15406.sSup_regret_closedBall_eq_supDualNormDist`,
  `Papers.arxiv_2412_15406.drroReducedObj_eq_interpolation`.
- `Papers.arxiv_2412_15406.dualInner_dotProduct_eq`,
  `Papers.arxiv_2412_15406.worstCaseExpectedCost_ereal_eq`,
  `Papers.arxiv_2412_15406.worstCaseExpectedCost_eq`.
- `Papers.arxiv_2412_15406.fig1Disk`,
  `Papers.arxiv_2412_15406.supDualNormDist_piLp_one_fig1Disk`,
  `Papers.arxiv_2412_15406.isMinOn_supDualNormDist_piLp_one_fig1Disk`,
  `Papers.arxiv_2412_15406.not_isMinOn_dualNorm_piLp_one_fig1Disk`,
  `Papers.arxiv_2412_15406.fig1_dirac_unit_radius_values`.

## Source correspondence

- `formulation.tex` (Section 2.1, Theorem 2 `thm:DRRO`, Eqs. 7--8 `eq:worst_case_expec_reform` and
  `eq:DRRO_reduction`): `dualInner_regret_eq`, `worstCaseExpectedRegret`,
  `worstCaseExpectedRegret_ereal_eq`, `worstCaseExpectedRegret_eq`,
  `worstCaseExpectedRegret_eq_drroReducedObj_sub`, `isMinOn_worstCaseExpectedRegret_iff`.
- `formulation.tex` (Section 2.1, Remark 1 `Regularization`): `isLeast_lipschitzWith_regret`,
  `isLeast_enclosing_dualNormBall_radius`.
- `formulation.tex` (Section 2.1, Remark 2 `Interpolation`, Eq. 10 `eq:interpolate`):
  `sSup_regret_closedBall_eq_supDualNormDist`, `drroReducedObj_eq_interpolation`.
- `formulation.tex` (Section 2.3, Eq. 15 `eq:DRO_reform`, and Figure 1 `fig:simple_example`):
  `dualInner_dotProduct_eq`, `worstCaseExpectedCost_ereal_eq`, `worstCaseExpectedCost_eq`,
  `fig1Disk`, `supDualNormDist_piLp_one_fig1Disk`,
  `isMinOn_supDualNormDist_piLp_one_fig1Disk`, `not_isMinOn_dualNorm_piLp_one_fig1Disk`,
  `fig1_dirac_unit_radius_values`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_15406

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Fenchel Conjugate of Ex-Post Regret -/

section DualInnerRegret

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma coe_add_iSup_ereal {ι : Type*} (a : ℝ) (g : ι → EReal) :
    ((a : ℝ) : EReal) + (⨆ i : ι, g i) = ⨆ i : ι, (((a : ℝ) : EReal) + g i) := by
  refine le_antisymm ?_ ?_
  · have hleft : (⨆ i : ι, g i) ≤
        ((-a : ℝ) : EReal) + (⨆ i : ι, (((a : ℝ) : EReal) + g i)) := by
      refine iSup_le fun i ↦ ?_
      have h1 : (((a : ℝ) : EReal) + g i) ≤ ⨆ j : ι, (((a : ℝ) : EReal) + g j) :=
        le_iSup (fun j : ι ↦ (((a : ℝ) : EReal) + g j)) i
      have h2 := add_le_add_right h1 ((-a : ℝ) : EReal)
      rwa [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add] at h2
    have hadd := add_le_add_right hleft ((a : ℝ) : EReal)
    rwa [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add] at hadd
  · refine iSup_le fun i ↦ ?_
    exact add_le_add_right (le_iSup g i) ((a : ℝ) : EReal)

private lemma coe_regret_sub_eq_iSup_mem {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (x w : Fin n → ℝ) (c : ℝ) :
    ((regret X x w - c : ℝ) : EReal) =
      ⨆ (y : Fin n → ℝ) (_ : y ∈ X), ((dotProduct w (x - y) - c : ℝ) : EReal) := by
  have hcont : Continuous (fun y : Fin n → ℝ ↦ dotProduct w (x - y)) := by
    change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, w i * (x i - y i))
    fun_prop
  have hbdd : BddAbove ((fun y : Fin n → ℝ ↦ dotProduct w (x - y)) '' X) :=
    (hX_comp.image hcont).bddAbove
  refine le_antisymm ?_ ?_
  · obtain ⟨y₀, hy₀, hmax⟩ := hX_comp.exists_isMaxOn hX_ne hcont.continuousOn
    have hreg_eq : regret X x w = dotProduct w (x - y₀) := by
      rw [regret_eq_sSup hX_ne hX_comp]
      refine le_antisymm (csSup_le (hX_ne.image _) ?_) (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩
      exact hmax hy
    rw [hreg_eq]
    exact le_iSup₂_of_le y₀ hy₀ le_rfl
  · refine iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [regret_eq_sSup hX_ne hX_comp]
    exact sub_le_sub_right (le_csSup hbdd ⟨y, hy, rfl⟩) c

private lemma coe_regret_eq_iSup_mem {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) (x w : Fin n → ℝ) :
    ((regret X x w : ℝ) : EReal) =
      ⨆ (y : Fin n → ℝ) (_ : y ∈ X), ((dotProduct w (x - y) : ℝ) : EReal) := by
  simpa using coe_regret_sub_eq_iSup_mem hX_ne hX_comp x w 0

private lemma iSup_shift_dotProduct_sub_norm (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (w : W) (ξ : Fin n → ℝ) :
    (⨆ z : W, ((dotProduct (e z) ξ - lam * ‖z - w‖ : ℝ) : EReal)) =
      if dualNorm e ξ ≤ lam then ((dotProduct (e w) ξ : ℝ) : EReal) else ⊤ := by
  have hshift : (⨆ z : W, ((dotProduct (e z) ξ - lam * ‖z - w‖ : ℝ) : EReal)) =
      ⨆ u : W, (((dotProduct (e w) ξ : ℝ) : EReal) +
        ((dotProduct (e u) ξ - lam * ‖u‖ : ℝ) : EReal)) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun z ↦ ?_
      refine le_trans ?_
        (le_iSup (fun u : W ↦ (((dotProduct (e w) ξ : ℝ) : EReal) +
          ((dotProduct (e u) ξ - lam * ‖u‖ : ℝ) : EReal))) (z - w))
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, map_sub, sub_dotProduct]
      linarith
    · refine iSup_le fun u ↦ ?_
      refine le_trans ?_
        (le_iSup (fun z : W ↦ ((dotProduct (e z) ξ - lam * ‖z - w‖ : ℝ) : EReal)) (w + u))
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, map_add, add_dotProduct, add_sub_cancel_left]
      linarith
  rw [hshift, ← coe_add_iSup_ereal, fenchelConjugate_mul_norm_eq e hlam ξ]
  split_ifs
  · simp
  · exact EReal.coe_add_top _

/-- **Fenchel conjugate identity for ex-post regret** (`formulation.tex`, Eqs. 61--73 in the
proof of Theorem 2 `thm:DRRO`): for nonempty compact `X : Set (Fin n → ℝ)`, `x : Fin n → ℝ`,
`0 ≤ lam`, and `w : W`, `dualInner (fun u ↦ regret X x (e u)) lam w` equals `regret X x (e w)` if
`supDualNormDist e X x ≤ lam` and `⊤` otherwise. -/
theorem dualInner_regret_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (x : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : W) :
    dualInner (fun u : W ↦ regret X x (e u)) lam w =
      if supDualNormDist e X x ≤ lam then ((regret X x (e w) : ℝ) : EReal) else ⊤ := by
  rw [dualInner_def]
  have hswap : (⨆ z : W, ((regret X x (e z) - lam * ‖z - w‖ : ℝ) : EReal)) =
      ⨆ (y : Fin n → ℝ) (_ : y ∈ X),
        ⨆ z : W, ((dotProduct (e z) (x - y) - lam * ‖z - w‖ : ℝ) : EReal) := by
    simp_rw [coe_regret_sub_eq_iSup_mem hX_ne hX_comp x _ _]
    rw [iSup_comm]
    refine iSup_congr fun y ↦ ?_
    rw [iSup_comm]
  rw [hswap]
  simp_rw [iSup_shift_dotProduct_sub_norm e hlam w]
  split_ifs with hle
  · have hbdd : BddAbove ((fun v : Fin n → ℝ ↦ dualNorm e (x - v)) '' X) :=
      (hX_comp.image ((continuous_dualNorm e).comp (continuous_const.sub continuous_id))).bddAbove
    have hinner : (⨆ (y : Fin n → ℝ) (_ : y ∈ X),
        if dualNorm e (x - y) ≤ lam then ((dotProduct (e w) (x - y) : ℝ) : EReal) else ⊤) =
        ⨆ (y : Fin n → ℝ) (_ : y ∈ X), ((dotProduct (e w) (x - y) : ℝ) : EReal) := by
      refine iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
      have hy_le : dualNorm e (x - y) ≤ lam :=
        (le_csSup hbdd ⟨y, hy, rfl⟩).trans hle
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hy_le hnot
    rw [hinner, coe_regret_eq_iSup_mem hX_ne hX_comp x (e w)]
  · obtain ⟨v, hv, hv_eq⟩ := exists_mem_dualNorm_eq_supDualNormDist e hX_ne hX_comp x
    have hv_not_le : ¬ dualNorm e (x - v) ≤ lam := by rwa [hv_eq]
    rw [eq_top_iff]
    refine le_trans ?_ (le_iSup₂ (f := fun (y : Fin n → ℝ) (_ : y ∈ X) ↦
      if dualNorm e (x - y) ≤ lam then ((dotProduct (e w) (x - y) : ℝ) : EReal) else ⊤) v hv)
    exact (ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hv_not_le).ge

end DualInnerRegret

/-! ### 2. Theorem 2 (`thm:DRRO`): Worst-Case Expected Regret and Reduction -/

section WorstCaseExpectedRegret

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma sSup_image_eq_of_iSup_coe_eq {α : Type*} {s : Set α} (hs : s.Nonempty)
    {g : α → ℝ} {c : ℝ} (hsup : (⨆ p ∈ s, ((g p : ℝ) : EReal)) = (c : EReal)) :
    sSup (g '' s) = c := by
  have hub : ∀ y ∈ g '' s, y ≤ c := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 : ((g p : ℝ) : EReal) ≤ ⨆ q ∈ s, ((g q : ℝ) : EReal) :=
      le_iSup₂_of_le p hp le_rfl
    rw [hsup, EReal.coe_le_coe_iff] at h1
    exact h1
  have hbdd : BddAbove (g '' s) := ⟨c, hub⟩
  refine le_antisymm (csSup_le (hs.image g) hub) ?_
  have hcoe : (c : EReal) ≤ ((sSup (g '' s) : ℝ) : EReal) := by
    rw [← hsup]
    refine iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr ?_
    exact le_csSup hbdd ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mp hcoe

/-- The worst-case expected regret `sup_{P ∈ 𝒫} 𝔼_P[R(x, w)]` over the type-1 Wasserstein ball
`wassersteinBall P₀ r` (`formulation.tex`, Eq. 7 `eq:worst_case_expec_reform`). -/
@[expose] noncomputable def worstCaseExpectedRegret [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r : ℝ) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun P ↦ ∫ w, regret X x (e w) ∂P) '' wassersteinBall P₀ r)

/-- Unapplied definitional unfolding of `worstCaseExpectedRegret`. -/
theorem worstCaseExpectedRegret_def [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r : ℝ) (X : Set (Fin n → ℝ)) :
    worstCaseExpectedRegret e P₀ r X = fun x ↦
      sSup ((fun P ↦ ∫ w, regret X x (e w) ∂P) '' wassersteinBall P₀ r) :=
  rfl

/-- Evaluation of `worstCaseExpectedRegret`. -/
@[simp, grind =]
theorem worstCaseExpectedRegret_apply [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r : ℝ) (X : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    worstCaseExpectedRegret e P₀ r X x =
      sSup ((fun P ↦ ∫ w, regret X x (e w) ∂P) '' wassersteinBall P₀ r) :=
  rfl

section FiniteDimExpectedRegret

variable [FiniteDimensional ℝ W]

private lemma integrable_dotProduct [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ)) {P : Measure W} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 1 P) (x : Fin n → ℝ) :
    Integrable (fun w : W ↦ dotProduct (e w) x) P := by
  have hcont : Continuous (fun w : W ↦ dotProduct (e w) x) := by
    have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
    change Continuous (fun w : W ↦ ∑ i : Fin n, e w i * x i)
    fun_prop
  have hnorm_int : Integrable (fun w : W ↦ ‖w‖) P := (hP.memLp_id.integrable le_rfl).norm
  refine Integrable.mono' (hnorm_int.const_mul (dualNorm e x)) hcont.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, mul_comm]
  exact abs_dotProduct_le_norm_mul_dualNorm e w x

private lemma iSup_erealExpectation_eq_of_dualInner_threshold [MeasurableSpace W] [BorelSpace W]
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {f : W → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀)
    {lamStar : ℝ} (hlamStar : 0 ≤ lamStar)
    (hdual : ∀ {lam : ℝ}, 0 ≤ lam → ∀ w : W,
      dualInner f lam w = if lamStar ≤ lam then ((f w : ℝ) : EReal) else ⊤) :
    (⨆ P ∈ wassersteinBall P₀ r, erealExpectation P f) =
      (((∫ w, f w ∂P₀) + r * lamStar : ℝ) : EReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [wassersteinBall_zero_eq_singleton P₀ hP₀, iSup_singleton,
      erealExpectation_eq_coe_integral hf_int]
    simp
  · rw [strong_duality hP₀ hr_pos hf_meas hf_int]
    refine le_antisymm ?_ ?_
    · refine le_trans (iInf₂_le_of_le lamStar hlamStar le_rfl) ?_
      have hinner : ∀ w : W, dualInner f lamStar w = ((f w : ℝ) : EReal) := fun w ↦ by
        rw [hdual hlamStar w]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot
      have hfin : ∀ w : W, dualInner f lamStar w < ⊤ := fun w ↦ by
        rw [hinner]
        exact EReal.coe_lt_top _
      have htoReal : (fun w : W ↦ (dualInner f lamStar w).toReal) = f := by
        ext w
        rw [hinner, EReal.toReal_coe]
      rw [wassersteinDualValue_eq_coe_add_integral r lamStar hfin (by rwa [htoReal]), htoReal,
        EReal.coe_le_coe_iff]
      linarith [mul_comm lamStar r]
    · refine le_iInf₂ fun lam hlam ↦ ?_
      by_cases hge : lamStar ≤ lam
      · have hinner : ∀ w : W, dualInner f lam w = ((f w : ℝ) : EReal) := fun w ↦ by
          rw [hdual hlam w]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hge hnot
        have hfin : ∀ w : W, dualInner f lam w < ⊤ := fun w ↦ by
          rw [hinner]
          exact EReal.coe_lt_top _
        have htoReal : (fun w : W ↦ (dualInner f lam w).toReal) = f := by
          ext w
          rw [hinner, EReal.toReal_coe]
        rw [wassersteinDualValue_eq_coe_add_integral r lam hfin (by rwa [htoReal]), htoReal,
          EReal.coe_le_coe_iff]
        have hmul : r * lamStar ≤ lam * r := by
          rw [mul_comm lam r]
          exact mul_le_mul_of_nonneg_left hge hr
        linarith
      · have hinner : ∀ w : W, dualInner f lam w = ⊤ := fun w ↦ by
          rw [hdual hlam w]
          exact ite_eq_right_iff.mpr fun hle' ↦ absurd hle' hge
        have htop : (∫⁻ w, (dualInner f lam w).toENNReal ∂P₀) = ⊤ := by simp [hinner]
        rw [wassersteinDualValue_eq_top_of_lintegral_eq_top hf_int r lam htop]
        exact le_top

/-- **Extended-real worst-case expected regret** (`formulation.tex`, Section 2.1, Theorem 2
`thm:DRRO`, Eq. 7 `eq:worst_case_expec_reform`): for `0 ≤ r`, nonempty compact
`X : Set (Fin n → ℝ)`, `P₀ ∈ FiniteFirstMomentMeasures (W := W)`, and `x : Fin n → ℝ`,
`⨆ P ∈ wassersteinBall P₀ r, erealExpectation P (fun w ↦ regret X x (e w)) =
((∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x : EReal)`. -/
theorem worstCaseExpectedRegret_ereal_eq [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) :
    (⨆ P ∈ wassersteinBall P₀ r, erealExpectation P (fun w ↦ regret X x (e w))) =
      (((∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x : ℝ) : EReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  exact iSup_erealExpectation_eq_of_dualInner_threshold hP₀ hr
    (lipschitzWith_regret e hX_ne hX_comp x).continuous.measurable
    (integrable_regret e hX_ne hX_comp x hP₀.2)
    (supDualNormDist_nonneg e hX_ne hX_comp x)
    (fun hlam w ↦ dualInner_regret_eq e hX_ne hX_comp x hlam w)

/-- **Worst-Case Expected Regret** (`formulation.tex`, Section 2.1, Theorem 2 `thm:DRRO`, Eq. 7
`eq:worst_case_expec_reform`): for `0 ≤ r`, nonempty compact `X : Set (Fin n → ℝ)`,
`P₀ ∈ FiniteFirstMomentMeasures (W := W)`, and `x : Fin n → ℝ`,
`sSup ((fun P ↦ ∫ w, regret X x (e w) ∂P) '' wassersteinBall P₀ r) =
(∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x`. -/
theorem worstCaseExpectedRegret_eq [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) :
    sSup ((fun P ↦ ∫ w, regret X x (e w) ∂P) '' wassersteinBall P₀ r) =
      (∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x := by
  have hball_ne : (wassersteinBall P₀ r).Nonempty := ⟨P₀, self_mem_wassersteinBall hP₀ r⟩
  have hsup : (⨆ P ∈ wassersteinBall P₀ r,
      (((∫ w, regret X x (e w) ∂P : ℝ) : EReal))) =
      (((∫ w, regret X x (e w) ∂P₀) + r * supDualNormDist e X x : ℝ) : EReal) := by
    have hcongr : (⨆ P ∈ wassersteinBall P₀ r, erealExpectation P (fun w ↦ regret X x (e w))) =
        ⨆ P ∈ wassersteinBall P₀ r, (((∫ w, regret X x (e w) ∂P : ℝ) : EReal)) := by
      refine iSup_congr fun P ↦ iSup_congr fun hP ↦ ?_
      have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
      exact erealExpectation_eq_coe_integral
        (integrable_regret e hX_ne hX_comp x (mem_wassersteinBall_iff.mp hP).2.1)
    rw [← hcongr]
    exact worstCaseExpectedRegret_ereal_eq e hX_ne hX_comp hP₀ hr x
  exact sSup_image_eq_of_iSup_coe_eq hball_ne hsup

/-- Integrability of `w ↦ inf_{y ∈ X} (e w)ᵀ y` under any finite-first-moment Borel probability
measure `P₀` when `X` is nonempty and compact. -/
theorem integrable_sInf_dotProduct [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 1 P₀) :
    Integrable (fun w : W ↦ sInf ((fun y : Fin n → ℝ ↦ dotProduct (e w) y) '' X)) P₀ := by
  rcases hX_ne with ⟨x₀, _⟩
  have heq : (fun w : W ↦ sInf ((fun y : Fin n → ℝ ↦ dotProduct (e w) y) '' X)) =
      fun w : W ↦ dotProduct (e w) x₀ - regret X x₀ (e w) := by
    ext w
    rw [regret_def]
    ring
  rw [heq]
  exact (integrable_dotProduct e hP₀ x₀).sub (integrable_regret e ⟨x₀, ‹_›⟩ hX_comp x₀ hP₀)

/-- Additive constant shift between `worstCaseExpectedRegret e P₀ r X` and
`drroReducedObj e P₀ r X` (`formulation.tex`, Eq. 85 in the proof of `thm:DRRO`). -/
theorem worstCaseExpectedRegret_eq_drroReducedObj_sub [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) :
    worstCaseExpectedRegret e P₀ r X x =
      drroReducedObj e P₀ r X x -
        ∫ w, sInf ((fun y : Fin n → ℝ ↦ dotProduct (e w) y) '' X) ∂P₀ := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  rw [worstCaseExpectedRegret_apply, worstCaseExpectedRegret_eq e hX_ne hX_comp hP₀ hr x,
    drroReducedObj_apply]
  have hint_dot := integrable_dotProduct e hP₀.2 x
  have hint_inf := integrable_sInf_dotProduct e hX_ne hX_comp hP₀.2
  have hreg_int : ∫ w, regret X x (e w) ∂P₀ =
      (∫ w, dotProduct (e w) x ∂P₀) -
        ∫ w, sInf ((fun y : Fin n → ℝ ↦ dotProduct (e w) y) '' X) ∂P₀ := by
    simp_rw [regret_def]
    exact integral_sub hint_dot hint_inf
  rw [hreg_int]
  ring

/-- **Optimal Solution Equivalence** (`formulation.tex`, Section 2.1, Theorem 2 `thm:DRRO`,
Eq. 8 `eq:DRRO_reduction`): `x* ∈ X` minimizes worst-case expected regret over `X` if and only
if `x*` minimizes `drroReducedObj e P₀ r X` over `X`. -/
theorem isMinOn_worstCaseExpectedRegret_iff [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) {xStar : Fin n → ℝ} :
    IsMinOn (worstCaseExpectedRegret e P₀ r X) X xStar ↔
      IsMinOn (drroReducedObj e P₀ r X) X xStar := by
  refine ⟨fun hmin x hx ↦ ?_, fun hmin x hx ↦ ?_⟩
  · have hle := hmin hx
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [worstCaseExpectedRegret_eq_drroReducedObj_sub e hX_ne hX_comp hP₀ hr xStar,
      worstCaseExpectedRegret_eq_drroReducedObj_sub e hX_ne hX_comp hP₀ hr x] at hle
    exact (sub_le_sub_iff_right _).mp hle
  · have hle := hmin hx
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [worstCaseExpectedRegret_eq_drroReducedObj_sub e hX_ne hX_comp hP₀ hr xStar,
      worstCaseExpectedRegret_eq_drroReducedObj_sub e hX_ne hX_comp hP₀ hr x]
    exact sub_le_sub_right hle _

end FiniteDimExpectedRegret

end WorstCaseExpectedRegret

/-! ### 3. Remark 1 (`Regularization`) and Remark 2 (`Interpolation`) -/

section RegularizationAndInterpolation

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Sharpness of the Lipschitz modulus** (`formulation.tex`, Section 2.1, Remark 1
`Regularization`): `supDualNormDist e X x` is the least Lipschitz constant of
`w ↦ regret X x (e w)` on `W`. -/
theorem isLeast_lipschitzWith_regret (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    IsLeast {L : ℝ≥0 | LipschitzWith L (fun w : W ↦ regret X x (e w))}
      ⟨supDualNormDist e X x, supDualNormDist_nonneg e hX_ne hX_comp x⟩ := by
  refine ⟨lipschitzWith_regret e hX_ne hX_comp x, fun L hL ↦ ?_⟩
  change supDualNormDist e X x ≤ (L : ℝ)
  obtain ⟨v, hv, hv_eq⟩ := exists_mem_dualNorm_eq_supDualNormDist e hX_ne hX_comp x
  obtain ⟨w, hw1, hw_eq⟩ := exists_norm_le_one_dotProduct_eq e (x - v)
  have hcont : Continuous (fun y : Fin n → ℝ ↦ dotProduct (e w) (x - y)) := by
    change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, e w i * (x i - y i))
    fun_prop
  have hbdd : BddAbove ((fun y : Fin n → ℝ ↦ dotProduct (e w) (x - y)) '' X) :=
    (hX_comp.image hcont).bddAbove
  have hdot_le : dotProduct (e w) (x - v) ≤ regret X x (e w) := by
    rw [regret_eq_sSup hX_ne hX_comp]
    exact le_csSup hbdd ⟨v, hv, rfl⟩
  have h0 : regret X x (e 0) = 0 := by
    rw [regret_eq_sSup hX_ne hX_comp]
    have himg : ((fun y : Fin n → ℝ ↦ dotProduct (e 0) (x - y)) '' X) = {0} := by
      ext r
      simp only [mem_image, map_zero, zero_dotProduct, mem_singleton_iff]
      obtain ⟨y₀, hy₀⟩ := hX_ne
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨y₀, hy₀, hr.symm⟩⟩
    rw [himg, csSup_singleton]
  have hlip := hL.dist_le_mul w 0
  rw [Real.dist_eq, h0, sub_zero, dist_zero_right] at hlip
  calc
    supDualNormDist e X x = dualNorm e (x - v) := hv_eq.symm
    _ = dotProduct (e w) (x - v) := hw_eq.symm
    _ ≤ regret X x (e w) := hdot_le
    _ ≤ |regret X x (e w)| := le_abs_self _
    _ ≤ (L : ℝ) * ‖w‖ := hlip
    _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left hw1 L.coe_nonneg
    _ = (L : ℝ) := mul_one _

/-- **Smallest enclosing dual-norm ball radius** (`formulation.tex`, Section 2.1, Remark 1
`Regularization`): `supDualNormDist e X x` is the least radius `R ≥ 0` such that every `v ∈ X`
satisfies `dualNorm e (x - v) ≤ R`. -/
theorem isLeast_enclosing_dualNormBall_radius (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    IsLeast {R : ℝ | 0 ≤ R ∧ ∀ v ∈ X, dualNorm e (x - v) ≤ R} (supDualNormDist e X x) := by
  have hbdd : BddAbove ((fun v : Fin n → ℝ ↦ dualNorm e (x - v)) '' X) :=
    (hX_comp.image ((continuous_dualNorm e).comp (continuous_const.sub continuous_id))).bddAbove
  refine ⟨⟨supDualNormDist_nonneg e hX_ne hX_comp x, fun v hv ↦ le_csSup hbdd ⟨v, hv, rfl⟩⟩, ?_⟩
  rintro R ⟨_, hR⟩
  obtain ⟨v, hv, hv_eq⟩ := exists_mem_dualNorm_eq_supDualNormDist e hX_ne hX_comp x
  rw [← hv_eq]
  exact hR v hv

/-- **Norm-bounded worst-case regret identity** (`formulation.tex`, Section 2.1, Remark 2
`Interpolation`, display before Eq. 10):
`sup_{‖w‖ ≤ 1} R(x, w) = sup_{v ∈ X} ‖x - v‖_*`. -/
theorem sSup_regret_closedBall_eq_supDualNormDist (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    sSup ((fun w : W ↦ regret X x (e w)) '' Metric.closedBall (0 : W) 1) =
      supDualNormDist e X x := by
  have hball_ne : (Metric.closedBall (0 : W) 1).Nonempty :=
    Metric.nonempty_closedBall.mpr zero_le_one
  have hcont_reg : Continuous (fun w : W ↦ regret X x (e w)) :=
    (lipschitzWith_regret e hX_ne hX_comp x).continuous
  have hbdd_reg : BddAbove ((fun w : W ↦ regret X x (e w)) '' Metric.closedBall (0 : W) 1) :=
    ((isCompact_closedBall (0 : W) 1).image hcont_reg).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le (hball_ne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
    calc
      regret X x (e w) ≤ |regret X x (e w)| := le_abs_self _
      _ ≤ supDualNormDist e X x * ‖w‖ := abs_regret_le e hX_ne hX_comp x w
      _ ≤ supDualNormDist e X x * 1 :=
        mul_le_mul_of_nonneg_left hw1 (supDualNormDist_nonneg e hX_ne hX_comp x)
      _ = supDualNormDist e X x := mul_one _
  · obtain ⟨v, hv, hv_eq⟩ := exists_mem_dualNorm_eq_supDualNormDist e hX_ne hX_comp x
    obtain ⟨w, hw1, hw_eq⟩ := exists_norm_le_one_dotProduct_eq e (x - v)
    have hcont_dot : Continuous (fun y : Fin n → ℝ ↦ dotProduct (e w) (x - y)) := by
      change Continuous (fun y : Fin n → ℝ ↦ ∑ i : Fin n, e w i * (x i - y i))
      fun_prop
    have hbdd_dot : BddAbove ((fun y : Fin n → ℝ ↦ dotProduct (e w) (x - y)) '' X) :=
      (hX_comp.image hcont_dot).bddAbove
    have hdot_le : dotProduct (e w) (x - v) ≤ regret X x (e w) := by
      rw [regret_eq_sSup hX_ne hX_comp]
      exact le_csSup hbdd_dot ⟨v, hv, rfl⟩
    have hw_mem : w ∈ Metric.closedBall (0 : W) 1 := by
      simpa [Metric.mem_closedBall] using hw1
    calc
      supDualNormDist e X x = dualNorm e (x - v) := hv_eq.symm
      _ = dotProduct (e w) (x - v) := hw_eq.symm
      _ ≤ regret X x (e w) := hdot_le
      _ ≤ sSup ((fun u : W ↦ regret X x (e u)) '' Metric.closedBall (0 : W) 1) :=
        le_csSup hbdd_reg ⟨w, hw_mem, rfl⟩

/-- **Interpolation objective identity** (`formulation.tex`, Section 2.1, Remark 2
`Interpolation`, Eq. 10 `eq:interpolate`):
`drroReducedObj e P₀ r X x = (∫ w, dotProduct (e w) x ∂P₀) + r * sup_{‖w‖ ≤ 1} R(x, w)`. -/
theorem drroReducedObj_eq_interpolation [MeasurableSpace W] (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    (P₀ : Measure W) (r : ℝ)
    {X : Set (Fin n → ℝ)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (x : Fin n → ℝ) :
    drroReducedObj e P₀ r X x =
      (∫ w, dotProduct (e w) x ∂P₀) +
        r * sSup ((fun w : W ↦ regret X x (e w)) '' Metric.closedBall (0 : W) 1) := by
  rw [drroReducedObj_apply, sSup_regret_closedBall_eq_supDualNormDist e hX_ne hX_comp x]

end RegularizationAndInterpolation

/-! ### 4. Section 2.3 (`Comparison to Distributionally Robust Optimization`) -/

section ComparisonToDRO

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Fenchel conjugate identity for the linear cost `w ↦ (e w)ᵀ x`:
`dualInner (fun u ↦ dotProduct (e u) x) lam w` equals `dotProduct (e w) x` if
`dualNorm e x ≤ lam` and `⊤` otherwise. -/
theorem dualInner_dotProduct_eq (e : W ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (w : W) :
    dualInner (fun u : W ↦ dotProduct (e u) x) lam w =
      if dualNorm e x ≤ lam then ((dotProduct (e w) x : ℝ) : EReal) else ⊤ := by
  rw [dualInner_def]
  exact iSup_shift_dotProduct_sub_norm e hlam w x

/-- **Extended-real worst-case expected cost** (`formulation.tex`, Section 2.3, Eq. 15
`eq:DRO_reform`): for `0 ≤ r`, `P₀ ∈ FiniteFirstMomentMeasures (W := W)`, and `x : Fin n → ℝ`,
`⨆ P ∈ wassersteinBall P₀ r, erealExpectation P (fun w ↦ dotProduct (e w) x) =
((∫ w, dotProduct (e w) x ∂P₀) + r * dualNorm e x : EReal)`. -/
theorem worstCaseExpectedCost_ereal_eq [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) :
    (⨆ P ∈ wassersteinBall P₀ r, erealExpectation P (fun w ↦ dotProduct (e w) x)) =
      (((∫ w, dotProduct (e w) x ∂P₀) + r * dualNorm e x : ℝ) : EReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hf_meas : Measurable (fun w : W ↦ dotProduct (e w) x) := by
    have hcont : Continuous (fun w : W ↦ dotProduct (e w) x) := by
      have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
      change Continuous (fun w : W ↦ ∑ i : Fin n, e w i * x i)
      fun_prop
    exact hcont.measurable
  exact iSup_erealExpectation_eq_of_dualInner_threshold hP₀ hr hf_meas
    (integrable_dotProduct e hP₀.2 x) (dualNorm_nonneg e x)
    (fun hlam w ↦ dualInner_dotProduct_eq e x hlam w)

/-- **DRO worst-case expected cost** (`formulation.tex`, Section 2.3, Eq. 15 `eq:DRO_reform`):
for `0 ≤ r`, `P₀ ∈ FiniteFirstMomentMeasures (W := W)`, and `x : Fin n → ℝ`,
`sSup ((fun P ↦ ∫ w, dotProduct (e w) x ∂P) '' wassersteinBall P₀ r) =
(∫ w, dotProduct (e w) x ∂P₀) + r * dualNorm e x`. -/
theorem worstCaseExpectedCost_eq [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ₗ[ℝ] (Fin n → ℝ))
    {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) :
    sSup ((fun P ↦ ∫ w, dotProduct (e w) x ∂P) '' wassersteinBall P₀ r) =
      (∫ w, dotProduct (e w) x ∂P₀) + r * dualNorm e x := by
  have hball_ne : (wassersteinBall P₀ r).Nonempty := ⟨P₀, self_mem_wassersteinBall hP₀ r⟩
  have hsup : (⨆ P ∈ wassersteinBall P₀ r,
      (((∫ w, dotProduct (e w) x ∂P : ℝ) : EReal))) =
      (((∫ w, dotProduct (e w) x ∂P₀) + r * dualNorm e x : ℝ) : EReal) := by
    have hcongr : (⨆ P ∈ wassersteinBall P₀ r,
        erealExpectation P (fun w ↦ dotProduct (e w) x)) =
        ⨆ P ∈ wassersteinBall P₀ r, (((∫ w, dotProduct (e w) x ∂P : ℝ) : EReal)) := by
      refine iSup_congr fun P ↦ iSup_congr fun hP ↦ ?_
      have : IsProbabilityMeasure P := (mem_wassersteinBall_iff.mp hP).1
      exact erealExpectation_eq_coe_integral
        (integrable_dotProduct e (mem_wassersteinBall_iff.mp hP).2.1 x)
    rw [← hcongr]
    exact worstCaseExpectedCost_ereal_eq e hP₀ hr x
  exact sSup_image_eq_of_iSup_coe_eq hball_ne hsup

end ComparisonToDRO

/-! ### 5. Figure 1 Two-Dimensional Euclidean Disk Witness (`fig:simple_example`) -/

section FigureOneWitness

/-- The two-dimensional Euclidean disk `X = {x ∈ ℝ² | ‖x - (1, 1)‖₂ ≤ 1}` from Figure 1
(`formulation.tex`, Section 2.3, Fig. 1 `fig:simple_example`). -/
def fig1Disk : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | dist (WithLp.toLp 2 x) (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)) ≤ 1}

/-- Quadratic coordinate characterization of `fig1Disk`. -/
theorem mem_fig1Disk_iff (x : Fin 2 → ℝ) :
    x ∈ fig1Disk ↔ (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 ≤ 1 := by
  change dist (WithLp.toLp 2 x) (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)) ≤ 1 ↔ _
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnonneg : 0 ≤ (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 := by positivity
  exact ⟨fun h ↦ Real.sqrt_le_one.mp h, fun h ↦ Real.sqrt_le_one.mpr h⟩

/-- `![1, 1]` lies in `fig1Disk`, so `fig1Disk` is nonempty. -/
theorem fig1Disk_nonempty : fig1Disk.Nonempty :=
  ⟨![1, 1], by simp [mem_fig1Disk_iff]⟩

/-- `fig1Disk` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_fig1Disk : IsCompact fig1Disk := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq : fig1Disk = {x : Fin 2 → ℝ | (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 ≤ 1} := by
      ext x
      exact mem_fig1Disk_iff x
    rw [heq]
    refine isClosed_le ?_ continuous_const
    fun_prop
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [mem_fig1Disk_iff] at hx
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_two,
      Real.norm_eq_abs, Fin.forall_fin_two]
    have h0 : (x 0 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1 - 1)]
    have h1 : (x 1 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0 - 1)]
    have ha0 : |x 0 - 1| ≤ 1 := by nlinarith [abs_nonneg (x 0 - 1), sq_abs (x 0 - 1)]
    have ha1 : |x 1 - 1| ≤ 1 := by nlinarith [abs_nonneg (x 1 - 1), sq_abs (x 1 - 1)]
    rw [abs_le] at ha0 ha1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma norm_toLp_top_fin2 (z : Fin 2 → ℝ) :
    ‖WithLp.toLp ⊤ z‖ = max |z 0| |z 1| := by
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · exact le_ciSup (Finite.bddAbove_range fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ z) i‖) 0
    · exact le_ciSup (Finite.bddAbove_range fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ z) i‖) 1

/-- Exact closed-form evaluation of the `ℓ∞` regularizer on the Figure 1 disk:
`sup_{v ∈ fig1Disk} ‖x - v‖_∞ = max |x 0 - 1| |x 1 - 1| + 1`. -/
theorem supDualNormDist_piLp_one_fig1Disk (x : Fin 2 → ℝ) :
    supDualNormDist (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) fig1Disk x =
      max |x 0 - 1| |x 1 - 1| + 1 := by
  let e₁ := WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)
  have hcont : Continuous (fun v : Fin 2 → ℝ ↦ dualNorm e₁ (x - v)) :=
    (continuous_dualNorm e₁).comp (continuous_const.sub continuous_id)
  have hbdd : BddAbove ((fun v : Fin 2 → ℝ ↦ dualNorm e₁ (x - v)) '' fig1Disk) :=
    (isCompact_fig1Disk.image hcont).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le (fig1Disk_nonempty.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [dualNorm_piLp_one_eq_norm_toLp_top, norm_toLp_top_fin2, max_le_iff]
    rw [mem_fig1Disk_iff] at hv
    have hv0_sq : (v 0 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 1 - 1)]
    have hv1_sq : (v 1 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0 - 1)]
    have hv0 : |v 0 - 1| ≤ 1 := by nlinarith [abs_nonneg (v 0 - 1), sq_abs (v 0 - 1)]
    have hv1 : |v 1 - 1| ≤ 1 := by nlinarith [abs_nonneg (v 1 - 1), sq_abs (v 1 - 1)]
    have hsub0 : |x 0 - v 0| ≤ |x 0 - 1| + |v 0 - 1| := by
      have : x 0 - v 0 = (x 0 - 1) - (v 0 - 1) := by ring
      rw [this]
      exact abs_sub _ _
    have hsub1 : |x 1 - v 1| ≤ |x 1 - 1| + |v 1 - 1| := by
      have : x 1 - v 1 = (x 1 - 1) - (v 1 - 1) := by ring
      rw [this]
      exact abs_sub _ _
    simp only [Pi.sub_apply]
    exact ⟨by linarith [le_max_left |x 0 - 1| |x 1 - 1|],
      by linarith [le_max_right |x 0 - 1| |x 1 - 1|]⟩
  · by_cases hcmp : |x 1 - 1| ≤ |x 0 - 1|
    · rw [max_eq_left hcmp]
      let v : Fin 2 → ℝ := ![if 1 ≤ x 0 then (0 : ℝ) else 2, 1]
      have hv_mem : v ∈ fig1Disk := by
        rw [mem_fig1Disk_iff]
        dsimp [v]
        split_ifs <;> norm_num
      have hcoord : |x 0 - 1| + 1 ≤ |x 0 - v 0| := by
        dsimp [v]
        split_ifs with h1
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · push Not at h1
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
          linarith
      calc
        |x 0 - 1| + 1 ≤ |x 0 - v 0| := hcoord
        _ ≤ max |x 0 - v 0| |x 1 - v 1| := le_max_left _ _
        _ = dualNorm e₁ (x - v) := by
          rw [dualNorm_piLp_one_eq_norm_toLp_top, norm_toLp_top_fin2]
          rfl
        _ ≤ supDualNormDist e₁ fig1Disk x := le_csSup hbdd ⟨v, hv_mem, rfl⟩
    · push Not at hcmp
      rw [max_eq_right hcmp.le]
      let v : Fin 2 → ℝ := ![1, if 1 ≤ x 1 then (0 : ℝ) else 2]
      have hv_mem : v ∈ fig1Disk := by
        rw [mem_fig1Disk_iff]
        dsimp [v]
        split_ifs <;> norm_num
      have hcoord : |x 1 - 1| + 1 ≤ |x 1 - v 1| := by
        dsimp [v]
        split_ifs with h1
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · push Not at h1
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
          linarith
      calc
        |x 1 - 1| + 1 ≤ |x 1 - v 1| := hcoord
        _ ≤ max |x 0 - v 0| |x 1 - v 1| := le_max_right _ _
        _ = dualNorm e₁ (x - v) := by
          rw [dualNorm_piLp_one_eq_norm_toLp_top, norm_toLp_top_fin2]
          rfl
        _ ≤ supDualNormDist e₁ fig1Disk x := le_csSup hbdd ⟨v, hv_mem, rfl⟩

/-- `![1, 1]` uniquely minimizes the DRRO regularizer `supDualNormDist ... fig1Disk` on
`fig1Disk` with minimum value `1` (`formulation.tex`, Section 2.3, Fig. 1). -/
theorem isMinOn_supDualNormDist_piLp_one_fig1Disk :
    supDualNormDist (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) fig1Disk (![1, 1] : Fin 2 → ℝ) = 1 ∧
      IsMinOn (supDualNormDist (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) fig1Disk) fig1Disk
        (![1, 1] : Fin 2 → ℝ) ∧
      ∀ x ∈ fig1Disk,
        supDualNormDist (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) fig1Disk x ≤ 1 →
          x = (![1, 1] : Fin 2 → ℝ) := by
  have hval :
      supDualNormDist (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) fig1Disk (![1, 1] : Fin 2 → ℝ) = 1 := by
    rw [supDualNormDist_piLp_one_fig1Disk]
    simp
  refine ⟨hval, fun x _ ↦ ?_, fun x _ hle ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [hval, supDualNormDist_piLp_one_fig1Disk]
    have h0 : 0 ≤ max |x 0 - 1| |x 1 - 1| := le_max_of_le_left (abs_nonneg _)
    linarith
  · rw [supDualNormDist_piLp_one_fig1Disk] at hle
    have hmax0 : max |x 0 - 1| |x 1 - 1| ≤ 0 := by linarith
    rw [max_le_iff] at hmax0
    have hx0 : x 0 = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp hmax0.1)
    have hx1 : x 1 = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp hmax0.2)
    ext i
    fin_cases i
    · exact hx0
    · exact hx1

/-- Unlike the DRRO regularizer, the DRO regularizer `‖x‖_∞` is NOT minimized at `![1, 1]` on
`fig1Disk`: `![1 - 1 / Real.sqrt 2, 1 - 1 / Real.sqrt 2] ∈ fig1Disk` has strictly smaller
`ℓ∞` norm `1 - 1 / Real.sqrt 2 < 1` (`formulation.tex`, Section 2.3, Fig. 1). -/
theorem not_isMinOn_dualNorm_piLp_one_fig1Disk :
    let xDro : Fin 2 → ℝ := ![1 - 1 / Real.sqrt 2, 1 - 1 / Real.sqrt 2]
    xDro ∈ fig1Disk ∧
      dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) xDro = 1 - 1 / Real.sqrt 2 ∧
      dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) xDro <
        dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) (![1, 1] : Fin 2 → ℝ) ∧
      ¬ IsMinOn (dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ))) fig1Disk (![1, 1] : Fin 2 → ℝ) := by
  intro xDro
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_gt_one : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hmem : xDro ∈ fig1Disk := by
    rw [mem_fig1Disk_iff]
    dsimp [xDro]
    nlinarith
  have hpos : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one hsqrt_pos]
    exact hsqrt_gt_one
  have hnorm_dro :
      dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) xDro = 1 - 1 / Real.sqrt 2 := by
    rw [dualNorm_piLp_one_eq_norm_toLp_top, norm_toLp_top_fin2]
    dsimp [xDro]
    rw [abs_of_pos hpos, max_self]
  have hnorm_center :
      dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) (![1, 1] : Fin 2 → ℝ) = 1 := by
    rw [dualNorm_piLp_one_eq_norm_toLp_top, norm_toLp_top_fin2]
    simp
  have hlt :
      dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) xDro <
        dualNorm (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)) (![1, 1] : Fin 2 → ℝ) := by
    rw [hnorm_dro, hnorm_center]
    have hdiv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hsqrt_pos
    linarith
  refine ⟨hmem, hnorm_dro, hlt, fun hmin ↦ ?_⟩
  exact not_le_of_gt hlt (hmin hmem)

/-- Concrete instantiation of `worstCaseExpectedRegret_eq` and `worstCaseExpectedCost_eq` on the
Figure 1 disk with `P₀ = Measure.dirac (WithLp.toLp 1 ![-1 / 2, 2])` and `r = 1`. -/
theorem fig1_dirac_unit_radius_values (x : Fin 2 → ℝ) :
    let e₁ := WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)
    let P₀ : Measure (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
      Measure.dirac (WithLp.toLp 1 (![-1 / 2, 2] : Fin 2 → ℝ))
    worstCaseExpectedRegret e₁ P₀ 1 fig1Disk x =
      (∫ w, regret fig1Disk x (e₁ w) ∂P₀) + (max |x 0 - 1| |x 1 - 1| + 1) ∧
    drroReducedObj e₁ P₀ 1 fig1Disk x =
      (-1 / 2) * x 0 + 2 * x 1 + (max |x 0 - 1| |x 1 - 1| + 1) ∧
    sSup ((fun P ↦ ∫ w, dotProduct (e₁ w) x ∂P) '' wassersteinBall P₀ 1) =
      (-1 / 2) * x 0 + 2 * x 1 + max |x 0| |x 1| := by
  intro e₁ P₀
  have hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
    mem_finiteFirstMomentMeasures_iff.mpr
      ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 1 (WithLp.toLp 1 (![-1 / 2, 2] : Fin 2 → ℝ))⟩
  have hint_dot : ∫ w, dotProduct (e₁ w) x ∂P₀ = (-1 / 2) * x 0 + 2 * x 1 := by
    dsimp [P₀]
    rw [integral_dirac]
    simp [e₁, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [worstCaseExpectedRegret_apply,
      worstCaseExpectedRegret_eq e₁ fig1Disk_nonempty isCompact_fig1Disk hP₀ zero_le_one x,
      one_mul, supDualNormDist_piLp_one_fig1Disk]
  · rw [drroReducedObj_apply, hint_dot, one_mul, supDualNormDist_piLp_one_fig1Disk]
  · rw [worstCaseExpectedCost_eq e₁ hP₀ zero_le_one x, hint_dot, one_mul,
      dualNorm_piLp_one_eq_norm_toLp_top, norm_toLp_top_fin2]

end FigureOneWitness

end Papers.arxiv_2412_15406
