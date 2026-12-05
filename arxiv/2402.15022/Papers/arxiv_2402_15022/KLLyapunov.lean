module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Papers.arxiv_2402_15022.NonconvexConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lyapunov Function, Descent-Ascent, and Subdifferential Bounds for MTA (Section 4.3)

Formalizes the Lyapunov construction and Lemmas 4.5–4.8 of Section 4.3 in
Yassine Nabou and Ion Necoara, *Moving higher-order Taylor approximations method for smooth
constrained minimization problems* (`arXiv:2402.15022`,
`ex_article_rev2.tex`).

## Main declarations

- `mtaLyapunov`, `mtaLyapunovEReal`, `continuous_mtaLyapunov`, `mtaTripletNorm`
- `mta_primalLagrangian_descent_ascent`, `counterexample_lemma4_5_plus_sign`
- `mtaLyapunovSubgradCLM`, `norm_mtaLyapunovSubgradCLM_le`,
  `mtaLyapunovSubgradCLM_mem_limitingSubdiff`, `mem_limitingSubdiff_mtaLyapunovEReal_iff`,
  `zero_mem_limitingSubdiff_mtaLyapunovEReal_iff`, `IsPrimalLagrangianCrit`,
  `IsMTALyapunovSubgrad`, `IsMTALyapunovCrit`, `mtaLyapunov_crit_iff`
- `mtaLyapunovTheta1`, `mtaLyapunovTheta2`, `mtaLyapunovM`, `mtaLyapunov_descent`,
  `mtaLyapunov_tendsto_of_bounded_below`
- `mtaLyapunovBeta1`, `mtaLyapunovBeta2`,
  `exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained`,
  `nonvacuity_mta_lyapunov_hypotheses`, `disproof_lemma4_8`,
  `disproof_lemma4_8_missing_reg_deriv`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Lemma 4.5 (`\label{th:3}`, lines 656–698):
  `mta_primalLagrangian_descent_ascent`.
- Unnumbered critical-point lemma (lines 702–729): `mtaLyapunov`, `mtaLyapunov_crit_iff`,
  `mem_limitingSubdiff_mtaLyapunovEReal_iff`, `zero_mem_limitingSubdiff_mtaLyapunovEReal_iff`.
- Lemma 4.7 (`\label{lem:4}`, lines 732–764): `mtaLyapunovTheta1`, `mtaLyapunovTheta2`,
  `mtaLyapunovM`, `mtaLyapunov_descent`, `mtaLyapunov_tendsto_of_bounded_below`.
- Lemma 4.8 (`\label{lem:5}`, lines 771–830):
  `exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained` (`m = 0`),
  `nonvacuity_mta_lyapunov_hypotheses`, `disproof_lemma4_8`
  (Case-2 refutation for constrained `m ≥ 1`), `disproof_lemma4_8_missing_reg_deriv`.

## Formalization Notes

See `README.md#formalization-notes` for Lemma 4.5 (`counterexample_lemma4_5_plus_sign`,
Case 1 repairable sign typo) and Lemma 4.8 (`disproof_lemma4_8`,
`disproof_lemma4_8_missing_reg_deriv`, Case 2 refutation for constrained `m ≥ 1`).
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

private lemma continuous_sum_univ {X A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] {m : ℕ} {f : Fin m → X → A}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin m, f i x) := by
  have key : ∀ s : Finset (Fin m), Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact key Finset.univ

/-! ### 1. Lyapunov Functional and Product Triplet Norm -/

section LyapunovDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Lyapunov function `ξ_p(x; u; z)` (Section 4.3, line 703). -/
noncomputable def mtaLyapunov {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (θ₁ θ₂ : ℝ) (x : E) (u : Fin m → ℝ) (z : E) : ℝ :=
  primalLagrangian F₀ h F x u + (θ₁ / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1) +
    (θ₂ / ((q + 1).factorial : ℝ)) * ‖x - z‖ ^ (q + 1)

theorem mtaLyapunov_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (θ₁ θ₂ : ℝ) (x : E) (u : Fin m → ℝ) (z : E) :
    mtaLyapunov F₀ h F p q θ₁ θ₂ x u z = primalLagrangian F₀ h F x u +
      (θ₁ / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1) +
      (θ₂ / ((q + 1).factorial : ℝ)) * ‖x - z‖ ^ (q + 1) := by rfl

theorem mtaLyapunov_apply {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (θ₁ θ₂ : ℝ) (x : E) (u : Fin m → ℝ) (z : E) :
    mtaLyapunov F₀ h F p q θ₁ θ₂ x u z = F₀ x + h x + (∑ i : Fin m, u i * F i x) +
      (θ₁ / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1) +
      (θ₂ / ((q + 1).factorial : ℝ)) * ‖x - z‖ ^ (q + 1) := by simp [mtaLyapunov_def]

@[simp, grind =]
theorem mtaLyapunov_self {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (θ₁ θ₂ : ℝ) (x : E) (u : Fin m → ℝ) :
    mtaLyapunov F₀ h F p q θ₁ θ₂ x u x = primalLagrangian F₀ h F x u := by simp [mtaLyapunov_def]

/-- Extended-real wrapper of `mtaLyapunov` on `E × (Fin m → ℝ) × E` for `limitingSubdiff` / KL. -/
noncomputable def mtaLyapunovEReal {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (θ₁ θ₂ : ℝ) : (E × (Fin m → ℝ) × E) → EReal :=
  fun w ↦ (mtaLyapunov F₀ h F p q θ₁ θ₂ w.1 w.2.1 w.2.2 : EReal)

theorem mtaLyapunovEReal_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ) (θ₁ θ₂ : ℝ) :
    mtaLyapunovEReal F₀ h F p q θ₁ θ₂ =
      fun w ↦ (mtaLyapunov F₀ h F p q θ₁ θ₂ w.1 w.2.1 w.2.2 : EReal) := by rfl

@[simp, grind =]
theorem mtaLyapunovEReal_apply {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (θ₁ θ₂ : ℝ) (w : E × (Fin m → ℝ) × E) : mtaLyapunovEReal F₀ h F p q θ₁ θ₂ w =
      (mtaLyapunov F₀ h F p q θ₁ θ₂ w.1 w.2.1 w.2.2 : EReal) := by rfl

/-- Joint continuity of `mtaLyapunov` on `E × (Fin m → ℝ) × E` under `HasSmoothData`. -/
theorem continuous_mtaLyapunov [NormedSpace ℝ E] {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p : ℝ} {L_q : Fin m → ℝ} (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (θ₁ θ₂ : ℝ) :
    Continuous (fun w : E × (Fin m → ℝ) × E ↦ mtaLyapunov F₀ h F p q θ₁ θ₂ w.1 w.2.1 w.2.2) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨_, _, _, _, hF₀_cd, _, hF_cd, _, _, hh_cont⟩
  have hsub : Continuous (fun w : E × (Fin m → ℝ) × E ↦ ‖w.1 - w.2.2‖) :=
    continuous_norm.comp (continuous_fst.sub (continuous_snd.comp continuous_snd))
  have hlag : Continuous (fun w : E × (Fin m → ℝ) × E ↦ primalLagrangian F₀ h F w.1 w.2.1) := by
    simp only [primalLagrangian_apply]
    exact ((hF₀_cd.continuous.comp continuous_fst).add (hh_cont.comp continuous_fst)).add
      (continuous_sum_univ fun i ↦ ((continuous_apply i).comp
        (continuous_fst.comp continuous_snd)).mul ((hF_cd i).continuous.comp continuous_fst))
  simp only [mtaLyapunov_def]
  exact (hlag.add (continuous_const.mul (hsub.pow (p + 1)))).add
    (continuous_const.mul (hsub.pow (q + 1)))

/-- `ℓ₁` triplet norm on `E × (Fin m → ℝ) × E` matching Lemma 4.8 (lines 824–828). -/
noncomputable def mtaTripletNorm {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) : ℝ :=
  ‖gx‖ + (∑ i : Fin m, |gu i|) + ‖gz‖

theorem mtaTripletNorm_def {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    mtaTripletNorm gx gu gz = ‖gx‖ + (∑ i : Fin m, |gu i|) + ‖gz‖ := by rfl

@[simp, grind =]
theorem mtaTripletNorm_apply {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    mtaTripletNorm gx gu gz = ‖gx‖ + (∑ i : Fin m, |gu i|) + ‖gz‖ := by rfl

theorem mtaTripletNorm_nonneg {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    0 ≤ mtaTripletNorm gx gu gz :=
  add_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (norm_nonneg _)

theorem mtaTripletNorm_eq_zero_iff {m : ℕ} {gx : E} {gu : Fin m → ℝ} {gz : E} :
    mtaTripletNorm gx gu gz = 0 ↔ gx = 0 ∧ (∀ i, gu i = 0) ∧ gz = 0 := by
  rw [mtaTripletNorm_def]
  have hs : 0 ≤ ∑ i : Fin m, |gu i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨fun h0 ↦ ⟨norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg gz]) (norm_nonneg gx)),
    fun i ↦ abs_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (gu j)).mp
      (le_antisymm (by linarith [norm_nonneg gx, norm_nonneg gz]) hs) i (Finset.mem_univ i),
    norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg gx]) (norm_nonneg gz))⟩,
    by rintro ⟨rfl, hgu, rfl⟩; simp [hgu]⟩

end LyapunovDefs

/-! ### 2. Lemma 4.5: Primal Lagrangian Descent-Ascent and Sign Counterexample -/

section Lemma45

private lemma highOrderTaylorPoly_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (z y : E) :
    Optimization.highOrderTaylorPoly g 1 z y = g z + fderiv ℝ g z (y - z) := by
  simpa using Optimization.highOrderTaylorPoly_succ g 0 z y

private lemma e1_half_norm_sq_props (c : ℝ) :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let fc : E1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - c
    ContDiff ℝ 1 fc ∧ (∀ x : E1, HasGradientAt fc x x) ∧
      Optimization.HasLipschitzIteratedFDeriv fc 1 1 := by
  intro E1 fc
  have hcd : ContDiff ℝ 1 fc := (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub contDiff_const
  have hgrad : ∀ x : E1, HasGradientAt fc x x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)).sub_const c
    rwa [show (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (id x)).comp (ContinuousLinearMap.id ℝ E1)) =
      InnerProductSpace.toDual ℝ E1 x by ext v; simp] at h1
  refine ⟨hcd, hgrad, Optimization.HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv
    ⟨zero_le_one, fun x y v hv ↦ ?_⟩ hcd⟩
  simp only [Optimization.iteratedDirectionalDeriv_one]
  rw [((hgrad x).hasFDerivAt).fderiv, ((hgrad y).hasFDerivAt).fderiv]
  simp only [InnerProductSpace.toDual_apply_apply, ← inner_sub_left]
  exact (abs_real_inner_le_norm (x - y) v).trans (by nlinarith [norm_nonneg (x - y)])

private lemma e1_quad_ball_sublevels_and_mfcq {c : ℝ} (hc : 0 < c)
    (F₀ h : EuclideanSpace ℝ (Fin 1) → ℝ) :
    let F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - c
    HasFeasibleBoundedSublevels F₀ h F ∧ HasMFCQ F := by
  intro F; obtain ⟨_, hgrad, _⟩ := e1_half_norm_sq_props c
  refine ⟨hasFeasibleBoundedSublevels_iff.mpr
    ⟨⟨0, mem_feasibleSet_iff.mpr fun i ↦ by fin_cases i; simp [F]; linarith⟩, fun x₀ _ ↦ ?_⟩,
    hasMFCQ_iff.mpr fun x _ ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨c + 2, fun x hx ↦ ?_⟩
    have hx0 : F 0 x ≤ 0 := mem_feasibleSet_iff.mp (mem_sublevelSet_iff.mp hx).1 0
    simp only [Metric.mem_closedBall, dist_zero_right]; dsimp [F] at hx0; nlinarith [norm_nonneg x]
  · by_cases hx0 : x = 0
    · refine ⟨0, fun i hi ↦ ?_⟩; fin_cases i
      have hact := mem_activeSet_iff.mp hi; simp [F, hx0] at hact; linarith
    · refine ⟨-x, fun i _ ↦ ?_⟩; fin_cases i
      rw [(hgrad x).gradient, inner_neg_right, real_inner_self_eq_norm_sq]
      linarith [pow_pos (norm_pos_iff.mpr hx0) 2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 4.5** (`\label{th:3}`, with `- m η₂` matching line 676 and Lemma 4.7
on line 747): primal Lagrangian descent-ascent inequality for consecutive MTA iterates. -/
theorem mta_primalLagrangian_descent_ascent {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M η₁ η₂ η₃ C_u : ℝ} {L_q M_q : Fin m → ℝ}
    {x_prev x_curr x_next : E} {u_curr u_next : Fin m → ℝ} {Λ_curr Λ_next : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hMq : ∀ i, 0 ≤ M_q i)
    (hCu : ∀ i, u_curr i ≤ C_u) (hdesc : IsMTADescent F₀ h p q M_p M x_curr x_next)
    (hakkt_prev : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_prev x_curr u_curr Λ_curr)
    (hakkt_curr : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u_next Λ_next) :
    primalLagrangian F₀ h F x_next u_next - primalLagrangian F₀ h F x_curr u_curr ≤
      -((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
        ((C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
          ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1) -
        ((M + (∑ i : Fin m, u_next i * (M_q i - L_q i)) - (m : ℝ) * η₂) /
          ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, hLq_pos, hF₀_cd, hF₀_lip, hF_cd, hF_lip, _⟩
  have hkkt_prev := isMTAApproxKKT_iff.mp hakkt_prev
  have hkkt_curr := isMTAApproxKKT_iff.mp hakkt_curr
  have hstep1 := mta_descent_step hp hF₀_cd hF₀_lip hdesc
  have hnext_con : ∀ i : Fin m, ((u_next i * (M_q i - L_q i) - η₂) / ((q + 1).factorial : ℝ)) *
      ‖x_next - x_curr‖ ^ (q + 1) ≤ -u_next i * F i x_next := fun i ↦ by
    have htay := (hF_lip i).hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hq
      (hF_cd i) x_curr x_next
    have h1 := (abs_le.mp htay).2
    have hupp : F i x_next ≤ mtaConModel (F i) q (M_q i) x_next x_curr -
        ((M_q i - L_q i) / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := by
      rw [mtaConModel_def, sub_div, sub_mul]; linarith
    have hmul := mul_le_mul_of_nonneg_left hupp (hkkt_curr.1 i)
    rw [mul_sub, ← mul_assoc] at hmul
    have hcomp := (abs_le.mp (hkkt_curr.2.2.2.1 i)).2
    have hlhs : ((u_next i * (M_q i - L_q i) - η₂) / ((q + 1).factorial : ℝ)) *
        ‖x_next - x_curr‖ ^ (q + 1) = u_next i * ((M_q i - L_q i) / ((q + 1).factorial : ℝ)) *
        ‖x_next - x_curr‖ ^ (q + 1) - (η₂ / ((q + 1).factorial : ℝ)) *
        ‖x_next - x_curr‖ ^ (q + 1) := by ring
    linarith
  have hsum_next := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hnext_con i
  simp only [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_mul, Finset.sum_neg_distrib] at hsum_next
  have hcurr_con : ∀ i : Fin m, -u_curr i * F i x_curr ≤
      ((C_u * (M_q i + L_q i) + η₂) / ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1) :=
    fun i ↦ by
      have htay := (hF_lip i).hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hq
        (hF_cd i) x_prev x_curr
      have h1 := (abs_le.mp htay).1
      have hupp : -F i x_curr ≤ -mtaConModel (F i) q (M_q i) x_curr x_prev +
          ((M_q i + L_q i) / ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1) := by
        rw [mtaConModel_def, add_div, add_mul]; linarith
      have hmul := mul_le_mul_of_nonneg_left hupp (hkkt_prev.1 i)
      rw [mul_neg, mul_add, mul_neg] at hmul
      have hcomp := (abs_le.mp (hkkt_prev.2.2.2.1 i)).1
      have hCu_mul := mul_le_mul_of_nonneg_right (hCu i) (mul_nonneg
        (div_nonneg (add_nonneg (hMq i) (hLq_pos i).le) (Nat.cast_nonneg (q + 1).factorial))
        (pow_nonneg (norm_nonneg (x_curr - x_prev)) (q + 1)))
      have hrhs : C_u * (((M_q i + L_q i) / ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1))
          + (η₂ / ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1) =
          ((C_u * (M_q i + L_q i) + η₂) / ((q + 1).factorial : ℝ)) *
            ‖x_curr - x_prev‖ ^ (q + 1) := by ring
      linarith
  have hsum_curr := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcurr_con i
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_curr
  rw [primalLagrangian_def, primalLagrangian_def]
  have hsplit : ((M + (∑ i : Fin m, u_next i * (M_q i - L_q i)) - (m : ℝ) * η₂) /
      ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) =
      (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) +
        (((∑ i : Fin m, u_next i * (M_q i - L_q i)) - (m : ℝ) * η₂) /
          ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := by ring
  rw [← Finset.sum_add_distrib] at hsum_curr
  linarith

/-- **Counterexample to the `+ m η₂` sign in Lemma 4.5 (`\label{eq:th3}`, line 664)** on
`EuclideanSpace ℝ (Fin 1)` with `m = 1`, `p = q = 1`: all standing assumptions of Theorem 4.3
(`0 < η₁, η₂, η₃, C_u`, `L_q i + η₃ ≤ M_q i`, `IsMTADescent` on both steps) hold, yet the
displayed inequality with `+ m η₂` inside the subtracted bracket is strictly violated. -/
theorem counterexample_lemma4_5_plus_sign :
    ∃ (F₀ h : EuclideanSpace ℝ (Fin 1) → ℝ) (F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L_p M_p M η₁ η₂ η₃ C_u : ℝ) (L_q M_q : Fin 1 → ℝ)
      (x_prev x_curr x_next : EuclideanSpace ℝ (Fin 1))
      (u_curr u_next : Fin 1 → ℝ) (Λ_curr Λ_next : EuclideanSpace ℝ (Fin 1)),
      HasSmoothData F₀ h F 1 1 L_p L_q ∧ HasFeasibleBoundedSublevels F₀ h F ∧ HasMFCQ F ∧
      L_p < M_p ∧ 0 < M ∧ (∀ i, L_q i + η₃ ≤ M_q i) ∧
      0 < η₁ ∧ 0 < η₂ ∧ 0 < η₃ ∧ 0 < C_u ∧
      (∀ i, u_curr i ≤ C_u) ∧ (∀ i, u_next i ≤ C_u) ∧
      x_prev ∈ feasibleSet F ∧ x_curr ∈ feasibleSet F ∧ x_next ∈ feasibleSet F ∧
      IsMTADescent F₀ h 1 1 M_p M x_prev x_curr ∧
      IsMTADescent F₀ h 1 1 M_p M x_curr x_next ∧
      IsMTAApproxKKT F₀ h F 1 1 M_p M M_q η₁ η₂ η₃ x_prev x_curr u_curr Λ_curr ∧
      IsMTAApproxKKT F₀ h F 1 1 M_p M M_q η₁ η₂ η₃ x_curr x_next u_next Λ_next ∧
      primalLagrangian F₀ h F x_next u_next - primalLagrangian F₀ h F x_curr u_curr >
        -((M_p - L_p) / ((1 + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (1 + 1) +
          ((C_u * (∑ i : Fin 1, (M_q i + L_q i)) + (1 : ℝ) * η₂) /
            ((1 + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (1 + 1) -
          ((M + (∑ i : Fin 1, u_next i * (M_q i - L_q i)) + (1 : ℝ) * η₂) /
            ((1 + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (1 + 1) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let e0 : E1 := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, E1]
  let L0 : E1 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E1 ((-2 : ℝ) • e0)
  let F₀ : E1 → ℝ := fun x ↦ L0 x
  let h : E1 → ℝ := fun _ ↦ 0
  let Fb : Fin 1 → E1 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 2
  obtain ⟨hFb_cd, hFb_grad, hFb_lip⟩ := e1_half_norm_sq_props 2
  obtain ⟨hsub, hmfcq⟩ := e1_quad_ball_sublevels_and_mfcq (c := 2) two_pos F₀ h
  have hF₀_cd : ContDiff ℝ 1 F₀ := L0.contDiff
  have hF₀_grad : ∀ x : E1, HasGradientAt F₀ ((-2 : ℝ) • e0) x :=
    fun x ↦ hasGradientAt_iff_hasFDerivAt.mpr L0.hasFDerivAt
  have hF₀_lip : Optimization.HasLipschitzIteratedFDeriv F₀ 1 1 :=
    Optimization.HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv
      ⟨zero_le_one, fun x y v _ ↦ by
        simp only [Optimization.iteratedDirectionalDeriv_one]
        rw [((hF₀_grad x).hasFDerivAt).fderiv, ((hF₀_grad y).hasFDerivAt).fderiv, sub_self,
          abs_zero]
        positivity⟩ hF₀_cd
  let xp : E1 := (-1 / 10 : ℝ) • e0
  have hxp_norm : ‖xp‖ = 1 / 10 := by
    simp only [xp, norm_smul, Real.norm_eq_abs, he0_norm, mul_one]; norm_num
  have hdiff_prev : ‖(0 : E1) - xp‖ = 1 / 10 := by rw [zero_sub, norm_neg, hxp_norm]
  have hdiff_curr : ‖e0 - (0 : E1)‖ = 1 := by rw [sub_zero, he0_norm]
  have hF₀_e0 : F₀ e0 = -2 := by simp [F₀, L0, he0_norm]
  have hF₀_xp : F₀ xp = 1 / 5 := by
    simp only [F₀, L0, xp, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he0_norm]
    norm_num
  have hT1_F₀ : ∀ z y : E1, Optimization.highOrderTaylorPoly F₀ 1 z y = F₀ y := fun z y ↦ by
    rw [highOrderTaylorPoly_one_eq, L0.hasFDerivAt.fderiv]; simp [F₀, map_sub]
  have hgrad_T1_F₀ : ∀ z y : E1,
      ∇ (fun w ↦ Optimization.highOrderTaylorPoly F₀ 1 z w) y = (-2 : ℝ) • e0 := fun z y ↦ by
    rw [show (fun w ↦ Optimization.highOrderTaylorPoly F₀ 1 z w) = F₀ from funext (hT1_F₀ z),
      (hF₀_grad y).gradient]
  have hgrad_T1_Fb0 : ∀ y : E1,
      ∇ (fun w ↦ Optimization.highOrderTaylorPoly (Fb 0) 1 0 w) y = 0 := fun y ↦ by
    rw [show (fun w ↦ Optimization.highOrderTaylorPoly (Fb 0) 1 0 w) = fun _ ↦ -2 from funext
      fun w ↦ by
        rw [highOrderTaylorPoly_one_eq, ((hFb_grad 0).hasFDerivAt).fderiv,
          InnerProductSpace.toDual_apply_apply]; simp [Fb]]
    exact (hasGradientAt_const (c := (-2 : ℝ)) (x := y)).gradient
  refine ⟨F₀, h, Fb, 1, 2, 2, 100, 10, 1 / 2, 4, fun _ ↦ 1, fun _ ↦ 2,
    xp, 0, e0, fun _ ↦ 0, fun _ ↦ 4, 0, 0, ?_, hsub, hmfcq,
    by norm_num, by norm_num, fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    mem_feasibleSet_iff.mpr fun i ↦ by fin_cases i; simp [Fb, hxp_norm]; norm_num,
    mem_feasibleSet_iff.mpr fun i ↦ by fin_cases i; simp [Fb],
    mem_feasibleSet_iff.mpr fun i ↦ by fin_cases i; simp [Fb, he0_norm]; norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact hasSmoothData_iff.mpr ⟨le_rfl, le_rfl, zero_lt_one, fun _ ↦ zero_lt_one, hF₀_cd,
      hF₀_lip, fun i ↦ by fin_cases i; exact hFb_cd, fun i ↦ by fin_cases i; exact hFb_lip,
      convexOn_const 0 convex_univ, continuous_const⟩
  · rw [isMTADescent_iff, mtaObjModel_def, compositeObj_apply, hT1_F₀ xp 0, hdiff_prev, hF₀_xp]
    simp [F₀, h, Nat.factorial_two]; norm_num
  · rw [isMTADescent_iff, mtaObjModel_def, compositeObj_apply, hT1_F₀ 0 e0, hdiff_curr, hF₀_e0]
    simp [F₀, h, Nat.factorial_two]; norm_num
  · rw [isMTAApproxKKT_iff]
    refine ⟨fun _ ↦ le_rfl, by simp [h], ?_, fun _ ↦ by simp, fun i ↦ ?_⟩
    · rw [gradient_mtaObjModel le_rfl le_rfl hF₀_cd.contDiffAt 2 2 0, hgrad_T1_F₀ xp 0, hdiff_prev]
      simp only [Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, pow_zero, mul_one,
        zero_sub, smul_neg, add_zero, zero_smul, Finset.sum_const_zero, min_self, pow_one]
      have hvec : (-2 : ℝ) • e0 + -((2 : ℝ) • xp) + -((2 : ℝ) • xp) = (-8 / 5 : ℝ) • e0 := by
        simp only [xp, smul_smul]; module
      rw [hvec, norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
    · fin_cases i
      rw [mtaConModel_def, highOrderTaylorPoly_one_eq, ((hFb_grad xp).hasFDerivAt).fderiv,
        InnerProductSpace.toDual_apply_apply, hdiff_prev]
      have hinner : ⟪xp, (0 : E1) - xp⟫ = -(1 / 100 : ℝ) := by
        rw [zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, hxp_norm]; norm_num
      rw [hinner]; simp [Fb, hxp_norm, Nat.factorial_two]; norm_num
  · rw [isMTAApproxKKT_iff]
    refine ⟨fun _ ↦ by norm_num, by simp [h], ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [gradient_mtaObjModel le_rfl le_rfl hF₀_cd.contDiffAt 2 2 e0, hgrad_T1_F₀ 0 e0,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        gradient_mtaConModel le_rfl hFb_cd.contDiffAt 2 e0, hgrad_T1_Fb0 e0, hdiff_curr]
      simp only [Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, pow_zero, mul_one,
        sub_zero, zero_add, add_zero, min_self, pow_one]
      have hvec : (-2 : ℝ) • e0 + (2 : ℝ) • e0 + (2 : ℝ) • e0 + (4 : ℝ) • (2 : ℝ) • e0 =
          (10 : ℝ) • e0 := by module
      rw [hvec, norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
    · fin_cases i
      rw [mtaConModel_def, highOrderTaylorPoly_one_eq, ((hFb_grad 0).hasFDerivAt).fderiv,
        InnerProductSpace.toDual_apply_apply, hdiff_curr]
      simp [Fb, Nat.factorial_two]; norm_num
    · fin_cases i
      rw [mtaConModel_def, highOrderTaylorPoly_one_eq, ((hFb_grad 0).hasFDerivAt).fderiv,
        InnerProductSpace.toDual_apply_apply, hdiff_curr]; simp [Fb, Nat.factorial_two]; norm_num
  · rw [primalLagrangian_apply, primalLagrangian_apply, hdiff_curr, hdiff_prev, hF₀_e0]
    simp [F₀, h, Fb, he0_norm, Nat.factorial_two]; norm_num

end Lemma45

/-! ### 3. Lemma 4.6: Critical Points and Canonical Limiting-Subdifferential Bridge -/

section Lemma46

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma eq_of_reg_grad_zero {p q : ℕ} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) {x z : E}
    (hgz : (((θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
      (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)) • (z - x)) = 0) : z = x := by
  by_contra hne
  have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hc : 0 < (θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
      (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1) :=
    add_pos_of_pos_of_nonneg (mul_pos (div_pos hθ₁ (by positivity)) (pow_pos hxz _))
      (mul_nonneg (div_nonneg hθ₂ (by positivity)) (pow_nonneg hxz.le _))
  exact (smul_eq_zero.mp hgz).elim hc.ne' (sub_ne_zero.mpr hne)

/-- Continuous linear functional on `E × (Fin m → ℝ) × E` representing `(gx, gu, gz)`. -/
noncomputable def mtaLyapunovSubgradCLM {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    (E × (Fin m → ℝ) × E) →L[ℝ] ℝ :=
  (innerSL ℝ gx).comp (ContinuousLinearMap.fst ℝ E ((Fin m → ℝ) × E)) +
    (∑ i : Fin m, gu i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) E).comp
        (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E))))) +
    (innerSL ℝ gz).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) E).comp
      (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E)))

theorem mtaLyapunovSubgradCLM_def {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    mtaLyapunovSubgradCLM gx gu gz =
      (innerSL ℝ gx).comp (ContinuousLinearMap.fst ℝ E ((Fin m → ℝ) × E)) +
        (∑ i : Fin m, gu i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) E).comp
            (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E))))) +
        (innerSL ℝ gz).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) E).comp
          (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E))) := by rfl

@[simp, grind =]
theorem mtaLyapunovSubgradCLM_apply {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E)
    (w : E × (Fin m → ℝ) × E) :
    mtaLyapunovSubgradCLM gx gu gz w = ⟪gx, w.1⟫ + (∑ i : Fin m, gu i * w.2.1 i) + ⟪gz, w.2.2⟫ := by
  simp [mtaLyapunovSubgradCLM_def]

/-- Operator-norm bound `‖mtaLyapunovSubgradCLM gx gu gz‖ ≤ mtaTripletNorm gx gu gz`. -/
theorem norm_mtaLyapunovSubgradCLM_le {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    ‖mtaLyapunovSubgradCLM gx gu gz‖ ≤ mtaTripletNorm gx gu gz := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mtaTripletNorm_nonneg gx gu gz) fun w ↦ ?_
  rw [mtaLyapunovSubgradCLM_apply, Real.norm_eq_abs, mtaTripletNorm_def]
  have hw2 : ∀ i : Fin m, |w.2.1 i| ≤ ‖w‖ := fun i ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.2.1 i).trans ((norm_fst_le w.2).trans (norm_snd_le w))
  have h1 := (abs_real_inner_le_norm gx w.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg gx))
  have h3 := (abs_real_inner_le_norm gz w.2.2).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le w.2).trans (norm_snd_le w)) (norm_nonneg gz))
  have h2 : |∑ i : Fin m, gu i * w.2.1 i| ≤ (∑ i : Fin m, |gu i|) * ‖w‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw2 i) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm
  linarith [abs_add_le (⟪gx, w.1⟫ + ∑ i : Fin m, gu i * w.2.1 i) ⟪gz, w.2.2⟫,
    abs_add_le ⟪gx, w.1⟫ (∑ i : Fin m, gu i * w.2.1 i)]

/-- Componentwise operator-norm lower bound `|gu i| ≤ ‖mtaLyapunovSubgradCLM gx gu gz‖`. -/
theorem norm_gu_le_norm_mtaLyapunovSubgradCLM {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E)
    (i : Fin m) : |gu i| ≤ ‖mtaLyapunovSubgradCLM gx gu gz‖ := by
  let w : E × (Fin m → ℝ) × E := (0, Pi.single i (1 : ℝ), 0)
  have hpi : ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      by_cases hj : j = i <;> simp [hj]
  have hw_norm : ‖w‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero, Prod.norm_def, norm_zero]
    exact max_le zero_le_one (max_le hpi zero_le_one)
  have heval : mtaLyapunovSubgradCLM gx gu gz w = gu i := by
    simp only [mtaLyapunovSubgradCLM_apply, w, inner_zero_right, zero_add, add_zero]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  have hbound := (mtaLyapunovSubgradCLM gx gu gz).le_opNorm w
  rw [heval, Real.norm_eq_abs] at hbound
  exact hbound.trans (mul_le_of_le_one_right (norm_nonneg _) hw_norm)

/-- Difference of two `mtaLyapunovSubgradCLM` functionals. -/
theorem mtaLyapunovSubgradCLM_sub {m : ℕ} (gx₁ gx₂ : E) (gu₁ gu₂ : Fin m → ℝ) (gz₁ gz₂ : E) :
    mtaLyapunovSubgradCLM gx₁ gu₁ gz₁ - mtaLyapunovSubgradCLM gx₂ gu₂ gz₂ =
      mtaLyapunovSubgradCLM (gx₁ - gx₂) (fun i ↦ gu₁ i - gu₂ i) (gz₁ - gz₂) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [sub_apply, mtaLyapunovSubgradCLM_apply, inner_sub_left, sub_mul,
    Finset.sum_sub_distrib]
  ring

variable [CompleteSpace E]

/-- Operator-norm lower bound `‖gx‖ ≤ ‖mtaLyapunovSubgradCLM gx gu gz‖`. -/
theorem norm_gx_le_norm_mtaLyapunovSubgradCLM {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    ‖gx‖ ≤ ‖mtaLyapunovSubgradCLM gx gu gz‖ := by
  have hdual : InnerProductSpace.toDual ℝ E gx =
      (mtaLyapunovSubgradCLM gx gu gz).comp (ContinuousLinearMap.inl ℝ E ((Fin m → ℝ) × E)) :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rw [← (InnerProductSpace.toDual ℝ E).norm_map gx, hdual]
  have hinl : ‖ContinuousLinearMap.inl ℝ E ((Fin m → ℝ) × E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        one_mul]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hinl)

/-- Operator-norm lower bound `‖gz‖ ≤ ‖mtaLyapunovSubgradCLM gx gu gz‖`. -/
theorem norm_gz_le_norm_mtaLyapunovSubgradCLM {m : ℕ} (gx : E) (gu : Fin m → ℝ) (gz : E) :
    ‖gz‖ ≤ ‖mtaLyapunovSubgradCLM gx gu gz‖ := by
  have hdual : InnerProductSpace.toDual ℝ E gz =
      (mtaLyapunovSubgradCLM gx gu gz).comp ((ContinuousLinearMap.inr ℝ E ((Fin m → ℝ) × E)).comp
        (ContinuousLinearMap.inr ℝ (Fin m → ℝ) E)) :=
    ContinuousLinearMap.ext fun v ↦ by simp
  rw [← (InnerProductSpace.toDual ℝ E).norm_map gz, hdual]
  have hinr : ‖(ContinuousLinearMap.inr ℝ E ((Fin m → ℝ) × E)).comp
      (ContinuousLinearMap.inr ℝ (Fin m → ℝ) E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hinr)

/-- Characterization of when `mtaLyapunovSubgradCLM gx gu gz` vanishes. -/
theorem mtaLyapunovSubgradCLM_eq_zero_iff {m : ℕ} {gx : E} {gu : Fin m → ℝ} {gz : E} :
    mtaLyapunovSubgradCLM gx gu gz = 0 ↔ gx = 0 ∧ (∀ i, gu i = 0) ∧ gz = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hgu, hz⟩ ↦ ContinuousLinearMap.ext fun w ↦ by simp [hx, hgu, hz]⟩
  have hn0 : ‖mtaLyapunovSubgradCLM gx gu gz‖ = 0 := by rw [h0, norm_zero]
  refine ⟨norm_eq_zero.mp (le_antisymm (hn0 ▸ norm_gx_le_norm_mtaLyapunovSubgradCLM gx gu gz)
      (norm_nonneg _)),
    fun i ↦ abs_eq_zero.mp (le_antisymm (hn0 ▸ norm_gu_le_norm_mtaLyapunovSubgradCLM gx gu gz i)
      (abs_nonneg _)),
    norm_eq_zero.mp (le_antisymm (hn0 ▸ norm_gz_le_norm_mtaLyapunovSubgradCLM gx gu gz)
      (norm_nonneg _))⟩

/-- Injectivity of `mtaLyapunovSubgradCLM` in its three components `(gx, gu, gz)`. -/
theorem mtaLyapunovSubgradCLM_inj {m : ℕ} {gx₁ gx₂ : E} {gu₁ gu₂ : Fin m → ℝ} {gz₁ gz₂ : E}
    (h : mtaLyapunovSubgradCLM gx₁ gu₁ gz₁ = mtaLyapunovSubgradCLM gx₂ gu₂ gz₂) :
    gx₁ = gx₂ ∧ (∀ i, gu₁ i = gu₂ i) ∧ gz₁ = gz₂ := by
  have hsub : mtaLyapunovSubgradCLM (gx₁ - gx₂) (fun i ↦ gu₁ i - gu₂ i) (gz₁ - gz₂) = 0 := by
    rw [← mtaLyapunovSubgradCLM_sub, h, sub_self]
  rcases mtaLyapunovSubgradCLM_eq_zero_iff.mp hsub with ⟨hx, hu, hz⟩
  exact ⟨sub_eq_zero.mp hx, fun i ↦ sub_eq_zero.mp (hu i), sub_eq_zero.mp hz⟩

/-- Every continuous linear functional `G : (E × (Fin m → ℝ) × E) →L[ℝ] ℝ` is uniquely
represented as `mtaLyapunovSubgradCLM gx gu gz`. -/
theorem eq_mtaLyapunovSubgradCLM {m : ℕ} (G : (E × (Fin m → ℝ) × E) →L[ℝ] ℝ) :
    ∃ gx gu gz, G = mtaLyapunovSubgradCLM gx gu gz := by
  let gx : E := (InnerProductSpace.toDual ℝ E).symm
    (G.comp (ContinuousLinearMap.inl ℝ E ((Fin m → ℝ) × E)))
  let gu : Fin m → ℝ := fun i ↦ G (0, Pi.single i (1 : ℝ), 0)
  let gz : E := (InnerProductSpace.toDual ℝ E).symm
    (G.comp ((ContinuousLinearMap.inr ℝ E ((Fin m → ℝ) × E)).comp
      (ContinuousLinearMap.inr ℝ (Fin m → ℝ) E)))
  refine ⟨gx, gu, gz, ContinuousLinearMap.ext fun w ↦ ?_⟩
  have hdecomp : w = ContinuousLinearMap.inl ℝ E ((Fin m → ℝ) × E) w.1 +
      (∑ i : Fin m, w.2.1 i • ((0 : E), Pi.single i (1 : ℝ), (0 : E))) +
      ContinuousLinearMap.inr ℝ E ((Fin m → ℝ) × E)
        (ContinuousLinearMap.inr ℝ (Fin m → ℝ) E w.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_lhs => rw [hdecomp]
  rw [G.map_add, G.map_add, map_sum, mtaLyapunovSubgradCLM_apply]
  have hx_eq : G (ContinuousLinearMap.inl ℝ E ((Fin m → ℝ) × E) w.1) = ⟪gx, w.1⟫ := by
    simp [gx]
  have hz_eq : G (ContinuousLinearMap.inr ℝ E ((Fin m → ℝ) × E)
      (ContinuousLinearMap.inr ℝ (Fin m → ℝ) E w.2.2)) = ⟪gz, w.2.2⟫ := by
    simp [gz]
  have hu_eq : ∑ i : Fin m, G (w.2.1 i • ((0 : E), Pi.single i (1 : ℝ), (0 : E))) =
      ∑ i : Fin m, gu i * w.2.1 i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [G.map_smul, smul_eq_mul, mul_comm]
  rw [hx_eq, hz_eq, hu_eq]

/-- Unconstrained critical-point predicate `(x, u) ∈ crit ℒ_p` (lines 710, 722–725). -/
def IsPrimalLagrangianCrit {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x : E) (u : Fin m → ℝ) :
    Prop :=
  (∃ Λ ∈ convexSubdiff h x, ∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x = 0) ∧ ∀ i : Fin m, F i x = 0

theorem isPrimalLagrangianCrit_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x : E)
    (u : Fin m → ℝ) : IsPrimalLagrangianCrit F₀ h F x u =
      ((∃ Λ ∈ convexSubdiff h x, ∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x = 0) ∧
        ∀ i : Fin m, F i x = 0) := by rfl

@[simp, grind =]
theorem isPrimalLagrangianCrit_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {x : E}
    {u : Fin m → ℝ} : IsPrimalLagrangianCrit F₀ h F x u ↔
      (∃ Λ ∈ convexSubdiff h x, ∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x = 0) ∧
        ∀ i : Fin m, F i x = 0 := by rfl

/-- Subgradient triplet `(gx, gu, gz) ∈ ∂ξ_p(x; u; z)` for `mtaLyapunov` (lines 722–726). -/
def IsMTALyapunovSubgrad {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ) (θ₁ θ₂ : ℝ)
    (x : E) (u : Fin m → ℝ) (z gx : E) (gu : Fin m → ℝ) (gz : E) : Prop :=
  (∃ Λ ∈ convexSubdiff h x, gx = ∇ F₀ x + Λ + (∑ i : Fin m, u i • ∇ (F i) x) +
    (((θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
      (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)) • (x - z))) ∧
  (∀ i : Fin m, gu i = F i x) ∧ gz = (((θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
    (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)) • (z - x))

theorem isMTALyapunovSubgrad_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ) (θ₁ θ₂ : ℝ)
    (x : E) (u : Fin m → ℝ) (z gx : E) (gu : Fin m → ℝ) (gz : E) :
    IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z gx gu gz =
      ((∃ Λ ∈ convexSubdiff h x, gx = ∇ F₀ x + Λ + (∑ i : Fin m, u i • ∇ (F i) x) +
        (((θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
          (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)) • (x - z))) ∧
      (∀ i : Fin m, gu i = F i x) ∧ gz = (((θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
        (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)) • (z - x))) := by rfl

@[simp, grind =]
theorem isMTALyapunovSubgrad_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ} {θ₁ θ₂ : ℝ}
    {x : E} {u : Fin m → ℝ} {z gx : E} {gu : Fin m → ℝ} {gz : E} :
    IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z gx gu gz ↔
      (∃ Λ ∈ convexSubdiff h x, gx = ∇ F₀ x + Λ + (∑ i : Fin m, u i • ∇ (F i) x) +
        (((θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
          (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)) • (x - z))) ∧
      (∀ i : Fin m, gu i = F i x) ∧ gz = (((θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
        (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)) • (z - x)) := by rfl

/-- Critical-point predicate `(x, u, z) ∈ crit ξ_p`, i.e., `0 ∈ ∂ξ_p(x; u; z)` (line 710). -/
def IsMTALyapunovCrit {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ) (θ₁ θ₂ : ℝ)
    (x : E) (u : Fin m → ℝ) (z : E) : Prop :=
  IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z 0 (fun _ ↦ 0) 0

theorem isMTALyapunovCrit_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ) (θ₁ θ₂ : ℝ)
    (x : E) (u : Fin m → ℝ) (z : E) : IsMTALyapunovCrit F₀ h F p q θ₁ θ₂ x u z =
      IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z 0 (fun _ ↦ 0) 0 := by rfl

@[simp, grind =]
theorem isMTALyapunovCrit_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ} {θ₁ θ₂ : ℝ}
    {x : E} {u : Fin m → ℝ} {z : E} : IsMTALyapunovCrit F₀ h F p q θ₁ θ₂ x u z ↔
      IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z 0 (fun _ ↦ 0) 0 := by rfl

/-- **Lemma 4.6** (lines 707–729): if `θ₁ > 0` and `θ₂ ≥ 0`, `(x, u, z) ∈ crit ξ_p` iff
`(x, u) ∈ crit ℒ_p` and `z = x`, in which case `ξ_p(x; u; z) = ℒ_p(x; u)`. -/
theorem mtaLyapunov_crit_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) {x : E} {u : Fin m → ℝ} {z : E} :
    IsMTALyapunovCrit F₀ h F p q θ₁ θ₂ x u z ↔
      IsPrimalLagrangianCrit F₀ h F x u ∧ z = x ∧
        mtaLyapunov F₀ h F p q θ₁ θ₂ x u z = primalLagrangian F₀ h F x u := by
  rw [isMTALyapunovCrit_iff, isMTALyapunovSubgrad_iff, isPrimalLagrangianCrit_iff]
  refine ⟨fun ⟨⟨Λ, hΛ, hgx⟩, hgu, hgz⟩ ↦ ?_, fun ⟨⟨⟨Λ, hΛ, hstat⟩, hF0⟩, rfl, _⟩ ↦
    ⟨⟨Λ, hΛ, by simp [hstat]⟩, fun i ↦ (hF0 i).symm, by simp⟩⟩
  have hzx : z = x := eq_of_reg_grad_zero hθ₁ hθ₂ hgz.symm
  subst z; simp only [sub_self, smul_zero, add_zero] at hgx
  exact ⟨⟨⟨Λ, hΛ, hgx.symm⟩, fun i ↦ (hgu i).symm⟩, rfl, mtaLyapunov_self F₀ h F p q θ₁ θ₂ x u⟩

private noncomputable def lyapunovSmoothFDeriv {m : ℕ} (F₀ : E → ℝ) (F : Fin m → E → ℝ)
    (p q : ℕ) (θ₁ θ₂ : ℝ) (w : E × (Fin m → ℝ) × E) : (E × (Fin m → ℝ) × E) →L[ℝ] ℝ :=
  let L_x := ContinuousLinearMap.fst ℝ E ((Fin m → ℝ) × E)
  let L_sub := L_x - (ContinuousLinearMap.snd ℝ (Fin m → ℝ) E).comp
    (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E))
  (InnerProductSpace.toDual ℝ E (∇ F₀ w.1)).comp L_x +
    (∑ i : Fin m, (w.2.1 i • ((InnerProductSpace.toDual ℝ E (∇ (F i) w.1)).comp L_x) +
      F i w.1 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) E).comp
          (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E)))))) +
    (((θ₁ / (p.factorial : ℝ)) * ‖w.1 - w.2.2‖ ^ (p - 1)) • innerSL ℝ (w.1 - w.2.2)).comp L_sub +
    (((θ₂ / (q.factorial : ℝ)) * ‖w.1 - w.2.2‖ ^ (q - 1)) • innerSL ℝ (w.1 - w.2.2)).comp L_sub

private lemma hasFDerivAt_lyapunovSmoothPart {m : ℕ} {F₀ : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hF₀_cd : ContDiff ℝ p F₀)
    (hF_cd : ∀ i, ContDiff ℝ q (F i)) (θ₁ θ₂ : ℝ) (w : E × (Fin m → ℝ) × E) :
    HasFDerivAt (fun v : E × (Fin m → ℝ) × E ↦ F₀ v.1 + (∑ i : Fin m, v.2.1 i * F i v.1) +
        (θ₁ / ((p + 1).factorial : ℝ)) * ‖v.1 - v.2.2‖ ^ (p + 1) +
        (θ₂ / ((q + 1).factorial : ℝ)) * ‖v.1 - v.2.2‖ ^ (q + 1))
      (lyapunovSmoothFDeriv F₀ F p q θ₁ θ₂ w) w := by
  let L_x := ContinuousLinearMap.fst ℝ E ((Fin m → ℝ) × E)
  let L_sub := L_x - (ContinuousLinearMap.snd ℝ (Fin m → ℝ) E).comp
    (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E))
  have hd0 := (hasGradientAt_iff_hasFDerivAt.mp
    ((hF₀_cd.of_le (by exact_mod_cast hp)).differentiable one_ne_zero w.1).hasGradientAt).comp w
    L_x.hasFDerivAt
  have hsum : HasFDerivAt (fun v : E × (Fin m → ℝ) × E ↦ ∑ i : Fin m, v.2.1 i * F i v.1) _ w :=
    (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ by
      have hFi_d := ((hF_cd i).of_le (by exact_mod_cast hq)).differentiable one_ne_zero w.1
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) E).comp
          (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E)))).hasFDerivAt.mul
        ((hasGradientAt_iff_hasFDerivAt.mp hFi_d.hasGradientAt).comp w L_x.hasFDerivAt)
      ).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by simp)
  have hreg (r : ℕ) (hr : 1 ≤ r) (θ : ℝ) : HasFDerivAt
      (fun v : E × (Fin m → ℝ) × E ↦ (θ / ((r + 1).factorial : ℝ)) * ‖v.1 - v.2.2‖ ^ (r + 1))
      ((((θ / (r.factorial : ℝ)) * ‖w.1 - w.2.2‖ ^ (r - 1)) • innerSL ℝ (w.1 - w.2.2)).comp
        L_sub) w := by
    have h0 := hasFDerivAt_regPowerTerm hr θ (0 : E) (w.1 - w.2.2)
    simp only [sub_zero] at h0; exact h0.comp w L_sub.hasFDerivAt
  exact ((hd0.add hsum).add (hreg p hp θ₁)).add (hreg q hq θ₂)

/-- **Exact Mordukhovich subdifferential equivalence for `mtaLyapunovEReal`**:
`mtaLyapunovSubgradCLM gx gu gz` lies in
`VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal ...) (x, u, z)` if and only if
`IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z gx gu gz`. -/
theorem mtaLyapunovSubgradCLM_mem_limitingSubdiff_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p θ₁ θ₂ : ℝ} {L_q : Fin m → ℝ} {x : E} {u : Fin m → ℝ} {z gx : E}
    {gu : Fin m → ℝ} {gz : E} (hsmooth : HasSmoothData F₀ h F p q L_p L_q) :
    mtaLyapunovSubgradCLM gx gu gz ∈
        VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F p q θ₁ θ₂) (x, u, z) ↔
      IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z gx gu gz := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, hF₀_cd, _, hF_cd, _, hh_conv, _⟩
  let g : (E × (Fin m → ℝ) × E) → ℝ := fun v ↦ F₀ v.1 + (∑ i : Fin m, v.2.1 i * F i v.1) +
    (θ₁ / ((p + 1).factorial : ℝ)) * ‖v.1 - v.2.2‖ ^ (p + 1) +
    (θ₂ / ((q + 1).factorial : ℝ)) * ‖v.1 - v.2.2‖ ^ (q + 1)
  have hsplit : mtaLyapunovEReal F₀ h F p q θ₁ θ₂ = fun v ↦ (h v.1 : EReal) + (g v : EReal) := by
    ext v; rw [mtaLyapunovEReal_apply, mtaLyapunov_apply, ← EReal.coe_add (h v.1) (g v)]
    congr 1; dsimp [g]; ring
  have hfd := hasFDerivAt_lyapunovSmoothPart hp hq hF₀_cd hF_cd θ₁ θ₂
  have hcont_fderiv : Continuous (fderiv ℝ g) := by
    rw [show fderiv ℝ g = lyapunovSmoothFDeriv F₀ F p q θ₁ θ₂ from funext fun v ↦ (hfd v).fderiv]
    let L_x := ContinuousLinearMap.fst ℝ E ((Fin m → ℝ) × E)
    let L_sub := L_x - (ContinuousLinearMap.snd ℝ (Fin m → ℝ) E).comp
      (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E))
    have hc_x := ((ContinuousLinearMap.compL ℝ _ E ℝ).flip L_x).continuous
    have hc_sub := ((ContinuousLinearMap.compL ℝ _ E ℝ).flip L_sub).continuous
    have hc_grad {φ : E → ℝ} {r : ℕ} (hr : 1 ≤ r) (hcd : ContDiff ℝ r φ) :
        Continuous (fun v : E × (Fin m → ℝ) × E ↦
          (InnerProductSpace.toDual ℝ E (∇ φ v.1)).comp L_x) :=
      hc_x.comp ((InnerProductSpace.toDual ℝ E).continuous.comp
        (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hcd.of_le (by exact_mod_cast hr)).continuous_fderiv one_ne_zero)).comp continuous_fst))
    have hc_sum := continuous_sum_univ fun i : Fin m ↦ by
      let L_ui : (E × (Fin m → ℝ) × E) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) E).comp
            (ContinuousLinearMap.snd ℝ E ((Fin m → ℝ) × E)))
      exact (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).smul
        (hc_grad hq (hF_cd i))).add
        (((hF_cd i).continuous.comp continuous_fst).smul (continuous_const (y := L_ui)))
    have hc_reg (r : ℕ) (θ : ℝ) : Continuous (fun v : E × (Fin m → ℝ) × E ↦
        (((θ / (r.factorial : ℝ)) * ‖v.1 - v.2.2‖ ^ (r - 1)) • innerSL ℝ (v.1 - v.2.2)).comp
          L_sub) :=
      hc_sub.comp ((continuous_const.mul ((continuous_norm.comp L_sub.continuous).pow
        (r - 1))).smul ((innerSL ℝ).continuous.comp L_sub.continuous))
    exact (((hc_grad hp hF₀_cd).add hc_sum).add (hc_reg p θ₁)).add (hc_reg q θ₂)
  rw [hsplit, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
    (φ := fun v : E × (Fin m → ℝ) × E ↦ (h v.1 : EReal)) (hfd (x, u, z))
    (Eventually.of_forall fun v ↦ (hfd v).differentiableAt) hcont_fderiv.continuousAt]
  let regCoeff : ℝ := (θ₁ / (p.factorial : ℝ)) * ‖x - z‖ ^ (p - 1) +
    (θ₂ / (q.factorial : ℝ)) * ‖x - z‖ ^ (q - 1)
  let gx' : E := gx - ∇ F₀ x - (∑ i : Fin m, u i • ∇ (F i) x) - regCoeff • (x - z)
  let gu' : Fin m → ℝ := fun i ↦ gu i - F i x
  let gz' : E := gz - regCoeff • (z - x)
  have hdiff_eq : mtaLyapunovSubgradCLM gx gu gz - lyapunovSmoothFDeriv F₀ F p q θ₁ θ₂ (x, u, z) =
      mtaLyapunovSubgradCLM gx' gu' gz' := by
    refine ContinuousLinearMap.ext fun dw ↦ ?_; dsimp only [lyapunovSmoothFDeriv]
    simp only [sub_apply, add_apply, sum_apply, smul_apply, mtaLyapunovSubgradCLM_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      smul_eq_mul, gx', gu', gz', regCoeff]
    rw [show z - x = -(x - z) by abel, smul_neg]
    simp only [add_smul, inner_sub_left, inner_sub_right, inner_neg_left, inner_add_left,
      sum_inner, real_inner_smul_left, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul]
    ring
  rw [hdiff_eq, VariationalAnalysis.mem_limitingSubdiff_comp_fst_iff
    (E₁ := E) (E₂ := (Fin m → ℝ) × E) (φ₁ := fun y : E ↦ (h y : EReal)) (x₁ := x) (x₂ := (u, z))]
  have hepi : Convex ℝ {p : E × ℝ | (h p.1 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at *
    rw [EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    exact (hh_conv.2 trivial trivial ha hb hab).trans (by simp only [smul_eq_mul]; nlinarith)
  have hinl : (mtaLyapunovSubgradCLM gx' gu' gz').comp
      (ContinuousLinearMap.inl ℝ E ((Fin m → ℝ) × E)) = InnerProductSpace.toDual ℝ E gx' :=
    ContinuousLinearMap.ext fun v ↦ by simp
  have hinr_iff : (mtaLyapunovSubgradCLM gx' gu' gz').comp
      (ContinuousLinearMap.inr ℝ E ((Fin m → ℝ) × E)) = 0 ↔ (∀ i, gu' i = 0) ∧ gz' = 0 := by
    refine ⟨fun h0 ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hgu', hgz'⟩ ↦ ContinuousLinearMap.ext fun p ↦ ?_⟩
    · exact (by simpa [mtaLyapunovSubgradCLM_apply, Pi.single_apply] using
        congrArg (· (Pi.single i (1 : ℝ), (0 : E))) h0)
    · exact (by simpa [mtaLyapunovSubgradCLM_apply] using
        congrArg (· ((0 : Fin m → ℝ), gz')) h0)
    · simp [mtaLyapunovSubgradCLM_apply, hgu', hgz']
  rw [hinl, VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential hepi,
    ← convexSubdiff_def, hinr_iff, isMTALyapunovSubgrad_iff]
  refine ⟨fun ⟨hgx', hgu', hgz'⟩ ↦ ⟨⟨gx', hgx', by dsimp [gx']; abel⟩,
    fun i ↦ sub_eq_zero.mp (hgu' i), sub_eq_zero.mp hgz'⟩,
    fun ⟨⟨Λ, hΛ, hgx⟩, hgu, hgz⟩ ↦ ⟨?_, fun i ↦ sub_eq_zero.mpr (hgu i), sub_eq_zero.mpr hgz⟩⟩
  have hgx'_eq : gx' = Λ := by dsimp [gx', regCoeff]; rw [hgx]; abel
  rwa [hgx'_eq]

/-- **Canonical Mordukhovich subdifferential inclusion**: every `IsMTALyapunovSubgrad` triplet
`(gx, gu, gz)` represents `mtaLyapunovSubgradCLM gx gu gz` inside
`VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F p q θ₁ θ₂) (x, u, z)`. -/
theorem mtaLyapunovSubgradCLM_mem_limitingSubdiff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p θ₁ θ₂ : ℝ} {L_q : Fin m → ℝ} {x : E} {u : Fin m → ℝ} {z gx : E}
    {gu : Fin m → ℝ} {gz : E} (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z gx gu gz) :
    mtaLyapunovSubgradCLM gx gu gz ∈
      VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F p q θ₁ θ₂) (x, u, z) :=
  (mtaLyapunovSubgradCLM_mem_limitingSubdiff_iff hsmooth).mpr hsub

/-- **Full classification of `VariationalAnalysis.limitingSubdiff` of `mtaLyapunovEReal`**:
`G ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal ...) (x, u, z)` iff
`G = mtaLyapunovSubgradCLM gx gu gz` for some `IsMTALyapunovSubgrad ... gx gu gz`. -/
theorem mem_limitingSubdiff_mtaLyapunovEReal_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p θ₁ θ₂ : ℝ} {L_q : Fin m → ℝ} (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    {x : E} {u : Fin m → ℝ} {z : E} {G : (E × (Fin m → ℝ) × E) →L[ℝ] ℝ} :
    G ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F p q θ₁ θ₂) (x, u, z) ↔
      ∃ gx gu gz, G = mtaLyapunovSubgradCLM gx gu gz ∧
        IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x u z gx gu gz := by
  obtain ⟨gx, gu, gz, rfl⟩ := eq_mtaLyapunovSubgradCLM G
  refine ⟨fun hmem ↦ ⟨gx, gu, gz, rfl,
      (mtaLyapunovSubgradCLM_mem_limitingSubdiff_iff hsmooth).mp hmem⟩,
    fun ⟨gx', gu', gz', heq, hsub⟩ ↦ ?_⟩
  rw [heq]; exact (mtaLyapunovSubgradCLM_mem_limitingSubdiff_iff hsmooth).mpr hsub

/-- **Lemma 4.6 (canonical limiting-subdifferential form)** (`ex_article_rev2.tex:707–729`):
if `θ₁ > 0` and `θ₂ ≥ 0`, then
`0 ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal ...) (x, u, z)` iff
`(x, u) ∈ crit ℒ_p`, `z = x`, and `ξ_p(x; u; z) = ℒ_p(x; u)`. -/
theorem zero_mem_limitingSubdiff_mtaLyapunovEReal_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p θ₁ θ₂ : ℝ} {L_q : Fin m → ℝ} (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) {x : E} {u : Fin m → ℝ} {z : E} :
    (0 : (E × (Fin m → ℝ) × E) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F p q θ₁ θ₂) (x, u, z) ↔
      IsPrimalLagrangianCrit F₀ h F x u ∧ z = x ∧
        mtaLyapunov F₀ h F p q θ₁ θ₂ x u z = primalLagrangian F₀ h F x u := by
  rw [mem_limitingSubdiff_mtaLyapunovEReal_iff hsmooth, ← mtaLyapunov_crit_iff hθ₁ hθ₂,
    isMTALyapunovCrit_iff]
  constructor
  · rintro ⟨gx, gu, gz, h0, hsub⟩
    rcases mtaLyapunovSubgradCLM_eq_zero_iff.mp h0.symm with ⟨rfl, hgu0, rfl⟩
    have hgu_eq : gu = fun _ ↦ 0 := funext hgu0
    rwa [← hgu_eq]
  · intro hcrit
    exact ⟨0, fun _ ↦ 0, 0, ContinuousLinearMap.ext fun w ↦ by simp, hcrit⟩

end Lemma46

/-! ### 4. Lemma 4.7: Strict Descent of the Lyapunov Sequence -/

section Lemma47

/-- Parameter `θ₁ = (M_p - L_p) / 2` (Lemma 4.7, line 733). -/
noncomputable def mtaLyapunovTheta1 (L_p M_p : ℝ) : ℝ := (M_p - L_p) / 2
theorem mtaLyapunovTheta1_def (L_p M_p : ℝ) : mtaLyapunovTheta1 L_p M_p = (M_p - L_p) / 2 := by rfl
@[simp, grind =] theorem mtaLyapunovTheta1_apply (L_p M_p : ℝ) :
    mtaLyapunovTheta1 L_p M_p = (M_p - L_p) / 2 := by rfl

/-- Parameter `θ₂ = 2 C_u ∑_i (M_q^i + L_q^i) + m η₂` (Lemma 4.7, line 733). -/
noncomputable def mtaLyapunovTheta2 {m : ℕ} (C_u η₂ : ℝ) (L_q M_q : Fin m → ℝ) : ℝ :=
  2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂
theorem mtaLyapunovTheta2_def {m : ℕ} (C_u η₂ : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaLyapunovTheta2 C_u η₂ L_q M_q =
      2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂ := by rfl
@[simp, grind =] theorem mtaLyapunovTheta2_apply {m : ℕ} (C_u η₂ : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaLyapunovTheta2 C_u η₂ L_q M_q =
      2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂ := by rfl

/-- Parameter `M = 3 C_u ∑_i (M_q^i + L_q^i) + 2 m η₂` (Lemma 4.7, line 733). -/
noncomputable def mtaLyapunovM {m : ℕ} (C_u η₂ : ℝ) (L_q M_q : Fin m → ℝ) : ℝ :=
  3 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + 2 * (m : ℝ) * η₂
theorem mtaLyapunovM_def {m : ℕ} (C_u η₂ : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaLyapunovM C_u η₂ L_q M_q =
      3 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + 2 * (m : ℝ) * η₂ := by rfl
@[simp, grind =] theorem mtaLyapunovM_apply {m : ℕ} (C_u η₂ : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaLyapunovM C_u η₂ L_q M_q =
      3 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + 2 * (m : ℝ) * η₂ := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 4.7** (`\label{lem:4}`, lines 732–764): strict Lyapunov descent for `ξ_p`. -/
theorem mtaLyapunov_descent {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p η₁ η₂ η₃ C_u : ℝ} {L_q M_q : Fin m → ℝ}
    {x_prev x_curr x_next : E} {u_curr u_next : Fin m → ℝ} {Λ_curr Λ_next : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hMq : ∀ i, L_q i ≤ M_q i)
    (hCu : ∀ i, u_curr i ≤ C_u)
    (hdesc : IsMTADescent F₀ h p q M_p (mtaLyapunovM C_u η₂ L_q M_q) x_curr x_next)
    (hakkt_prev : IsMTAApproxKKT F₀ h F p q M_p (mtaLyapunovM C_u η₂ L_q M_q) M_q η₁ η₂ η₃
      x_prev x_curr u_curr Λ_curr)
    (hakkt_curr : IsMTAApproxKKT F₀ h F p q M_p (mtaLyapunovM C_u η₂ L_q M_q) M_q η₁ η₂ η₃
      x_curr x_next u_next Λ_next) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    let θ₂ := mtaLyapunovTheta2 C_u η₂ L_q M_q
    mtaLyapunov F₀ h F p q θ₁ θ₂ x_next u_next x_curr -
        mtaLyapunov F₀ h F p q θ₁ θ₂ x_curr u_curr x_prev ≤
      -((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x_next - x_curr‖ ^ (p + 1) + ‖x_curr - x_prev‖ ^ (p + 1)) -
        ((C_u * (∑ i : Fin m, (M_q i + L_q i))) / ((q + 1).factorial : ℝ)) *
          (‖x_next - x_curr‖ ^ (q + 1) + ‖x_curr - x_prev‖ ^ (q + 1)) := by
  have hMq_nn : ∀ i, 0 ≤ M_q i :=
    fun i ↦ le_trans ((hasSmoothData_iff.mp hsmooth).2.2.2.1 i).le (hMq i)
  have hL := mta_primalLagrangian_descent_ascent hsmooth hMq_nn hCu hdesc hakkt_prev hakkt_curr
  have hu_diff_nn : 0 ≤ ∑ i : Fin m, u_next i * (M_q i - L_q i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((isMTAApproxKKT_iff.mp hakkt_curr).1 i) (sub_nonneg.mpr (hMq i))
  have hdiv_nn : 0 ≤ ((∑ i : Fin m, u_next i * (M_q i - L_q i)) / ((q + 1).factorial : ℝ)) *
      ‖x_next - x_curr‖ ^ (q + 1) :=
    mul_nonneg (div_nonneg hu_diff_nn (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) _)
  dsimp only
  simp only [mtaLyapunov_def, mtaLyapunovTheta1_apply, mtaLyapunovTheta2_apply,
    mtaLyapunovM_apply] at hL ⊢
  calc primalLagrangian F₀ h F x_next u_next +
          ((M_p - L_p) / 2 / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
          ((2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
            ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) -
        (primalLagrangian F₀ h F x_curr u_curr +
          ((M_p - L_p) / 2 / ((p + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (p + 1) +
          ((2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
            ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1))
      = (primalLagrangian F₀ h F x_next u_next - primalLagrangian F₀ h F x_curr u_curr) +
          (((M_p - L_p) / 2 / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) -
            ((M_p - L_p) / 2 / ((p + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (p + 1)) +
          (((2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
              ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) -
            ((2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
              ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1)) := by ring
    _ ≤ (-((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) +
          ((C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
            ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1) -
          ((3 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + 2 * (m : ℝ) * η₂ +
              (∑ i : Fin m, u_next i * (M_q i - L_q i)) - (m : ℝ) * η₂) /
            ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) +
          (((M_p - L_p) / 2 / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) -
            ((M_p - L_p) / 2 / ((p + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (p + 1)) +
          (((2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
              ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) -
            ((2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) /
              ((q + 1).factorial : ℝ)) * ‖x_curr - x_prev‖ ^ (q + 1)) := by linarith
    _ = -((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x_next - x_curr‖ ^ (p + 1) + ‖x_curr - x_prev‖ ^ (p + 1)) -
        ((C_u * (∑ i : Fin m, (M_q i + L_q i))) / ((q + 1).factorial : ℝ)) *
          (‖x_next - x_curr‖ ^ (q + 1) + ‖x_curr - x_prev‖ ^ (q + 1)) -
        ((∑ i : Fin m, u_next i * (M_q i - L_q i)) / ((q + 1).factorial : ℝ)) *
          ‖x_next - x_curr‖ ^ (q + 1) := by ring
    _ ≤ _ := by linarith

/-- Monotone convergence of a nonincreasing lower-bounded Lyapunov sequence (lines 832–833). -/
theorem mtaLyapunov_tendsto_of_bounded_below {ξ_seq : ℕ → ℝ} {B_low : ℝ}
    (hanti : ∀ k, ξ_seq (k + 1) ≤ ξ_seq k) (hlow : ∀ k, B_low ≤ ξ_seq k) :
    ∃ ξ_star : ℝ, Tendsto ξ_seq atTop (𝓝 ξ_star) ∧ ∀ k, ξ_star ≤ ξ_seq k := by
  have hbdd : BddBelow (Set.range ξ_seq) := ⟨B_low, by rintro _ ⟨k, rfl⟩; exact hlow k⟩
  exact ⟨⨅ k, ξ_seq k, tendsto_atTop_ciInf (antitone_nat_of_succ_le hanti) hbdd,
    fun k ↦ ciInf_le hbdd k⟩

end Lemma47

/-! ### 5. Lemma 4.8: Lyapunov Subgradient Norm Bounds and Errata Counterexamples -/

section Lemma48

/-- Stated constant `β₁ = C₁ + (M_p - L_p) / (2 p!)` (Lemma 4.8, line 771). -/
noncomputable def mtaLyapunovBeta1 (p : ℕ) (L_p M_p : ℝ) : ℝ :=
  mtaConstC1 p L_p M_p + (M_p - L_p) / (2 * (p.factorial : ℝ))
theorem mtaLyapunovBeta1_def (p : ℕ) (L_p M_p : ℝ) :
    mtaLyapunovBeta1 p L_p M_p = mtaConstC1 p L_p M_p + (M_p - L_p) / (2 * (p.factorial : ℝ)) := by
  rfl
@[simp, grind =] theorem mtaLyapunovBeta1_apply (p : ℕ) (L_p M_p : ℝ) :
    mtaLyapunovBeta1 p L_p M_p = mtaConstC1 p L_p M_p + (M_p - L_p) / (2 * (p.factorial : ℝ)) := by
  rfl

/-- Stated constant `β₂` (Lemma 4.8, lines 771 and 827). -/
noncomputable def mtaLyapunovBeta2 {m : ℕ} (q : ℕ) (M η₂ η₃ C_u D : ℝ) (L_q M_q : Fin m → ℝ) : ℝ :=
  mtaConstC2 q M η₂ C_u L_q M_q +
    (2 * D * ((∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₃)) / ((q + 1).factorial : ℝ) +
    (2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) / (q.factorial : ℝ)
theorem mtaLyapunovBeta2_def {m : ℕ} (q : ℕ) (M η₂ η₃ C_u D : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaLyapunovBeta2 q M η₂ η₃ C_u D L_q M_q = mtaConstC2 q M η₂ C_u L_q M_q +
      (2 * D * ((∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₃)) / ((q + 1).factorial : ℝ) +
      (2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) / (q.factorial : ℝ) := by rfl
@[simp, grind =] theorem mtaLyapunovBeta2_apply {m : ℕ} (q : ℕ) (M η₂ η₃ C_u D : ℝ)
    (L_q M_q : Fin m → ℝ) : mtaLyapunovBeta2 q M η₂ η₃ C_u D L_q M_q =
      mtaConstC2 q M η₂ C_u L_q M_q +
      (2 * D * ((∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₃)) / ((q + 1).factorial : ℝ) +
      (2 * C_u * (∑ i : Fin m, (M_q i + L_q i)) + (m : ℝ) * η₂) / (q.factorial : ℝ) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Lemma 4.8 (unconstrained `m = 0` case)** (`\label{lem:5}`, lines 771–830): when `m = 0`,
`θ₂ = 0` and `-M_p + θ₁` cancels partially against `∇_z ξ_p` inside `‖gx‖ + ‖gz‖`, giving both
`‖G‖ ≤ C₁ ‖Δx‖^p + (M / q!) ‖Δx‖^q + η₁ ‖Δx‖^(min p q)` and the stated `β₁, β₂` bound in
`VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal ...)` without extra hypotheses. -/
theorem exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained {F₀ h : E → ℝ}
    {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ C_u D : ℝ} {L_q M_q : Fin 0 → ℝ}
    {x_curr x_next : E} {u_next : Fin 0 → ℝ} {Λ_next : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hMp : L_p ≤ M_p) (hM : 0 ≤ M)
    (hη₂ : 0 ≤ η₂)
    (hakkt : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u_next Λ_next) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    let θ₂ := mtaLyapunovTheta2 C_u η₂ L_q M_q
    ∃ G ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F p q θ₁ θ₂)
        (x_next, u_next, x_curr),
      ‖G‖ ≤ mtaConstC1 p L_p M_p * ‖x_next - x_curr‖ ^ p +
          (M / (q.factorial : ℝ)) * ‖x_next - x_curr‖ ^ q +
          η₁ * ‖x_next - x_curr‖ ^ min p q ∧
        ‖G‖ ≤ mtaLyapunovBeta1 p L_p M_p * ‖x_next - x_curr‖ ^ p +
          mtaLyapunovBeta2 q M η₂ η₃ C_u D L_q M_q * ‖x_next - x_curr‖ ^ q +
          η₁ * ‖x_next - x_curr‖ ^ min p q := by
  intro θ₁ θ₂
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, _, hF₀_cd, hF₀_lip, _⟩
  rcases isMTAApproxKKT_iff.mp hakkt with ⟨_, hΛ_mem, hakkt_grad, _, _⟩
  have hθ₂0 : θ₂ = 0 := by simp [θ₂]
  set d := ‖x_next - x_curr‖
  let regCoeff : ℝ := (θ₁ / (p.factorial : ℝ)) * d ^ (p - 1)
  let gx : E := ∇ F₀ x_next + Λ_next + regCoeff • (x_next - x_curr)
  let gu : Fin 0 → ℝ := Fin.elim0
  let gz : E := regCoeff • (x_curr - x_next)
  have hsub : IsMTALyapunovSubgrad F₀ h F p q θ₁ θ₂ x_next u_next x_curr gx gu gz := by
    refine isMTALyapunovSubgrad_iff.mpr ⟨⟨Λ_next, hΛ_mem, ?_⟩, fun i ↦ Fin.elim0 i, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hθ₂0, zero_div, zero_mul]
      dsimp [gx, regCoeff, d]
    · simp only [hθ₂0, zero_div, zero_mul, add_zero]; rfl
  let v₁ : E := ∇ F₀ x_next - ∇ (fun y ↦ Optimization.highOrderTaylorPoly F₀ p x_curr y) x_next
  let v₂ : E := ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ_next
  have hv₁ : ‖v₁‖ ≤ (L_p / (p.factorial : ℝ)) * d ^ p := by
    have hfd := hF₀_lip.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp hF₀_cd x_curr x_next
    have h1 := (InnerProductSpace.toDual ℝ E).norm_map v₁
    dsimp only [v₁] at h1 ⊢; rw [map_sub, toDual_gradient, toDual_gradient] at h1; rwa [← h1]
  have hv₂ : ‖v₂‖ ≤ η₁ * d ^ min p q := by
    simpa [v₂, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hakkt_grad
  have hpow_p : d ^ (p - 1) * d = d ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hpow_q : d ^ (q - 1) * d = d ^ q := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have hgx_eq : gx = v₁ + v₂ - ((((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) •
      (x_next - x_curr)) - (((M / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr)) := by
    dsimp only [gx, v₁, v₂, regCoeff]
    rw [gradient_mtaObjModel hp hq hF₀_cd.contDiffAt M_p M x_next]
    simp only [sub_div, sub_mul, sub_smul]; abel
  have hMp_θ₁_nn : 0 ≤ M_p - θ₁ := by dsimp [θ₁, mtaLyapunovTheta1]; linarith
  have hθ₁_nn : 0 ≤ θ₁ := by dsimp [θ₁, mtaLyapunovTheta1]; linarith
  have hreg1_norm : ‖(((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_next - x_curr)‖ =
      ((M_p - θ₁) / (p.factorial : ℝ)) * d ^ p := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_p]
  have hreg2_norm : ‖((M / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr)‖ =
      (M / (q.factorial : ℝ)) * d ^ q := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_q]
  have hgx_norm : ‖gx‖ ≤ (L_p / (p.factorial : ℝ)) * d ^ p + η₁ * d ^ min p q +
      ((M_p - θ₁) / (p.factorial : ℝ)) * d ^ p + (M / (q.factorial : ℝ)) * d ^ q := by
    rw [hgx_eq]
    have h1 := norm_sub_le (v₁ + v₂ - ((((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) •
      (x_next - x_curr))) (((M / (q.factorial : ℝ)) * d ^ (q - 1)) • (x_next - x_curr))
    have h2 := norm_sub_le (v₁ + v₂)
      ((((M_p - θ₁) / (p.factorial : ℝ)) * d ^ (p - 1)) • (x_next - x_curr))
    have h3 := norm_add_le v₁ v₂
    linarith [hreg1_norm, hreg2_norm]
  have hgz_norm : ‖gz‖ = (θ₁ / (p.factorial : ℝ)) * d ^ p := by
    dsimp only [gz, regCoeff]
    rw [norm_smul, norm_sub_rev, Real.norm_of_nonneg (by positivity), mul_assoc, hpow_p]
  have hG_norm : ‖mtaLyapunovSubgradCLM gx gu gz‖ ≤
      mtaConstC1 p L_p M_p * d ^ p + (M / (q.factorial : ℝ)) * d ^ q + η₁ * d ^ min p q := by
    have htri : ‖mtaLyapunovSubgradCLM gx gu gz‖ ≤ ‖gx‖ + ‖gz‖ := by
      simpa [mtaTripletNorm_def] using norm_mtaLyapunovSubgradCLM_le gx gu gz
    have hcomb : (L_p / (p.factorial : ℝ)) * d ^ p + ((M_p - θ₁) / (p.factorial : ℝ)) * d ^ p +
        (θ₁ / (p.factorial : ℝ)) * d ^ p = mtaConstC1 p L_p M_p * d ^ p := by
      rw [mtaConstC1_def]; ring
    linarith
  have hC1_le : mtaConstC1 p L_p M_p ≤ mtaLyapunovBeta1 p L_p M_p := by
    rw [mtaLyapunovBeta1_def]; linarith [div_nonneg (sub_nonneg.mpr hMp)
      (mul_nonneg two_pos.le (Nat.cast_nonneg p.factorial))]
  have hM_le : M / (q.factorial : ℝ) ≤ mtaLyapunovBeta2 q M η₂ η₃ C_u D L_q M_q := by
    rw [mtaLyapunovBeta2_def, mtaConstC2_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, Nat.cast_zero,
      zero_mul, zero_div]
    have hsup0 : Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
        (fun j : Option (Fin 0) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ)) =
        0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
        (Finset.le_sup' (s := Finset.univ)
          (f := fun j : Option (Fin 0) ↦ j.elim 0 fun i ↦ (M_q i + L_q i) / ((q + 1).factorial : ℝ))
          (Finset.mem_univ none))
      cases j with
      | none => exact le_rfl
      | some i => exact Fin.elim0 i
    rw [hsup0, mul_zero, zero_add]
    have hrpow : 0 ≤ (η₂ / ((q + 1).factorial : ℝ)) ^ ((q : ℝ) / ((q : ℝ) + 1)) :=
      Real.rpow_nonneg (div_nonneg hη₂ (Nat.cast_nonneg _)) _
    linarith
  refine ⟨mtaLyapunovSubgradCLM gx gu gz, mtaLyapunovSubgradCLM_mem_limitingSubdiff hsmooth hsub,
    hG_norm, hG_norm.trans ?_⟩
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hC1_le (pow_nonneg (norm_nonneg _) _))
    (mul_le_mul_of_nonneg_right hM_le (pow_nonneg (norm_nonneg _) _))) le_rfl

/-- **Case-2 refutation of Lemma 4.8 (`\label{lem:5}`, lines 771–830) for constrained problems
(`m ≥ 1`)** on `EuclideanSpace ℝ (Fin 1)` with `m = 1`, `p = q = 1`: all standing assumptions of
Theorem 4.3 and Lemma 4.7 hold strictly (`0 < η₁, η₂, η₃, C_u, D`, `L_p < M_p`,
`L_q i + η₃ ≤ M_q i`, `M = mtaLyapunovM C_u η₂ L_q M_q > 0`, `HasSmoothData`,
`HasFeasibleBoundedSublevels`, `HasMFCQ`) for a non-stationary (`x (k + 1) ≠ x k`) infinite MTA
trajectory solving every subproblem globally (`u (k + 1) = 0`, `x k → 0`), yet every
`G ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal ...) (x (k + 1), u (k + 1), x k)`
satisfies `1 / 2 ≤ ‖G‖` for all `k`, refuting the subgradient bound at every `k` for
`(mtaLyapunovBeta1, mtaLyapunovBeta2)` and eventually for all `(β₁, β₂)`. -/
theorem disproof_lemma4_8 :
    ∃ (F₀ h : EuclideanSpace ℝ (Fin 1) → ℝ) (F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L_p M_p η₁ η₂ η₃ C_u D : ℝ) (L_q M_q : Fin 1 → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Fin 1 → ℝ)
      (Λ : ℕ → EuclideanSpace ℝ (Fin 1)),
      let M := mtaLyapunovM C_u η₂ L_q M_q
      let θ₁ := mtaLyapunovTheta1 L_p M_p
      let θ₂ := mtaLyapunovTheta2 C_u η₂ L_q M_q
      HasSmoothData F₀ h F 1 1 L_p L_q ∧ HasFeasibleBoundedSublevels F₀ h F ∧ HasMFCQ F ∧
      L_p < M_p ∧ 0 < M ∧ (∀ i, L_q i + η₃ ≤ M_q i) ∧
      0 < η₁ ∧ 0 < η₂ ∧ 0 < η₃ ∧ 0 < C_u ∧ 0 < D ∧
      x 0 ∈ feasibleSet F ∧ (∀ k, x k ∈ feasibleSet F) ∧ (∀ k, ‖x k‖ ≤ D) ∧
      (∀ k i, u (k + 1) i ≤ C_u) ∧ (∀ k, x (k + 1) ≠ x k) ∧
      (∀ k, IsMTADescent F₀ h 1 1 M_p M (x k) (x (k + 1))) ∧
      (∀ k, IsMTAApproxKKT F₀ h F 1 1 M_p M M_q η₁ η₂ η₃
        (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))) ∧
      (∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F 1 M_q (x k)) ∧
      (∀ k y, y ∈ mtaSubproblemFeasibleSet F 1 M_q (x k) →
        mtaObjModel F₀ 1 1 M_p M (x (k + 1)) (x k) + h (x (k + 1)) ≤
          mtaObjModel F₀ 1 1 M_p M y (x k) + h y) ∧
      (∀ k, ∀ G ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂)
          (x (k + 1), u (k + 1), x k), (1 / 2 : ℝ) ≤ ‖G‖) ∧
      (∀ β₁ β₂ : ℝ, ∃ k : ℕ, ¬ ∃ G ∈ VariationalAnalysis.limitingSubdiff
          (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂) (x (k + 1), u (k + 1), x k),
        ‖G‖ ≤ β₁ * ‖x (k + 1) - x k‖ ^ 1 + β₂ * ‖x (k + 1) - x k‖ ^ 1 +
          η₁ * ‖x (k + 1) - x k‖ ^ min 1 1) ∧
      (∀ k : ℕ, ¬ ∃ G ∈ VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ h F 1 1 θ₁ θ₂)
          (x (k + 1), u (k + 1), x k),
        ‖G‖ ≤ mtaLyapunovBeta1 1 L_p M_p * ‖x (k + 1) - x k‖ ^ 1 +
          mtaLyapunovBeta2 1 M η₂ η₃ C_u D L_q M_q * ‖x (k + 1) - x k‖ ^ 1 +
          η₁ * ‖x (k + 1) - x k‖ ^ min 1 1) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let e0 : E1 := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, E1]
  let F₀ : E1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 0
  let h : E1 → ℝ := fun _ ↦ 0
  let F : Fin 1 → E1 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1
  obtain ⟨hF₀_cd, hF₀_grad, hF₀_lip⟩ := e1_half_norm_sq_props 0
  obtain ⟨hF_cd, hF_grad, hF_lip⟩ := e1_half_norm_sq_props 1
  obtain ⟨hsub, hmfcq⟩ := e1_quad_ball_sublevels_and_mfcq (c := 1) zero_lt_one F₀ h
  have hsmooth : HasSmoothData F₀ h F 1 1 1 (fun _ ↦ 1) :=
    hasSmoothData_iff.mpr ⟨le_rfl, le_rfl, zero_lt_one, fun _ ↦ zero_lt_one, hF₀_cd,
      hF₀_lip, fun i ↦ by fin_cases i; exact hF_cd, fun i ↦ by fin_cases i; exact hF_lip,
      convexOn_const 0 convex_univ, continuous_const⟩
  have hM_eq : mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) = 11 := by
    simp; norm_num
  have hM_pos : 0 < mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) := by
    rw [hM_eq]; norm_num
  let x : ℕ → E1 := fun k ↦ ((12 / 13 : ℝ) ^ k / 10) • e0
  let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let Λ : ℕ → E1 := fun _ ↦ 0
  have hx_norm : ∀ k, ‖x k‖ = (12 / 13 : ℝ) ^ k / 10 := fun k ↦ by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
  have hx_le : ∀ k, ‖x k‖ ≤ 1 := fun k ↦ by
    rw [hx_norm]
    have hpow : (12 / 13 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hx_feas : ∀ k, x k ∈ feasibleSet F := fun k ↦
    mem_feasibleSet_iff.mpr fun i ↦ by
      fin_cases i; dsimp [F]; rw [hx_norm]
      have hpow0 : 0 ≤ (12 / 13 : ℝ) ^ k := by positivity
      have hpow : (12 / 13 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
  have hstep_eq : ∀ k, x (k + 1) - x k = (-(1 / 13 : ℝ)) • x k := fun k ↦ by
    dsimp [x]; rw [pow_succ]; module
  have hstep_norm : ∀ k, ‖x (k + 1) - x k‖ = (1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k := fun k ↦ by
    rw [hstep_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), hx_norm]; ring
  have hstep_ne : ∀ k, x (k + 1) ≠ x k := fun k heq ↦ by
    have hn : ‖x (k + 1) - x k‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hstep_norm] at hn
    exact (by positivity : (0 : ℝ) < (1 / 130 : ℝ) * (12 / 13) ^ k).ne' hn
  have hobj_val : ∀ k (y : E1),
      mtaObjModel F₀ 1 1 2 (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)) y (x k) -
        mtaObjModel F₀ 1 1 2 (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2))
          (x (k + 1)) (x k) =
      (13 / 2 : ℝ) * ‖y - x (k + 1)‖ ^ 2 := fun k y ↦ by
    rw [hM_eq, mtaObjModel_def, mtaObjModel_def, highOrderTaylorPoly_one_eq,
      highOrderTaylorPoly_one_eq, ((hF₀_grad (x k)).hasFDerivAt).fderiv,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      Nat.factorial_two]
    have hy_split : y - x (k + 1) = (y - x k) + (1 / 13 : ℝ) • x k := by
      rw [show y - x (k + 1) = (y - x k) - (x (k + 1) - x k) by abel, hstep_eq]; module
    have hsq1 : ‖y - x (k + 1)‖ ^ 2 =
        ‖y - x k‖ ^ 2 + 2 * ⟪y - x k, (1 / 13 : ℝ) • x k⟫ + ‖(1 / 13 : ℝ) • x k‖ ^ 2 := by
      rw [hy_split, norm_add_sq_real]
    have hstep_norm2 : ‖x (k + 1) - x k‖ ^ 2 = (1 / 169 : ℝ) * ‖x k‖ ^ 2 := by
      rw [hstep_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), mul_pow]
      norm_num
    have hin_step : ⟪x k, x (k + 1) - x k⟫ = -(1 / 13 : ℝ) * ‖x k‖ ^ 2 := by
      rw [hstep_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hin_cross : 2 * ⟪y - x k, (1 / 13 : ℝ) • x k⟫ = (2 / 13 : ℝ) * ⟪x k, y - x k⟫ := by
      rw [real_inner_smul_right, real_inner_comm]; ring
    have hsq_smul : ‖(1 / 13 : ℝ) • x k‖ ^ 2 = (1 / 169 : ℝ) * ‖x k‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; norm_num
    rw [hsq1, hin_cross, hsq_smul, hstep_norm2, hin_step]; ring
  have hmin : ∀ k (y : E1), y ∈ mtaSubproblemFeasibleSet F 1 (fun _ ↦ 2) (x k) →
      mtaObjModel F₀ 1 1 2 (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2))
          (x (k + 1)) (x k) + h (x (k + 1)) ≤
        mtaObjModel F₀ 1 1 2 (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)) y (x k) +
          h y := fun k y _ ↦ by
    dsimp [h]; rw [add_zero, add_zero]
    linarith [hobj_val k y, mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 2)
      (sq_nonneg ‖y - x (k + 1)‖)]
  have hdesc : ∀ k, IsMTADescent F₀ h 1 1 2
      (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)) (x k) (x (k + 1)) := fun k ↦ by
    rw [isMTADescent_iff, compositeObj_apply, ← mtaObjModel_self F₀ 1 1 2
      (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)) (x k)]
    dsimp [h]; rw [add_zero, add_zero]
    linarith [hobj_val k (x k), mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 2)
      (sq_nonneg ‖x k - x (k + 1)‖)]
  have hcm : ∀ k (i : Fin 1), mtaConModel (F i) 1 2 (x (k + 1)) (x k) ≤ 0 := fun k i ↦ by
    have hxk_le : ‖x k‖ ^ 2 ≤ 1 / 100 := by
      rw [hx_norm]
      have hpow0 : 0 ≤ (12 / 13 : ℝ) ^ k := by positivity
      have hpow : (12 / 13 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    rw [mtaConModel_def, highOrderTaylorPoly_one_eq, ((hF_grad (x k)).hasFDerivAt).fderiv,
      InnerProductSpace.toDual_apply_apply, hstep_eq, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hsn : ‖(-(1 / 13 : ℝ)) • x k‖ = (1 / 13 : ℝ) * ‖x k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
    rw [hsn, Nat.factorial_two]
    change (1 / 2 : ℝ) * ‖x k‖ ^ 2 - 1 + -(1 / 13 : ℝ) * ‖x k‖ ^ 2 +
      (2 : ℝ) / 2 * ((1 / 13 : ℝ) * ‖x k‖) ^ (1 + 1) ≤ 0
    nlinarith [sq_nonneg ‖x k‖]
  have hsubfeas : ∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F 1 (fun _ ↦ 2) (x k) :=
    fun k ↦ mem_mtaSubproblemFeasibleSet_iff.mpr (hcm k)
  have hakkt : ∀ k, IsMTAApproxKKT F₀ h F 1 1 2
      (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)) (fun _ ↦ 2) 1 1 (1 / 2)
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)) := fun k ↦ by
    rw [isMTAApproxKKT_iff]
    refine ⟨fun _ ↦ le_rfl, by simp [h, Λ], ?_, fun _ ↦ by simp [u], fun i ↦ ?_⟩
    · have hT1_grad :
          ∇ (fun w ↦ Optimization.highOrderTaylorPoly F₀ 1 (x k) w) (x (k + 1)) = x k := by
        let L_k := InnerProductSpace.toDual ℝ E1 (x k)
        have heq : (fun w ↦ Optimization.highOrderTaylorPoly F₀ 1 (x k) w) =
            fun w ↦ (F₀ (x k) - ⟪x k, x k⟫) + L_k w := funext fun w ↦ by
          rw [highOrderTaylorPoly_one_eq, ((hF₀_grad (x k)).hasFDerivAt).fderiv,
            InnerProductSpace.toDual_apply_apply]
          simp only [L_k, InnerProductSpace.toDual_apply_apply, inner_sub_right]; ring
        rw [heq]
        refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
        exact ((hasFDerivAt_const _ (x (k + 1))).add L_k.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp [L_k])
      rw [hM_eq, gradient_mtaObjModel le_rfl le_rfl hF₀_cd.contDiffAt 2 11 (x (k + 1)), hT1_grad]
      simp only [u, zero_smul, Finset.sum_const_zero, add_zero, Nat.factorial_one, Nat.cast_one,
        div_one, Nat.sub_self, pow_zero, mul_one, Λ]
      have hvec : x k + (2 : ℝ) • (x (k + 1) - x k) + (11 : ℝ) • (x (k + 1) - x k) = 0 := by
        rw [hstep_eq]; module
      rw [hvec, norm_zero]; positivity
    · rw [max_eq_left (hcm k i)]; positivity
  have hge_half : ∀ k, ∀ G ∈ VariationalAnalysis.limitingSubdiff
      (mtaLyapunovEReal F₀ h F 1 1 (mtaLyapunovTheta1 1 2)
        (mtaLyapunovTheta2 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)))
      (x (k + 1), u (k + 1), x k),
      (1 / 2 : ℝ) ≤ ‖G‖ := fun k G hG ↦ by
    obtain ⟨gx, gu, gz, rfl, hsubg⟩ := (mem_limitingSubdiff_mtaLyapunovEReal_iff hsmooth).mp hG
    have hgu0 : gu 0 = (1 / 2 : ℝ) * ‖x (k + 1)‖ ^ 2 - 1 := by
      rw [(isMTALyapunovSubgrad_iff.mp hsubg).2.1 0]
    have hnorm := norm_gu_le_norm_mtaLyapunovSubgradCLM gx gu gz 0
    have hxk1_le : ‖x (k + 1)‖ ^ 2 ≤ 1 / 100 := by
      rw [hx_norm]
      have hpow0 : 0 ≤ (12 / 13 : ℝ) ^ (k + 1) := by positivity
      have hpow : (12 / 13 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hgu0_le : gu 0 ≤ -(1 / 2 : ℝ) := by rw [hgu0]; linarith
    have habs : (1 / 2 : ℝ) ≤ |gu 0| := le_trans (by linarith) (neg_le_abs (gu 0))
    exact habs.trans hnorm
  have hbeta1 : mtaLyapunovBeta1 1 1 2 = 7 / 2 := by
    rw [mtaLyapunovBeta1_def, mtaConstC1_def]; norm_num
  have hbeta2 : mtaLyapunovBeta2 1 (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2))
      1 (1 / 2) 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) ≤ 53 / 2 := by
    rw [hM_eq, mtaLyapunovBeta2_def, mtaConstC2_def]
    have hsup : Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
        (fun j : Option (Fin 1) ↦ j.elim (0 : ℝ) fun _ ↦ (2 + 1) / ((1 + 1).factorial : ℝ)) =
        (3 / 2 : ℝ) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · cases j with
        | none => norm_num
        | some _ => simp [Nat.factorial_two]; norm_num
      · exact (by simp [Nat.factorial_two]; norm_num :
            (3 / 2 : ℝ) ≤ (some (0 : Fin 1) : Option (Fin 1)).elim 0
              fun _ ↦ (2 + 1) / ((1 + 1).factorial : ℝ)).trans
          (Finset.le_sup' (s := Finset.univ)
            (f := fun j : Option (Fin 1) ↦
              j.elim (0 : ℝ) fun _ ↦ (2 + 1) / ((1 + 1).factorial : ℝ))
            (Finset.mem_univ (some 0)))
    have hfac2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial_two]
    have hrpow_le : ((1 : ℝ) * (3 / 2 : ℝ) + 1 / (2 : ℝ)) ^
        ((1 : ℝ) / ((1 : ℝ) + 1)) ≤ (2 : ℝ) := by
      have hbase : ((1 : ℝ) * (3 / 2 : ℝ) + 1 / (2 : ℝ)) = 2 := by norm_num
      rw [hbase]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) / (1 + 1) ≤ 1)
    rw [hsup, hfac2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      mul_one, Nat.factorial_one, div_one]
    linarith
  refine ⟨F₀, h, F, 1, 2, 1, 1, 1 / 2, 1, 1, fun _ ↦ 1, fun _ ↦ 2, x, u, Λ,
    hsmooth, hsub, hmfcq, by norm_num, hM_pos, fun _ ↦ by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hx_feas 0, hx_feas, hx_le, fun _ _ ↦ by norm_num,
    hstep_ne, hdesc, hakkt, hsubfeas, hmin, hge_half, ?_, ?_⟩
  · intro β₁ β₂
    have htend : Tendsto (fun k : ℕ ↦ (|β₁| + |β₂| + 1) * ((1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (12 / 13 : ℝ) < 1)).const_mul (1 / 130 : ℝ)).const_mul (|β₁| + |β₂| + 1)
    obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ⟨k, fun ⟨G, hG, hle⟩ ↦ ?_⟩
    have h1 := hge_half k G hG
    simp only [min_self, pow_one, one_mul, hstep_norm] at hle
    have h2 : β₁ * ((1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k) +
          β₂ * ((1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k) + (1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k ≤
        (|β₁| + |β₂| + 1) * ((1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k) := by
      have hn : 0 ≤ (1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k := by positivity
      nlinarith [le_abs_self β₁, le_abs_self β₂]
    linarith
  · intro k ⟨G, hG, hle⟩
    have h1 := hge_half k G hG
    simp only [min_self, pow_one, one_mul, hstep_norm] at hle
    have hstep_ub : (1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k ≤ 1 / 130 := by
      have hpow : (12 / 13 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hrhs_le : mtaLyapunovBeta1 1 1 2 * ((1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k) +
          mtaLyapunovBeta2 1 (mtaLyapunovM 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)) 1
            (1 / 2) 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) *
            ((1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k) +
          (1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k ≤ 31 * (1 / 130 : ℝ) := by
      have hn : 0 ≤ (1 / 130 : ℝ) * (12 / 13 : ℝ) ^ k := by positivity
      nlinarith
    linarith

/-- **Non-vacuity of Lemma 4.7 / Lemma 4.8 standing and local hypotheses** (`m = 1`, `p = q = 1`)
on `EuclideanSpace ℝ (Fin 1)`: `HasSmoothData`, `HasFeasibleBoundedSublevels`, `HasMFCQ`, strict
parameter inequalities, and a non-stationary (`x (k + 1) ≠ x k`) infinite MTA sequence solving
every subproblem globally while satisfying `IsMTADescent` and `IsMTAApproxKKT`. -/
theorem nonvacuity_mta_lyapunov_hypotheses :
    ∃ (F₀ h : EuclideanSpace ℝ (Fin 1) → ℝ) (F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L_p M_p η₁ η₂ η₃ C_u D : ℝ) (L_q M_q : Fin 1 → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Fin 1 → ℝ)
      (Λ : ℕ → EuclideanSpace ℝ (Fin 1)),
      let M := mtaLyapunovM C_u η₂ L_q M_q
      HasSmoothData F₀ h F 1 1 L_p L_q ∧ HasFeasibleBoundedSublevels F₀ h F ∧ HasMFCQ F ∧
      L_p < M_p ∧ 0 < M ∧ (∀ i, L_q i + η₃ ≤ M_q i) ∧
      0 < η₁ ∧ 0 < η₂ ∧ 0 < η₃ ∧ 0 < C_u ∧ 0 < D ∧
      x 0 ∈ feasibleSet F ∧ (∀ k, x k ∈ feasibleSet F) ∧ (∀ k, ‖x k‖ ≤ D) ∧
      (∀ k i, u (k + 1) i ≤ C_u) ∧ (∀ k, x (k + 1) ≠ x k) ∧
      (∀ k, IsMTADescent F₀ h 1 1 M_p M (x k) (x (k + 1))) ∧
      (∀ k, IsMTAApproxKKT F₀ h F 1 1 M_p M M_q η₁ η₂ η₃
        (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))) ∧
      (∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F 1 M_q (x k)) ∧
      (∀ k y, y ∈ mtaSubproblemFeasibleSet F 1 M_q (x k) →
        mtaObjModel F₀ 1 1 M_p M (x (k + 1)) (x k) + h (x (k + 1)) ≤
          mtaObjModel F₀ 1 1 M_p M y (x k) + h y) := by
  obtain ⟨F₀, h, F, L_p, M_p, η₁, η₂, η₃, C_u, D, L_q, M_q, x, u, Λ,
      hsmooth, hsub, hmfcq, hMp, hM, hMq, hη₁, hη₂, hη₃, hCu_pos, hD_pos, hx0, hfeas, hD, hCu,
      hne, hdesc, hakkt, hsubfeas, hmin, _, _, _⟩ := disproof_lemma4_8
  exact ⟨F₀, h, F, L_p, M_p, η₁, η₂, η₃, C_u, D, L_q, M_q, x, u, Λ,
    hsmooth, hsub, hmfcq, hMp, hM, hMq, hη₁, hη₂, hη₃, hCu_pos, hD_pos, hx0, hfeas, hD, hCu,
    hne, hdesc, hakkt, hsubfeas, hmin⟩

/-- **Disproof of the omitted `∂_x` regularization derivative in Lemma 4.8 (line 802)**
inside `VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal ...)`. -/
theorem disproof_lemma4_8_missing_reg_deriv {m : ℕ} {F₀ : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p θ₁ θ₂ : ℝ} {L_q : Fin m → ℝ} {x_curr x_next : E}
    (hsmooth : HasSmoothData F₀ (fun _ ↦ 0) F p q L_p L_q)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 ≤ θ₂) (hne : x_next ≠ x_curr)
    (u_next : Fin m → ℝ) {gu : Fin m → ℝ} {gz : E} :
    mtaLyapunovSubgradCLM (∇ F₀ x_next + ∑ i : Fin m, u_next i • ∇ (F i) x_next) gu gz ∉
      VariationalAnalysis.limitingSubdiff (mtaLyapunovEReal F₀ (fun _ ↦ 0) F p q θ₁ θ₂)
        (x_next, u_next, x_curr) := by
  intro hmem
  obtain ⟨gx', gu', gz', heq, hsub⟩ :=
    (mem_limitingSubdiff_mtaLyapunovEReal_iff hsmooth).mp hmem
  rcases mtaLyapunovSubgradCLM_inj heq with ⟨hgx_eq, _, _⟩
  rcases isMTALyapunovSubgrad_iff.mp hsub with ⟨⟨Λ, hΛ, hgx⟩, _, _⟩
  have hΛ0 : Λ = 0 := by
    have h1 := (mem_convexSubdiff_iff.mp hΛ) (x_next + Λ)
    simp only [zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg ‖Λ‖)))
  rw [← hgx_eq, hΛ0, add_zero] at hgx
  have hreg0 : (((θ₁ / (p.factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p - 1) +
      (θ₂ / (q.factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q - 1)) • (x_next - x_curr)) = 0 :=
    (add_left_cancel (by rw [add_zero]; exact hgx)).symm
  have hneg : (((θ₁ / (p.factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p - 1) +
      (θ₂ / (q.factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q - 1)) • (x_curr - x_next)) = 0 := by
    rw [show x_curr - x_next = -(x_next - x_curr) by abel, smul_neg, hreg0, neg_zero]
  exact hne (eq_of_reg_grad_zero hθ₁ hθ₂ hneg).symm

end Lemma48

end Papers.arxiv_2402_15022
