module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Yukawa, "Continuous Relaxation of
   Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion", arXiv:2409.05316 (v1),
   https://arxiv.org/abs/2409.05316, DOI: https://doi.org/10.1109/OJSP.2025.3579646. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2409_05316.ProximalConversion
public import Papers.arxiv_2409_05316.ProximalInclusion
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment

/-!
# Continuous Relaxation of Discontinuous Hard Shrinkage to Firm Shrinkage

This module formalizes Section IV-A (and the one-dimensional selection non-surjectivity witness of
Section IV-B) of Masahiro Yukawa, *"Continuous Relaxation of Discontinuous Shrinkage Operator:
Proximal Inclusion and Conversion"*, arXiv:2409.05316v1, under standard Lean axioms:

- **$\ell_0$ pseudo-norm and hard shrinkage**: properness, lower semicontinuity, failure of finite
  $\rho$-weak convexity, closed-form $\mathbf{Prox}_{\|\cdot\|_0}$, and selection property of
  $\mathrm{hard}_{\sqrt{2}}$.
- **MC penalty and $1$-weakly-convex envelope**: continuity and $(1 / \lambda_2)$-weak convexity of
  $\varphi_{\lambda_2}^{\mathrm{MC}}$, Fenchel conjugate of $\|\cdot\|_0 + \frac{1}{2}|\cdot|^2$,
  and $\widetilde{\|\cdot\|}_0 = \sqrt{2}\,\varphi_{\sqrt{2}}^{\mathrm{MC}}$.
- **Envelope proximity operator, unique maximal monotone extension, and non-surjectivity**:
  closed-form $\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}$, strict inclusion at $\sqrt{2}$ vs.
  equality at $0$, uniqueness of $\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}$ as a maximally monotone
  extension of $\mathrm{hard}_{\sqrt{2}}$, and non-surjectivity of selections.
- **Firm shrinkage conversion and $\delta \downarrow 0$ limit**:
  $\mathrm{s\text{-}Prox}_{\lambda_1 \varphi_{\lambda_2}^{\mathrm{MC}}} =
  \mathrm{firm}_{\lambda_1, \lambda_2}$, conversion identity
  $\mathrm{s\text{-}Prox}_{\widetilde{\|\cdot\|}_0 / (\delta + 1)} =
  \mathrm{firm}_{\sqrt{2} / (\delta + 1), \sqrt{2}}$, pointwise convergence to
  $\mathrm{hard}_{\sqrt{2}}(x)$ for $|x| \ne \sqrt{2}$, and threshold discrepancy at $\pm\sqrt{2}$.

## Main declarations

- `l0Penalty`, `hardShrinkage`, `not_isWeaklyConvexExt_l0Penalty`, `proxSet_l0Penalty`,
  `isSelection_hardShrinkage_l0Penalty`
- `mcPenalty`, `fenchelConjugate_l0Penalty_add_halfNormSq_ite`,
  `weaklyConvexEnv_l0Penalty_piecewise`, `weaklyConvexEnv_l0Penalty_eq`,
  `inGamma0_weaklyConvexEnv_l0Penalty_add_halfNormSq`, `proxSet_weaklyConvexEnv_l0Penalty`,
  `proxSet_l0Penalty_zero_eq_proxSet_weaklyConvexEnv`,
  `unique_isMaximalMonotone_extension_hardShrinkage`,
  `range_ne_univ_of_isSelection_proxSet_weaklyConvexEnv_l0Penalty`
- `firmShrinkage`, `sProx_mul_mcPenalty_eq_firmShrinkage`, `sProx_weaklyConvexEnv_l0Penalty_div`,
  `proxConversion_weaklyConvexEnv_l0Penalty_eq_firmShrinkage`,
  `tendsto_firmShrinkage_ite_lt_sqrt_two`, `tendsto_firmShrinkage_hardShrinkage_of_abs_ne`,
  `not_tendsto_firmShrinkage_hardShrinkage_sqrt_two`,
  `not_tendsto_firmShrinkage_hardShrinkage_neg_sqrt_two`

## Source correspondence

Read against `weaklyconvex.tex` (arXiv:2409.05316v1, lines
1080–1330 and 1741): `\label{subsec:l0_mc}`, Eq. (11), Eq. (12), Eq. (13), and Eq. (14).

## Formalization Notes

- At $x = \pm\sqrt{2}$ (`weaklyconvex.tex`, lines 1325–1328, arXiv:2409.05316v1),
  $\mathrm{firm}_{\sqrt{2}/(\delta+1),\sqrt{2}}(\pm\sqrt{2}) = \pm\sqrt{2} \ne 0 =
  \mathrm{hard}_{\sqrt{2}}(\pm\sqrt{2})$ for all $\delta > 0$
  (`not_tendsto_firmShrinkage_hardShrinkage_sqrt_two`,
  `not_tendsto_firmShrinkage_hardShrinkage_neg_sqrt_two`); globally the limit is the selection
  $x \mapsto \mathbf{1}_{|x| \ge \sqrt{2}}\,x \in \mathbf{Prox}_{\|\cdot\|_0}(x)$
  (`tendsto_firmShrinkage_ite_lt_sqrt_two`).
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

open MonotoneOperator (IsMaximalMonotone IsSetMonotone ofFun opAdd opInv opSmul)
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 IsProperPotential halfNormSq)

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
private lemma sq_sqrt_two : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two

private lemma abs_le_sqrt_two_iff {x : ℝ} : |x| ≤ Real.sqrt 2 ↔ x ^ 2 ≤ 2 := by
  rw [← sq_le_sq₀ (abs_nonneg x) (Real.sqrt_nonneg 2), sq_abs, sq_sqrt_two]

private lemma abs_lt_sqrt_two_iff {x : ℝ} : |x| < Real.sqrt 2 ↔ x ^ 2 < 2 := by
  rw [← sq_lt_sq₀ (abs_nonneg x) (Real.sqrt_nonneg 2), sq_abs, sq_sqrt_two]

private lemma abs_eq_sqrt_two_iff {x : ℝ} : |x| = Real.sqrt 2 ↔ x ^ 2 = 2 :=
  ⟨fun h ↦ by rw [← sq_abs, h, sq_sqrt_two], fun h ↦ le_antisymm
    (abs_le_sqrt_two_iff.mpr h.le) (not_lt.mp fun hlt ↦ (abs_lt_sqrt_two_iff.mp hlt).ne h)⟩

private lemma sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫ = a * b := by
  rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

private lemma mono_mul_nonneg {A : ℝ → Set ℝ} (hA : IsSetMonotone A) {x z y w : ℝ}
    (hy : y ∈ A x) (hw : w ∈ A z) : 0 ≤ (x - z) * (y - w) := by
  have h := MonotoneOperator.isSetMonotone_iff.mp hA hy hw; rwa [real_inner_eq_mul] at h

private lemma ereal_div_coe_eq_inv_mul {c : ℝ} (hc : 0 < c) (a : EReal) :
    a / (c : EReal) = ((c⁻¹ : ℝ) : EReal) * a := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  induction a with
  | bot => rw [EReal.bot_div_of_pos_ne_top hc_pos (EReal.coe_ne_top c),
      EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
  | top => rw [EReal.top_div_of_pos_ne_top hc_pos (EReal.coe_ne_top c),
      EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
  | coe _ => rw [← EReal.coe_div, ← EReal.coe_mul]; congr 1; ring

/-! ### 1. The $\ell_0$ pseudo-norm and hard shrinkage operator -/

/-- Real-valued $\ell_0$ pseudo-norm on $\mathbb{R}$, taking value $0$ at $0$ and $1$ elsewhere. -/
noncomputable def l0PenaltyReal (x : ℝ) : ℝ := if x = 0 then 0 else 1
theorem l0PenaltyReal_def : l0PenaltyReal = fun x : ℝ ↦ if x = 0 then 0 else 1 := by rfl
@[simp, grind =]
theorem l0PenaltyReal_apply (x : ℝ) : l0PenaltyReal x = if x = 0 then 0 else 1 := by rfl

theorem l0PenaltyReal_nonneg (x : ℝ) : 0 ≤ l0PenaltyReal x := by
  rw [l0PenaltyReal_apply]; split_ifs <;> norm_num

/-- Extended-real $\ell_0$ pseudo-norm $\|\cdot\|_0 : \mathbb{R} \to \overline{\mathbb{R}}$. -/
noncomputable def l0Penalty (x : ℝ) : EReal := (l0PenaltyReal x : EReal)
theorem l0Penalty_def : l0Penalty = fun x : ℝ ↦ (l0PenaltyReal x : EReal) := by rfl
@[grind =] theorem l0Penalty_apply (x : ℝ) : l0Penalty x = (l0PenaltyReal x : EReal) := by rfl
@[simp] theorem l0Penalty_zero : l0Penalty 0 = 0 := by simp [l0Penalty_apply]
theorem l0Penalty_of_ne_zero {x : ℝ} (hx : x ≠ 0) : l0Penalty x = 1 := by simp [l0Penalty_apply, hx]

/-- Properness of the extended-real $\ell_0$ pseudo-norm. -/
theorem isProperPotential_l0Penalty : IsProperPotential l0Penalty := by
  exact VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun x ↦ by rw [l0Penalty_apply]; exact EReal.coe_ne_bot _, 0, by simp⟩

/-- Lower semicontinuity of the extended-real $\ell_0$ pseudo-norm on $\mathbb{R}$. -/
theorem lowerSemicontinuous_l0Penalty : LowerSemicontinuous l0Penalty := by
  intro x a ha; rcases eq_or_ne x 0 with rfl | hx
  · rw [l0Penalty_zero] at ha
    exact Filter.Eventually.of_forall fun z ↦
      ha.trans_le (by rw [l0Penalty_apply]; exact EReal.coe_nonneg.mpr (l0PenaltyReal_nonneg z))
  · rw [l0Penalty_of_ne_zero hx] at ha
    filter_upwards [eventually_ne_nhds hx] with z hz using by rwa [l0Penalty_of_ne_zero hz]

/-- Failure of $\rho$-weak convexity of $\|\cdot\|_0$ for every finite $\rho \in \mathbb{R}$. -/
theorem not_isWeaklyConvexExt_l0Penalty : ∀ ρ : ℝ, ¬ IsWeaklyConvexExt ρ l0Penalty := by
  intro ρ hwc; rw [l0Penalty_def, isWeaklyConvexExt_coe_iff] at hwc
  let d : ℝ := |ρ| + 1; have hd_pos : 0 < d := by positivity
  let y : ℝ := d⁻¹; have hy_pos : 0 < y := inv_pos.mpr hd_pos
  have hmid_ne : (2⁻¹ : ℝ) * y ≠ 0 := by positivity
  have hconv := hwc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_eq_mul, l0PenaltyReal_apply, mul_zero, zero_add, ↓reduceIte, hy_pos.ne',
    hmid_ne, Real.norm_eq_abs, sq_abs] at hconv
  have hρy : 4 ≤ ρ * y ^ 2 := by nlinarith
  have hy_cancel : y ^ 2 * d ^ 2 = 1 := by dsimp [y]; field_simp [hd_pos.ne']
  nlinarith [mul_le_mul_of_nonneg_right hρy (sq_nonneg d), le_abs_self ρ, abs_nonneg ρ]

/-- Hard shrinkage operator $\mathrm{hard}_\lambda(x) = 0$ if $|x| \le \lambda$, else $x$. -/
noncomputable def hardShrinkage (lam x : ℝ) : ℝ := if |x| ≤ lam then 0 else x
theorem hardShrinkage_def (lam : ℝ) :
    hardShrinkage lam = fun x : ℝ ↦ if |x| ≤ lam then 0 else x := by rfl
@[simp, grind =] theorem hardShrinkage_apply (lam x : ℝ) :
    hardShrinkage lam x = if |x| ≤ lam then 0 else x := by rfl

theorem hardShrinkage_of_abs_le {lam x : ℝ} (hx : |x| ≤ lam) : hardShrinkage lam x = 0 := by
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

theorem hardShrinkage_of_lt_abs {lam x : ℝ} (hx : lam < |x|) : hardShrinkage lam x = x := by
  exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

/-- Closed-form set-valued proximity operator of the $\ell_0$ pseudo-norm on $\mathbb{R}$. -/
theorem proxSet_l0Penalty (x : ℝ) :
    proxSet l0Penalty x =
      if |x| < Real.sqrt 2 then {0} else if |x| = Real.sqrt 2 then {0, x} else {x} := by
  let Φ : ℝ → ℝ := fun y ↦ l0PenaltyReal y + 2⁻¹ * (x - y) ^ 2
  have hΦ0 : Φ 0 = 2⁻¹ * x ^ 2 := by simp [Φ]
  have hΦ_ge (y : ℝ) : min (2⁻¹ * x ^ 2) 1 ≤ Φ y := by
    dsimp [Φ]; rw [l0PenaltyReal_apply]; split_ifs with hy
    · subst hy; exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (x - y)])
  have hΦ_gt {y : ℝ} (hy0 : y ≠ 0) (hyx : y ≠ x) : 1 < Φ y := by
    dsimp [Φ]; simp only [l0PenaltyReal_apply, hy0, ↓reduceIte]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hyx))]
  ext p; rw [mem_proxSet_iff]
  have hmem : (∀ y : ℝ, l0Penalty p + ((2⁻¹ * ‖x - p‖ ^ 2 : ℝ) : EReal) ≤
      l0Penalty y + ((2⁻¹ * ‖x - y‖ ^ 2 : ℝ) : EReal)) ↔ ∀ y : ℝ, Φ p ≤ Φ y :=
    forall_congr' fun y ↦ by
      rw [l0Penalty_apply, l0Penalty_apply, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [hmem]; split_ifs with hlt heq
  · have hx2 : x ^ 2 < 2 := abs_lt_sqrt_two_iff.mp hlt
    rw [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ by_contra fun hp0 ↦ ?_, fun hp y ↦ ?_⟩
    · have h0 := hp 0; dsimp [Φ] at h0; simp only [l0PenaltyReal_apply, hp0, ↓reduceIte] at h0
      nlinarith [sq_nonneg (x - p)]
    · rw [hp, hΦ0]; exact (le_min le_rfl (by linarith)).trans (hΦ_ge y)
  · have hx2 : x ^ 2 = 2 := abs_eq_sqrt_two_iff.mp heq
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hx2; norm_num at hx2
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ or_iff_not_imp_left.mpr fun hp0 ↦ by_contra fun hpx ↦ ?_, fun hp y ↦ ?_⟩
    · linarith [hp 0, hΦ0, hΦ_gt hp0 hpx]
    · rcases hp with hp | hp <;> rw [hp]
      · rw [hΦ0]; exact (le_min le_rfl (by linarith)).trans (hΦ_ge y)
      · have hΦx : Φ x = 1 := by simp [Φ, hx0]
        rw [hΦx]; exact (le_min (by linarith) le_rfl).trans (hΦ_ge y)
  · have hgt : Real.sqrt 2 < |x| := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hx2 : 2 < x ^ 2 := not_le.mp (mt abs_le_sqrt_two_iff.mpr (not_le_of_gt hgt))
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hx2; norm_num at hx2
    have hΦx : Φ x = 1 := by simp [Φ, hx0]
    rw [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ by_contra fun hpx ↦ ?_, fun hp y ↦ ?_⟩
    · by_cases hp0 : p = 0
      · linarith [hp x, hp0 ▸ hΦ0, hΦx]
      · linarith [hp x, hΦx, hΦ_gt hp0 hpx]
    · rw [hp, hΦx]; exact (le_min (by linarith) le_rfl).trans (hΦ_ge y)

/-- Hard shrinkage $\mathrm{hard}_{\sqrt{2}}$ is a selection of $\mathbf{Prox}_{\|\cdot\|_0}$. -/
theorem isSelection_hardShrinkage_l0Penalty :
    IsSelection (hardShrinkage (Real.sqrt 2)) (proxSet l0Penalty) := by
  refine isSelection_iff.mpr fun x ↦ ?_; rw [proxSet_l0Penalty, hardShrinkage_apply]
  by_cases hlt : |x| < Real.sqrt 2
  · simp [hlt, hlt.le]
  · by_cases heq : |x| = Real.sqrt 2
    · simp [heq]
    · simp [hlt, heq, show ¬ |x| ≤ Real.sqrt 2 from fun h ↦ heq (le_antisymm h (not_lt.mp hlt))]

/-! ### 2. Minimax concave penalty and the $1$-weakly-convex envelope of $\|\cdot\|_0$ -/

/-- Real-valued minimax concave (MC) penalty $\varphi_{\lambda_2}^{\mathrm{MC}}(x)$. -/
noncomputable def mcPenaltyReal (lam2 x : ℝ) : ℝ :=
  if |x| ≤ lam2 then |x| - x ^ 2 / (2 * lam2) else lam2 / 2

theorem mcPenaltyReal_def (lam2 : ℝ) :
    mcPenaltyReal lam2 = fun x : ℝ ↦
      if |x| ≤ lam2 then |x| - x ^ 2 / (2 * lam2) else lam2 / 2 := by rfl

@[simp, grind =] theorem mcPenaltyReal_apply (lam2 x : ℝ) :
    mcPenaltyReal lam2 x =
      if |x| ≤ lam2 then |x| - x ^ 2 / (2 * lam2) else lam2 / 2 := by rfl

/-- Extended-real minimax concave (MC) penalty $\varphi_{\lambda_2}^{\mathrm{MC}}$. -/
noncomputable def mcPenalty (lam2 x : ℝ) : EReal := (mcPenaltyReal lam2 x : EReal)
theorem mcPenalty_def (lam2 : ℝ) :
    mcPenalty lam2 = fun x : ℝ ↦ (mcPenaltyReal lam2 x : EReal) := by rfl
@[simp, grind =]
theorem mcPenalty_apply (lam2 x : ℝ) : mcPenalty lam2 x = (mcPenaltyReal lam2 x : EReal) := by rfl

private lemma mcPenaltyReal_add_inv_sq {lam2 : ℝ} (hlam2 : 0 < lam2) (x : ℝ) :
    mcPenaltyReal lam2 x + x ^ 2 / (2 * lam2) =
      |x| + (max (|x| - lam2) 0) ^ 2 / (2 * lam2) := by
  rw [mcPenaltyReal_apply]; split_ifs with hx
  · rw [max_eq_right (by linarith)]; ring
  · push Not at hx; rw [max_eq_left (by linarith)]
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x; field_simp [hlam2.ne']; nlinarith

/-- Continuity of the real-valued MC penalty $\varphi_{\lambda_2}^{\mathrm{MC}}$ for
$\lambda_2 > 0$. -/
theorem continuous_mcPenaltyReal {lam2 : ℝ} (hlam2 : 0 < lam2) :
    Continuous (mcPenaltyReal lam2) := by
  have hsum : Continuous (fun x : ℝ ↦ mcPenaltyReal lam2 x + x ^ 2 / (2 * lam2)) := by
    simp_rw [mcPenaltyReal_add_inv_sq hlam2]
    exact continuous_abs.add
      ((((continuous_abs.sub continuous_const).max continuous_const).pow 2).div_const _)
  convert hsum.sub ((continuous_id.pow 2).div_const (2 * lam2)) using 1; ext x; simp

/-- Continuity of the extended-real MC penalty $\varphi_{\lambda_2}^{\mathrm{MC}}$ for
$\lambda_2 > 0$. -/
theorem continuous_mcPenalty {lam2 : ℝ} (hlam2 : 0 < lam2) : Continuous (mcPenalty lam2) := by
  exact continuous_coe_real_ereal.comp (continuous_mcPenaltyReal hlam2)

/-- For $\lambda_2 > 0$, $\varphi_{\lambda_2}^{\mathrm{MC}} + \frac{1}{2\lambda_2}|\cdot|^2 \in
\Gamma_0(\mathbb{R})$. -/
theorem inGamma0_mcPenalty_add_inv_halfNormSq {lam2 : ℝ} (hlam2 : 0 < lam2) :
    InGamma0 (fun x : ℝ ↦ mcPenalty lam2 x + ((lam2⁻¹ : ℝ) : EReal) * halfNormSq x) := by
  let g : ℝ → ℝ := fun x ↦ mcPenaltyReal lam2 x + x ^ 2 / (2 * lam2)
  have hfun : (fun x : ℝ ↦ mcPenalty lam2 x + ((lam2⁻¹ : ℝ) : EReal) * halfNormSq x) =
      fun x : ℝ ↦ (g x : EReal) := funext fun x ↦ by
    rw [mcPenalty_apply, VariationalAnalysis.halfNormSq_apply, Real.norm_eq_abs, sq_abs,
      ← EReal.coe_mul, ← EReal.coe_add]; congr 1; dsimp [g]; field_simp [hlam2.ne']
  rw [hfun]
  refine inGamma0_coe_of_convexOn_of_continuous ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    ((continuous_mcPenaltyReal hlam2).add ((continuous_id.pow 2).div_const _))
  simp only [g, mcPenaltyReal_add_inv_sq hlam2, smul_eq_mul]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  set m₁ : ℝ := max (|x| - lam2) 0; set m₂ : ℝ := max (|y| - lam2) 0
  have hlam_ab : a * lam2 + b * lam2 = lam2 := by linear_combination lam2 * hab
  have hm_le : max (|a * x + b * y| - lam2) 0 ≤ a * m₁ + b * m₂ :=
    max_le (by linarith [mul_le_mul_of_nonneg_left (le_max_left (|x| - lam2) 0) ha,
        mul_le_mul_of_nonneg_left (le_max_left (|y| - lam2) 0) hb])
      (by positivity [le_max_right (|x| - lam2) 0, le_max_right (|y| - lam2) 0])
  have hsq_le := pow_le_pow_left₀ (le_max_right _ _) hm_le 2
  have hquad : a * m₁ ^ 2 + b * m₂ ^ 2 - (a * m₁ + b * m₂) ^ 2 = a * b * (m₁ - m₂) ^ 2 := by
    linear_combination (a * m₁ ^ 2 + b * m₂ ^ 2) * hab.symm
  have hdiv_le : (max (|a * x + b * y| - lam2) 0) ^ 2 / (2 * lam2) ≤
      a * (m₁ ^ 2 / (2 * lam2)) + b * (m₂ ^ 2 / (2 * lam2)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (a * (m₁ ^ 2 / (2 * lam2)) + b * (m₂ ^ 2 / (2 * lam2))) * (2 * lam2) =
        a * m₁ ^ 2 + b * m₂ ^ 2 := by field_simp [hlam2.ne']
    rw [h1]; nlinarith [sq_nonneg (m₁ - m₂), mul_nonneg ha hb]
  linarith

/-- $(1 / \lambda_2)$-weak convexity of $\varphi_{\lambda_2}^{\mathrm{MC}}$ for $\lambda_2 > 0$. -/
theorem isWeaklyConvexExt_mcPenalty {lam2 : ℝ} (hlam2 : 0 < lam2) :
    IsWeaklyConvexExt (1 / lam2) (mcPenalty lam2) := by
  rw [one_div]
  exact ((inGamma0_add_coe_mul_halfNormSq_iff (E := ℝ)).mp
    (inGamma0_mcPenalty_add_inv_halfNormSq hlam2)).2.2

/-- Exact Fenchel conjugate of $\|\cdot\|_0 + \frac{1}{2}|\cdot|^2$ on $\mathbb{R}$. -/
theorem fenchelConjugate_l0Penalty_add_halfNormSq (u : ℝ) :
    fenchelConjugate (innerₗ ℝ) (fun y ↦ l0Penalty y + halfNormSq y) u =
      ((max 0 (|u| ^ 2 / 2 - 1) : ℝ) : EReal) := by
  have hg (y : ℝ) : l0Penalty y + halfNormSq y = ((l0PenaltyReal y + y ^ 2 / 2 : ℝ) : EReal) := by
    rw [l0Penalty_apply, VariationalAnalysis.halfNormSq_apply, Real.norm_eq_abs, sq_abs,
      ← EReal.coe_add]; congr 1; ring
  rw [sq_abs]; refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun y ↦ ?_) ?_
  · rw [innerₗ_apply_apply, real_inner_eq_mul, hg y, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      l0PenaltyReal_apply]
    split_ifs with hy
    · subst hy; simp
    · exact (by nlinarith [sq_nonneg (y - u)] : y * u - (1 + y ^ 2 / 2) ≤ u ^ 2 / 2 - 1).trans
        (le_max_right _ _)
  · rcases le_or_gt (u ^ 2 / 2 - 1) 0 with hle | hgt
    · rw [max_eq_left hle]
      have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun y ↦ l0Penalty y + halfNormSq y) 0 u
      rw [innerₗ_apply_apply, real_inner_eq_mul, zero_mul, EReal.coe_zero, hg 0] at h0
      simpa using h0
    · rw [max_eq_right hgt.le]
      have hu0 : u ≠ 0 := fun h ↦ by rw [h] at hgt; norm_num at hgt
      have hu := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun y ↦ l0Penalty y + halfNormSq y) u u
      rw [innerₗ_apply_apply, real_inner_eq_mul, hg u, l0PenaltyReal_apply,
        ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim, ← EReal.coe_sub] at hu
      convert hu using 2; ring

/-- Piecewise threshold form of $(\|\cdot\|_0 + \frac{1}{2}|\cdot|^2)^\star$. -/
theorem fenchelConjugate_l0Penalty_add_halfNormSq_ite (u : ℝ) :
    fenchelConjugate (innerₗ ℝ) (fun y ↦ l0Penalty y + halfNormSq y) u =
      ((if |u| ≤ Real.sqrt 2 then 0 else u ^ 2 / 2 - 1 : ℝ) : EReal) := by
  rw [fenchelConjugate_l0Penalty_add_halfNormSq, sq_abs]; congr 1; split_ifs with hu
  · exact max_eq_left (by linarith [abs_le_sqrt_two_iff.mp hu])
  · exact max_eq_right (by linarith [not_le.mp (mt abs_le_sqrt_two_iff.mpr hu)])

/-- Properness of the Fenchel conjugate $(\|\cdot\|_0 + \frac{1}{2}|\cdot|^2)^\star$. -/
theorem isProperPotential_fenchelConjugate_l0Penalty_add_halfNormSq :
    IsProperPotential (fenchelConjugate (innerₗ ℝ) (fun y ↦ l0Penalty y + halfNormSq y)) := by
  exact VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun u ↦ by rw [fenchelConjugate_l0Penalty_add_halfNormSq]; exact EReal.coe_ne_bot _,
      0, by rw [fenchelConjugate_l0Penalty_add_halfNormSq]; exact EReal.coe_ne_top _⟩

/-- Piecewise closed-form formula for $\widetilde{\|\cdot\|}_0$. -/
theorem weaklyConvexEnv_l0Penalty_piecewise (x : ℝ) :
    weaklyConvexEnv l0Penalty x =
      ((if |x| ≤ Real.sqrt 2 then Real.sqrt 2 * |x| - x ^ 2 / 2 else 1 : ℝ) : EReal) := by
  let h : ℝ → EReal := fenchelConjugate (innerₗ ℝ) (fun y ↦ l0Penalty y + halfNormSq y)
  have hh (u : ℝ) : h u = ((max 0 (u ^ 2 / 2 - 1) : ℝ) : EReal) := by
    dsimp [h]; rw [fenchelConjugate_l0Penalty_add_halfNormSq, sq_abs]
  let B : ℝ → ℝ := fun z ↦ if |z| ≤ Real.sqrt 2 then Real.sqrt 2 * |z| else 1 + z ^ 2 / 2
  have hbiconj : fenchelConjugate (innerₗ ℝ) h x = ((B x : ℝ) : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun u ↦ ?_) ?_
    · rw [innerₗ_apply_apply, real_inner_eq_mul, hh u, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hmul : u * x ≤ |x| * |u| :=
        (le_abs_self (u * x)).trans_eq (by rw [abs_mul, mul_comm])
      dsimp [B]; split_ifs with hx
      · by_cases hu : |u| ≤ Real.sqrt 2
        · nlinarith [le_max_left 0 (u ^ 2 / 2 - 1), abs_nonneg x]
        · push Not at hu
          have hprod : 0 ≤ (|u| - Real.sqrt 2) * ((|u| + Real.sqrt 2) / 2 - |x|) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith [le_max_right 0 (u ^ 2 / 2 - 1), sq_abs u, sq_sqrt_two]
      · nlinarith [le_max_right 0 (u ^ 2 / 2 - 1), sq_nonneg (u - x)]
    · dsimp [B]; split_ifs with hx
      · let u : ℝ := if 0 ≤ x then Real.sqrt 2 else -Real.sqrt 2
        have hu2 : u ^ 2 = 2 := by dsimp [u]; split_ifs <;> linear_combination sq_sqrt_two
        have hux : u * x = Real.sqrt 2 * |x| := by
          dsimp [u]; split_ifs with h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_neg (not_le.mp h0)]; ring
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h u x
        rw [innerₗ_apply_apply, real_inner_eq_mul, hh u, hu2, hux] at hsub; simpa using hsub
      · have hx2 : 2 < x ^ 2 := not_le.mp (mt abs_le_sqrt_two_iff.mpr hx)
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h x x
        rw [innerₗ_apply_apply, real_inner_eq_mul, hh x, max_eq_right (by linarith),
          ← EReal.coe_sub] at hsub
        convert hsub using 2; ring
  rw [weaklyConvexEnv_apply, show fenchelConjugate (innerₗ ℝ) h x = ((B x : ℝ) : EReal) from
    hbiconj, VariationalAnalysis.halfNormSq_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_sub]
  congr 1; dsimp [B]; split_ifs <;> ring

/-- Representation $\widetilde{\|\cdot\|}_0(x) = \sqrt{2}\,\varphi_{\sqrt{2}}^{\mathrm{MC}}(x)$. -/
theorem weaklyConvexEnv_l0Penalty_eq (x : ℝ) :
    weaklyConvexEnv l0Penalty x = ((Real.sqrt 2 : ℝ) : EReal) * mcPenalty (Real.sqrt 2) x := by
  rw [weaklyConvexEnv_l0Penalty_piecewise, mcPenalty_apply, mcPenaltyReal_apply, ← EReal.coe_mul]
  congr 1; split_ifs with hx
  · field_simp [sqrt_two_pos.ne']
  · linear_combination -2⁻¹ * sq_sqrt_two

/-- Membership $\widetilde{\|\cdot\|}_0 + \frac{1}{2}|\cdot|^2 \in \Gamma_0(\mathbb{R})$. -/
theorem inGamma0_weaklyConvexEnv_l0Penalty_add_halfNormSq :
    InGamma0 (fun x : ℝ ↦ weaklyConvexEnv l0Penalty x + halfNormSq x) := by
  exact inGamma0_weaklyConvexEnv_add_halfNormSq
    isProperPotential_fenchelConjugate_l0Penalty_add_halfNormSq

/-! ### 3. Proximity operator of $\widetilde{\|\cdot\|}_0$, unique maximal monotone extension,
and selection non-surjectivity -/

private lemma closure_convexHull_zero_pair (x : ℝ) :
    closure (convexHull ℝ ({0, x} : Set ℝ)) = Set.uIcc 0 x := by
  rw [convexHull_pair, segment_eq_uIcc, isClosed_uIcc.closure_eq]

/-- Closed-form proximity operator of $\widetilde{\|\cdot\|}_0$ in terms of `Set.uIcc 0 x`. -/
theorem proxSet_weaklyConvexEnv_l0Penalty_uIcc (x : ℝ) :
    proxSet (weaklyConvexEnv l0Penalty) x =
      if |x| < Real.sqrt 2 then {0} else if |x| = Real.sqrt 2 then Set.uIcc 0 x else {x} := by
  let w : ℝ → ℝ := fun y ↦ if |y| ≤ Real.sqrt 2 then Real.sqrt 2 * |y| - y ^ 2 / 2 else 1
  let q : ℝ → ℝ := fun y ↦
    if |y| ≤ Real.sqrt 2 then Real.sqrt 2 * |y| - x * y else 1 + y ^ 2 / 2 - x * y
  have hobj (y : ℝ) : w y + 2⁻¹ * (x - y) ^ 2 = x ^ 2 / 2 + q y := by
    dsimp [w, q]; split_ifs <;> ring
  ext p; rw [mem_proxSet_iff]
  have hmem : (∀ y : ℝ, weaklyConvexEnv l0Penalty p + ((2⁻¹ * ‖x - p‖ ^ 2 : ℝ) : EReal) ≤
      weaklyConvexEnv l0Penalty y + ((2⁻¹ * ‖x - y‖ ^ 2 : ℝ) : EReal)) ↔ ∀ y : ℝ, q p ≤ q y :=
    forall_congr' fun y ↦ by
      rw [weaklyConvexEnv_l0Penalty_piecewise, weaklyConvexEnv_l0Penalty_piecewise,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      change w p + 2⁻¹ * (x - p) ^ 2 ≤ w y + 2⁻¹ * (x - y) ^ 2 ↔ q p ≤ q y
      rw [hobj p, hobj y]; exact add_le_add_iff_left (x ^ 2 / 2)
  rw [hmem]
  have hq_nonneg (hx : |x| ≤ Real.sqrt 2) (y : ℝ) : 0 ≤ q y := by
    dsimp [q]; split_ifs with hy_le
    · nlinarith [(le_abs_self (x * y)).trans_eq (abs_mul x y), abs_nonneg y]
    · nlinarith [abs_le_sqrt_two_iff.mp hx, sq_nonneg (y - x)]
  split_ifs with hlt heq
  · rw [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ by_contra fun hp0 ↦ ?_,
      fun hp y ↦ by rw [hp]; simpa [q] using hq_nonneg hlt.le y⟩
    have hp_zero : q p ≤ 0 := (hp 0).trans_eq (by simp [q])
    dsimp [q] at hp_zero; split_ifs at hp_zero with hp_le
    · nlinarith [(le_abs_self (x * p)).trans_eq (abs_mul x p), abs_pos.mpr hp0]
    · nlinarith [abs_lt_sqrt_two_iff.mp hlt, sq_nonneg (p - x)]
  · have hx2 : x ^ 2 = 2 := abs_eq_sqrt_two_iff.mp heq
    have hq_iff : (∀ y, q p ≤ q y) ↔ |p| ≤ Real.sqrt 2 ∧ Real.sqrt 2 * |p| = x * p := by
      refine ⟨fun hp ↦ ?_, fun ⟨hp_le, hp_eq⟩ y ↦ ?_⟩
      · have hp0 : q p ≤ 0 := (hp 0).trans_eq (by simp [q])
        have hp_le : |p| ≤ Real.sqrt 2 := by_contra fun hgt ↦ by
          dsimp [q] at hp0; rw [ite_eq_right_iff.mpr fun h ↦ (hgt h).elim] at hp0
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h : p = x ↦ hgt (h ▸ heq.le)))]
        dsimp [q] at hp0; rw [ite_eq_left_iff.mpr fun h ↦ (h hp_le).elim] at hp0
        have hxp : x * p ≤ Real.sqrt 2 * |p| := heq ▸ (le_abs_self (x * p)).trans_eq (abs_mul x p)
        exact ⟨hp_le, by linarith⟩
      · have hqp : q p = 0 := by
          dsimp [q]; rw [ite_eq_left_iff.mpr fun h ↦ (h hp_le).elim, hp_eq, sub_self]
        rw [hqp]; exact hq_nonneg heq.le y
    rw [hq_iff]; rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
    · rw [Set.uIcc_of_le (Real.sqrt_nonneg 2), Set.mem_Icc]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [sqrt_two_pos, abs_nonneg p], (le_abs_self p).trans h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨abs_le.mpr ⟨by linarith [Real.sqrt_nonneg 2], h2⟩,
          by rw [abs_of_nonneg h1]⟩⟩
    · rw [Set.uIcc_of_ge (neg_nonpos.mpr (Real.sqrt_nonneg 2)), Set.mem_Icc]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(abs_le.mp h1).1, by nlinarith [sqrt_two_pos, abs_nonneg p]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨abs_le.mpr ⟨h1, by linarith [Real.sqrt_nonneg 2]⟩,
          by rw [abs_of_nonpos h2]; ring⟩⟩
  · have hgt : Real.sqrt 2 < |x| := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hqx : q x = 1 - x ^ 2 / 2 := by
      dsimp [q]; rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]; ring
    have hqx_lt {y : ℝ} (hyx : y ≠ x) : q x < q y := by
      rw [hqx]; dsimp [q]; split_ifs with hy
      · have hprod : 0 < (|x| - Real.sqrt 2) * ((|x| + Real.sqrt 2) / 2 - |y|) :=
          mul_pos (by linarith) (by linarith)
        nlinarith [(le_abs_self (x * y)).trans_eq (abs_mul x y), sq_abs x, sq_sqrt_two]
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hyx)]
    rw [Set.mem_singleton_iff]
    exact ⟨fun hp ↦ by_contra fun hpx ↦ (hqx_lt hpx).not_ge (hp x),
      fun hp y ↦ by rw [hp]; exact if hy : y = x then hy ▸ le_rfl else (hqx_lt hy).le⟩

/-- Closed-form set-valued proximity operator of $\widetilde{\|\cdot\|}_0$ via
$\overline{\mathrm{conv}}\{0, x\}$. -/
theorem proxSet_weaklyConvexEnv_l0Penalty (x : ℝ) :
    proxSet (weaklyConvexEnv l0Penalty) x =
      if |x| < Real.sqrt 2 then {0}
      else if |x| = Real.sqrt 2 then closure (convexHull ℝ ({0, x} : Set ℝ)) else {x} := by
  rw [proxSet_weaklyConvexEnv_l0Penalty_uIcc, closure_convexHull_zero_pair]

/-- Threshold interval $\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}(\sqrt{2}) = [0, \sqrt{2}]$. -/
theorem proxSet_weaklyConvexEnv_l0Penalty_sqrt_two :
    proxSet (weaklyConvexEnv l0Penalty) (Real.sqrt 2) = Set.Icc 0 (Real.sqrt 2) := by
  rw [proxSet_weaklyConvexEnv_l0Penalty_uIcc, abs_of_pos sqrt_two_pos]; simp

/-- Threshold interval $\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}(-\sqrt{2}) = [-\sqrt{2}, 0]$. -/
theorem proxSet_weaklyConvexEnv_l0Penalty_neg_sqrt_two :
    proxSet (weaklyConvexEnv l0Penalty) (-Real.sqrt 2) = Set.Icc (-Real.sqrt 2) 0 := by
  rw [proxSet_weaklyConvexEnv_l0Penalty_uIcc, abs_neg, abs_of_pos sqrt_two_pos]; simp

/-- Pointwise proximal inclusion $\mathbf{Prox}_{\|\cdot\|_0}(x) \subseteq
\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}(x)$ for all $x \in \mathbb{R}$. -/
theorem proxSet_l0Penalty_subset_proxSet_weaklyConvexEnv (x : ℝ) :
    proxSet l0Penalty x ⊆ proxSet (weaklyConvexEnv l0Penalty) x := by
  exact proxSet_subset_proxSet_weaklyConvexEnv isProperPotential_l0Penalty
    isProperPotential_fenchelConjugate_l0Penalty_add_halfNormSq x

/-- Strict proximal inclusion $\mathbf{Prox}_{\|\cdot\|_0}(\sqrt{2}) \subsetneq
\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}(\sqrt{2})$. -/
theorem proxSet_l0Penalty_ssubset_sqrt_two :
    proxSet l0Penalty (Real.sqrt 2) ⊂ proxSet (weaklyConvexEnv l0Penalty) (Real.sqrt 2) := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨proxSet_l0Penalty_subset_proxSet_weaklyConvexEnv (Real.sqrt 2), fun heq ↦ ?_⟩
  have hmem : (1 : ℝ) ∈ proxSet (weaklyConvexEnv l0Penalty) (Real.sqrt 2) := by
    rw [proxSet_weaklyConvexEnv_l0Penalty_uIcc, abs_of_pos sqrt_two_pos]
    simp only [lt_irrefl, ↓reduceIte, Set.uIcc_of_le (Real.sqrt_nonneg 2), Set.mem_Icc]
    exact ⟨zero_le_one, one_lt_sqrt_two.le⟩
  rw [← heq, proxSet_l0Penalty, abs_of_pos sqrt_two_pos] at hmem
  simp only [lt_irrefl, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.elim (by norm_num) one_lt_sqrt_two.ne

/-- Equality of proximity sets $\mathbf{Prox}_{\|\cdot\|_0}(0) =
\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}(0) = \{0\}$ at the origin. -/
theorem proxSet_l0Penalty_zero_eq_proxSet_weaklyConvexEnv :
    proxSet l0Penalty 0 = proxSet (weaklyConvexEnv l0Penalty) 0 := by
  rw [proxSet_l0Penalty, proxSet_weaklyConvexEnv_l0Penalty]; simp

/-- Hard shrinkage $\mathrm{hard}_{\sqrt{2}}$ is a selection of
$\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}$. -/
theorem isSelection_hardShrinkage_weaklyConvexEnv :
    IsSelection (hardShrinkage (Real.sqrt 2)) (proxSet (weaklyConvexEnv l0Penalty)) := by
  exact isSelection_hardShrinkage_l0Penalty.proxSet_weaklyConvexEnv isProperPotential_l0Penalty

/-- Maximal monotonicity of $\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}$. -/
theorem isMaximalMonotone_proxSet_weaklyConvexEnv_l0Penalty :
    IsMaximalMonotone (proxSet (weaklyConvexEnv l0Penalty)) := by
  exact (isMaximalCyclicallyMonotone_proxSet_weaklyConvexEnv
    isProperPotential_fenchelConjugate_l0Penalty_add_halfNormSq).isMaximalMonotone

/-- **Unique maximally monotone extension of $\mathrm{hard}_{\sqrt{2}}$**:
$\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}$ is maximally monotone, admits $\mathrm{hard}_{\sqrt{2}}$
as a selection, and coincides with every maximally monotone operator $A : \mathbb{R} \to
\mathcal{P}(\mathbb{R})$ of which $\mathrm{hard}_{\sqrt{2}}$ is a selection. -/
theorem unique_isMaximalMonotone_extension_hardShrinkage :
    IsMaximalMonotone (proxSet (weaklyConvexEnv l0Penalty)) ∧
      IsSelection (hardShrinkage (Real.sqrt 2)) (proxSet (weaklyConvexEnv l0Penalty)) ∧
      ∀ A : ℝ → Set ℝ, IsMaximalMonotone A →
        IsSelection (hardShrinkage (Real.sqrt 2)) A →
        A = proxSet (weaklyConvexEnv l0Penalty) := by
  refine ⟨isMaximalMonotone_proxSet_weaklyConvexEnv_l0Penalty,
    isSelection_hardShrinkage_weaklyConvexEnv, fun A hA hsel ↦ ?_⟩
  let s : ℝ := Real.sqrt 2; have hs_pos : 0 < s := sqrt_two_pos
  have hray {B : ℝ → Set ℝ} (hm : IsSetMonotone B) (h0 : (0 : ℝ) ∈ B 0)
      (hid : ∀ z, s < z → z ∈ B z) :
      (∀ y ∈ B s, y ∈ Set.Icc 0 s) ∧ ∀ x, s < x → ∀ y ∈ B x, y = x := by
    refine ⟨fun y hy ↦ ⟨by nlinarith [mono_mul_nonneg hm hy h0], by_contra fun hgt ↦ ?_⟩,
      fun x hx y hy ↦ by_contra fun hyx ↦ ?_⟩
    · push Not at hgt; let z : ℝ := (s + y) / 2
      have hmz := mono_mul_nonneg hm hy (hid z (by dsimp [z]; linarith))
      nlinarith [show s - z < 0 by dsimp [z]; linarith, show 0 < y - z by dsimp [z]; linarith]
    · rcases lt_or_gt_of_ne hyx with hy_lt | hy_gt
      · let z : ℝ := max ((s + x) / 2) ((y + x) / 2)
        have hsz : s < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hyz : y < z := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hzx : z < x := max_lt (by linarith) (by linarith)
        nlinarith [mono_mul_nonneg hm hy (hid z hsz)]
      · let z : ℝ := (x + y) / 2
        have hmz := mono_mul_nonneg hm hy (hid z (by dsimp [z]; linarith))
        nlinarith [show x - z < 0 by dsimp [z]; linarith, show 0 < y - z by dsimp [z]; linarith]
  have hmono : IsSetMonotone A := hA.isSetMonotone
  have h0_mem {z : ℝ} (hz : |z| ≤ s) : (0 : ℝ) ∈ A z := by
    have h := hsel.mem z; rwa [hardShrinkage_of_abs_le hz] at h
  have hid_mem {z : ℝ} (hz : s < |z|) : z ∈ A z := by
    have h := hsel.mem z; rwa [hardShrinkage_of_lt_abs hz] at h
  let A_neg : ℝ → Set ℝ := fun z ↦ {w | -w ∈ A (-z)}
  have hmono_neg : IsSetMonotone A_neg := MonotoneOperator.isSetMonotone_iff.mpr fun x z y w hy hw ↦
    by rw [real_inner_eq_mul]; nlinarith [mono_mul_nonneg hmono hy hw]
  have hpos_ray :=
    hray hmono (h0_mem (by simp [hs_pos.le])) fun z hz ↦ hid_mem (lt_abs.mpr (.inl hz))
  have hneg_ray := hray hmono_neg (by simpa [A_neg] using h0_mem (by simp [hs_pos.le]))
    fun z hz ↦ by simpa [A_neg] using hid_mem (z := -z) (lt_abs.mpr (.inr (by linarith)))
  have hsub (x : ℝ) : A x ⊆ proxSet (weaklyConvexEnv l0Penalty) x := by
    intro y hy; rw [proxSet_weaklyConvexEnv_l0Penalty_uIcc]
    change y ∈ if |x| < s then {0} else if |x| = s then Set.uIcc 0 x else {x}
    split_ifs with hlt heq
    · obtain ⟨hx_lo, hx_hi⟩ := abs_lt.mp hlt
      let z₁ : ℝ := (x + s) / 2; let z₂ : ℝ := (x - s) / 2
      have hm₁ := mono_mul_nonneg hmono hy
        (h0_mem (z := z₁) (abs_le.mpr ⟨by dsimp [z₁]; linarith, by dsimp [z₁]; linarith⟩))
      have hm₂ := mono_mul_nonneg hmono hy
        (h0_mem (z := z₂) (abs_le.mpr ⟨by dsimp [z₂]; linarith, by dsimp [z₂]; linarith⟩))
      rw [Set.mem_singleton_iff]
      nlinarith [show x - z₁ < 0 by dsimp [z₁]; linarith, show 0 < x - z₂ by dsimp [z₂]; linarith]
    · rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
      · rw [Set.uIcc_of_le hs_pos.le]; exact hpos_ray.1 y hy
      · rw [Set.uIcc_of_ge (neg_nonpos.mpr hs_pos.le), Set.mem_Icc]
        have hn := hneg_ray.1 (-y) (by simpa [A_neg] using hy)
        exact ⟨by linarith [hn.2], by linarith [hn.1]⟩
    · have hgt : s < |x| := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [Set.mem_singleton_iff]; rcases lt_abs.mp hgt with hx_gt | hx_lt
      · exact hpos_ray.2 x hx_gt y hy
      · have hn := hneg_ray.2 (-x) hx_lt (-y) (by simpa [A_neg] using hy); linarith
  have hmono_env := isMaximalMonotone_proxSet_weaklyConvexEnv_l0Penalty.isSetMonotone
  ext x u
  exact ⟨fun hu ↦ hsub x hu,
    fun hu ↦ hA.mem_of_monotone fun y _ hv ↦ MonotoneOperator.isSetMonotone_iff.mp hmono_env hu
      (hsub y hv)⟩

/-- Every selection $U : \mathbb{R} \to \mathbb{R}$ of $\mathbf{Prox}_{\widetilde{\|\cdot\|}_0}$
is non-surjective onto $\mathbb{R}$. -/
theorem range_ne_univ_of_isSelection_proxSet_weaklyConvexEnv_l0Penalty {U : ℝ → ℝ}
    (hU : IsSelection U (proxSet (weaklyConvexEnv l0Penalty))) :
    Set.range U ≠ Set.univ := by
  have honly {x : ℝ} (hpos : 0 < U x) (hlt : U x < Real.sqrt 2) : x = Real.sqrt 2 := by
    have hmem := hU.mem x; rw [proxSet_weaklyConvexEnv_l0Penalty_uIcc] at hmem
    split_ifs at hmem with hx_lt hx_eq
    · rw [Set.mem_singleton_iff] at hmem; linarith
    · rcases eq_or_eq_neg_of_abs_eq hx_eq with rfl | rfl
      · rfl
      · rw [Set.uIcc_of_ge (neg_nonpos.mpr (Real.sqrt_nonneg 2)), Set.mem_Icc] at hmem
        linarith [hmem.2]
    · rw [Set.mem_singleton_iff] at hmem
      have hgt : Real.sqrt 2 < |x| := lt_of_le_of_ne (not_lt.mp hx_lt) (Ne.symm hx_eq)
      rw [← hmem, abs_of_pos hpos] at hgt; linarith
  intro hrange
  obtain ⟨x₁, hx₁⟩ : (1 / 3 : ℝ) ∈ Set.range U := hrange ▸ Set.mem_univ _
  obtain ⟨x₂, hx₂⟩ : (2 / 3 : ℝ) ∈ Set.range U := hrange ▸ Set.mem_univ _
  have hs₁ : x₁ = Real.sqrt 2 := honly (by linarith) (by linarith [one_lt_sqrt_two])
  have hs₂ : x₂ = Real.sqrt 2 := honly (by linarith) (by linarith [one_lt_sqrt_two])
  rw [hs₁] at hx₁; rw [hs₂] at hx₂; linarith

/-! ### 4. Firm shrinkage operator and proximal conversion of $\widetilde{\|\cdot\|}_0$ -/

/-- Firm shrinkage operator $\mathrm{firm}_{\lambda_1, \lambda_2}(x)$ on $\mathbb{R}$. -/
noncomputable def firmShrinkage (lam1 lam2 x : ℝ) : ℝ :=
  if |x| ≤ lam1 then 0
  else if |x| ≤ lam2 then Real.sign x * (lam2 * (|x| - lam1) / (lam2 - lam1)) else x

theorem firmShrinkage_def (lam1 lam2 : ℝ) :
    firmShrinkage lam1 lam2 = fun x : ℝ ↦
      if |x| ≤ lam1 then 0
      else if |x| ≤ lam2 then Real.sign x * (lam2 * (|x| - lam1) / (lam2 - lam1)) else x := by rfl

@[simp, grind =] theorem firmShrinkage_apply (lam1 lam2 x : ℝ) :
    firmShrinkage lam1 lam2 x =
      if |x| ≤ lam1 then 0
      else if |x| ≤ lam2 then Real.sign x * (lam2 * (|x| - lam1) / (lam2 - lam1)) else x := by rfl

private lemma inGamma0_mul_mcPenalty_add_div_halfNormSq {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) :
    InGamma0 (fun x : ℝ ↦
      (lam1 : EReal) * mcPenalty lam2 x + ((lam1 / lam2 : ℝ) : EReal) * halfNormSq x) := by
  convert (inGamma0_mcPenalty_add_inv_halfNormSq hlam2).smul_pos hlam1 using 1; ext x
  simp only [mcPenalty_apply, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul,
    ← EReal.coe_add]; congr 1; ring

/-- Single-valuedness of $\mathbf{Prox}_{\lambda_1 \varphi_{\lambda_2}^{\mathrm{MC}}}$ for
$0 < \lambda_1 < \lambda_2$. -/
theorem isSingleValuedProx_mul_mcPenalty {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlt : lam1 < lam2) :
    IsSingleValuedProx (fun x : ℝ ↦ (lam1 : EReal) * mcPenalty lam2 x) := by
  exact isSingleValuedProx_of_inGamma0_add ((div_lt_one (hlam1.trans hlt)).mpr hlt)
    (inGamma0_mul_mcPenalty_add_div_halfNormSq hlam1 (hlam1.trans hlt))

/-- **Proximal representation of firm shrinkage**: for $0 < \lambda_1 < \lambda_2$,
$\mathrm{s\text{-}Prox}_{\lambda_1 \varphi_{\lambda_2}^{\mathrm{MC}}} =
\mathrm{firm}_{\lambda_1, \lambda_2}$. -/
theorem sProx_mul_mcPenalty_eq_firmShrinkage {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlt : lam1 < lam2) :
    sProx (fun x : ℝ ↦ (lam1 : EReal) * mcPenalty lam2 x) = firmShrinkage lam1 lam2 := by
  have hlam2 : 0 < lam2 := hlam1.trans hlt; have hdiff : 0 < lam2 - lam1 := sub_pos.mpr hlt
  have hsv := isSingleValuedProx_mul_mcPenalty hlam1 hlt
  let G : ℝ → ℝ := fun y ↦ lam1 * mcPenaltyReal lam2 y + y ^ 2 / 2
  have hG_decomp (y : ℝ) : G y = lam1 * |y| + ((lam2 - lam1) / (2 * lam2)) * y ^ 2 +
      (lam1 / (2 * lam2)) * (max (|y| - lam2) 0) ^ 2 := by
    dsimp [G]; rw [mcPenaltyReal_apply]; split_ifs with hy
    · rw [max_eq_right (by linarith)]; field_simp [hlam2.ne']; ring
    · push Not at hy; rw [max_eq_left (by linarith)]
      have hsq : |y| ^ 2 = y ^ 2 := sq_abs y; field_simp [hlam2.ne']; nlinarith
  ext x; refine Eq.symm <| hsv.eq_sProx_iff_mem_proxSet.mpr (mem_proxSet_iff.mpr fun y ↦ ?_)
  set p : ℝ := firmShrinkage lam1 lam2 x
  rw [mcPenalty_apply, mcPenalty_apply, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  suffices hsub : 0 ≤ G y - G p - x * (y - p) by dsimp [G] at hsub; nlinarith
  dsimp [p]; rw [firmShrinkage_apply]; split_ifs with hx1 hx2
  · rw [hG_decomp y, show G 0 = 0 by simp [G, mcPenaltyReal_apply, hlam2.le]]
    have hmul : x * y ≤ lam1 * |y| := by
      nlinarith [(le_abs_self (x * y)).trans_eq (abs_mul x y), abs_nonneg y]
    have hq1 : 0 ≤ ((lam2 - lam1) / (2 * lam2)) * y ^ 2 := by positivity
    have hq2 : 0 ≤ (lam1 / (2 * lam2)) * (max (|y| - lam2) 0) ^ 2 := by positivity
    linarith
  · push Not at hx1
    set q : ℝ := Real.sign x * (lam2 * (|x| - lam1) / (lam2 - lam1))
    have hx_ne : x ≠ 0 := fun h ↦ by rw [h, abs_zero] at hx1; linarith
    have hsign_sq : (Real.sign x) ^ 2 = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero x hx_ne with hs | hs <;> simp [hs]
    have hsign_abs : |Real.sign x| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero x hx_ne with hs | hs <;> simp [hs]
    have hq_abs : |q| = lam2 * (|x| - lam1) / (lam2 - lam1) := by
      dsimp [q]; rw [abs_mul, hsign_abs, one_mul, abs_of_pos (by positivity)]
    have hq_le : |q| ≤ lam2 := by rw [hq_abs, div_le_iff₀ hdiff]; nlinarith
    have hsign_q : Real.sign x * q = |q| := by
      dsimp [q]; rw [← mul_assoc, ← sq, hsign_sq, one_mul, hq_abs]
    have hsign_y : Real.sign x * y ≤ |y| :=
      (le_abs_self (Real.sign x * y)).trans_eq (by rw [abs_mul, hsign_abs, one_mul])
    have hx_sub : x - lam1 * Real.sign x = ((lam2 - lam1) / lam2) * q := by
      calc x - lam1 * Real.sign x = Real.sign x * |x| - lam1 * Real.sign x := by rw [sign_mul_abs]
        _ = ((lam2 - lam1) / lam2) * q := by dsimp [q]; field_simp [hdiff.ne', hlam2.ne']
    rw [hG_decomp y, hG_decomp q, max_eq_right (sub_nonpos.mpr hq_le)]
    have hm_nonneg : 0 ≤ (lam1 / (2 * lam2)) * (max (|y| - lam2) 0) ^ 2 := by positivity
    have hrem : lam1 * Real.sign x * (y - q) + ((lam2 - lam1) / (2 * lam2)) * (y ^ 2 - q ^ 2) -
        x * (y - q) = ((lam2 - lam1) / (2 * lam2)) * (y - q) ^ 2 := by
      linear_combination -(y - q) * hx_sub
    have hsq_pos : 0 ≤ ((lam2 - lam1) / (2 * lam2)) * (y - q) ^ 2 := by positivity
    nlinarith
  · push Not at hx2
    have hmc_x : mcPenaltyReal lam2 x = lam2 / 2 :=
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx2 h).elim
    have hdiff_G : G y - G x - x * (y - x) =
        lam1 * (mcPenaltyReal lam2 y - lam2 / 2) + (y - x) ^ 2 / 2 := by dsimp [G]; rw [hmc_x]; ring
    rw [hdiff_G, mcPenaltyReal_apply]; split_ifs with hy
    · have hmc_diff : |y| - y ^ 2 / (2 * lam2) - lam2 / 2 = -(lam2 - |y|) ^ 2 / (2 * lam2) := by
        have hsq : |y| ^ 2 = y ^ 2 := sq_abs y; field_simp [hlam2.ne']; nlinarith
      rw [hmc_diff]
      have hxy_sq : (lam2 - |y|) ^ 2 ≤ (y - x) ^ 2 :=
        (pow_le_pow_left₀ (sub_nonneg.mpr hy) (by linarith : lam2 - |y| ≤ |x| - |y|) 2).trans
          (by nlinarith [(le_abs_self (x * y)).trans_eq (abs_mul x y), sq_abs x, sq_abs y])
      have hcoef : 0 ≤ (1 / 2 - lam1 / (2 * lam2)) * (lam2 - |y|) ^ 2 :=
        mul_nonneg (by field_simp [hlam2.ne']; linarith) (sq_nonneg _)
      linarith [show lam1 * (-(lam2 - |y|) ^ 2 / (2 * lam2)) + (lam2 - |y|) ^ 2 / 2 =
        (1 / 2 - lam1 / (2 * lam2)) * (lam2 - |y|) ^ 2 by ring]
    · simp only [sub_self, mul_zero, zero_add]; positivity

/-- $(\lambda_2 / (\lambda_2 - \lambda_1))$-Lipschitz continuity of $\mathrm{firm}_{\lambda_1,
\lambda_2}$ for $0 < \lambda_1 < \lambda_2$. -/
theorem lipschitzWith_firmShrinkage {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlt : lam1 < lam2) :
    LipschitzWith ⟨lam2 / (lam2 - lam1), div_nonneg (hlam1.trans hlt).le (sub_pos.mpr hlt).le⟩
      (firmShrinkage lam1 lam2) := by
  have hlam2 : 0 < lam2 := hlam1.trans hlt
  have hlip := lipschitzWith_sProx_of_inGamma0_add ((div_lt_one hlam2).mpr hlt)
    (inGamma0_mul_mcPenalty_add_div_halfNormSq hlam1 hlam2)
  rw [sProx_mul_mcPenalty_eq_firmShrinkage hlam1 hlt] at hlip
  have hK : (⟨lam2 / (lam2 - lam1), div_nonneg hlam2.le (sub_pos.mpr hlt).le⟩ : ℝ≥0) =
      ⟨(1 - lam1 / lam2)⁻¹, inv_nonneg.mpr (sub_pos.mpr ((div_lt_one hlam2).mpr hlt)).le⟩ := by
    ext; change lam2 / (lam2 - lam1) = (1 - lam1 / lam2)⁻¹
    field_simp [hlam2.ne', (sub_pos.mpr hlt).ne']
  rwa [hK]

/-- Continuity of $\mathrm{firm}_{\lambda_1, \lambda_2}$ for $0 < \lambda_1 < \lambda_2$. -/
theorem continuous_firmShrinkage {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlt : lam1 < lam2) :
    Continuous (firmShrinkage lam1 lam2) := by
  exact (lipschitzWith_firmShrinkage hlam1 hlt).continuous

/-- Monotonicity of $\mathrm{firm}_{\lambda_1, \lambda_2}$ for $0 < \lambda_1 < \lambda_2$. -/
theorem monotone_firmShrinkage {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlt : lam1 < lam2) :
    Monotone (firmShrinkage lam1 lam2) := by
  have hlam2 : 0 < lam2 := hlam1.trans hlt
  let φ : ℝ → EReal := fun x ↦ (lam1 : EReal) * mcPenalty lam2 x
  have hφ_prop : IsProperPotential φ :=
    ((inGamma0_add_coe_mul_halfNormSq_iff (E := ℝ)).mp
      (inGamma0_mul_mcPenalty_add_div_halfNormSq hlam1 hlam2)).1
  have hmono_prox := isSetMonotone_proxSet hφ_prop
  have hsel : IsSelection (firmShrinkage lam1 lam2) (proxSet φ) :=
    sProx_mul_mcPenalty_eq_firmShrinkage hlam1 hlt ▸
      (isSingleValuedProx_mul_mcPenalty hlam1 hlt).isSelection_sProx
  intro x y hxy; rcases eq_or_lt_of_le hxy with rfl | hlt_xy
  · exact le_rfl
  · nlinarith [mono_mul_nonneg hmono_prox (hsel.mem y) (hsel.mem x)]

/-- **Proximal conversion of $\widetilde{\|\cdot\|}_0$ to firm shrinkage** for $\delta > 0$. -/
theorem sProx_weaklyConvexEnv_l0Penalty_div_add_one {δ : ℝ} (hδ : 0 < δ) :
    sProx (fun x ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv l0Penalty x) =
      firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) := by
  have hc : 0 < δ + 1 := by linarith
  have hfun : (fun x ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv l0Penalty x) =
      fun x ↦ ((Real.sqrt 2 / (δ + 1) : ℝ) : EReal) * mcPenalty (Real.sqrt 2) x :=
    funext fun x ↦ by
      rw [weaklyConvexEnv_l0Penalty_eq, mcPenalty_apply, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_mul]; congr 1; ring
  rw [hfun, sProx_mul_mcPenalty_eq_firmShrinkage (div_pos sqrt_two_pos hc)
    (div_lt_self sqrt_two_pos (by linarith))]

/-- Division-form proximal conversion identity for $\widetilde{\|\cdot\|}_0 / (\delta + 1)$. -/
theorem sProx_weaklyConvexEnv_l0Penalty_div {δ : ℝ} (hδ : 0 < δ) :
    sProx (fun x ↦ weaklyConvexEnv l0Penalty x / ((δ + 1 : ℝ) : EReal)) =
      firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) := by
  simpa only [ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1)] using
    sProx_weaklyConvexEnv_l0Penalty_div_add_one hδ

/-- **Double-inversion proximal conversion identity for $\widetilde{\|\cdot\|}_0$**. -/
theorem proxConversion_weaklyConvexEnv_l0Penalty_eq_firmShrinkage {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    opInv (opAdd (opInv (proxSet (weaklyConvexEnv l0Penalty))) (opSmul δ (ofFun id)))
        ((δ + 1) • x) =
      {firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) x} := by
  rw [proxConversion_set_eq inGamma0_weaklyConvexEnv_l0Penalty_add_halfNormSq hδ x,
    sProx_weaklyConvexEnv_l0Penalty_div_add_one hδ]

/-! ### 5. Pointwise $\delta \downarrow 0$ limit and threshold discrepancy -/

/-- Exact value of converted firm shrinkage at $|x| = \sqrt{2}$ for every $\delta > 0$. -/
theorem firmShrinkage_of_abs_eq_sqrt_two {δ x : ℝ} (hδ : 0 < δ) (hx : |x| = Real.sqrt 2) :
    firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) x = x := by
  have hlt : Real.sqrt 2 / (δ + 1) < Real.sqrt 2 := div_lt_self sqrt_two_pos (by linarith)
  rw [firmShrinkage_apply, hx, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hlt h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, mul_div_assoc,
    div_self (sub_ne_zero.mpr hlt.ne'), mul_one, ← hx, sign_mul_abs]

/-- **Global pointwise $\delta \downarrow 0$ limit of converted firm shrinkage**. -/
theorem tendsto_firmShrinkage_ite_lt_sqrt_two (x : ℝ) :
    Tendsto (fun δ : ℝ ↦ firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (if |x| < Real.sqrt 2 then 0 else x)) ∧
      (if |x| < Real.sqrt 2 then 0 else x) ∈ proxSet l0Penalty x := by
  refine ⟨?_, by rw [proxSet_l0Penalty]; split_ifs <;> simp⟩
  split_ifs with hx_lt
  · have hca : ContinuousAt (fun δ : ℝ ↦ Real.sqrt 2 / (δ + 1)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    have hcont : Tendsto (fun δ : ℝ ↦ Real.sqrt 2 / (δ + 1)) (nhds 0) (nhds (Real.sqrt 2)) := by
      simpa using hca.tendsto
    have hev : (fun δ : ℝ ↦ firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) x) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hx_lt))] with δ hδ
      exact ite_eq_left_iff.mpr fun h ↦ (h hδ.le).elim
    exact tendsto_const_nhds.congr' hev.symm
  · have hx_ge : Real.sqrt 2 ≤ |x| := not_lt.mp hx_lt
    have hev : (fun δ : ℝ ↦ firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) x) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ x := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rcases eq_or_lt_of_le hx_ge with heq | hgt
      · exact firmShrinkage_of_abs_eq_sqrt_two hδ heq.symm
      · have hlt1 : Real.sqrt 2 / (δ + 1) < |x| :=
          (div_lt_self sqrt_two_pos (by linarith)).trans hgt
        rw [firmShrinkage_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hlt1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]
    exact tendsto_const_nhds.congr' hev.symm

/-- **Pointwise convergence to $\mathrm{hard}_{\sqrt{2}}(x)$ away from $|x| = \sqrt{2}$**. -/
theorem tendsto_firmShrinkage_hardShrinkage_of_abs_ne {x : ℝ} (hx : |x| ≠ Real.sqrt 2) :
    Tendsto (fun δ : ℝ ↦ firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hardShrinkage (Real.sqrt 2) x)) := by
  have heq : (if |x| < Real.sqrt 2 then 0 else x) = hardShrinkage (Real.sqrt 2) x := by
    rw [hardShrinkage_apply]; by_cases hlt : |x| < Real.sqrt 2
    · simp [hlt, hlt.le]
    · simp [hlt, show ¬ |x| ≤ Real.sqrt 2 from fun h ↦ hx (le_antisymm h (not_lt.mp hlt))]
  simpa only [heq] using (tendsto_firmShrinkage_ite_lt_sqrt_two x).1

private lemma not_tendsto_firmShrinkage_of_abs_eq {x : ℝ} (hx : |x| = Real.sqrt 2) :
    ¬ Tendsto (fun δ : ℝ ↦ firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hardShrinkage (Real.sqrt 2) x)) := by
  intro htend
  have ht1 := (tendsto_firmShrinkage_ite_lt_sqrt_two x).1
  rw [hx, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim] at ht1
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq := tendsto_nhds_unique ht1 htend
  rw [hardShrinkage_of_abs_le hx.le] at heq; rw [heq, abs_zero] at hx
  exact sqrt_two_pos.ne hx

/-- **Threshold discrepancy counterexample at $x = \sqrt{2}$**. -/
theorem not_tendsto_firmShrinkage_hardShrinkage_sqrt_two :
    (∀ δ > 0, firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) (Real.sqrt 2) = Real.sqrt 2) ∧
      hardShrinkage (Real.sqrt 2) (Real.sqrt 2) = 0 ∧
      ¬ Tendsto (fun δ : ℝ ↦ firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) (Real.sqrt 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (hardShrinkage (Real.sqrt 2) (Real.sqrt 2))) :=
  ⟨fun _ hδ ↦ firmShrinkage_of_abs_eq_sqrt_two hδ (abs_of_pos sqrt_two_pos),
    hardShrinkage_of_abs_le (abs_of_pos sqrt_two_pos).le,
    not_tendsto_firmShrinkage_of_abs_eq (abs_of_pos sqrt_two_pos)⟩

/-- Symmetric threshold discrepancy at $x = -\sqrt{2}$. -/
theorem not_tendsto_firmShrinkage_hardShrinkage_neg_sqrt_two :
    ¬ Tendsto (fun δ : ℝ ↦ firmShrinkage (Real.sqrt 2 / (δ + 1)) (Real.sqrt 2) (-Real.sqrt 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hardShrinkage (Real.sqrt 2) (-Real.sqrt 2))) := by
  exact not_tendsto_firmShrinkage_of_abs_eq (by rw [abs_neg, abs_of_pos sqrt_two_pos])

end Papers.arxiv_2409_05316
