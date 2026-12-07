module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10793.SFBSRate
public import Papers.arxiv_2406_10793.SPEGRate

import PaperLib.Optimization.MonotoneOperator.SmoothMonotone
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sharper `o(1 / k^2)` Convergence Rate and Weak Convergence (`arxiv-2406.10793`)

Formalizes Section 4 (`lem:error`, `thm:fastsfbsm`, `lem:maximallycomonotone`,
`lem:comonotoneconverge`, `thm:weakconvergence`, `coro:fastpseg+`) of Ya-xiang Yuan and Yi Zhang,
*Symplectic Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem*
(`arXiv:2406.10793`), proving `o(1 / k^2)` last-iterate residual and step-length rates plus weak
iterate convergence under standard Lean axioms.

## Main declarations

- Error estimation (`lem:error`, `Manuscript.tex:576-610`) and source-errata counterexamples:
  `sfbsStep_norm_f_sub_fHalf_sq_le`, `sfbsStep_lem_error_literal_counterexample`,
  `sfbsStep_resolvent_inv_s_counterexample`.
- Maximal comonotonicity and demiclosedness (`lem:maximallycomonotone`, `lem:comonotoneconverge`,
  `Manuscript.tex:715-752`): `isMaximalComonotone_opSmul_half_inv_L`,
  `IsMaximalComonotone.mem_of_tendsto_toWeakSpace_of_tendsto`.
- Sharper `o(1 / k^2)` rate and weak convergence of `s`-step SFBS (`thm:fastsfbsm`,
  `thm:weakconvergence`, `Manuscript.tex:613-763`): `sfbsStep_fast_rate`,
  `sfbsStep_weak_convergence`.
- Sharper `o(1 / k^2)` rate, `o(1 / k)` gap rate, and weak convergence of `s`-step SPEG+
  (`coro:fastpseg+`, `Manuscript.tex:766-804`): `spegStep_norm_f_sub_fHalf_le`,
  `spegStep_fast_rate_and_weak_convergence`.
- Joint intended-domain non-vacuity witnesses: `exists_nontrivial_sfbsStep_sharper_witness`,
  `exists_nontrivial_spegStep_sharper_witness`.

## Formalization Notes

- `Manuscript.tex:581` writes `J_{(1/s)G}` while `L582` scales by `s⁻¹`; `sfbsStepZ` uses
  `resolvent G s` (`J_{s G}`), and `sfbsStep_resolvent_inv_s_counterexample` shows `G`-membership
  fails under `resolvent G (1 / s)`.
- `Manuscript.tex:586` omits the factor `k / (k + r)` on `F(z_k) + \tilde{G}_k`; both the repaired
  bound (`sfbsStep_norm_f_sub_fHalf_sq_le`) and a counterexample to the literal inequality
  (`sfbsStep_lem_error_literal_counterexample`) are proved below.
- `Manuscript.tex:733` (`lem:comonotoneconverge`) writes `z ∈ T(x)` instead of
  `u_star ∈ T z_star`, repaired to match the proof at `Manuscript.tex:745`.
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Metric MonotoneOperator Optimization Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ## Error Estimation (`lem:error`) and Source-Errata Counterexamples -/

section ErrorEstimation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma pos_of_lt_one_div {s L : ℝ} (hs : 0 < s) (hsL : s < 1 / L) : 0 < L := by
  by_contra! hle
  linarith [div_nonpos_of_nonneg_of_nonpos zero_le_one hle]

private lemma mul_lt_one_of_lt_one_div {s L : ℝ} (hs : 0 < s) (hsL : s < 1 / L) : L * s < 1 := by
  have hL := pos_of_lt_one_div hs hsL
  rwa [← mul_one_div_cancel hL.ne', mul_lt_mul_iff_right₀ hL]

/-- Weighted norm-square absorption (Eq. (35) `eq:errorestimation` at `C₁ = α⁻¹`): if `0 < α < 1`
and `‖y‖ ^ 2 ≤ α ^ 2 * ‖y - x‖ ^ 2`, then `‖y‖ ^ 2 ≤ (α / (1 - α)) ^ 2 * ‖x‖ ^ 2`. -/
private lemma norm_sq_le_of_norm_sq_le_mul_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x y : H}
    (h : ‖y‖ ^ 2 ≤ α ^ 2 * ‖y - x‖ ^ 2) :
    ‖y‖ ^ 2 ≤ (α / (1 - α)) ^ 2 * ‖x‖ ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hC₁ : 1 < α⁻¹ := (lt_inv_comm₀ zero_lt_one hα0).mpr (by simpa using hα1)
  have hw := norm_add_sq_le_weighted hC₁ (-x) y
  rw [show -x + y = y - x by abel, norm_neg] at hw
  have hle := h.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg α))
  have hcoef1 : α ^ 2 * α⁻¹ = α := by field_simp [hα0.ne']
  have hcoef2 : α ^ 2 * (α⁻¹ / (α⁻¹ - 1)) = α ^ 2 / (1 - α) := by
    field_simp [hα0.ne', h1α.ne', (sub_pos.mpr hC₁).ne']
  have hexp : α ^ 2 * ((α⁻¹ / (α⁻¹ - 1)) * ‖x‖ ^ 2 + α⁻¹ * ‖y‖ ^ 2) =
      (α ^ 2 / (1 - α)) * ‖x‖ ^ 2 + α * ‖y‖ ^ 2 := by
    linear_combination ‖x‖ ^ 2 * hcoef2 + ‖y‖ ^ 2 * hcoef1
  rw [hexp] at hle
  have hsub : (1 - α) * ‖y‖ ^ 2 ≤ (α ^ 2 / (1 - α)) * ‖x‖ ^ 2 := by linarith
  calc ‖y‖ ^ 2 ≤ ((α ^ 2 / (1 - α)) * ‖x‖ ^ 2) / (1 - α) := (le_div_iff₀' h1α).mpr hsub
    _ = (α / (1 - α)) ^ 2 * ‖x‖ ^ 2 := by field_simp [h1α.ne']

private lemma sfbsStep_norm_f_sub_fHalf_sq_le_explicit {F : H → H} (G : H → Set H) {L s : ℝ}
    (hs : 0 < s) (hsL : s < 1 / L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) - F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ^ 2 ≤
      (L * s / (1 - L * s)) ^ 2 *
        ‖(F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
          ((k : ℝ) / ((k : ℝ) + r)) •
            (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k)‖ ^ 2 := by
  have hL := pos_of_lt_one_div hs hsL
  let y := F (sfbsStepZ F G s ρ r D z₀ (k + 1)) - F (sfbsStepZHalf F G s ρ r D z₀ k)
  let x := (F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
    ((k : ℝ) / ((k : ℝ) + r)) •
      (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k)
  have hdiff : sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZHalf F G s ρ r D z₀ k =
      s • (y - x) := by rw [sfbsStep_sub_zHalf_eq hs ρ r D z₀ k]; congr 1; dsimp only [y, x]; abel
  have hlip := hF (sfbsStepZ F G s ρ r D z₀ (k + 1)) (sfbsStepZHalf F G s ρ r D z₀ k)
  rw [hdiff, norm_smul, Real.norm_of_nonneg hs.le, ← mul_assoc] at hlip
  have hsq : ‖y‖ ^ 2 ≤ (L * s) ^ 2 * ‖y - x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg y) hlip 2
  exact norm_sq_le_of_norm_sq_le_mul_sub (mul_pos hL hs) (mul_lt_one_of_lt_one_div hs hsL) hsq

/-- Repaired midpoint error estimation (`lem:error`, `Manuscript.tex:576-610`), retaining the
extrapolation factor `k / (k + r)` on `F(z_k) + \tilde{G}_k`. -/
theorem sfbsStep_norm_f_sub_fHalf_sq_le {F : H → H} (G : H → Set H) {L s : ℝ}
    (hs : 0 < s) (hsL : s < 1 / L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (ρ r D : ℝ) (z₀ : H) :
    ∃ C > 0, ∀ k : ℕ,
      ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) - F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ^ 2 ≤
        C * ‖(F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
            ((k : ℝ) / ((k : ℝ) + r)) •
              (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k)‖ ^ 2 :=
  ⟨(L * s / (1 - L * s)) ^ 2, sq_pos_of_pos (div_pos (mul_pos (pos_of_lt_one_div hs hsL) hs)
    (sub_pos.mpr (mul_lt_one_of_lt_one_div hs hsL))),
    sfbsStep_norm_f_sub_fHalf_sq_le_explicit G hs hsL hF ρ r D z₀⟩

/-- Counterexample to the literal inequality in `lem:error` (`Manuscript.tex:586`), which omitted
the `k / (k + r)` factor on `F(z_k) + \tilde{G}_k`: on `H = ℝ` with `G = 0`, `1`-Lipschitz
monotone `F`, `s = 1 / 2 < 1 / L`, `r = 2`, `D = 1 / 2`, and `z₀ = 1`, step `k = 1` gives
`‖F(z_2) - F(z_{3/2})‖ ^ 2 = 1 / 36` while
`‖(F(z_2) + \tilde{G}_2) - (F(z_1) + \tilde{G}_1)‖ ^ 2 = 0`. -/
theorem sfbsStep_lem_error_literal_counterexample :
    ∃ (F : ℝ → ℝ) (G : ℝ → Set ℝ) (L s ρ r D z₀ : ℝ),
      0 < L ∧ (∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧
      IsMonotoneOperator F ∧ IsMaximalMonotone G ∧
      IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G) ∧
      (zeroSet (opAdd (ofFun F) G)).Nonempty ∧
      0 < s ∧ s < 1 / L ∧ 1 < r ∧ 0 < D ∧
      ∀ C : ℝ,
        ¬ (∀ k : ℕ,
          ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) - F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ^ 2 ≤
            C * ‖(F (sfbsStepZ F G s ρ r D z₀ (k + 1)) +
                  sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
                (F (sfbsStepZ F G s ρ r D z₀ k) +
                  sfbsStepGTilde F G s ρ r D z₀ k)‖ ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ if x ≤ 1 / 3 then x + 1 / 6 else if x ≤ 1 / 2 then 1 / 2 else x
  let G : ℝ → Set ℝ := ofFun 0
  let L : ℝ := 1; let s : ℝ := 1 / 2; let ρ : ℝ := 0; let r : ℝ := 2
  let D : ℝ := 1 / 2; let z₀ : ℝ := 1
  have hF_lip : ∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    dsimp only [F, L]; rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases abs_cases (x - y) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
      rw [habs] <;> split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hF_mono : IsMonotoneOperator F := fun x y ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [F]
    split_ifs <;> (ring_nf; nlinarith [mul_self_nonneg (x - y)])
  have hG : IsMaximalMonotone G := isMaximalMonotone_zero
  have hop : opAdd (ofFun F) G = ofFun F := by rw [opAdd_ofFun]; ext x y; simp [mem_ofFun_iff]
  have hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G) := by
    dsimp only [ρ]; rwa [neg_zero, isSetCohypomonotone_zero_iff, hop, isSetMonotone_ofFun_iff]
  have hne : (zeroSet (opAdd (ofFun F) G)).Nonempty :=
    ⟨-1 / 6, by
      rw [hop, zeroSet_ofFun, Set.mem_ofPred_eq]; dsimp only [F]; split_ifs <;> linarith⟩
  have hs : 0 < s := by norm_num [s]
  have hres : ∀ y : ℝ, resolvent G s y = y := fun y ↦
    ((hG.eq_resolvent_iff hs).mpr ⟨0, rfl, by simp⟩).symm
  have hzt0 : sfbsStepZTilde F G s ρ r D z₀ 0 = 1 := by
    rw [sfbsStepZTilde_def, sfbsStepZ_zero, sfbsStepU_zero]; norm_num [r, z₀]
  have hzh0 : sfbsStepZHalf F G s ρ r D z₀ 0 = 1 := by rw [sfbsStepZHalf_def, hzt0]; norm_num [r]
  have hz1 : sfbsStepZ F G s ρ r D z₀ 1 = 1 / 2 := by
    rw [sfbsStepZ_succ, hzt0, hzh0, sfbsStepZ_zero, sfbsStepGTilde_zero, hres]
    simp only [smul_eq_mul, Nat.cast_zero]; dsimp only [F, s, ρ, r, z₀]; split_ifs <;> linarith
  have hg1 : sfbsStepGTilde F G s ρ r D z₀ 1 = 0 := by
    rw [sfbsStepGTilde_succ, hzt0, hz1, hzh0, sfbsStepZ_zero, sfbsStepGTilde_zero]
    simp only [smul_eq_mul, Nat.cast_zero]; dsimp only [F, s, ρ, r, z₀]; split_ifs <;> linarith
  have hu1 : sfbsStepU F G s ρ r D z₀ 1 = 7 / 8 := by
    rw [sfbsStepU_succ, sfbsStepU_zero, hz1, hg1]
    simp only [smul_eq_mul]; dsimp only [F, D, r, z₀]; split_ifs <;> linarith
  have hzt1 : sfbsStepZTilde F G s ρ r D z₀ 1 = 3 / 4 := by
    rw [sfbsStepZTilde_def, hz1, hu1]; norm_num [r]
  have hzh1 : sfbsStepZHalf F G s ρ r D z₀ 1 = 2 / 3 := by
    rw [sfbsStepZHalf_def, hzt1, hz1, hg1]
    simp only [smul_eq_mul, Nat.cast_one]; dsimp only [F, s, ρ, r]; split_ifs <;> linarith
  have hz2 : sfbsStepZ F G s ρ r D z₀ 2 = 5 / 12 := by
    rw [sfbsStepZ_succ, hzt1, hzh1, hz1, hg1, hres]
    simp only [smul_eq_mul, Nat.cast_one]; dsimp only [F, s, ρ, r]; split_ifs <;> linarith
  have hg2 : sfbsStepGTilde F G s ρ r D z₀ 2 = 0 := by
    rw [sfbsStepGTilde_succ, hzt1, hz2, hzh1, hz1, hg1]
    simp only [smul_eq_mul, Nat.cast_one]; dsimp only [F, s, ρ, r]; split_ifs <;> linarith
  refine ⟨F, G, L, s, ρ, r, D, z₀, by norm_num [L], hF_lip, hF_mono, hG, hT, hne, hs,
    by norm_num [s, L], by norm_num [r], by norm_num [D], fun C hC ↦ ?_⟩
  have hk1 := hC 1; rw [hz2, hzh1, hg2, hz1, hg1] at hk1
  have hFz2 : F (5 / 12) = 1 / 2 := by dsimp only [F]; split_ifs <;> linarith
  have hFzh1 : F (2 / 3) = 2 / 3 := by dsimp only [F]; split_ifs <;> linarith
  have hFz1 : F (1 / 2) = 1 / 2 := by dsimp only [F]; split_ifs <;> linarith
  rw [hFz2, hFzh1, hFz1] at hk1; norm_num at hk1

/-- Counterexample to the literal resolvent parameter `1 / s` in `Manuscript.tex:581`: on `H = ℝ`
with maximally monotone `G x = {x}` and `s = 1 / 2`, using `resolvent G (1 / s)` violates the
inclusion `s⁻¹ • (y - z) ∈ G z` required by `Manuscript.tex:582`, whereas `resolvent G s`
satisfies it. -/
theorem sfbsStep_resolvent_inv_s_counterexample :
    let G : ℝ → Set ℝ := ofFun id
    let s : ℝ := 1 / 2
    IsMaximalMonotone G ∧ 0 < s ∧
      s⁻¹ • ((1 : ℝ) - resolvent G s 1) ∈ G (resolvent G s 1) ∧
      s⁻¹ • ((1 : ℝ) - resolvent G (1 / s) 1) ∉ G (resolvent G (1 / s) 1) := by
  intro G s
  have hG : IsMaximalMonotone G :=
    isMaximalMonotone_ofFun_of_continuous (fun x y ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _) continuous_id
  have hs : 0 < s := by norm_num [s]
  have hres_inv : resolvent G (1 / s) 1 = 1 / 3 :=
    ((hG.eq_resolvent_iff (by norm_num [s])).mpr ⟨1 / 3, rfl, by norm_num [s]⟩).symm
  refine ⟨hG, hs, hG.sub_resolvent_mem hs 1, ?_⟩
  rw [hres_inv, mem_ofFun_iff]; norm_num [s]

end ErrorEstimation

/-! ## Maximal Comonotonicity and Demiclosedness (`lem:maximallycomonotone`,
`lem:comonotoneconverge`) -/

section MaximalComonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scaling lemma (`lem:maximallycomonotone`, `Manuscript.tex:715-729`): if `F` is `L`-Lipschitz,
`G` is maximally monotone, `F + G` is `ρ`-comonotone, and `ρ > -1 / (2 * L)`, then
`(1 / (2 * L)) • (F + G)` is maximally `(2 * L * ρ)`-comonotone. -/
theorem isMaximalComonotone_opSmul_half_inv_L [CompleteSpace H] {F : H → H}
    {G : H → Set H} {L ρ : ℝ} (hL : 0 < L)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hG : IsMaximalMonotone G)
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G)) (hρ : -(1 / (2 * L)) < ρ) :
    IsMaximalComonotone (2 * L * ρ) (opSmul (1 / (2 * L)) (opAdd (ofFun F) G)) := by
  let γ : ℝ := 1 / (2 * L)
  have hγ : 0 < γ := one_div_pos.mpr (by positivity)
  rw [isMaximalComonotone_iff]
  refine ⟨?_, fun x u hu ↦ ?_⟩
  · rw [isSetCohypomonotone_iff]; intro a b u' v' hu' hv'; rw [neg_neg]
    rcases mem_opSmul_iff.mp hu' with ⟨u₀, hu₀, rfl⟩
    rcases mem_opSmul_iff.mp hv' with ⟨v₀, hv₀, rfl⟩
    have hco := isSetCohypomonotone_iff.mp hT hu₀ hv₀; rw [neg_neg] at hco
    have hmul := mul_le_mul_of_nonneg_left hco hγ.le
    rw [← smul_sub, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
    rwa [show 2 * L * ρ * (γ ^ 2 * ‖u₀ - v₀‖ ^ 2) = γ * (ρ * ‖u₀ - v₀‖ ^ 2) by
      dsimp only [γ]; field_simp [hL.ne']]
  · let w : H := x + u
    let Φ : H → H := fun y ↦ resolvent G γ (w - γ • F y)
    have hΦ_lip : LipschitzWith (1 / 2 : ℝ≥0) Φ := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      have hres := (hG.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul
        (w - γ • F y₁) (w - γ • F y₂)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
      rw [show (w - γ • F y₁) - (w - γ • F y₂) = -(γ • (F y₁ - F y₂)) by rw [smul_sub]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hγ.le] at hres
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖Φ y₁ - Φ y₂‖ ≤ γ * ‖F y₁ - F y₂‖ := hres
        _ ≤ γ * (L * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (hF y₁ y₂) hγ.le
        _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by
          push_cast; dsimp only [γ]; field_simp [hL.ne']
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := ⟨by norm_num, hΦ_lip⟩
    let y : H := hcontr.fixedPoint Φ
    obtain ⟨g, hg, hyg⟩ := (hG.eq_resolvent_iff hγ).mp hcontr.fixedPoint_isFixedPt.symm
    let v : H := γ • (F y + g)
    have hv_mem : v ∈ opSmul γ (opAdd (ofFun F) G) y :=
      mem_opSmul_iff.mpr ⟨F y + g, ⟨F y, rfl, g, hg, rfl⟩, rfl⟩
    have hyv_eq : y + v = x + u := by
      dsimp only [v, w] at hyg ⊢; rw [smul_add]
      calc y + (γ • F y + γ • g) = (y + γ • g) + γ • F y := by abel
        _ = (x + u - γ • F y) + γ • F y := by rw [hyg]
        _ = x + u := by abel
    have hxy : x - y = -(u - v) := by
      calc x - y = (x + u) - y - u := by abel
        _ = (y + v) - y - u := by rw [← hyv_eq]
        _ = -(u - v) := by abel
    have hle := hu hv_mem; rw [hxy, inner_neg_right, real_inner_self_eq_norm_sq] at hle
    have h1ρ : 0 < 1 + 2 * L * ρ := by
      have hmul := mul_lt_mul_of_pos_left hρ (by positivity : 0 < 2 * L)
      linarith [show 2 * L * -(1 / (2 * L)) = -1 by field_simp [hL.ne']]
    have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))))
    have hxy_eq : x = y := sub_eq_zero.mp (by rw [hxy, huv, sub_self, neg_zero])
    rwa [huv, hxy_eq]

/-- Weak-strong demiclosedness of maximally `ρ`-comonotone operators (`lem:comonotoneconverge`,
`Manuscript.tex:730-752`, repairing the statement typo `z ∈ T(x)` to `u_star ∈ T z_star`). -/
theorem IsMaximalComonotone.mem_of_tendsto_toWeakSpace_of_tendsto {ρ : ℝ} {T : H → Set H}
    (hT : IsMaximalComonotone ρ T) {z u : ℕ → H} {z_star u_star : H}
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_star)))
    (hu : Tendsto u atTop (𝓝 u_star)) (hmem : ∀ k, u k ∈ T (z k)) :
    u_star ∈ T z_star := by
  refine hT.mem_of_comonotone fun y v hv ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hz.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 C + ‖y‖
  have hbd : ∀ k : ℕ, ‖z k - y‖ ≤ M := fun k ↦ (norm_sub_le (z k) y).trans <|
    (add_le_add_left (hC (z k) (Set.mem_range_self k)) _).trans
      (add_le_add_left (le_max_right 0 C) _)
  have hnorm_u : Tendsto (fun k ↦ ‖u k - u_star‖) atTop (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := u_star))).norm
  have hterm1 : Tendsto (fun k ↦ ⟪u k - u_star, z k - y⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun k ↦ ‖u k - u_star‖ * M)
      (fun k ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hbd k) (norm_nonneg _)))
      (by simpa using hnorm_u.mul_const M)
  have hterm2 : Tendsto (fun k ↦ ⟪u_star - v, z k - y⟫_ℝ)
      atTop (𝓝 ⟪u_star - v, z_star - y⟫_ℝ) := by
    let f : StrongDual ℝ H := innerSL ℝ (u_star - v)
    have hsub := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz) f).sub
      (tendsto_const_nhds (x := ⟪u_star - v, y⟫_ℝ))
    have hlim : f z_star - ⟪u_star - v, y⟫_ℝ = ⟪u_star - v, z_star - y⟫_ℝ := by
      change ⟪u_star - v, z_star⟫_ℝ - ⟪u_star - v, y⟫_ℝ = _; rw [inner_sub_right]
    rw [hlim] at hsub
    exact hsub.congr fun w ↦ by
      change ⟪u_star - v, z w⟫_ℝ - ⟪u_star - v, y⟫_ℝ = ⟪u_star - v, z w - y⟫_ℝ
      rw [inner_sub_right]
  have hrhs : Tendsto (fun k ↦ ⟪u k - v, z k - y⟫_ℝ) atTop (𝓝 ⟪u_star - v, z_star - y⟫_ℝ) := by
    have hadd := hterm1.add hterm2; rw [zero_add] at hadd
    exact hadd.congr fun k ↦ by rw [← inner_add_left, sub_add_sub_cancel]
  have hlhs : Tendsto (fun k ↦ ρ * ‖u k - v‖ ^ 2) atTop (𝓝 (ρ * ‖u_star - v‖ ^ 2)) :=
    ((hu.sub (tendsto_const_nhds (x := v))).norm.pow 2).const_mul ρ
  refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun k ↦ ?_)
  have hco := isSetCohypomonotone_iff.mp hT.isComonotone (hmem k) hv; rwa [neg_neg] at hco

end MaximalComonotone

/-! ## Shared `o(1 / k^2)` and Weak Convergence Core (`thm:fastsfbsm`, `thm:weakconvergence`,
`coro:fastpseg+`) -/

section SharperCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_zero_of_tendsto_of_summable_div_nat {a : ℕ → ℝ} {l : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_lim : Tendsto a atTop (𝓝 l))
    (ha_sum : Summable fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℝ)) :
    l = 0 := by
  by_contra hne
  have hl_pos : 0 < l := lt_of_le_of_ne (ge_of_tendsto' ha_lim ha_nn) (Ne.symm hne)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_lim (l / 2) (half_pos hl_pos)
  have hge : ∀ m : ℕ, l / 2 ≤ a (m + N + 1) := fun m ↦ by
    have hdist := hN (m + N + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at hdist; linarith
  have hsum : ∀ m : ℕ, (l / 2) * ((m + N + 1 : ℕ) : ℝ)⁻¹ ≤
      a (m + N + 1) / ((m + N + 1 : ℕ) : ℝ) := fun m ↦ by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hge m) (inv_nonneg.mpr (by positivity))
  have hshift : Summable fun m : ℕ ↦ a (m + N + 1) / ((m + N + 1 : ℕ) : ℝ) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (summable_nat_add_iff N).mpr ha_sum
  have hinv_sum : Summable fun m : ℕ ↦ ((m + N + 1 : ℕ) : ℝ)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      have h2 := mul_le_mul_of_nonneg_left (hsum m) (inv_nonneg.mpr (half_pos hl_pos).le)
      rwa [← mul_assoc, inv_mul_cancel₀ (half_pos hl_pos).ne', one_mul] at h2)
      (hshift.mul_left (l / 2)⁻¹)
  refine Real.not_summable_one_div_natCast ?_
  rw [← summable_nat_add_iff (N + 1)]
  exact hinv_sum.congr fun m ↦ by rw [one_div]; push_cast; ring_nf

private lemma summable_nat_mul_succ {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * f k) :
    Summable fun k : ℕ ↦ (k : ℝ) * f (k + 1) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hf_nn (k + 1)))
    (fun k ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (hf_nn (k + 1)))
    ((summable_nat_add_iff 1).mpr hsum)

omit [InnerProductSpace ℝ H] in
private lemma tendsto_norm_zero_of_tendsto_sq_zero {u : ℕ → H}
    (hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma symplectic_z_sub_u_eq {F : H → H} {z g u zh : ℕ → H} {s ρ r D : ℝ}
    (hr0 : r ≠ 0)
    (hu_succ : ∀ k : ℕ, u (k + 1) = u k - (D / r) • (F (z (k + 1)) + g (k + 1)))
    (hrel_a : ∀ k : ℕ, (k : ℝ) • (z (k + 1) - z k) =
      r • (u k - z (k + 1)) - (((k : ℝ) + r) * s) • (F (zh k) + g (k + 1)) -
        (2 * ρ * (k : ℝ)) • (F (z k) + g k))
    {k : ℕ} (hk0 : (k : ℝ) ≠ 0) (hkr0 : (k : ℝ) + r ≠ 0) :
    let Ttilde := fun j ↦ F (z j) + g j
    let α := ((k : ℝ) + r) / (k : ℝ)
    let c := s + 2 * ρ - D / r
    (z k - u k =
      α • (z (k + 1) - u (k + 1)) +
        ((α * c) • Ttilde (k + 1) -
          ((α * s) • (F (z (k + 1)) - F (zh k)) +
            (2 * ρ * α) • (Ttilde (k + 1) - ((k : ℝ) / ((k : ℝ) + r)) • Ttilde k)))) := by
  intro Ttilde α c
  have hk_rel : (k : ℝ) • (z k - u k) =
      ((k : ℝ) + r) • (z (k + 1) - u k) +
        (((k : ℝ) + r) * s) • (F (zh k) + g (k + 1)) + (2 * ρ * (k : ℝ)) • Ttilde k := by
    calc (k : ℝ) • (z k - u k)
        = (k : ℝ) • (z (k + 1) - u k) - (k : ℝ) • (z (k + 1) - z k) := by
          rw [← smul_sub]; congr 1; abel
      _ = (k : ℝ) • (z (k + 1) - u k) -
            (r • (u k - z (k + 1)) - (((k : ℝ) + r) * s) • (F (zh k) + g (k + 1)) -
              (2 * ρ * (k : ℝ)) • Ttilde k) := by rw [hrel_a k]
      _ = _ := by
          rw [show u k - z (k + 1) = -(z (k + 1) - u k) by abel, smul_neg, add_smul]; abel
  have hzu : z (k + 1) - u k = (z (k + 1) - u (k + 1)) - (D / r) • Ttilde (k + 1) := by
    rw [hu_succ k]; dsimp only [Ttilde]; abel
  have hfh : F (zh k) + g (k + 1) = Ttilde (k + 1) - (F (z (k + 1)) - F (zh k)) := by
    dsimp only [Ttilde]; abel
  have hs1 : (k : ℝ) * α = (k : ℝ) + r := by dsimp only [α]; field_simp [hk0]
  have hs2 : (k : ℝ) * (α * c) - (k : ℝ) * (2 * ρ * α) =
      ((k : ℝ) + r) * s - ((k : ℝ) + r) * (D / r) := by
    dsimp only [α, c]; field_simp [hk0, hr0]; ring
  have hs3 : (k : ℝ) * (α * s) = ((k : ℝ) + r) * s := by dsimp only [α]; field_simp [hk0]
  have hs4 : (k : ℝ) * (2 * ρ * α * ((k : ℝ) / ((k : ℝ) + r))) = 2 * ρ * (k : ℝ) := by
    dsimp only [α]; field_simp [hk0, hkr0]
  refine smul_right_injective H hk0 ?_
  dsimp only
  rw [hk_rel, hzu, hfh]
  simp only [smul_add, smul_sub, smul_smul, hs1, hs3, hs4]
  have hdiff0 : (((k : ℝ) + r) * s - ((k : ℝ) + r) * (D / r) -
      ((k : ℝ) * (α * c) - (k : ℝ) * (2 * ρ * α))) • Ttilde (k + 1) = 0 := by
    rw [sub_eq_zero.mpr hs2.symm, zero_smul]
  rw [← sub_eq_zero, ← hdiff0]; simp only [sub_smul, add_smul]; abel

private lemma symplectic_half_norm_sub_bound {a X : H} {α β r_val : ℝ}
    (h1α : 1 - α ^ 2 = -2 * r_val * β) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - (1 / 2 : ℝ) * ‖α • a + X‖ ^ 2 ≤
      -r_val * β * ‖a‖ ^ 2 - α * ⟪a, X⟫_ℝ := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  nlinarith [sq_nonneg ‖X‖]

private lemma symplectic_young_inner {a Y : H} {α β : ℝ} (hβ : 0 < β) :
    -α * ⟪a, Y⟫_ℝ ≤ β * ‖a‖ ^ 2 + (α ^ 2 / (4 * β)) * ‖Y‖ ^ 2 := by
  have hsq : 0 ≤ ‖Real.sqrt β • a + (α / (2 * Real.sqrt β)) • Y‖ ^ 2 := sq_nonneg _
  have hsb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_eq_abs, mul_pow, mul_pow, Real.sq_sqrt hβ.le, sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hsq
  have hcanc : 2 * (Real.sqrt β * ((α / (2 * Real.sqrt β)) * ⟪a, Y⟫_ℝ)) = α * ⟪a, Y⟫_ℝ := by
    field_simp [hsb]
  have hpow : (α / (2 * Real.sqrt β)) ^ 2 = α ^ 2 / (4 * β) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hβ.le]; ring
  rw [hpow] at hsq; linarith

private lemma symplectic_glyap_Y_bound {s ρ r : ℝ} (hr0 : 0 < r) (m : ℕ) (dF T1 T0 : H) :
    let k : ℕ := m + 1
    let α : ℝ := ((k : ℝ) + r) / (k : ℝ)
    let β : ℝ := (2 * (k : ℝ) + r) / (2 * (k : ℝ) ^ 2)
    let Y : H := -((α * s) • dF + (2 * ρ * α) • (T1 - ((k : ℝ) / ((k : ℝ) + r)) • T0))
    ((α ^ 2 / (4 * β)) * ‖Y‖ ^ 2 ≤
      ((1 + r) ^ 4 * s ^ 2) * ((k : ℝ) * ‖dF‖ ^ 2) +
      ((1 + r) ^ 4 * (8 * ρ ^ 2)) * ((k : ℝ) * ‖T1‖ ^ 2) +
      ((1 + r) ^ 4 * (8 * ρ ^ 2)) * ((k : ℝ) * ‖T0‖ ^ 2)) := by
  intro k α β Y
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hkr_pos : 0 < (k : ℝ) + r := by positivity
  have hY_sq : ‖Y‖ ^ 2 ≤
      2 * (α * s) ^ 2 * ‖dF‖ ^ 2 + (16 * ρ ^ 2 * α ^ 2) * ‖T1‖ ^ 2 +
        (16 * ρ ^ 2 * α ^ 2) * ‖T0‖ ^ 2 := by
    have h1 := norm_add_sq_le_weighted (C₁ := 2) (by norm_num)
      ((α * s) • dF) ((2 * ρ * α) • (T1 - ((k : ℝ) / ((k : ℝ) + r)) • T0))
    have h2 := norm_add_sq_le_weighted (C₁ := 2) (by norm_num)
      T1 (-(((k : ℝ) / ((k : ℝ) + r)) • T0))
    rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at h2
    have hkr_le_1 : ((k : ℝ) / ((k : ℝ) + r)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    have hY_neg : ‖Y‖ ^ 2 =
        ‖(α * s) • dF + (2 * ρ * α) • (T1 - ((k : ℝ) / ((k : ℝ) + r)) • T0)‖ ^ 2 := by
      dsimp only [Y]; rw [norm_neg]
    rw [← hY_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs] at h1
    norm_num at h1 h2
    have h2' : ‖T1 - ((k : ℝ) / ((k : ℝ) + r)) • T0‖ ^ 2 ≤ 2 * ‖T1‖ ^ 2 + 2 * ‖T0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖T0‖]
    have hmul2 := mul_le_mul_of_nonneg_left h2' (show 0 ≤ 2 * (2 * ρ * α) ^ 2 by positivity)
    linarith [show 2 * (2 * ρ * α) ^ 2 * (2 * ‖T1‖ ^ 2 + 2 * ‖T0‖ ^ 2) =
      (16 * ρ ^ 2 * α ^ 2) * ‖T1‖ ^ 2 + (16 * ρ ^ 2 * α ^ 2) * ‖T0‖ ^ 2 by ring]
  have hβ_inv : (α ^ 2 / (4 * β)) * α ^ 2 ≤ ((1 + r) ^ 4 / 2) * (k : ℝ) := by
    rw [show (α ^ 2 / (4 * β)) * α ^ 2 = ((k : ℝ) + r) ^ 4 / (2 * (k : ℝ) ^ 2 * (2 * (k : ℝ) + r))
      by dsimp only [α, β]; field_simp [hk_pos.ne']; ring,
      div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ) ^ 2 * (2 * (k : ℝ) + r))]
    have hkr_le : (k : ℝ) + r ≤ (1 + r) * (k : ℝ) := by nlinarith
    have hkr4 : ((k : ℝ) + r) ^ 4 ≤ (1 + r) ^ 4 * (k : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hkr_le 4).trans_eq (mul_pow (1 + r) (k : ℝ) 4)
    have hrhs_eq : ((1 + r) ^ 4 / 2) * (k : ℝ) * (2 * (k : ℝ) ^ 2 * (2 * (k : ℝ) + r)) =
        2 * (1 + r) ^ 4 * (k : ℝ) ^ 4 + r * (1 + r) ^ 4 * (k : ℝ) ^ 3 := by ring
    rw [hrhs_eq]
    nlinarith [pow_pos hk_pos 3, show (0 : ℝ) < (1 + r) ^ 4 by positivity,
      show 0 ≤ (1 + r) ^ 4 * (k : ℝ) ^ 4 by positivity]
  have hmul := mul_le_mul_of_nonneg_left hY_sq (by positivity : 0 ≤ α ^ 2 / (4 * β))
  have ht1 := mul_le_mul_of_nonneg_left hβ_inv (by positivity : 0 ≤ 2 * s ^ 2 * ‖dF‖ ^ 2)
  have ht2 := mul_le_mul_of_nonneg_left hβ_inv (by positivity : 0 ≤ 16 * ρ ^ 2 * ‖T1‖ ^ 2)
  have ht3 := mul_le_mul_of_nonneg_left hβ_inv (by positivity : 0 ≤ 16 * ρ ^ 2 * ‖T0‖ ^ 2)
  linarith [show (α ^ 2 / (4 * β)) * (2 * (α * s) ^ 2 * ‖dF‖ ^ 2) =
      (2 * s ^ 2 * ‖dF‖ ^ 2) * ((α ^ 2 / (4 * β)) * α ^ 2) by ring,
    show (α ^ 2 / (4 * β)) * ((16 * ρ ^ 2 * α ^ 2) * ‖T1‖ ^ 2) =
      (16 * ρ ^ 2 * ‖T1‖ ^ 2) * ((α ^ 2 / (4 * β)) * α ^ 2) by ring,
    show (α ^ 2 / (4 * β)) * ((16 * ρ ^ 2 * α ^ 2) * ‖T0‖ ^ 2) =
      (16 * ρ ^ 2 * ‖T0‖ ^ 2) * ((α ^ 2 / (4 * β)) * α ^ 2) by ring,
    show (2 * s ^ 2 * ‖dF‖ ^ 2) * (((1 + r) ^ 4 / 2) * (k : ℝ)) =
      ((1 + r) ^ 4 * s ^ 2) * ((k : ℝ) * ‖dF‖ ^ 2) by ring,
    show (16 * ρ ^ 2 * ‖T1‖ ^ 2) * (((1 + r) ^ 4 / 2) * (k : ℝ)) =
      ((1 + r) ^ 4 * (8 * ρ ^ 2)) * ((k : ℝ) * ‖T1‖ ^ 2) by ring,
    show (16 * ρ ^ 2 * ‖T0‖ ^ 2) * (((1 + r) ^ 4 / 2) * (k : ℝ)) =
      ((1 + r) ^ 4 * (8 * ρ ^ 2)) * ((k : ℝ) * ‖T0‖ ^ 2) by ring]

private lemma symplectic_glyap_u_and_comono {z1 u0 u1 T1 z_star : H} {s ρ r D : ℝ}
    (hr : 1 < r) (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hu1 : u1 = u0 - (D / r) • T1)
    (hco : ρ * ‖T1‖ ^ 2 ≤ ⟪T1, z1 - z_star⟫_ℝ) (m : ℕ) :
    let k : ℕ := m + 1
    let α : ℝ := ((k : ℝ) + r) / (k : ℝ)
    let c : ℝ := s + 2 * ρ - D / r
    (-α ^ 2 * c * ⟪T1, z1 - u1⟫_ℝ +
      ((r / (2 * D)) * ((((k + 1 : ℕ) : ℝ) + r) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * c *
          ‖u1 - z_star‖ ^ 2 -
        (r / (2 * D)) * (((k : ℝ) + r) ^ 2 / (k : ℝ) ^ 2) * c * ‖u0 - z_star‖ ^ 2) ≤
      ((1 + r) ^ 2 * c * |ρ + D / (2 * r)|) * ((k : ℝ) * ‖T1‖ ^ 2)) := by
  intro k α c
  have hr0 : r ≠ 0 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hsp2r : 0 < s + 2 * ρ := (mul_pos_iff_of_pos_left (sub_pos.mpr hr)).mp (lt_trans hD0 hD)
    have hdr : D / r < s + 2 * ρ := by rw [div_lt_iff₀ (by linarith : 0 < r)]; nlinarith
    linarith
  have hα_anti : (((k + 1 : ℕ) : ℝ) + r) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ α ^ 2 := by
    dsimp only [α]; rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
    have hsq := pow_le_pow_left₀ (by positivity)
      (show ((k : ℝ) + 1 + r) * (k : ℝ) ≤ ((k : ℝ) + r) * ((k : ℝ) + 1) by nlinarith) 2
    linarith [show (((k : ℝ) + 1 + r) * (k : ℝ)) ^ 2 =
        ((k : ℝ) + 1 + r) ^ 2 * (k : ℝ) ^ 2 by ring,
      show (((k : ℝ) + r) * ((k : ℝ) + 1)) ^ 2 = ((k : ℝ) + r) ^ 2 * ((k : ℝ) + 1) ^ 2 by ring]
  have hmon : (r / (2 * D)) * ((((k + 1 : ℕ) : ℝ) + r) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * c *
      ‖u1 - z_star‖ ^ 2 ≤ (r / (2 * D)) * α ^ 2 * c * ‖u1 - z_star‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα_anti (by positivity)) hc_pos.le) (sq_nonneg _)
  have hsq_u : ‖u1 - z_star‖ ^ 2 - ‖u0 - z_star‖ ^ 2 =
      -2 * (D / r) * ⟪T1, u1 - z_star⟫_ℝ - (D / r) ^ 2 * ‖T1‖ ^ 2 := by
    rw [show u0 - z_star = (u1 - z_star) + (D / r) • T1 by rw [hu1]; abel, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm (u1 - z_star) T1]; ring
  have heq_rhs : (r / (2 * D)) * α ^ 2 * c * (‖u1 - z_star‖ ^ 2 - ‖u0 - z_star‖ ^ 2) =
      -α ^ 2 * c * ⟪T1, u1 - z_star⟫_ℝ - α ^ 2 * c * (D / (2 * r)) * ‖T1‖ ^ 2 := by
    rw [hsq_u]; field_simp [hr0, hD0.ne']
  have hinner_split : -α ^ 2 * c * ⟪T1, z1 - u1⟫_ℝ - α ^ 2 * c * ⟪T1, u1 - z_star⟫_ℝ =
      -α ^ 2 * c * ⟪T1, z1 - z_star⟫_ℝ := by
    have hadd : ⟪T1, z1 - u1⟫_ℝ + ⟪T1, u1 - z_star⟫_ℝ = ⟪T1, z1 - z_star⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    linear_combination -α ^ 2 * c * hadd
  have hco_mul : α ^ 2 * c * ρ * ‖T1‖ ^ 2 ≤ α ^ 2 * c * ⟪T1, z1 - z_star⟫_ℝ := by
    have h := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ α ^ 2 * c)
    linarith [show α ^ 2 * c * (ρ * ‖T1‖ ^ 2) = α ^ 2 * c * ρ * ‖T1‖ ^ 2 by ring]
  have hα2_le : α ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ (by positivity)
    (by dsimp only [α]; rw [div_le_iff₀ hk_pos]; nlinarith) 2
  have hcoef_le : α ^ 2 * c * (-(ρ + D / (2 * r))) ≤
      (1 + r) ^ 2 * c * |ρ + D / (2 * r)| * (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (ρ + D / (2 * r)))
      (by positivity : 0 ≤ α ^ 2 * c)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hα2_le hc_pos.le) (abs_nonneg (ρ + D / (2 * r)))
    nlinarith [show 0 ≤ (1 + r) ^ 2 * c * |ρ + D / (2 * r)| by positivity]
  have hnorm_mul : α ^ 2 * c * (-(ρ + D / (2 * r))) * ‖T1‖ ^ 2 ≤
      ((1 + r) ^ 2 * c * |ρ + D / (2 * r)|) * ((k : ℝ) * ‖T1‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖T1‖)).trans_eq (by ring)
  rw [show ((k : ℝ) + r) ^ 2 / (k : ℝ) ^ 2 = α ^ 2 by dsimp only [α]; ring]
  linarith [show -α ^ 2 * c * ⟪T1, z1 - u1⟫_ℝ + ((r / (2 * D)) * α ^ 2 * c * ‖u1 - z_star‖ ^ 2 -
      (r / (2 * D)) * α ^ 2 * c * ‖u0 - z_star‖ ^ 2) =
      -α ^ 2 * c * ⟪T1, z1 - z_star⟫_ℝ - (α ^ 2 * c * (D / (2 * r))) * ‖T1‖ ^ 2 by
      linear_combination heq_rhs + hinner_split]

private lemma symplectic_glyap_step {F : H → H} {G : H → Set H} {z g u zh : ℕ → H}
    {s ρ r D : ℝ} (hr : 1 < r) (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hmem : ∀ k : ℕ, F (z (k + 1)) + g (k + 1) ∈ opAdd (ofFun F) G (z (k + 1)))
    (hu_succ : ∀ k : ℕ, u (k + 1) = u k - (D / r) • (F (z (k + 1)) + g (k + 1)))
    (hrel_a : ∀ k : ℕ, (k : ℝ) • (z (k + 1) - z k) =
      r • (u k - z (k + 1)) - (((k : ℝ) + r) * s) • (F (zh k) + g (k + 1)) -
        (2 * ρ * (k : ℝ)) • (F (z k) + g k))
    {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (m : ℕ) :
    let k : ℕ := m + 1
    let Ttilde := fun j ↦ F (z j) + g j
    let c := s + 2 * ρ - D / r
    let Glyap := fun j : ℕ ↦ (1 / 2 : ℝ) * ‖z j - u j‖ ^ 2 +
      (r / (2 * D)) * (((j : ℝ) + r) ^ 2 / (j : ℝ) ^ 2) * c * ‖u j - z_star‖ ^ 2
    let ψ := ((1 + r) ^ 4 * s ^ 2) * ((k : ℝ) * ‖F (z (k + 1)) - F (zh k)‖ ^ 2) +
      ((1 + r) ^ 4 * (8 * ρ ^ 2) + (1 + r) ^ 2 * c * |ρ + D / (2 * r)|) *
        ((k : ℝ) * ‖Ttilde (k + 1)‖ ^ 2) +
      ((1 + r) ^ 4 * (8 * ρ ^ 2)) * ((k : ℝ) * ‖Ttilde k‖ ^ 2)
    (Glyap (k + 1) - Glyap k ≤
      -((2 * (k : ℝ) + r) * (r - 1) / (2 * (k : ℝ) ^ 2)) * ‖z (k + 1) - u (k + 1)‖ ^ 2 + ψ) := by
  intro k Ttilde c Glyap ψ
  have hr0 : r ≠ 0 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkr_pos : (0 : ℝ) < (k : ℝ) + r := by positivity
  let α : ℝ := ((k : ℝ) + r) / (k : ℝ)
  let β : ℝ := (2 * (k : ℝ) + r) / (2 * (k : ℝ) ^ 2)
  let a : H := z (k + 1) - u (k + 1)
  let Y : H := -((α * s) • (F (z (k + 1)) - F (zh k)) +
    (2 * ρ * α) • (Ttilde (k + 1) - ((k : ℝ) / ((k : ℝ) + r)) • Ttilde k))
  let X : H := (α * c) • Ttilde (k + 1) + Y
  have hzu_eq : z k - u k = α • a + X := by
    have h0 := symplectic_z_sub_u_eq hr0 hu_succ hrel_a hk_pos.ne' hkr_pos.ne'
    dsimp only [Ttilde, α, c, a, X, Y] at h0 ⊢; rw [h0]; abel
  have hhalf_zu : (1 / 2 : ℝ) * ‖z (k + 1) - u (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖z k - u k‖ ^ 2 ≤
      -((2 * (k : ℝ) + r) * (r - 1) / (2 * (k : ℝ) ^ 2)) * ‖a‖ ^ 2 -
        α ^ 2 * c * ⟪Ttilde (k + 1), a⟫_ℝ + (α ^ 2 / (4 * β)) * ‖Y‖ ^ 2 := by
    have hstep1 := symplectic_half_norm_sub_bound (a := a) (X := X) (r_val := r)
      (show 1 - α ^ 2 = -2 * r * β by dsimp only [α, β]; field_simp [hk_pos.ne']; ring)
    have hinner_X : -α * ⟪a, X⟫_ℝ = -α ^ 2 * c * ⟪Ttilde (k + 1), a⟫_ℝ + (-α * ⟪a, Y⟫_ℝ) := by
      dsimp only [X]
      rw [inner_add_right, real_inner_smul_right, real_inner_comm a (Ttilde (k + 1))]; ring
    have hyoung := symplectic_young_inner (a := a) (Y := Y) (α := α) (by positivity : 0 < β)
    have hcoef_a : (-r * β + β) * ‖a‖ ^ 2 =
        -((2 * (k : ℝ) + r) * (r - 1) / (2 * (k : ℝ) ^ 2)) * ‖a‖ ^ 2 := by dsimp only [β]; ring
    change (1 / 2 : ℝ) * ‖a‖ ^ 2 - (1 / 2 : ℝ) * ‖z k - u k‖ ^ 2 ≤ _
    rw [hzu_eq]; linarith [hstep1, hinner_X, hyoung, hcoef_a]
  have hco : ρ * ‖Ttilde (k + 1)‖ ^ 2 ≤ ⟪Ttilde (k + 1), z (k + 1) - z_star⟫_ℝ := by
    simpa only [neg_neg, sub_zero, Ttilde] using
      isSetCohypomonotone_iff.mp hT (hmem k) (mem_zeroSet_iff.mp hz)
  have hu_co := symplectic_glyap_u_and_comono hr hD0 hD (hu_succ k) hco m
  have hY_bd := symplectic_glyap_Y_bound (s := s) (ρ := ρ) (lt_trans zero_lt_one hr) m
    (F (z (k + 1)) - F (zh k)) (Ttilde (k + 1)) (Ttilde k)
  dsimp only [Glyap, ψ]; dsimp only at hu_co hY_bd; linarith [hhalf_zu, hu_co, hY_bd]

private lemma symplectic_pointwise_convergence {F : H → H} {G : H → Set H}
    {z g u zh : ℕ → H} {s ρ r D : ℝ}
    (hr : 1 < r) (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hmem : ∀ k : ℕ, F (z (k + 1)) + g (k + 1) ∈ opAdd (ofFun F) G (z (k + 1)))
    (hu_succ : ∀ k : ℕ, u (k + 1) = u k - (D / r) • (F (z (k + 1)) + g (k + 1)))
    (hrel_a : ∀ k : ℕ, (k : ℝ) • (z (k + 1) - z k) =
      r • (u k - z (k + 1)) - (((k : ℝ) + r) * s) • (F (zh k) + g (k + 1)) -
        (2 * ρ * (k : ℝ)) • (F (z k) + g k))
    (hsum_T : Summable fun k : ℕ ↦ (k : ℝ) * ‖F (z k) + g k‖ ^ 2)
    (hsum_F : Summable fun k : ℕ ↦ (k : ℝ) * ‖F (z (k + 1)) - F (zh k)‖ ^ 2)
    {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) :
    (∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖u k - z_star‖ ^ 2) atTop (𝓝 l)) ∧
      Tendsto (fun k : ℕ ↦ ‖z k - u k‖ ^ 2) atTop (𝓝 0) := by
  let Ttilde := fun j ↦ F (z j) + g j
  have hsp2r : 0 < s + 2 * ρ := (mul_pos_iff_of_pos_left (sub_pos.mpr hr)).mp (lt_trans hD0 hD)
  have hc_pos : 0 < s + 2 * ρ - D / r := by
    have hdr : D / r < s + 2 * ρ := by rw [div_lt_iff₀ (by linarith : 0 < r)]; nlinarith
    linarith
  have hsum_T_succ : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖Ttilde (m + 1)‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hsum_T
  have hsum_T_succ2 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖Ttilde (m + 2)‖ ^ 2 := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff 1).mpr
      (summable_nat_mul_succ (f := fun j ↦ ‖Ttilde j‖ ^ 2) (fun _ ↦ sq_nonneg _) hsum_T)
  have hsum_F_succ :
      Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖F (z (m + 2)) - F (zh (m + 1))‖ ^ 2 :=
    (summable_nat_add_iff 1).mpr hsum_F
  let c := s + 2 * ρ - D / r
  let Glyap := fun j : ℕ ↦ (1 / 2 : ℝ) * ‖z j - u j‖ ^ 2 +
    (r / (2 * D)) * (((j : ℝ) + r) ^ 2 / (j : ℝ) ^ 2) * c * ‖u j - z_star‖ ^ 2
  let ψ : ℕ → ℝ := fun m ↦
    ((1 + r) ^ 4 * s ^ 2) * (((m + 1 : ℕ) : ℝ) * ‖F (z (m + 2)) - F (zh (m + 1))‖ ^ 2) +
      ((1 + r) ^ 4 * (8 * ρ ^ 2) + (1 + r) ^ 2 * c * |ρ + D / (2 * r)|) *
        (((m + 1 : ℕ) : ℝ) * ‖Ttilde (m + 2)‖ ^ 2) +
      ((1 + r) ^ 4 * (8 * ρ ^ 2)) * (((m + 1 : ℕ) : ℝ) * ‖Ttilde (m + 1)‖ ^ 2)
  have hqf := quasi_fejer_additive
    (u := fun m ↦ Glyap (m + 1))
    (b := fun m ↦ ((2 * ((m + 1 : ℕ) : ℝ) + r) * (r - 1) /
      (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ‖z (m + 2) - u (m + 2)‖ ^ 2)
    (ε := ψ) (fun _ ↦ by dsimp only [Glyap]; positivity)
    (fun _ ↦ by have := sub_pos.mpr hr; positivity) (fun _ ↦ by dsimp only [ψ]; positivity)
    (fun m ↦ by
      have hstep := symplectic_glyap_step hr hD0 hD hT hmem hu_succ hrel_a hz m
      dsimp only [Glyap, ψ, c, Ttilde]; simp only [Nat.add_assoc] at hstep ⊢; linarith)
    (((hsum_F_succ.mul_left _).add (hsum_T_succ2.mul_left _)).add (hsum_T_succ.mul_left _))
  have hdiv_sum : Summable fun m : ℕ ↦ ‖z (m + 2) - u (m + 2)‖ ^ 2 / ((m + 1 : ℕ) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (hqf.1.mul_left (2 / (r - 1)))
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hk_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [show (2 / (r - 1)) * (((2 * ((m + 1 : ℕ) : ℝ) + r) * (r - 1) /
        (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ‖z (m + 2) - u (m + 2)‖ ^ 2) =
        ((2 * ((m + 1 : ℕ) : ℝ) + r) / ((m + 1 : ℕ) : ℝ)) *
          (‖z (m + 2) - u (m + 2)‖ ^ 2 / ((m + 1 : ℕ) : ℝ)) by field_simp [hr1.ne', hk_pos.ne']]
    have hratio : 1 ≤ (2 * ((m + 1 : ℕ) : ℝ) + r) / ((m + 1 : ℕ) : ℝ) :=
      (one_le_div hk_pos).mpr (by linarith)
    nlinarith [show 0 ≤ ‖z (m + 2) - u (m + 2)‖ ^ 2 / ((m + 1 : ℕ) : ℝ) by positivity]
  have hT_all_sum : Summable fun m : ℕ ↦ ‖Ttilde (m + 2)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ by
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith [sq_nonneg ‖Ttilde (m + 2)‖]) hsum_T_succ2
  let η : ℕ → ℝ := fun m ↦
    (D / (2 * r)) * (((m + 1 : ℕ) : ℝ) * ‖Ttilde (m + 2)‖ ^ 2) +
      (D / (2 * r)) * (‖z (m + 2) - u (m + 2)‖ ^ 2 / ((m + 1 : ℕ) : ℝ)) +
      (D * |ρ| / r) * ‖Ttilde (m + 2)‖ ^ 2
  have hu_qf := quasi_fejer_additive
    (u := fun m ↦ (1 / 2 : ℝ) * ‖u (m + 1) - z_star‖ ^ 2) (b := fun _ ↦ 0) (ε := η)
    (fun _ ↦ by positivity) (fun _ ↦ le_rfl) (fun _ ↦ by dsimp only [η]; positivity)
    (fun m ↦ by
      rw [sub_zero]
      change (1 / 2 : ℝ) * ‖u (m + 2) - z_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u (m + 1) - z_star‖ ^ 2 + η m
      have hsq : (1 / 2 : ℝ) * ‖u (m + 2) - z_star‖ ^ 2 - (1 / 2 : ℝ) * ‖u (m + 1) - z_star‖ ^ 2 ≤
          -(D / r) * ⟪Ttilde (m + 2), u (m + 2) - z_star⟫_ℝ := by
        rw [show u (m + 1) - z_star = (u (m + 2) - z_star) + (D / r) • Ttilde (m + 2) by
          rw [hu_succ (m + 1)]; dsimp only [Ttilde]; abel, norm_add_sq_real, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
          real_inner_comm (u (m + 2) - z_star) (Ttilde (m + 2))]
        linarith [show 0 ≤ (D / r) ^ 2 * ‖Ttilde (m + 2)‖ ^ 2 by positivity]
      have hsplit : ⟪Ttilde (m + 2), u (m + 2) - z_star⟫_ℝ =
          ⟪Ttilde (m + 2), z (m + 2) - z_star⟫_ℝ - ⟪Ttilde (m + 2), z (m + 2) - u (m + 2)⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      have hco := isSetCohypomonotone_iff.mp hT (hmem (m + 1)) (mem_zeroSet_iff.mp hz)
      simp only [neg_neg, sub_zero, Nat.add_assoc] at hco
      have hco_abs : -|ρ| * ‖Ttilde (m + 2)‖ ^ 2 ≤ ⟪Ttilde (m + 2), z (m + 2) - z_star⟫_ℝ := by
        nlinarith [neg_abs_le ρ, sq_nonneg ‖Ttilde (m + 2)‖]
      have hk_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hcs : ⟪Ttilde (m + 2), z (m + 2) - u (m + 2)⟫_ℝ ≤
          (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * ‖Ttilde (m + 2)‖ ^ 2 +
            ‖z (m + 2) - u (m + 2)‖ ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
        have hsq0 : 0 ≤ ‖Real.sqrt ((m + 1 : ℕ) : ℝ) • Ttilde (m + 2) -
            (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) • (z (m + 2) - u (m + 2))‖ ^ 2 := sq_nonneg _
        have hsk : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, one_div_pow,
          Real.sq_sqrt hk_pos.le, real_inner_smul_left, real_inner_smul_right] at hsq0
        have hcanc : 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) * ⟪Ttilde (m + 2), z (m + 2) - u (m + 2)⟫_ℝ)) =
            2 * ⟪Ttilde (m + 2), z (m + 2) - u (m + 2)⟫_ℝ := by field_simp [hsk]
        linarith [show 1 / ((m + 1 : ℕ) : ℝ) * ‖z (m + 2) - u (m + 2)‖ ^ 2 =
            ‖z (m + 2) - u (m + 2)‖ ^ 2 / ((m + 1 : ℕ) : ℝ) by ring]
      have hmul_dr : (D / r) * (-⟪Ttilde (m + 2), u (m + 2) - z_star⟫_ℝ) ≤ η m :=
        (mul_le_mul_of_nonneg_left
          (show -⟪Ttilde (m + 2), u (m + 2) - z_star⟫_ℝ ≤
            (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * ‖Ttilde (m + 2)‖ ^ 2 +
              ‖z (m + 2) - u (m + 2)‖ ^ 2 / ((m + 1 : ℕ) : ℝ)) +
            |ρ| * ‖Ttilde (m + 2)‖ ^ 2 by linarith) (by positivity : 0 ≤ D / r)).trans_eq
          (by dsimp only [η]; ring)
      linarith)
    (((hsum_T_succ2.mul_left _).add (hdiv_sum.mul_left _)).add (hT_all_sum.mul_left _))
  obtain ⟨lu, _, hlu⟩ := hu_qf.2.2
  have hu_lim : Tendsto (fun k ↦ ‖u k - z_star‖ ^ 2) atTop (𝓝 (2 * lu)) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa [Nat.add_comm] using hlu.const_mul 2
  obtain ⟨lG, _, hlG⟩ := hqf.2.2
  have hratio_lim : Tendsto (fun m : ℕ ↦
      (((m + 1 : ℕ) : ℝ) + r) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + r / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hd : Tendsto (fun m : ℕ ↦ r / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hd
    have h1sq : Tendsto (fun m : ℕ ↦ (1 + r / ((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow] using h1.pow 2
    refine h1sq.congr fun m ↦ ?_
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm]
  have h2nd_lim : Tendsto (fun m : ℕ ↦
      (r / (2 * D)) * ((((m + 1 : ℕ) : ℝ) + r) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) * c *
        ‖u (m + 1) - z_star‖ ^ 2) atTop (𝓝 ((r / (2 * D)) * 1 * c * (2 * lu))) :=
    ((hratio_lim.const_mul (r / (2 * D))).mul_const c).mul
      ((tendsto_add_atTop_iff_nat 1).mpr hu_lim)
  have hzu_sq_lim : Tendsto (fun m : ℕ ↦ ‖z (m + 1) - u (m + 1)‖ ^ 2) atTop
      (𝓝 (2 * (lG - (r / (2 * D)) * 1 * c * (2 * lu)))) :=
    ((hlG.sub h2nd_lim).const_mul 2).congr fun m ↦ by dsimp only [Glyap]; ring
  rw [tendsto_zero_of_tendsto_of_summable_div_nat (fun _ ↦ sq_nonneg _) hzu_sq_lim
    (by simpa [Nat.add_assoc] using hdiv_sum)] at hzu_sq_lim
  exact ⟨⟨2 * lu, hu_lim⟩, (tendsto_add_atTop_iff_nat 1).mp hzu_sq_lim⟩

/-- Unified `o(1 / k^2)` convergence engine shared by `thm:fastsfbsm` (`sfbsStep`) and
`coro:fastpseg+` (`spegStep`, with `ρ = 0` and `G = convexNormalCone C`). -/
private theorem symplectic_sharper_core {F : H → H} {G : H → Set H}
    {z g u zh : ℕ → H} {E : H → ℕ → ℝ} {s ρ r D : ℝ}
    (hs : 0 < s) (hr : 1 < r) (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty)
    (hmem : ∀ k : ℕ, F (z (k + 1)) + g (k + 1) ∈ opAdd (ofFun F) G (z (k + 1)))
    (hu_succ : ∀ k : ℕ, u (k + 1) = u k - (D / r) • (F (z (k + 1)) + g (k + 1)))
    (hrel_a : ∀ k : ℕ, (k : ℝ) • (z (k + 1) - z k) =
      r • (u k - z (k + 1)) - (((k : ℝ) + r) * s) • (F (zh k) + g (k + 1)) -
        (2 * ρ * (k : ℝ)) • (F (z k) + g k))
    (hE_def : ∀ (z_star : H) (k : ℕ), E z_star k =
      (D * (k : ℝ) ^ 2 * s / 2 + ρ * D * (k : ℝ) * ((k : ℝ) - r)) * ‖F (z k) + g k‖ ^ 2 +
        D * r * (k : ℝ) * ⟪F (z k) + g k, z k - u k⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u k - z_star‖ ^ 2)
    (hE_anti : ∀ z_star ∈ zeroSet (opAdd (ofFun F) G), Antitone (E z_star))
    (hE_nonneg : ∀ z_star ∈ zeroSet (opAdd (ofFun F) G), ∀ k : ℕ, 0 ≤ E z_star k)
    (hT_bound : ∀ z_star ∈ zeroSet (opAdd (ofFun F) G), ∀ k : ℕ,
      (s / 2 + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2 * ‖F (z k) + g k‖ ^ 2 ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z 0 - z_star‖ ^ 2)
    (hsum_T : Summable fun k : ℕ ↦ (k : ℝ) * ‖F (z k) + g k‖ ^ 2)
    (hsum_F : Summable fun k : ℕ ↦ (k : ℝ) * ‖F (z (k + 1)) - F (zh k)‖ ^ 2)
    {aF : ℕ → H} {cF : ℝ}
    (hF_err_le : ∀ k : ℕ, ‖F (z (k + 1)) - F (zh k)‖ ≤
      cF * (‖aF k‖ + ‖F (z (k + 1)) + g (k + 1)‖ + ‖F (z k) + g k‖))
    (haF_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) * ‖aF k‖) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ‖z k - u k‖ ^ 2) atTop (𝓝 0) ∧
      (∀ z_star ∈ zeroSet (opAdd (ofFun F) G),
        ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖u k - z_star‖ ^ 2) atTop (𝓝 l)) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖F (z k) + g k‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * infDist 0 (opAdd (ofFun F) G (z k)) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖z (k + 1) - z k‖ ^ 2) atTop (𝓝 0) := by
  let Ttilde := fun j ↦ F (z j) + g j
  have hr0 : r ≠ 0 := by linarith
  have hpoint (z_star : H) (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) :=
    symplectic_pointwise_convergence hr hD0 hD hT hmem hu_succ hrel_a hsum_T hsum_F hz
  obtain ⟨z_star0, hz0⟩ := hne
  obtain ⟨⟨lu0, hlu0⟩, hzu_lim⟩ := hpoint z_star0 hz0
  have hzu_norm_lim : Tendsto (fun k ↦ ‖z k - u k‖) atTop (𝓝 0) :=
    tendsto_norm_zero_of_tendsto_sq_zero hzu_lim
  have hcoef_pos : 0 < s / 2 + ρ - D / (2 * (r - 1)) := by
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hdiv : D / (2 * (r - 1)) < s / 2 + ρ :=
      (div_lt_iff₀ (by positivity : 0 < 2 * (r - 1))).mpr (by linarith)
    linarith
  let M : ℝ := ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z 0 - z_star0‖ ^ 2 /
    (s / 2 + ρ - D / (2 * (r - 1)))
  have hM_nn : 0 ≤ M := by
    have hrr : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
    dsimp only [M]; positivity
  have hkT_norm_bdd : ∀ k : ℕ, (k : ℝ) * ‖Ttilde k‖ ≤ Real.sqrt M := fun k ↦ by
    have hb : (k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2 ≤ M := by
      dsimp only [M, Ttilde]; rw [le_div_iff₀ hcoef_pos]; linarith [hT_bound z_star0 hz0 k]
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg M)).mp
      (by rwa [mul_pow, Real.sq_sqrt hM_nn])
  have hcross_lim : Tendsto (fun k : ℕ ↦ D * r * (k : ℝ) * ⟪Ttilde k, z k - u k⟫_ℝ)
      atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun k : ℕ ↦ (D * r * Real.sqrt M) * ‖z k - u k‖)
      (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hcs : (k : ℝ) * |⟪Ttilde k, z k - u k⟫_ℝ| ≤ Real.sqrt M * ‖z k - u k‖ :=
          ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Nat.cast_nonneg k)).trans_eq
            (by ring)).trans (mul_le_mul_of_nonneg_right (hkT_norm_bdd k) (norm_nonneg _))
        have hDr := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ D * r)
        exact (hDr.trans_eq' (by ring)).trans_eq (by ring))
      (by simpa using hzu_norm_lim.const_mul (D * r * Real.sqrt M))
  have hE_lim : Tendsto (E z_star0) atTop (𝓝 (⨅ k, E z_star0 k)) :=
    tendsto_atTop_ciInf (hE_anti z_star0 hz0)
      ⟨0, Set.forall_mem_range.mpr (hE_nonneg z_star0 hz0)⟩
  have h1st_lim : Tendsto (fun k : ℕ ↦
      (D * (k : ℝ) ^ 2 * s / 2 + ρ * D * (k : ℝ) * ((k : ℝ) - r)) * ‖Ttilde k‖ ^ 2) atTop
      (𝓝 ((⨅ k, E z_star0 k) - ((r ^ 3 - r ^ 2) / 2) * lu0)) := by
    have hsub := (hE_lim.sub hcross_lim).sub (hlu0.const_mul ((r ^ 3 - r ^ 2) / 2))
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by rw [hE_def z_star0 k]; dsimp only [Ttilde]; ring
  have hlead_lim : Tendsto (fun k : ℕ ↦ (D * (s / 2 + ρ)) * ((k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2))
      atTop (𝓝 ((⨅ k, E z_star0 k) - ((r ^ 3 - r ^ 2) / 2) * lu0)) := by
    have hadd := h1st_lim.add (hsum_T.tendsto_atTop_zero.const_mul (ρ * D * r))
    rw [mul_zero, add_zero] at hadd; exact hadd.congr fun k ↦ by ring
  have hDsρ_pos : 0 < D * (s / 2 + ρ) := by
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    exact mul_pos hD0 (by linarith [show 0 < D / (2 * (r - 1)) by positivity])
  have hk2T_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2) atTop
      (𝓝 (((⨅ k, E z_star0 k) - ((r ^ 3 - r ^ 2) / 2) * lu0) / (D * (s / 2 + ρ)))) := by
    simpa [hDsρ_pos.ne'] using hlead_lim.div_const (D * (s / 2 + ρ))
  have hsum_T_div : Summable fun m : ℕ ↦
      (((m + 1 : ℕ) : ℝ) ^ 2 * ‖Ttilde (m + 1)‖ ^ 2) / ((m + 1 : ℕ) : ℝ) :=
    ((summable_nat_add_iff 1).mpr hsum_T).congr fun m ↦ by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [Ttilde]; field_simp [hm]
  rw [tendsto_zero_of_tendsto_of_summable_div_nat (fun _ ↦ by positivity) hk2T_lim
    hsum_T_div] at hk2T_lim
  have hdist_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * infDist 0 (opAdd (ofFun F) G (z k)) ^ 2)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((tendsto_add_atTop_iff_nat 1).mpr hk2T_lim)
    have hd : infDist 0 (opAdd (ofFun F) G (z (m + 1))) ≤ ‖Ttilde (m + 1)‖ := by
      simpa [dist_zero_left, Ttilde] using infDist_le_dist_of_mem (x := (0 : H)) (hmem m)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hd 2) (by positivity)
  have hkT_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖Ttilde k‖) atTop (𝓝 0) :=
    (tendsto_norm_zero_of_tendsto_sq_zero (u := fun k ↦ (k : ℝ) • Ttilde k)
      (hk2T_lim.congr fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), mul_pow])).congr fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hkrT_succ_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) * ‖Ttilde (k + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa only [mul_zero] using
        ((tendsto_add_atTop_iff_nat 1).mpr hkT_lim).const_mul (1 + r))
    have hcoef : (k : ℝ) + r ≤ (1 + r) * ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, show (0 : ℝ) < r by linarith]
    exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (by ring)
  have hkrT_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) * ‖Ttilde k‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa only [mul_zero] using hkT_lim.const_mul (1 + r))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcoef : (k : ℝ) + r ≤ (1 + r) * (k : ℝ) := by nlinarith [show (0 : ℝ) < r by linarith]
    exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (by ring)
  have hF_err_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) * ‖F (z (k + 1)) - F (zh k)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa only [mul_zero, add_zero] using
        (haF_lim.add (hkrT_succ_lim.add hkrT_lim)).const_mul cF)
    have hkr_nn : (0 : ℝ) ≤ (k : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (mul_le_mul_of_nonneg_left (hF_err_le k) hkr_nn).trans_eq (by dsimp only [Ttilde]; ring)
  have hstep_norm_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun k : ℕ ↦ r * ‖z (k + 1) - u (k + 1)‖ +
        ((s + D) * (((k : ℝ) + r) * ‖Ttilde (k + 1)‖) +
          (s * (((k : ℝ) + r) * ‖F (z (k + 1)) - F (zh k)‖) +
            (2 * |ρ|) * ((k : ℝ) * ‖Ttilde k‖)))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (((tendsto_add_atTop_iff_nat 1).mpr hzu_norm_lim).const_mul r).add
          ((hkrT_succ_lim.const_mul (s + D)).add
            ((hF_err_lim.const_mul s).add (hkT_lim.const_mul (2 * |ρ|))))
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hrhs_lim
    have hid : (k : ℝ) • (z (k + 1) - z k) =
        r • (u (k + 1) - z (k + 1)) - (((k : ℝ) + r) * s - D) • Ttilde (k + 1) -
          (((k : ℝ) + r) * s) • (F (zh k) - F (z (k + 1))) - (2 * ρ * (k : ℝ)) • Ttilde k := by
      have huz : r • (u k - z (k + 1)) = r • (u (k + 1) - z (k + 1)) + D • Ttilde (k + 1) := by
        rw [show u k - z (k + 1) = (u (k + 1) - z (k + 1)) + (D / r) • Ttilde (k + 1) by
          rw [hu_succ k]; dsimp only [Ttilde]; abel, smul_add, smul_smul, mul_div_cancel₀ _ hr0]
      have hfh : (((k : ℝ) + r) * s) • (F (zh k) + g (k + 1)) =
          (((k : ℝ) + r) * s) • Ttilde (k + 1) +
            (((k : ℝ) + r) * s) • (F (zh k) - F (z (k + 1))) := by
        rw [← smul_add]; congr 1; dsimp only [Ttilde]; abel
      rw [hrel_a k, huz, hfh]; simp only [sub_smul]; abel
    rw [show (k : ℝ) * ‖z (k + 1) - z k‖ = ‖(k : ℝ) • (z (k + 1) - z k)‖ by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)], hid]
    have htri1 := norm_sub_le
      (r • (u (k + 1) - z (k + 1)) - (((k : ℝ) + r) * s - D) • Ttilde (k + 1) -
        (((k : ℝ) + r) * s) • (F (zh k) - F (z (k + 1)))) ((2 * ρ * (k : ℝ)) • Ttilde k)
    have htri2 := norm_sub_le
      (r • (u (k + 1) - z (k + 1)) - (((k : ℝ) + r) * s - D) • Ttilde (k + 1))
      ((((k : ℝ) + r) * s) • (F (zh k) - F (z (k + 1))))
    have htri3 := norm_sub_le (r • (u (k + 1) - z (k + 1)))
      ((((k : ℝ) + r) * s - D) • Ttilde (k + 1))
    simp only [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r),
      Real.norm_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + r) * s),
      norm_sub_rev (u (k + 1)) (z (k + 1)), Real.norm_eq_abs] at htri3 htri2 htri1
    rw [norm_sub_rev (F (zh k)) (F (z (k + 1)))] at htri2
    have hcoef_T1 : |((k : ℝ) + r) * s - D| ≤ (s + D) * ((k : ℝ) + r) := by
      rw [abs_le]; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkr_ge1 : (1 : ℝ) ≤ (k : ℝ) + r := by linarith
      constructor <;> nlinarith
    have hterm_T1 : |((k : ℝ) + r) * s - D| * ‖Ttilde (k + 1)‖ ≤
        (s + D) * (((k : ℝ) + r) * ‖Ttilde (k + 1)‖) :=
      (mul_le_mul_of_nonneg_right hcoef_T1 (norm_nonneg (Ttilde (k + 1)))).trans_eq (by ring)
    have hterm_T0 : |2 * ρ * (k : ℝ)| * ‖Ttilde k‖ = 2 * |ρ| * ((k : ℝ) * ‖Ttilde k‖) := by
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg zero_le_two]; ring
    linarith [show ((k : ℝ) + r) * s * ‖F (z (k + 1)) - F (zh k)‖ =
      s * (((k : ℝ) + r) * ‖F (z (k + 1)) - F (zh k)‖) by ring]
  have hstep_sq_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖z (k + 1) - z k‖ ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ ↦ ((k : ℝ) * ‖z (k + 1) - z k‖) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using hstep_norm_lim.pow 2
    exact hsq.congr fun k ↦ by rw [mul_pow]
  exact ⟨hzu_lim, fun z_star hz ↦ (hpoint z_star hz).1, hk2T_lim, hdist_lim, hstep_sq_lim⟩

/-- Unified weak Opial convergence engine shared by `thm:weakconvergence` (`sfbsStep`) and
`coro:fastpseg+` (`spegStep`). -/
private theorem symplectic_weak_convergence_core [CompleteSpace H] {F : H → H} {G : H → Set H}
    {z g u : ℕ → H} {γ ρ_scaled : ℝ} (hγ : γ ≠ 0)
    (hT_max : IsMaximalComonotone ρ_scaled (opSmul γ (opAdd (ofFun F) G)))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty)
    (hmem : ∀ k, F (z (k + 1)) + g (k + 1) ∈ opAdd (ofFun F) G (z (k + 1)))
    (hzu_lim : Tendsto (fun k : ℕ ↦ ‖z k - u k‖ ^ 2) atTop (𝓝 0))
    (hu_lim : ∀ z_star ∈ zeroSet (opAdd (ofFun F) G),
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖u k - z_star‖ ^ 2) atTop (𝓝 l))
    (hk2T_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖F (z k) + g k‖ ^ 2) atTop (𝓝 0)) :
    ∃! z_star : H, z_star ∈ zeroSet (opAdd (ofFun F) G) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_star)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
  let Ttilde := fun j ↦ F (z j) + g j
  have hT_sq_lim : Tendsto (fun m : ℕ ↦ ‖Ttilde (m + 1)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun m ↦ by
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      exact le_mul_of_one_le_left (sq_nonneg _) hm2) ((tendsto_add_atTop_iff_nat 1).mpr hk2T_lim)
  have hv_lim : Tendsto (fun m : ℕ ↦ γ • Ttilde (m + 1)) atTop (𝓝 0) := by
    simpa only [smul_zero] using (tendsto_const_nhds (x := γ)).smul
      (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_zero_of_tendsto_sq_zero hT_sq_lim))
  have hzu_weak_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (z k - u k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ toWeakSpaceCLM ℝ H (z k - u k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp
          (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_zero_of_tendsto_sq_zero hzu_lim))
    simpa only [toWeakSpaceCLM_eq_toWeakSpace] using h1
  have hsub : weakSeqClusterSet u ⊆ zeroSet (opAdd (ofFun F) G) := by
    intro u_inf hu_inf
    obtain ⟨φ, hφ, huφ⟩ := mem_weakSeqClusterSet_iff.mp hu_inf
    let ψ : ℕ → ℕ := fun j ↦ φ (j + 1)
    have hψ_pos : ∀ j : ℕ, 1 ≤ ψ j := fun j ↦
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hφ (Nat.zero_lt_succ j)))
    have huψ := huφ.comp (tendsto_add_atTop_nat 1)
    have hzψ : Tendsto (fun j ↦ toWeakSpace ℝ H (z (ψ j))) atTop (𝓝 (toWeakSpace ℝ H u_inf)) := by
      have hadd := (hzu_weak_lim.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).add huψ
      rw [zero_add] at hadd
      exact hadd.congr fun j ↦ by
        dsimp only [Function.comp_def, ψ]; rw [← map_add, sub_add_cancel]
    have hidx_lim : Tendsto (fun j : ℕ ↦ ψ j - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hjb ↦ by
        have hle : j + 1 ≤ φ (j + 1) := hφ.id_le (j + 1)
        dsimp only [ψ]; omega⟩
    have hvψ : Tendsto (fun j ↦ γ • Ttilde (ψ j)) atTop (𝓝 0) :=
      (hv_lim.comp hidx_lim).congr fun j ↦ by
        dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel (hψ_pos j)]
    have hvψ_mem : ∀ j : ℕ, γ • Ttilde (ψ j) ∈ opSmul γ (opAdd (ofFun F) G) (z (ψ j)) := by
      intro j
      rw [show ψ j = (ψ j - 1) + 1 from (Nat.sub_add_cancel (hψ_pos j)).symm]
      exact mem_opSmul_iff.mpr ⟨Ttilde ((ψ j - 1) + 1), hmem (ψ j - 1), rfl⟩
    have hzero_smul : (0 : H) ∈ opSmul γ (opAdd (ofFun F) G) u_inf :=
      hT_max.mem_of_tendsto_toWeakSpace_of_tendsto hzψ hvψ hvψ_mem
    rwa [← mem_zeroSet_iff, zeroSet_opSmul hγ] at hzero_smul
  have hu_norm_lim : ∀ z_star ∈ zeroSet (opAdd (ofFun F) G),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖u k - z_star‖) atTop (𝓝 l) := fun z_star hz ↦ by
    obtain ⟨l, hl⟩ := hu_lim z_star hz
    exact ⟨Real.sqrt l, by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto l).comp hl⟩
  obtain ⟨z_star, ⟨hz_mem, hu_weak⟩, hz_uniq⟩ := discreteOpial hne hu_norm_lim hsub
  have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
    have hadd := hzu_weak_lim.add hu_weak
    rw [zero_add] at hadd; exact hadd.congr fun k ↦ by rw [← map_add, sub_add_cancel]
  exact ⟨z_star, ⟨hz_mem, hz_weak, hu_weak⟩, fun z' ⟨hz', _, hu'⟩ ↦ hz_uniq z' ⟨hz', hu'⟩⟩

end SharperCore

/-! ## Faster `o(1 / k^2)` Convergence Rate and Weak Convergence of SFBS (`thm:fastsfbsm`,
`thm:weakconvergence`, `Manuscript.tex:613-763`) -/

section SFBSSharper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma lip_inv_of_lt_one_div {F : H → H} {L s : ℝ} (hs : 0 < s) (hsL : s < 1 / L)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖ := by
  have hL := pos_of_lt_one_div hs hsL
  have hLs : L ≤ s⁻¹ := (le_inv_comm₀ hs hL).mp (by simpa [one_div] using hsL.le)
  exact fun x y ↦ (hF x y).trans (mul_le_mul_of_nonneg_right hLs (norm_nonneg _))

private lemma norm_sub_extrap_le {u1 u0 : H} {r : ℝ} (hr : 1 < r) (k : ℕ) :
    ‖u1 - ((k : ℝ) / ((k : ℝ) + r)) • u0‖ ≤ ‖u1‖ + ‖u0‖ := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkr_pos : 0 < (k : ℝ) + r := by linarith
  have hdiv : |(k : ℝ) / ((k : ℝ) + r)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hk_nn hkr_pos.le), div_le_one hkr_pos]; linarith
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)).trans_eq (one_mul _)

private lemma sfbsStep_sharper_all [CompleteSpace H] {F : H → H} {G : H → Set H} {L s ρ r D : ℝ}
    (hs : max 0 (-2 * ρ) < s) (hsL : s < 1 / L)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hG : IsMaximalMonotone G)
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    Tendsto (fun k : ℕ ↦ ‖sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k‖ ^ 2)
      atTop (𝓝 0) ∧
    (∀ z_star ∈ zeroSet (opAdd (ofFun F) G),
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖sfbsStepU F G s ρ r D z₀ k - z_star‖ ^ 2) atTop (𝓝 l)) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
      ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
      infDist 0 (opAdd (ofFun F) G (sfbsStepZ F G s ρ r D z₀ k)) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
      ‖sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k‖ ^ 2) atTop (𝓝 0) := by
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left 0 (-2 * ρ)) hs
  have hs2ρ : 0 < s + 2 * ρ := by linarith [le_max_right (0 : ℝ) (-2 * ρ), hs]
  have hr : 1 < r := by
    have h := (mul_pos_iff_of_pos_right hs2ρ).mp (lt_trans hD0 hD); linarith
  have hL := pos_of_lt_one_div hs0 hsL
  have hLs0 : 0 < L * s := mul_pos hL hs0
  have hLs1 : L * s < 1 := mul_lt_one_of_lt_one_div hs0 hsL
  have hF_sinv := lip_inv_of_lt_one_div hs0 hsL hF
  have hsum_T := sfbsStep_summable_nat_mul_norm_sq hs0 hF_sinv hG hT hr hD0 hD hne z₀
  let cF : ℝ := L * s / (1 - L * s)
  let Ttilde := fun k : ℕ ↦ F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k
  have hF_err_le : ∀ k : ℕ,
      ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) - F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ≤
        cF * (‖(0 : H)‖ + ‖Ttilde (k + 1)‖ + ‖Ttilde k‖) := fun k ↦ by
    have herr := sfbsStep_norm_f_sub_fHalf_sq_le_explicit G hs0 hsL hF ρ r D z₀ k
    have hsq : ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) -
          F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ^ 2 ≤
        (cF * (‖(0 : H)‖ + ‖Ttilde (k + 1)‖ + ‖Ttilde k‖)) ^ 2 := by
      rw [mul_pow, norm_zero, zero_add]
      exact herr.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_extrap_le hr k) 2) (sq_nonneg cF))
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (div_nonneg hLs0.le (sub_nonneg.mpr hLs1.le)) (by positivity))).mp hsq
  have hsum_F : Summable fun k : ℕ ↦ (k : ℝ) *
      ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) - F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ^ 2 := by
    have h1 : Summable fun k : ℕ ↦ (k : ℝ) * ‖Ttilde (k + 1)‖ ^ 2 :=
      summable_nat_mul_succ (f := fun j ↦ ‖Ttilde j‖ ^ 2) (fun _ ↦ sq_nonneg _) hsum_T
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((h1.add hsum_T).mul_left (2 * cF ^ 2))
    have hsq : ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) -
          F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ^ 2 ≤
        2 * cF ^ 2 * (‖Ttilde (k + 1)‖ ^ 2 + ‖Ttilde k‖ ^ 2) := by
      have h1' := pow_le_pow_left₀ (norm_nonneg _) (hF_err_le k) 2
      rw [norm_zero, zero_add] at h1'
      nlinarith [sq_nonneg cF, sq_nonneg (‖Ttilde (k + 1)‖ - ‖Ttilde k‖)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  exact symplectic_sharper_core hs0 hr hD0 hD hT hne
    (fun k ↦ sfbsStepTildeT_mem_succ hG hs0 ρ r D z₀ k)
    (fun k ↦ sfbsStepU_succ F G s ρ r D z₀ k)
    (fun k ↦ sfbsStep_nat_mul_z_sub hs0 hr ρ D z₀ k)
    (fun z_star k ↦ sfbsStepLyap_def F G s ρ r D z₀ z_star k)
    (fun _ hz ↦ sfbsStep_lyap_antitone hs0 hF_sinv hG hT hr hD0 hD.le z₀ hz)
    (fun _ hz k ↦ sfbsStep_lyap_nonneg hs0 hG hT hr hD0 hD.le z₀ hz k)
    (fun _ hz k ↦ by
      rw [sfbsStepZ_zero]
      exact sfbsStep_norm_sq_le_of_mem hs0 hF_sinv hG hT hr hD0 hD.le z₀ hz k)
    hsum_T hsum_F (aF := fun _ ↦ 0) hF_err_le
    (by simp only [norm_zero, mul_zero]; exact tendsto_const_nhds)

/-- Faster `o(1 / k^2)` last-iterate and step-size convergence rates of the SFBS method
(`thm:fastsfbsm`, `Manuscript.tex:613-712`). -/
theorem sfbsStep_fast_rate [CompleteSpace H] {F : H → H} {G : H → Set H} {L s ρ r D : ℝ}
    (hs : max 0 (-2 * ρ) < s) (hsL : s < 1 / L)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hG : IsMaximalMonotone G)
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    Tendsto (fun k : ℕ ↦ ‖sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k‖ ^ 2)
      atTop (𝓝 0) ∧
    (∀ z_star ∈ zeroSet (opAdd (ofFun F) G),
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖sfbsStepU F G s ρ r D z₀ k - z_star‖ ^ 2) atTop (𝓝 l)) ∧
    Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ 2 * infDist 0 (opAdd (ofFun F) G (sfbsStepZ F G s ρ r D z₀ k)) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ 2 * ‖sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨hzu, hu, _, hdist, hstep⟩ := sfbsStep_sharper_all hs hsL hF hG hT hD0 hD hne z₀
  exact ⟨hzu, hu, hdist, hstep⟩

/-- Weak convergence of both sequences `{z_k}` and `{u_k}` generated by SFBS to the same unique
zero of `F + G` (`thm:weakconvergence`, `Manuscript.tex:754-763`). Note that
`max 0 (-2 * ρ) < s < 1 / L` automatically entails `-(1 / (2 * L)) < ρ`. -/
theorem sfbsStep_weak_convergence [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L s ρ r D : ℝ} (hs : max 0 (-2 * ρ) < s) (hsL : s < 1 / L)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hG : IsMaximalMonotone G)
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    ∃! z_star : H, z_star ∈ zeroSet (opAdd (ofFun F) G) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (sfbsStepZ F G s ρ r D z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H z_star)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (sfbsStepU F G s ρ r D z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left 0 (-2 * ρ)) hs
  have hL := pos_of_lt_one_div hs0 hsL
  have hρ : -(1 / (2 * L)) < ρ := by
    have h2 : -2 * ρ < 1 / L := lt_trans (lt_of_le_of_lt (le_max_right 0 (-2 * ρ)) hs) hsL
    linarith [show (1 / L : ℝ) / 2 = 1 / (2 * L) by ring]
  obtain ⟨hzu, hu, hk2T, _⟩ := sfbsStep_sharper_all hs hsL hF hG hT hD0 hD hne z₀
  exact symplectic_weak_convergence_core (one_div_pos.mpr (by positivity)).ne'
    (isMaximalComonotone_opSmul_half_inv_L hL hF hG hT hρ) hne
    (fun k ↦ sfbsStepTildeT_mem_succ hG hs0 ρ r D z₀ k) hzu hu hk2T

end SFBSSharper

/-! ## Faster `o(1 / k^2)` Convergence Rate and Weak Convergence of SPEG+ (`coro:fastpseg+`,
`Manuscript.tex:766-804`) -/

section SPEGSharper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Midpoint Lipschitz error bound for SPEG+ in terms of the consecutive normal-cone
difference and extrapolated residual (`Manuscript.tex:789-796`). -/
theorem spegStep_norm_f_sub_fHalf_le {F : H → H} (C : Set H) {L s : ℝ}
    (hs : 0 < s) (hsL : s < 1 / L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (r D : ℝ) (z₀ : H) (k : ℕ) :
    ‖F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)‖ ≤
      (L * s / (1 - L * s)) *
        (‖((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k -
            spegStepCHalfTilde F C s r D z₀ k‖ +
          ‖(F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)) -
            ((k : ℝ) / ((k : ℝ) + r)) •
              (F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k)‖) := by
  have hL := pos_of_lt_one_div hs hsL
  have hLs0 : 0 < L * s := mul_pos hL hs
  have hLs1 : L * s < 1 := mul_lt_one_of_lt_one_div hs hsL
  let y : H := F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)
  let a : H := ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k -
    spegStepCHalfTilde F C s r D z₀ k
  let b : H := (F (spegStepZ F C s r D z₀ (k + 1)) + spegStepCTilde F C s r D z₀ (k + 1)) -
    ((k : ℝ) / ((k : ℝ) + r)) •
      (F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k)
  have hdiff : spegStepZ F C s r D z₀ (k + 1) - spegStepZHalf F C s r D z₀ k =
      s • (y - (a + b)) := by
    rw [spegStepZ_sub_spegStepZHalf F C hs.ne' r D z₀ k]
    congr 1; dsimp only [y, a, b]; rw [smul_add]; abel
  have hlip := hF (spegStepZ F C s r D z₀ (k + 1)) (spegStepZHalf F C s r D z₀ k)
  rw [hdiff, norm_smul, Real.norm_of_nonneg hs.le, ← mul_assoc] at hlip
  have hsq1 : ‖y‖ ^ 2 ≤ (L * s) ^ 2 * ‖y - (a + b)‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hlip 2; rwa [mul_pow] at hp
  have hsq2 : ‖y‖ ^ 2 ≤ ((L * s / (1 - L * s)) * (‖a‖ + ‖b‖)) ^ 2 := by
    rw [mul_pow]
    exact (norm_sq_le_of_norm_sq_le_mul_sub hLs0 hLs1 hsq1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2)
        (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2

private lemma spegStep_nat_mul_z_sub {F : H → H} {C : Set H} {s r D : ℝ}
    (hs : s ≠ 0) (hr : 1 < r) (z₀ : H) (k : ℕ) :
    (k : ℝ) • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k) =
      r • (spegStepU F C s r D z₀ k - spegStepZ F C s r D z₀ (k + 1)) -
        (((k : ℝ) + r) * s) •
          (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1)) -
        (2 * (0 : ℝ) * (k : ℝ)) •
          (F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k) := by
  have hkr : (k : ℝ) + r ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz1 := congrArg (((k : ℝ) + r) • ·) (spegStepZ_eq_zTilde_sub F C hs r D z₀ k)
  rw [spegStepZTilde_def, smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ hkr, mul_div_cancel₀ _ hkr] at hz1
  simp only [mul_zero, zero_mul, zero_smul, sub_zero]
  calc (k : ℝ) • (spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k)
      = ((k : ℝ) + r) • spegStepZ F C s r D z₀ (k + 1) -
          (k : ℝ) • spegStepZ F C s r D z₀ k - r • spegStepZ F C s r D z₀ (k + 1) := by
          rw [add_smul, smul_sub]; abel
    _ = ((k : ℝ) • spegStepZ F C s r D z₀ k + r • spegStepU F C s r D z₀ k -
          (((k : ℝ) + r) * s) •
            (F (spegStepZHalf F C s r D z₀ k) + spegStepCTilde F C s r D z₀ (k + 1))) -
          (k : ℝ) • spegStepZ F C s r D z₀ k - r • spegStepZ F C s r D z₀ (k + 1) := by rw [hz1]
    _ = _ := by rw [smul_sub]; abel

/-- Faster `o(1 / k^2)` convergence rates and weak convergence of the SPEG+ method
(`coro:fastpseg+`, `Manuscript.tex:766-804`). -/
theorem spegStep_fast_rate_and_weak_convergence [CompleteSpace H] {F : H → H} {C : Set H}
    {L s r D : ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    (hs : 0 < s) (hsL : s < 1 / L) (hr : 1 < r) (hD0 : 0 < D) (hD : D < (r - 1) * s)
    (hne : (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty) (z₀ : H) :
    Tendsto (fun k : ℕ ↦ ‖spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k‖ ^ 2)
      atTop (𝓝 0) ∧
    (∀ z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)),
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖spegStepU F C s r D z₀ k - z_star‖ ^ 2) atTop (𝓝 l)) ∧
    Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ 2 *
        infDist 0 (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ k)) ^ 2)
      atTop (𝓝 0) ∧
    (∀ z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)),
      Tendsto (fun k : ℕ ↦
        (k : ℝ) * ⟪F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k,
          spegStepZ F C s r D z₀ k - z_star⟫_ℝ) atTop (𝓝 0)) ∧
    Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ 2 * ‖spegStepZ F C s r D z₀ (k + 1) - spegStepZ F C s r D z₀ k‖ ^ 2)
      atTop (𝓝 0) ∧
    ∃! z_star : H, z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (spegStepZ F C s r D z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H z_star)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (spegStepU F C s r D z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
  have hL := pos_of_lt_one_div hs hsL
  have hLs0 : 0 < L * s := mul_pos hL hs
  have hLs1 : L * s < 1 := mul_lt_one_of_lt_one_div hs hsL
  have hF_sinv := lip_inv_of_lt_one_div hs hsL hF_lip
  let G : H → Set H := convexNormalCone C
  have hG : IsMaximalMonotone G := isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hT : IsSetCohypomonotone (-(0 : ℝ)) (opAdd (ofFun F) G) := by
    rw [neg_zero, isSetCohypomonotone_zero_iff]
    exact isSetMonotone_opAdd (isSetMonotone_ofFun_iff.mpr hF_mono)
      (isSetMonotone_convexNormalCone C)
  let Ttilde := fun k : ℕ ↦ F (spegStepZ F C s r D z₀ k) + spegStepCTilde F C s r D z₀ k
  let aF : ℕ → H := fun k ↦
    ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k - spegStepCHalfTilde F C s r D z₀ k
  have hres_sum := (spegStep_summable_residual (z₀ := z₀) hs hF_sinv hF_mono hC_ne hC_closed
    hC_conv hr hD0 hD.le hne).1
  have hnc_sum := (spegStep_summable_normalCone (z₀ := z₀) hs hF_sinv hF_mono hC_ne hC_closed
    hC_conv hr hD0 hD.le hne).1
  have hc_res : 0 < (1 / 2 : ℝ) * ((r - 1) * s - D) :=
    mul_pos (by norm_num) (sub_pos.mpr hD)
  have hsum_T : Summable fun k : ℕ ↦ (k : ℝ) * ‖Ttilde k‖ ^ 2 := by
    have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖Ttilde (k + 1)‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hres_sum.mul_left ((1 / 2 : ℝ) * ((r - 1) * s - D))⁻¹)
      have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + r + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      refine (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq ?_
      dsimp only [Ttilde]; field_simp [hc_res.ne']
    exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_comm] using hshift)
  have hsum_aF_kr2 : Summable fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * ‖aF k‖ ^ 2 := by
    have hc_nc : 0 < s / 2 := half_pos hs
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hnc_sum.mul_left (s / 2)⁻¹)
    rw [show ‖aF k‖ = ‖spegStepCHalfTilde F C s r D z₀ k -
      ((k : ℝ) / ((k : ℝ) + r)) • spegStepCTilde F C s r D z₀ k‖ from norm_sub_rev _ _]
    field_simp [hc_nc.ne']; exact le_rfl
  have haF_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) * ‖aF k‖) atTop (𝓝 0) := by
    have h := tendsto_norm_zero_of_tendsto_sq_zero (u := fun k ↦ ((k : ℝ) + r) • aF k)
      (hsum_aF_kr2.tendsto_atTop_zero.congr fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]), mul_pow])
    exact h.congr fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  let cF : ℝ := L * s / (1 - L * s)
  have hcF : 0 ≤ cF := div_nonneg hLs0.le (sub_nonneg.mpr hLs1.le)
  have hF_err_le : ∀ k : ℕ,
      ‖F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)‖ ≤
        cF * (‖aF k‖ + ‖Ttilde (k + 1)‖ + ‖Ttilde k‖) := fun k ↦ by
    have hb := norm_sub_extrap_le (u1 := Ttilde (k + 1)) (u0 := Ttilde k) hr k
    exact (spegStep_norm_f_sub_fHalf_le C hs hsL hF_lip r D z₀ k).trans
      (mul_le_mul_of_nonneg_left (by linarith) hcF)
  have hsum_F : Summable fun k : ℕ ↦ (k : ℝ) *
      ‖F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)‖ ^ 2 := by
    have hsum_kaF : Summable fun k : ℕ ↦ (k : ℝ) * ‖aF k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) hsum_aF_kr2
    have hsum_kT1 : Summable fun k : ℕ ↦ (k : ℝ) * ‖Ttilde (k + 1)‖ ^ 2 :=
      summable_nat_mul_succ (f := fun j ↦ ‖Ttilde j‖ ^ 2) (fun _ ↦ sq_nonneg _) hsum_T
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((hsum_kaF.add hsum_kT1).add hsum_T).mul_left (4 * cF ^ 2))
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) (hF_err_le k) 2).trans_eq (mul_pow cF _ 2)
    have h3 : (‖aF k‖ + ‖Ttilde (k + 1)‖ + ‖Ttilde k‖) ^ 2 ≤
        4 * (‖aF k‖ ^ 2 + ‖Ttilde (k + 1)‖ ^ 2 + ‖Ttilde k‖ ^ 2) := by
      nlinarith [sq_nonneg (‖aF k‖ - ‖Ttilde (k + 1)‖),
        sq_nonneg (‖aF k‖ - ‖Ttilde k‖), sq_nonneg (‖Ttilde (k + 1)‖ - ‖Ttilde k‖)]
    have h2 : ‖F (spegStepZ F C s r D z₀ (k + 1)) - F (spegStepZHalf F C s r D z₀ k)‖ ^ 2 ≤
        4 * cF ^ 2 * (‖aF k‖ ^ 2 + ‖Ttilde (k + 1)‖ ^ 2 + ‖Ttilde k‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg cF)
      linarith [show cF ^ 2 * (4 * (‖aF k‖ ^ 2 + ‖Ttilde (k + 1)‖ ^ 2 + ‖Ttilde k‖ ^ 2)) =
        4 * cF ^ 2 * (‖aF k‖ ^ 2 + ‖Ttilde (k + 1)‖ ^ 2 + ‖Ttilde k‖ ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans_eq (by ring)
  have hT_bd : ∀ z_star ∈ zeroSet (opAdd (ofFun F) G), ∀ k : ℕ,
      (s / 2 + 0 - D / (2 * (r - 1))) * (k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2 ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) * ‖spegStepZ F C s r D z₀ 0 - z_star‖ ^ 2 := by
    intro z_star hz k
    have h := mul_le_mul_of_nonneg_left
      (spegStep_norm_residual_sq_le (z₀ := z₀) hs hF_sinv hF_mono hC_ne hC_closed
        hC_conv hr hD0 hD.le hz k) (inv_nonneg.mpr hD0.le)
    rw [spegStepZ_zero]
    have hD_ne : D ≠ 0 := hD0.ne'
    have hr1 : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
    calc (s / 2 + 0 - D / (2 * (r - 1))) * (k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2
        = D⁻¹ * ((D * s / 2 - D ^ 2 / (2 * (r - 1))) * (k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2) := by
            field_simp [hD_ne, hr1]; ring
      _ ≤ D⁻¹ * (((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2) := h
      _ = ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 := by ring
  obtain ⟨hzu, hu, hk2T, hdist, hstep⟩ := symplectic_sharper_core (ρ := 0) hs hr hD0
    (by simpa using hD) hT hne
    (fun k ↦ spegStepTildeT_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ k)
    (fun k ↦ spegStepU_succ F C s r D z₀ k)
    (fun k ↦ spegStep_nat_mul_z_sub hs.ne' hr z₀ k)
    (fun _ k ↦ by simp only [spegStepLyap_def, zero_mul, add_zero])
    (fun _ hz ↦ spegStepLyap_antitone (z₀ := z₀) hs hF_sinv hF_mono hC_ne hC_closed hC_conv
      hr hD0 hD.le hz)
    (fun _ hz k ↦ by
      simpa only [spegStepLyap_def, zero_mul, add_zero] using
        spegStepLyap_nonneg (z₀ := z₀) hs hF_mono hC_ne hC_closed hC_conv hr hD0 hD.le hz k)
    hT_bd hsum_T hsum_F hF_err_le haF_lim
  have hgap : ∀ z_star ∈ zeroSet (opAdd (ofFun F) G),
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ⟪Ttilde k, spegStepZ F C s r D z₀ k - z_star⟫_ℝ)
        atTop (𝓝 0) := fun z_star hz ↦ by
    obtain ⟨l, hl⟩ := hu z_star hz
    have hkT_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖Ttilde k‖) atTop (𝓝 0) :=
      (tendsto_norm_zero_of_tendsto_sq_zero (u := fun k ↦ (k : ℝ) • Ttilde k)
        (hk2T.congr fun k ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), mul_pow])).congr fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    have hu_norm_lim : Tendsto (fun k ↦ ‖spegStepU F C s r D z₀ k - z_star‖)
        atTop (𝓝 (Real.sqrt l)) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto l).comp hl
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_mul, zero_add] using
        hkT_lim.mul ((tendsto_norm_zero_of_tendsto_sq_zero hzu).add hu_norm_lim))
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    have hcs : |⟪Ttilde k, spegStepZ F C s r D z₀ k - z_star⟫_ℝ| ≤
        ‖Ttilde k‖ * (‖spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k‖ +
          ‖spegStepU F C s r D z₀ k - z_star‖) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [show spegStepZ F C s r D z₀ k - z_star =
        (spegStepZ F C s r D z₀ k - spegStepU F C s r D z₀ k) +
          (spegStepU F C s r D z₀ k - z_star) by abel]
      exact norm_add_le _ _
    exact (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg k)).trans_eq (by ring)
  have hmax : IsMaximalComonotone (2 * L * 0) (opSmul (1 / (2 * L)) (opAdd (ofFun F) G)) :=
    isMaximalComonotone_opSmul_half_inv_L hL hF_lip hG hT (neg_lt_zero.mpr (by positivity))
  exact ⟨hzu, hu, hdist, hgap, hstep,
    symplectic_weak_convergence_core (one_div_pos.mpr (by positivity)).ne' hmax hne
      (fun k ↦ spegStepTildeT_mem_succ hC_ne hC_closed hC_conv F hs r D z₀ k) hzu hu hk2T⟩

end SPEGSharper

/-! ## Non-Vacuity Witnesses on Non-Monotone Comonotone and Constrained VI Problems -/

section NonVacuity

/-- Joint non-degenerate intended-domain witness for `thm:fastsfbsm` and `thm:weakconvergence` on
the non-monotone `(1/10)`-comonotone planar spiral operator `planarSpiralOp (-1) 3`. -/
theorem exists_nontrivial_sfbsStep_sharper_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (L s ρ r D : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)),
      0 < L ∧ -(1 / (2 * L)) < ρ ∧ ρ < 0 ∧ max 0 (-2 * ρ) < s ∧ s < 1 / L ∧
      0 < D ∧ D < (r - 1) * (s + 2 * ρ) ∧
      (∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧ IsMaximalMonotone G ∧
      IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G) ∧ ¬ IsSetMonotone (opAdd (ofFun F) G) ∧
      (zeroSet (opAdd (ofFun F) G)).Nonempty ∧ z₀ ∉ zeroSet (opAdd (ofFun F) G) ∧
      Tendsto (fun k : ℕ ↦ ‖sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ 2 * infDist 0 (opAdd (ofFun F) G (sfbsStepZ F G s ρ r D z₀ k)) ^ 2)
        atTop (𝓝 0) ∧
      (∃! z_star, z_star ∈ zeroSet (opAdd (ofFun F) G) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ _ (sfbsStepZ F G s ρ r D z₀ k))
          atTop (𝓝 (toWeakSpace ℝ _ z_star)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ _ (sfbsStepU F G s ρ r D z₀ k))
          atTop (𝓝 (toWeakSpace ℝ _ z_star))) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarSpiralOp (-1) 3
  let G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
  let L : ℝ := 4; let s : ℝ := 9 / 40; let ρ : ℝ := -1 / 10; let r : ℝ := 2; let D : ℝ := 1 / 80
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hop : opAdd (ofFun F) G = ofFun F := by rw [opAdd_ofFun]; ext x y; simp [mem_ofFun_iff]
  have hs : max 0 (-2 * ρ) < s := by rw [max_lt_iff]; constructor <;> norm_num [s, ρ]
  have hF : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    have hlip := (lipschitzWith_planarSpiralOp (-1 : ℝ) (3 : ℝ)).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hsqrt : Real.sqrt ((-1 : ℝ) ^ 2 + (3 : ℝ) ^ 2) ≤ (4 : ℝ) := by
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
        Real.sqrt_le_sqrt (by norm_num : (-1 : ℝ) ^ 2 + (3 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 2)
    exact hlip.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))
  have hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G) := by
    rw [hop]; have hco := isSetCohypomonotone_planarSpiralOp (a := -1) (b := 3) (by norm_num)
    rwa [show (-(-1 : ℝ) / ((-1 : ℝ) ^ 2 + (3 : ℝ) ^ 2)) = -ρ by norm_num [ρ]] at hco
  have hne : (zeroSet (opAdd (ofFun F) G)).Nonempty := ⟨0, by rw [hop, zeroSet_ofFun]; simp [F]⟩
  have hz₀_not : z₀ ∉ zeroSet (opAdd (ofFun F) G) := by
    rw [hop, zeroSet_ofFun, Set.mem_ofPred_eq]; intro h0
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [F, z₀] at h0'
  obtain ⟨hzu, _, hdist, _⟩ := sfbsStep_fast_rate (r := r) (D := D) hs (by norm_num [s, L]) hF
    isMaximalMonotone_zero hT (by norm_num [D]) (by norm_num [s, ρ, r, D]) hne z₀
  refine ⟨F, G, L, s, ρ, r, D, z₀, by norm_num [L], by norm_num [L, ρ], by norm_num [ρ],
    hs, by norm_num [s, L], by norm_num [D], by norm_num [s, ρ, r, D], hF, isMaximalMonotone_zero,
    hT, by rw [hop]; exact not_isSetMonotone_planarSpiralOp (b := 3) (by norm_num), hne, hz₀_not,
    hzu, hdist, sfbsStep_weak_convergence hs (by norm_num [s, L]) hF
      isMaximalMonotone_zero hT (by norm_num [D]) (by norm_num [s, ρ, r, D]) hne z₀⟩

/-- Joint non-degenerate intended-domain witness for `coro:fastpseg+` on the constrained
variational inequality `x + 1 + N_{[0, ∞)}(x) ∋ 0` with active constraint at `z* = 0`. -/
theorem exists_nontrivial_spegStep_sharper_witness :
    ∃ (F : ℝ → ℝ) (C : Set ℝ) (L s r D z₀ : ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      0 < L ∧ (∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧ IsMonotoneOperator F ∧
      0 < s ∧ s < 1 / L ∧ 1 < r ∧ 0 < D ∧ D < (r - 1) * s ∧
      (zeroSet (opAdd (ofFun F) (convexNormalCone C))).Nonempty ∧
      z₀ ∉ zeroSet (opAdd (ofFun F) (convexNormalCone C)) ∧
      Tendsto (fun k : ℕ ↦
        (k : ℝ) ^ 2 *
          infDist 0 (opAdd (ofFun F) (convexNormalCone C) (spegStepZ F C s r D z₀ k)) ^ 2)
        atTop (𝓝 0) ∧
      (∃! z_star : ℝ, z_star ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ ℝ (spegStepZ F C s r D z₀ k))
          atTop (𝓝 (toWeakSpace ℝ ℝ z_star)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ ℝ (spegStepU F C s r D z₀ k))
          atTop (𝓝 (toWeakSpace ℝ ℝ z_star))) := by
  let F : ℝ → ℝ := fun x ↦ x + 1; let C : Set ℝ := Set.Ici 0
  let L : ℝ := 1; let s : ℝ := 1 / 2; let r : ℝ := 2; let D : ℝ := 1 / 4; let z₀ : ℝ := 1
  have hF : ∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    dsimp only [F, L]; rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]; ring_nf; exact le_rfl
  have hmono : IsMonotoneOperator F := fun x y ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [F]; nlinarith [sq_nonneg (x - y)]
  have h0_mem : (0 : ℝ) ∈ C := Set.mem_Ici.mpr le_rfl
  have hz0 : (0 : ℝ) ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨1, by simp [F], -1, mem_convexNormalCone_iff.mpr ⟨h0_mem, fun y hy ↦ ?_⟩, by norm_num⟩
    simp only [RCLike.inner_apply, conj_trivial, sub_zero]; linarith [Set.mem_Ici.mp hy]
  have hz1_not : z₀ ∉ zeroSet (opAdd (ofFun F) (convexNormalCone C)) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]; rintro ⟨_, rfl, v, hv, hsum⟩
    have hle := (mem_convexNormalCone_iff.mp hv).2 0 h0_mem
    simp only [RCLike.inner_apply, conj_trivial, zero_sub] at hle
    dsimp only [F, z₀] at hsum hle; linarith
  obtain ⟨_, _, hdist, _, _, hweak⟩ := spegStep_fast_rate_and_weak_convergence
    (s := s) (r := r) (D := D) Set.nonempty_Ici isClosed_Ici (convex_Ici 0) hF hmono
    (by norm_num [s]) (by norm_num [s, L]) (by norm_num [r]) (by norm_num [D])
    (by norm_num [s, r, D]) ⟨0, hz0⟩ z₀
  exact ⟨F, C, L, s, r, D, z₀, Set.nonempty_Ici, isClosed_Ici, convex_Ici 0, by norm_num [L], hF,
    hmono, by norm_num [s], by norm_num [s, L], by norm_num [r], by norm_num [D],
    by norm_num [s, r, D], ⟨0, hz0⟩, hz1_not, hdist, hweak⟩

end NonVacuity

end Papers.arxiv_2406_10793

end
