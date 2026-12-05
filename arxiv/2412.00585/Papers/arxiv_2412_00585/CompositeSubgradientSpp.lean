module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2412_00585.Basic
public import Papers.arxiv_2412_00585.SaddlePointBasic

import Mathlib.Analysis.Convex.Jensen

/-!
# Composite Subgradient Method for Saddle-Point Problems (CS-SPP)

Formalizes Appendix C of `arXiv:2412.00585`: decoupled one-step CS-SPP
descent inequalities, domain-restricted partial Fenchel conjugates and their `M`-Lipschitz
continuity, primal-dual conjugate recurrences, ergodic averaging bounds, the
`O(\lambda M^2 + D^2 / (\lambda k))` gap rate, and the `O(M^2 D^2 / \bar\varepsilon^2)` complexity.

## Main declarations

* `Papers.arxiv_2412_00585.IsCsSppSequence`, `sppDomSliceX`, `sppDomSliceY`,
  `fenchelConjugate_sppDomSliceX_ne_bot`, `fenchelConjugate_sppDomSliceX_ne_top`,
  `fenchelConjugate_sppDomSliceY_ne_bot`, `fenchelConjugate_sppDomSliceY_ne_top`,
  `sppDomSliceX_conjugate_lip`, `sppDomSliceY_conjugate_lip`.
* `Papers.arxiv_2412_00585.csSpp_step_x_le`, `csSpp_step_y_le`, `csSpp_dual_step_le`,
  `csSpp_tech_h_le`.
* `Papers.arxiv_2412_00585.csSpp_avg_conjugate_x_le`, `csSpp_avg_conjugate_y_le`,
  `csSpp_primalVal_le_conjugates`, `csSpp_neg_dualVal_le_conjugates`.
* `Papers.arxiv_2412_00585.csSpp_gap_le`,
  `csSpp_complexity_rate`, `csSpp_complexity_exact`, `csSpp_complexity_general`.

## Formalization Notes

* **Domain-restricted partial conjugates (`\label{lem:tech-h}`, Erratum 2(a))**: Unconstrained
  conjugates `f(\cdot, y)^*(s)` blow up to `+\infty` on bilinear `f(x, y) = \langle A x, y \rangle`
  over simplices whenever `A^\top y_k \ne A^\top y_{k-1}` because (B2) bounds subgradients only on
  `\mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`. Restricting via `sppDomSliceX` and `sppDomSliceY`
  keeps all conjugates finite everywhere and preserves every inequality in Appendix C.
* **Shifted dual slice index (`\label{lem:tech-h}`, eq. `\label{ineq:xy}`, Erratum 2(b))**:
  Equation `\label{ineq:xy}` prints `[-f(x_{k-1}, \cdot)]^*(s_k^y)` instead of
  `[-f(x_k, \cdot)]^*(s_k^y)`, whereas its proof shifts `x_{k-1}` to `x_k` for `\label{lem:avg}`(a).
* **Theorem `\label{thm:cs-spp}` display typo and integer ceiling (Erratum 4)**: Line 2048 prints
  `64 D^2 / (\bar\varepsilon k)` instead of `16 M^2 D^2 / (\bar\varepsilon k)`
  (`csSpp_complexity_rate`); `csSpp_complexity_exact` covers `1 \le 128 M^2 D^2 / \bar\varepsilon^2`
  and `csSpp_complexity_general` covers all `M, D, \bar\varepsilon > 0` unconditionally.
-/

public section

noncomputable section

open Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2412_00585

section DomSlices

variable {H₁ H₂ : Type*}

/-- Domain-restricted primal partial slice `u \mapsto f(u, y) + \delta_{\mathrm{dom}\,h_1}(u)`. -/
def sppDomSliceX (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (y : H₂) (u : H₁) : EReal :=
  (f u y : EReal) + VariationalAnalysis.charIndicator {w | h₁ w ≠ ⊤} u
theorem sppDomSliceX_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (y : H₂) (u : H₁) :
    sppDomSliceX f h₁ y u =
      (f u y : EReal) + VariationalAnalysis.charIndicator {w | h₁ w ≠ ⊤} u := by rfl
@[simp] theorem sppDomSliceX_of_ne_top (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} (y : H₂) {u : H₁}
    (hu : h₁ u ≠ ⊤) : sppDomSliceX f h₁ y u = (f u y : EReal) := by
  rw [sppDomSliceX_def, VariationalAnalysis.charIndicator_of_mem hu, add_zero]
@[simp] theorem sppDomSliceX_of_eq_top (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} (y : H₂) {u : H₁}
    (hu : h₁ u = ⊤) : sppDomSliceX f h₁ y u = ⊤ := by
  rw [sppDomSliceX_def, VariationalAnalysis.charIndicator_of_notMem (by simp [hu]),
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
/-- The domain-restricted primal slice `sppDomSliceX` never takes the value `⊥`. -/
theorem sppDomSliceX_ne_bot (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (y : H₂) (u : H₁) :
    sppDomSliceX f h₁ y u ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩

/-- Domain-restricted dual partial slice `v \mapsto -f(x, v) + \delta_{\mathrm{dom}\,h_2}(v)`. -/
def sppDomSliceY (f : H₁ → H₂ → ℝ) (h₂ : H₂ → EReal) (x : H₁) (v : H₂) : EReal :=
  ((-f x v : ℝ) : EReal) + VariationalAnalysis.charIndicator {w | h₂ w ≠ ⊤} v
theorem sppDomSliceY_def (f : H₁ → H₂ → ℝ) (h₂ : H₂ → EReal) (x : H₁) (v : H₂) :
    sppDomSliceY f h₂ x v =
      ((-f x v : ℝ) : EReal) + VariationalAnalysis.charIndicator {w | h₂ w ≠ ⊤} v := by rfl
@[simp] theorem sppDomSliceY_of_ne_top (f : H₁ → H₂ → ℝ) {h₂ : H₂ → EReal} (x : H₁) {v : H₂}
    (hv : h₂ v ≠ ⊤) : sppDomSliceY f h₂ x v = ((-f x v : ℝ) : EReal) := by
  rw [sppDomSliceY_def, VariationalAnalysis.charIndicator_of_mem hv, add_zero]
@[simp] theorem sppDomSliceY_of_eq_top (f : H₁ → H₂ → ℝ) {h₂ : H₂ → EReal} (x : H₁) {v : H₂}
    (hv : h₂ v = ⊤) : sppDomSliceY f h₂ x v = ⊤ := by
  rw [sppDomSliceY_def, VariationalAnalysis.charIndicator_of_notMem (by simp [hv]),
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
/-- The domain-restricted dual slice `sppDomSliceY` never takes the value `⊥`. -/
theorem sppDomSliceY_ne_bot (f : H₁ → H₂ → ℝ) (h₂ : H₂ → EReal) (x : H₁) (v : H₂) :
    sppDomSliceY f h₂ x v ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩
private lemma sppDomSliceY_eq_swap (f : H₁ → H₂ → ℝ) (h₂ : H₂ → EReal) (x : H₁) :
    sppDomSliceY f h₂ x = sppDomSliceX (fun v u ↦ -f u v) h₂ x := rfl

end DomSlices

section PrivateHelpers

private lemma convex_epigraph_coe_affine_cs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (s x₀ : H) :
    Convex ℝ {p : H × ℝ | ((c + ⟪s, p.1 - x₀⟫ : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  have hsub : a • p.1 + b • q.1 - x₀ = a • (p.1 - x₀) + b • (q.1 - x₀) := by
    rw [smul_sub, smul_sub]
    conv_lhs => rw [show x₀ = a • x₀ + b • x₀ by rw [← add_smul, hab, one_smul]]
    abel
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right,
    show c = a * c + b * c by rw [← add_mul, hab, one_mul]]
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
private lemma toLp_sub_norm_sq_cs {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (a u : H₁) (b v : H₂) :
    ‖WithLp.toLp 2 (a, b) - WithLp.toLp 2 (u, v)‖ ^ 2 = ‖a - u‖ ^ 2 + ‖b - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, real_inner_self_eq_norm_sq]
private lemma sum_Icc_sub_pred_cs (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (g (i - 1) - g i) = g 0 - g k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
private lemma inner_avgIcc_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (s : ℕ → H) (k : ℕ) :
    ⟪u, avgIcc s k⟫ = ((k : ℝ)⁻¹) * ∑ i ∈ Finset.Icc 1 k, ⟪u, s i⟫ := by
  rw [avgIcc_def, inner_smul_right, inner_sum]

private lemma sppDomSliceX_fenchelConjugate_ne_top_aux {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {M D : ℝ} (hM : 0 < M)
    (y : H₂) (u₀ : H₁) (hdiam : ∀ u, h₁ u ≠ ⊤ → ‖u - u₀‖ ≤ D)
    (hlip : ∀ u, h₁ u ≠ ⊤ → f u₀ y - f u y ≤ M * ‖u - u₀‖) (s : H₁) :
    TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y) s ≠ ⊤ := by
  refine ne_top_of_le_ne_top (EReal.coe_ne_top ((‖s‖ + M) * D + ⟪u₀, s⟫ - f u₀ y))
    (TauCeti.fenchelConjugate_le (innerₗ H₁) fun u ↦ ?_)
  rcases eq_or_ne (h₁ u) ⊤ with hu | hu
  · rw [sppDomSliceX_of_eq_top f y hu, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]; exact bot_le
  · rw [sppDomSliceX_of_ne_top f y hu, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪u, s⟫ - ⟪u₀, s⟫ ≤ ‖s‖ * ‖u - u₀‖ := by
      rw [← inner_sub_left, real_inner_comm]; exact real_inner_le_norm s (u - u₀)
    linarith [hlip u hu, mul_le_mul_of_nonneg_left (hdiam u hu) (by positivity : 0 ≤ ‖s‖ + M)]
private lemma sppDomSliceX_conjugate_lip_aux {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {y₁ y₂ : H₂} {c : ℝ} {s : H₁}
    (hc₁_bot : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₁) s ≠ ⊥)
    (hc₁_top : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₁) s ≠ ⊤)
    (hc₂_bot : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₂) s ≠ ⊥)
    (hc₂_top : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₂) s ≠ ⊤)
    (hlip : ∀ u, h₁ u ≠ ⊤ → f u y₁ - f u y₂ ≤ c) :
    (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₂) s).toReal - c ≤
      (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₁) s).toReal := by
  have hle : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₂) s ≤
      (((TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₁) s).toReal + c : ℝ) : EReal) :=
    TauCeti.fenchelConjugate_le (innerₗ H₁) fun u ↦ by
      rcases eq_or_ne (h₁ u) ⊤ with hu | hu
      · rw [sppDomSliceX_of_eq_top f y₂ hu, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        exact bot_le
      · have hsub₁ := TauCeti.sub_le_fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₁) u s
        rw [sppDomSliceX_of_ne_top f y₁ hu, innerₗ_apply_apply, ← EReal.coe_sub,
          ← EReal.coe_toReal hc₁_top hc₁_bot, EReal.coe_le_coe_iff] at hsub₁
        rw [sppDomSliceX_of_ne_top f y₂ hu, innerₗ_apply_apply, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        linarith [hlip u hu]
  rw [← EReal.coe_toReal hc₂_top hc₂_bot, EReal.coe_le_coe_iff] at hle; linarith
private lemma sppDomSliceX_avg_conjugate_le_aux {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal} (hh₂ : IsClosedConvex h₂)
    (hconc : ∀ u, h₁ u ≠ ⊤ → ConcaveOn ℝ {w | h₂ w ≠ ⊤} (fun v ↦ f u v))
    {y : ℕ → H₂} (sx : ℕ → H₁) {k : ℕ} (hk : 1 ≤ k) (hy : ∀ i ∈ Finset.Icc 1 k, h₂ (y i) ≠ ⊤)
    (hbot : ∀ v s, TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ v) s ≠ ⊥)
    (htop : ∀ v, h₂ v ≠ ⊤ → ∀ s, TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ v) s ≠ ⊤) :
    (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (avgIcc y k))
        (avgIcc sx k)).toReal ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
        (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y i)) (sx i)).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hy_bar : h₂ (avgIcc y k) ≠ ⊤ := avgIcc_mem_of_convex hh₂.convex_dom hk hy
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hk_pos)]
  have hle : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (avgIcc y k)) (avgIcc sx k) ≤
      (((1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
        (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y i)) (sx i)).toReal : ℝ) :
          EReal) :=
    TauCeti.fenchelConjugate_le (innerₗ H₁) fun u ↦ by
      rcases eq_or_ne (h₁ u) ⊤ with hu | hu
      · rw [sppDomSliceX_of_eq_top f _ hu, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        exact bot_le
      · rw [sppDomSliceX_of_ne_top f _ hu, innerₗ_apply_apply, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        have hj := (hconc u hu).le_map_sum (t := Finset.Icc 1 k) (w := fun _ ↦ (k : ℝ)⁻¹)
          (p := y) (fun _ _ ↦ by positivity) hsum_w hy
        simp only [← Finset.smul_sum, ← avgIcc_def, smul_eq_mul, ← Finset.mul_sum] at hj
        have hsum_le : ∑ i ∈ Finset.Icc 1 k, (⟪u, sx i⟫ - f u (y i)) ≤
            ∑ i ∈ Finset.Icc 1 k,
              (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y i)) (sx i)).toReal :=
          Finset.sum_le_sum fun i hi ↦ by
            have hs := TauCeti.sub_le_fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y i))
              u (sx i)
            rwa [sppDomSliceX_of_ne_top f _ hu, innerₗ_apply_apply, ← EReal.coe_sub,
              ← EReal.coe_toReal (htop (y i) (hy i hi) (sx i)) (hbot (y i) (sx i)),
              EReal.coe_le_coe_iff] at hs
        rw [Finset.sum_sub_distrib] at hsum_le
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
        rw [inner_avgIcc_right, one_div]; linarith
  rwa [← EReal.coe_toReal (htop _ hy_bar _) (hbot _ _), EReal.coe_le_coe_iff] at hle
private lemma affine_prox_step_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} {h : H → EReal} {c M lam : ℝ} {s x_prev x_curr u : H}
    (hh : IsClosedConvex h) (hlam : 0 < lam) (hx_curr : h x_curr ≠ ⊤) (hu : h u ≠ ⊤)
    (hmin : ∀ z : H, ((c + ⟪s, x_curr - x_prev⟫ : ℝ) : EReal) + proxRegularizer h lam x_prev x_curr
      ≤ ((c + ⟪s, z - x_prev⟫ : ℝ) : EReal) + proxRegularizer h lam x_prev z)
    (herr : g x_curr - (c + ⟪s, x_curr - x_prev⟫) ≤ 2 * M * ‖x_curr - x_prev‖) :
    g x_curr + (h x_curr).toReal - (c + ⟪s, u - x_prev⟫) - (h u).toReal ≤
      (2 * M * ‖x_curr - x_prev‖ - ‖x_curr - x_prev‖ ^ 2 / (2 * lam)) +
        ‖x_prev - u‖ ^ 2 / (2 * lam) - ‖x_curr - u‖ ^ 2 / (2 * lam) := by
  have hqg := toReal_add_proxRegularizer_quad_growth
    (Γ := fun z ↦ ((c + ⟪s, z - x_prev⟫ : ℝ) : EReal)) (fun _ ↦ EReal.coe_ne_bot _) hh.ne_bot
    (convex_epigraph_coe_affine_cs c s x_prev) hh.convex_epigraph hlam
    (EReal.coe_ne_top _) hx_curr hmin (EReal.coe_ne_top _) hu
  simp only [EReal.toReal_coe] at hqg
  rw [toReal_proxRegularizer (hh.ne_bot x_curr) hx_curr, toReal_proxRegularizer (hh.ne_bot u) hu,
    norm_sub_rev u x_prev, norm_sub_rev u x_curr] at hqg
  linarith
private lemma sppDomSliceX_conjugate_le_affine {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {y : H₂} {c : ℝ}
    {s x_prev u : H₁}
    (hc_bot : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y) s ≠ ⊥)
    (hc_top : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y) s ≠ ⊤)
    (hlin : ∀ z, h₁ z ≠ ⊤ → c + ⟪s, z - x_prev⟫ ≤ f z y) :
    (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y) s).toReal ≤
      ⟪u, s⟫ - (c + ⟪s, u - x_prev⟫) := by
  have hle : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y) s ≤
      ((⟪u, s⟫ - (c + ⟪s, u - x_prev⟫) : ℝ) : EReal) :=
    TauCeti.fenchelConjugate_le (innerₗ H₁) fun z ↦ by
      rcases eq_or_ne (h₁ z) ⊤ with hz | hz
      · rw [sppDomSliceX_of_eq_top f y hz, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        exact bot_le
      · rw [sppDomSliceX_of_ne_top f y hz, innerₗ_apply_apply, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        have hid : ⟪z, s⟫ - (c + ⟪s, z - x_prev⟫) = ⟪u, s⟫ - (c + ⟪s, u - x_prev⟫) := by
          rw [inner_sub_right, inner_sub_right, real_inner_comm s z, real_inner_comm s u]; ring
        linarith [hlin z hz]
  rwa [← EReal.coe_toReal hc_top hc_bot, EReal.coe_le_coe_iff] at hle

end PrivateHelpers

section CsSpp

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-! ### CS-SPP sequence and domain-restricted partial conjugates -/

/-- Execution trace `(x_k, y_k)_{k \ge 0}` of CS-SPP`(x_0, y_0, \lambda)` starting from
`(x_0, y_0) \in \mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2` with stepsize `\lambda > 0`. -/
def IsCsSppSequence (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (fx' : H₁ → H₂ → H₁) (fy' : H₁ → H₂ → H₂) (lam : ℝ)
    (x₀ : H₁) (y₀ : H₂) (x : ℕ → H₁) (y : ℕ → H₂) : Prop :=
  0 < lam ∧ h₁ x₀ ≠ ⊤ ∧ h₂ y₀ ≠ ⊤ ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
    ∀ k ≥ 1, IsCsSppStep f h₁ h₂ fx' fy' lam (x (k - 1)) (x k) (y (k - 1)) (y k)
theorem isCsSppSequence_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (fx' : H₁ → H₂ → H₁) (fy' : H₁ → H₂ → H₂) (lam : ℝ)
    (x₀ : H₁) (y₀ : H₂) (x : ℕ → H₁) (y : ℕ → H₂) :
    IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y =
      (0 < lam ∧ h₁ x₀ ≠ ⊤ ∧ h₂ y₀ ≠ ⊤ ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
        ∀ k ≥ 1, IsCsSppStep f h₁ h₂ fx' fy' lam (x (k - 1)) (x k) (y (k - 1)) (y k)) := by rfl
@[simp] theorem isCsSppSequence_iff {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {lam : ℝ}
    {x₀ : H₁} {y₀ : H₂} {x : ℕ → H₁} {y : ℕ → H₂} :
    IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y ↔
      0 < lam ∧ h₁ x₀ ≠ ⊤ ∧ h₂ y₀ ≠ ⊤ ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
        ∀ k ≥ 1, IsCsSppStep f h₁ h₂ fx' fy' lam (x (k - 1)) (x k) (y (k - 1)) (y k) := by rfl

section WithOracle

variable {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
  {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D lam : ℝ}
  {x₀ : H₁} {y₀ : H₂} {x : ℕ → H₁} {y : ℕ → H₂}

/-- Positivity of the CS-SPP stepsize `\lambda`. -/
theorem IsCsSppSequence.lam_pos (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y) :
    0 < lam := hseq.1
/-- Extraction of the `k`-th CS-SPP step for `k \ge 1`. -/
theorem IsCsSppSequence.step (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y)
    {k : ℕ} (hk : 1 ≤ k) : IsCsSppStep f h₁ h₂ fx' fy' lam (x (k - 1)) (x k) (y (k - 1)) (y k) :=
  hseq.2.2.2.2.2 k hk
/-- Every primal CS-SPP iterate `x_i` belongs to `\mathrm{dom}\,h_1`. -/
theorem IsCsSppSequence.h₁_ne_top (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y) (i : ℕ) :
    h₁ (x i) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hseq.2.2.2.1]; exact hseq.2.1
  · exact (isCsSppStep_iff.mp (hseq.step hi)).1
/-- Every dual CS-SPP iterate `y_i` belongs to `\mathrm{dom}\,h_2`. -/
theorem IsCsSppSequence.h₂_ne_top (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y) (i : ℕ) :
    h₂ (y i) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hseq.2.2.2.2.1]; exact hseq.2.2.1
  · exact (isCsSppStep_iff.mp (hseq.step hi)).2.1

/-- The Fenchel conjugate of `sppDomSliceX f h₁ y` never equals `⊥` under `IsSppOracle`. -/
theorem fenchelConjugate_sppDomSliceX_ne_bot (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (y : H₂)
    (s : H₁) : TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y) s ≠ ⊥ := by
  obtain ⟨u₀, hu₀⟩ := ho.closedConvex_h₁.exists_ne_top
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ H₁)
    (by rw [sppDomSliceX_of_ne_top f y hu₀]; exact EReal.coe_ne_top _) s

/-- Finiteness (`≠ ⊤`) of `(sppDomSliceX f h₁ y)^*(s)` on `\mathrm{dom}\,h_2` (Erratum 2a). -/
theorem fenchelConjugate_sppDomSliceX_ne_top (ho : IsSppOracle f h₁ h₂ fx' fy' M D) {y : H₂}
    (hy : h₂ y ≠ ⊤) (s : H₁) :
    TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y) s ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := ho.closedConvex_h₁.exists_ne_top
  exact sppDomSliceX_fenchelConjugate_ne_top_aux ho.M_pos y u₀
    (fun u hu ↦ by
      have hsq : ‖u - u₀‖ ^ 2 = ‖WithLp.toLp 2 (u, y) - WithLp.toLp 2 (u₀, y)‖ ^ 2 := by
        rw [toLp_sub_norm_sq_cs, sub_self, norm_zero]; ring
      nlinarith [ho.diam_le hu hu₀ hy hy, norm_nonneg (u - u₀),
        norm_nonneg (WithLp.toLp 2 (u, y) - WithLp.toLp 2 (u₀, y)), ho.D_pos])
    (fun u hu ↦ by have h := spp_lipschitz_x ho hu hu₀ hy; rwa [norm_sub_rev] at h) s

/-- The Fenchel conjugate of `sppDomSliceY f h₂ x` never equals `⊥` under `IsSppOracle`. -/
theorem fenchelConjugate_sppDomSliceY_ne_bot (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (x : H₁)
    (s : H₂) : TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ x) s ≠ ⊥ := by
  obtain ⟨v₀, hv₀⟩ := ho.closedConvex_h₂.exists_ne_top
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ H₂)
    (by rw [sppDomSliceY_of_ne_top f x hv₀]; exact EReal.coe_ne_top _) s

/-- Finiteness (`≠ ⊤`) of `(sppDomSliceY f h₂ x)^*(s)` on `\mathrm{dom}\,h_1` (Erratum 2a). -/
theorem fenchelConjugate_sppDomSliceY_ne_top (ho : IsSppOracle f h₁ h₂ fx' fy' M D) {x : H₁}
    (hx : h₁ x ≠ ⊤) (s : H₂) :
    TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ x) s ≠ ⊤ := by
  obtain ⟨v₀, hv₀⟩ := ho.closedConvex_h₂.exists_ne_top; rw [sppDomSliceY_eq_swap]
  exact sppDomSliceX_fenchelConjugate_ne_top_aux (f := fun v u ↦ -f u v) ho.M_pos x v₀
    (fun v hv ↦ by
      have hsq : ‖v - v₀‖ ^ 2 = ‖WithLp.toLp 2 (x, v) - WithLp.toLp 2 (x, v₀)‖ ^ 2 := by
        rw [toLp_sub_norm_sq_cs, sub_self, norm_zero]; ring
      nlinarith [ho.diam_le hx hx hv hv₀, norm_nonneg (v - v₀),
        norm_nonneg (WithLp.toLp 2 (x, v) - WithLp.toLp 2 (x, v₀)), ho.D_pos])
    (fun v hv ↦ by linarith [(abs_le.mp (spp_lipschitz_y ho hx hv₀ hv)).2]) s

/-- `M`-Lipschitz dependence of `(sppDomSliceX f h₁ y)^*(s)` on `y \in \mathrm{dom}\,h_2`. -/
theorem sppDomSliceX_conjugate_lip (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {y₁ y₂ : H₂} (hy₁ : h₂ y₁ ≠ ⊤) (hy₂ : h₂ y₂ ≠ ⊤) (s : H₁) :
    (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₂) s).toReal - M * ‖y₂ - y₁‖ ≤
      (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ y₁) s).toReal :=
  sppDomSliceX_conjugate_lip_aux (fenchelConjugate_sppDomSliceX_ne_bot ho y₁ s)
    (fenchelConjugate_sppDomSliceX_ne_top ho hy₁ s)
    (fenchelConjugate_sppDomSliceX_ne_bot ho y₂ s)
    (fenchelConjugate_sppDomSliceX_ne_top ho hy₂ s)
    fun u hu ↦ by have h := (abs_le.mp (spp_lipschitz_y ho hu hy₂ hy₁)).2; rwa [norm_sub_rev] at h

/-- `M`-Lipschitz dependence of `(sppDomSliceY f h₂ x)^*(s)` on `x \in \mathrm{dom}\,h_1`. -/
theorem sppDomSliceY_conjugate_lip (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x₁ x₂ : H₁} (hx₁ : h₁ x₁ ≠ ⊤) (hx₂ : h₁ x₂ ≠ ⊤) (s : H₂) :
    (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ x₂) s).toReal - M * ‖x₂ - x₁‖ ≤
      (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ x₁) s).toReal :=
  sppDomSliceX_conjugate_lip_aux (f := fun v u ↦ -f u v)
    (fenchelConjugate_sppDomSliceY_ne_bot ho x₁ s) (fenchelConjugate_sppDomSliceY_ne_top ho hx₁ s)
    (fenchelConjugate_sppDomSliceY_ne_bot ho x₂ s) (fenchelConjugate_sppDomSliceY_ne_top ho hx₂ s)
    fun v hv ↦ by linarith [spp_lipschitz_x ho hx₁ hx₂ hv]

/-! ### Decoupled and combined one-step CS-SPP inequalities -/

/-- Primal one-step CS-SPP inequality:
`p_k(x_k) - \ell_{f(\cdot, y_{k-1})}(u; x_{k-1}) - h_1(u) \le \delta_k^x +
\|x_{k-1} - u\|^2 / (2 \lambda) - \|x_k - u\|^2 / (2 \lambda)`. -/
theorem csSpp_step_x_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y)
    {k : ℕ} (hk : 1 ≤ k) {u : H₁} (hu : h₁ u ≠ ⊤) :
    (sppPartialPrimal f h₁ (y (k - 1)) (x k)).toReal -
        sppLinX f fx' (x (k - 1)) (y (k - 1)) u - (h₁ u).toReal ≤
      (2 * M * ‖x k - x (k - 1)‖ - ‖x k - x (k - 1)‖ ^ 2 / (2 * lam)) +
        ‖x (k - 1) - u‖ ^ 2 / (2 * lam) - ‖x k - u‖ ^ 2 / (2 * lam) := by
  obtain ⟨hx_curr, _, hmin_x, _⟩ := isCsSppStep_iff.mp (hseq.step hk)
  rw [toReal_sppPartialPrimal f (y (k - 1)) (ho.closedConvex_h₁.ne_bot (x k)) hx_curr, sppLinX_def]
  exact affine_prox_step_le (g := fun z ↦ f z (y (k - 1))) ho.closedConvex_h₁ hseq.lam_pos
    hx_curr hu (fun z ↦ by simpa only [sppLinX_def] using hmin_x z) (by
      have h := spp_sub_linX_le ho (hseq.h₁_ne_top (k - 1)) hx_curr (hseq.h₂_ne_top (k - 1))
      rwa [sppLinX_def] at h)

/-- Dual one-step CS-SPP inequality:
`d_k(y_k) + \ell_{f(x_{k-1}, \cdot)}(v; y_{k-1}) - h_2(v) \le \delta_k^y +
\|y_{k-1} - v\|^2 / (2 \lambda) - \|y_k - v\|^2 / (2 \lambda)`. -/
theorem csSpp_step_y_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y)
    {k : ℕ} (hk : 1 ≤ k) {v : H₂} (hv : h₂ v ≠ ⊤) :
    (sppPartialDual f h₂ (x (k - 1)) (y k)).toReal +
        sppLinY f fy' (x (k - 1)) (y (k - 1)) v - (h₂ v).toReal ≤
      (2 * M * ‖y k - y (k - 1)‖ - ‖y k - y (k - 1)‖ ^ 2 / (2 * lam)) +
        ‖y (k - 1) - v‖ ^ 2 / (2 * lam) - ‖y k - v‖ ^ 2 / (2 * lam) := by
  obtain ⟨_, hy_curr, _, hmin_y⟩ := isCsSppStep_iff.mp (hseq.step hk)
  have hstep := affine_prox_step_le (g := fun z ↦ -f (x (k - 1)) z) (M := M)
    (c := -f (x (k - 1)) (y (k - 1))) (s := -fy' (x (k - 1)) (y (k - 1)))
    ho.closedConvex_h₂ hseq.lam_pos hy_curr hv (fun z ↦ by
      convert hmin_y z using 3 <;> (simp only [sppLinY_def, inner_neg_left]; ring))
    (by
      have h := spp_linY_sub_le ho (hseq.h₁_ne_top (k - 1)) (hseq.h₂_ne_top (k - 1)) hy_curr
      rw [sppLinY_def] at h; rw [inner_neg_left]; linarith)
  rw [toReal_sppPartialDual f (x (k - 1)) (ho.closedConvex_h₂.ne_bot (y k)) hy_curr, sppLinY_def]
  rw [inner_neg_left] at hstep; linarith

/-- Combined primal-dual conjugate step inequality:
for `k \ge 1` and `(u, v) \in \mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`, with
`s_k^x = f_x'(x_{k-1}, y_{k-1})` and `s_k^y = -f_y'(x_{k-1}, y_{k-1})`. -/
theorem csSpp_dual_step_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y)
    {k : ℕ} (hk : 1 ≤ k) {u : H₁} {v : H₂} (hu : h₁ u ≠ ⊤) (hv : h₂ v ≠ ⊤) :
    let sx := fx' (x (k - 1)) (y (k - 1))
    let sy := -fy' (x (k - 1)) (y (k - 1))
    let z := fun i ↦ WithLp.toLp 2 (x i, y i)
    let w := WithLp.toLp 2 (u, v)
    let sk := WithLp.toLp 2 (sx, sy)
    (sppPartialPrimal f h₁ (y (k - 1)) (x k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y (k - 1))) sx).toReal -
        (h₁ u).toReal +
      (sppPartialDual f h₂ (x (k - 1)) (y k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ (x (k - 1))) sy).toReal -
        (h₂ v).toReal - ⟪sk, w⟫ ≤
      (2 * M * ‖x k - x (k - 1)‖ - ‖x k - x (k - 1)‖ ^ 2 / (2 * lam)) +
        (2 * M * ‖y k - y (k - 1)‖ - ‖y k - y (k - 1)‖ ^ 2 / (2 * lam)) +
        ‖z (k - 1) - w‖ ^ 2 / (2 * lam) - ‖z k - w‖ ^ 2 / (2 * lam) := by
  intro sx sy z w sk
  have hx_prev := hseq.h₁_ne_top (k - 1); have hy_prev := hseq.h₂_ne_top (k - 1)
  have hcx_le : (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y (k - 1))) sx).toReal ≤
      ⟪u, sx⟫ - sppLinX f fx' (x (k - 1)) (y (k - 1)) u := by
    rw [sppLinX_def]
    exact sppDomSliceX_conjugate_le_affine
      (fenchelConjugate_sppDomSliceX_ne_bot ho (y (k - 1)) sx)
      (fenchelConjugate_sppDomSliceX_ne_top ho hy_prev sx) fun u' hu' ↦ by
        have h := ho.sppLinX_le hx_prev hy_prev hu'; rwa [sppLinX_def] at h
  have hcy_le : (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ (x (k - 1))) sy).toReal ≤
      ⟪v, sy⟫ + sppLinY f fy' (x (k - 1)) (y (k - 1)) v := by
    have h := sppDomSliceX_conjugate_le_affine (f := fun z u ↦ -f u z) (h₁ := h₂) (y := x (k - 1))
      (c := -f (x (k - 1)) (y (k - 1))) (s := sy) (x_prev := y (k - 1)) (u := v)
      (fenchelConjugate_sppDomSliceY_ne_bot ho (x (k - 1)) sy)
      (fenchelConjugate_sppDomSliceY_ne_top ho hx_prev sy) fun v' hv' ↦ by
        have hl := ho.le_sppLinY hx_prev hy_prev hv'
        rw [sppLinY_def] at hl; dsimp only [sy]; rw [inner_neg_left]; linarith
    rw [← sppDomSliceY_eq_swap] at h; rw [sppLinY_def]
    dsimp only [sy] at h; rw [inner_neg_left] at h; linarith
  have hinner : ⟪sk, w⟫ = ⟪u, sx⟫ + ⟪v, sy⟫ := by
    dsimp only [sk, w]; rw [WithLp.prod_inner_apply]
    simp only [real_inner_comm sx u, real_inner_comm sy v]
  have hz_prev : ‖z (k - 1) - w‖ ^ 2 / (2 * lam) =
      ‖x (k - 1) - u‖ ^ 2 / (2 * lam) + ‖y (k - 1) - v‖ ^ 2 / (2 * lam) := by
    dsimp only [z, w]; rw [toLp_sub_norm_sq_cs, add_div]
  have hz_curr : ‖z k - w‖ ^ 2 / (2 * lam) =
      ‖x k - u‖ ^ 2 / (2 * lam) + ‖y k - v‖ ^ 2 / (2 * lam) := by
    dsimp only [z, w]; rw [toLp_sub_norm_sq_cs, add_div]
  linarith [csSpp_step_x_le ho hseq hk hu, csSpp_step_y_le ho hseq hk hv]

/-- Shifted-slice conjugate recurrence: shifting the
partial slices to `(x_k, y_k)` (Erratum 2(b)) with domain-restricted conjugates (Erratum 2(a))
yields a uniform `16 \lambda M^2` step residual. -/
theorem csSpp_tech_h_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y)
    {k : ℕ} (hk : 1 ≤ k) {u : H₁} {v : H₂} (hu : h₁ u ≠ ⊤) (hv : h₂ v ≠ ⊤) :
    let sx := fx' (x (k - 1)) (y (k - 1))
    let sy := -fy' (x (k - 1)) (y (k - 1))
    let z := fun i ↦ WithLp.toLp 2 (x i, y i)
    let w := WithLp.toLp 2 (u, v)
    let sk := WithLp.toLp 2 (sx, sy)
    (h₁ (x k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y k)) sx).toReal -
        (h₁ u).toReal +
      (h₂ (y k)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ (x k)) sy).toReal -
        (h₂ v).toReal - ⟪sk, w⟫ ≤
      16 * lam * M ^ 2 + ‖z (k - 1) - w‖ ^ 2 / (2 * lam) - ‖z k - w‖ ^ 2 / (2 * lam) := by
  intro sx sy z w sk
  have hx_prev := hseq.h₁_ne_top (k - 1); have hy_prev := hseq.h₂_ne_top (k - 1)
  have hx_curr := hseq.h₁_ne_top k; have hy_curr := hseq.h₂_ne_top k
  have hdual := csSpp_dual_step_le ho hseq hk hu hv; dsimp only at hdual
  rw [toReal_sppPartialPrimal f (y (k - 1)) (ho.closedConvex_h₁.ne_bot (x k)) hx_curr,
    toReal_sppPartialDual f (x (k - 1)) (ho.closedConvex_h₂.ne_bot (y k)) hy_curr] at hdual
  have hcross : f (x (k - 1)) (y k) - f (x k) (y (k - 1)) ≤
      M * ‖x k - x (k - 1)‖ + M * ‖y k - y (k - 1)‖ := by
    have h1 := spp_lipschitz_x ho hx_curr hx_prev hy_curr; rw [norm_sub_rev] at h1
    linarith [(abs_le.mp (spp_lipschitz_y ho hx_curr hy_prev hy_curr)).2]
  linarith [sppDomSliceX_conjugate_lip ho hy_prev hy_curr sx,
    sppDomSliceY_conjugate_lip ho hx_prev hx_curr sy,
    two_mul_sub_sq_div_le hseq.lam_pos (2 * M) ‖x k - x (k - 1)‖,
    two_mul_sub_sq_div_le hseq.lam_pos (2 * M) ‖y k - y (k - 1)‖]

/-! ### Ergodic conjugate inequalities and envelope decompositions -/

/-- Primal ergodic conjugate inequality (`\label{lem:avg}`(a), first inequality). -/
theorem csSpp_avg_conjugate_x_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (sx : ℕ → H₁) {k : ℕ} (hk : 1 ≤ k) (hy : ∀ i ∈ Finset.Icc 1 k, h₂ (y i) ≠ ⊤) :
    (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (avgIcc y k))
        (avgIcc sx k)).toReal ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
        (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y i)) (sx i)).toReal :=
  sppDomSliceX_avg_conjugate_le_aux ho.closedConvex_h₂ (fun _ hu ↦ ho.concaveOn_y hu) sx hk hy
    (fenchelConjugate_sppDomSliceX_ne_bot ho) (fun _ ↦ fenchelConjugate_sppDomSliceX_ne_top ho)

/-- Dual ergodic conjugate inequality (`\label{lem:avg}`(a), second inequality). -/
theorem csSpp_avg_conjugate_y_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (sy : ℕ → H₂) {k : ℕ} (hk : 1 ≤ k) (hx : ∀ i ∈ Finset.Icc 1 k, h₁ (x i) ≠ ⊤) :
    (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ (avgIcc x k))
        (avgIcc sy k)).toReal ≤
      (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
        (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ (x i)) (sy i)).toReal :=
  sppDomSliceX_avg_conjugate_le_aux (f := fun v u ↦ -f u v) ho.closedConvex_h₁
    (fun _ hv ↦ (ho.convexOn_x hv).neg) sy hk hx
    (fenchelConjugate_sppDomSliceY_ne_bot ho) (fun _ ↦ fenchelConjugate_sppDomSliceY_ne_top ho)

end WithOracle

/-- Primal envelope conjugate upper bound (`\label{lem:avg}`(b), first inequality):
`\varphi(\bar x) \le h_1(\bar x) + (-f(\bar x, \cdot) + \delta_{\mathrm{dom}\,h_2})^*(\bar s^y)
+ h_2^*(-\bar s^y)`. -/
theorem csSpp_primalVal_le_conjugates (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    {xbar : H₁} (hxbar : h₁ xbar ≠ ⊤) (sy_bar : H₂) :
    sppPrimalVal f h₁ h₂ xbar ≤
      h₁ xbar + TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ xbar) sy_bar +
        TauCeti.fenchelConjugate (innerₗ H₂) h₂ (-sy_bar) := by
  rw [sppPrimalVal_def]; refine iSup₂_le fun v (hv : h₂ v ≠ ⊤) ↦ ?_
  have hfy₁ := TauCeti.sub_le_fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ xbar) v sy_bar
  rw [sppDomSliceY_of_ne_top f xbar hv, innerₗ_apply_apply, ← EReal.coe_sub, sub_neg_eq_add] at hfy₁
  have hfy₂ := TauCeti.sub_le_fenchelConjugate (innerₗ H₂) h₂ v (-sy_bar)
  rw [← EReal.coe_toReal hv (hh₂.ne_bot v), innerₗ_apply_apply, inner_neg_right,
    ← EReal.coe_sub] at hfy₂
  have hsum := add_le_add
    (add_le_add (EReal.coe_toReal hxbar (hh₁.ne_bot xbar)).le hfy₁) hfy₂
  rwa [← EReal.coe_add, ← EReal.coe_add, show (h₁ xbar).toReal + (⟪v, sy_bar⟫ + f xbar v) +
    (-(⟪v, sy_bar⟫) - (h₂ v).toReal) = sppObj f h₁ h₂ xbar v by rw [sppObj_def]; ring] at hsum

/-- Dual envelope conjugate upper bound (`\label{lem:avg}`(b), second inequality):
`-\psi(\bar y) \le h_2(\bar y) + (f(\cdot, \bar y) + \delta_{\mathrm{dom}\,h_1})^*(\bar s^x)
+ h_1^*(-\bar s^x)`. -/
theorem csSpp_neg_dualVal_le_conjugates (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    {ybar : H₂} (hybar : h₂ ybar ≠ ⊤) (sx_bar : H₁) :
    -sppDualVal f h₁ h₂ ybar ≤
      h₂ ybar + TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ ybar) sx_bar +
        TauCeti.fenchelConjugate (innerₗ H₁) h₁ (-sx_bar) := by
  have hprim := csSpp_primalVal_le_conjugates (fun v u ↦ -f u v) hh₂ hh₁ hybar sx_bar
  have hobj (u : H₁) : (-sppObj (fun v w ↦ -f w v) h₂ h₁ ybar u : ℝ) = sppObj f h₁ h₂ u ybar := by
    simp only [sppObj_def]; ring
  have heq : sppPrimalVal (fun v u ↦ -f u v) h₂ h₁ ybar = -sppDualVal f h₁ h₂ ybar := by
    rw [sppPrimalVal_def, sppDualVal_def]
    refine le_antisymm (iSup₂_le fun u hu ↦ EReal.le_neg_of_le_neg ?_)
      (EReal.neg_le_of_neg_le (le_iInf₂ fun u hu ↦ ?_))
    · rw [← EReal.coe_neg, hobj u]
      exact iInf₂_le (f := fun z (_ : z ∈ {u | h₁ u ≠ ⊤}) ↦ (sppObj f h₁ h₂ z ybar : EReal)) u hu
    · have hneg := EReal.neg_le_neg_iff.mpr <| le_iSup₂
        (f := fun z (_ : z ∈ {u | h₁ u ≠ ⊤}) ↦ (sppObj (fun v w ↦ -f w v) h₂ h₁ ybar z : EReal))
        u hu
      rwa [← EReal.coe_neg, hobj u] at hneg
  rwa [heq, show sppDomSliceY (fun v u ↦ -f u v) h₁ ybar = sppDomSliceX f h₁ ybar by
    ext u; simp only [sppDomSliceY_def, sppDomSliceX_def, neg_neg]] at hprim

/-! ### Ergodic primal-dual gap rate and iteration complexity -/

private lemma fenchelConjugate_le_coe_of_forall_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → EReal} (hh : IsClosedConvex h) {s : H} {c : ℝ}
    (hle : ∀ u, h u ≠ ⊤ → -(⟪u, s⟫) - (h u).toReal ≤ c) :
    TauCeti.fenchelConjugate (innerₗ H) h (-s) ≤ (c : EReal) :=
  TauCeti.fenchelConjugate_le (innerₗ H) fun u ↦ by
    rcases eq_or_ne (h u) ⊤ with hu | hu
    · rw [hu, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]; exact bot_le
    · rw [← EReal.coe_toReal hu (hh.ne_bot u), innerₗ_apply_apply, inner_neg_right,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]; exact hle u hu

section Complexity

variable {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
  {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D εbar lam : ℝ}
  {x₀ : H₁} {y₀ : H₂} {x : ℕ → H₁} {y : ℕ → H₂}

/-- Ergodic primal-dual gap rate and approximate saddle-point certificate for CS-SPP: for every
`k \ge 1`, `\varphi(\bar x_k) - \psi(\bar y_k) \le 16 \lambda M^2 + D^2 / (2 \lambda k)`. -/
theorem csSpp_gap_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y) {k : ℕ} (hk : 1 ≤ k) :
    sppPrimalVal f h₁ h₂ (avgIcc x k) - sppDualVal f h₁ h₂ (avgIcc y k) ≤
        ((16 * lam * M ^ 2 + D ^ 2 / (2 * lam * (k : ℝ)) : ℝ) : EReal) ∧
      IsEpsSaddlePoint f h₁ h₂ (16 * lam * M ^ 2 + D ^ 2 / (2 * lam * (k : ℝ)))
        (avgIcc x k) (avgIcc y k) := by
  have hh₁ := ho.closedConvex_h₁; have hh₂ := ho.closedConvex_h₂
  have hlam := hseq.lam_pos; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx_mem : ∀ i ∈ Finset.Icc 1 k, h₁ (x i) ≠ ⊤ := fun i _ ↦ hseq.h₁_ne_top i
  have hy_mem : ∀ i ∈ Finset.Icc 1 k, h₂ (y i) ≠ ⊤ := fun i _ ↦ hseq.h₂_ne_top i
  obtain ⟨hx_bar, hj_h₁⟩ := toReal_avgIcc_le hh₁.ne_bot hh₁.convex_epigraph hk hx_mem
  obtain ⟨hy_bar, hj_h₂⟩ := toReal_avgIcc_le hh₂.ne_bot hh₂.convex_epigraph hk hy_mem
  set sx : ℕ → H₁ := fun i ↦ fx' (x (i - 1)) (y (i - 1))
  set sy : ℕ → H₂ := fun i ↦ -fy' (x (i - 1)) (y (i - 1))
  set sx_bar := avgIcc sx k; set sy_bar := avgIcc sy k
  set xbar := avgIcc x k; set ybar := avgIcc y k
  set B := 16 * lam * M ^ 2 + D ^ 2 / (2 * lam * (k : ℝ))
  have hcx_avg := csSpp_avg_conjugate_x_le ho sx hk hy_mem
  have hcy_avg := csSpp_avg_conjugate_y_le ho sy hk hx_mem
  set cx_bar := (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ ybar) sx_bar).toReal
  set cy_bar := (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ xbar) sy_bar).toReal
  have hpt : ∀ u v, h₁ u ≠ ⊤ → h₂ v ≠ ⊤ →
      (h₁ xbar).toReal + cx_bar + (-(⟪u, sx_bar⟫) - (h₁ u).toReal) +
        (h₂ ybar).toReal + cy_bar + (-(⟪v, sy_bar⟫) - (h₂ v).toReal) ≤ B := by
    intro u v hu hv
    set z : ℕ → WithLp 2 (H₁ × H₂) := fun i ↦ WithLp.toLp 2 (x i, y i)
    set w := WithLp.toLp 2 (u, v)
    have hsum : ∑ i ∈ Finset.Icc 1 k, ((h₁ (x i)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H₁) (sppDomSliceX f h₁ (y i)) (sx i)).toReal -
          (h₁ u).toReal + (h₂ (y i)).toReal +
          (TauCeti.fenchelConjugate (innerₗ H₂) (sppDomSliceY f h₂ (x i)) (sy i)).toReal -
          (h₂ v).toReal - (⟪u, sx i⟫ + ⟪v, sy i⟫)) ≤
        ∑ i ∈ Finset.Icc 1 k,
          (16 * lam * M ^ 2 + (‖z (i - 1) - w‖ ^ 2 / (2 * lam) - ‖z i - w‖ ^ 2 / (2 * lam))) :=
      Finset.sum_le_sum fun i hi ↦ by
        have ht := csSpp_tech_h_le ho hseq (Finset.mem_Icc.mp hi).1 hu hv; dsimp only at ht
        have hinn : ⟪WithLp.toLp 2 (sx i, sy i), w⟫ = ⟪u, sx i⟫ + ⟪v, sy i⟫ := by
          dsimp only [w]; rw [WithLp.prod_inner_apply]
          simp only [real_inner_comm (sx i) u, real_inner_comm (sy i) v]
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      sum_Icc_sub_pred_cs (fun j ↦ ‖z j - w‖ ^ 2 / (2 * lam)) k] at hsum
    have hz0_div : ‖z 0 - w‖ ^ 2 / (2 * lam) ≤ D ^ 2 / (2 * lam) :=
      div_le_div_of_nonneg_right
        (by nlinarith [ho.diam_le (hseq.h₁_ne_top 0) hu (hseq.h₂_ne_top 0) hv,
          norm_nonneg (z 0 - w), ho.D_pos]) (by positivity)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans hsum (by linarith [div_nonneg (sq_nonneg ‖z k - w‖) (by positivity : 0 ≤ 2 * lam)] :
        (k : ℝ) * (16 * lam * M ^ 2) + (‖z 0 - w‖ ^ 2 / (2 * lam) - ‖z k - w‖ ^ 2 / (2 * lam)) ≤
        (k : ℝ) * (16 * lam * M ^ 2) + D ^ 2 / (2 * lam))) (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [one_div] at hcx_avg hcy_avg
    linarith [inv_mul_cancel_left₀ (ne_of_gt hk_pos) (h₁ u).toReal,
      inv_mul_cancel_left₀ (ne_of_gt hk_pos) (h₂ v).toReal,
      show (k : ℝ)⁻¹ * ((k : ℝ) * (16 * lam * M ^ 2) + D ^ 2 / (2 * lam)) = B by
        dsimp only [B]; field_simp [ne_of_gt hk_pos, ne_of_gt hlam],
      inner_avgIcc_right u sx k, inner_avgIcc_right v sy k]
  obtain ⟨v₀, hv₀⟩ := hh₂.exists_ne_top
  have hh₁_conj_top : TauCeti.fenchelConjugate (innerₗ H₁) h₁ (-sx_bar) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) <| fenchelConjugate_le_coe_of_forall_dom hh₁
      (c := B - ((h₁ xbar).toReal + cx_bar + (h₂ ybar).toReal + cy_bar +
        (-(⟪v₀, sy_bar⟫) - (h₂ v₀).toReal))) (fun u hu ↦ by linarith [hpt u v₀ hu hv₀])
  have hh₁_conj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H₁) hx_bar (-sx_bar)
  set c_h₁ := (TauCeti.fenchelConjugate (innerₗ H₁) h₁ (-sx_bar)).toReal
  have hh₂_conj := fenchelConjugate_le_coe_of_forall_dom hh₂ (s := sy_bar)
    (c := B - ((h₁ xbar).toReal + cx_bar + c_h₁ + (h₂ ybar).toReal + cy_bar)) fun v hv ↦ by
      have hc₁ := fenchelConjugate_le_coe_of_forall_dom hh₁ (s := sx_bar)
        (c := B - ((h₁ xbar).toReal + cx_bar + (h₂ ybar).toReal + cy_bar +
          (-(⟪v, sy_bar⟫) - (h₂ v).toReal))) (fun u hu ↦ by linarith [hpt u v hu hv])
      rw [← EReal.coe_toReal hh₁_conj_top hh₁_conj_bot, EReal.coe_le_coe_iff] at hc₁; linarith
  have hh₂_conj_top : TauCeti.fenchelConjugate (innerₗ H₂) h₂ (-sy_bar) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hh₂_conj
  have hh₂_conj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H₂) hy_bar (-sy_bar)
  have hh₂_r : (TauCeti.fenchelConjugate (innerₗ H₂) h₂ (-sy_bar)).toReal ≤
      B - ((h₁ xbar).toReal + cx_bar + c_h₁ + (h₂ ybar).toReal + cy_bar) := by
    rwa [← EReal.coe_toReal hh₂_conj_top hh₂_conj_bot, EReal.coe_le_coe_iff] at hh₂_conj
  have hgap : sppPrimalVal f h₁ h₂ xbar - sppDualVal f h₁ h₂ ybar ≤ (B : EReal) := by
    change sppPrimalVal f h₁ h₂ xbar + (-sppDualVal f h₁ h₂ ybar) ≤ (B : EReal)
    refine (add_le_add (csSpp_primalVal_le_conjugates f hh₁ hh₂ hx_bar sy_bar)
      (csSpp_neg_dualVal_le_conjugates f hh₁ hh₂ hy_bar sx_bar)).trans ?_
    rw [← EReal.coe_toReal hx_bar (hh₁.ne_bot xbar), ← EReal.coe_toReal hy_bar (hh₂.ne_bot ybar),
      ← EReal.coe_toReal (fenchelConjugate_sppDomSliceY_ne_top ho hx_bar sy_bar)
        (fenchelConjugate_sppDomSliceY_ne_bot ho xbar sy_bar),
      ← EReal.coe_toReal (fenchelConjugate_sppDomSliceX_ne_top ho hy_bar sx_bar)
        (fenchelConjugate_sppDomSliceX_ne_bot ho ybar sx_bar),
      ← EReal.coe_toReal hh₂_conj_top hh₂_conj_bot, ← EReal.coe_toReal hh₁_conj_top hh₁_conj_bot]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  exact ⟨hgap, (isEpsSaddlePoint_iff hh₁ hh₂ hx_bar hy_bar).mpr hgap⟩

/-- Gap rate for CS-SPP under `\lambda = \bar\varepsilon / (32 M^2)` (`\label{thm:cs-spp}`,
correcting the line 2048 typo `64 D^2 / (\bar\varepsilon k)` to `16 M^2 D^2 / (\bar\varepsilon k)`
in Erratum 4). -/
theorem csSpp_complexity_rate (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hεbar : 0 < εbar)
    (hlam_eq : lam = εbar / (32 * M ^ 2))
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y) {k : ℕ} (hk : 1 ≤ k) :
    sppPrimalVal f h₁ h₂ (avgIcc x k) - sppDualVal f h₁ h₂ (avgIcc y k) ≤
      ((εbar / 2 + 16 * M ^ 2 * D ^ 2 / (εbar * (k : ℝ)) : ℝ) : EReal) := by
  have hM := ho.M_pos; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgap := (csSpp_gap_le ho hseq hk).1
  rwa [show 16 * lam * M ^ 2 + D ^ 2 / (2 * lam * (k : ℝ)) =
      εbar / 2 + 16 * M ^ 2 * D ^ 2 / (εbar * (k : ℝ)) by
    rw [hlam_eq]; field_simp [ne_of_gt hM, ne_of_gt hεbar, ne_of_gt hk_pos]; ring] at hgap

/-- Unconditional iteration complexity of CS-SPP: for all
`M, D, \bar\varepsilon > 0`, `k = \max(1, \lceil 32 M^2 D^2 / \bar\varepsilon^2 \rceil)` yields a
`\bar\varepsilon`-saddle point with `k \le \max(1, 32 M^2 D^2 / \bar\varepsilon^2 + 1)`. -/
theorem csSpp_complexity_general (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hεbar : 0 < εbar)
    (hlam_eq : lam = εbar / (32 * M ^ 2))
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y) :
    let k := max 1 ⌈32 * M ^ 2 * D ^ 2 / εbar ^ 2⌉₊
    1 ≤ k ∧ (k : ℝ) ≤ max 1 (32 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) ∧
      IsEpsSaddlePoint f h₁ h₂ εbar (avgIcc x k) (avgIcc y k) := by
  intro k
  have hM := ho.M_pos; have hD := ho.D_pos; have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ceil : 32 * M ^ 2 * D ^ 2 / εbar ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hk_ub : (k : ℝ) ≤ max 1 (32 * M ^ 2 * D ^ 2 / εbar ^ 2 + 1) := by
    dsimp only [k]; rw [Nat.cast_max, Nat.cast_one]
    exact max_le_max le_rfl (Nat.ceil_lt_add_one (by positivity)).le
  have hx_bar := avgIcc_mem_of_convex ho.closedConvex_h₁.convex_dom hk1 fun i _ ↦ hseq.h₁_ne_top i
  have hy_bar := avgIcc_mem_of_convex ho.closedConvex_h₂.convex_dom hk1 fun i _ ↦ hseq.h₂_ne_top i
  have hdiv : 16 * M ^ 2 * D ^ 2 / (εbar * (k : ℝ)) ≤ εbar / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (by positivity : 0 < εbar ^ 2)).mp hk_ceil]
  exact ⟨hk1, hk_ub, (isEpsSaddlePoint_iff ho.closedConvex_h₁ ho.closedConvex_h₂ hx_bar hy_bar).mpr
    ((csSpp_complexity_rate ho hεbar hlam_eq hseq hk1).trans (EReal.coe_le_coe_iff.mpr
      (by linarith)))⟩

/-- Complexity bound of Theorem `\label{thm:cs-spp}` in the non-trivial regime
`1 \le 128 M^2 D^2 / \bar\varepsilon^2`. -/
theorem csSpp_complexity_exact (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hεbar : 0 < εbar)
    (hlam_eq : lam = εbar / (32 * M ^ 2))
    (hseq : IsCsSppSequence f h₁ h₂ fx' fy' lam x₀ y₀ x y)
    (hR : 1 ≤ 128 * M ^ 2 * D ^ 2 / εbar ^ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 128 * M ^ 2 * D ^ 2 / εbar ^ 2 ∧
      IsEpsSaddlePoint f h₁ h₂ εbar (avgIcc x k) (avgIcc y k) := by
  have hgen := csSpp_complexity_general ho hεbar hlam_eq hseq; dsimp only at hgen
  set k := max 1 ⌈32 * M ^ 2 * D ^ 2 / εbar ^ 2⌉₊
  refine ⟨k, hgen.1, ?_, hgen.2.2⟩
  rcases le_or_gt (32 * M ^ 2 * D ^ 2 / εbar ^ 2) 1 with hle1 | hgt1
  · have hk1 : k = 1 := max_eq_left (Nat.ceil_le.mpr (by rwa [Nat.cast_one]))
    simpa [hk1] using hR
  · exact hgen.2.1.trans (max_le hR (by
      linarith [show 128 * M ^ 2 * D ^ 2 / εbar ^ 2 = 4 * (32 * M ^ 2 * D ^ 2 / εbar ^ 2) by ring]))

end Complexity

end CsSpp

end Papers.arxiv_2412_00585
