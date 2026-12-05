module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.AsplundEnvelope
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Sections 2.1–2.3: Envelope Smooth Approximations Satisfying Assumption 1

This module formalizes Subsections 2.1–2.3 of Chorobura and Necoara, *Coordinate descent methods
beyond smoothness and separability* (`arXiv:2401.04640`), verifying that three envelope smoothing
constructions satisfy `IsSmoothApprox` (Assumption 1, `ass1`); Subsection 2.4 (Nesterov's
smoothing) is formalized in `Papers/arxiv_2401_04640/NesterovSmoothing.lean`:

1. **Moreau envelope** (Section 2.1, `sec:Moreau`): `TauCeti.moreauEnvelope` and
   `TauCeti.proximalMap` for proper lower semicontinuous convex `F : Euc n → EReal`, with
   minimum/minimizer preservation (`eq:30`), `B = prox_{γ F}`, `C = id`, `D = 0`, and block
   Lipschitz constants `L_i = γ⁻¹`.
2. **Forward-Backward envelope** (Section 2.2, `sec:Forward-Backward`): `fbProx`, `fbEnvelope`,
   variational attainment (`eq:FBE2`) matching `VariationalAnalysis.forwardBackwardEnvelope`,
   A.1–A.2 for general `L`-smooth `f` (`eq:31`, `eq:32`), and full A.1–A.4 verification for
   quadratic `f(x) = (1/2) ⟪A x, x⟫ + ⟪b, x⟫` (`eq:1`, `eq:gradquad`) with block Lipschitz
   constants `L_i = ‖U_i^T (I - γ A) U_i‖ / γ`.
3. **Douglas-Rachford envelope** (Section 2.3, `sec:Douglas-Rachford`): `drEnvelope`, exact
   reduction `drEnvelope f ψ γ x = fbEnvelope f ψ γ (prox_{γ f} x)`, inverse operator
   `H = (I + γ A)⁻¹`, proximal formula for quadratic `f`, and full A.1–A.4 verification with
   both the sharp block Lipschitz constants `‖U_i^T (P + P^2) U_i‖ / (2 γ)` and the paper's
   `‖U_i^T (P + P^2) U_i‖ / γ` where `P = 2 H - I`.

## Source correspondence

- `Revision1-COAP.tex`, Sections 2.1–2.3, lines 342–498:
  - Subsection 2.1 (`sec:Moreau`, lines 342–388): `FStar_le_moreauEnvelope`,
    `moreauEnvelope_sandwich`, `moreauEnvelope_eq_min_and_minimizers`,
    `hasBlockLipschitzGradOn_moreauEnvelope`, `isSmoothApprox_moreauEnvelope`.
  - Subsection 2.2 (`sec:Forward-Backward`, lines 391–450): `fbProx`, `fbEnvelope`,
    `fbEnvelope_eq_min_obj`, `fbEnvelope_ge_apply_fbProx_add`, `fbEnvelope_sandwich`,
    `fbEnvelope_minimizers_subset`, `fbEnvelope_minimizers_eq`, `quadFun`,
    `hasGradientAt_quadFun`, `gradient_quadFun`, `hasLipschitzGrad_quadFun`, `convexOn_quadFun`,
    `fbEnvelope_quad_eq_infConv`, `convexOn_fbEnvelope_quad`, `hasGradientAt_fbEnvelope_quad`,
    `hasBlockLipschitzGradOn_fbEnvelope_quad`, `isSmoothApprox_fbEnvelope_quad`.
  - Subsection 2.3 (`sec:Douglas-Rachford`, lines 452–498): `drEnvelope`,
    `drEnvelope_eq_fbEnvelope_comp_prox`, `drInvOp`, `proximalMap_quadFun`,
    `drEnvelope_quad_minimizers`, `drEnvelope_quad_sandwich`, `convexOn_drEnvelope_quad`,
    `hasGradientAt_drEnvelope_quad`, `hasBlockLipschitzGradOn_drEnvelope_quad`,
    `hasBlockLipschitzGradOn_drEnvelope_quad_paper`, `isSmoothApprox_drEnvelope_quad`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped NNReal RealInnerProductSpace BigOperators

/-! ### Internal algebraic and convex-analytic helpers -/

private lemma convex_epigraph_coe_of_convexOn {n : ℕ} {f : Euc n → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : Euc n × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hconv := hf.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma psd_inner_sq_le {n : ℕ} {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫) (x y : Euc n) :
    ⟪A x, y⟫ ^ 2 ≤ ⟪A x, x⟫ * ⟪A y, y⟫ := by
  have hquad : ∀ t : ℝ, 0 ≤ ⟪A x, x⟫ + 2 * t * ⟪A x, y⟫ + t ^ 2 * ⟪A y, y⟫ := fun t ↦ by
    have h0 := hApsd (x + t • y)
    have hexp : ⟪A (x + t • y), x + t • y⟫ =
        ⟪A x, x⟫ + 2 * t * ⟪A x, y⟫ + t ^ 2 * ⟪A y, y⟫ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [hAsym y x, real_inner_comm y (A x)]; ring
    linarith
  rcases (hApsd y).eq_or_lt with hy0 | hypos
  · have hxy0 : ⟪A x, y⟫ = 0 := by
      by_contra hne
      have hval := hquad (-(⟪A x, x⟫ + 1) / (2 * ⟪A x, y⟫))
      rw [← hy0, mul_zero, add_zero] at hval
      have hsimp : 2 * (-(⟪A x, x⟫ + 1) / (2 * ⟪A x, y⟫)) * ⟪A x, y⟫ = -(⟪A x, x⟫ + 1) := by
        field_simp [hne]
      linarith
    rw [hxy0, ← hy0]; norm_num
  · have hval := mul_nonneg (hquad (-⟪A x, y⟫ / ⟪A y, y⟫)) hypos.le
    have hsimp : (⟪A x, x⟫ + 2 * (-⟪A x, y⟫ / ⟪A y, y⟫) * ⟪A x, y⟫ +
        (-⟪A x, y⟫ / ⟪A y, y⟫) ^ 2 * ⟪A y, y⟫) * ⟪A y, y⟫ =
        ⟪A x, x⟫ * ⟪A y, y⟫ - ⟪A x, y⟫ ^ 2 := by field_simp [hypos.ne']; ring
    linarith

private lemma norm_apply_le_of_psd_bound {n : ℕ} {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (x : Euc n) :
    ‖A x‖ ≤ L * ‖x‖ := by
  have hcs := psd_inner_sq_le hAsym hApsd x (A x)
  rw [real_inner_self_eq_norm_sq] at hcs
  have h1 : ⟪A x, x⟫ * ⟪A (A x), A x⟫ ≤ (L * ‖x‖ ^ 2) * (L * ‖A x‖ ^ 2) :=
    mul_le_mul (hAL x) (hAL (A x)) (hApsd (A x)) (mul_nonneg hL (sq_nonneg _))
  by_cases h0 : ‖A x‖ = 0
  · rw [h0]; exact mul_nonneg hL (norm_nonneg x)
  · have hpos : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have hsq : ‖A x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (A x), mul_nonneg hL (norm_nonneg x)]

private lemma symm_id_sub_smul {n : ℕ} {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (γ : ℝ) (u v : Euc n) :
    ⟪(ContinuousLinearMap.id ℝ (Euc n) - γ • A) u, v⟫ =
      ⟪u, (ContinuousLinearMap.id ℝ (Euc n) - γ • A) v⟫ := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, hAsym u v]

private lemma posDef_id_sub_smul {n : ℕ} {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) {γ : ℝ} (hγ : 0 ≤ γ) (v : Euc n) :
    (1 - γ * L) * ‖v‖ ^ 2 ≤ ⟪(ContinuousLinearMap.id ℝ (Euc n) - γ • A) v, v⟫ := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  linarith [mul_le_mul_of_nonneg_left (hAL v) hγ]

private lemma block_opNorm_pos_of_posDef {n N : ℕ} (P : BlockPartition n N)
    {M : Euc n →L[ℝ] Euc n} {c : ℝ} (hc : 0 < c)
    (hM : ∀ v : Euc n, c * ‖v‖ ^ 2 ≤ ⟪M v, v⟫) {i : Fin N} (hdim : 0 < P.blockDim i) :
    0 < ‖(P.proj i).comp (M.comp (P.embed i).toContinuousLinearMap)‖ := by
  let e : Euc (P.blockDim i) := EuclideanSpace.single ⟨0, hdim⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let Mi := (P.proj i).comp (M.comp (P.embed i).toContinuousLinearMap)
  have h1 : c ≤ ⟪Mi e, e⟫ := by
    have hv := hM (P.embed i e)
    rw [P.norm_embed, he_norm, one_pow, mul_one] at hv
    have hin : ⟪Mi e, e⟫ = ⟪M (P.embed i e), P.embed i e⟫ := (P.inner_embed_right i _ e).symm
    linarith
  have h2 : ⟪Mi e, e⟫ ≤ ‖Mi‖ := by
    calc ⟪Mi e, e⟫ ≤ ‖Mi e‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ (‖Mi‖ * ‖e‖) * ‖e‖ := mul_le_mul_of_nonneg_right (Mi.le_opNorm e) (norm_nonneg e)
      _ = ‖Mi‖ := by rw [he_norm]; ring
  linarith

private lemma quad_form_convex_comb_le {n : ℕ} {M : Euc n →L[ℝ] Euc n}
    (hMsym : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (hMpsd : ∀ v, 0 ≤ ⟪M v, v⟫)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (v₁ v₂ : Euc n) :
    ⟪M (a • v₁ + b • v₂), a • v₁ + b • v₂⟫ ≤ a * ⟪M v₁, v₁⟫ + b * ⟪M v₂, v₂⟫ := by
  have hexp : a * ⟪M v₁, v₁⟫ + b * ⟪M v₂, v₂⟫ - ⟪M (a • v₁ + b • v₂), a • v₁ + b • v₂⟫ =
      a * b * ⟪M (v₁ - v₂), v₁ - v₂⟫ := by
    rw [map_add, map_smul, map_smul, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    rw [hMsym v₂ v₁, real_inner_comm v₂ (M v₁)]
    have ha' : a = 1 - b := by linarith
    subst ha'; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (hMpsd (v₁ - v₂))]

private lemma hasGradientAt_add_euc {n : ℕ} {f g : Euc n → ℝ} {gf gg x : Euc n}
    (hf : HasGradientAt f gf x) (hg : HasGradientAt g gg x) :
    HasGradientAt (fun z ↦ f z + g z) (gf + gg) x := by
  have h : HasFDerivAt (fun z ↦ f z + g z)
      (InnerProductSpace.toDual ℝ (Euc n) gf + InnerProductSpace.toDual ℝ (Euc n) gg) x :=
    hf.add hg
  rw [← map_add] at h
  exact h

/-! ### Section 2.1: Moreau envelope (`sec:Moreau`) -/

section MoreauEnvelope

variable {n N : ℕ}

/-- Any global lower bound `FStar` of `F` is also a lower bound of its Moreau envelope. -/
theorem FStar_le_moreauEnvelope {F : Euc n → EReal} {FStar : ℝ} {γ : NNReal}
    (hF_prop : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : Euc n × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F) (hγ : 0 < γ)
    (hFStar_le : ∀ x, (FStar : EReal) ≤ F x) (x : Euc n) :
    FStar ≤ TauCeti.moreauEnvelope F γ x := by
  have hp_top := TauCeti.apply_proximalMap_ne_top hF_prop hF_conv hF_lsc hγ x
  have hFp : FStar ≤ (F (TauCeti.proximalMap F γ x)).toReal := by
    have hle := hFStar_le (TauCeti.proximalMap F γ x)
    rwa [← EReal.coe_toReal hp_top (hF_prop.ne_bot _), EReal.coe_le_coe_iff] at hle
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hF_prop hF_conv hF_lsc hγ x]
  linarith [show 0 ≤ ‖x - TauCeti.proximalMap F γ x‖ ^ 2 / (2 * (γ : ℝ)) by positivity]

/-- Sandwich inequality (A.2) for the Moreau envelope: `F (prox_{γ F}(x)) ≤ F_γ(x) ≤ F(x)`. -/
theorem moreauEnvelope_sandwich {F : Euc n → EReal} {γ : NNReal}
    (hF_prop : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : Euc n × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F) (hγ : 0 < γ) (x : Euc n) :
    F (TauCeti.proximalMap F γ x) ≤ ((TauCeti.moreauEnvelope F γ x : ℝ) : EReal) ∧
      ((TauCeti.moreauEnvelope F γ x : ℝ) : EReal) ≤ F x := by
  constructor
  · have hp_top := TauCeti.apply_proximalMap_ne_top hF_prop hF_conv hF_lsc hγ x
    rw [← EReal.coe_toReal hp_top (hF_prop.ne_bot _), EReal.coe_le_coe_iff,
      TauCeti.moreauEnvelope_eq_toReal_add_div hF_prop hF_conv hF_lsc hγ x]
    linarith [show 0 ≤ ‖x - TauCeti.proximalMap F γ x‖ ^ 2 / (2 * (γ : ℝ)) by positivity]
  · rcases eq_or_ne (F x) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · rw [← EReal.coe_toReal hne (hF_prop.ne_bot x), EReal.coe_le_coe_iff]
      simpa using TauCeti.moreauEnvelope_le_toReal_add_div hF_prop hF_conv hF_lsc hγ x hne

/-- Section 2.1, A.1 (`eq:30`): the Moreau envelope preserves the minimum value and exact
minimizer set of a proper closed convex function `F`. -/
theorem moreauEnvelope_eq_min_and_minimizers {F : Euc n → EReal} {FStar : ℝ} {γ : NNReal}
    (hF_prop : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : Euc n × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F) (hγ : 0 < γ)
    (hFStar_le : ∀ x, (FStar : EReal) ≤ F x) (hFStar_att : ∃ x₀, F x₀ = (FStar : EReal)) :
    (∀ x, FStar ≤ TauCeti.moreauEnvelope F γ x) ∧
      erealMinimizers F = minimizers (TauCeti.moreauEnvelope F γ) ∧
      ∀ xStar ∈ erealMinimizers F, TauCeti.moreauEnvelope F γ xStar = FStar := by
  have hge := FStar_le_moreauEnvelope hF_prop hF_conv hF_lsc hγ hFStar_le
  have hval : ∀ xStar ∈ erealMinimizers F, TauCeti.moreauEnvelope F γ xStar = FStar := by
    intro xStar hxStar
    obtain ⟨x₀, hx₀⟩ := hFStar_att
    have hFx : F xStar = (FStar : EReal) :=
      le_antisymm (hx₀ ▸ hxStar x₀) (hFStar_le xStar)
    have hle : TauCeti.moreauEnvelope F γ xStar ≤ FStar := by
      have hsand := (moreauEnvelope_sandwich hF_prop hF_conv hF_lsc hγ xStar).2
      rwa [hFx, EReal.coe_le_coe_iff] at hsand
    exact le_antisymm hle (hge xStar)
  refine ⟨hge, ?_, hval⟩
  ext x
  refine ⟨fun hx y _ ↦ by rw [hval x hx]; exact hge y, fun hx ↦ ?_⟩
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set p := TauCeti.proximalMap F γ x
  have heq := TauCeti.moreauEnvelope_eq_toReal_add_div hF_prop hF_conv hF_lsc hγ x
  have hp_top : F p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hF_prop hF_conv hF_lsc hγ x
  have hle_p : TauCeti.moreauEnvelope F γ p ≤ (F p).toReal := by
    simpa using TauCeti.moreauEnvelope_le_toReal_add_div hF_prop hF_conv hF_lsc hγ p hp_top
  have hmin_p : TauCeti.moreauEnvelope F γ x ≤ TauCeti.moreauEnvelope F γ p := hx (Set.mem_univ p)
  have hsq0 : ‖x - p‖ ^ 2 / (2 * (γ : ℝ)) ≤ 0 := by linarith
  have hsq' : ‖x - p‖ ^ 2 ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hsq0 (by positivity : (0 : ℝ) ≤ 2 * (γ : ℝ))
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hpx : p = x := (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - p)]))).symm
  exact (TauCeti.proximalMap_eq_self_iff_forall_le hF_prop hF_conv hF_lsc hγ x).1 hpx

/-- Section 2.1, A.3: `∇ (TauCeti.moreauEnvelope F γ)` is block coordinate-wise Lipschitz on
`ℝ^n` with constants `L_i = γ⁻¹`. -/
theorem hasBlockLipschitzGradOn_moreauEnvelope (P : BlockPartition n N) {F : Euc n → EReal}
    {γ : NNReal} (hF_prop : TauCeti.IsProper F)
    (hF_conv : Convex ℝ {p : Euc n × ℝ | F p.1 ≤ p.2}) (hF_lsc : LowerSemicontinuous F)
    (hγ : 0 < γ) :
    P.HasBlockLipschitzGradOn Set.univ (TauCeti.moreauEnvelope F γ) (fun _ ↦ (γ : ℝ)⁻¹) := by
  refine ⟨fun _ ↦ inv_pos.2 (NNReal.coe_pos.2 hγ),
    TauCeti.differentiable_moreauEnvelope hF_prop hF_conv hF_lsc hγ, fun i x h _ _ ↦ ?_⟩
  have hlip := (TauCeti.lipschitzWith_gradient_moreauEnvelope hF_prop hF_conv hF_lsc hγ).dist_le_mul
    (x + P.embed i h) x
  simp only [dist_eq_norm, add_sub_cancel_left, P.norm_embed, NNReal.coe_inv] at hlip
  exact (P.norm_proj_le i _).trans hlip

/-- Section 2.1 (`sec:Moreau`): full verification of Assumption 1 (`IsSmoothApprox`) for the
Moreau envelope with `B = prox_{γ F}`, `C = id`, `D = 0`, and `L_i = γ⁻¹`. -/
theorem isSmoothApprox_moreauEnvelope (P : BlockPartition n N) {F : Euc n → EReal} {FStar : ℝ}
    {γ : NNReal} (hF_prop : TauCeti.IsProper F)
    (hF_conv : Convex ℝ {p : Euc n × ℝ | F p.1 ≤ p.2}) (hF_lsc : LowerSemicontinuous F)
    (hγ : 0 < γ) (hFStar_le : ∀ x, (FStar : EReal) ≤ F x) :
    IsSmoothApprox P F FStar (TauCeti.moreauEnvelope F γ) FStar (γ : ℝ)
      (TauCeti.proximalMap F γ) id 0 (fun _ ↦ (γ : ℝ)⁻¹) where
  gamma_pos := NNReal.coe_pos.2 hγ
  ne_bot := hF_prop.ne_bot
  FStar_le := hFStar_le
  FγStar_le := FStar_le_moreauEnvelope hF_prop hF_conv hF_lsc hγ hFStar_le
  opt_le := le_rfl
  D_nonneg := le_rfl
  lower_bound x := by simpa using (moreauEnvelope_sandwich hF_prop hF_conv hF_lsc hγ x).1
  upper_bound x := (moreauEnvelope_sandwich hF_prop hF_conv hF_lsc hγ x).2
  block_lip := hasBlockLipschitzGradOn_moreauEnvelope P hF_prop hF_conv hF_lsc hγ
  convex := TauCeti.convexOn_moreauEnvelope hF_prop hF_conv hF_lsc hγ

end MoreauEnvelope

/-! ### Section 2.2: Forward-Backward envelope (`sec:Forward-Backward`) -/

section ForwardBackwardEnvelope

variable {n N : ℕ}

/-- Forward-backward proximal operator `B(x) = prox_{γ ψ}(x - γ ∇f(x))` (`sec:Forward-Backward`). -/
noncomputable def fbProx (f : Euc n → ℝ) (ψ : Euc n → EReal) (γ : NNReal) (x : Euc n) : Euc n :=
  TauCeti.proximalMap ψ γ (x - (γ : ℝ) • gradient f x)

/-- Forward-backward envelope (`eq:FBE1`):
`F_γ(x) = f(x) - (γ / 2) ‖∇f(x)‖^2 + ψ^γ(x - γ ∇f(x))`. -/
noncomputable def fbEnvelope (f : Euc n → ℝ) (ψ : Euc n → EReal) (γ : NNReal) (x : Euc n) : ℝ :=
  f x - ((γ : ℝ) / 2) * ‖gradient f x‖ ^ 2 +
    TauCeti.moreauEnvelope ψ γ (x - (γ : ℝ) • gradient f x)

private lemma fb_quad_complete_square (f : Euc n → ℝ) {γ : NNReal} (hγ : 0 < γ) (x u : Euc n) :
    f x - ((γ : ℝ) / 2) * ‖gradient f x‖ ^ 2 +
        ‖(x - (γ : ℝ) • gradient f x) - u‖ ^ 2 / (2 * (γ : ℝ)) =
      f x + ⟪gradient f x, u - x⟫ + ‖u - x‖ ^ 2 / (2 * (γ : ℝ)) := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  have hnorm : ‖(x - (γ : ℝ) • gradient f x) - u‖ ^ 2 =
      ‖u - x‖ ^ 2 + 2 * (γ : ℝ) * ⟪gradient f x, u - x⟫ +
        (γ : ℝ) ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [show (x - (γ : ℝ) • gradient f x) - u = -(u - x + (γ : ℝ) • gradient f x) by abel,
      norm_neg, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (NNReal.coe_nonneg γ), mul_pow, real_inner_comm]
    ring
  rw [hnorm]; field_simp [hγ_ne]; ring

/-- Variational characterization (`eq:FBE2`) of `fbEnvelope`: it equals the minimum over `u` of
`f(x) + ⟪∇f(x), u - x⟫ + ‖u - x‖^2 / (2γ) + ψ(u)`, attained at `fbProx f ψ γ x`, and coincides
with `VariationalAnalysis.forwardBackwardEnvelope`. -/
theorem fbEnvelope_eq_min_obj (f : Euc n → ℝ) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (x : Euc n) :
    ψ (fbProx f ψ γ x) ≠ ⊤ ∧
      ((fbEnvelope f ψ γ x : ℝ) : EReal) =
        ((f x + ⟪gradient f x, fbProx f ψ γ x - x⟫ +
            ‖fbProx f ψ γ x - x‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) + ψ (fbProx f ψ γ x) ∧
      (∀ u : Euc n, ((fbEnvelope f ψ γ x : ℝ) : EReal) ≤
        ((f x + ⟪gradient f x, u - x⟫ + ‖u - x‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) + ψ u) ∧
      ((fbEnvelope f ψ γ x : ℝ) : EReal) =
        VariationalAnalysis.forwardBackwardEnvelope f ψ (γ : ℝ) x ∧
      fbEnvelope f ψ γ x =
        (VariationalAnalysis.forwardBackwardEnvelope f ψ (γ : ℝ) x).toReal := by
  set y := x - (γ : ℝ) • gradient f x
  have hp_top : ψ (fbProx f ψ γ x) ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hψ_prop hψ_conv hψ_lsc hγ y
  have hatt : ((fbEnvelope f ψ γ x : ℝ) : EReal) =
      ((f x + ⟪gradient f x, fbProx f ψ γ x - x⟫ +
          ‖fbProx f ψ γ x - x‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) + ψ (fbProx f ψ γ x) := by
    rw [← EReal.coe_toReal hp_top (hψ_prop.ne_bot _), ← EReal.coe_add, EReal.coe_eq_coe_iff]
    unfold fbEnvelope
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hψ_prop hψ_conv hψ_lsc hγ y]
    change f x - (γ : ℝ) / 2 * ‖gradient f x‖ ^ 2 +
        ((ψ (fbProx f ψ γ x)).toReal + ‖y - fbProx f ψ γ x‖ ^ 2 / (2 * (γ : ℝ))) = _
    linarith [fb_quad_complete_square f hγ x (fbProx f ψ γ x)]
  have hle : ∀ u : Euc n, ((fbEnvelope f ψ γ x : ℝ) : EReal) ≤
      ((f x + ⟪gradient f x, u - x⟫ + ‖u - x‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) + ψ u := fun u ↦ by
    rcases eq_or_ne (ψ u) ⊤ with htop | hne
    · rw [htop, EReal.coe_add_top]; exact le_top
    · rw [← EReal.coe_toReal hne (hψ_prop.ne_bot u), ← EReal.coe_add, EReal.coe_le_coe_iff]
      unfold fbEnvelope
      have hm := TauCeti.moreauEnvelope_le_toReal_add_div hψ_prop hψ_conv hψ_lsc hγ y hne
      linarith [fb_quad_complete_square f hγ x u]
  have hfbe : ((fbEnvelope f ψ γ x : ℝ) : EReal) =
      VariationalAnalysis.forwardBackwardEnvelope f ψ (γ : ℝ) x :=
    le_antisymm (VariationalAnalysis.le_forwardBackwardEnvelope_iff.2 hle)
      (hatt ▸ VariationalAnalysis.forwardBackwardEnvelope_le f ψ (γ : ℝ) x (fbProx f ψ γ x))
  exact ⟨hp_top, hatt, hle, hfbe, by rw [← hfbe, EReal.toReal_coe]⟩

/-- Sharp quadratic descent lower bound for the forward-backward envelope of an `L`-smooth `f`:
`F(fbProx x) + ((1 - γ L) / (2 γ)) ‖fbProx x - x‖^2 ≤ fbEnvelope f ψ γ x`. -/
theorem fbEnvelope_ge_apply_fbProx_add {L : ℝ} {f : Euc n → ℝ} {ψ : Euc n → EReal} {γ : NNReal}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (x : Euc n) :
    ((f (fbProx f ψ γ x) : EReal) + ψ (fbProx f ψ γ x)) +
        ((((1 - (γ : ℝ) * L) / (2 * (γ : ℝ))) * ‖fbProx f ψ γ x - x‖ ^ 2 : ℝ) : EReal) ≤
      ((fbEnvelope f ψ γ x : ℝ) : EReal) := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  obtain ⟨hp_top, hatt, -, -, -⟩ := fbEnvelope_eq_min_obj f hψ_prop hψ_conv hψ_lsc hγ x
  set u := fbProx f ψ γ x
  rw [hatt, ← EReal.coe_toReal hp_top (hψ_prop.ne_bot u), ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hdesc := hf.apply_le_add_inner_add_div_norm_sq x u
  have hcoeff : ‖u - x‖ ^ 2 / (2 * (γ : ℝ)) - L / 2 * ‖u - x‖ ^ 2 =
      ((1 - (γ : ℝ) * L) / (2 * (γ : ℝ))) * ‖u - x‖ ^ 2 := by field_simp [hγ_ne]
  linarith

/-- Section 2.2, A.2: for `L`-smooth `f`, proper closed convex `ψ`, and `γ L ≤ 1`,
`F(fbProx x) ≤ fbEnvelope f ψ γ x ≤ F(x)`. -/
theorem fbEnvelope_sandwich {L : ℝ} {f : Euc n → ℝ} {ψ : Euc n → EReal} {γ : NNReal}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L ≤ 1) (x : Euc n) :
    ((f (fbProx f ψ γ x) : EReal) + ψ (fbProx f ψ γ x)) ≤ ((fbEnvelope f ψ γ x : ℝ) : EReal) ∧
      ((fbEnvelope f ψ γ x : ℝ) : EReal) ≤ ((f x : EReal) + ψ x) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  constructor
  · have hnn : (0 : EReal) ≤
        ((((1 - (γ : ℝ) * L) / (2 * (γ : ℝ))) * ‖fbProx f ψ γ x - x‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
    exact (le_add_of_nonneg_right hnn).trans
      (fbEnvelope_ge_apply_fbProx_add hf hψ_prop hψ_conv hψ_lsc hγ x)
  · simpa using (fbEnvelope_eq_min_obj f hψ_prop hψ_conv hψ_lsc hγ x).2.2.1 x

/-- Section 2.2, A.1 (`eq:31`): for `γ L ≤ 1`, global minimizers of `F = f + ψ` minimize
`fbEnvelope f ψ γ`, and every global lower bound `FStar` of `F` bounds `fbEnvelope f ψ γ` below. -/
theorem fbEnvelope_minimizers_subset {L FStar : ℝ} {f : Euc n → ℝ} {ψ : Euc n → EReal}
    {γ : NNReal} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L ≤ 1)
    (hFStar_le : ∀ x, (FStar : EReal) ≤ (f x : EReal) + ψ x) :
    erealMinimizers (fun x ↦ (f x : EReal) + ψ x) ⊆ minimizers (fbEnvelope f ψ γ) ∧
      ∀ x, FStar ≤ fbEnvelope f ψ γ x := by
  refine ⟨fun xStar hxStar y _ ↦ ?_, fun x ↦ EReal.coe_le_coe_iff.1 <|
    (hFStar_le (fbProx f ψ γ x)).trans (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL x).1⟩
  have hsand_x := fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL xStar
  have hsand_y := fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL y
  exact EReal.coe_le_coe_iff.1 (hsand_x.2.trans ((hxStar (fbProx f ψ γ y)).trans hsand_y.1))

/-- Section 2.2, A.1 (`eq:32`): when `γ L < 1`, `fbEnvelope f ψ γ` has the exact same global
minimizers as `F = f + ψ`. -/
theorem fbEnvelope_minimizers_eq {L : ℝ} {f : Euc n → ℝ} {ψ : Euc n → EReal} {γ : NNReal}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1) :
    erealMinimizers (fun x ↦ (f x : EReal) + ψ x) = minimizers (fbEnvelope f ψ γ) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  ext x
  refine ⟨fun hx y _ ↦ EReal.coe_le_coe_iff.1 <|
    (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le x).2.trans
      ((hx (fbProx f ψ γ y)).trans
        (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le y).1), fun hx ↦ ?_⟩
  set u := fbProx f ψ γ x
  have hsharp : ((f u : EReal) + ψ u) +
      ((((1 - (γ : ℝ) * L) / (2 * (γ : ℝ))) * ‖u - x‖ ^ 2 : ℝ) : EReal) ≤
        ((fbEnvelope f ψ γ x : ℝ) : EReal) :=
    fbEnvelope_ge_apply_fbProx_add hf hψ_prop hψ_conv hψ_lsc hγ x
  have hp_top : ψ u ≠ ⊤ := (fbEnvelope_eq_min_obj f hψ_prop hψ_conv hψ_lsc hγ x).1
  have hmin_u : fbEnvelope f ψ γ x ≤ fbEnvelope f ψ γ u := hx (Set.mem_univ u)
  have hup_u := (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le u).2
  rw [← EReal.coe_toReal hp_top (hψ_prop.ne_bot u), ← EReal.coe_add, EReal.coe_le_coe_iff] at hup_u
  rw [← EReal.coe_toReal hp_top (hψ_prop.ne_bot u), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hsharp
  have hc_pos : 0 < (1 - (γ : ℝ) * L) / (2 * (γ : ℝ)) := div_pos (by linarith) (by positivity)
  have hnorm_sq : ‖u - x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u - x‖]
  have hux : u = x := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))
  intro z
  have h1 : ((f x : EReal) + ψ x) ≤ ((fbEnvelope f ψ γ x : ℝ) : EReal) := by
    simpa [u, hux] using (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le x).1
  exact h1.trans ((EReal.coe_le_coe_iff.2 (hx (Set.mem_univ z))).trans
    (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le z).2)

/-- Quadratic smooth term `f(x) = (1 / 2) ⟪A x, x⟫ + ⟪b, x⟫` (`eq:1`). -/
noncomputable def quadFun (A : Euc n →L[ℝ] Euc n) (b : Euc n) (x : Euc n) : ℝ :=
  (1 / 2 : ℝ) * ⟪A x, x⟫ + ⟪b, x⟫

private lemma quadFun_taylor {A : Euc n →L[ℝ] Euc n} (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (b x u : Euc n) :
    quadFun A b u = quadFun A b x + ⟪A x + b, u - x⟫ + (1 / 2 : ℝ) * ⟪A (u - x), u - x⟫ := by
  unfold quadFun
  rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right,
    inner_sub_right, hAsym u x, real_inner_comm u (A x)]
  ring

/-- Gradient of `quadFun A b` for symmetric `A`: `∇f(x) = A x + b`. -/
theorem hasGradientAt_quadFun {A : Euc n →L[ℝ] Euc n} (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (b x : Euc n) : HasGradientAt (quadFun A b) (A x + b) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hrad : 0 < 2 * c / (‖A‖ + 1) := div_pos (by linarith) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : Euc n) hrad] with h hh
  have hh_le : ‖h‖ ≤ 2 * c / (‖A‖ + 1) := by
    simpa [dist_zero_right] using (Metric.mem_ball.1 hh).le
  have hdiff : quadFun A b (x + h) - quadFun A b x - ⟪A x + b, h⟫ = (1 / 2 : ℝ) * ⟪A h, h⟫ := by
    have ht := quadFun_taylor hAsym b x (x + h); rw [add_sub_cancel_left] at ht; linarith
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hcs : |⟪A h, h⟫| ≤ (‖A‖ + 1) * ‖h‖ ^ 2 := by
    calc |⟪A h, h⟫| ≤ ‖A h‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (A.le_opNorm h) (norm_nonneg h)
      _ ≤ (‖A‖ + 1) * ‖h‖ ^ 2 := by nlinarith [sq_nonneg ‖h‖]
  have hmul : (1 / 2 : ℝ) * ((‖A‖ + 1) * ‖h‖) ≤ c := by
    have h1 := mul_le_mul_of_nonneg_left hh_le (by positivity : (0 : ℝ) ≤ ‖A‖ + 1)
    have h2 : (‖A‖ + 1) * (2 * c / (‖A‖ + 1)) = 2 * c := by
      field_simp [(by positivity : (0 : ℝ) < ‖A‖ + 1).ne']
    linarith
  calc (1 / 2 : ℝ) * |⟪A h, h⟫|
      ≤ ((1 / 2 : ℝ) * ((‖A‖ + 1) * ‖h‖)) * ‖h‖ := by nlinarith
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg h)

/-- Explicit gradient equality `gradient (quadFun A b) x = A x + b` for symmetric `A`. -/
theorem gradient_quadFun {A : Euc n →L[ℝ] Euc n} (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (b x : Euc n) : gradient (quadFun A b) x = A x + b :=
  (hasGradientAt_quadFun hAsym b x).gradient

/-- `L`-smoothness of `quadFun A b` for symmetric PSD `L`-bounded `A`. -/
theorem hasLipschitzGrad_quadFun {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) :
    TauCeti.HasLipschitzGrad L (quadFun A b) (fun x ↦ A x + b) := by
  refine ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1
      (hasGradientAt_quadFun hAsym b x), fun x y ↦ ?_⟩
  rw [show (A x + b) - (A y + b) = A (x - y) by rw [map_sub]; abel]
  exact norm_apply_le_of_psd_bound hAsym hApsd hAL hL (x - y)

private lemma hasLipschitzGrad_quadFun_gradient {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) :
    TauCeti.HasLipschitzGrad L (quadFun A b) (gradient (quadFun A b)) := by
  simpa only [funext (gradient_quadFun hAsym b)] using
    hasLipschitzGrad_quadFun hAsym hApsd hAL hL b

/-- Convexity of `quadFun A b` for symmetric PSD `A`. -/
theorem convexOn_quadFun {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫) (b : Euc n) :
    ConvexOn ℝ Set.univ (quadFun A b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [quadFun, smul_eq_mul]
  have hq := quad_form_convex_comb_le hAsym hApsd ha hc hac x y
  have hlin : ⟪b, a • x + c • y⟫ = a * ⟪b, x⟫ + c * ⟪b, y⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  linarith

/-- Infimal convolution representation of the quadratic forward-backward envelope:
`F_γ(x) = min_u { F(u) + (1 / (2γ)) ⟪(I - γ A)(x - u), x - u⟫ }` attained at `fbProx`. -/
theorem fbEnvelope_quad_eq_infConv {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (b : Euc n) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (x : Euc n) :
    let F : Euc n → EReal := fun u ↦ (quadFun A b u : EReal) + ψ u
    let M : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A
    let uHat : Euc n := fbProx (quadFun A b) ψ γ x
    ((fbEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) =
        F uHat + (((1 / (2 * (γ : ℝ))) * ⟪M (x - uHat), x - uHat⟫ : ℝ) : EReal) ∧
      (∀ u : Euc n, ((fbEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) ≤
        F u + (((1 / (2 * (γ : ℝ))) * ⟪M (x - u), x - u⟫ : ℝ) : EReal)) ∧
      ((fbEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) =
        ⨅ u : Euc n, (F u + (((1 / (2 * (γ : ℝ))) * ⟪M (x - u), x - u⟫ : ℝ) : EReal)) := by
  intro F M uHat
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  have hrew : ∀ u : Euc n,
      ((quadFun A b x + ⟪gradient (quadFun A b) x, u - x⟫ +
          ‖u - x‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) + ψ u =
        F u + (((1 / (2 * (γ : ℝ))) * ⟪M (x - u), x - u⟫ : ℝ) : EReal) := fun u ↦ by
    have hreal : quadFun A b x + ⟪gradient (quadFun A b) x, u - x⟫ +
          ‖u - x‖ ^ 2 / (2 * (γ : ℝ)) =
        quadFun A b u + (1 / (2 * (γ : ℝ))) * ⟪M (x - u), x - u⟫ := by
      rw [gradient_quadFun hAsym b x]
      have htay := quadFun_taylor hAsym b x u
      have hMu : ⟪M (x - u), x - u⟫ = ‖u - x‖ ^ 2 - (γ : ℝ) * ⟪A (u - x), u - x⟫ := by
        change ⟪(x - u) - (γ : ℝ) • A (x - u), x - u⟫ = _
        rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
          norm_sub_rev x u, show x - u = -(u - x) by abel, map_neg, inner_neg_left,
          inner_neg_right, neg_neg]
      rw [htay, hMu]; field_simp [hγ_ne]; ring
    simp only [F, hreal, EReal.coe_add]; abel
  obtain ⟨-, hatt, hle, -, -⟩ :=
    fbEnvelope_eq_min_obj (quadFun A b) hψ_prop hψ_conv hψ_lsc hγ x
  have hatt' : ((fbEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) =
      F uHat + (((1 / (2 * (γ : ℝ))) * ⟪M (x - uHat), x - uHat⟫ : ℝ) : EReal) := by
    rw [hatt, hrew uHat]
  have hle' : ∀ u : Euc n, ((fbEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) ≤
      F u + (((1 / (2 * (γ : ℝ))) * ⟪M (x - u), x - u⟫ : ℝ) : EReal) := fun u ↦ by
    rw [← hrew u]; exact hle u
  refine ⟨hatt', hle', le_antisymm (le_iInf hle') ?_⟩
  rw [hatt']
  exact iInf_le (fun u ↦ F u + (((1 / (2 * (γ : ℝ))) * ⟪M (x - u), x - u⟫ : ℝ) : EReal)) uHat

/-- Section 2.2, A.4: convexity of the quadratic forward-backward envelope when `γ L ≤ 1`. -/
theorem convexOn_fbEnvelope_quad {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (b : Euc n) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L ≤ 1) :
    ConvexOn ℝ Set.univ (fbEnvelope (quadFun A b) ψ γ) := by
  let M : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A
  have hMpsd : ∀ v, 0 ≤ ⟪M v, v⟫ := fun v ↦
    (mul_nonneg (by linarith) (sq_nonneg ‖v‖)).trans
      (posDef_id_sub_smul hAL (NNReal.coe_nonneg γ) v)
  refine ⟨convex_univ, fun x₁ _ x₂ _ a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]
  set u₁ := fbProx (quadFun A b) ψ γ x₁
  set u₂ := fbProx (quadFun A b) ψ γ x₂
  set u := a • u₁ + c • u₂
  have htop₁ : ψ u₁ ≠ ⊤ := (fbEnvelope_eq_min_obj (quadFun A b) hψ_prop hψ_conv hψ_lsc hγ x₁).1
  have htop₂ : ψ u₂ ≠ ⊤ := (fbEnvelope_eq_min_obj (quadFun A b) hψ_prop hψ_conv hψ_lsc hγ x₂).1
  have hatt₁ : ((fbEnvelope (quadFun A b) ψ γ x₁ : ℝ) : EReal) =
      ((quadFun A b u₁ : EReal) + ψ u₁) +
        (((1 / (2 * (γ : ℝ))) * ⟪M (x₁ - u₁), x₁ - u₁⟫ : ℝ) : EReal) :=
    (fbEnvelope_quad_eq_infConv hAsym b hψ_prop hψ_conv hψ_lsc hγ x₁).1
  have hatt₂ : ((fbEnvelope (quadFun A b) ψ γ x₂ : ℝ) : EReal) =
      ((quadFun A b u₂ : EReal) + ψ u₂) +
        (((1 / (2 * (γ : ℝ))) * ⟪M (x₂ - u₂), x₂ - u₂⟫ : ℝ) : EReal) :=
    (fbEnvelope_quad_eq_infConv hAsym b hψ_prop hψ_conv hψ_lsc hγ x₂).1
  have hle_u : ((fbEnvelope (quadFun A b) ψ γ (a • x₁ + c • x₂) : ℝ) : EReal) ≤
      ((quadFun A b u : EReal) + ψ u) +
        (((1 / (2 * (γ : ℝ))) * ⟪M (a • x₁ + c • x₂ - u), a • x₁ + c • x₂ - u⟫ : ℝ) : EReal) :=
    (fbEnvelope_quad_eq_infConv hAsym b hψ_prop hψ_conv hψ_lsc hγ (a • x₁ + c • x₂)).2.1 u
  have hψu : ψ u ≤ ((a * (ψ u₁).toReal + c * (ψ u₂).toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hψ_conv htop₁ htop₂ ha hc hac
  have hfu : quadFun A b u ≤ a * quadFun A b u₁ + c * quadFun A b u₂ := by
    simpa [smul_eq_mul] using (convexOn_quadFun hAsym hApsd b).2 (Set.mem_univ u₁)
      (Set.mem_univ u₂) ha hc hac
  have hMq := quad_form_convex_comb_le (symm_id_sub_smul hAsym (γ : ℝ)) hMpsd ha hc hac
    (x₁ - u₁) (x₂ - u₂)
  rw [show a • (x₁ - u₁) + c • (x₂ - u₂) = a • x₁ + c • x₂ - u by simp only [u]; module] at hMq
  rw [← EReal.coe_toReal htop₁ (hψ_prop.ne_bot u₁), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hatt₁
  rw [← EReal.coe_toReal htop₂ (hψ_prop.ne_bot u₂), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hatt₂
  refine EReal.coe_le_coe_iff.1 (hle_u.trans ?_)
  calc ((quadFun A b u : EReal) + ψ u) +
          (((1 / (2 * (γ : ℝ))) * ⟪M (a • x₁ + c • x₂ - u), a • x₁ + c • x₂ - u⟫ : ℝ) : EReal)
      ≤ ((quadFun A b u : EReal) + ((a * (ψ u₁).toReal + c * (ψ u₂).toReal : ℝ) : EReal)) +
          (((1 / (2 * (γ : ℝ))) * ⟪M (a • x₁ + c • x₂ - u), a • x₁ + c • x₂ - u⟫ : ℝ) : EReal) := by
        gcongr
    _ = ((quadFun A b u + (a * (ψ u₁).toReal + c * (ψ u₂).toReal) +
          (1 / (2 * (γ : ℝ))) * ⟪M (a • x₁ + c • x₂ - u), a • x₁ + c • x₂ - u⟫ : ℝ) : EReal) := by
        simp [EReal.coe_add]
    _ ≤ ((a * fbEnvelope (quadFun A b) ψ γ x₁ +
          c * fbEnvelope (quadFun A b) ψ γ x₂ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, hatt₁, hatt₂]
        linarith [mul_le_mul_of_nonneg_left hMq (by positivity : (0 : ℝ) ≤ 1 / (2 * (γ : ℝ)))]

/-- Section 2.2, A.3 (`eq:gradquad`): exact gradient formula for the quadratic forward-backward
envelope: `∇F_γ(x) = γ⁻¹ (I - γ A) (x - prox_{γ ψ}(x - γ (A x + b)))`. -/
theorem hasGradientAt_fbEnvelope_quad {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (b : Euc n) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (x : Euc n) :
    HasGradientAt (fbEnvelope (quadFun A b) ψ γ)
      ((γ : ℝ)⁻¹ • ((ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A)
        (x - fbProx (quadFun A b) ψ γ x))) x := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  let M : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A
  let g : Euc n → Euc n := fun z ↦ A z + b
  have hgrad_eq : gradient (quadFun A b) = g := funext (gradient_quadFun hAsym b)
  have hfun : fbEnvelope (quadFun A b) ψ γ = fun z ↦
      quadFun A b z - ((γ : ℝ) / 2) * ‖g z‖ ^ 2 +
        TauCeti.moreauEnvelope ψ γ (z - (γ : ℝ) • g z) := by ext z; simp [fbEnvelope, hgrad_eq]
  rw [hfun, hasGradientAt_iff_hasFDerivAt_innerSL]
  have hd1 : HasFDerivAt (quadFun A b) (innerSL ℝ (g x)) x :=
    hasGradientAt_iff_hasFDerivAt_innerSL.1 (hasGradientAt_quadFun hAsym b x)
  have hdg : HasFDerivAt g A x := A.hasFDerivAt.add_const b
  have hd2 : HasFDerivAt (fun z ↦ ((γ : ℝ) / 2) * ‖g z‖ ^ 2)
      ((γ : ℝ) • ((innerSL ℝ (g x)).comp A)) x := by
    refine (((hasStrictFDerivAt_norm_sq (g x)).hasFDerivAt.comp x hdg).const_mul
      ((γ : ℝ) / 2)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]; ring
  set y := x - (γ : ℝ) • g x
  have hd3 := (hasGradientAt_iff_hasFDerivAt_innerSL.1
    (TauCeti.hasGradientAt_moreauEnvelope hψ_prop hψ_conv hψ_lsc hγ y)).comp x
    ((hasFDerivAt_id x).sub (hdg.const_smul (γ : ℝ)))
  refine ((hd1.sub hd2).add hd3).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hp_eq : TauCeti.proximalMap ψ γ y = fbProx (quadFun A b) ψ γ x := by
    simp [fbProx, y, hgrad_eq]
  rw [hp_eq]
  have h1 : ⟪g x, v⟫ - (γ : ℝ) * ⟪g x, A v⟫ = ⟪g x, M v⟫ := by
    change _ = ⟪g x, v - (γ : ℝ) • A v⟫; rw [inner_sub_right, inner_smul_right]
  have h2 : (γ : ℝ)⁻¹ • (y - fbProx (quadFun A b) ψ γ x) =
      (γ : ℝ)⁻¹ • (x - fbProx (quadFun A b) ψ γ x) - g x := by
    simp only [y]
    rw [show x - (γ : ℝ) • g x - fbProx (quadFun A b) ψ γ x =
        (x - fbProx (quadFun A b) ψ γ x) - (γ : ℝ) • g x by abel,
      smul_sub, inv_smul_smul₀ hγ_ne]
  have hMv : (ContinuousLinearMap.id ℝ (Euc n)) v - (γ : ℝ) • A v = M v := rfl
  rw [h1, h2, hMv, inner_sub_left, add_sub_cancel, inner_smul_left, inner_smul_left,
    conj_trivial]
  exact congrArg ((γ : ℝ)⁻¹ * ·) (symm_id_sub_smul hAsym (γ : ℝ) _ v).symm

private lemma fbEnvelope_quad_step_bound {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (b : Euc n) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (x d : Euc n) :
    fbEnvelope (quadFun A b) ψ γ (x + d) - fbEnvelope (quadFun A b) ψ γ x -
        ⟪(γ : ℝ)⁻¹ • ((ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A)
          (x - fbProx (quadFun A b) ψ γ x)), d⟫ ≤
      (1 / (2 * (γ : ℝ))) * ⟪(ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A) d, d⟫ := by
  let M : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A
  set uHat := fbProx (quadFun A b) ψ γ x
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  have htop : ψ uHat ≠ ⊤ := (fbEnvelope_eq_min_obj (quadFun A b) hψ_prop hψ_conv hψ_lsc hγ x).1
  have hatt : ((fbEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) =
      ((quadFun A b uHat : EReal) + ψ uHat) +
        (((1 / (2 * (γ : ℝ))) * ⟪M (x - uHat), x - uHat⟫ : ℝ) : EReal) :=
    (fbEnvelope_quad_eq_infConv hAsym b hψ_prop hψ_conv hψ_lsc hγ x).1
  have hle : ((fbEnvelope (quadFun A b) ψ γ (x + d) : ℝ) : EReal) ≤
      ((quadFun A b uHat : EReal) + ψ uHat) +
        (((1 / (2 * (γ : ℝ))) * ⟪M (x + d - uHat), x + d - uHat⟫ : ℝ) : EReal) :=
    (fbEnvelope_quad_eq_infConv hAsym b hψ_prop hψ_conv hψ_lsc hγ (x + d)).2.1 uHat
  rw [← EReal.coe_toReal htop (hψ_prop.ne_bot uHat), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hatt
  rw [← EReal.coe_toReal htop (hψ_prop.ne_bot uHat), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  have hexp : ⟪M (x + d - uHat), x + d - uHat⟫ - ⟪M (x - uHat), x - uHat⟫ =
      2 * ⟪M (x - uHat), d⟫ + ⟪M d, d⟫ := by
    rw [show x + d - uHat = (x - uHat) + d by abel, map_add, inner_add_left, inner_add_right,
      inner_add_right, symm_id_sub_smul hAsym (γ : ℝ) d (x - uHat),
      real_inner_comm d (M (x - uHat))]
    ring
  have hlin : (1 / (2 * (γ : ℝ))) * (2 * ⟪M (x - uHat), d⟫) = ⟪(γ : ℝ)⁻¹ • M (x - uHat), d⟫ := by
    rw [inner_smul_left, conj_trivial]; field_simp [hγ_ne]
  have hdiff : fbEnvelope (quadFun A b) ψ γ (x + d) - fbEnvelope (quadFun A b) ψ γ x ≤
      (1 / (2 * (γ : ℝ))) * (⟪M (x + d - uHat), x + d - uHat⟫ - ⟪M (x - uHat), x - uHat⟫) := by
    linarith
  rw [hexp, mul_add, hlin] at hdiff
  change fbEnvelope (quadFun A b) ψ γ (x + d) - fbEnvelope (quadFun A b) ψ γ x -
      ⟪(γ : ℝ)⁻¹ • M (x - uHat), d⟫ ≤ (1 / (2 * (γ : ℝ))) * ⟪M d, d⟫
  linarith

/-- Section 2.2, A.3: block coordinate-wise Lipschitz gradient for the quadratic forward-backward
envelope with constants `L_i = ‖U_i^T (I - γ A) U_i‖ / γ`. -/
theorem hasBlockLipschitzGradOn_fbEnvelope_quad (P : BlockPartition n N)
    {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (b : Euc n) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1)
    (hdim : ∀ i, 0 < P.blockDim i) :
    P.HasBlockLipschitzGradOn Set.univ (fbEnvelope (quadFun A b) ψ γ)
      (fun i ↦ ‖(P.proj i).comp ((ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A).comp
        (P.embed i).toContinuousLinearMap)‖ / (γ : ℝ)) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  let M : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A
  let Lfb : Fin N → ℝ := fun i ↦
    ‖(P.proj i).comp (M.comp (P.embed i).toContinuousLinearMap)‖ / (γ : ℝ)
  have hLpos : ∀ i, 0 < Lfb i := fun i ↦ div_pos
    (block_opNorm_pos_of_posDef P (sub_pos.2 hγL) (posDef_id_sub_smul hAL hγ'.le) (hdim i)) hγ'
  have hdiff : Differentiable ℝ (fbEnvelope (quadFun A b) ψ γ) := fun x ↦
    (hasGradientAt_fbEnvelope_quad hAsym b hψ_prop hψ_conv hψ_lsc hγ x).differentiableAt
  have hquad : P.HasBlockQuadUpperOn Set.univ (fbEnvelope (quadFun A b) ψ γ) Lfb := by
    refine ⟨hLpos, hdiff, fun i x h _ _ ↦ ?_⟩
    have hstep := fbEnvelope_quad_step_bound hAsym b hψ_prop hψ_conv hψ_lsc hγ x (P.embed i h)
    rw [P.inner_embed_right,
      ← (hasGradientAt_fbEnvelope_quad hAsym b hψ_prop hψ_conv hψ_lsc hγ x).gradient] at hstep
    let Mi := (P.proj i).comp (M.comp (P.embed i).toContinuousLinearMap)
    have hMi : ⟪M (P.embed i h), P.embed i h⟫ ≤ ‖Mi‖ * ‖h‖ ^ 2 := by
      rw [P.inner_embed_right i _ h]
      calc ⟪Mi h, h⟫ ≤ ‖Mi h‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ (‖Mi‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (Mi.le_opNorm h) (norm_nonneg h)
        _ = ‖Mi‖ * ‖h‖ ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left hMi (by positivity : (0 : ℝ) ≤ 1 / (2 * (γ : ℝ)))
    have hdiv : (1 / (2 * (γ : ℝ))) * (‖Mi‖ * ‖h‖ ^ 2) = (Lfb i / 2) * ‖h‖ ^ 2 := by
      dsimp only [Lfb, Mi]; ring
    linarith
  have hconv := convexOn_fbEnvelope_quad hAsym hApsd hAL b hψ_prop hψ_conv hψ_lsc hγ hγL.le
  exact (P.lemma1_univ (P.isConvexAlongCoord_of_convexOn hconv) hquad).2

/-- Section 2.2 (`sec:Forward-Backward`): full verification of Assumption 1 (`IsSmoothApprox`)
for the quadratic forward-backward envelope. -/
theorem isSmoothApprox_fbEnvelope_quad (P : BlockPartition n N)
    {A : Euc n →L[ℝ] Euc n} {L FStar : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) {ψ : Euc n → EReal}
    {γ : NNReal} (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1) (hdim : ∀ i, 0 < P.blockDim i)
    (hFStar_le : ∀ x, (FStar : EReal) ≤ (quadFun A b x : EReal) + ψ x) :
    IsSmoothApprox P (fun x ↦ (quadFun A b x : EReal) + ψ x) FStar
      (fbEnvelope (quadFun A b) ψ γ) FStar (γ : ℝ)
      (fbProx (quadFun A b) ψ γ) id 0
      (fun i ↦ ‖(P.proj i).comp ((ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A).comp
        (P.embed i).toContinuousLinearMap)‖ / (γ : ℝ)) := by
  have hf := hasLipschitzGrad_quadFun_gradient hAsym hApsd hAL hL b
  exact
    { gamma_pos := NNReal.coe_pos.2 hγ
      ne_bot := fun x ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hψ_prop.ne_bot x⟩
      FStar_le := hFStar_le
      FγStar_le := (fbEnvelope_minimizers_subset hf hψ_prop hψ_conv hψ_lsc hγ hγL.le hFStar_le).2
      opt_le := le_rfl
      D_nonneg := le_rfl
      lower_bound := fun x ↦ by
        simpa using (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le x).1
      upper_bound := fun x ↦ (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le x).2
      block_lip := hasBlockLipschitzGradOn_fbEnvelope_quad P hAsym hApsd hAL b
        hψ_prop hψ_conv hψ_lsc hγ hγL hdim
      convex := convexOn_fbEnvelope_quad hAsym hApsd hAL b hψ_prop hψ_conv hψ_lsc hγ hγL.le }

end ForwardBackwardEnvelope

/-! ### Section 2.3: Douglas-Rachford envelope (`sec:Douglas-Rachford`) -/

section DouglasRachfordEnvelope

variable {n N : ℕ}

/-- Douglas-Rachford envelope (`sec:Douglas-Rachford`):
`F_γ(x) = f^γ(x) - γ ‖∇f^γ(x)‖^2 + ψ^γ(x - 2γ ∇f^γ(x))`. -/
noncomputable def drEnvelope (f : Euc n → ℝ) (ψ : Euc n → EReal) (γ : NNReal) (x : Euc n) : ℝ :=
  TauCeti.moreauEnvelope (fun u ↦ (f u : EReal)) γ x -
    (γ : ℝ) * ‖gradient (TauCeti.moreauEnvelope (fun u ↦ (f u : EReal)) γ) x‖ ^ 2 +
    TauCeti.moreauEnvelope ψ γ
      (x - (2 * (γ : ℝ)) • gradient (TauCeti.moreauEnvelope (fun u ↦ (f u : EReal)) γ) x)

private lemma proximalMap_coe_grad_eq {f : Euc n → ℝ} {γ : NNReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hγ : 0 < γ) (x : Euc n) :
    let fE : Euc n → EReal := fun u ↦ (f u : EReal)
    (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap fE γ x) = gradient f (TauCeti.proximalMap fE γ x) := by
  intro fE
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  have hprop : TauCeti.IsProper fE := TauCeti.isProper_coe f
  have hepi : Convex ℝ {p : Euc n × ℝ | fE p.1 ≤ p.2} := convex_epigraph_coe_of_convexOn hf_conv
  have hlsc : LowerSemicontinuous fE :=
    (continuous_coe_real_ereal.comp hf_diff.continuous).lowerSemicontinuous
  set p := TauCeti.proximalMap fE γ x
  let φ : Euc n → ℝ := fun u ↦ f u + (2 * (γ : ℝ))⁻¹ * ‖x - u‖ ^ 2
  have hmin : IsLocalMin φ p := Filter.Eventually.of_forall fun u ↦ by
    have heq := TauCeti.moreauEnvelope_eq_toReal_add_div hprop hepi hlsc hγ x
    have hle := TauCeti.moreauEnvelope_le_toReal_add_div hprop hepi hlsc hγ x
      (EReal.coe_ne_top (f u))
    simp only [fE, EReal.toReal_coe, div_eq_inv_mul] at heq hle
    change f (TauCeti.proximalMap fE γ x) + (2 * (γ : ℝ))⁻¹ * ‖x - TauCeti.proximalMap fE γ x‖ ^ 2 ≤
      f u + (2 * (γ : ℝ))⁻¹ * ‖x - u‖ ^ 2
    linarith
  have hd_pen : HasFDerivAt (fun u : Euc n ↦ (2 * (γ : ℝ))⁻¹ * ‖x - u‖ ^ 2)
      (innerSL ℝ ((γ : ℝ)⁻¹ • (p - x))) p := by
    refine (((hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).const_sub x)).const_mul (2 * (γ : ℝ))⁻¹).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, inner_neg_right, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      inner_smul_left, conj_trivial]
    rw [show p - x = -(x - p) by abel, inner_neg_left]; field_simp [hγ_ne]
  have hd_φ : HasFDerivAt φ (innerSL ℝ (gradient f p + (γ : ℝ)⁻¹ • (p - x))) p := by
    rw [map_add]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.1
      (hf_diff p).hasGradientAt).add hd_pen
  have hzero := hmin.hasFDerivAt_eq_zero hd_φ
  have hvec : gradient f p + (γ : ℝ)⁻¹ • (p - x) = 0 := by
    have hv := DFunLike.congr_fun hzero (gradient f p + (γ : ℝ)⁻¹ • (p - x))
    simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at hv
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hv)
  calc (γ : ℝ)⁻¹ • (x - p) = -((γ : ℝ)⁻¹ • (p - x)) := by rw [← smul_neg, neg_sub]
    _ = gradient f p := (eq_neg_of_add_eq_zero_right (by rwa [add_comm] at hvec)).symm

/-- Exact reduction of the Douglas-Rachford envelope to the forward-backward envelope composed
with `prox_{γ f}` (`sec:Douglas-Rachford`). -/
theorem drEnvelope_eq_fbEnvelope_comp_prox {f : Euc n → ℝ} (ψ : Euc n → EReal) {γ : NNReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hγ : 0 < γ) (x : Euc n) :
    drEnvelope f ψ γ x =
      fbEnvelope f ψ γ (TauCeti.proximalMap (fun u ↦ (f u : EReal)) γ x) := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  let fE : Euc n → EReal := fun u ↦ (f u : EReal)
  have hprop : TauCeti.IsProper fE := TauCeti.isProper_coe f
  have hepi : Convex ℝ {p : Euc n × ℝ | fE p.1 ≤ p.2} := convex_epigraph_coe_of_convexOn hf_conv
  have hlsc : LowerSemicontinuous fE :=
    (continuous_coe_real_ereal.comp hf_diff.continuous).lowerSemicontinuous
  set p := TauCeti.proximalMap fE γ x
  have hgradM : gradient (TauCeti.moreauEnvelope fE γ) x = (γ : ℝ)⁻¹ • (x - p) :=
    TauCeti.gradient_moreauEnvelope hprop hepi hlsc hγ x
  have hgp : (γ : ℝ)⁻¹ • (x - p) = gradient f p := proximalMap_coe_grad_eq hf_conv hf_diff hγ x
  have hxp : x - p = (γ : ℝ) • gradient f p := by rw [← hgp, smul_inv_smul₀ hγ_ne]
  have harg : x - (2 * (γ : ℝ)) • gradient (TauCeti.moreauEnvelope fE γ) x =
      p - (γ : ℝ) • gradient f p := by
    rw [hgradM, hgp, show (2 * (γ : ℝ)) • gradient f p = (γ : ℝ) • gradient f p +
      (γ : ℝ) • gradient f p by rw [← add_smul]; ring_nf, ← hxp]; abel
  have hmor : TauCeti.moreauEnvelope fE γ x = f p + ((γ : ℝ) / 2) * ‖gradient f p‖ ^ 2 := by
    have h1 := TauCeti.moreauEnvelope_eq_toReal_add_div hprop hepi hlsc hγ x
    simp only [fE, EReal.toReal_coe] at h1
    rw [h1, hxp, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg γ), mul_pow]
    field_simp [hγ_ne]; ring
  unfold drEnvelope fbEnvelope; rw [harg, hmor, hgradM, hgp]; ring

/-- Continuous linear inverse `H = (I + γ A)⁻¹` for a PSD operator `A` and `γ : NNReal`. -/
noncomputable def drInvOp (A : Euc n →L[ℝ] Euc n) (γ : NNReal)
    (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫) : Euc n ≃L[ℝ] Euc n :=
  let T : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) + (γ : ℝ) • A
  have hTinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hin : ⟪T x, x⟫ = 0 := by rw [show T x = 0 from hx, inner_zero_left]
    simp only [T, add_apply, ContinuousLinearMap.id_apply, smul_apply, inner_add_left,
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hin
    have hnn : 0 ≤ (γ : ℝ) * ⟪A x, x⟫ := mul_nonneg (NNReal.coe_nonneg γ) (hApsd x)
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])
  (LinearEquiv.ofInjectiveEndo T.toLinearMap hTinj).symm.toContinuousLinearEquiv

lemma drInvOp_apply_left (A : Euc n →L[ℝ] Euc n) (γ : NNReal) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (x : Euc n) : drInvOp A γ hApsd (x + (γ : ℝ) • A x) = x :=
  LinearEquiv.symm_apply_apply
    (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.id ℝ (Euc n) + (γ : ℝ) • A).toLinearMap _) x

lemma drInvOp_apply_right (A : Euc n →L[ℝ] Euc n) (γ : NNReal) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (x : Euc n) : drInvOp A γ hApsd x + (γ : ℝ) • A (drInvOp A γ hApsd x) = x :=
  LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.id ℝ (Euc n) + (γ : ℝ) • A).toLinearMap _) x

lemma drInvOp_symm_inner {A : Euc n →L[ℝ] Euc n} (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫) (γ : NNReal) (x y : Euc n) :
    ⟪drInvOp A γ hApsd x, y⟫ = ⟪x, drInvOp A γ hApsd y⟫ := by
  set H := drInvOp A γ hApsd
  calc ⟪H x, y⟫ = ⟪H x, H y + (γ : ℝ) • A (H y)⟫ := by rw [drInvOp_apply_right]
    _ = ⟪H x, H y⟫ + (γ : ℝ) * ⟪A (H x), H y⟫ := by
        rw [inner_add_right, inner_smul_right, hAsym (H x) (H y)]
    _ = ⟪H x + (γ : ℝ) • A (H x), H y⟫ := by rw [inner_add_left, inner_smul_left, conj_trivial]
    _ = ⟪x, H y⟫ := by rw [drInvOp_apply_right]

lemma drInvOp_comp_sub_eq (A : Euc n →L[ℝ] Euc n) (γ : NNReal) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫) :
    (drInvOp A γ hApsd).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A) =
      (2 : ℝ) • (drInvOp A γ hApsd).toContinuousLinearMap - ContinuousLinearMap.id ℝ (Euc n) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [show x - (γ : ℝ) • A x = (2 : ℝ) • x - (x + (γ : ℝ) • A x) by module,
    map_sub, map_smul, drInvOp_apply_left]

lemma drInvOp_comp_sub_comp_drInvOp_eq (A : Euc n →L[ℝ] Euc n) (γ : NNReal)
    (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫) :
    let H := (drInvOp A γ hApsd).toContinuousLinearMap
    let Pop := (2 : ℝ) • H - ContinuousLinearMap.id ℝ (Euc n)
    H.comp ((ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A).comp H) =
      (1 / 2 : ℝ) • (Pop + Pop.comp Pop) := by
  intro H Pop
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := DFunLike.congr_fun (drInvOp_comp_sub_eq A γ hApsd) (H x)
  have hxP : x + Pop x = (2 : ℝ) • H x := by
    simp only [Pop, sub_apply, smul_apply, ContinuousLinearMap.id_apply]; abel
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply] at h1 ⊢
  have h1' : H ((ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A) (H x)) = Pop (H x) := h1
  rw [h1', ← map_add, hxP, map_smul, smul_smul]; norm_num

/-- Explicit proximal operator of `quadFun A b`: `prox_{γ f}(x) = (I + γ A)⁻¹ (x - γ b)`. -/
theorem proximalMap_quadFun {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (b : Euc n) {γ : NNReal} (hγ : 0 < γ) (x : Euc n) :
    TauCeti.proximalMap (fun u ↦ (quadFun A b u : EReal)) γ x =
      drInvOp A γ hApsd (x - (γ : ℝ) • b) := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  let fE : Euc n → EReal := fun u ↦ (quadFun A b u : EReal)
  have hprop : TauCeti.IsProper fE := TauCeti.isProper_coe (quadFun A b)
  have hepi : Convex ℝ {p : Euc n × ℝ | fE p.1 ≤ p.2} :=
    convex_epigraph_coe_of_convexOn (convexOn_quadFun hAsym hApsd b)
  have hlsc : LowerSemicontinuous fE :=
    (continuous_coe_real_ereal.comp (continuous_iff_continuousAt.2 fun u ↦
      (hasGradientAt_quadFun hAsym b u).differentiableAt.continuousAt)).lowerSemicontinuous
  set p := drInvOp A γ hApsd (x - (γ : ℝ) • b)
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hγ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
  have hTp : p + (γ : ℝ) • A p = x - (γ : ℝ) • b := drInvOp_apply_right A γ hApsd _
  have hgrad : (γ : ℝ)⁻¹ • (x - p) = A p + b := by
    have hxp : x - p = (γ : ℝ) • (A p + b) := by
      rw [smul_add]; calc x - p = (x - (γ : ℝ) • b) - p + (γ : ℝ) • b := by abel
        _ = (p + (γ : ℝ) • A p) - p + (γ : ℝ) • b := by rw [← hTp]
        _ = (γ : ℝ) • A p + (γ : ℝ) • b := by abel
    rw [hxp, inv_smul_smul₀ hγ_ne]
  rw [hgrad, real_inner_comm]
  linarith [quadFun_taylor hAsym b p z, hApsd (z - p)]

private lemma drEnvelope_quad_eq {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (b : Euc n) (ψ : Euc n → EReal) {γ : NNReal} (hγ : 0 < γ) (x : Euc n) :
    drEnvelope (quadFun A b) ψ γ x =
      fbEnvelope (quadFun A b) ψ γ (drInvOp A γ hApsd (x - (γ : ℝ) • b)) := by
  rw [drEnvelope_eq_fbEnvelope_comp_prox ψ (convexOn_quadFun hAsym hApsd b)
    (fun u ↦ (hasGradientAt_quadFun hAsym b u).differentiableAt) hγ x,
    proximalMap_quadFun hAsym hApsd b hγ x]

private lemma fbProx_drInvOp_eq {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (b : Euc n) (ψ : Euc n → EReal) (γ : NNReal) (x : Euc n) :
    let C := drInvOp A γ hApsd (x - (γ : ℝ) • b)
    fbProx (quadFun A b) ψ γ C = TauCeti.proximalMap ψ γ ((2 : ℝ) • C - x) := by
  intro C
  simp only [fbProx, gradient_quadFun hAsym b C]
  congr 1
  have hTC : C + (γ : ℝ) • A C = x - (γ : ℝ) • b := drInvOp_apply_right A γ hApsd _
  have hxC : x - C = (γ : ℝ) • (A C + b) := by
    rw [smul_add]; calc x - C = (x - (γ : ℝ) • b) - C + (γ : ℝ) • b := by abel
      _ = (C + (γ : ℝ) • A C) - C + (γ : ℝ) • b := by rw [← hTC]
      _ = (γ : ℝ) • A C + (γ : ℝ) • b := by abel
  rw [two_smul, show C + C - x = C - (x - C) by abel, hxC]

/-- Section 2.3, A.1: for quadratic `f` with `γ L < 1`, the Douglas-Rachford envelope has the
same minimum value `F^*` and `arg min F = prox_{γ f}(arg min F_γ)`. -/
theorem drEnvelope_quad_minimizers {A : Euc n →L[ℝ] Euc n} {L FStar : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) {ψ : Euc n → EReal}
    {γ : NNReal} (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1)
    (hFStar_le : ∀ x, (FStar : EReal) ≤ (quadFun A b x : EReal) + ψ x) :
    (∀ x, FStar ≤ drEnvelope (quadFun A b) ψ γ x) ∧
      erealMinimizers (fun x ↦ (quadFun A b x : EReal) + ψ x) =
        (fun x ↦ drInvOp A γ hApsd (x - (γ : ℝ) • b)) ''
          minimizers (drEnvelope (quadFun A b) ψ γ) := by
  have hf_lip := hasLipschitzGrad_quadFun_gradient hAsym hApsd hAL hL b
  let C : Euc n → Euc n := fun x ↦ drInvOp A γ hApsd (x - (γ : ℝ) • b)
  have hC_surj : Function.Surjective C := fun y ↦
    ⟨(y + (γ : ℝ) • A y) + (γ : ℝ) • b, by simp only [C, add_sub_cancel_right, drInvOp_apply_left]⟩
  refine ⟨fun x ↦ by rw [drEnvelope_quad_eq hAsym hApsd b ψ hγ x]; exact
    (fbEnvelope_minimizers_subset hf_lip hψ_prop hψ_conv hψ_lsc hγ hγL.le hFStar_le).2 (C x), ?_⟩
  rw [fbEnvelope_minimizers_eq hf_lip hψ_prop hψ_conv hψ_lsc hγ hγL]
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hC_surj y
    refine ⟨x, fun z _ ↦ ?_, rfl⟩
    change drEnvelope (quadFun A b) ψ γ x ≤ drEnvelope (quadFun A b) ψ γ z
    rw [drEnvelope_quad_eq hAsym hApsd b ψ hγ x, drEnvelope_quad_eq hAsym hApsd b ψ hγ z]
    exact hy (Set.mem_univ (C z))
  · rintro ⟨x, hx, rfl⟩ w _
    obtain ⟨z, rfl⟩ := hC_surj w
    change fbEnvelope (quadFun A b) ψ γ (C x) ≤ fbEnvelope (quadFun A b) ψ γ (C z)
    rw [← drEnvelope_quad_eq hAsym hApsd b ψ hγ x, ← drEnvelope_quad_eq hAsym hApsd b ψ hγ z]
    exact hx (Set.mem_univ z)

/-- Section 2.3, A.2: for quadratic `f` with `γ L ≤ 1`, letting `C(x) = (I + γ A)⁻¹(x - γ b)`
and `B(x) = prox_{γ ψ}(2 C(x) - x)`, we have `F(B(x)) ≤ drEnvelope x ≤ F(C(x))`. -/
theorem drEnvelope_quad_sandwich {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) {ψ : Euc n → EReal}
    {γ : NNReal} (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L ≤ 1) (x : Euc n) :
    let C := drInvOp A γ hApsd (x - (γ : ℝ) • b)
    let B := TauCeti.proximalMap ψ γ ((2 : ℝ) • C - x)
    ((quadFun A b B : EReal) + ψ B) ≤ ((drEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) ∧
      ((drEnvelope (quadFun A b) ψ γ x : ℝ) : EReal) ≤ ((quadFun A b C : EReal) + ψ C) := by
  intro C B
  have hB : B = fbProx (quadFun A b) ψ γ C := (fbProx_drInvOp_eq hAsym hApsd b ψ γ x).symm
  rw [drEnvelope_quad_eq hAsym hApsd b ψ hγ x, hB]
  exact fbEnvelope_sandwich (hasLipschitzGrad_quadFun_gradient hAsym hApsd hAL hL b)
    hψ_prop hψ_conv hψ_lsc hγ hγL C

/-- Section 2.3, A.4: convexity of the quadratic Douglas-Rachford envelope when `γ L ≤ 1`. -/
theorem convexOn_drEnvelope_quad {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (b : Euc n) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L ≤ 1) :
    ConvexOn ℝ Set.univ (drEnvelope (quadFun A b) ψ γ) := by
  have hfb_conv := convexOn_fbEnvelope_quad hAsym hApsd hAL b hψ_prop hψ_conv hψ_lsc hγ hγL
  refine ⟨convex_univ, fun x₁ _ x₂ _ a c ha hc hac ↦ ?_⟩
  simp only [drEnvelope_quad_eq hAsym hApsd b ψ hγ, smul_eq_mul]
  have haff : drInvOp A γ hApsd (a • x₁ + c • x₂ - (γ : ℝ) • b) =
      a • drInvOp A γ hApsd (x₁ - (γ : ℝ) • b) + c • drInvOp A γ hApsd (x₂ - (γ : ℝ) • b) := by
    have hb : a • x₁ + c • x₂ - (γ : ℝ) • b =
        a • (x₁ - (γ : ℝ) • b) + c • (x₂ - (γ : ℝ) • b) := by
      have h1 : a • ((γ : ℝ) • b) + c • ((γ : ℝ) • b) = (γ : ℝ) • b := by
        rw [← add_smul, hac, one_smul]
      rw [smul_sub, smul_sub]
      calc a • x₁ + c • x₂ - (γ : ℝ) • b
          = a • x₁ + c • x₂ - (a • ((γ : ℝ) • b) + c • ((γ : ℝ) • b)) := by rw [h1]
        _ = a • x₁ - a • ((γ : ℝ) • b) + (c • x₂ - c • ((γ : ℝ) • b)) := by abel
    rw [hb, map_add, map_smul, map_smul]
  rw [haff]
  exact hfb_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac

/-- Section 2.3, A.3 (gradient): exact gradient formula for the quadratic Douglas-Rachford
envelope: `∇F_γ(x) = γ⁻¹ (2 H - I) (C(x) - B(x))`. -/
theorem hasGradientAt_drEnvelope_quad {A : Euc n →L[ℝ] Euc n}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (b : Euc n) {ψ : Euc n → EReal} {γ : NNReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (x : Euc n) :
    let H := drInvOp A γ hApsd
    let Pop : Euc n →L[ℝ] Euc n :=
      (2 : ℝ) • H.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Euc n)
    let C := H (x - (γ : ℝ) • b)
    let B := TauCeti.proximalMap ψ γ ((2 : ℝ) • C - x)
    HasGradientAt (drEnvelope (quadFun A b) ψ γ) ((γ : ℝ)⁻¹ • Pop (C - B)) x := by
  intro H Pop C B
  have hfun : drEnvelope (quadFun A b) ψ γ =
      (fbEnvelope (quadFun A b) ψ γ) ∘ (fun z ↦ H (z - (γ : ℝ) • b)) :=
    funext fun z ↦ drEnvelope_quad_eq hAsym hApsd b ψ hγ z
  rw [hfun, hasGradientAt_iff_hasFDerivAt_innerSL]
  have hd_fb := hasGradientAt_iff_hasFDerivAt_innerSL.1
    (hasGradientAt_fbEnvelope_quad hAsym b hψ_prop hψ_conv hψ_lsc hγ C)
  have hd_C : HasFDerivAt (fun z ↦ H (z - (γ : ℝ) • b)) H.toContinuousLinearMap x := by
    have hc := H.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const ((γ : ℝ) • b))
    rw [ContinuousLinearMap.comp_id] at hc
    exact hc
  refine (hd_fb.comp x hd_C).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearEquiv.coe_coe,
    inner_smul_left, conj_trivial]
  have hB : fbProx (quadFun A b) ψ γ C = B := fbProx_drInvOp_eq hAsym hApsd b ψ γ x
  rw [hB, ← drInvOp_symm_inner hAsym hApsd γ]
  have hHM := DFunLike.congr_fun (drInvOp_comp_sub_eq A γ hApsd) (C - B)
  have hHM' : H ((ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A) (C - B)) = Pop (C - B) := hHM
  exact congrArg (fun w ↦ (γ : ℝ)⁻¹ * ⟪w, v⟫) hHM'

/-- Section 2.3, A.3 (sharp constant): block coordinate-wise Lipschitz gradient for the quadratic
Douglas-Rachford envelope with constants `L_i = ‖U_i^T (P + P^2) U_i‖ / (2 γ)` where
`P = 2 (I + γ A)⁻¹ - I`. -/
theorem hasBlockLipschitzGradOn_drEnvelope_quad (P : BlockPartition n N)
    {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) {ψ : Euc n → EReal}
    {γ : NNReal} (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1) (hdim : ∀ i, 0 < P.blockDim i) :
    let H := (drInvOp A γ hApsd).toContinuousLinearMap
    let Pop : Euc n →L[ℝ] Euc n := (2 : ℝ) • H - ContinuousLinearMap.id ℝ (Euc n)
    P.HasBlockLipschitzGradOn Set.univ (drEnvelope (quadFun A b) ψ γ)
      (fun i ↦ ‖(P.proj i).comp ((Pop + Pop.comp Pop).comp
        (P.embed i).toContinuousLinearMap)‖ / (2 * (γ : ℝ))) := by
  intro H Pop
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  let M : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (γ : ℝ) • A
  let Q : Euc n →L[ℝ] Euc n := Pop + Pop.comp Pop
  let Ldr : Fin N → ℝ := fun i ↦
    ‖(P.proj i).comp (Q.comp (P.embed i).toContinuousLinearMap)‖ / (2 * (γ : ℝ))
  have hQ_eq : ∀ v : Euc n, ⟪Q v, v⟫ = 2 * ⟪M (H v), H v⟫ := fun v ↦ by
    have hHMH := DFunLike.congr_fun (drInvOp_comp_sub_comp_drInvOp_eq A γ hApsd) v
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hHMH
    have hin : ⟪H (M (H v)), v⟫ = ⟪M (H v), H v⟫ := drInvOp_symm_inner hAsym hApsd γ _ v
    have hQv : ⟪((1 / 2 : ℝ) • Q v), v⟫ = (1 / 2 : ℝ) * ⟪Q v, v⟫ := by simp [inner_smul_left]
    have := congrArg (fun w ↦ ⟪w, v⟫) hHMH
    rw [hin, hQv] at this; linarith
  have hQpd : ∀ v : Euc n,
      (2 * (1 - (γ : ℝ) * L) / (1 + (γ : ℝ) * L) ^ 2) * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫ := fun v ↦ by
    rw [hQ_eq v]
    have hMhv := posDef_id_sub_smul hAL hγ'.le (H v)
    have hv_le : ‖v‖ ≤ (1 + (γ : ℝ) * L) * ‖H v‖ := by
      have hv_eq : H v + (γ : ℝ) • A (H v) = v := drInvOp_apply_right A γ hApsd v
      calc ‖v‖ = ‖H v + (γ : ℝ) • A (H v)‖ := by rw [hv_eq]
        _ ≤ ‖H v‖ + (γ : ℝ) * ‖A (H v)‖ := by
            simpa [norm_smul, Real.norm_of_nonneg hγ'.le] using
              norm_add_le (H v) ((γ : ℝ) • A (H v))
        _ ≤ ‖H v‖ + (γ : ℝ) * (L * ‖H v‖) := by
            gcongr; exact norm_apply_le_of_psd_bound hAsym hApsd hAL hL (H v)
        _ = (1 + (γ : ℝ) * L) * ‖H v‖ := by ring
    have hden_pos : 0 < 1 + (γ : ℝ) * L := by nlinarith [mul_nonneg hγ'.le hL]
    have hsq_le : ‖v‖ ^ 2 / (1 + (γ : ℝ) * L) ^ 2 ≤ ‖H v‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg v) hv_le 2]
    have hmul := mul_le_mul_of_nonneg_left hsq_le (by linarith : 0 ≤ 2 * (1 - (γ : ℝ) * L))
    linarith [show 2 * (1 - (γ : ℝ) * L) * (‖v‖ ^ 2 / (1 + (γ : ℝ) * L) ^ 2) =
      (2 * (1 - (γ : ℝ) * L) / (1 + (γ : ℝ) * L) ^ 2) * ‖v‖ ^ 2 by ring]
  have hc_pos : 0 < 2 * (1 - (γ : ℝ) * L) / (1 + (γ : ℝ) * L) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos (by nlinarith [mul_nonneg hγ'.le hL]))
  have hLpos : ∀ i, 0 < Ldr i := fun i ↦
    div_pos (block_opNorm_pos_of_posDef P hc_pos hQpd (hdim i)) (by positivity)
  have hdiff : Differentiable ℝ (drEnvelope (quadFun A b) ψ γ) := fun x ↦
    (hasGradientAt_drEnvelope_quad hAsym hApsd b hψ_prop hψ_conv hψ_lsc hγ x).differentiableAt
  have hquad : P.HasBlockQuadUpperOn Set.univ (drEnvelope (quadFun A b) ψ γ) Ldr := by
    refine ⟨hLpos, hdiff, fun i x h _ _ ↦ ?_⟩
    set C := H (x - (γ : ℝ) • b)
    have hstep := fbEnvelope_quad_step_bound hAsym b hψ_prop hψ_conv hψ_lsc hγ C (H (P.embed i h))
    have hCx : drEnvelope (quadFun A b) ψ γ x = fbEnvelope (quadFun A b) ψ γ C :=
      drEnvelope_quad_eq hAsym hApsd b ψ hγ x
    have hCxh : drEnvelope (quadFun A b) ψ γ (x + P.embed i h) =
        fbEnvelope (quadFun A b) ψ γ (C + H (P.embed i h)) := by
      rw [drEnvelope_quad_eq hAsym hApsd b ψ hγ (x + P.embed i h)]
      congr 1
      rw [show x + P.embed i h - (γ : ℝ) • b = (x - (γ : ℝ) • b) + P.embed i h by abel, map_add]
      rfl
    have hlin : ⟪(γ : ℝ)⁻¹ • M (C - fbProx (quadFun A b) ψ γ C), H (P.embed i h)⟫ =
        ⟪P.proj i (gradient (drEnvelope (quadFun A b) ψ γ) x), h⟫ := by
      rw [← P.inner_embed_right,
        (hasGradientAt_drEnvelope_quad hAsym hApsd b hψ_prop hψ_conv hψ_lsc hγ x).gradient,
        ← fbProx_drInvOp_eq hAsym hApsd b ψ γ x, inner_smul_left, inner_smul_left, conj_trivial]
      have hsym : ⟪M (C - fbProx (quadFun A b) ψ γ C), H (P.embed i h)⟫ =
          ⟪H (M (C - fbProx (quadFun A b) ψ γ C)), P.embed i h⟫ :=
        (drInvOp_symm_inner hAsym hApsd γ _ _).symm
      rw [hsym]
      have hHM := DFunLike.congr_fun (drInvOp_comp_sub_eq A γ hApsd)
        (C - fbProx (quadFun A b) ψ γ C)
      have hHM' : H (M (C - fbProx (quadFun A b) ψ γ C)) =
          Pop (C - fbProx (quadFun A b) ψ γ C) := hHM
      exact congrArg (fun w ↦ (γ : ℝ)⁻¹ * ⟪w, P.embed i h⟫) hHM'
    let Qi := (P.proj i).comp (Q.comp (P.embed i).toContinuousLinearMap)
    have hQi : ⟪M (H (P.embed i h)), H (P.embed i h)⟫ ≤ (1 / 2 : ℝ) * ‖Qi‖ * ‖h‖ ^ 2 := by
      have h1 : 2 * ⟪M (H (P.embed i h)), H (P.embed i h)⟫ = ⟪Qi h, h⟫ := by
        rw [← hQ_eq (P.embed i h)]; exact P.inner_embed_right i _ h
      have h2 : ⟪Qi h, h⟫ ≤ ‖Qi‖ * ‖h‖ ^ 2 := by
        calc ⟪Qi h, h⟫ ≤ ‖Qi h‖ * ‖h‖ := real_inner_le_norm _ _
          _ ≤ (‖Qi‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (Qi.le_opNorm h) (norm_nonneg h)
          _ = ‖Qi‖ * ‖h‖ ^ 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hQi (by positivity : (0 : ℝ) ≤ 1 / (2 * (γ : ℝ)))
    have hdiv : (1 / (2 * (γ : ℝ))) * ((1 / 2 : ℝ) * ‖Qi‖ * ‖h‖ ^ 2) = (Ldr i / 2) * ‖h‖ ^ 2 := by
      dsimp only [Ldr, Qi]; ring
    rw [hCxh, hCx, ← hlin]; linarith
  have hconv := convexOn_drEnvelope_quad hAsym hApsd hAL b hψ_prop hψ_conv hψ_lsc hγ hγL.le
  exact (P.lemma1_univ (P.isConvexAlongCoord_of_convexOn hconv) hquad).2

/-- Section 2.3, A.3 (paper constant): block coordinate-wise Lipschitz gradient for the quadratic
Douglas-Rachford envelope with the paper's constant `L_i = ‖U_i^T (P + P^2) U_i‖ / γ`. -/
theorem hasBlockLipschitzGradOn_drEnvelope_quad_paper (P : BlockPartition n N)
    {A : Euc n →L[ℝ] Euc n} {L : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) {ψ : Euc n → EReal}
    {γ : NNReal} (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1) (hdim : ∀ i, 0 < P.blockDim i) :
    let H := (drInvOp A γ hApsd).toContinuousLinearMap
    let Pop : Euc n →L[ℝ] Euc n := (2 : ℝ) • H - ContinuousLinearMap.id ℝ (Euc n)
    P.HasBlockLipschitzGradOn Set.univ (drEnvelope (quadFun A b) ψ γ)
      (fun i ↦ ‖(P.proj i).comp ((Pop + Pop.comp Pop).comp
        (P.embed i).toContinuousLinearMap)‖ / (γ : ℝ)) := by
  intro H Pop
  have hsharp := hasBlockLipschitzGradOn_drEnvelope_quad P hAsym hApsd hAL hL b
    hψ_prop hψ_conv hψ_lsc hγ hγL hdim
  have hdouble : ∀ i, ‖(P.proj i).comp ((Pop + Pop.comp Pop).comp
      (P.embed i).toContinuousLinearMap)‖ / (γ : ℝ) =
      2 * (‖(P.proj i).comp ((Pop + Pop.comp Pop).comp
        (P.embed i).toContinuousLinearMap)‖ / (2 * (γ : ℝ))) := fun _ ↦ by ring
  refine ⟨fun i ↦ by linarith [hsharp.1 i, hdouble i], hsharp.2.1, fun i x h hx hxh ↦
    (hsharp.2.2 i x h hx hxh).trans
      (mul_le_mul_of_nonneg_right (by linarith [hsharp.1 i, hdouble i]) (norm_nonneg h))⟩

/-- Section 2.3 (`sec:Douglas-Rachford`): full verification of Assumption 1 (`IsSmoothApprox`)
for the quadratic Douglas-Rachford envelope with sharp block Lipschitz constants
`L_i = ‖U_i^T (P + P^2) U_i‖ / (2 γ)`. -/
theorem isSmoothApprox_drEnvelope_quad (P : BlockPartition n N)
    {A : Euc n →L[ℝ] Euc n} {L FStar : ℝ}
    (hAsym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hApsd : ∀ x, 0 ≤ ⟪A x, x⟫)
    (hAL : ∀ x, ⟪A x, x⟫ ≤ L * ‖x‖ ^ 2) (hL : 0 ≤ L) (b : Euc n) {ψ : Euc n → EReal}
    {γ : NNReal} (hψ_prop : TauCeti.IsProper ψ)
    (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2}) (hψ_lsc : LowerSemicontinuous ψ)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1) (hdim : ∀ i, 0 < P.blockDim i)
    (hFStar_le : ∀ x, (FStar : EReal) ≤ (quadFun A b x : EReal) + ψ x) :
    let H := drInvOp A γ hApsd
    let Pop : Euc n →L[ℝ] Euc n :=
      (2 : ℝ) • H.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Euc n)
    IsSmoothApprox P (fun x ↦ (quadFun A b x : EReal) + ψ x) FStar
      (drEnvelope (quadFun A b) ψ γ) FStar (γ : ℝ)
      (fun x ↦ TauCeti.proximalMap ψ γ ((2 : ℝ) • H (x - (γ : ℝ) • b) - x))
      (fun x ↦ H (x - (γ : ℝ) • b)) 0
      (fun i ↦ ‖(P.proj i).comp ((Pop + Pop.comp Pop).comp
        (P.embed i).toContinuousLinearMap)‖ / (2 * (γ : ℝ))) where
  gamma_pos := NNReal.coe_pos.2 hγ
  ne_bot := fun x ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hψ_prop.ne_bot x⟩
  FStar_le := hFStar_le
  FγStar_le := (drEnvelope_quad_minimizers hAsym hApsd hAL hL b hψ_prop hψ_conv hψ_lsc
    hγ hγL hFStar_le).1
  opt_le := le_rfl
  D_nonneg := le_rfl
  lower_bound := fun x ↦ by
    simpa using (drEnvelope_quad_sandwich hAsym hApsd hAL hL b hψ_prop hψ_conv hψ_lsc
      hγ hγL.le x).1
  upper_bound := fun x ↦
    (drEnvelope_quad_sandwich hAsym hApsd hAL hL b hψ_prop hψ_conv hψ_lsc hγ hγL.le x).2
  block_lip := hasBlockLipschitzGradOn_drEnvelope_quad P hAsym hApsd hAL hL b
    hψ_prop hψ_conv hψ_lsc hγ hγL hdim
  convex := convexOn_drEnvelope_quad hAsym hApsd hAL b hψ_prop hψ_conv hψ_lsc hγ hγL.le

end DouglasRachfordEnvelope

end Papers.arxiv_2401_04640
