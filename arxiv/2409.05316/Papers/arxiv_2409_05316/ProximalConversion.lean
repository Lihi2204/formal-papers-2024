module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Yukawa, "Continuous Relaxation of
   Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion", arXiv:2409.05316 (v4),
   https://arxiv.org/abs/2409.05316, DOI: https://doi.org/10.1109/OJSP.2025.3579646. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Papers.arxiv_2409_05316.Defs
import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Proximal Conversion, Continuous Relaxation, and Surjectivity

This module formalizes Sections III-C and III-D of Masahiro Yukawa,
*"Continuous Relaxation of Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion"*,
`arXiv:2409.05316v4` (`paper_ojsp_accept.tex`, *IEEE Open Journal of Signal Processing*, 2025),
on general real Hilbert spaces under standard Lean axioms:

- **Subdifferential sum rule under quadratic perturbation**:
  $\partial(g + \frac{\delta}{2}\|\cdot\|^2) = \partial g + \delta\,\mathrm{Id}$ for
  $g \in \Gamma_0(H)$ and $\delta \ge 0$.
- **Proximal conversion**: for $\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and
  $\delta > 0$, $\mathrm{s\text{-}Prox}_{\varphi / (\delta + 1)} =
  [\mathbf{Prox}_\varphi^{-1} + \delta\,\mathrm{Id}]^{-1} \circ (\delta + 1)\,\mathrm{Id}$, with
  fixed-point, monotone-resolvent, and $(1 + 1 / \delta)$-Lipschitz convex-gradient
  representations.
- **Continuous relaxation of discontinuous selections**: characterization via
  $T^{-1}(u) \subseteq \partial\psi(u)$ on $\mathrm{ran}\,T$ and constructive relaxation via
  $\widetilde{f}$.
- **Subdifferential domain, convexity, continuity, and surjectivity**: equivalence between
  $\mathrm{dom}\,\partial f = H$ and global real-valued convexity and continuity of $f$, and
  surjectivity criteria for proximity selections and $\mathrm{s\text{-}Prox}_f$.

## Main declarations

- `mem_subdifferential_add_mul_halfNormSq_iff`, `subdifferential_add_mul_halfNormSq_eq`
- `inGamma0_div_add_one_add_inv_halfNormSq`, `isWeaklyConvexExt_div_add_one`,
  `isSingleValuedProx_inv_add_one_mul`, `isSingleValuedProx_div_add_one`, `proxConversion_set_eq`,
  `proxConversion_div_set_eq`, `eq_sProx_div_add_one_iff`, `eq_sProx_div_add_one_iff_mem_proxSet`,
  `eq_sProx_div_iff_mem_proxSet`, `sProx_inv_add_one_mul_eq_resolvent_comp`,
  `sProx_div_add_one_eq_resolvent_comp`, `exists_convexOn_hasLipschitzGrad_sProx_inv_add_one_mul`,
  `exists_convexOn_hasLipschitzGrad_sProx_div_add_one`
- `exists_isSelection_proxSet_iff_exists_opInv_subset_subdifferential`,
  `isProperPotential_fenchelConjugate_add_halfNormSq_of_isSelection`,
  `inGamma0_weaklyConvexEnv_add_halfNormSq_of_isSelection`,
  `isSelection_proxSet_weaklyConvexEnv_of_isSelection`,
  `exists_continuous_relaxation_of_isSelection_proxSet`
- `effectiveDomain_subdifferential_eq_univ_iff`,
  `effectiveDomain_subdifferential_eq_univ_iff_continuous`,
  `convex_and_continuous_of_isSelection_of_range_eq_univ`,
  `range_sProx_eq_univ_iff_convex_and_continuous`,
  `range_sProx_inv_add_one_mul_eq_univ_iff`, `range_sProx_div_add_one_eq_univ_iff`

## Source correspondence

Read against `paper_ojsp_accept.tex` (`arXiv:2409.05316v4`, Sections III-C and III-D, lines
1114–1279): Theorem 2, Remark 3, Lemma 2, and Proposition 2.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

private lemma ereal_add_coe_add_coe (a : EReal) (r s : ℝ) :
    a + (r : EReal) + (s : EReal) = a + ((r + s : ℝ) : EReal) := by
  induction a <;> simp only [EReal.bot_add, EReal.top_add_coe, ← EReal.coe_add]; congr 1; ring

private lemma ereal_sub_coe_cancel (a : EReal) (r : ℝ) :
    a - (r : EReal) + (r : EReal) = a := by
  induction a with
  | bot => simp [sub_eq_add_neg]
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe]
  | coe _ => simp only [← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring

private lemma ereal_coe_mul_add_coe_of_pos {c : ℝ} (hc : 0 < c) (a : EReal) (r : ℝ) :
    (c : EReal) * a + ((c * r : ℝ) : EReal) = (c : EReal) * (a + (r : EReal)) := by
  induction a with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.bot_add, EReal.bot_add,
      EReal.coe_mul_bot_of_pos hc]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.top_add_coe, EReal.top_add_coe,
      EReal.coe_mul_top_of_pos hc]
  | coe _ => simp only [← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

private lemma ereal_div_coe_eq_inv_mul {c : ℝ} (hc : 0 < c) (a : EReal) :
    a / (c : EReal) = ((c⁻¹ : ℝ) : EReal) * a := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  induction a with
  | bot => rw [EReal.bot_div_of_pos_ne_top hc_pos (EReal.coe_ne_top c),
      EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
  | top => rw [EReal.top_div_of_pos_ne_top hc_pos (EReal.coe_ne_top c),
      EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
  | coe _ => rw [← EReal.coe_div, ← EReal.coe_mul]; congr 1; ring

private lemma coe_mul_halfNormSq {E : Type*} [Norm E] (ρ : ℝ) (x : E) :
    (ρ : EReal) * VariationalAnalysis.halfNormSq x = (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]; congr 1; ring

private lemma toReal_add_coe {a : EReal} (hbot : a ≠ ⊥) (htop : a ≠ ⊤) (r : ℝ) :
    (a + (r : EReal)).toReal = a.toReal + r := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

private lemma isProperPotential_add_coe_mul_halfNormSq_iff {E : Type*} [Norm E] (ρ : ℝ)
    {f : E → EReal} :
    VariationalAnalysis.IsProperPotential
        (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y) ↔
      VariationalAnalysis.IsProperPotential f := by
  simp only [VariationalAnalysis.isProperPotential_iff, coe_mul_halfNormSq]
  exact ⟨fun ⟨hb, z₀, ht⟩ ↦ ⟨fun z hz ↦ hb z (by rw [hz, EReal.bot_add]),
      z₀, fun hz₀ ↦ ht (by rw [hz₀, EReal.top_add_coe])⟩,
    fun ⟨hb, z₀, ht⟩ ↦ ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hb z, EReal.coe_ne_bot _⟩,
      z₀, EReal.add_ne_top ht (EReal.coe_ne_top _)⟩⟩

/-! ### 1. Subdifferential sum rule under quadratic perturbation -/

section SubdifferentialSumRule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise subdifferential shift under nonnegative quadratic perturbation: for
$g \in \Gamma_0(H)$ and $\delta \ge 0$, $u \in \partial(g + \frac{\delta}{2}\|\cdot\|^2)(p)$ iff
$u - \delta p \in \partial g(p)$. -/
theorem mem_subdifferential_add_mul_halfNormSq_iff {g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {δ : ℝ} (hδ : 0 ≤ δ) {p u : H} :
    u ∈ TauCeti.subdifferential (innerₗ H)
        (fun y ↦ g y + (δ : EReal) * VariationalAnalysis.halfNormSq y) p ↔
      u - δ • p ∈ TauCeti.subdifferential (innerₗ H) g p := by
  let G : H → EReal := fun y ↦ g y + (δ : EReal) * VariationalAnalysis.halfNormSq y
  have hG_bot : ∀ y, G y ≠ ⊥ := fun y ↦ EReal.add_ne_bot_iff.mpr
    ⟨hg.ne_bot y, by rw [coe_mul_halfNormSq]; exact EReal.coe_ne_bot _⟩
  have hG_top : ∀ y, G y ≠ ⊤ ↔ g y ≠ ⊤ := fun y ↦ by
    dsimp only [G]; rw [coe_mul_halfNormSq]
    exact ⟨fun h ht ↦ h (by rw [ht, EReal.top_add_coe]),
      fun h ↦ EReal.add_ne_top h (EReal.coe_ne_top _)⟩
  have hG_tr : ∀ y, g y ≠ ⊤ → (G y).toReal = (g y).toReal + (δ / 2) * ‖y‖ ^ 2 := fun y hy ↦ by
    dsimp only [G]; rw [coe_mul_halfNormSq, toReal_add_coe (hg.ne_bot y) hy]
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · have hgp_top : g p ≠ ⊤ := (hG_top p).mp (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.ne_bot hgp_top]
    intro y hy_top; rw [innerₗ_apply_apply]
    set A : ℝ := (g p).toReal + ⟪y - p, u - δ • p⟫
    set B : ℝ := (g y).toReal; set C : ℝ := (δ / 2) * ‖y - p‖ ^ 2
    have hC : 0 ≤ C := by positivity
    have hstep : ∀ t : ℝ, 0 < t → t < 1 → A ≤ B + t * C := fun t ht0 ht1 ↦ by
      let z : H := (1 - t) • p + t • y
      have hz_eq : z = p + t • (y - p) := by
        dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
      have hz_top : g z ≠ ⊤ := (TauCeti.convex_setOf_ne_top hg.convex_epigraph)
        hgp_top hy_top (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hconv := (TauCeti.convexOn_toReal hg.convex_epigraph hg.ne_bot).2
        hgp_top hy_top (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu
        ((hG_top z).mpr hz_top)
      rw [hG_tr p hgp_top, hG_tr z hz_top, innerₗ_apply_apply,
        show z - p = t • (y - p) by rw [hz_eq, add_sub_cancel_left], real_inner_smul_left,
        show ‖z‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪y - p, p⟫ + t ^ 2 * ‖y - p‖ ^ 2 by
          rw [hz_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow,
            real_inner_smul_right, real_inner_comm p (y - p)]; ring] at hsub
      have ht_ineq : t * A ≤ t * B + t ^ 2 * C := by
        dsimp only [A, B, C]; rw [inner_sub_right, real_inner_smul_right]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left ht_ineq (inv_pos.mpr ht0).le
      rwa [show t⁻¹ * (t * A) = A by field_simp [ht0.ne'],
        show t⁻¹ * (t * B + t ^ 2 * C) = B + t * C by field_simp [ht0.ne']] at hmul
    by_contra hlt; push Not at hlt
    let t : ℝ := min (2⁻¹ : ℝ) ((A - B) / (2 * (C + 1)))
    have hdenom : 0 < 2 * (C + 1) := by linarith
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) hdenom)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_bound : t * (2 * (C + 1)) ≤ A - B := (le_div_iff₀ hdenom).mp (min_le_right _ _)
    nlinarith [hstep t ht0 ht1]
  · have hgp_top : g p ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hG_bot
      ((hG_top p).mpr hgp_top)]
    intro y hyG_top; have hy_top : g y ≠ ⊤ := (hG_top y).mp hyG_top
    have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv hy_top
    rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right] at hle
    rw [hG_tr p hgp_top, hG_tr y hy_top, innerₗ_apply_apply]
    have hquad : 0 ≤ (δ / 2) * ‖y - p‖ ^ 2 := by positivity
    have hin : ⟪y - p, p⟫ = ⟪y, p⟫ - ‖p‖ ^ 2 := by rw [inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith [norm_sub_sq_real y p]

/-- **Subdifferential sum rule with quadratic perturbation**: for $g \in \Gamma_0(H)$ and
$\delta \ge 0$,
$\partial(g + \frac{\delta}{2}\|\cdot\|^2)(p) = (\partial g + \delta\,\mathrm{Id})(p)$ at every
$p \in H$. -/
theorem subdifferential_add_mul_halfNormSq_eq {g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {δ : ℝ} (hδ : 0 ≤ δ) (p : H) :
    TauCeti.subdifferential (innerₗ H)
        (fun y ↦ g y + (δ : EReal) * VariationalAnalysis.halfNormSq y) p =
      MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) g)
        (MonotoneOperator.opSmul δ (MonotoneOperator.ofFun id)) p := by
  ext u
  rw [mem_subdifferential_add_mul_halfNormSq_iff hg hδ, MonotoneOperator.opSmul_ofFun,
    MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff, id_eq, exists_eq_left]
  exact ⟨fun h ↦ ⟨u - δ • p, h, sub_add_cancel u (δ • p)⟩,
    fun ⟨v, hv, hvu⟩ ↦ by rwa [← hvu, add_sub_cancel_right]⟩

end SubdifferentialSumRule

/-! ### 2. Proximal conversion for $1$-weakly-convex potentials -/

section ProximalConversion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and $\delta > 0$, then
$(\delta + 1)^{-1} \varphi + \frac{1}{2(\delta + 1)}\|\cdot\|^2 \in \Gamma_0(H)$. -/
theorem inGamma0_div_add_one_add_inv_halfNormSq {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    VariationalAnalysis.InGamma0 (fun y ↦
      (((δ + 1)⁻¹ : ℝ) : EReal) * φ y +
        (((δ + 1)⁻¹ : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) := by
  have hc : 0 < (δ + 1)⁻¹ := inv_pos.mpr (by linarith)
  convert hφ.smul_pos hc using 1; ext y
  rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul,
    ereal_coe_mul_add_coe_of_pos hc (φ y)]

/-- If $\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and $\delta > 0$, then
$\varphi / (\delta + 1)$ is $(\delta + 1)^{-1}$-weakly convex. -/
theorem isWeaklyConvexExt_div_add_one {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    IsWeaklyConvexExt (δ + 1)⁻¹ (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal)) := by
  have hfun : (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal)) = fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y :=
    funext fun y ↦ ereal_div_coe_eq_inv_mul (by linarith) (φ y)
  rw [hfun]
  exact ((inGamma0_add_coe_mul_halfNormSq_iff (E := H)).mp
    (inGamma0_div_add_one_add_inv_halfNormSq hφ hδ)).2.2

private lemma opInv_opAdd_opInv_proxSet_eq_proxSet {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) (x : H) :
    MonotoneOperator.opInv
        (MonotoneOperator.opAdd (MonotoneOperator.opInv (proxSet φ))
          (MonotoneOperator.opSmul δ (MonotoneOperator.ofFun id))) ((δ + 1) • x) =
      proxSet (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y) x := by
  have hφ_prop : VariationalAnalysis.IsProperPotential φ :=
    ((inGamma0_add_halfNormSq_iff (E := H)).mp hφ).1
  have hγ : 0 < (δ + 1)⁻¹ := inv_pos.mpr (by linarith)
  have hop_inv : MonotoneOperator.opInv (proxSet φ) =
      TauCeti.subdifferential (innerₗ H) (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) := by
    rw [proxSet_eq_opInv_subdifferential hφ_prop, MonotoneOperator.opInv_opInv]
  have hfun_eq : (fun y ↦ φ y + ((((δ + 1)⁻¹)⁻¹ : ℝ) : EReal) *
        VariationalAnalysis.halfNormSq y) =
      fun y ↦ (φ y + VariationalAnalysis.halfNormSq y) +
        (δ : EReal) * VariationalAnalysis.halfNormSq y := by
    ext y; rw [inv_inv, coe_mul_halfNormSq, coe_mul_halfNormSq,
      VariationalAnalysis.halfNormSq_apply, ereal_add_coe_add_coe]; congr 2; ring
  have hsum : MonotoneOperator.opAdd (MonotoneOperator.opInv (proxSet φ))
        (MonotoneOperator.opSmul δ (MonotoneOperator.ofFun id)) =
      TauCeti.subdifferential (innerₗ H)
        (fun y ↦ φ y + ((((δ + 1)⁻¹)⁻¹ : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) := by
    ext p u; rw [hop_inv, hfun_eq, subdifferential_add_mul_halfNormSq_eq hφ hδ.le p]
  rw [proxSet_const_mul_eq_proxSetIdx hγ φ, proxSetIdx_eq_opInv_subdifferential_comp hφ_prop hγ,
    hsum, inv_inv]

/-- Single-valuedness of $\mathbf{Prox}_{(\delta + 1)^{-1} \varphi}$ for
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and $\delta > 0$. -/
theorem isSingleValuedProx_inv_add_one_mul [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    IsSingleValuedProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y) :=
  isSingleValuedProx_of_inGamma0_add (inv_lt_one_of_one_lt₀ (by linarith))
    (inGamma0_div_add_one_add_inv_halfNormSq hφ hδ)

/-- Division-form single-valuedness of $\mathbf{Prox}_{\varphi / (\delta + 1)}$. -/
theorem isSingleValuedProx_div_add_one [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    IsSingleValuedProx (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal)) := by
  simpa only [ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1)] using
    isSingleValuedProx_inv_add_one_mul hφ hδ

/-- **Proximal conversion (double-inversion identity)**: if
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and $\delta > 0$, then
$[\mathbf{Prox}_\varphi^{-1} + \delta\,\mathrm{Id}]^{-1}((\delta + 1) x) =
\{\mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \varphi}(x)\}$ at every $x \in H$. -/
theorem proxConversion_set_eq [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) (x : H) :
    MonotoneOperator.opInv
        (MonotoneOperator.opAdd (MonotoneOperator.opInv (proxSet φ))
          (MonotoneOperator.opSmul δ (MonotoneOperator.ofFun id))) ((δ + 1) • x) =
      {sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y) x} := by
  rw [opInv_opAdd_opInv_proxSet_eq_proxSet hφ hδ x,
    (isSingleValuedProx_inv_add_one_mul hφ hδ).proxSet_eq_singleton_sProx x]

/-- Division-form proximal conversion identity for
$\mathrm{s\text{-}Prox}_{\varphi / (\delta + 1)}$. -/
theorem proxConversion_div_set_eq [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) (x : H) :
    MonotoneOperator.opInv
        (MonotoneOperator.opAdd (MonotoneOperator.opInv (proxSet φ))
          (MonotoneOperator.opSmul δ (MonotoneOperator.ofFun id))) ((δ + 1) • x) =
      {sProx (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal)) x} := by
  simpa only [ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1)] using
    proxConversion_set_eq hφ hδ x

/-- Pointwise operator-sum characterization of proximal conversion:
$p = \mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \varphi}(x)$ iff
$(\delta + 1) x \in (\mathbf{Prox}_\varphi^{-1} + \delta\,\mathrm{Id})(p)$. -/
theorem eq_sProx_div_add_one_iff [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) {x p : H} :
    p = sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y) x ↔
      (δ + 1) • x ∈ MonotoneOperator.opAdd (MonotoneOperator.opInv (proxSet φ))
        (MonotoneOperator.opSmul δ (MonotoneOperator.ofFun id)) p := by
  rw [← Set.mem_singleton_iff, ← proxConversion_set_eq hφ hδ x, MonotoneOperator.mem_opInv_iff]

/-- Fixed-point inclusion characterization of proximal conversion:
$p = \mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \varphi}(x) \iff
p \in \mathbf{Prox}_\varphi((\delta + 1) x - \delta p)$. -/
theorem eq_sProx_div_add_one_iff_mem_proxSet [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) {x p : H} :
    p = sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y) x ↔
      p ∈ proxSet φ ((δ + 1) • x - δ • p) := by
  rw [eq_sProx_div_add_one_iff hφ hδ, MonotoneOperator.opSmul_ofFun,
    MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, id_eq,
    exists_eq_left]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ by
      rwa [show (δ + 1) • x - δ • p = u by rw [← heq, add_sub_cancel_right]],
    fun hp ↦ ⟨(δ + 1) • x - δ • p, hp, sub_add_cancel _ _⟩⟩

/-- Division-form fixed-point inclusion characterization for
$\mathrm{s\text{-}Prox}_{\varphi / (\delta + 1)}$. -/
theorem eq_sProx_div_iff_mem_proxSet [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) {x p : H} :
    p = sProx (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal)) x ↔
      p ∈ proxSet φ ((δ + 1) • x - δ • p) := by
  simpa only [ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1)] using
    eq_sProx_div_add_one_iff_mem_proxSet hφ hδ

/-- Single-valued resolvent representation of proximal conversion:
$\mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \varphi} =
(z \mapsto J_{\delta^{-1} \mathbf{Prox}_\varphi^{-1}}(\delta^{-1} z)) \circ
((\delta + 1)\,\mathrm{Id})$. -/
theorem sProx_inv_add_one_mul_eq_resolvent_comp [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y) =
      (fun z ↦ MonotoneOperator.resolvent
        (MonotoneOperator.opSmul δ⁻¹ (MonotoneOperator.opInv (proxSet φ))) 1 (δ⁻¹ • z)) ∘
        (fun x ↦ (δ + 1) • x) := by
  have hop_inv : MonotoneOperator.opInv (proxSet φ) =
      TauCeti.subdifferential (innerₗ H) (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) := by
    rw [proxSet_eq_opInv_subdifferential ((inGamma0_add_halfNormSq_iff (E := H)).mp hφ).1,
      MonotoneOperator.opInv_opInv]
  have hmax : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opSmul δ⁻¹ (MonotoneOperator.opInv (proxSet φ))) := by
    rw [hop_inv]
    exact (MonotoneOperator.isMaximalMonotone_subdifferential
      hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous).opSmul (inv_pos.mpr hδ)
  ext x; simp only [Function.comp_apply]
  rw [hmax.eq_resolvent_iff_mem zero_lt_one, inv_one, one_smul, MonotoneOperator.mem_opSmul_iff]
  refine ⟨δ • (δ⁻¹ • (δ + 1) • x - sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y) x), ?_,
    inv_smul_smul₀ hδ.ne' _⟩
  rw [MonotoneOperator.mem_opInv_iff, smul_sub, smul_inv_smul₀ hδ.ne']
  exact (eq_sProx_div_add_one_iff_mem_proxSet hφ hδ).mp rfl

/-- Division-form resolvent representation of
$\mathrm{s\text{-}Prox}_{\varphi / (\delta + 1)}$. -/
theorem sProx_div_add_one_eq_resolvent_comp [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    sProx (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal)) =
      (fun z ↦ MonotoneOperator.resolvent
        (MonotoneOperator.opSmul δ⁻¹ (MonotoneOperator.opInv (proxSet φ))) 1 (δ⁻¹ • z)) ∘
        (fun x ↦ (δ + 1) • x) := by
  simpa only [ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1)] using
    sProx_inv_add_one_mul_eq_resolvent_comp hφ hδ

/-- **MoL-Grad denoiser property of proximal conversion**: if
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and $\delta > 0$, then
$\mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \varphi}$ is the $(1 + 1 / \delta)$-Lipschitz
gradient of a Fréchet-differentiable convex function $\psi : H \to \mathbb{R}$. -/
theorem exists_convexOn_hasLipschitzGrad_sProx_inv_add_one_mul [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : H → ℝ, ConvexOn ℝ Set.univ ψ ∧
      TauCeti.HasLipschitzGrad (1 + 1 / δ) ψ
        (sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y)) := by
  have hc : 0 < δ + 1 := by linarith
  set β : ℝ := δ / (δ + 1)
  have h1β : 1 - β = (δ + 1)⁻¹ := by dsimp only [β]; field_simp [hc.ne']; ring
  have hg : VariationalAnalysis.InGamma0 (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y +
      ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) :=
    h1β ▸ inGamma0_div_add_one_add_inv_halfNormSq hφ hδ
  obtain ⟨ψ, hψ_conv, hLip, _, _⟩ :=
    exists_convexOn_hasLipschitzGrad_of_sProx (div_pos hδ hc) hg rfl
  rw [show β⁻¹ = 1 + 1 / δ by dsimp only [β]; field_simp [hδ.ne', hc.ne']] at hLip
  exact ⟨ψ, hψ_conv, hLip⟩

/-- Division-form MoL-Grad denoiser property for
$\mathrm{s\text{-}Prox}_{\varphi / (\delta + 1)}$. -/
theorem exists_convexOn_hasLipschitzGrad_sProx_div_add_one [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : H → ℝ, ConvexOn ℝ Set.univ ψ ∧
      TauCeti.HasLipschitzGrad (1 + 1 / δ) ψ
        (sProx (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal))) := by
  simpa only [ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1)] using
    exists_convexOn_hasLipschitzGrad_sProx_inv_add_one_mul hφ hδ

end ProximalConversion

/-! ### 3. Continuous relaxation of discontinuous proximity selections -/

section ContinuousRelaxation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $T : H \to H$ is a selection of $\mathbf{Prox}_f$ for some proper potential $f$
iff there exists a proper potential $\psi$ such that $T^{-1}(u) \subseteq \partial \psi(u)$ for
every $u \in \mathrm{ran}\,T$. -/
theorem exists_isSelection_proxSet_iff_exists_opInv_subset_subdifferential (T : H → H) :
    (∃ f : H → EReal, VariationalAnalysis.IsProperPotential f ∧ IsSelection T (proxSet f)) ↔
      ∃ ψ : H → EReal, VariationalAnalysis.IsProperPotential ψ ∧
        ∀ u ∈ Set.range T,
          MonotoneOperator.opInv (MonotoneOperator.ofFun T) u ⊆
            TauCeti.subdifferential (innerₗ H) ψ u := by
  refine ⟨fun ⟨f, hf, hT⟩ ↦ ?_, fun ⟨ψ, hψ, hsub⟩ ↦ ?_⟩
  · refine ⟨fun y ↦ f y + VariationalAnalysis.halfNormSq y,
      by simpa only [EReal.coe_one, one_mul] using
        (isProperPotential_add_coe_mul_halfNormSq_iff 1 (f := f)).mpr hf,
      fun u _ x hx ↦ ?_⟩
    rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff] at hx
    have hmem : T x ∈ proxSet f x := hT.mem x
    rwa [congrFun (proxSet_eq_opInv_subdifferential hf) x, MonotoneOperator.mem_opInv_iff, ← hx]
      at hmem
  · let f : H → EReal := fun y ↦ ψ y - VariationalAnalysis.halfNormSq y
    have hf_add : (fun y ↦ f y + VariationalAnalysis.halfNormSq y) = ψ := by
      ext y; dsimp only [f]; rw [VariationalAnalysis.halfNormSq_apply, ereal_sub_coe_cancel]
    have hf_prop : VariationalAnalysis.IsProperPotential f :=
      (isProperPotential_add_coe_mul_halfNormSq_iff 1).mp
        (by simpa only [EReal.coe_one, one_mul, hf_add] using hψ)
    refine ⟨f, hf_prop, isSelection_iff.mpr fun x ↦ ?_⟩
    rw [congrFun (proxSet_eq_opInv_subdifferential hf_prop) x, MonotoneOperator.mem_opInv_iff,
      hf_add]
    exact hsub (T x) ⟨x, rfl⟩ (by simp)

/-- If $T : H \to H$ is a selection of $\mathbf{Prox}_f$ for a proper potential $f$, then the
Fenchel conjugate $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is automatically proper. -/
theorem isProperPotential_fenchelConjugate_add_halfNormSq_of_isSelection {T : H → H}
    {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hT : IsSelection T (proxSet f)) :
    VariationalAnalysis.IsProperPotential
      (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) := by
  let g : H → EReal := fun y ↦ f y + VariationalAnalysis.halfNormSq y
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hgz₀_bot : g z₀ ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot z₀, VariationalAnalysis.halfNormSq_ne_bot z₀⟩
  have hgz₀_top : g z₀ ≠ ⊤ := EReal.add_ne_top hz₀ (VariationalAnalysis.halfNormSq_ne_top z₀)
  refine ⟨fun u ↦ ?_, 0, ?_⟩
  · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H) g z₀ u
    rw [← EReal.coe_toReal hgz₀_top hgz₀_bot, ← EReal.coe_sub] at hle
    exact ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le hle)
  · have h0 : T 0 ∈ proxSet f 0 := hT.mem 0
    rw [congrFun (proxSet_eq_opInv_subdifferential hf) 0, MonotoneOperator.mem_opInv_iff] at h0
    exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) h0

private lemma inGamma0_fenchelConjugate_add_halfNormSq_of_isSelection {T : H → H}
    {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hT : IsSelection T (proxSet f)) :
    VariationalAnalysis.InGamma0
      (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) :=
  VariationalAnalysis.inGamma0_iff.mpr
    ⟨isProperPotential_fenchelConjugate_add_halfNormSq_of_isSelection hf hT,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) _⟩

/-- On a complete real Hilbert space, if $T$ is a selection of $\mathbf{Prox}_f$ for a proper
potential $f$, then $\widetilde{f} + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$. -/
theorem inGamma0_weaklyConvexEnv_add_halfNormSq_of_isSelection [CompleteSpace H] {T : H → H}
    {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hT : IsSelection T (proxSet f)) :
    VariationalAnalysis.InGamma0
      (fun y ↦ weaklyConvexEnv f y + VariationalAnalysis.halfNormSq y) := by
  have heq : (fun y ↦ weaklyConvexEnv f y + VariationalAnalysis.halfNormSq y) =
      TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H)
        (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) := by
    ext y; rw [weaklyConvexEnv_apply, VariationalAnalysis.halfNormSq_apply, ereal_sub_coe_cancel]
  rw [heq]; exact (inGamma0_fenchelConjugate_add_halfNormSq_of_isSelection hf hT).fenchelConjugate

/-- On a complete real Hilbert space, every selection $T$ of $\mathbf{Prox}_f$ for a proper
potential $f$ is also a selection of $\mathbf{Prox}_{\widetilde{f}}$. -/
theorem isSelection_proxSet_weaklyConvexEnv_of_isSelection [CompleteSpace H] {T : H → H}
    {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hT : IsSelection T (proxSet f)) :
    IsSelection T (proxSet (weaklyConvexEnv f)) := by
  have hg_star := inGamma0_fenchelConjugate_add_halfNormSq_of_isSelection hf hT
  have henv_prop : VariationalAnalysis.IsProperPotential (weaklyConvexEnv f) :=
    ((inGamma0_add_halfNormSq_iff (E := H)).mp
      (inGamma0_weaklyConvexEnv_add_halfNormSq_of_isSelection hf hT)).1
  have heq : (fun y ↦ weaklyConvexEnv f y + VariationalAnalysis.halfNormSq y) =
      TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H)
        (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) := by
    ext y; rw [weaklyConvexEnv_apply, VariationalAnalysis.halfNormSq_apply, ereal_sub_coe_cancel]
  have hprox : proxSet (weaklyConvexEnv f) = MonotoneOperator.opInv
      (TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H)
          (fun y ↦ f y + VariationalAnalysis.halfNormSq y)))) :=
    (proxSet_eq_opInv_subdifferential henv_prop).trans
      (congrArg (fun h ↦ MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ H) h)) heq)
  refine isSelection_iff.mpr fun x ↦ ?_
  have hx : T x ∈ proxSet f x := hT.mem x
  rw [congrFun (proxSet_eq_opInv_subdifferential hf) x] at hx
  rw [congrFun hprox x, MonotoneOperator.mem_opInv_iff]
  exact (hg_star.mem_subdifferential_fenchelConjugate_iff (x := x) (y := T x)).mpr
    (opInv_subdifferential_subset_subdifferential_fenchelConjugate
      (fun y : H ↦ f y + VariationalAnalysis.halfNormSq y) x hx)

/-- **Constructive continuous relaxation of discontinuous proximity selections**: if $T : H \to H$
is a selection of $\mathbf{Prox}_f$ for a proper potential $f$ on a complete real Hilbert space,
then $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper,
$\widetilde{f} + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$, $T$ is a selection of
$\mathbf{Prox}_{\widetilde{f}}$, and for every $\delta > 0$ the converted proximity operator
$\mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \widetilde{f}}$ is the $(1 + 1 / \delta)$-Lipschitz
gradient of a Fréchet-differentiable convex function on $H$. -/
theorem exists_continuous_relaxation_of_isSelection_proxSet [CompleteSpace H] {T : H → H}
    {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    (hT : IsSelection T (proxSet f)) :
    VariationalAnalysis.IsProperPotential
        (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) ∧
      VariationalAnalysis.InGamma0
        (fun y ↦ weaklyConvexEnv f y + VariationalAnalysis.halfNormSq y) ∧
      IsSelection T (proxSet (weaklyConvexEnv f)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ψ : H → ℝ, ConvexOn ℝ Set.univ ψ ∧
        TauCeti.HasLipschitzGrad (1 + 1 / δ) ψ
          (sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * weaklyConvexEnv f y)) :=
  ⟨isProperPotential_fenchelConjugate_add_halfNormSq_of_isSelection hf hT,
    inGamma0_weaklyConvexEnv_add_halfNormSq_of_isSelection hf hT,
    isSelection_proxSet_weaklyConvexEnv_of_isSelection hf hT,
    fun _ hδ ↦ exists_convexOn_hasLipschitzGrad_sProx_inv_add_one_mul
      (inGamma0_weaklyConvexEnv_add_halfNormSq_of_isSelection hf hT) hδ⟩

end ContinuousRelaxation

/-! ### 4. Subdifferential domain, convexity, continuity, and surjectivity -/

section SurjectivityAndContinuity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Characterization of full subdifferential domain**: for a proper function
$f : H \to (-\infty, +\infty]$ on a complete real Hilbert space, $\mathrm{dom}\,\partial f = H$
iff $f$ is finite everywhere and $x \mapsto (f(x)).\mathrm{toReal}$ is convex and continuous on
$H$. -/
theorem effectiveDomain_subdifferential_eq_univ_iff {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) :
    MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ H) f) = Set.univ ↔
      (∀ x : H, f x ≠ ⊤) ∧ ConvexOn ℝ Set.univ (fun x ↦ (f x).toReal) ∧
        Continuous (fun x ↦ (f x).toReal) := by
  refine ⟨fun hdom ↦ ?_, fun ⟨hfin, hconv, hcont⟩ ↦ ?_⟩
  · have hsub_ne : ∀ x : H, (TauCeti.subdifferential (innerₗ H) f x).Nonempty := fun x ↦
      MonotoneOperator.mem_effectiveDomain_iff.mp (hdom ▸ Set.mem_univ x)
    have hfin : ∀ x : H, f x ≠ ⊤ := fun x ↦
      let ⟨_, hu⟩ := hsub_ne x; TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
    have hbiconj : TauCeti.fenchelConjugate (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) f) = f := by
      ext x; obtain ⟨_, hu⟩ := hsub_ne x
      simpa only [flip_innerₗ] using
        TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hu
    have hg0 : VariationalAnalysis.InGamma0 f := (inGamma0_iff_biconjugate_eq hf).mpr hbiconj
    have hdom_f : {x : H | f x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hfin
    have hconv : ConvexOn ℝ Set.univ (fun x ↦ (f x).toReal) :=
      hdom_f ▸ TauCeti.convexOn_toReal hg0.convex_epigraph hg0.ne_bot
    let F : ℕ → Set H := fun n ↦ {x : H | f x ≤ (n : EReal)}
    have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
      (lowerSemicontinuous_iff_isClosed_preimage.mp hg0.lowerSemicontinuous) (n : EReal)
    have hU : (⋃ n : ℕ, F n) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (f x).toReal
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩; change f x ≤ (n : EReal)
      rw [← EReal.coe_toReal (hfin x) (hg0.ne_bot x)]; exact_mod_cast hn
    obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hU
    have hbdd : (𝓝 x₀).IsBoundedUnder (· ≤ ·) (fun x ↦ (f x).toReal) :=
      ⟨(n : ℝ), Filter.eventually_map.mpr <|
        Filter.mem_of_superset (isOpen_interior.mem_nhds hx₀) fun x hx ↦ by
          have hle : f x ≤ (n : EReal) := interior_subset hx
          rw [← EReal.coe_toReal (hfin x) (hg0.ne_bot x)] at hle; exact_mod_cast hle⟩
    have htfae :
        (∃ x₀ ∈ (Set.univ : Set H), (𝓝 x₀).IsBoundedUnder (· ≤ ·) (fun x ↦ (f x).toReal)) ↔
          ContinuousOn (fun x ↦ (f x).toReal) Set.univ :=
      (hconv.continuousOn_tfae isOpen_univ Set.univ_nonempty).out 4 2
    exact ⟨hfin, hconv, continuousOn_univ.mp (htfae.mp ⟨x₀, Set.mem_univ x₀, hbdd⟩)⟩
  · have hf_eq : f = fun x ↦ ((f x).toReal : EReal) :=
      funext fun x ↦ (EReal.coe_toReal (hfin x) (hf.ne_bot x)).symm
    have hg0 : VariationalAnalysis.InGamma0 f :=
      hf_eq ▸ inGamma0_coe_of_convexOn_of_continuous hconv hcont
    have hint := hg0.interior_effDom_subset_effectiveDomain_subdifferential
    rw [Set.eq_univ_of_forall (s := {x : H | f x ≠ ⊤}) hfin, interior_univ] at hint
    exact Set.eq_univ_of_univ_subset hint

/-- Extended-real continuity form of `effectiveDomain_subdifferential_eq_univ_iff`. -/
theorem effectiveDomain_subdifferential_eq_univ_iff_continuous {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) :
    MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ H) f) = Set.univ ↔
      (∀ x : H, f x ≠ ⊤) ∧ ConvexOn ℝ Set.univ (fun x ↦ (f x).toReal) ∧ Continuous f := by
  rw [effectiveDomain_subdifferential_eq_univ_iff hf]
  refine and_congr_right fun hfin ↦ and_congr_right fun _ ↦ ?_
  have hf_eq : f = ((↑) : ℝ → EReal) ∘ fun x ↦ (f x).toReal :=
    funext fun x ↦ (EReal.coe_toReal (hfin x) (hf.ne_bot x)).symm
  rw [hf_eq]
  exact EReal.isOpenEmbedding_coe.isInducing.continuous_iff (f := fun x : H ↦ (f x).toReal)

/-- **Surjectivity of a proximity selection implies $1$-weak convexity and continuity**: if $f$
is proper and $U : H \to H$ is a surjective selection of $\mathbf{Prox}_f$, then
$f + \frac{1}{2}\|\cdot\|^2$ is finite everywhere, convex, and continuous on $H$. -/
theorem convex_and_continuous_of_isSelection_of_range_eq_univ {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) {U : H → H} (hU : IsSelection U (proxSet f))
    (hrange : Set.range U = Set.univ) :
    (∀ x : H, f x + VariationalAnalysis.halfNormSq x ≠ ⊤) ∧
      ConvexOn ℝ Set.univ (fun x ↦ (f x + VariationalAnalysis.halfNormSq x).toReal) ∧
      Continuous (fun x ↦ (f x + VariationalAnalysis.halfNormSq x).toReal) := by
  let g : H → EReal := fun x ↦ f x + VariationalAnalysis.halfNormSq x
  have hg : VariationalAnalysis.IsProperPotential g := by
    simpa only [g, EReal.coe_one, one_mul] using
      (isProperPotential_add_coe_mul_halfNormSq_iff 1 (f := f)).mpr hf
  refine (effectiveDomain_subdifferential_eq_univ_iff hg).mp (Set.eq_univ_of_forall fun p ↦ ?_)
  obtain ⟨x, rfl⟩ : p ∈ Set.range U := hrange ▸ Set.mem_univ p
  have hmem : U x ∈ proxSet f x := hU.mem x
  rw [congrFun (proxSet_eq_opInv_subdifferential hf) x, MonotoneOperator.mem_opInv_iff] at hmem
  exact ⟨x, hmem⟩

/-- **Surjectivity equivalence for single-valued proximity operators**: when $f$ is proper and
$\mathbf{Prox}_f$ is single-valued, $\mathrm{ran}\,\mathrm{s\text{-}Prox}_f = H$ iff
$f + \frac{1}{2}\|\cdot\|^2$ is finite everywhere, convex, and continuous on $H$. -/
theorem range_sProx_eq_univ_iff_convex_and_continuous {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) (hsv : IsSingleValuedProx f) :
    Set.range (sProx f) = Set.univ ↔
      (∀ x : H, f x + VariationalAnalysis.halfNormSq x ≠ ⊤) ∧
        ConvexOn ℝ Set.univ (fun x ↦ (f x + VariationalAnalysis.halfNormSq x).toReal) ∧
        Continuous (fun x ↦ (f x + VariationalAnalysis.halfNormSq x).toReal) := by
  refine ⟨convex_and_continuous_of_isSelection_of_range_eq_univ hf hsv.isSelection_sProx,
    fun h ↦ Set.eq_univ_of_forall fun p ↦ ?_⟩
  let g : H → EReal := fun x ↦ f x + VariationalAnalysis.halfNormSq x
  have hg : VariationalAnalysis.IsProperPotential g := by
    simpa only [g, EReal.coe_one, one_mul] using
      (isProperPotential_add_coe_mul_halfNormSq_iff 1 (f := f)).mpr hf
  have hdom := (effectiveDomain_subdifferential_eq_univ_iff hg).mpr h
  obtain ⟨x, hx⟩ : (TauCeti.subdifferential (innerₗ H) g p).Nonempty :=
    MonotoneOperator.mem_effectiveDomain_iff.mp (hdom ▸ Set.mem_univ p)
  refine ⟨x, Eq.symm <| hsv.eq_sProx_iff_mem_proxSet.mpr ?_⟩
  rwa [congrFun (proxSet_eq_opInv_subdifferential hf) x, MonotoneOperator.mem_opInv_iff]

/-- For $\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and $\delta > 0$, the converted
proximity operator $\mathrm{s\text{-}Prox}_{(\delta + 1)^{-1} \varphi}$ is surjective iff
$\varphi$ is finite everywhere and continuous on $H$. -/
theorem range_sProx_inv_add_one_mul_eq_univ_iff {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    Set.range (sProx (fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y)) = Set.univ ↔
      (∀ x : H, φ x ≠ ⊤) ∧ Continuous (fun x ↦ (φ x).toReal) := by
  have hc : 0 < δ + 1 := by linarith
  let φδ : H → EReal := fun y ↦ (((δ + 1)⁻¹ : ℝ) : EReal) * φ y
  have hφ_prop : VariationalAnalysis.IsProperPotential φ :=
    ((inGamma0_add_halfNormSq_iff (E := H)).mp hφ).1
  have hφδ_g0 := inGamma0_div_add_one_add_inv_halfNormSq hφ hδ
  have hφδ_add_g0 : VariationalAnalysis.InGamma0
      (fun y ↦ φδ y + VariationalAnalysis.halfNormSq y) := by
    have heq : (fun y ↦ φδ y + VariationalAnalysis.halfNormSq y) =
        fun y ↦ (φδ y + (((δ + 1)⁻¹ : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) +
          ((δ / (δ + 1) : ℝ) : EReal) * VariationalAnalysis.halfNormSq y := by
      ext y; rw [coe_mul_halfNormSq, coe_mul_halfNormSq, VariationalAnalysis.halfNormSq_apply,
        ereal_add_coe_add_coe]; congr 2; field_simp [hc.ne']; ring
    rw [heq]; exact hφδ_g0.add_coe_mul_halfNormSq (div_pos hδ hc).le
  rw [range_sProx_eq_univ_iff_convex_and_continuous
    ((inGamma0_add_coe_mul_halfNormSq_iff (E := H)).mp hφδ_g0).1
    (isSingleValuedProx_inv_add_one_mul hφ hδ)]
  have hfin_iff : (∀ x : H, φδ x + VariationalAnalysis.halfNormSq x ≠ ⊤) ↔ ∀ x : H, φ x ≠ ⊤ :=
    forall_congr' fun x ↦ by
      dsimp only [φδ]; rw [VariationalAnalysis.halfNormSq_apply]
      refine ⟨fun h ht ↦ h (by rw [ht, EReal.coe_mul_top_of_pos (inv_pos.mpr hc),
          EReal.top_add_coe]), fun h ↦ EReal.add_ne_top ?_ (EReal.coe_ne_top _)⟩
      rw [← EReal.coe_toReal h (hφ_prop.ne_bot x), ← EReal.coe_mul]; exact EReal.coe_ne_top _
  refine ⟨fun ⟨hfin, _, hcont⟩ ↦ ?_, fun ⟨hfin, hcont⟩ ↦ ?_⟩
  · have hfin' := hfin_iff.mp hfin
    have htr_eq : (fun x ↦ (φ x).toReal) = fun x ↦
        (δ + 1) * ((φδ x + VariationalAnalysis.halfNormSq x).toReal - (2 : ℝ)⁻¹ * ‖x‖ ^ 2) := by
      ext x; dsimp only [φδ]
      rw [← EReal.coe_toReal (hfin' x) (hφ_prop.ne_bot x), VariationalAnalysis.halfNormSq_apply,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
      field_simp [hc.ne']; ring
    refine ⟨hfin', ?_⟩; rw [htr_eq]
    exact continuous_const.mul (hcont.sub (continuous_const.mul (continuous_norm.pow 2)))
  · have hfin' := hfin_iff.mpr hfin
    have hdom_g : {x : H | φδ x + VariationalAnalysis.halfNormSq x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall hfin'
    have htr_eq : (fun x ↦ (φδ x + VariationalAnalysis.halfNormSq x).toReal) =
        fun x ↦ (δ + 1)⁻¹ * (φ x).toReal + (2 : ℝ)⁻¹ * ‖x‖ ^ 2 := by
      ext x; dsimp only [φδ]
      rw [← EReal.coe_toReal (hfin x) (hφ_prop.ne_bot x), VariationalAnalysis.halfNormSq_apply,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
    refine ⟨hfin', hdom_g ▸ TauCeti.convexOn_toReal hφδ_add_g0.convex_epigraph hφδ_add_g0.ne_bot,
      ?_⟩
    rw [htr_eq]
    exact (continuous_const.mul hcont).add (continuous_const.mul (continuous_norm.pow 2))

/-- Division-form surjectivity criterion for $\mathrm{s\text{-}Prox}_{\varphi / (\delta + 1)}$. -/
theorem range_sProx_div_add_one_eq_univ_iff {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y))
    {δ : ℝ} (hδ : 0 < δ) :
    Set.range (sProx (fun y ↦ φ y / ((δ + 1 : ℝ) : EReal))) = Set.univ ↔
      (∀ x : H, φ x ≠ ⊤) ∧ Continuous (fun x ↦ (φ x).toReal) := by
  simpa only [ereal_div_coe_eq_inv_mul (by linarith : 0 < δ + 1)] using
    range_sProx_inv_add_one_mul_eq_univ_iff hφ hδ

end SurjectivityAndContinuity

end Papers.arxiv_2409_05316
