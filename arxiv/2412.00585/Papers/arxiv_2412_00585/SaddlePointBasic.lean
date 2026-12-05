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

public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2412_00585.Basic

/-!
# Saddle-Point Problem Setup, IPPF Framework, and CS-SPP / PB-SPP Instances

Foundational definitions, oracle assumptions (B1)–(B3), (B5), approximate saddle-point
equivalences, the Inexact Proximal Point Framework (IPPF), and its CS-SPP and PB-SPP instances
for convex-concave nonsmooth composite saddle-point problems.

## Main declarations

* `Papers.arxiv_2412_00585.sppObj`, `sppPrimalVal`, `sppDualVal`, `sppGapFun`,
  `IsEpsSaddlePoint`, `isEpsSaddlePoint_iff`, `abs_sppObj_sub_saddle_le_of_isEpsSaddlePoint`.
* `Papers.arxiv_2412_00585.IsSppOracle`, `spp_lipschitz_x`, `spp_lipschitz_y`,
  `spp_sub_linX_le`, `spp_linY_sub_le`.
* `Papers.arxiv_2412_00585.IsIppfStep`, `mem_approxSubdifferential_sppGapFun_iff`.
* `Papers.arxiv_2412_00585.IsCsSppStep`, `csSppStep_isIppfStep`.
* `Papers.arxiv_2412_00585.pbSppEpsX`, `pbSppEpsY`, `pbSppGapX`, `pbSppGapY`,
  `pbSpp_ippf_identity`, `pbSppStep_isIppfStep`.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`):

* Section 4, (B1)–(B5), `\label{eq:spp-yk}`: `sppObj`, `sppPrimalVal`, `sppDualVal`, `sppGapFun`,
  `IsEpsSaddlePoint`, `IsSppOracle`, `IsCsSppStep`.
* Section 4.1, `\label{prop:CS-SPP-IPPF}`: `IsIppfStep`,
  `mem_approxSubdifferential_sppGapFun_iff`, `csSppStep_isIppfStep`.
* Section 4.2, `\label{prop:PB-SPP-IPPF}` and
  Appendix A: `isEpsSaddlePoint_iff`,
  `abs_sppObj_sub_saddle_le_of_isEpsSaddlePoint`, `pbSpp_ippf_identity`, `pbSppStep_isIppfStep`.

## Formalization Notes

* In Algorithm 3 (IPPF, `main.tex:1005–1021`), the paper states `\varepsilon_k > 0`, whereas
  `prop:CS-SPP-IPPF` and `prop:PB-SPP-IPPF` can yield `\varepsilon_k = 0` (e.g. for affine `f`);
  `IsIppfStep` uses `0 ≤ \varepsilon`.
* In `def:tj-xy`, the dual gap is misprinted as `d_k^\lambda(\tilde y_k) - m_k^x`; `pbSppGapY`
  uses the intended `m_k^y`.
* In `prop:PB-SPP-IPPF` and `subsec:pf-PB-IPPF`, the identity misses a factor of `2`, claiming
  `\delta_k = \lambda_k \bar\varepsilon / 2`; `pbSpp_ippf_identity` yields `2 \lambda_k (t_k^x +
  t_k^y) ≤ \lambda_k \bar\varepsilon`, giving the sharp `\delta_k = \lambda_k \bar\varepsilon`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Optimization

/-- Compatibility alias for `TauCeti.epsSubdifferential` with `(B, ε, f, x)` argument order. -/
abbrev approxSubdifferential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (ε : ℝ) (f : E → EReal) (x : E) :
    Set F :=
  TauCeti.epsSubdifferential B f ε x

end Optimization

namespace Papers.arxiv_2412_00585

private lemma ereal_add_ne_top_iff' {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma convex_epigraph_coe_affine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (s x₀ : H) :
    Convex ℝ {p : H × ℝ | ((c + ⟪s, p.1 - x₀⟫ : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  have hsub : a • p.1 + b • q.1 - x₀ = a • (p.1 - x₀) + b • (q.1 - x₀) := by
    rw [smul_sub, smul_sub]
    have hx : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hx]
    abel
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-! ### Saddle-point objective, envelopes, gap function, and decoupled objectives -/

section BareTypes

variable {H₁ H₂ : Type*}

/-- Composite saddle-point objective `\phi(x, y) = f(x, y) + h_1(x) - h_2(y)` via real
representatives on `\mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`. -/
def sppObj (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (x : H₁) (y : H₂) : ℝ :=
  f x y + (h₁ x).toReal - (h₂ y).toReal
theorem sppObj_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (x : H₁) (y : H₂) :
    sppObj f h₁ h₂ x y = f x y + (h₁ x).toReal - (h₂ y).toReal := by rfl

/-- Primal envelope `\varphi(x) = \sup_{y \in \mathrm{dom}\,h_2} \phi(x, y)`. -/
def sppPrimalVal (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (x : H₁) : EReal :=
  ⨆ y ∈ {v : H₂ | h₂ v ≠ ⊤}, (sppObj f h₁ h₂ x y : EReal)
theorem sppPrimalVal_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (x : H₁) :
    sppPrimalVal f h₁ h₂ x = ⨆ y ∈ {v : H₂ | h₂ v ≠ ⊤}, (sppObj f h₁ h₂ x y : EReal) := by rfl

theorem le_sppPrimalVal (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) {h₂ : H₂ → EReal}
    (x : H₁) {y : H₂} (hy : h₂ y ≠ ⊤) :
    (sppObj f h₁ h₂ x y : EReal) ≤ sppPrimalVal f h₁ h₂ x :=
  le_iSup₂ (f := fun v (_ : v ∈ {v : H₂ | h₂ v ≠ ⊤}) ↦ (sppObj f h₁ h₂ x v : EReal)) y hy

theorem sppPrimalVal_ne_bot (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) {h₂ : H₂ → EReal}
    (x : H₁) {y : H₂} (hy : h₂ y ≠ ⊤) : sppPrimalVal f h₁ h₂ x ≠ ⊥ := fun hbot ↦
  EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ le_sppPrimalVal f h₁ x hy))

/-- Dual envelope `\psi(y) = \inf_{x \in \mathrm{dom}\,h_1} \phi(x, y)`. -/
def sppDualVal (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (y : H₂) : EReal :=
  ⨅ x ∈ {u : H₁ | h₁ u ≠ ⊤}, (sppObj f h₁ h₂ x y : EReal)
theorem sppDualVal_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (y : H₂) :
    sppDualVal f h₁ h₂ y = ⨅ x ∈ {u : H₁ | h₁ u ≠ ⊤}, (sppObj f h₁ h₂ x y : EReal) := by rfl

theorem sppDualVal_le (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} (h₂ : H₂ → EReal)
    {x : H₁} (hx : h₁ x ≠ ⊤) (y : H₂) :
    sppDualVal f h₁ h₂ y ≤ (sppObj f h₁ h₂ x y : EReal) :=
  iInf₂_le (f := fun u (_ : u ∈ {u : H₁ | h₁ u ≠ ⊤}) ↦ (sppObj f h₁ h₂ u y : EReal)) x hx

theorem sppDualVal_ne_top (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} (h₂ : H₂ → EReal)
    {x : H₁} (hx : h₁ x ≠ ⊤) (y : H₂) : sppDualVal f h₁ h₂ y ≠ ⊤ := fun htop ↦
  EReal.coe_ne_top _ (top_le_iff.mp (htop ▸ sppDualVal_le f h₂ hx y))

/-- Extended-real saddle-point gap function `w = (u, v) ↦ \phi(u, y) - \phi(x, v)`,
taking `⊤` outside `\mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`. -/
def sppGapFun (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (x : H₁) (y : H₂)
    (w : WithLp 2 (H₁ × H₂)) : EReal :=
  ((f w.fst y - f x w.snd - (h₁ x).toReal - (h₂ y).toReal : ℝ) : EReal) + h₁ w.fst + h₂ w.snd
theorem sppGapFun_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal) (x : H₁) (y : H₂)
    (w : WithLp 2 (H₁ × H₂)) :
    sppGapFun f h₁ h₂ x y w =
      ((f w.fst y - f x w.snd - (h₁ x).toReal - (h₂ y).toReal : ℝ) : EReal) +
        h₁ w.fst + h₂ w.snd := by rfl

theorem sppGapFun_ne_bot (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (x : H₁) (y : H₂) {w : WithLp 2 (H₁ × H₂)} (hw₁ : h₁ w.fst ≠ ⊥) (hw₂ : h₂ w.snd ≠ ⊥) :
    sppGapFun f h₁ h₂ x y w ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hw₁⟩, hw₂⟩

theorem sppGapFun_ne_top_iff (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (x : H₁) (y : H₂) {w : WithLp 2 (H₁ × H₂)} (hw₁ : h₁ w.fst ≠ ⊥) (hw₂ : h₂ w.snd ≠ ⊥) :
    sppGapFun f h₁ h₂ x y w ≠ ⊤ ↔ h₁ w.fst ≠ ⊤ ∧ h₂ w.snd ≠ ⊤ := by
  rw [sppGapFun_def,
    ereal_add_ne_top_iff' (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hw₁⟩) hw₂,
    ereal_add_ne_top_iff' (EReal.coe_ne_bot _) hw₁]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨EReal.coe_ne_top _, h1⟩, h2⟩⟩

theorem sppGapFun_toLp_eq_coe (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (x : H₁) (y : H₂) {u : H₁} {v : H₂}
    (hu_bot : h₁ u ≠ ⊥) (hu_top : h₁ u ≠ ⊤) (hv_bot : h₂ v ≠ ⊥) (hv_top : h₂ v ≠ ⊤) :
    sppGapFun f h₁ h₂ x y (WithLp.toLp 2 (u, v)) =
      ((sppObj f h₁ h₂ u y - sppObj f h₁ h₂ x v : ℝ) : EReal) := by
  rw [sppGapFun_def, WithLp.toLp_fst, WithLp.toLp_snd, sppObj_def, sppObj_def]
  conv_lhs =>
    rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_toReal hv_top hv_bot,
      ← EReal.coe_add, ← EReal.coe_add]
  congr 1; ring

theorem toReal_sppGapFun_toLp (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (x : H₁) (y : H₂) {u : H₁} {v : H₂}
    (hu_bot : h₁ u ≠ ⊥) (hu_top : h₁ u ≠ ⊤) (hv_bot : h₂ v ≠ ⊥) (hv_top : h₂ v ≠ ⊤) :
    (sppGapFun f h₁ h₂ x y (WithLp.toLp 2 (u, v))).toReal =
      sppObj f h₁ h₂ u y - sppObj f h₁ h₂ x v := by
  rw [sppGapFun_toLp_eq_coe f x y hu_bot hu_top hv_bot hv_top, EReal.toReal_coe]

theorem sppGapFun_self (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} {h₂ : H₂ → EReal} {x : H₁} {y : H₂}
    (hx_bot : h₁ x ≠ ⊥) (hx_top : h₁ x ≠ ⊤) (hy_bot : h₂ y ≠ ⊥) (hy_top : h₂ y ≠ ⊤) :
    sppGapFun f h₁ h₂ x y (WithLp.toLp 2 (x, y)) = 0 := by
  rw [sppGapFun_toLp_eq_coe f x y hx_bot hx_top hy_bot hy_top, sub_self, EReal.coe_zero]

/-- Decoupled primal subproblem objective `p_k(u) = f(u, y_{k-1}) + h_1(u)`. -/
def sppPartialPrimal (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (y_prev : H₂) (u : H₁) : EReal :=
  (f u y_prev : EReal) + h₁ u
theorem sppPartialPrimal_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (y_prev : H₂) (u : H₁) :
    sppPartialPrimal f h₁ y_prev u = (f u y_prev : EReal) + h₁ u := by rfl

theorem sppPartialPrimal_ne_bot (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} (y_prev : H₂) {u : H₁}
    (hu : h₁ u ≠ ⊥) : sppPartialPrimal f h₁ y_prev u ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hu⟩

theorem toReal_sppPartialPrimal (f : H₁ → H₂ → ℝ) {h₁ : H₁ → EReal} (y_prev : H₂) {u : H₁}
    (hu_bot : h₁ u ≠ ⊥) (hu_top : h₁ u ≠ ⊤) :
    (sppPartialPrimal f h₁ y_prev u).toReal = f u y_prev + (h₁ u).toReal := by
  rw [sppPartialPrimal_def,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hu_top hu_bot, EReal.toReal_coe]

/-- Decoupled dual subproblem objective `d_k(v) = -f(x_{k-1}, v) + h_2(v)`. -/
def sppPartialDual (f : H₁ → H₂ → ℝ) (h₂ : H₂ → EReal) (x_prev : H₁) (v : H₂) : EReal :=
  ((-f x_prev v : ℝ) : EReal) + h₂ v
theorem sppPartialDual_def (f : H₁ → H₂ → ℝ) (h₂ : H₂ → EReal) (x_prev : H₁) (v : H₂) :
    sppPartialDual f h₂ x_prev v = ((-f x_prev v : ℝ) : EReal) + h₂ v := by rfl

theorem sppPartialDual_ne_bot (f : H₁ → H₂ → ℝ) {h₂ : H₂ → EReal} (x_prev : H₁) {v : H₂}
    (hv : h₂ v ≠ ⊥) : sppPartialDual f h₂ x_prev v ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hv⟩

theorem toReal_sppPartialDual (f : H₁ → H₂ → ℝ) {h₂ : H₂ → EReal} (x_prev : H₁) {v : H₂}
    (hv_bot : h₂ v ≠ ⊥) (hv_top : h₂ v ≠ ⊤) :
    (sppPartialDual f h₂ x_prev v).toReal = -f x_prev v + (h₂ v).toReal := by
  rw [sppPartialDual_def,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hv_top hv_bot, EReal.toReal_coe]

/-- Two-sided characterization of a saddle point on `\mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`:
`\phi(x_*, v) ≤ \phi(x_*, y_*) ≤ \phi(u, y_*)` on `\mathrm{dom}\,h_1 × \mathrm{dom}\,h_2`. -/
theorem isSaddlePointOn_sppObj_iff {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    {xStar : H₁} {yStar : H₂} (hxStar : h₁ xStar ≠ ⊤) (hyStar : h₂ yStar ≠ ⊤) :
    IsSaddlePointOn {u : H₁ | h₁ u ≠ ⊤} {v : H₂ | h₂ v ≠ ⊤} (sppObj f h₁ h₂) xStar yStar ↔
      ∀ u, h₁ u ≠ ⊤ → ∀ v, h₂ v ≠ ⊤ →
        sppObj f h₁ h₂ xStar v ≤ sppObj f h₁ h₂ xStar yStar ∧
          sppObj f h₁ h₂ xStar yStar ≤ sppObj f h₁ h₂ u yStar :=
  ⟨fun hs u hu v hv ↦ ⟨hs xStar hxStar v hv, hs u hu yStar hyStar⟩,
    fun hs u hu v hv ↦ le_trans (hs u hu v hv).1 (hs u hu v hv).2⟩

end BareTypes

/-! ### Affine linearizations and PB-SPP gap/error expressions -/

section PrimalSpace

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁]

/-- Primal PB-SPP proximal subproblem gap `t_k^x = p_k^\lambda(\tilde x_k) - m_k^x`. -/
def pbSppGapX (f : H₁ → H₂ → ℝ) (h₁ Γx : H₁ → EReal) (lam : ℝ)
    (x_prev x_curr tx : H₁) (y_prev : H₂) : ℝ :=
  (sppPartialPrimal f h₁ y_prev tx).toReal + ‖tx - x_prev‖ ^ 2 / (2 * lam) -
    (Γx x_curr + proxRegularizer h₁ lam x_prev x_curr).toReal
theorem pbSppGapX_def (f : H₁ → H₂ → ℝ) (h₁ Γx : H₁ → EReal) (lam : ℝ)
    (x_prev x_curr tx : H₁) (y_prev : H₂) :
    pbSppGapX f h₁ Γx lam x_prev x_curr tx y_prev =
      (sppPartialPrimal f h₁ y_prev tx).toReal + ‖tx - x_prev‖ ^ 2 / (2 * lam) -
        (Γx x_curr + proxRegularizer h₁ lam x_prev x_curr).toReal := by rfl

variable [InnerProductSpace ℝ H₁]

/-- Primal affine linearization
`\ell_{f(\cdot, y)}(u; x) = f(x, y) + \langle f_x'(x, y), u - x \rangle`. -/
def sppLinX (f : H₁ → H₂ → ℝ) (fx' : H₁ → H₂ → H₁) (x : H₁) (y : H₂) (u : H₁) : ℝ :=
  f x y + ⟪fx' x y, u - x⟫
theorem sppLinX_def (f : H₁ → H₂ → ℝ) (fx' : H₁ → H₂ → H₁) (x : H₁) (y : H₂) (u : H₁) :
    sppLinX f fx' x y u = f x y + ⟪fx' x y, u - x⟫ := by rfl
@[simp] theorem sppLinX_self (f : H₁ → H₂ → ℝ) (fx' : H₁ → H₂ → H₁) (x : H₁) (y : H₂) :
    sppLinX f fx' x y x = f x y := by simp [sppLinX_def]

/-- Primal PB-SPP inexactness parameter `\varepsilon_k^x`. -/
def pbSppEpsX (f : H₁ → H₂ → ℝ) (h₁ Γx : H₁ → EReal) (lam : ℝ)
    (x_prev x_curr tx : H₁) (y_prev : H₂) : ℝ :=
  (sppPartialPrimal f h₁ y_prev tx).toReal - (Γx x_curr + h₁ x_curr).toReal +
    lam⁻¹ * ⟪x_prev - x_curr, x_curr - tx⟫
theorem pbSppEpsX_def (f : H₁ → H₂ → ℝ) (h₁ Γx : H₁ → EReal) (lam : ℝ)
    (x_prev x_curr tx : H₁) (y_prev : H₂) :
    pbSppEpsX f h₁ Γx lam x_prev x_curr tx y_prev =
      (sppPartialPrimal f h₁ y_prev tx).toReal - (Γx x_curr + h₁ x_curr).toReal +
        lam⁻¹ * ⟪x_prev - x_curr, x_curr - tx⟫ := by rfl

end PrimalSpace

section DualSpace

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₂]

/-- Dual PB-SPP proximal subproblem gap `t_k^y = d_k^\lambda(\tilde y_k) - m_k^y`. -/
def pbSppGapY (f : H₁ → H₂ → ℝ) (h₂ negΓy : H₂ → EReal) (lam : ℝ)
    (x_prev : H₁) (y_prev y_curr ty : H₂) : ℝ :=
  (sppPartialDual f h₂ x_prev ty).toReal + ‖ty - y_prev‖ ^ 2 / (2 * lam) -
    (negΓy y_curr + proxRegularizer h₂ lam y_prev y_curr).toReal
theorem pbSppGapY_def (f : H₁ → H₂ → ℝ) (h₂ negΓy : H₂ → EReal) (lam : ℝ)
    (x_prev : H₁) (y_prev y_curr ty : H₂) :
    pbSppGapY f h₂ negΓy lam x_prev y_prev y_curr ty =
      (sppPartialDual f h₂ x_prev ty).toReal + ‖ty - y_prev‖ ^ 2 / (2 * lam) -
        (negΓy y_curr + proxRegularizer h₂ lam y_prev y_curr).toReal := by rfl

variable [InnerProductSpace ℝ H₂]

/-- Dual affine linearization
`\ell_{f(x, \cdot)}(v; y) = f(x, y) + \langle f_y'(x, y), v - y \rangle`. -/
def sppLinY (f : H₁ → H₂ → ℝ) (fy' : H₁ → H₂ → H₂) (x : H₁) (y : H₂) (v : H₂) : ℝ :=
  f x y + ⟪fy' x y, v - y⟫
theorem sppLinY_def (f : H₁ → H₂ → ℝ) (fy' : H₁ → H₂ → H₂) (x : H₁) (y : H₂) (v : H₂) :
    sppLinY f fy' x y v = f x y + ⟪fy' x y, v - y⟫ := by rfl
@[simp] theorem sppLinY_self (f : H₁ → H₂ → ℝ) (fy' : H₁ → H₂ → H₂) (x : H₁) (y : H₂) :
    sppLinY f fy' x y y = f x y := by simp [sppLinY_def]

/-- Dual PB-SPP inexactness parameter `\varepsilon_k^y`. -/
def pbSppEpsY (f : H₁ → H₂ → ℝ) (h₂ negΓy : H₂ → EReal) (lam : ℝ)
    (x_prev : H₁) (y_prev y_curr ty : H₂) : ℝ :=
  (sppPartialDual f h₂ x_prev ty).toReal - (negΓy y_curr + h₂ y_curr).toReal +
    lam⁻¹ * ⟪y_prev - y_curr, y_curr - ty⟫
theorem pbSppEpsY_def (f : H₁ → H₂ → ℝ) (h₂ negΓy : H₂ → EReal) (lam : ℝ)
    (x_prev : H₁) (y_prev y_curr ty : H₂) :
    pbSppEpsY f h₂ negΓy lam x_prev y_prev y_curr ty =
      (sppPartialDual f h₂ x_prev ty).toReal - (negΓy y_curr + h₂ y_curr).toReal +
        lam⁻¹ * ⟪y_prev - y_curr, y_curr - ty⟫ := by rfl

end DualSpace

/-! ### Proximal minimizer first-order subgradient inequality -/

/-- First-order subgradient inequality at any minimizer `x_curr` of `\Gamma + h^\lambda`. -/
theorem toReal_add_subgrad_le_of_isMin_proxRegularizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Γ h : H → EReal}
    (hΓ_bot : ∀ u, Γ u ≠ ⊥) (hh_bot : ∀ u, h u ≠ ⊥)
    (hΓ_conv : Convex ℝ {p : H × ℝ | Γ p.1 ≤ (p.2 : EReal)})
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) {x_prev x_curr : H} (hΓ_curr : Γ x_curr ≠ ⊤) (hh_curr : h x_curr ≠ ⊤)
    (hmin : ∀ u : H,
      Γ x_curr + proxRegularizer h lam x_prev x_curr ≤ Γ u + proxRegularizer h lam x_prev u)
    {u : H} (hΓ_u : Γ u ≠ ⊤) (hh_u : h u ≠ ⊤) :
    (Γ x_curr).toReal + (h x_curr).toReal + lam⁻¹ * ⟪x_prev - x_curr, u - x_curr⟫ ≤
      (Γ u).toReal + (h u).toReal := by
  have hqg := toReal_add_proxRegularizer_quad_growth hΓ_bot hh_bot hΓ_conv hh_conv hlam
    hΓ_curr hh_curr hmin hΓ_u hh_u
  rw [toReal_proxRegularizer (hh_bot x_curr) hh_curr, toReal_proxRegularizer (hh_bot u) hh_u] at hqg
  have hid := norm_sub_sq_add_two_inner_eq x_curr u x_prev
  rw [norm_sub_rev x_curr u, show x_curr - u = -(u - x_curr) by abel, inner_neg_right] at hid
  have hdiv : ‖u - x_prev‖ ^ 2 / (2 * lam) - ‖x_curr - x_prev‖ ^ 2 / (2 * lam) -
      ‖u - x_curr‖ ^ 2 / (2 * lam) = -(lam⁻¹ * ⟪x_prev - x_curr, u - x_curr⟫) := by
    rw [← sub_div, ← sub_div,
      show ‖u - x_prev‖ ^ 2 - ‖x_curr - x_prev‖ ^ 2 - ‖u - x_curr‖ ^ 2 =
        -(2 * ⟪x_prev - x_curr, u - x_curr⟫) by linarith]
    field_simp [ne_of_gt hlam]
  linarith

private lemma pbSpp_subgrad_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} {h Γ : H → EReal} (hh : IsClosedConvex h) (hΓ : IsClosedConvex Γ)
    {lam : ℝ} (hlam : 0 < lam) {x_prev x_curr tx u : H}
    (hx_curr : h x_curr ≠ ⊤) (hu : h u ≠ ⊤)
    (hΓ_le : ∀ z, h z ≠ ⊤ → Γ z ≤ (g z : EReal))
    (hmin : ∀ z : H,
      Γ x_curr + proxRegularizer h lam x_prev x_curr ≤ Γ z + proxRegularizer h lam x_prev z) :
    (Γ x_curr + h x_curr).toReal + lam⁻¹ * ⟪x_prev - x_curr, u - tx⟫ -
        lam⁻¹ * ⟪x_prev - x_curr, x_curr - tx⟫ ≤
      g u + (h u).toReal := by
  have hΓ_curr : Γ x_curr ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hΓ_le x_curr hx_curr)
  have hΓ_u : Γ u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hΓ_le u hu)
  have hsub := toReal_add_subgrad_le_of_isMin_proxRegularizer
    hΓ.ne_bot hh.ne_bot hΓ.convex_epigraph hh.convex_epigraph hlam hΓ_curr hx_curr hmin hΓ_u hu
  have hΓ_u_le : (Γ u).toReal ≤ g u := by
    have h1 := hΓ_le u hu
    rwa [← EReal.coe_toReal hΓ_u (hΓ.ne_bot u), EReal.coe_le_coe_iff] at h1
  rw [EReal.toReal_add hΓ_curr (hΓ.ne_bot x_curr) hx_curr (hh.ne_bot x_curr)]
  rw [show u - x_curr = (u - tx) - (x_curr - tx) by abel, inner_sub_right] at hsub
  linarith

private lemma pbSpp_ippf_identity_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h Γ : H → EReal} {lam : ℝ} (hlam : 0 < lam) {x_prev x_curr tx : H} (val : ℝ)
    (hΓ_bot : Γ x_curr ≠ ⊥) (hΓ_top : Γ x_curr ≠ ⊤)
    (hh_bot : h x_curr ≠ ⊥) (hh_top : h x_curr ≠ ⊤) :
    ‖x_curr - tx‖ ^ 2 + 2 * lam *
        (val - (Γ x_curr + h x_curr).toReal + lam⁻¹ * ⟪x_prev - x_curr, x_curr - tx⟫) =
      2 * lam * (val + ‖tx - x_prev‖ ^ 2 / (2 * lam) -
        (Γ x_curr + proxRegularizer h lam x_prev x_curr).toReal) := by
  rw [EReal.toReal_add hΓ_top hΓ_bot hh_top hh_bot,
    EReal.toReal_add hΓ_top hΓ_bot
      ((proxRegularizer_ne_top_iff hh_bot lam x_prev).mpr hh_top)
      (proxRegularizer_ne_bot hh_bot lam x_prev),
    toReal_proxRegularizer hh_bot hh_top]
  have hid := norm_sub_sq_add_two_inner_eq x_curr tx x_prev
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  field_simp [hlam_ne]
  linarith

section HilbertSpp

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-! ### Approximate saddle points and standing SPP oracle assumptions -/

/-- Approximate `\varepsilon`-saddle point defined via the `\varepsilon`-subdifferential
inclusion `0 ∈ \partial_\varepsilon [\phi(\cdot, y) - \phi(x, \cdot)](x, y)`. -/
def IsEpsSaddlePoint (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (ε : ℝ) (x : H₁) (y : H₂) : Prop :=
  h₁ x ≠ ⊤ ∧ h₂ y ≠ ⊤ ∧
    (0 : WithLp 2 (H₁ × H₂)) ∈
      Optimization.approxSubdifferential (innerₗ (WithLp 2 (H₁ × H₂))) ε
        (sppGapFun f h₁ h₂ x y) (WithLp.toLp 2 (x, y))

theorem isEpsSaddlePoint_def (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (ε : ℝ) (x : H₁) (y : H₂) :
    IsEpsSaddlePoint f h₁ h₂ ε x y =
      (h₁ x ≠ ⊤ ∧ h₂ y ≠ ⊤ ∧
        (0 : WithLp 2 (H₁ × H₂)) ∈
          Optimization.approxSubdifferential (innerₗ (WithLp 2 (H₁ × H₂))) ε
            (sppGapFun f h₁ h₂ x y) (WithLp.toLp 2 (x, y))) := by rfl

/-- Standing saddle-point oracle assumptions: `h_1, h_2 ∈ \overline{\mathrm{Conv}}`, convexity
in `x`, concavity in `y`, subgradient/supergradient oracles bounded by `M > 0`, domain diameter
bound `D > 0`, and existence of a saddle point on `\mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`. -/
def IsSppOracle (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (fx' : H₁ → H₂ → H₁) (fy' : H₁ → H₂ → H₂) (M D : ℝ) : Prop :=
  IsClosedConvex h₁ ∧ IsClosedConvex h₂ ∧ 0 < M ∧ 0 < D ∧
    (∀ y, h₂ y ≠ ⊤ → ConvexOn ℝ {u : H₁ | h₁ u ≠ ⊤} (fun u ↦ f u y)) ∧
    (∀ x, h₁ x ≠ ⊤ → ConcaveOn ℝ {v : H₂ | h₂ v ≠ ⊤} (fun v ↦ f x v)) ∧
    (∀ x y, h₁ x ≠ ⊤ → h₂ y ≠ ⊤ →
      (∀ u, h₁ u ≠ ⊤ → sppLinX f fx' x y u ≤ f u y) ∧
      (∀ v, h₂ v ≠ ⊤ → f x v ≤ sppLinY f fy' x y v) ∧ ‖fx' x y‖ ≤ M ∧ ‖fy' x y‖ ≤ M) ∧
    (∀ u₁ u₂, h₁ u₁ ≠ ⊤ → h₁ u₂ ≠ ⊤ → ∀ v₁ v₂, h₂ v₁ ≠ ⊤ → h₂ v₂ ≠ ⊤ →
      ‖WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂)‖ ≤ D) ∧
    (∃ xStar yStar, h₁ xStar ≠ ⊤ ∧ h₂ yStar ≠ ⊤ ∧
      IsSaddlePointOn {u : H₁ | h₁ u ≠ ⊤} {v : H₂ | h₂ v ≠ ⊤} (sppObj f h₁ h₂) xStar yStar)

@[simp] theorem isSppOracle_iff {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D : ℝ} :
    IsSppOracle f h₁ h₂ fx' fy' M D ↔
      IsClosedConvex h₁ ∧ IsClosedConvex h₂ ∧ 0 < M ∧ 0 < D ∧
        (∀ y, h₂ y ≠ ⊤ → ConvexOn ℝ {u : H₁ | h₁ u ≠ ⊤} (fun u ↦ f u y)) ∧
        (∀ x, h₁ x ≠ ⊤ → ConcaveOn ℝ {v : H₂ | h₂ v ≠ ⊤} (fun v ↦ f x v)) ∧
        (∀ x y, h₁ x ≠ ⊤ → h₂ y ≠ ⊤ →
          (∀ u, h₁ u ≠ ⊤ → sppLinX f fx' x y u ≤ f u y) ∧
          (∀ v, h₂ v ≠ ⊤ → f x v ≤ sppLinY f fy' x y v) ∧ ‖fx' x y‖ ≤ M ∧ ‖fy' x y‖ ≤ M) ∧
        (∀ u₁ u₂, h₁ u₁ ≠ ⊤ → h₁ u₂ ≠ ⊤ → ∀ v₁ v₂, h₂ v₁ ≠ ⊤ → h₂ v₂ ≠ ⊤ →
          ‖WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂)‖ ≤ D) ∧
        (∃ xStar yStar, h₁ xStar ≠ ⊤ ∧ h₂ yStar ≠ ⊤ ∧
          IsSaddlePointOn {u : H₁ | h₁ u ≠ ⊤} {v : H₂ | h₂ v ≠ ⊤}
            (sppObj f h₁ h₂) xStar yStar) := by rfl

section OracleProjections

variable {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
  {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D : ℝ}

theorem IsSppOracle.closedConvex_h₁ (ho : IsSppOracle f h₁ h₂ fx' fy' M D) :
    IsClosedConvex h₁ := (isSppOracle_iff.mp ho).1
theorem IsSppOracle.closedConvex_h₂ (ho : IsSppOracle f h₁ h₂ fx' fy' M D) :
    IsClosedConvex h₂ := (isSppOracle_iff.mp ho).2.1
theorem IsSppOracle.M_pos (ho : IsSppOracle f h₁ h₂ fx' fy' M D) :
    0 < M := (isSppOracle_iff.mp ho).2.2.1
theorem IsSppOracle.D_pos (ho : IsSppOracle f h₁ h₂ fx' fy' M D) :
    0 < D := (isSppOracle_iff.mp ho).2.2.2.1
theorem IsSppOracle.convexOn_x (ho : IsSppOracle f h₁ h₂ fx' fy' M D) {y : H₂} (hy : h₂ y ≠ ⊤) :
    ConvexOn ℝ {u : H₁ | h₁ u ≠ ⊤} (fun u ↦ f u y) := (isSppOracle_iff.mp ho).2.2.2.2.1 y hy
theorem IsSppOracle.concaveOn_y (ho : IsSppOracle f h₁ h₂ fx' fy' M D) {x : H₁} (hx : h₁ x ≠ ⊤) :
    ConcaveOn ℝ {v : H₂ | h₂ v ≠ ⊤} (fun v ↦ f x v) := (isSppOracle_iff.mp ho).2.2.2.2.2.1 x hx
theorem IsSppOracle.sppLinX_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x u : H₁} {y : H₂} (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) (hu : h₁ u ≠ ⊤) :
    sppLinX f fx' x y u ≤ f u y := ((isSppOracle_iff.mp ho).2.2.2.2.2.2.1 x y hx hy).1 u hu
theorem IsSppOracle.le_sppLinY (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x : H₁} {y v : H₂} (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) (hv : h₂ v ≠ ⊤) :
    f x v ≤ sppLinY f fy' x y v := ((isSppOracle_iff.mp ho).2.2.2.2.2.2.1 x y hx hy).2.1 v hv
theorem IsSppOracle.norm_fx'_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x : H₁} {y : H₂} (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) : ‖fx' x y‖ ≤ M :=
  ((isSppOracle_iff.mp ho).2.2.2.2.2.2.1 x y hx hy).2.2.1
theorem IsSppOracle.norm_fy'_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x : H₁} {y : H₂} (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) : ‖fy' x y‖ ≤ M :=
  ((isSppOracle_iff.mp ho).2.2.2.2.2.2.1 x y hx hy).2.2.2
theorem IsSppOracle.diam_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {u₁ u₂ : H₁} {v₁ v₂ : H₂} (hu₁ : h₁ u₁ ≠ ⊤) (hu₂ : h₁ u₂ ≠ ⊤)
    (hv₁ : h₂ v₁ ≠ ⊤) (hv₂ : h₂ v₂ ≠ ⊤) :
    ‖WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂)‖ ≤ D :=
  (isSppOracle_iff.mp ho).2.2.2.2.2.2.2.1 u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂
theorem IsSppOracle.exists_saddlePoint (ho : IsSppOracle f h₁ h₂ fx' fy' M D) :
    ∃ xStar yStar, h₁ xStar ≠ ⊤ ∧ h₂ yStar ≠ ⊤ ∧
      IsSaddlePointOn {u : H₁ | h₁ u ≠ ⊤} {v : H₂ | h₂ v ≠ ⊤} (sppObj f h₁ h₂) xStar yStar :=
  (isSppOracle_iff.mp ho).2.2.2.2.2.2.2.2

/-- `M`-Lipschitz upper bound in `x`: `f(u, y) - f(x, y) ≤ M ‖u - x‖`. -/
theorem spp_lipschitz_x (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x u : H₁} {y : H₂} (hx : h₁ x ≠ ⊤) (hu : h₁ u ≠ ⊤) (hy : h₂ y ≠ ⊤) :
    f u y - f x y ≤ M * ‖u - x‖ := by
  have h1 := ho.sppLinX_le hu hy hx
  rw [sppLinX_def, show x - u = -(u - x) by abel, inner_neg_right] at h1
  have hcs := (real_inner_le_norm (fx' u y) (u - x)).trans
    (mul_le_mul_of_nonneg_right (ho.norm_fx'_le hu hy) (norm_nonneg _))
  linarith

/-- Two-sided `M`-Lipschitz bound in `x`: `|f(u, y) - f(x, y)| ≤ M ‖u - x‖`. -/
theorem abs_spp_sub_x_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x u : H₁} {y : H₂} (hx : h₁ x ≠ ⊤) (hu : h₁ u ≠ ⊤) (hy : h₂ y ≠ ⊤) :
    |f u y - f x y| ≤ M * ‖u - x‖ := by
  have hrev := spp_lipschitz_x ho hu hx hy
  rw [norm_sub_rev] at hrev
  exact abs_le.mpr ⟨by linarith, spp_lipschitz_x ho hx hu hy⟩

/-- Two-sided `M`-Lipschitz bound in `y`: `|f(x, v) - f(x, y)| ≤ M ‖v - y‖`. -/
theorem spp_lipschitz_y (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x : H₁} {y v : H₂} (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) (hv : h₂ v ≠ ⊤) :
    |f x v - f x y| ≤ M * ‖v - y‖ := by
  have h1 := ho.le_sppLinY hx hy hv; have h2 := ho.le_sppLinY hx hv hy
  rw [sppLinY_def] at h1 h2
  have hcs1 := (real_inner_le_norm (fy' x y) (v - y)).trans
    (mul_le_mul_of_nonneg_right (ho.norm_fy'_le hx hy) (norm_nonneg _))
  have hcs2 := (real_inner_le_norm (fy' x v) (y - v)).trans
    (mul_le_mul_of_nonneg_right (ho.norm_fy'_le hx hv) (norm_nonneg _))
  rw [norm_sub_rev] at hcs2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Primal linearization error bound `f(u, y) - \ell_{f(\cdot, y)}(u; x) ≤ 2 M ‖u - x‖`. -/
theorem spp_sub_linX_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x u : H₁} {y : H₂} (hx : h₁ x ≠ ⊤) (hu : h₁ u ≠ ⊤) (hy : h₂ y ≠ ⊤) :
    f u y - sppLinX f fx' x y u ≤ 2 * M * ‖u - x‖ := by
  have hlip := spp_lipschitz_x ho hx hu hy
  have hcs : -⟪fx' x y, u - x⟫ ≤ M * ‖u - x‖ := by
    rw [← inner_neg_left]
    exact (real_inner_le_norm _ _).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (ho.norm_fx'_le hx hy) (norm_nonneg _))
  rw [sppLinX_def]; linarith

/-- Dual linearization error bound `\ell_{f(x, \cdot)}(v; y) - f(x, v) ≤ 2 M ‖v - y‖`. -/
theorem spp_linY_sub_le (ho : IsSppOracle f h₁ h₂ fx' fy' M D)
    {x : H₁} {y v : H₂} (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) (hv : h₂ v ≠ ⊤) :
    sppLinY f fy' x y v - f x v ≤ 2 * M * ‖v - y‖ := by
  have hlip := (abs_le.mp (spp_lipschitz_y ho hx hy hv)).1
  have hcs := (real_inner_le_norm (fy' x y) (v - y)).trans
    (mul_le_mul_of_nonneg_right (ho.norm_fy'_le hx hy) (norm_nonneg _))
  rw [sppLinY_def]; linarith

end OracleProjections

/-! ### Approximate saddle-point characterizations -/

/-- Pointwise characterization of `\varepsilon`-saddle points on
`\mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`. -/
theorem isEpsSaddlePoint_iff_forall {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂) {ε : ℝ} {x : H₁} {y : H₂}
    (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) :
    IsEpsSaddlePoint f h₁ h₂ ε x y ↔
      ∀ u, h₁ u ≠ ⊤ → ∀ v, h₂ v ≠ ⊤ → sppObj f h₁ h₂ x v - sppObj f h₁ h₂ u y ≤ ε := by
  rw [isEpsSaddlePoint_def]
  have hbot : ∀ w : WithLp 2 (H₁ × H₂), sppGapFun f h₁ h₂ x y w ≠ ⊥ := fun w ↦
    sppGapFun_ne_bot f x y (hh₁.ne_bot _) (hh₂.ne_bot _)
  have hxy_top : sppGapFun f h₁ h₂ x y (WithLp.toLp 2 (x, y)) ≠ ⊤ := by
    rw [sppGapFun_self f (hh₁.ne_bot x) hx (hh₂.ne_bot y) hy]; exact EReal.zero_ne_top
  rw [Optimization.approxSubdifferential,
      TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le
      (innerₗ (WithLp 2 (H₁ × H₂))) hbot hxy_top]
  simp only [hx, hy, ne_eq, not_false_eq_true, true_and, map_zero, add_zero,
    sppGapFun_self f (hh₁.ne_bot x) hx (hh₂.ne_bot y) hy, EReal.toReal_zero, zero_sub]
  refine ⟨fun hle u hu v hv ↦ ?_, fun hle w hw ↦ ?_⟩
  · have hstep := hle (WithLp.toLp 2 (u, v))
      ((sppGapFun_ne_top_iff f x y (hh₁.ne_bot u) (hh₂.ne_bot v)).mpr ⟨hu, hv⟩)
    rw [toReal_sppGapFun_toLp f x y (hh₁.ne_bot u) hu (hh₂.ne_bot v) hv] at hstep; linarith
  · obtain ⟨hw₁, hw₂⟩ :=
      (sppGapFun_ne_top_iff f x y (hh₁.ne_bot w.fst) (hh₂.ne_bot w.snd)).mp hw
    have hw_eq : w = WithLp.toLp 2 (w.fst, w.snd) := rfl
    rw [hw_eq, toReal_sppGapFun_toLp f x y (hh₁.ne_bot w.fst) hw₁ (hh₂.ne_bot w.snd) hw₂]
    linarith [hle w.fst hw₁ w.snd hw₂]

/-- Primal-dual gap characterization of `\varepsilon`-saddle points: `(x, y)` is an
`\varepsilon`-saddle point iff `\varphi(x) - \psi(y) ≤ \varepsilon`. -/
theorem isEpsSaddlePoint_iff {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂) {ε : ℝ} {x : H₁} {y : H₂}
    (hx : h₁ x ≠ ⊤) (hy : h₂ y ≠ ⊤) :
    IsEpsSaddlePoint f h₁ h₂ ε x y ↔
      sppPrimalVal f h₁ h₂ x - sppDualVal f h₁ h₂ y ≤ (ε : EReal) := by
  rw [isEpsSaddlePoint_iff_forall hh₁ hh₂ hx hy]
  have ha_ne_bot : sppPrimalVal f h₁ h₂ x ≠ ⊥ := sppPrimalVal_ne_bot f h₁ x hy
  have hb_ne_top : sppDualVal f h₁ h₂ y ≠ ⊤ := sppDualVal_ne_top f h₂ hx y
  constructor
  · intro hle
    have ha_ne_top : sppPrimalVal f h₁ h₂ x ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top (sppObj f h₁ h₂ x y + ε))
        (by rw [sppPrimalVal_def]; exact iSup₂_le fun v hv ↦
          EReal.coe_le_coe_iff.mpr (by linarith [hle x hx v hv]))
    have hb_ne_bot : sppDualVal f h₁ h₂ y ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot (sppObj f h₁ h₂ x y - ε))
        (by rw [sppDualVal_def]; exact le_iInf₂ fun u hu ↦
          EReal.coe_le_coe_iff.mpr (by linarith [hle u hu y hy]))
    have hinf : (((sppPrimalVal f h₁ h₂ x).toReal - ε : ℝ) : EReal) ≤ sppDualVal f h₁ h₂ y := by
      rw [sppDualVal_def]
      refine le_iInf₂ fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
      have hsup : sppPrimalVal f h₁ h₂ x ≤ ((sppObj f h₁ h₂ u y + ε : ℝ) : EReal) := by
        rw [sppPrimalVal_def]
        exact iSup₂_le fun v hv ↦ EReal.coe_le_coe_iff.mpr (by linarith [hle u hu v hv])
      rw [← EReal.coe_toReal ha_ne_top ha_ne_bot, EReal.coe_le_coe_iff] at hsup; linarith
    rw [← EReal.coe_toReal hb_ne_top hb_ne_bot, EReal.coe_le_coe_iff] at hinf
    rw [← EReal.coe_toReal ha_ne_top ha_ne_bot, ← EReal.coe_toReal hb_ne_top hb_ne_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  · intro hgap
    have ha_ne_top : sppPrimalVal f h₁ h₂ x ≠ ⊤ := fun htop ↦ by
      have hneg : -sppDualVal f h₁ h₂ y ≠ ⊥ := fun hbot ↦
        hb_ne_top (by simpa using congrArg Neg.neg hbot)
      have htop' : sppPrimalVal f h₁ h₂ x - sppDualVal f h₁ h₂ y = ⊤ := by
        change sppPrimalVal f h₁ h₂ x + (-sppDualVal f h₁ h₂ y) = ⊤
        rw [htop, EReal.top_add_of_ne_bot hneg]
      rw [htop', top_le_iff] at hgap; exact EReal.coe_ne_top _ hgap
    have hb_ne_bot : sppDualVal f h₁ h₂ y ≠ ⊥ := fun hbot ↦ by
      have htop' : sppPrimalVal f h₁ h₂ x - sppDualVal f h₁ h₂ y = ⊤ := by
        change sppPrimalVal f h₁ h₂ x + (-sppDualVal f h₁ h₂ y) = ⊤
        rw [hbot, EReal.neg_bot, EReal.add_top_of_ne_bot ha_ne_bot]
      rw [htop', top_le_iff] at hgap; exact EReal.coe_ne_top _ hgap
    rw [← EReal.coe_toReal ha_ne_top ha_ne_bot, ← EReal.coe_toReal hb_ne_top hb_ne_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hgap
    intro u hu v hv
    have hv_le := le_sppPrimalVal f h₁ x hv; have hu_ge := sppDualVal_le f h₂ hu y
    rw [← EReal.coe_toReal ha_ne_top ha_ne_bot, EReal.coe_le_coe_iff] at hv_le
    rw [← EReal.coe_toReal hb_ne_top hb_ne_bot, EReal.coe_le_coe_iff] at hu_ge
    linarith

/-- Any `\varepsilon`-saddle point `(x, y)` satisfies `|\phi(x, y) - \phi(x_*, y_*)| ≤ \varepsilon`
relative to every saddle point `(x_*, y_*)` on `\mathrm{dom}\,h_1 \times \mathrm{dom}\,h_2`. -/
theorem abs_sppObj_sub_saddle_le_of_isEpsSaddlePoint {f : H₁ → H₂ → ℝ}
    {h₁ : H₁ → EReal} {h₂ : H₂ → EReal} (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    {ε : ℝ} {x xStar : H₁} {y yStar : H₂} (heps : IsEpsSaddlePoint f h₁ h₂ ε x y)
    (hxStar : h₁ xStar ≠ ⊤) (hyStar : h₂ yStar ≠ ⊤)
    (hsaddle : IsSaddlePointOn {u : H₁ | h₁ u ≠ ⊤} {v : H₂ | h₂ v ≠ ⊤}
      (sppObj f h₁ h₂) xStar yStar) :
    |sppObj f h₁ h₂ x y - sppObj f h₁ h₂ xStar yStar| ≤ ε := by
  have hx : h₁ x ≠ ⊤ := (isEpsSaddlePoint_def f h₁ h₂ ε x y ▸ heps).1
  have hy : h₂ y ≠ ⊤ := (isEpsSaddlePoint_def f h₁ h₂ ε x y ▸ heps).2.1
  have hforall := (isEpsSaddlePoint_iff_forall hh₁ hh₂ hx hy).mp heps
  have hs := (isSaddlePointOn_sppObj_iff hxStar hyStar).mp hsaddle x hx y hy
  exact abs_le.mpr ⟨by linarith [hs.2, hforall x hx yStar hyStar],
    by linarith [hs.1, hforall xStar hxStar y hy]⟩

/-- Two-sided form `-\varepsilon ≤ \phi(x, y) - \phi(x_*, y_*) ≤ \varepsilon` of the weak
objective-value bound for an `\varepsilon`-saddle point. -/
theorem sppObj_sub_saddle_mem_Icc_of_isEpsSaddlePoint {f : H₁ → H₂ → ℝ}
    {h₁ : H₁ → EReal} {h₂ : H₂ → EReal} (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    {ε : ℝ} {x xStar : H₁} {y yStar : H₂} (heps : IsEpsSaddlePoint f h₁ h₂ ε x y)
    (hxStar : h₁ xStar ≠ ⊤) (hyStar : h₂ yStar ≠ ⊤)
    (hsaddle : IsSaddlePointOn {u : H₁ | h₁ u ≠ ⊤} {v : H₂ | h₂ v ≠ ⊤}
      (sppObj f h₁ h₂) xStar yStar) :
    sppObj f h₁ h₂ x y - sppObj f h₁ h₂ xStar yStar ∈ Icc (-ε) ε :=
  abs_le.mp (abs_sppObj_sub_saddle_le_of_isEpsSaddlePoint hh₁ hh₂ heps hxStar hyStar hsaddle)

/-! ### Inexact Proximal Point Framework (IPPF) -/

/-- One iteration of the generic Inexact Proximal Point Framework (IPPF) for SPP. -/
def IsIppfStep (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (σ lam ε δ : ℝ) (x_prev x_curr tx : H₁) (y_prev y_curr ty : H₂) : Prop :=
  σ ∈ Icc (0 : ℝ) 1 ∧ 0 < lam ∧ 0 ≤ ε ∧ 0 < δ ∧
    h₁ x_prev ≠ ⊤ ∧ h₂ y_prev ≠ ⊤ ∧ h₁ x_curr ≠ ⊤ ∧ h₂ y_curr ≠ ⊤ ∧ h₁ tx ≠ ⊤ ∧ h₂ ty ≠ ⊤ ∧
    WithLp.toLp 2 (lam⁻¹ • (x_prev - x_curr), lam⁻¹ • (y_prev - y_curr)) ∈
      Optimization.approxSubdifferential (innerₗ (WithLp 2 (H₁ × H₂))) ε
        (sppGapFun f h₁ h₂ x_prev y_prev) (WithLp.toLp 2 (tx, ty)) ∧
    ‖x_curr - tx‖ ^ 2 + ‖y_curr - ty‖ ^ 2 + 2 * lam * ε ≤
      δ + σ * (‖tx - x_prev‖ ^ 2 + ‖ty - y_prev‖ ^ 2)

@[simp] theorem isIppfStep_iff {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    {σ lam ε δ : ℝ} {x_prev x_curr tx : H₁} {y_prev y_curr ty : H₂} :
    IsIppfStep f h₁ h₂ σ lam ε δ x_prev x_curr tx y_prev y_curr ty ↔
      σ ∈ Icc (0 : ℝ) 1 ∧ 0 < lam ∧ 0 ≤ ε ∧ 0 < δ ∧
        h₁ x_prev ≠ ⊤ ∧ h₂ y_prev ≠ ⊤ ∧ h₁ x_curr ≠ ⊤ ∧ h₂ y_curr ≠ ⊤ ∧
        h₁ tx ≠ ⊤ ∧ h₂ ty ≠ ⊤ ∧
        WithLp.toLp 2 (lam⁻¹ • (x_prev - x_curr), lam⁻¹ • (y_prev - y_curr)) ∈
          Optimization.approxSubdifferential (innerₗ (WithLp 2 (H₁ × H₂))) ε
            (sppGapFun f h₁ h₂ x_prev y_prev) (WithLp.toLp 2 (tx, ty)) ∧
        ‖x_curr - tx‖ ^ 2 + ‖y_curr - ty‖ ^ 2 + 2 * lam * ε ≤
          δ + σ * (‖tx - x_prev‖ ^ 2 + ‖ty - y_prev‖ ^ 2) := by rfl

/-- Decoupled primal-dual equivalence for the IPPF `\varepsilon`-subdifferential inclusion. -/
theorem mem_approxSubdifferential_sppGapFun_iff {f : H₁ → H₂ → ℝ}
    {h₁ : H₁ → EReal} {h₂ : H₂ → EReal} (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    {lam ε : ℝ} {x_prev x_curr tx : H₁} {y_prev y_curr ty : H₂}
    (htx : h₁ tx ≠ ⊤) (hty : h₂ ty ≠ ⊤) :
    WithLp.toLp 2 (lam⁻¹ • (x_prev - x_curr), lam⁻¹ • (y_prev - y_curr)) ∈
        Optimization.approxSubdifferential (innerₗ (WithLp 2 (H₁ × H₂))) ε
          (sppGapFun f h₁ h₂ x_prev y_prev) (WithLp.toLp 2 (tx, ty)) ↔
      ∀ u v, h₁ u ≠ ⊤ → h₂ v ≠ ⊤ →
        (sppPartialPrimal f h₁ y_prev u).toReal + (sppPartialDual f h₂ x_prev v).toReal -
            (sppPartialPrimal f h₁ y_prev tx).toReal - (sppPartialDual f h₂ x_prev ty).toReal ≥
          lam⁻¹ * ⟪x_prev - x_curr, u - tx⟫ + lam⁻¹ * ⟪y_prev - y_curr, v - ty⟫ - ε := by
  have hbot : ∀ w : WithLp 2 (H₁ × H₂), sppGapFun f h₁ h₂ x_prev y_prev w ≠ ⊥ := fun w ↦
    sppGapFun_ne_bot f x_prev y_prev (hh₁.ne_bot _) (hh₂.ne_bot _)
  have htxy_top : sppGapFun f h₁ h₂ x_prev y_prev (WithLp.toLp 2 (tx, ty)) ≠ ⊤ :=
    (sppGapFun_ne_top_iff f x_prev y_prev (hh₁.ne_bot tx) (hh₂.ne_bot ty)).mpr ⟨htx, hty⟩
  rw [Optimization.approxSubdifferential,
      TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le
      (innerₗ (WithLp 2 (H₁ × H₂))) hbot htxy_top]
  have hinner : ∀ (u : H₁) (v : H₂),
      innerₗ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (u, v) - WithLp.toLp 2 (tx, ty))
        (WithLp.toLp 2 (lam⁻¹ • (x_prev - x_curr), lam⁻¹ • (y_prev - y_curr))) =
      lam⁻¹ * ⟪x_prev - x_curr, u - tx⟫ + lam⁻¹ * ⟪y_prev - y_curr, v - ty⟫ := fun u v ↦ by
    rw [innerₗ_apply_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, inner_smul_right, real_inner_comm (u - tx),
      real_inner_comm (v - ty)]
  have hdiff : ∀ (u : H₁) (v : H₂), h₁ u ≠ ⊤ → h₂ v ≠ ⊤ →
      (sppGapFun f h₁ h₂ x_prev y_prev (WithLp.toLp 2 (u, v))).toReal -
          (sppGapFun f h₁ h₂ x_prev y_prev (WithLp.toLp 2 (tx, ty))).toReal =
        (sppPartialPrimal f h₁ y_prev u).toReal + (sppPartialDual f h₂ x_prev v).toReal -
          (sppPartialPrimal f h₁ y_prev tx).toReal - (sppPartialDual f h₂ x_prev ty).toReal :=
    fun u v hu hv ↦ by
      rw [toReal_sppGapFun_toLp f x_prev y_prev (hh₁.ne_bot u) hu (hh₂.ne_bot v) hv,
        toReal_sppGapFun_toLp f x_prev y_prev (hh₁.ne_bot tx) htx (hh₂.ne_bot ty) hty,
        toReal_sppPartialPrimal f y_prev (hh₁.ne_bot u) hu,
        toReal_sppPartialDual f x_prev (hh₂.ne_bot v) hv,
        toReal_sppPartialPrimal f y_prev (hh₁.ne_bot tx) htx,
        toReal_sppPartialDual f x_prev (hh₂.ne_bot ty) hty,
        sppObj_def, sppObj_def, sppObj_def, sppObj_def]; ring
  constructor
  · intro hle u v hu hv
    have hstep := hle (WithLp.toLp 2 (u, v))
      ((sppGapFun_ne_top_iff f x_prev y_prev (hh₁.ne_bot u) (hh₂.ne_bot v)).mpr ⟨hu, hv⟩)
    rw [hinner u v] at hstep; linarith [hdiff u v hu hv]
  · intro hge w hw
    obtain ⟨hw₁, hw₂⟩ :=
      (sppGapFun_ne_top_iff f x_prev y_prev (hh₁.ne_bot w.fst) (hh₂.ne_bot w.snd)).mp hw
    have hw_eq : w = WithLp.toLp 2 (w.fst, w.snd) := rfl
    rw [hw_eq, hinner w.fst w.snd]
    linarith [hdiff w.fst w.snd hw₁ hw₂, hge w.fst w.snd hw₁ hw₂]

/-! ### CS-SPP step and IPPF instance -/

/-- One composite subgradient (CS-SPP) step minimizing the primal and dual linearized proximal
subproblems. -/
def IsCsSppStep (f : H₁ → H₂ → ℝ) (h₁ : H₁ → EReal) (h₂ : H₂ → EReal)
    (fx' : H₁ → H₂ → H₁) (fy' : H₁ → H₂ → H₂) (lam : ℝ)
    (x_prev x_curr : H₁) (y_prev y_curr : H₂) : Prop :=
  h₁ x_curr ≠ ⊤ ∧ h₂ y_curr ≠ ⊤ ∧
    (∀ u : H₁,
      (sppLinX f fx' x_prev y_prev x_curr : EReal) + proxRegularizer h₁ lam x_prev x_curr ≤
        (sppLinX f fx' x_prev y_prev u : EReal) + proxRegularizer h₁ lam x_prev u) ∧
    (∀ v : H₂,
      ((-sppLinY f fy' x_prev y_prev y_curr : ℝ) : EReal) + proxRegularizer h₂ lam y_prev y_curr ≤
        ((-sppLinY f fy' x_prev y_prev v : ℝ) : EReal) + proxRegularizer h₂ lam y_prev v)

@[simp] theorem isCsSppStep_iff {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {lam : ℝ}
    {x_prev x_curr : H₁} {y_prev y_curr : H₂} :
    IsCsSppStep f h₁ h₂ fx' fy' lam x_prev x_curr y_prev y_curr ↔
      h₁ x_curr ≠ ⊤ ∧ h₂ y_curr ≠ ⊤ ∧
        (∀ u : H₁,
          (sppLinX f fx' x_prev y_prev x_curr : EReal) + proxRegularizer h₁ lam x_prev x_curr ≤
            (sppLinX f fx' x_prev y_prev u : EReal) + proxRegularizer h₁ lam x_prev u) ∧
        (∀ v : H₂,
          ((-sppLinY f fy' x_prev y_prev y_curr : ℝ) : EReal) +
              proxRegularizer h₂ lam y_prev y_curr ≤
            ((-sppLinY f fy' x_prev y_prev v : ℝ) : EReal) +
              proxRegularizer h₂ lam y_prev v) := by rfl

/-- CS-SPP with `\lambda = \sqrt{\delta / (8 M^2)}` is an instance of IPPF with `\sigma = 1`,
`(\tilde x_k, \tilde y_k) = (x_k, y_k)`, and linearization gaps
`\varepsilon_k^x + \varepsilon_k^y`. -/
theorem csSppStep_isIppfStep {f : H₁ → H₂ → ℝ} {h₁ : H₁ → EReal} {h₂ : H₂ → EReal}
    {fx' : H₁ → H₂ → H₁} {fy' : H₁ → H₂ → H₂} {M D δ lam : ℝ}
    (ho : IsSppOracle f h₁ h₂ fx' fy' M D) (hδ : 0 < δ)
    (hlam_eq : lam = Real.sqrt (δ / (8 * M ^ 2)))
    {x_prev x_curr : H₁} {y_prev y_curr : H₂}
    (hx_prev : h₁ x_prev ≠ ⊤) (hy_prev : h₂ y_prev ≠ ⊤)
    (hstep : IsCsSppStep f h₁ h₂ fx' fy' lam x_prev x_curr y_prev y_curr) :
    IsIppfStep f h₁ h₂ 1 lam
      ((f x_curr y_prev - sppLinX f fx' x_prev y_prev x_curr) +
        (-f x_prev y_curr + sppLinY f fy' x_prev y_prev y_curr))
      δ x_prev x_curr x_curr y_prev y_curr y_curr := by
  obtain ⟨hx_curr, hy_curr, hmin_x, hmin_y⟩ := isCsSppStep_iff.mp hstep
  have hM : 0 < M := ho.M_pos
  have hlam : 0 < lam := by rw [hlam_eq]; exact Real.sqrt_pos.mpr (by positivity)
  set εx := f x_curr y_prev - sppLinX f fx' x_prev y_prev x_curr
  set εy := -f x_prev y_curr + sppLinY f fy' x_prev y_prev y_curr
  have hh₁ := ho.closedConvex_h₁; have hh₂ := ho.closedConvex_h₂
  rw [isIppfStep_iff]
  refine ⟨⟨zero_le_one, le_rfl⟩, hlam,
    add_nonneg (sub_nonneg.mpr (ho.sppLinX_le hx_prev hy_prev hx_curr))
      (by linarith [ho.le_sppLinY hx_prev hy_prev hy_curr]),
    hδ, hx_prev, hy_prev, hx_curr, hy_curr, hx_curr, hy_curr, ?_, ?_⟩
  · rw [mem_approxSubdifferential_sppGapFun_iff hh₁ hh₂ hx_curr hy_curr]
    intro u v hu hv
    have hΓx_conv : Convex ℝ
        {p : H₁ × ℝ | ((sppLinX f fx' x_prev y_prev p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
      simpa only [sppLinX_def] using
        convex_epigraph_coe_affine (f x_prev y_prev) (fx' x_prev y_prev) x_prev
    have hsub_x := toReal_add_subgrad_le_of_isMin_proxRegularizer
      (Γ := fun z ↦ (sppLinX f fx' x_prev y_prev z : EReal))
      (fun _ ↦ EReal.coe_ne_bot _) hh₁.ne_bot hΓx_conv hh₁.convex_epigraph hlam
      (EReal.coe_ne_top _) hx_curr hmin_x (EReal.coe_ne_top _) hu
    have hΓy_conv : Convex ℝ
        {p : H₂ × ℝ | ((-sppLinY f fy' x_prev y_prev p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
      convert convex_epigraph_coe_affine (-f x_prev y_prev) (-(fy' x_prev y_prev)) y_prev using 1
      ext ⟨w, r⟩; simp only [Set.mem_ofPred_eq, sppLinY_def, inner_neg_left]; ring_nf
    have hsub_y := toReal_add_subgrad_le_of_isMin_proxRegularizer
      (Γ := fun z ↦ ((-sppLinY f fy' x_prev y_prev z : ℝ) : EReal))
      (fun _ ↦ EReal.coe_ne_bot _) hh₂.ne_bot hΓy_conv hh₂.convex_epigraph hlam
      (EReal.coe_ne_top _) hy_curr hmin_y (EReal.coe_ne_top _) hv
    simp only [EReal.toReal_coe] at hsub_x hsub_y
    rw [toReal_sppPartialPrimal f y_prev (hh₁.ne_bot u) hu,
      toReal_sppPartialDual f x_prev (hh₂.ne_bot v) hv,
      toReal_sppPartialPrimal f y_prev (hh₁.ne_bot x_curr) hx_curr,
      toReal_sppPartialDual f x_prev (hh₂.ne_bot y_curr) hy_curr]
    linarith [ho.sppLinX_le hx_prev hy_prev hu, ho.le_sppLinY hx_prev hy_prev hv]
  · have hlam_sq : 8 * lam ^ 2 * M ^ 2 = δ := by
      rw [hlam_eq, Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hM]
    simp only [sub_self, norm_zero, sq, mul_zero, zero_add, one_mul]
    nlinarith [spp_sub_linX_le ho hx_prev hx_curr hy_prev,
      spp_linY_sub_le ho hx_prev hy_prev hy_curr,
      sq_nonneg (‖x_curr - x_prev‖ - 2 * lam * M),
      sq_nonneg (‖y_curr - y_prev‖ - 2 * lam * M)]

/-! ### PB-SPP as an IPPF instance (repaired tolerance `\delta_k = \lambda_k \bar\varepsilon`) -/

omit [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] in
/-- Nonnegativity `0 ≤ \varepsilon_k^x` of the primal PB-SPP inexactness parameter. -/
theorem pbSppEpsX_nonneg {f : H₁ → H₂ → ℝ} {h₁ Γx : H₁ → EReal}
    (hh₁ : IsClosedConvex h₁) (hΓx : IsClosedConvex Γx) {lam : ℝ} (hlam : 0 < lam)
    {x_prev x_curr tx : H₁} {y_prev : H₂} (hx_curr : h₁ x_curr ≠ ⊤) (htx : h₁ tx ≠ ⊤)
    (hΓx_le : ∀ u, h₁ u ≠ ⊤ → Γx u ≤ (f u y_prev : EReal))
    (hmin_x : ∀ u : H₁, Γx x_curr + proxRegularizer h₁ lam x_prev x_curr ≤
      Γx u + proxRegularizer h₁ lam x_prev u) :
    0 ≤ pbSppEpsX f h₁ Γx lam x_prev x_curr tx y_prev := by
  have h := pbSpp_subgrad_aux (g := fun u ↦ f u y_prev) hh₁ hΓx hlam hx_curr htx hΓx_le hmin_x
    (tx := tx)
  simp only [sub_self, inner_zero_right, mul_zero, add_zero] at h
  rw [pbSppEpsX_def, toReal_sppPartialPrimal f y_prev (hh₁.ne_bot tx) htx]; linarith

omit [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] in
/-- Nonnegativity `0 ≤ \varepsilon_k^y` of the dual PB-SPP inexactness parameter. -/
theorem pbSppEpsY_nonneg {f : H₁ → H₂ → ℝ} {h₂ negΓy : H₂ → EReal}
    (hh₂ : IsClosedConvex h₂) (hnegΓy : IsClosedConvex negΓy) {lam : ℝ} (hlam : 0 < lam)
    {x_prev : H₁} {y_prev y_curr ty : H₂} (hy_curr : h₂ y_curr ≠ ⊤) (hty : h₂ ty ≠ ⊤)
    (hnegΓy_le : ∀ v, h₂ v ≠ ⊤ → negΓy v ≤ ((-f x_prev v : ℝ) : EReal))
    (hmin_y : ∀ v : H₂, negΓy y_curr + proxRegularizer h₂ lam y_prev y_curr ≤
      negΓy v + proxRegularizer h₂ lam y_prev v) :
    0 ≤ pbSppEpsY f h₂ negΓy lam x_prev y_prev y_curr ty := by
  have h := pbSpp_subgrad_aux (g := fun v ↦ -f x_prev v) hh₂ hnegΓy hlam hy_curr hty hnegΓy_le
    hmin_y (tx := ty)
  simp only [sub_self, inner_zero_right, mul_zero, add_zero] at h
  rw [pbSppEpsY_def, toReal_sppPartialDual f x_prev (hh₂.ne_bot ty) hty]; linarith

/-- Exact algebraic identity linking the PB-SPP IPPF residual to the primal and dual gaps:
`‖x_k - \tilde x_k‖^2 + ‖y_k - \tilde y_k‖^2 + 2 \lambda_k (\varepsilon_k^x + \varepsilon_k^y) =
2 \lambda_k (t_k^x + t_k^y)`. -/
theorem pbSpp_ippf_identity {f : H₁ → H₂ → ℝ} {h₁ Γx : H₁ → EReal} {h₂ negΓy : H₂ → EReal}
    {lam : ℝ} (hlam : 0 < lam) {x_prev x_curr tx : H₁} {y_prev y_curr ty : H₂}
    (hΓx_bot : Γx x_curr ≠ ⊥) (hΓx_top : Γx x_curr ≠ ⊤)
    (hh₁_bot : h₁ x_curr ≠ ⊥) (hh₁_top : h₁ x_curr ≠ ⊤)
    (hnegΓy_bot : negΓy y_curr ≠ ⊥) (hnegΓy_top : negΓy y_curr ≠ ⊤)
    (hh₂_bot : h₂ y_curr ≠ ⊥) (hh₂_top : h₂ y_curr ≠ ⊤) :
    ‖x_curr - tx‖ ^ 2 + ‖y_curr - ty‖ ^ 2 +
        2 * lam * (pbSppEpsX f h₁ Γx lam x_prev x_curr tx y_prev +
          pbSppEpsY f h₂ negΓy lam x_prev y_prev y_curr ty) =
      2 * lam * (pbSppGapX f h₁ Γx lam x_prev x_curr tx y_prev +
        pbSppGapY f h₂ negΓy lam x_prev y_prev y_curr ty) := by
  rw [pbSppEpsX_def, pbSppEpsY_def, pbSppGapX_def, pbSppGapY_def]
  have hx := pbSpp_ippf_identity_one (h := h₁) (Γ := Γx) hlam
    (sppPartialPrimal f h₁ y_prev tx).toReal hΓx_bot hΓx_top hh₁_bot hh₁_top
    (x_prev := x_prev) (x_curr := x_curr) (tx := tx)
  have hy := pbSpp_ippf_identity_one (h := h₂) (Γ := negΓy) hlam
    (sppPartialDual f h₂ x_prev ty).toReal hnegΓy_bot hnegΓy_top hh₂_bot hh₂_top
    (x_prev := y_prev) (x_curr := y_curr) (tx := ty)
  linarith

/-- PB-SPP step as an instance of IPPF with `\sigma = 0` and sharp tolerance
`\delta_k = \lambda_k \bar\varepsilon` (repairing the missing factor of `2` in the source
claim `\lambda_k \bar\varepsilon / 2`). -/
theorem pbSppStep_isIppfStep {f : H₁ → H₂ → ℝ} {h₁ Γx : H₁ → EReal} {h₂ negΓy : H₂ → EReal}
    (hh₁ : IsClosedConvex h₁) (hh₂ : IsClosedConvex h₂)
    (hΓx : IsClosedConvex Γx) (hnegΓy : IsClosedConvex negΓy)
    {lam εbar : ℝ} (hlam : 0 < lam) (hεbar : 0 < εbar)
    {x_prev x_curr tx : H₁} {y_prev y_curr ty : H₂}
    (hx_prev : h₁ x_prev ≠ ⊤) (hy_prev : h₂ y_prev ≠ ⊤)
    (hx_curr : h₁ x_curr ≠ ⊤) (hy_curr : h₂ y_curr ≠ ⊤) (htx : h₁ tx ≠ ⊤) (hty : h₂ ty ≠ ⊤)
    (hΓx_le : ∀ u, h₁ u ≠ ⊤ → Γx u ≤ (f u y_prev : EReal))
    (hnegΓy_le : ∀ v, h₂ v ≠ ⊤ → negΓy v ≤ ((-f x_prev v : ℝ) : EReal))
    (hmin_x : ∀ u : H₁, Γx x_curr + proxRegularizer h₁ lam x_prev x_curr ≤
      Γx u + proxRegularizer h₁ lam x_prev u)
    (hmin_y : ∀ v : H₂, negΓy y_curr + proxRegularizer h₂ lam y_prev y_curr ≤
      negΓy v + proxRegularizer h₂ lam y_prev v)
    (ht_x : pbSppGapX f h₁ Γx lam x_prev x_curr tx y_prev ≤ εbar / 4)
    (ht_y : pbSppGapY f h₂ negΓy lam x_prev y_prev y_curr ty ≤ εbar / 4) :
    IsIppfStep f h₁ h₂ 0 lam
      (pbSppEpsX f h₁ Γx lam x_prev x_curr tx y_prev +
        pbSppEpsY f h₂ negΓy lam x_prev y_prev y_curr ty)
      (lam * εbar) x_prev x_curr tx y_prev y_curr ty := by
  have hΓx_curr : Γx x_curr ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hΓx_le x_curr hx_curr)
  have hnegΓy_curr : negΓy y_curr ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hnegΓy_le y_curr hy_curr)
  rw [isIppfStep_iff]
  refine ⟨⟨le_rfl, zero_le_one⟩, hlam,
    add_nonneg (pbSppEpsX_nonneg hh₁ hΓx hlam hx_curr htx hΓx_le hmin_x)
      (pbSppEpsY_nonneg hh₂ hnegΓy hlam hy_curr hty hnegΓy_le hmin_y),
    mul_pos hlam hεbar, hx_prev, hy_prev, hx_curr, hy_curr, htx, hty, ?_, ?_⟩
  · rw [mem_approxSubdifferential_sppGapFun_iff hh₁ hh₂ htx hty]
    intro u v hu hv
    have hx := pbSpp_subgrad_aux (g := fun z ↦ f z y_prev) hh₁ hΓx hlam hx_curr hu hΓx_le hmin_x
      (tx := tx)
    have hy := pbSpp_subgrad_aux (g := fun z ↦ -f x_prev z) hh₂ hnegΓy hlam hy_curr hv hnegΓy_le
      hmin_y (tx := ty)
    rw [pbSppEpsX_def, pbSppEpsY_def,
      toReal_sppPartialPrimal f y_prev (hh₁.ne_bot u) hu,
      toReal_sppPartialDual f x_prev (hh₂.ne_bot v) hv]
    linarith
  · rw [pbSpp_ippf_identity hlam (hΓx.ne_bot x_curr) hΓx_curr (hh₁.ne_bot x_curr) hx_curr
      (hnegΓy.ne_bot y_curr) hnegΓy_curr (hh₂.ne_bot y_curr) hy_curr]
    simp only [zero_mul, add_zero]
    nlinarith

end HilbertSpp

end Papers.arxiv_2412_00585
