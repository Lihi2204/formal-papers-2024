module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, Monika Syga,
   "Primal-dual algorithm for weakly convex functions under sharpness conditions",
   arXiv:2410.20977, https://arxiv.org/abs/2410.20977v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import TauCeti.Analysis.Convex.FenchelMoreau

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.InfimalConvolution
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Data.EReal.Operations

/-!
# Section 2 Preliminaries: Weak Convexity and Global Proximal Subdifferentials

Formalization of Section 2 (`sec:preliminaries`) of Bednarczuk, Tran, and Syga,
*Primal-dual algorithm for weakly convex functions under sharpness conditions* (`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.effDom`: effective domain `{x | F x ≠ ⊤}` of `F : X → EReal`.
* `Papers.arxiv_2410_20977.IsRhoWeaklyConvex`: $\rho$-weak convexity of extended-real
  functions `h : X → EReal`, together with equivalences to convex
  quadratically-shifted epigraphs, `TauCeti.GeodesicallyConvex (-ρ)`, and
  `NonsmoothOptimization.IsWeaklyConvex`.
* `Papers.arxiv_2410_20977.example1_isRhoWeaklyConvex`: Example 1,
  `x ↦ |(x - a) * (x - b)|` is `2`-weakly convex on `ℝ`.
* `Papers.arxiv_2410_20977.fenchelConjugate_innerₗ_eq_iSup`: Fenchel conjugate bridge for
  Definition 2 via `TauCeti.fenchelConjugate (innerₗ X)`.
* `Papers.arxiv_2410_20977.proximalEpsSubdiff`: global proximal $\varepsilon$-subdifferential
  $\partial^\varepsilon_C F(x_0)$, matching
  `TauCeti.strongSubdifferential (-ρ)` when `ε = 0, C = ρ / 2` and
  `TauCeti.subdifferential (innerₗ X)` when `ε = 0, C = 0`.
* `Papers.arxiv_2410_20977.effDom_strongSubdifferential_subset` and
  `Papers.arxiv_2410_20977.effDom_proximalEpsSubdiff_eq`: Proposition 1 on effective domains.
* `Papers.arxiv_2410_20977.proximalEpsSubdiff_add_subset` and
  `Papers.arxiv_2410_20977.proximalEpsSubdiff_add_eq`: Theorem 1
  global proximal $\varepsilon$-subdifferential sum rules.

## Source correspondence

* `\label{def:paraconvexity}` (`main.tex:354-360`): `IsRhoWeaklyConvex`,
  `isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq`, `isRhoWeaklyConvex_iff_geodesicallyConvex`.
* `\label{ex: weak convexity}` (`main.tex:362-364`): `example1_isRhoWeaklyConvex`.
* Conjugate definition (`main.tex:368-373`): `fenchelConjugate_innerₗ_eq_iSup`.
* `\label{def: subgrad weakly convex rho}` (`main.tex:377-391`): `proximalEpsSubdiff`,
  `proximalEpsSubdiff_zero_eq_strongSubdifferential`.
* Proposition 1 (`main.tex:396-402`): `effDom_strongSubdifferential_subset`,
  `effDom_proximalEpsSubdiff_eq`.
* `\label{theo: MReps}` (`main.tex:404-420`): `proximalEpsSubdiff_add_subset`,
  `proximalEpsSubdiff_add_eq`.

## Formalization Notes

None in Section 2 (`h` in Proposition 1, line 401, refers to the same function `F`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### Effective domain, Fenchel conjugate bridge, and $\rho$-weak convexity -/

section EffectiveDomain

variable {X : Type*}

/-- Effective domain `{x : X | F x ≠ ⊤}` of an extended-real function `F : X → EReal`. -/
def effDom (F : X → EReal) : Set X :=
  {x : X | F x ≠ ⊤}

/-- Definitional formula for `effDom`. -/
theorem effDom_def (F : X → EReal) : effDom F = {x : X | F x ≠ ⊤} :=
  rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {F : X → EReal} {x : X} : x ∈ effDom F ↔ F x ≠ ⊤ :=
  Iff.rfl

end EffectiveDomain

section WeakConvexity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Definition 2 bridge: on a real inner product space `X`, `TauCeti.fenchelConjugate (innerₗ X) F`
coincides with `u ↦ ⨆ x, ((⟪u, x⟫_ℝ : EReal) - F x)`. -/
theorem fenchelConjugate_innerₗ_eq_iSup (F : X → EReal) (u : X) :
    TauCeti.fenchelConjugate (innerₗ X) F u = ⨆ x : X, ((⟪u, x⟫_ℝ : EReal) - F x) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Definition 1: a function `h : X → EReal` avoiding `⊥` is
`ρ`-weakly convex (`ρ ≥ 0`) if for all `x, y : X` and `lam ∈ [0, 1]`,
`h (lam • x + (1 - lam) • y) ≤ lam * h x + (1 - lam) * h y + lam * (1 - lam) * (ρ / 2) * ‖x - y‖²`.
-/
def IsRhoWeaklyConvex (ρ : ℝ) (h : X → EReal) : Prop :=
  0 ≤ ρ ∧ (∀ x : X, h x ≠ ⊥) ∧
    ∀ ⦃x y : X⦄ ⦃lam : ℝ⦄, 0 ≤ lam → lam ≤ 1 →
      h (lam • x + (1 - lam) • y) ≤
        (lam : EReal) * h x + ((1 - lam : ℝ) : EReal) * h y +
          ((lam * (1 - lam) * (ρ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)

/-- Definitional characterization of `IsRhoWeaklyConvex`. -/
theorem isRhoWeaklyConvex_def (ρ : ℝ) (h : X → EReal) :
    IsRhoWeaklyConvex ρ h ↔
      0 ≤ ρ ∧ (∀ x : X, h x ≠ ⊥) ∧
        ∀ ⦃x y : X⦄ ⦃lam : ℝ⦄, 0 ≤ lam → lam ≤ 1 →
          h (lam • x + (1 - lam) • y) ≤
            (lam : EReal) * h x + ((1 - lam : ℝ) : EReal) * h y +
              ((lam * (1 - lam) * (ρ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Simplification equivalence for `IsRhoWeaklyConvex`. -/
@[simp, grind =]
theorem isRhoWeaklyConvex_iff {ρ : ℝ} {h : X → EReal} :
    IsRhoWeaklyConvex ρ h ↔
      0 ≤ ρ ∧ (∀ x : X, h x ≠ ⊥) ∧
        ∀ ⦃x y : X⦄ ⦃lam : ℝ⦄, 0 ≤ lam → lam ≤ 1 →
          h (lam • x + (1 - lam) • y) ≤
            (lam : EReal) * h x + ((1 - lam : ℝ) : EReal) * h y +
              ((lam * (1 - lam) * (ρ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

private lemma norm_affine_combo_sq (x y : X) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ‖lam • x + (1 - lam) • y‖ ^ 2 =
      lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 - lam * (1 - lam) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.mpr h1), real_inner_smul_left, real_inner_smul_right, mul_pow,
    mul_pow]
  ring

private lemma real_pos_mul_ereal_ne_bot {a : ℝ} (ha : 0 < a) {z : EReal} (hz : z ≠ ⊥) :
    (a : EReal) * z ≠ ⊥ := by
  induction hz_eq : z using EReal.rec with
  | bot => exact absurd hz_eq hz
  | top => rw [EReal.coe_mul_top_of_pos ha]; exact top_ne_bot
  | coe s => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

/-- `ρ`-weak convexity (`ρ ≥ 0`) of `h : X → EReal` (avoiding `⊥`) is equivalent to convexity of
the real epigraph of the quadratically shifted function `x ↦ h x + (ρ / 2) * ‖x‖²`. -/
theorem isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq {ρ : ℝ} {h : X → EReal}
    (hρ : 0 ≤ ρ) (hbot : ∀ x : X, h x ≠ ⊥) :
    IsRhoWeaklyConvex ρ h ↔
      Convex ℝ {p : X × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  let g : X → EReal := fun z ↦ h z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  constructor
  · rintro ⟨_, _, hsec⟩ ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have hxt : h x ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_coe] at hx
      exact (not_le_of_gt (EReal.coe_lt_top rx)) hx
    have hyt : h y ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_coe] at hy
      exact (not_le_of_gt (EReal.coe_lt_top ry)) hy
    rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hyt (hbot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
    have hba : 1 - a = b := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hs := hsec (x := x) (y := y) ha ha1
    rw [hba, ← EReal.coe_toReal hxt (hbot x), ← EReal.coe_toReal hyt (hbot y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hs
    have hzt : h (a • x + b • y) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hs
    rw [← EReal.coe_toReal hzt (hbot _), EReal.coe_le_coe_iff] at hs
    rw [← EReal.coe_toReal hzt (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hpar := norm_affine_combo_sq x y ha ha1
    rw [hba] at hpar
    rw [hpar]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · intro hconv
    refine ⟨hρ, hbot, fun x y lam h0 h1 ↦ ?_⟩
    rcases eq_or_ne lam 0 with rfl | hlam0
    · simp
    rcases eq_or_ne lam 1 with rfl | hlam1
    · simp
    have hlam_pos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hlam0)
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne h1 hlam1)
    rcases eq_or_ne (h x) ⊤ with hxt | hxt
    · rw [hxt, EReal.coe_mul_top_of_pos hlam_pos]
      have h2ne := real_pos_mul_ereal_ne_bot h1lam_pos (hbot y)
      rw [EReal.top_add_of_ne_bot h2ne, EReal.top_add_coe]
      exact le_top
    rcases eq_or_ne (h y) ⊤ with hyt | hyt
    · rw [hyt, EReal.coe_mul_top_of_pos h1lam_pos]
      have h1ne := real_pos_mul_ereal_ne_bot hlam_pos (hbot x)
      rw [EReal.add_top_of_ne_bot h1ne, EReal.top_add_coe]
      exact le_top
    have hgx : g x ≠ ⊤ := by dsimp [g]; exact EReal.add_ne_top hxt (EReal.coe_ne_top _)
    have hgy : g y ≠ ⊤ := by dsimp [g]; exact EReal.add_ne_top hyt (EReal.coe_ne_top _)
    have hepi := TauCeti.le_coe_of_convex_epigraph hconv hgx hgy h0 (sub_nonneg.mpr h1)
      (add_sub_cancel lam 1)
    have hx_val : (g x).toReal = (h x).toReal + ρ / 2 * ‖x‖ ^ 2 := by
      change (h x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)).toReal = _
      conv_lhs => rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_add, EReal.toReal_coe]
    have hy_val : (g y).toReal = (h y).toReal + ρ / 2 * ‖y‖ ^ 2 := by
      change (h y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)).toReal = _
      conv_lhs => rw [← EReal.coe_toReal hyt (hbot y), ← EReal.coe_add, EReal.toReal_coe]
    have hzt : g (lam • x + (1 - lam) • y) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hepi
    have hht : h (lam • x + (1 - lam) • y) ≠ ⊤ := by
      intro htop
      rw [show g (lam • x + (1 - lam) • y) =
          h (lam • x + (1 - lam) • y) + ((ρ / 2 * ‖lam • x + (1 - lam) • y‖ ^ 2 : ℝ) : EReal)
        from rfl, htop, EReal.top_add_coe] at hzt
      exact hzt rfl
    rw [show g (lam • x + (1 - lam) • y) =
        h (lam • x + (1 - lam) • y) + ((ρ / 2 * ‖lam • x + (1 - lam) • y‖ ^ 2 : ℝ) : EReal)
      from rfl, ← EReal.coe_toReal hht (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hepi
    rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_toReal hyt (hbot y),
      ← EReal.coe_toReal hht (hbot _), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hpar := norm_affine_combo_sq x y h0 h1
    rw [hx_val, hy_val, hpar] at hepi
    linarith

/-- Equivalence between `IsRhoWeaklyConvex ρ h` and `TauCeti.GeodesicallyConvex (-ρ) h` for
`0 ≤ ρ` and `∀ x, h x ≠ ⊥`. -/
theorem isRhoWeaklyConvex_iff_geodesicallyConvex {ρ : ℝ} {h : X → EReal}
    (hρ : 0 ≤ ρ) (hbot : ∀ x : X, h x ≠ ⊥) :
    IsRhoWeaklyConvex ρ h ↔ TauCeti.GeodesicallyConvex (-ρ) h := by
  rw [isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hρ hbot,
    TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hbot]
  have heq : {p : X × ℝ | h p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ ↑p.2} =
      {p : X × ℝ | h p.1 - ((-ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ ↑p.2} := by
    ext p
    simp only [mem_ofPred_eq, neg_div, neg_mul, EReal.coe_neg]
    rw [sub_eq_add_neg, neg_neg]
  rw [heq]

/-- Bridge to `NonsmoothOptimization.IsWeaklyConvex` for real-valued functions `f : X → ℝ`. -/
theorem isRhoWeaklyConvex_coe_iff_isWeaklyConvex {ρ : ℝ} (hρ : 0 ≤ ρ) {f : X → ℝ} :
    IsRhoWeaklyConvex ρ (fun x ↦ (f x : EReal)) ↔ NonsmoothOptimization.IsWeaklyConvex ρ f := by
  rw [isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hρ (fun _ ↦ EReal.coe_ne_bot _),
    NonsmoothOptimization.isWeaklyConvex_iff]
  have h1 := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set X))
    (u := fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2))
  simp only [mem_univ, ↓reduceIte, EReal.coe_add] at h1
  exact h1.symm

/-- Quadratic example (`main.tex:361`): `x ↦ -a * ‖x‖²` (`a > 0`) is `(2 * a)`-weakly convex. -/
theorem isRhoWeaklyConvex_neg_smul_norm_sq {a : ℝ} (ha : 0 < a) :
    IsRhoWeaklyConvex (2 * a) (fun x : X ↦ ((-(a * ‖x‖ ^ 2) : ℝ) : EReal)) := by
  rw [isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq (by linarith) (fun _ ↦ EReal.coe_ne_bot _)]
  have heq : {p : X × ℝ | ((-(a * ‖p.1‖ ^ 2) : ℝ) : EReal) +
        (((2 * a) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      {p : X × ℝ | (0 : ℝ) ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    ring_nf
  rw [heq]
  exact convex_halfSpace_ge (LinearMap.snd ℝ X ℝ).isLinear 0

/-- Example 1: for any `a, b : ℝ` (including `a < b`),
`f x = |(x - a) * (x - b)|` is `2`-weakly convex on `ℝ`. -/
theorem example1_isRhoWeaklyConvex (a b : ℝ) :
    IsRhoWeaklyConvex 2 (fun x : ℝ ↦ ((|(x - a) * (x - b)| : ℝ) : EReal)) := by
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex (by norm_num),
    NonsmoothOptimization.isWeaklyConvex_iff]
  have hrew : (fun x : ℝ ↦ |(x - a) * (x - b)| + 2 / 2 * ‖x‖ ^ 2) =
      fun x : ℝ ↦ max (2 * x ^ 2 - (a + b) * x + a * b) ((a + b) * x - a * b) := by
    ext x
    rw [Real.norm_eq_abs, sq_abs, div_self two_ne_zero, one_mul]
    rcases le_total 0 ((x - a) * (x - b)) with h | h
    · rw [abs_of_nonneg h, max_eq_left]
      · ring
      · linarith
    · rw [abs_of_nonpos h, max_eq_right]
      · ring
      · nlinarith [sq_nonneg x]
  rw [hrew]
  refine ConvexOn.sup ?_ ?_
  · refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : 2 * (s * x + t * y) ^ 2 =
        2 * s * x ^ 2 + 2 * t * y ^ 2 - 2 * s * t * (x - y) ^ 2 := by
      have h1 : (s * x + t * y) ^ 2 =
          (s + t) * (s * x ^ 2 + t * y ^ 2) - s * t * (x - y) ^ 2 := by ring
      rw [hst, one_mul] at h1
      linarith
    have hid : 2 * (s * x + t * y) ^ 2 - (a + b) * (s * x + t * y) + a * b -
        (s * (2 * x ^ 2 - (a + b) * x + a * b) + t * (2 * y ^ 2 - (a + b) * y + a * b)) =
        -2 * s * t * (x - y) ^ 2 + (1 - (s + t)) * (a * b) := by
      rw [hsq]
      ring
    rw [hst, sub_self, zero_mul, add_zero] at hid
    have hnonpos : -2 * s * t * (x - y) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hs ht, sq_nonneg (x - y)]
    linarith
  · refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    have hid : (a + b) * (s * x + t * y) - a * b -
        (s * ((a + b) * x - a * b) + t * ((a + b) * y - a * b)) =
        (s + t - 1) * (a * b) := by ring
    rw [hst, sub_self, zero_mul] at hid
    linarith

end WeakConvexity

/-! ### Global proximal $\varepsilon$-subdifferential, Proposition 1, and Theorem 1 -/

section ProximalSubdifferential

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Definition 3: the global proximal
`ε`-subdifferential `∂^ε_C F(x₀)` of `F : X → EReal` at `x₀ ∈ effDom F` (`F x₀ ≠ ⊥, F x₀ ≠ ⊤`). -/
def proximalEpsSubdiff (ε C : ℝ) (F : X → EReal) (x₀ : X) : Set X :=
  {v : X | F x₀ ≠ ⊥ ∧ F x₀ ≠ ⊤ ∧
    ∀ x : X, F x₀ + ((⟪v, x - x₀⟫_ℝ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ F x}

/-- Definitional formula for `proximalEpsSubdiff`. -/
theorem proximalEpsSubdiff_def (ε C : ℝ) (F : X → EReal) (x₀ : X) :
    proximalEpsSubdiff ε C F x₀ =
      {v : X | F x₀ ≠ ⊥ ∧ F x₀ ≠ ⊤ ∧
        ∀ x : X, F x₀ + ((⟪v, x - x₀⟫_ℝ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ F x} :=
  rfl

/-- Membership characterization for `proximalEpsSubdiff`. -/
@[simp, grind =]
theorem mem_proximalEpsSubdiff_iff {ε C : ℝ} {F : X → EReal} {x₀ v : X} :
    v ∈ proximalEpsSubdiff ε C F x₀ ↔
      F x₀ ≠ ⊥ ∧ F x₀ ≠ ⊤ ∧
        ∀ x : X, F x₀ + ((⟪v, x - x₀⟫_ℝ - C * ‖x - x₀‖ ^ 2 - ε : ℝ) : EReal) ≤ F x :=
  Iff.rfl

/-- At `ε = 0` and `C = ρ / 2`, `proximalEpsSubdiff` matches
`TauCeti.strongSubdifferential (-ρ) F x₀` (the paper's `∂_ρ F(x₀)`). -/
@[simp, grind =]
theorem proximalEpsSubdiff_zero_eq_strongSubdifferential (ρ : ℝ) (F : X → EReal) (x₀ : X) :
    proximalEpsSubdiff 0 (ρ / 2) F x₀ = TauCeti.strongSubdifferential (-ρ) F x₀ := by
  ext v
  simp only [mem_proximalEpsSubdiff_iff, TauCeti.mem_strongSubdifferential_iff, sub_zero,
    neg_div, neg_mul, ← sub_eq_add_neg]

/-- At `ε = 0` and `C = 0`, `proximalEpsSubdiff` matches the convex subdifferential
`TauCeti.subdifferential (innerₗ X) F x₀`. -/
@[simp, grind =]
theorem proximalEpsSubdiff_zero_zero_eq_subdifferential (F : X → EReal) (x₀ : X) :
    proximalEpsSubdiff 0 0 F x₀ = TauCeti.subdifferential (innerₗ X) F x₀ := by
  rw [← TauCeti.strongSubdifferential_zero F x₀]
  simpa using proximalEpsSubdiff_zero_eq_strongSubdifferential 0 F x₀

/-- Quadratic shift equivalence for `proximalEpsSubdiff`:
`v ∈ ∂^ε_{ρ/2} F(x₀) ↔ v + ρ • x₀ ∈ ∂^ε_0 (F + (ρ/2) ‖·‖²)(x₀)`. -/
theorem mem_proximalEpsSubdiff_iff_shifted {ε ρ : ℝ} {F : X → EReal} {x₀ v : X} :
    v ∈ proximalEpsSubdiff ε (ρ / 2) F x₀ ↔
      v + ρ • x₀ ∈ proximalEpsSubdiff ε 0
        (fun z ↦ F z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ := by
  rcases eq_or_ne (F x₀) ⊥ with hbot | hbot
  · have hbot' : F x₀ + ((ρ / 2 * ‖x₀‖ ^ 2 : ℝ) : EReal) = ⊥ := by
      rw [hbot]; exact EReal.bot_add _
    rw [mem_proximalEpsSubdiff_iff, mem_proximalEpsSubdiff_iff, hbot', hbot]
    simp
  rcases eq_or_ne (F x₀) ⊤ with htop | htop
  · have htop' : F x₀ + ((ρ / 2 * ‖x₀‖ ^ 2 : ℝ) : EReal) = ⊤ := by
      rw [htop]; exact EReal.top_add_coe _
    rw [mem_proximalEpsSubdiff_iff, mem_proximalEpsSubdiff_iff, htop', htop]
    simp
  obtain ⟨r, hr⟩ : ∃ r : ℝ, F x₀ = r := ⟨(F x₀).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [mem_proximalEpsSubdiff_iff, mem_proximalEpsSubdiff_iff, hr, ← EReal.coe_add]
  refine and_congr (by exact iff_of_true (EReal.coe_ne_bot _) (EReal.coe_ne_bot _))
    (and_congr (by exact iff_of_true (EReal.coe_ne_top _) (EReal.coe_ne_top _))
      (forall_congr' fun x ↦ ?_))
  simp only [zero_mul, sub_zero]
  have hid : r + ρ / 2 * ‖x₀‖ ^ 2 + (⟪v + ρ • x₀, x - x₀⟫_ℝ - ε) =
      r + (⟪v, x - x₀⟫_ℝ - ρ / 2 * ‖x - x₀‖ ^ 2 - ε) + ρ / 2 * ‖x‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm x₀ x]
    ring
  induction F x using EReal.rec with
  | bot =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.bot_add _]
    exact iff_of_false (not_le_of_gt (EReal.bot_lt_coe _)) (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.top_add_coe]
    simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- Equivalence between `0`-quadratic `ε`-subdifferential and Fenchel conjugate inequality for
functions avoiding `⊥`. -/
theorem mem_proximalEpsSubdiff_zero_iff_fenchelConjugate {ε : ℝ} {F : X → EReal}
    (hbot : ∀ x : X, F x ≠ ⊥) {x₀ v : X} :
    v ∈ proximalEpsSubdiff ε 0 F x₀ ↔
      F x₀ ≠ ⊤ ∧
        F x₀ + TauCeti.fenchelConjugate (innerₗ X) F v ≤ ((⟪v, x₀⟫_ℝ + ε : ℝ) : EReal) := by
  rw [mem_proximalEpsSubdiff_iff]
  simp only [hbot x₀, ne_eq, not_false_eq_true, true_and, zero_mul, sub_zero]
  refine and_congr_right fun htop ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, F x₀ = r := ⟨(F x₀).toReal, (EReal.coe_toReal htop (hbot x₀)).symm⟩
  rw [hr]
  have hstep1 :
      (r : EReal) + TauCeti.fenchelConjugate (innerₗ X) F v ≤ ((⟪v, x₀⟫_ℝ + ε : ℝ) : EReal) ↔
        TauCeti.fenchelConjugate (innerₗ X) F v ≤ ((⟪v, x₀⟫_ℝ + ε - r : ℝ) : EReal) := by
    constructor
    · intro h
      have hsub := EReal.sub_le_sub h (le_rfl : (r : EReal) ≤ r)
      rw [add_comm (r : EReal), EReal.add_sub_cancel_right] at hsub
      · rwa [← EReal.coe_sub] at hsub
    · intro h
      have hadd := add_le_add_left h (r : EReal)
      rw [← EReal.coe_add, sub_add_cancel, add_comm] at hadd
      exact hadd
  rw [hstep1, TauCeti.fenchelConjugate_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm v x]
  induction hx_eq : F x using EReal.rec with
  | bot => exact absurd hx_eq (hbot x)
  | top => simp [EReal.sub_top]
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
      inner_sub_right]
    constructor <;> intro h <;> linarith

/-- Proposition 1, part 1 (`main.tex:399`): the effective domain of `∂_ρ F` is contained in
`effDom F`. -/
theorem effDom_strongSubdifferential_subset {ρ : ℝ} (F : X → EReal) :
    {x : X | (TauCeti.strongSubdifferential (-ρ) F x).Nonempty} ⊆ effDom F :=
  fun _ ⟨_, hv⟩ ↦ TauCeti.ne_top_of_mem_strongSubdifferential hv

/-- Proposition 1, part 2 (`main.tex:401`): for a proper, lower semicontinuous, `ρ`-weakly convex
function `F` on a Hilbert space `X` (`ρ ≥ 0`) and any `ε > 0`, `dom ∂^ε_ρ F = effDom F`. -/
theorem effDom_proximalEpsSubdiff_eq [CompleteSpace X] {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε)
    {F : X → EReal} (hF_prop : TauCeti.IsProper F) (hF_lsc : LowerSemicontinuous F)
    (hF_wc : IsRhoWeaklyConvex ρ F) :
    {x : X | (proximalEpsSubdiff ε (ρ / 2) F x).Nonempty} = effDom F := by
  ext x₀
  refine ⟨fun ⟨_, hv⟩ ↦ (mem_proximalEpsSubdiff_iff.1 hv).2.1, fun hx₀ ↦ ?_⟩
  let G : X → EReal := fun z ↦ F z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hG_conv : Convex ℝ {p : X × ℝ | G p.1 ≤ p.2} :=
    (isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hρ hF_prop.ne_bot).1 hF_wc
  have hG_lsc : LowerSemicontinuous G := by
    have hcont : Continuous (fun z : X ↦ ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((continuous_norm.pow 2).const_mul (ρ / 2))
    exact hF_lsc.add' hcont.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hG_bot (z : X) : G z ≠ ⊥ := by
    dsimp only [G]
    rw [EReal.add_ne_bot_iff]
    exact ⟨hF_prop.ne_bot z, EReal.coe_ne_bot _⟩
  have hx₀F : F x₀ ≠ ⊤ := hx₀
  have hx₀G : G x₀ ≠ ⊤ := by dsimp [G]; exact EReal.add_ne_top hx₀F (EReal.coe_ne_top _)
  have hlt : (((G x₀).toReal - ε : ℝ) : EReal) < G x₀ := by
    conv_rhs => rw [← EReal.coe_toReal hx₀G (hG_bot x₀)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨ℓ, c, hminor, hstrict⟩ := TauCeti.exists_affine_le_of_lt hG_conv hG_lsc hG_bot hlt
  set u : X := (InnerProductSpace.toDual ℝ X).symm ℓ
  have hu_apply (z : X) : ⟪u, z⟫_ℝ = ℓ z := by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨u - ρ • x₀, ?_⟩
  rw [mem_proximalEpsSubdiff_iff_shifted, sub_add_cancel, mem_proximalEpsSubdiff_iff]
  refine ⟨hG_bot x₀, hx₀G, fun z ↦ ?_⟩
  have hz_le := hminor z
  have hx_coe : G x₀ + ((⟪u, z - x₀⟫_ℝ - 0 * ‖z - x₀‖ ^ 2 - ε : ℝ) : EReal) =
      (((G x₀).toReal + (⟪u, z - x₀⟫_ℝ - ε) : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hx₀G (hG_bot x₀), ← EReal.coe_add]
    congr 1; ring
  rw [hx_coe]
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hz_le
  rw [hu_apply (z - x₀), map_sub]
  linarith

/-- Theorem 1, inclusion (`eq: inclusion MR: eps`):
for any `x`, `ε ≥ ε₀ + ε₁`, and `ρ ≥ ρ₀ + ρ₁`,
`∂^{ε₀}_{ρ₀/2} f₀(x) + ∂^{ε₁}_{ρ₁/2} f₁(x) ⊆ ∂^ε_{ρ/2} (f₀ + f₁)(x)`. -/
theorem proximalEpsSubdiff_add_subset {ε₀ ε₁ ε ρ₀ ρ₁ ρ : ℝ} {f₀ f₁ : X → EReal} {x : X}
    (hε : ε₀ + ε₁ ≤ ε) (hρ : ρ₀ + ρ₁ ≤ ρ) :
    proximalEpsSubdiff ε₀ (ρ₀ / 2) f₀ x + proximalEpsSubdiff ε₁ (ρ₁ / 2) f₁ x ⊆
      proximalEpsSubdiff ε (ρ / 2) (f₀ + f₁) x := by
  rintro v ⟨v₀, hv₀, v₁, hv₁, rfl⟩
  rw [mem_proximalEpsSubdiff_iff] at hv₀ hv₁ ⊢
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · rw [Pi.add_apply, EReal.add_ne_bot_iff]; exact ⟨hv₀.1, hv₁.1⟩
  · rw [Pi.add_apply]; exact EReal.add_ne_top hv₀.2.1 hv₁.2.1
  · have h0 := hv₀.2.2 z
    have h1 := hv₁.2.2 z
    have hsum := add_le_add h0 h1
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, f₀ x = r₀ := ⟨(f₀ x).toReal, (EReal.coe_toReal hv₀.2.1 hv₀.1).symm⟩
    obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, f₁ x = r₁ := ⟨(f₁ x).toReal, (EReal.coe_toReal hv₁.2.1 hv₁.1).symm⟩
    have hlhs :
        (f₀ x + ((⟪v₀, z - x⟫_ℝ - ρ₀ / 2 * ‖z - x‖ ^ 2 - ε₀ : ℝ) : EReal)) +
          (f₁ x + ((⟪v₁, z - x⟫_ℝ - ρ₁ / 2 * ‖z - x‖ ^ 2 - ε₁ : ℝ) : EReal)) =
        (f₀ + f₁) x +
          (((⟪v₀ + v₁, z - x⟫_ℝ - (ρ₀ + ρ₁) / 2 * ‖z - x‖ ^ 2 - (ε₀ + ε₁) : ℝ)) : EReal) := by
      rw [Pi.add_apply, hr₀, hr₁]
      norm_cast
      rw [inner_add_left]
      ring
    rw [hlhs] at hsum
    have hmon :
        (f₀ + f₁) x + ((⟪v₀ + v₁, z - x⟫_ℝ - ρ / 2 * ‖z - x‖ ^ 2 - ε : ℝ) : EReal) ≤
          (f₀ + f₁) x +
            ((⟪v₀ + v₁, z - x⟫_ℝ - (ρ₀ + ρ₁) / 2 * ‖z - x‖ ^ 2 - (ε₀ + ε₁) : ℝ) : EReal) := by
      refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) ((f₀ + f₁) x)
      have hsq : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
      nlinarith
    exact hmon.trans hsum

/-- Helper: convex `0`-quadratic `ε`-subdifferential sum equality under Rockafellar's
qualification condition. -/
private lemma proximalEpsSubdiff_zero_add_eq [CompleteSpace X] (ε : ℝ)
    {g₀ g₁ : X → EReal}
    (hg₀_conv : Convex ℝ {p : X × ℝ | g₀ p.1 ≤ p.2})
    (hg₁_conv : Convex ℝ {p : X × ℝ | g₁ p.1 ≤ p.2})
    (hg₀_bot : ∀ z : X, g₀ z ≠ ⊥) (hg₁_bot : ∀ z : X, g₁ z ≠ ⊥)
    (hqual : ∃ z₀ : X, g₀ z₀ ≠ ⊤ ∧ g₁ z₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, g₀ w ≤ M)
    (x : X) :
    proximalEpsSubdiff ε 0 (g₀ + g₁) x =
      ⋃ (ε₀ : ℝ) (ε₁ : ℝ) (_ : 0 ≤ ε₀) (_ : 0 ≤ ε₁) (_ : ε₀ + ε₁ ≤ ε),
        proximalEpsSubdiff ε₀ 0 g₀ x + proximalEpsSubdiff ε₁ 0 g₁ x := by
  ext u
  constructor
  · intro hu
    have hgsum_bot (z : X) : (g₀ + g₁) z ≠ ⊥ := by
      rw [Pi.add_apply, EReal.add_ne_bot_iff]; exact ⟨hg₀_bot z, hg₁_bot z⟩
    rw [mem_proximalEpsSubdiff_zero_iff_fenchelConjugate hgsum_bot] at hu
    obtain ⟨hx_top, hfy⟩ := hu
    rw [Pi.add_apply] at hx_top
    have hx₀_top : g₀ x ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot (hg₁_bot x)] at hx_top; exact hx_top rfl
    have hx₁_top : g₁ x ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot (hg₀_bot x)] at hx_top; exact hx_top rfl
    have hconj_top : TauCeti.fenchelConjugate (innerₗ X) (g₀ + g₁) u ≠ ⊤ := by
      intro htop
      rw [htop, EReal.add_top_of_ne_bot (hgsum_bot x)] at hfy
      exact (not_le_of_gt (EReal.coe_lt_top (⟪u, x⟫_ℝ + ε))) hfy
    have hqual' : ∃ x₀ : X, g₁ x₀ ≠ ⊤ ∧ g₀ x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g₀ w ≤ M := by
      obtain ⟨z₀, hz₀, hz₁, M, hM⟩ := hqual
      exact ⟨z₀, hz₁, hz₀, M, hM⟩
    have hcomm : g₀ + g₁ = g₁ + g₀ := add_comm g₀ g₁
    have hconj_top' : TauCeti.fenchelConjugate (innerₗ X) (g₁ + g₀) u ≠ ⊤ := hcomm ▸ hconj_top
    obtain ⟨hfc_eq, hex⟩ :=
      TauCeti.fenchelConjugate_innerₗ_add_eq_infimalConv hg₁_conv hg₀_conv hg₁_bot hg₀_bot hqual'
    have hex_u := hex u hconj_top'
    rw [TauCeti.isExactInfimalConv_iff] at hex_u
    obtain ⟨u₁, hu₁⟩ := hex_u
    set u₀ : X := u - u₁
    have hinf_eq : TauCeti.fenchelConjugate (innerₗ X) (g₀ + g₁) u =
        TauCeti.fenchelConjugate (innerₗ X) g₀ u₀ +
          TauCeti.fenchelConjugate (innerₗ X) g₁ u₁ := by
      rw [hcomm, congrFun hfc_eq u, hu₁, add_comm]
    have h0_bot : TauCeti.fenchelConjugate (innerₗ X) g₀ u₀ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₀_top u₀
    have h1_bot : TauCeti.fenchelConjugate (innerₗ X) g₁ u₁ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₁_top u₁
    have h0_top : TauCeti.fenchelConjugate (innerₗ X) g₀ u₀ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot h1_bot] at hinf_eq
      exact hconj_top hinf_eq
    have h1_top : TauCeti.fenchelConjugate (innerₗ X) g₁ u₁ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot h0_bot] at hinf_eq
      exact hconj_top hinf_eq
    let ε₀ : ℝ := (g₀ x).toReal + (TauCeti.fenchelConjugate (innerₗ X) g₀ u₀).toReal - ⟪u₀, x⟫_ℝ
    let ε₁ : ℝ := (g₁ x).toReal + (TauCeti.fenchelConjugate (innerₗ X) g₁ u₁).toReal - ⟪u₁, x⟫_ℝ
    have hε₀_nn : 0 ≤ ε₀ := by
      have hfy0 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ X) hx₀_top h0_top
      rw [innerₗ_apply_apply, real_inner_comm u₀ x] at hfy0
      dsimp only [ε₀]; linarith
    have hε₁_nn : 0 ≤ ε₁ := by
      have hfy1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ X) hx₁_top h1_top
      rw [innerₗ_apply_apply, real_inner_comm u₁ x] at hfy1
      dsimp only [ε₁]; linarith
    have hfy_real :
        (g₀ x).toReal + (g₁ x).toReal +
            ((TauCeti.fenchelConjugate (innerₗ X) g₀ u₀).toReal +
              (TauCeti.fenchelConjugate (innerₗ X) g₁ u₁).toReal) ≤ ⟪u, x⟫_ℝ + ε := by
      rw [Pi.add_apply, hinf_eq, ← EReal.coe_toReal hx₀_top (hg₀_bot x),
        ← EReal.coe_toReal hx₁_top (hg₁_bot x), ← EReal.coe_toReal h0_top h0_bot,
        ← EReal.coe_toReal h1_top h1_bot] at hfy
      norm_cast at hfy
    have hε_sum : ε₀ + ε₁ ≤ ε := by
      have hsplit : ⟪u₀, x⟫_ℝ + ⟪u₁, x⟫_ℝ = ⟪u, x⟫_ℝ := by
        rw [← inner_add_left]
        simp [u₀]
      dsimp only [ε₀, ε₁]
      linarith
    have hu₀_mem : u₀ ∈ proximalEpsSubdiff ε₀ 0 g₀ x := by
      rw [mem_proximalEpsSubdiff_zero_iff_fenchelConjugate hg₀_bot]
      refine ⟨hx₀_top, ?_⟩
      rw [← EReal.coe_toReal hx₀_top (hg₀_bot x), ← EReal.coe_toReal h0_top h0_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [ε₀]; linarith
    have hu₁_mem : u₁ ∈ proximalEpsSubdiff ε₁ 0 g₁ x := by
      rw [mem_proximalEpsSubdiff_zero_iff_fenchelConjugate hg₁_bot]
      refine ⟨hx₁_top, ?_⟩
      rw [← EReal.coe_toReal hx₁_top (hg₁_bot x), ← EReal.coe_toReal h1_top h1_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [ε₁]; linarith
    refine mem_iUnion.2 ⟨ε₀, mem_iUnion.2 ⟨ε₁, mem_iUnion.2 ⟨hε₀_nn,
      mem_iUnion.2 ⟨hε₁_nn, mem_iUnion.2 ⟨hε_sum, ?_⟩⟩⟩⟩⟩
    exact ⟨u₀, hu₀_mem, u₁, hu₁_mem, by simp [u₀]⟩
  · intro hu
    rcases mem_iUnion.1 hu with ⟨ε₀, hu⟩
    rcases mem_iUnion.1 hu with ⟨ε₁, hu⟩
    rcases mem_iUnion.1 hu with ⟨_, hu⟩
    rcases mem_iUnion.1 hu with ⟨_, hu⟩
    rcases mem_iUnion.1 hu with ⟨hε_sum, u₀, hu₀, u₁, hu₁, rfl⟩
    have hsub := proximalEpsSubdiff_add_subset (f₀ := g₀) (f₁ := g₁) (x := x)
      (ρ₀ := 0) (ρ₁ := 0) (ρ := 0) hε_sum (by norm_num)
    simp only [zero_div] at hsub
    exact hsub ⟨u₀, hu₀, u₁, hu₁, rfl⟩

end ProximalSubdifferential

private lemma bounded_eventually_of_continuousAt {Z : Type*} [TopologicalSpace Z]
    {φ : Z → EReal} {z₀ : Z} (hbot : φ z₀ ≠ ⊥) (htop : φ z₀ ≠ ⊤) (hcont : ContinuousAt φ z₀) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, φ w ≤ (M : EReal) := by
  refine ⟨(φ z₀).toReal + 1, ?_⟩
  have hlt : φ z₀ < (((φ z₀).toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot]
    rw [EReal.coe_lt_coe_iff]
    linarith
  exact (hcont.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hw ↦ hw.le

section ProximalSubdifferentialSum

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Theorem 1, equality (`eq: equality MR: eps`):
when `f₀, f₁` are proper, `ρ₀`- and `ρ₁`-weakly convex on a Hilbert space `X`, and
`effDom f₀ ∩ effDom f₁` contains a point `z₀` where either `f₀ + (ρ₀ / 2) ‖·‖²` or
`f₁ + (ρ₁ / 2) ‖·‖²` is continuous at `z₀`, equality holds in the global proximal
`ε`-subdifferential sum rule. -/
theorem proximalEpsSubdiff_add_eq [CompleteSpace X] {ε ρ₀ ρ₁ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) {f₀ f₁ : X → EReal}
    (hf₀_prop : TauCeti.IsProper f₀) (hf₀_wc : IsRhoWeaklyConvex ρ₀ f₀)
    (hf₁_prop : TauCeti.IsProper f₁) (hf₁_wc : IsRhoWeaklyConvex ρ₁ f₁)
    (hqual : ∃ z₀ : X, f₀ z₀ ≠ ⊤ ∧ f₁ z₀ ≠ ⊤ ∧
      (ContinuousAt (fun z ↦ f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) z₀ ∨
        ContinuousAt (fun z ↦ f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) z₀))
    (x : X) :
    proximalEpsSubdiff ε ((ρ₀ + ρ₁) / 2) (f₀ + f₁) x =
      ⋃ (ε₀ : ℝ) (ε₁ : ℝ) (_ : 0 ≤ ε₀) (_ : 0 ≤ ε₁) (_ : ε₀ + ε₁ ≤ ε),
        proximalEpsSubdiff ε₀ (ρ₀ / 2) f₀ x + proximalEpsSubdiff ε₁ (ρ₁ / 2) f₁ x := by
  let g₀ : X → EReal := fun z ↦ f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  let g₁ : X → EReal := fun z ↦ f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hg₀_conv : Convex ℝ {p : X × ℝ | g₀ p.1 ≤ p.2} :=
    (isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hρ₀ hf₀_prop.ne_bot).1 hf₀_wc
  have hg₁_conv : Convex ℝ {p : X × ℝ | g₁ p.1 ≤ p.2} :=
    (isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hρ₁ hf₁_prop.ne_bot).1 hf₁_wc
  have hg₀_bot (z : X) : g₀ z ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hf₀_prop.ne_bot z, EReal.coe_ne_bot _⟩
  have hg₁_bot (z : X) : g₁ z ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hf₁_prop.ne_bot z, EReal.coe_ne_bot _⟩
  have hsum_eq : (fun z : X ↦ (f₀ + f₁) z + (((ρ₀ + ρ₁) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) = g₀ + g₁ := by
    ext z
    change (f₀ z + f₁ z) + (((ρ₀ + ρ₁) / 2 * ‖z‖ ^ 2 : ℝ) : EReal) =
      (f₀ z + ((ρ₀ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) + (f₁ z + ((ρ₁ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
    rcases eq_or_ne (f₀ z) ⊤ with hz₀ | hz₀
    · rw [hz₀, EReal.top_add_of_ne_bot (hf₁_prop.ne_bot z), EReal.top_add_coe, EReal.top_add_coe,
        EReal.top_add_of_ne_bot (hg₁_bot z)]
    rcases eq_or_ne (f₁ z) ⊤ with hz₁ | hz₁
    · rw [hz₁, EReal.add_top_of_ne_bot (hf₀_prop.ne_bot z), EReal.top_add_coe, EReal.top_add_coe,
        EReal.add_top_of_ne_bot (hg₀_bot z)]
    rw [← EReal.coe_toReal hz₀ (hf₀_prop.ne_bot z), ← EReal.coe_toReal hz₁ (hf₁_prop.ne_bot z)]
    norm_cast
    ring
  have hshift_eq :
      ∀ (v : X),
        v ∈ proximalEpsSubdiff ε ((ρ₀ + ρ₁) / 2) (f₀ + f₁) x ↔
          v + (ρ₀ + ρ₁) • x ∈ proximalEpsSubdiff ε 0 (g₀ + g₁) x := fun v ↦ by
    rw [mem_proximalEpsSubdiff_iff_shifted, hsum_eq]
  obtain ⟨z₀, hz₀_top, hz₁_top, hc⟩ := hqual
  have hg₀_z₀ : g₀ z₀ ≠ ⊤ := by dsimp [g₀]; exact EReal.add_ne_top hz₀_top (EReal.coe_ne_top _)
  have hg₁_z₀ : g₁ z₀ ≠ ⊤ := by dsimp [g₁]; exact EReal.add_ne_top hz₁_top (EReal.coe_ne_top _)
  ext v
  constructor
  · intro hv
    rw [hshift_eq v] at hv
    have hmem :
        v + (ρ₀ + ρ₁) • x ∈
          ⋃ (ε₀ : ℝ) (ε₁ : ℝ) (_ : 0 ≤ ε₀) (_ : 0 ≤ ε₁) (_ : ε₀ + ε₁ ≤ ε),
            proximalEpsSubdiff ε₀ 0 g₀ x + proximalEpsSubdiff ε₁ 0 g₁ x := by
      rcases hc with hc₀ | hc₁
      · obtain ⟨M, hM⟩ := bounded_eventually_of_continuousAt (hg₀_bot z₀) hg₀_z₀ hc₀
        rw [← proximalEpsSubdiff_zero_add_eq ε hg₀_conv hg₁_conv hg₀_bot hg₁_bot
          ⟨z₀, hg₀_z₀, hg₁_z₀, M, hM⟩ x]
        exact hv
      · obtain ⟨M, hM⟩ := bounded_eventually_of_continuousAt (hg₁_bot z₀) hg₁_z₀ hc₁
        have hhv : v + (ρ₀ + ρ₁) • x ∈ proximalEpsSubdiff ε 0 (g₁ + g₀) x := by
          rwa [add_comm g₁ g₀]
        rw [proximalEpsSubdiff_zero_add_eq ε hg₁_conv hg₀_conv hg₁_bot hg₀_bot
          ⟨z₀, hg₁_z₀, hg₀_z₀, M, hM⟩ x] at hhv
        rcases mem_iUnion.1 hhv with ⟨ε₁, hhv⟩
        rcases mem_iUnion.1 hhv with ⟨ε₀, hhv⟩
        rcases mem_iUnion.1 hhv with ⟨hε₁, hhv⟩
        rcases mem_iUnion.1 hhv with ⟨hε₀, hhv⟩
        rcases mem_iUnion.1 hhv with ⟨hε_sum, u₁, hu₁, u₀, hu₀, hu_eq⟩
        refine mem_iUnion.2 ⟨ε₀, mem_iUnion.2 ⟨ε₁, mem_iUnion.2 ⟨hε₀,
          mem_iUnion.2 ⟨hε₁, mem_iUnion.2 ⟨by linarith, ?_⟩⟩⟩⟩⟩
        refine ⟨u₀, hu₀, u₁, hu₁, ?_⟩
        dsimp only at hu_eq ⊢
        rw [add_comm u₀ u₁]
        exact hu_eq
    rcases mem_iUnion.1 hmem with ⟨ε₀, hmem⟩
    rcases mem_iUnion.1 hmem with ⟨ε₁, hmem⟩
    rcases mem_iUnion.1 hmem with ⟨hε₀, hmem⟩
    rcases mem_iUnion.1 hmem with ⟨hε₁, hmem⟩
    rcases mem_iUnion.1 hmem with ⟨hε_sum, u₀, hu₀, u₁, hu₁, hu_eq⟩
    refine mem_iUnion.2 ⟨ε₀, mem_iUnion.2 ⟨ε₁, mem_iUnion.2 ⟨hε₀,
      mem_iUnion.2 ⟨hε₁, mem_iUnion.2 ⟨hε_sum, ?_⟩⟩⟩⟩⟩
    refine ⟨u₀ - ρ₀ • x, ?_, u₁ - ρ₁ • x, ?_, ?_⟩
    · rw [mem_proximalEpsSubdiff_iff_shifted, sub_add_cancel]; exact hu₀
    · rw [mem_proximalEpsSubdiff_iff_shifted, sub_add_cancel]; exact hu₁
    · dsimp only at hu_eq ⊢
      calc (u₀ - ρ₀ • x) + (u₁ - ρ₁ • x)
          = (u₀ + u₁) - (ρ₀ + ρ₁) • x := by rw [add_smul]; abel
        _ = (v + (ρ₀ + ρ₁) • x) - (ρ₀ + ρ₁) • x := by rw [hu_eq]
        _ = v := add_sub_cancel_right v _
  · intro hv
    rcases mem_iUnion.1 hv with ⟨ε₀, hv⟩
    rcases mem_iUnion.1 hv with ⟨ε₁, hv⟩
    rcases mem_iUnion.1 hv with ⟨_, hv⟩
    rcases mem_iUnion.1 hv with ⟨_, hv⟩
    rcases mem_iUnion.1 hv with ⟨hε_sum, hv⟩
    exact proximalEpsSubdiff_add_subset hε_sum le_rfl hv

end ProximalSubdifferentialSum

/-! ### Proximal map and subdifferential calculus helpers for primal-dual updates -/

section ProximalHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Proximal map inclusion for `ρ`-weakly convex functions when `0 < σ` and `σ * ρ < 1`:
`(σ : ℝ)⁻¹ • (z - TauCeti.proximalMap f σ z) ∈ ∂_ρ f (TauCeti.proximalMap f σ z)`. -/
theorem smul_sub_proximalMap_mem_strongSubdifferential [CompleteSpace X]
    {ρ : ℝ} {f : X → EReal} {σ : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hσ : 0 < σ) (hσρ : (σ : ℝ) * ρ < 1) (z : X) :
    ((σ : ℝ)⁻¹ • (z - TauCeti.proximalMap f σ z)) ∈
      TauCeti.strongSubdifferential (-ρ) f (TauCeti.proximalMap f σ z) := by
  have hgc : TauCeti.GeodesicallyConvex (-ρ) f :=
    (isRhoWeaklyConvex_iff_geodesicallyConvex hf_wc.1 hf_prop.ne_bot).1 hf_wc
  have hlam : 0 < 1 + (-ρ) * (σ : ℝ) := by linarith
  obtain ⟨p, hp, _⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
      hf_prop hf_lsc hgc hσ hlam z
  have hmem : TauCeti.proximalMap f σ z ∈ TauCeti.moreauYosidaResolvent f σ z :=
    TauCeti.proximalMap_mem_of_nonempty ⟨p, hp⟩
  exact TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
    hf_prop hgc hσ hlam hmem

/-- Uniqueness of the proximal minimizer for `ρ`-weakly convex `f` under `σ * ρ < 1`. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_weaklyConvex [CompleteSpace X]
    {ρ : ℝ} {f : X → EReal} {σ : ℝ≥0}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ f) (hσ : 0 < σ) (hσρ : (σ : ℝ) * ρ < 1) (z : X) :
    ∃! p : X, p ∈ TauCeti.moreauYosidaResolvent f σ z := by
  have hgc : TauCeti.GeodesicallyConvex (-ρ) f :=
    (isRhoWeaklyConvex_iff_geodesicallyConvex hf_wc.1 hf_prop.ne_bot).1 hf_wc
  exact TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
    hf_prop hf_lsc hgc hσ (by linarith) z

/-- Real-valued subgradient inequality for `v ∈ TauCeti.strongSubdifferential (-ρ) f p`
written in difference form `⟪v, x - p⟫ - (ρ / 2) ‖x - p‖² ≤ (f x).toReal - (f p).toReal`. -/
theorem inner_sub_le_toReal_sub_of_mem_strongSubdifferential {ρ : ℝ} {f : X → EReal} {p v x : X}
    (hv : v ∈ TauCeti.strongSubdifferential (-ρ) f p) (hx : f x ≠ ⊤) :
    ⟪v, x - p⟫_ℝ - ρ / 2 * ‖x - p‖ ^ 2 ≤ (f x).toReal - (f p).toReal := by
  have h := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hv hx
  linarith

end ProximalHelpers

end

end Papers.arxiv_2410_20977

end
