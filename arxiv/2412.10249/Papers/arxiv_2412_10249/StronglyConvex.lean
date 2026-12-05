module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Extended-Real Strong Convexity and Proximal Contraction

This module develops extended-real `μ`-strong convexity on real inner product spaces, strong
monotonicity of the convex subdifferential, and the `(1 + τ μ)⁻¹`-Lipschitz proximal contraction
bound used throughout `arXiv:2412.10249v1`.

## Main declarations

* `IsStronglyConvex`: extended-real `μ`-strong convexity defined by epigraph convexity of
  `x ↦ φ x - (μ / 2) ‖x‖²`.
* `isStronglyConvex_coe_iff`: equivalence with Mathlib's `StrongConvexOn Set.univ μ` for coerced
  real-valued functions.
* `toReal_add_inner_add_le_toReal_of_mem_subdifferential`: strong subgradient inequality.
* `mem_subdifferential_iff_sub_smul_mem_subdifferential_sub`: subdifferential shift
  characterization.
* `mul_norm_sub_sq_le_inner_of_mem_subdifferential`: strong monotonicity
  `μ ‖x - y‖² ≤ ⟪u - v, x - y⟫`.
* `norm_proximalMap_sub_le_of_isStronglyConvex`,
  `norm_proximalMap_sub_le_of_isStronglyConvex_one`,
  `lipschitzWith_proximalMap_of_isStronglyConvex_one`: proximal contraction on complete real
  Hilbert spaces.

## Source correspondence

Read against `Sec2_ImaSk_Algorithm.tex` and `Sec3_Convergence_Analysis.tex` of `arXiv:2412.10249v1`:

* `Sec2_ImaSk_Algorithm.tex`, `\label{eq:prox_op}` (lines 98–102): `IsStronglyConvex`,
  `isStronglyConvex_coe_iff`.
* `Sec3_Convergence_Analysis.tex`, `\label{lem:step1}` (lines 222–225):
  `norm_proximalMap_sub_le_of_isStronglyConvex`, `norm_proximalMap_sub_le_of_isStronglyConvex_one`,
  `lipschitzWith_proximalMap_of_isStronglyConvex_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_10249

/-! ### Extended-real strong convexity and subdifferential strong monotonicity -/

section StronglyConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ereal_sub_coe_le_coe_iff (w : EReal) (s r : ℝ) :
    w - (s : EReal) ≤ (r : EReal) ↔ w ≤ ((r + s : ℝ) : EReal) := by
  induction w with
  | bot => simp
  | coe _ => rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, sub_le_iff_le_add]
  | top => simp

private lemma coe_le_ereal_sub_coe_iff (w : EReal) (a s : ℝ) :
    (a : EReal) ≤ w - (s : EReal) ↔ ((a + s : ℝ) : EReal) ≤ w := by
  induction w with
  | bot => simp
  | coe _ => rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_sub_iff_add_le]
  | top => simp

private lemma ereal_sub_coe_ne_bot {w : EReal} (hw : w ≠ ⊥) (s : ℝ) : w - (s : EReal) ≠ ⊥ := by
  induction w with
  | bot => exact absurd rfl hw
  | coe _ => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  | top => simp

private lemma ereal_sub_coe_ne_top {w : EReal} (hw : w ≠ ⊤) (s : ℝ) : w - (s : EReal) ≠ ⊤ := by
  induction w with
  | bot => simp
  | coe _ => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hw

private lemma ereal_coe_le_add_coe_iff (a s : ℝ) (w : EReal) :
    ((a + s : ℝ) : EReal) ≤ w + (s : EReal) ↔ (a : EReal) ≤ w := by
  induction w with
  | bot => simp
  | coe _ => rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, add_le_add_iff_right]
  | top => simp

private lemma norm_combo_sq_eq (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  obtain rfl := eq_sub_of_add_eq hab; ring

private lemma half_mul_norm_sq_sub_eq (μ : ℝ) (x z : H) :
    μ / 2 * ‖z‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 = μ * ⟪x, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 := by
  have h : ‖x + (z - x)‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫ + ‖z - x‖ ^ 2 := norm_add_sq_real x (z - x)
  rw [add_sub_cancel] at h
  calc μ / 2 * ‖z‖ ^ 2 - μ / 2 * ‖x‖ ^ 2 = μ / 2 * (‖z‖ ^ 2 - ‖x‖ ^ 2) := by ring
    _ = μ / 2 * (2 * ⟪x, z - x⟫ + ‖z - x‖ ^ 2) := by
        rw [show ‖z‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪x, z - x⟫ + ‖z - x‖ ^ 2 by linarith]
    _ = μ * ⟪x, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 := by ring

/-- Extended-real `μ`-strong convexity on a real inner product space `H`: `φ : H → EReal` is
`μ`-strongly convex when `x ↦ φ x - μ / 2 * ‖x‖ ^ 2` has convex real epigraph in `H × ℝ`. -/
def IsStronglyConvex (μ : ℝ) (φ : H → EReal) : Prop :=
  Convex ℝ {p : H × ℝ | φ p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}

@[simp, grind =] theorem isStronglyConvex_iff {μ : ℝ} {φ : H → EReal} :
    IsStronglyConvex μ φ ↔
      Convex ℝ {p : H × ℝ | φ p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := (Iff.rfl)

/-- At modulus `μ = 0`, `IsStronglyConvex 0 φ` coincides with convexity of the real epigraph. -/
theorem isStronglyConvex_zero_iff {φ : H → EReal} :
    IsStronglyConvex 0 φ ↔ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by simp [isStronglyConvex_iff]

/-- For coerced real functions `x ↦ (R x : EReal)`, `IsStronglyConvex μ` is equivalent to
`StrongConvexOn Set.univ μ R`. -/
theorem isStronglyConvex_coe_iff (μ : ℝ) (R : H → ℝ) :
    IsStronglyConvex μ (fun x ↦ (R x : EReal)) ↔ StrongConvexOn Set.univ μ R := by
  rw [strongConvexOn_iff_convex, convexOn_iff_convex_epigraph, isStronglyConvex_iff]
  congr! 1; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, ereal_sub_coe_le_coe_iff,
    EReal.coe_le_coe_iff, sub_le_iff_le_add]

/-- Quadratic chord inequality for an extended-real `μ`-strongly convex functional at points of its
effective domain. -/
theorem IsStronglyConvex.le_coe_of_ne_top {μ : ℝ} {φ : H → EReal} (hsc : IsStronglyConvex μ φ)
    {x y : H} (hx : φ x ≠ ⊤) (hy : φ y ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a • x + b • y) ≤
      ((a * (φ x).toReal + b * (φ y).toReal - a * b * (μ / 2 * ‖x - y‖ ^ 2) : ℝ) : EReal) := by
  rw [isStronglyConvex_iff] at hsc
  have hx_mem : (x, (φ x).toReal - μ / 2 * ‖x‖ ^ 2) ∈
      {p : H × ℝ | φ p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simp only [mem_ofPred_eq, ereal_sub_coe_le_coe_iff, sub_add_cancel]
    exact EReal.le_coe_toReal hx
  have hy_mem : (y, (φ y).toReal - μ / 2 * ‖y‖ ^ 2) ∈
      {p : H × ℝ | φ p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simp only [mem_ofPred_eq, ereal_sub_coe_le_coe_iff, sub_add_cancel]
    exact EReal.le_coe_toReal hy
  have hcomb := hsc hx_mem hy_mem ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    ereal_sub_coe_le_coe_iff] at hcomb
  refine hcomb.trans_eq ?_; congr 1; rw [norm_combo_sq_eq x y ha hb hab]; ring

/-- Monotonicity of `IsStronglyConvex` in the strong-convexity modulus. -/
theorem IsStronglyConvex.mono {μ₁ μ₂ : ℝ} {φ : H → EReal} (hsc : IsStronglyConvex μ₂ φ)
    (hμ : μ₁ ≤ μ₂) : IsStronglyConvex μ₁ φ := by
  rw [isStronglyConvex_iff] at hsc ⊢
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    ereal_sub_coe_le_coe_iff] at hp₁ hp₂ ⊢
  have q₁ : (p₁.1, p₁.2 + μ₁ / 2 * ‖p₁.1‖ ^ 2 - μ₂ / 2 * ‖p₁.1‖ ^ 2) ∈
      {p : H × ℝ | φ p.1 - ((μ₂ / 2 * ‖p₁.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simp only [mem_ofPred_eq, ereal_sub_coe_le_coe_iff, sub_add_cancel]; exact hp₁
  have q₂ : (p₂.1, p₂.2 + μ₁ / 2 * ‖p₂.1‖ ^ 2 - μ₂ / 2 * ‖p₂.1‖ ^ 2) ∈
      {p : H × ℝ | φ p.1 - ((μ₂ / 2 * ‖p₂.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simp only [mem_ofPred_eq, ereal_sub_coe_le_coe_iff, sub_add_cancel]; exact hp₂
  have hcomb := hsc q₁ q₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    ereal_sub_coe_le_coe_iff] at hcomb
  refine hcomb.trans (EReal.coe_le_coe_iff.2 ?_)
  have hid : a * (p₁.2 + μ₁ / 2 * ‖p₁.1‖ ^ 2 - μ₂ / 2 * ‖p₁.1‖ ^ 2) +
      b * (p₂.2 + μ₁ / 2 * ‖p₂.1‖ ^ 2 - μ₂ / 2 * ‖p₂.1‖ ^ 2) +
      μ₂ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 =
      a * p₁.2 + b * p₂.2 + μ₁ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 -
        (μ₂ - μ₁) / 2 * (a * b * ‖p₁.1 - p₂.1‖ ^ 2) := by
    rw [norm_combo_sq_eq p₁.1 p₂.1 ha hb hab]; ring
  linarith [mul_nonneg (show 0 ≤ (μ₂ - μ₁) / 2 by linarith)
    (show 0 ≤ a * b * ‖p₁.1 - p₂.1‖ ^ 2 by positivity)]

/-- Every `μ`-strongly convex extended-real functional with `0 ≤ μ` has convex real epigraph. -/
theorem IsStronglyConvex.convex_epigraph {μ : ℝ} {φ : H → EReal} (hsc : IsStronglyConvex μ φ)
    (hμ : 0 ≤ μ) : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} :=
  isStronglyConvex_zero_iff.1 (hsc.mono hμ)

/-- Strong subgradient inequality: if `φ` is `μ`-strongly convex, `u ∈ ∂φ(x)`, and `φ z ≠ ⊤`, then
`(φ x).toReal + ⟪u, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤ (φ z).toReal`. -/
theorem toReal_add_inner_add_le_toReal_of_mem_subdifferential {μ : ℝ} {φ : H → EReal}
    (hsc : IsStronglyConvex μ φ) {x u : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) φ x) {z : H} (hz : φ z ≠ ⊤) :
    (φ x).toReal + ⟪u, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤ (φ z).toReal := by
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu
  by_contra! hgt
  set δ := (φ x).toReal + ⟪u, z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 - (φ z).toReal
  have hδ : 0 < δ := sub_pos.2 hgt
  set C := |μ| * ‖z - x‖ ^ 2 + 1
  have hC : 0 < C := by positivity
  set t := min (2⁻¹ : ℝ) (δ / (2 * C))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
  set w := (1 - t) • x + t • z
  have hw_epi := hsc.le_coe_of_ne_top hx_top hz h1t ht_pos.le (sub_add_cancel 1 t)
  have hw_top : φ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
  have hw_real : (φ w).toReal ≤
      (1 - t) * (φ x).toReal + t * (φ z).toReal - (1 - t) * t * (μ / 2 * ‖z - x‖ ^ 2) := by
    have hle := EReal.toReal_le_toReal hw_epi (hbot w) (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe, norm_sub_rev x z] at hle
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu hw_top
  rw [innerₗ_apply_apply, show w - x = t • (z - x) by simp only [w]; module,
    real_inner_smul_left, real_inner_comm u (z - x)] at hsub
  have hdiv : δ ≤ t * (μ / 2 * ‖z - x‖ ^ 2) :=
    le_of_mul_le_mul_left (by simp only [δ]; nlinarith) ht_pos
  have habs : μ / 2 * ‖z - x‖ ^ 2 ≤ C := by
    simp only [C]; nlinarith [le_abs_self μ, sq_nonneg ‖z - x‖]
  have htC : t * (2 * C) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith

/-- Forward subdifferential shift for `IsStronglyConvex μ φ`. -/
theorem sub_smul_mem_subdifferential_sub_of_mem_subdifferential {μ : ℝ} {φ : H → EReal}
    (hsc : IsStronglyConvex μ φ) {x u : H} (hu : u ∈ TauCeti.subdifferential (innerₗ H) φ x) :
    u - μ • x ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ φ z - ((μ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hu
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨ereal_sub_coe_ne_bot hx_bot _, ereal_sub_coe_ne_top hx_top _, fun z ↦ ?_⟩
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · rw [hz, EReal.top_sub_coe]; exact le_top
  have hstrong := toReal_add_inner_add_le_toReal_of_mem_subdifferential hsc hu hz
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub, ← EReal.coe_add, coe_le_ereal_sub_coe_iff,
    ← EReal.coe_toReal hz (hbot z), EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_sub_right,
    real_inner_smul_right, real_inner_comm u (z - x), real_inner_comm x (z - x)]
  linarith [half_mul_norm_sq_sub_eq μ x z]

/-- Subdifferential shift characterization for a `μ`-strongly convex functional with `0 ≤ μ`:
`u ∈ ∂φ(x)` iff `u - μ • x` lies in `∂(z ↦ φ z - μ / 2 * ‖z‖ ^ 2)(x)`. -/
theorem mem_subdifferential_iff_sub_smul_mem_subdifferential_sub {μ : ℝ} {φ : H → EReal}
    (hsc : IsStronglyConvex μ φ) (hμ : 0 ≤ μ) {x u : H} :
    u ∈ TauCeti.subdifferential (innerₗ H) φ x ↔
      u - μ • x ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ φ z - ((μ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  refine ⟨sub_smul_mem_subdifferential_sub_of_mem_subdifferential hsc, fun h ↦ ?_⟩
  rw [TauCeti.mem_subdifferential_iff] at h ⊢
  rcases h with ⟨hψ_bot, hψ_top, hle⟩
  have hx_bot : φ x ≠ ⊥ := fun hx ↦ hψ_bot (by rw [hx, EReal.bot_sub])
  have hx_top : φ x ≠ ⊤ := fun hx ↦ hψ_top (by rw [hx, EReal.top_sub_coe])
  refine ⟨hx_bot, hx_top, fun z ↦ ?_⟩
  have hz := hle z
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub, ← EReal.coe_add,
    coe_le_ereal_sub_coe_iff] at hz
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add]
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hz
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_sub_right, real_inner_smul_right,
    real_inner_comm x (z - x)]
  have hsq : 0 ≤ μ / 2 * ‖z - x‖ ^ 2 := by positivity
  linarith [half_mul_norm_sq_sub_eq μ x z]

/-- Strong monotonicity of `∂φ` for `IsStronglyConvex μ φ`: `u ∈ ∂φ(x)` and `v ∈ ∂φ(y)` imply
`μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫`. -/
theorem mul_norm_sub_sq_le_inner_of_mem_subdifferential {μ : ℝ} {φ : H → EReal}
    (hsc : IsStronglyConvex μ φ) {x y u v : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) φ x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) φ y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫ := by
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (sub_smul_mem_subdifferential_sub_of_mem_subdifferential hsc hv)
    (sub_smul_mem_subdifferential_sub_of_mem_subdifferential hsc hu)
  simp only [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right] at hmono
  have hxy : μ * ‖x - y‖ ^ 2 = μ * ⟪x - y, x⟫ - μ * ⟪x - y, y⟫ := by
    rw [← mul_sub, ← inner_sub_right, real_inner_self_eq_norm_sq]
  rw [inner_sub_left, real_inner_comm (x - y) u, real_inner_comm (x - y) v]; linarith

/-- The quadratic functional `x ↦ μ / 2 * ‖x‖ ^ 2` on `H` is `μ`-strongly convex. -/
theorem isStronglyConvex_mul_half_norm_sq (μ : ℝ) :
    IsStronglyConvex μ (fun x : H ↦ ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [isStronglyConvex_iff]
  convert convex_halfSpace_ge (LinearMap.snd ℝ H ℝ).isLinear 0 using 1; ext p
  simp only [Set.mem_ofPred_eq, LinearMap.snd_apply, ereal_sub_coe_le_coe_iff,
    EReal.coe_le_coe_iff, le_add_iff_nonneg_left]

end StronglyConvex

/-! ### Strongly convex proximal contraction -/

section ProximalContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal contraction for a `μ`-strongly convex functional (`0 ≤ μ`) on a complete real Hilbert
space: for `0 < τ`, `proximalMap φ τ` is `(1 + τ μ)⁻¹`-Lipschitz. -/
theorem norm_proximalMap_sub_le_of_isStronglyConvex {μ : ℝ} {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ) (hsc : IsStronglyConvex μ φ)
    (hμ : 0 ≤ μ) {τ : ℝ≥0} (hτ : 0 < τ) (x y : H) :
    ‖TauCeti.proximalMap φ τ x - TauCeti.proximalMap φ τ y‖ ≤ (1 + (τ : ℝ) * μ)⁻¹ * ‖x - y‖ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hconv := hsc.convex_epigraph hμ
  set px := TauCeti.proximalMap φ τ x; set py := TauCeti.proximalMap φ τ y
  have hmono := mul_norm_sub_sq_le_inner_of_mem_subdifferential hsc
    (TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x)
    (TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ y)
  rw [show (τ : ℝ)⁻¹ • (x - px) - (τ : ℝ)⁻¹ • (y - py) = (τ : ℝ)⁻¹ • ((x - y) - (px - py))
      by module, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono hτ'.le
  rw [mul_inv_cancel_left₀ hτ'.ne'] at hmul
  have hquad : (1 + (τ : ℝ) * μ) * ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := by
    nlinarith [real_inner_le_norm (x - y) (px - py)]
  rcases eq_or_lt_of_le (norm_nonneg (px - py)) with h0 | hpos
  · rw [← h0]; positivity
  · exact (le_inv_mul_iff₀ (by positivity)).2
      (le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hquad) hpos)

/-- Proximal contraction for a `1`-strongly convex functional on a complete real Hilbert space:
for `0 < τ`, `‖proximalMap φ τ x - proximalMap φ τ y‖ ≤ (1 + τ)⁻¹ * ‖x - y‖`. -/
theorem norm_proximalMap_sub_le_of_isStronglyConvex_one {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ) (hsc : IsStronglyConvex 1 φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x y : H) :
    ‖TauCeti.proximalMap φ τ x - TauCeti.proximalMap φ τ y‖ ≤ (1 + (τ : ℝ))⁻¹ * ‖x - y‖ := by
  simpa using norm_proximalMap_sub_le_of_isStronglyConvex hφ hlsc hsc zero_le_one hτ x y

/-- Bundled `LipschitzWith` statement for `proximalMap φ τ` of a `1`-strongly convex functional. -/
theorem lipschitzWith_proximalMap_of_isStronglyConvex_one {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ) (hsc : IsStronglyConvex 1 φ)
    {τ : ℝ≥0} (hτ : 0 < τ) : LipschitzWith (1 + τ)⁻¹ (TauCeti.proximalMap φ τ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using norm_proximalMap_sub_le_of_isStronglyConvex_one hφ hlsc hsc hτ x y

end ProximalContraction

end Papers.arxiv_2412_10249

end

end
