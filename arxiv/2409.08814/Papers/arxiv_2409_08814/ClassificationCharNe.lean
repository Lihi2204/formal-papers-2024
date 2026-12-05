module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. Eshmirzayev, U. Bekbaev, "A description
   of automorphisms and derivations of all two-dimensional algebras over an arbitrary field",
   arXiv:2409.08814, https://arxiv.org/abs/2409.08814. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_08814/README.md.
-/

public import Papers.arxiv_2409_08814.ClassificationTags

import PaperLib.Algebra.TwoDimAlgebra.ClassificationCharNe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras in Characteristic $\neq 2, 3$ (Theorem 2.5)

This module proves Theorem 2.5 of Sh. Eshmirzayev and U. Bekbaev, *A Description of Automorphisms
and Derivations of All Two-Dimensional Algebras over an Arbitrary Field* (`arXiv:2409.08814`, under
standard Lean axioms) over any field `F` with $\mathrm{Char}(F) \neq 2, 3$, together with the
compiled-source discrepancy witness `erratum1_algA10_four_zero_rat`.

## Main declarations

- `Papers.arxiv_2409_08814.exists_changeBasis_classFormCharNe`: basis reduction of any
  non-trivial `M : StructMatrix F` in characteristic $\neq 2, 3$ to `c.toStructMatrix` for some
  `c : ClassFormCharNe F`.
- `Papers.arxiv_2409_08814.nonempty_algEquiv_algA10_iff` and
  `Papers.arxiv_2409_08814.ClassFormCharNe.nonempty_algEquiv_iff_sameClass`: exact isomorphism
  characterizations across $A_1 \dots A_{12}$ and `ClassFormCharNe.equivalence_sameClass`.
- `Papers.arxiv_2409_08814.exists_algEquiv_and_unique_classFormCharNe`: complete Theorem 2.5
  classification for abstract two-dimensional algebras `A` over `F` ($\mathrm{Char}(F) \neq 2, 3$).
- `Papers.arxiv_2409_08814.erratum1_algA10_four_zero_rat`: witness over `ℚ` showing
  $A_{10}(4) \simeq A_{10}(0)$ while no $a \in \mathbb{Q}$ satisfies the unamended guard with
  $\beta'_1(a) = 0$.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 2,
Theorem 2.5 (lines 99–191).

## Formalization Notes

In Theorem 2.5 ($A_{10}(\beta_1)$, lines 154–163), the nonvanishing guard
$(\beta_1 a^3 - 3a - 1)(\beta_1 a^2 + \beta_1 a + 1)(\beta_1^2 a^3 + 6\beta_1 a^2 + 3\beta_1 a +
\beta_1 - 2) \neq 0$ vanishes at $a = -1/2$ when $\beta_1 = 4$, omitting $A_{10}(4) \simeq
A_{10}(0)$ (`erratum1_algA10_four_zero_rat`) as well as $\beta'_1 = \beta_1$ at $\beta_1 = 0$.
Both are included unconditionally in `nonempty_algEquiv_algA10_iff` and `ClassFormCharNe.SameClass`.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

section ClassificationCharNe

variable {F : Type*} [Field F]
open ClassFormCharNe
local notation "CNe" => ClassFormCharNe
local macro "ring8" : tactic =>
  `(tactic| refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩)
local macro "simp10" : tactic => `(tactic| simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
  algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄])
local macro "simp11" : tactic => `(tactic| simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
  algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄])
local macro "simp12" : tactic => `(tactic| simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
  algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄])

@[local simp] private theorem s1 (a b c d : F) : (a1 a b c d).toStructMatrix = algA1 a b c d := rfl
@[local simp] private theorem s2 (a c b : F) (h : c ≠ 0) :
    (a2 a c b h).toStructMatrix = algA2 a c b := rfl
@[local simp] private theorem s3 (a c b : F) : (a3 a c b).toStructMatrix = algA3 a c b := rfl
@[local simp] private theorem s4 (a b : F) : (a4 a b).toStructMatrix = algA4 a b := rfl
@[local simp] private theorem s5 (a : F) : (a5 a).toStructMatrix = algA5 a := rfl
@[local simp] private theorem s6 (a c : F) (h : c ≠ 0) :
    (a6 a c h).toStructMatrix = algA6 a c := rfl
@[local simp] private theorem s7 (a c : F) : (a7 a c).toStructMatrix = algA7 a c := rfl
@[local simp] private theorem s8 (a : F) : (a8 a).toStructMatrix = algA8 a := rfl
@[local simp] private theorem s9 : (a9 (F := F)).toStructMatrix = algA9 F := rfl
@[local simp] private theorem s10 (a : F) : (a10 a).toStructMatrix = algA10 a := rfl
@[local simp] private theorem s11 (a : F) : (a11 a).toStructMatrix = algA11 a := rfl
@[local simp] private theorem s12 (a : F) : (a12 a).toStructMatrix = algA12 a := rfl

/-! ### 1. Polynomial basis-change criterion and Theorem 2.5 existence -/

private theorem gl2_det_ne_zero (g : GL (Fin 2) F) : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero g
private theorem gl2_eq_gl2Mk (g : GL (Fin 2) F) :
    g = gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl2_det_ne_zero g) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem cinv {x y Δ : F} (hΔ : Δ ≠ 0) (h : x = y * Δ) : x * Δ⁻¹ = y :=
  mul_right_cancel₀ hΔ (by rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]; exact h)
private def IBC (M N : StructMatrix F) (a b c d : F) : Prop :=
  a * N.α₁ + b * N.β₁ = M.α₁ * a * a + M.α₂ * a * c + M.α₃ * c * a + M.α₄ * c * c ∧
  a * N.α₂ + b * N.β₂ = M.α₁ * a * b + M.α₂ * a * d + M.α₃ * c * b + M.α₄ * c * d ∧
  a * N.α₃ + b * N.β₃ = M.α₁ * b * a + M.α₂ * b * c + M.α₃ * d * a + M.α₄ * d * c ∧
  a * N.α₄ + b * N.β₄ = M.α₁ * b * b + M.α₂ * b * d + M.α₃ * d * b + M.α₄ * d * d ∧
  c * N.α₁ + d * N.β₁ = M.β₁ * a * a + M.β₂ * a * c + M.β₃ * c * a + M.β₄ * c * c ∧
  c * N.α₂ + d * N.β₂ = M.β₁ * a * b + M.β₂ * a * d + M.β₃ * c * b + M.β₄ * c * d ∧
  c * N.α₃ + d * N.β₃ = M.β₁ * b * a + M.β₂ * b * c + M.β₃ * d * a + M.β₄ * d * c ∧
  c * N.α₄ + d * N.β₄ = M.β₁ * b * b + M.β₂ * b * d + M.β₃ * d * b + M.β₄ * d * d
private theorem changeBasis_gl2Mk_eq_iff (M N : StructMatrix F) (a b c d : F)
    (hd : a * d - b * c ≠ 0) : M.changeBasis (gl2Mk a b c d hd) = N ↔ IBC M N a b c d := by
  refine ⟨?_, fun ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩ ↦ ?_⟩
  · rintro rfl; have clr {x y : F} (h : x * (a * d - b * c)⁻¹ = y) : x = y * (a * d - b * c) := by
      rw [← h, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    have k1 := clr (M.changeBasis_gl2Mk_α₁ a b c d hd).symm
    have k2 := clr (M.changeBasis_gl2Mk_α₂ a b c d hd).symm
    have k3 := clr (M.changeBasis_gl2Mk_α₃ a b c d hd).symm
    have k4 := clr (M.changeBasis_gl2Mk_α₄ a b c d hd).symm
    have k5 := clr (M.changeBasis_gl2Mk_β₁ a b c d hd).symm
    have k6 := clr (M.changeBasis_gl2Mk_β₂ a b c d hd).symm
    have k7 := clr (M.changeBasis_gl2Mk_β₃ a b c d hd).symm
    have k8 := clr (M.changeBasis_gl2Mk_β₄ a b c d hd).symm
    have mr {x y : F} (h : x * (a * d - b * c) = y * (a * d - b * c)) : x = y :=
      mul_right_cancel₀ hd h
    exact ⟨mr (by linear_combination -(a * k1 + b * k5)),
      mr (by linear_combination -(a * k2 + b * k6)), mr (by linear_combination -(a * k3 + b * k7)),
      mr (by linear_combination -(a * k4 + b * k8)), mr (by linear_combination -(c * k1 + d * k5)),
      mr (by linear_combination -(c * k2 + d * k6)), mr (by linear_combination -(c * k3 + d * k7)),
      mr (by linear_combination -(c * k4 + d * k8))⟩
  · refine StructMatrix.ext
      (by rw [M.changeBasis_gl2Mk_α₁]; exact cinv hd (by linear_combination -d * h00 + b * h10))
      (by rw [M.changeBasis_gl2Mk_α₂]; exact cinv hd (by linear_combination -d * h01 + b * h11))
      (by rw [M.changeBasis_gl2Mk_α₃]; exact cinv hd (by linear_combination -d * h02 + b * h12))
      (by rw [M.changeBasis_gl2Mk_α₄]; exact cinv hd (by linear_combination -d * h03 + b * h13))
      (by rw [M.changeBasis_gl2Mk_β₁]; exact cinv hd (by linear_combination c * h00 - a * h10))
      (by rw [M.changeBasis_gl2Mk_β₂]; exact cinv hd (by linear_combination c * h01 - a * h11))
      (by rw [M.changeBasis_gl2Mk_β₃]; exact cinv hd (by linear_combination c * h02 - a * h12))
      (by rw [M.changeBasis_gl2Mk_β₄]; exact cinv hd (by linear_combination c * h03 - a * h13))
private theorem nonempty_algEquiv_iff_poly (M N : StructMatrix F) :
    Nonempty (M.Alg ≃ₙₐ[F] N.Alg) ↔ ∃ a b c d : F, a * d - b * c ≠ 0 ∧ IBC M N a b c d := by
  rw [StructMatrix.nonempty_algEquiv_iff_exists_changeBasis]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g 0 0, g 0 1, g 1 0, g 1 1, gl2_det_ne_zero g,
      (changeBasis_gl2Mk_eq_iff ..).mp ((gl2_eq_gl2Mk g) ▸ hg)⟩,
    fun ⟨a, b, c, d, hdet, h⟩ ↦ ⟨gl2Mk a b c d hdet, (changeBasis_gl2Mk_eq_iff ..).mpr h⟩⟩
private theorem poly_symm (M N : StructMatrix F) :
    Nonempty (M.Alg ≃ₙₐ[F] N.Alg) ↔ Nonempty (N.Alg ≃ₙₐ[F] M.Alg) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩
private def gl2Lower (c d : F) (hd : d ≠ 0) : GL (Fin 2) F := gl2Mk 1 0 c d (by simpa using hd)
private theorem gl2Lower_eq_iff (M N : StructMatrix F) (c d : F) (hd : d ≠ 0) :
    M.changeBasis (gl2Lower c d hd) = N ↔
      N.α₁ = M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ ∧ N.α₂ = d * (M.α₂ + c * M.α₄) ∧
      N.α₃ = d * (M.α₃ + c * M.α₄) ∧ N.α₄ = d ^ 2 * M.α₄ ∧
      c * N.α₁ + d * N.β₁ = M.β₁ + c * (M.β₂ + M.β₃) + c ^ 2 * M.β₄ ∧
      c * N.α₂ + d * N.β₂ = d * (M.β₂ + c * M.β₄) ∧ c * N.α₃ + d * N.β₃ = d * (M.β₃ + c * M.β₄) ∧
      c * N.α₄ + d * N.β₄ = d ^ 2 * M.β₄ := by
  rw [gl2Lower, changeBasis_gl2Mk_eq_iff, IBC]
  constructor <;> rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ <;>
    exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3,
      by linear_combination e4, by linear_combination e5, by linear_combination e6,
      by linear_combination e7, by linear_combination e8⟩
private theorem exists_class_of_changeBasis {M : StructMatrix F} (g : GL (Fin 2) F)
    (h : ∃ (c : CNe F) (k : GL (Fin 2) F), (M.changeBasis g).changeBasis k = c.toStructMatrix) :
    ∃ (c : CNe F) (k : GL (Fin 2) F), M.changeBasis k = c.toStructMatrix :=
  let ⟨c, k, hk⟩ := h; ⟨c, g * k, by rw [← StructMatrix.changeBasis_mul, hk]⟩
private theorem kill_α₁_of_α₂_ne_zero (h2 : (2 : F) ≠ 0) {M : StructMatrix F}
    (hα₃ : M.α₃ = M.α₂) (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = -M.α₂) (hα₂ : M.α₂ ≠ 0) :
    ∃ b g, M.changeBasis g = ⟨0, 1, 1, 0, b, M.α₁ + M.β₂, M.α₁ + M.β₃, -1⟩ := by
  set c := -M.α₁ * (2 * M.α₂)⁻¹; set d := M.α₂⁻¹; have hd_mul : d * M.α₂ = 1 := inv_mul_cancel₀ hα₂
  have hc : c * (2 * M.α₂) = -M.α₁ := by
    dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero h2 hα₂), mul_one]
  set rhs := M.β₁ + c * (M.β₂ + M.β₃) - c ^ 2 * M.α₂
  refine ⟨M.α₂ * rhs, gl2Lower c d (inv_ne_zero hα₂), (gl2Lower_eq_iff ..).mpr ?_⟩
  rw [hα₃, hα₄, hβ₄]; exact ⟨by linear_combination -hc, by linear_combination -hd_mul,
    by linear_combination -hd_mul, by ring, by dsimp [rhs]; linear_combination rhs * hd_mul,
    by linear_combination d * hc - c * hd_mul, by linear_combination d * hc - c * hd_mul,
    by linear_combination d * hd_mul⟩
private inductive StratumIIShape (L₁ R₁ : F) : StructMatrix F → Prop
  | s48 (b : F) : StratumIIShape L₁ R₁ ⟨0, 1, 1, 0, b, L₁, R₁, -1⟩
  | s26 (x z : F) (hz : z ≠ 0) : StratumIIShape L₁ R₁ ⟨x, 0, 0, z, 1, L₁ - x, R₁ - x, 0⟩
  | s37 (x z : F) : StratumIIShape L₁ R₁ ⟨x, 0, 0, z, 0, L₁ - x, R₁ - x, 0⟩
  | s59 (x : F) (hrel : L₁ + R₁ = 3 * x) : StratumIIShape L₁ R₁ ⟨x, 0, 0, 0, 1, L₁ - x, R₁ - x, 0⟩
private theorem reduce_stratumII (h2 : (2 : F) ≠ 0) {M : StructMatrix F}
    (hα₃ : M.α₃ = M.α₂) (hβ₄ : M.β₄ = -M.α₂) :
    ∃ N g, M.changeBasis g = N ∧ StratumIIShape (M.α₁ + M.β₂) (M.α₁ + M.β₃) N := by
  set L₁ := M.α₁ + M.β₂; set R₁ := M.α₁ + M.β₃; by_cases hα₄ : M.α₄ ≠ 0
  · set c := -M.α₂ * M.α₄⁻¹; set x := M.α₁ + c * M.α₂
    have hc : c * M.α₄ = -M.α₂ := by dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hα₄, mul_one]
    set y := M.β₁ + c * (M.β₂ + M.β₃ - M.α₁) - 2 * c ^ 2 * M.α₂
    set N₀ : StructMatrix F := ⟨x, 0, 0, M.α₄, y, L₁ - x, R₁ - x, 0⟩
    have hg₁ : M.changeBasis (gl2Lower c 1 one_ne_zero) = N₀ := (gl2Lower_eq_iff ..).mpr (by
      dsimp [N₀, x, y, L₁, R₁]; rw [hα₃, hβ₄]
      exact ⟨by linear_combination -c * hc, by linear_combination -hc, by linear_combination -hc,
        by ring, by ring, by ring, by ring, by linear_combination hc⟩)
    by_cases hy : y = 0
    · exact ⟨_, gl2Lower c 1 one_ne_zero, by rw [hg₁]; dsimp [N₀]; rw [hy], .s37 x M.α₄⟩
    · have h4' : y ^ 2 * M.α₄ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy) hα₄
      have hg₂ : N₀.changeBasis (gl2Lower 0 y hy) = ⟨x, 0, 0, y ^ 2 * M.α₄, 1, L₁ - x, R₁ - x, 0⟩ :=
        (gl2Lower_eq_iff ..).mpr (by dsimp [N₀]; ring8)
      exact ⟨_, gl2Lower c 1 one_ne_zero * gl2Lower 0 y hy,
        by rw [← StructMatrix.changeBasis_mul, hg₁, hg₂], .s26 x (y ^ 2 * M.α₄) h4'⟩
  · push Not at hα₄; by_cases hα₂ : M.α₂ ≠ 0
    · obtain ⟨b, g, hg⟩ := kill_α₁_of_α₂_ne_zero h2 hα₃ hα₄ hβ₄ hα₂; exact ⟨_, g, hg, .s48 b⟩
    · push Not at hα₂; have h30 := hα₃.trans hα₂; have h40 : M.β₄ = 0 := by rw [hβ₄, hα₂, neg_zero]
      by_cases hk : L₁ + R₁ - 3 * M.α₁ = 0
      · by_cases hb : M.β₁ = 0
        · refine ⟨⟨M.α₁, 0, 0, 0, 0, L₁ - M.α₁, R₁ - M.α₁, 0⟩, 1, ?_, .s37 M.α₁ 0⟩
          rw [StructMatrix.changeBasis_one]; ext <;> dsimp [L₁, R₁] <;>
            first | exact hα₂ | exact h30 | exact hα₄ | exact hb | exact h40 | ring
        · refine ⟨_, gl2Lower 0 M.β₁ hb, (gl2Lower_eq_iff ..).mpr ?_,
            .s59 M.α₁ (by linear_combination hk)⟩
          rw [hα₂, h30, hα₄, h40]; dsimp [L₁, R₁]; ring8
      · set c := -M.β₁ * (L₁ + R₁ - 3 * M.α₁)⁻¹
        have hc : c * (L₁ + R₁ - 3 * M.α₁) = -M.β₁ := by
          dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hk, mul_one]
        refine ⟨_, gl2Lower c 1 one_ne_zero, (gl2Lower_eq_iff ..).mpr ?_, .s37 M.α₁ 0⟩
        rw [hα₂, h30, hα₄, h40]; dsimp [L₁, R₁] at hc ⊢
        exact ⟨by ring, by ring, by ring, by ring, by linear_combination -hc,
          by ring, by ring, by ring⟩
private theorem exists_gl2_norm_vec {u v : F} (h : ¬ (u = 0 ∧ v = 0)) :
    ∃ g : GL (Fin 2) F, g 0 0 * u + g 1 0 * v = 1 ∧ g 0 1 * u + g 1 1 * v = 0 := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun hv ↦ h ⟨hu, hv⟩
    exact ⟨gl2Mk 0 1 v⁻¹ 0 (by simpa using neg_ne_zero.mpr (inv_ne_zero hv)),
      by simp [inv_mul_cancel₀ hv], by simp [hu]⟩
  · exact ⟨gl2Mk u⁻¹ (-v) 0 u (by simp [inv_mul_cancel₀ hu]),
      by simp [inv_mul_cancel₀ hu], by simp only [gl2Mk_0_1, gl2Mk_1_1]; ring⟩
private theorem zero_traces_rels {P : StructMatrix F}
    (hl2 : P.leftTrace₂ = 0) (hr2 : P.rightTrace₂ = 0) : P.α₃ = P.α₂ ∧ P.β₄ = -P.α₂ := by
  rw [StructMatrix.leftTrace₂_def] at hl2; rw [StructMatrix.rightTrace₂_def] at hr2
  exact ⟨by linear_combination hl2 - hr2, by linear_combination hr2⟩
private theorem stratumIII_to_algA12 {M : StructMatrix F} (hα₁ : M.α₁ ≠ 0) (hα₂ : M.α₂ = 0)
    (hα₃ : M.α₃ = 0) (hβ₁ : M.β₁ = 0) (hβ₂ : M.β₂ = -M.α₁) (hβ₃ : M.β₃ = -M.α₁) (hβ₄ : M.β₄ = 0) :
    ∃ (c : CNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have h1 : M.α₁ * M.α₁⁻¹ = 1 := mul_inv_cancel₀ hα₁
  refine ⟨.a12 (-M.α₁ * M.α₄), gl2Mk 0 (-M.α₁⁻¹) 1 0 (by simp [hα₁]),
    (changeBasis_gl2Mk_eq_iff ..).mpr ?_⟩
  dsimp [IBC]; simp12; rw [hα₂, hα₃, hβ₁, hβ₂, hβ₃, hβ₄]
  exact ⟨by linear_combination M.α₄ * h1, by ring, by ring, by linear_combination -M.α₁⁻¹ * h1,
    by ring, by linear_combination -h1, by linear_combination -h1, by ring⟩
private theorem classify_stratumIII_of_α₄_ne_zero {M : StructMatrix F} (hl1 : M.leftTrace₁ = 0)
    (hl2 : M.leftTrace₂ = 0) (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) (hα₄ : M.α₄ ≠ 0) :
    ∃ (c : CNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  obtain ⟨hα₃, hβ₄⟩ := zero_traces_rels hl2 hr2; set γ := M.α₁ * M.α₄ - M.α₂ ^ 2
  have hβ₂ : M.β₂ = -M.α₁ := by rw [StructMatrix.leftTrace₁_def] at hl1; linear_combination hl1
  have hβ₃ : M.β₃ = -M.α₁ := by rw [StructMatrix.rightTrace₁_def] at hr1; linear_combination hr1
  set δ := M.α₂ * γ + M.β₁ * M.α₄ ^ 2 + 2 * M.α₁ * M.α₂ * M.α₄ - M.α₂ ^ 3
  set N₀ : StructMatrix F := ⟨γ, 0, 0, 1, δ, -γ, -γ, 0⟩
  let g₁ := gl2Mk M.α₄ 0 (-M.α₂) 1 (by simpa using hα₄)
  have hg₁ : M.changeBasis g₁ = N₀ := (changeBasis_gl2Mk_eq_iff ..).mpr (by
    dsimp [IBC, N₀, γ, δ]; rw [hα₃, hβ₂, hβ₃, hβ₄]; ring8)
  apply exists_class_of_changeBasis g₁; rw [hg₁]; by_cases hγ : γ = 0
  · exact ⟨.a11 δ, 1, by rw [StructMatrix.changeBasis_one]; ext <;> simp [N₀, hγ]⟩
  · by_cases hδ : δ = 0
    · exact stratumIII_to_algA12 hγ rfl rfl hδ rfl rfl rfl
    · have hγ1 : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
      have hdetk : (2 * γ⁻¹) * 0 - γ⁻¹ * (δ * γ⁻¹ ^ 2) ≠ 0 := by
        rw [show (2 * γ⁻¹) * 0 - γ⁻¹ * (δ * γ⁻¹ ^ 2) = -(δ * γ⁻¹ ^ 3) by ring]
        exact neg_ne_zero.mpr (mul_ne_zero hδ (pow_ne_zero 3 (inv_ne_zero hγ)))
      refine ⟨.a10 (4 + δ ^ 2 * γ⁻¹ ^ 3), gl2Mk (2 * γ⁻¹) γ⁻¹ (δ * γ⁻¹ ^ 2) 0 hdetk,
        (changeBasis_gl2Mk_eq_iff ..).mpr ?_⟩
      dsimp [IBC, N₀]; simp10
      exact ⟨by linear_combination -4 * γ⁻¹ * hγ1, by linear_combination -2 * γ⁻¹ * hγ1,
        by linear_combination -2 * γ⁻¹ * hγ1, by linear_combination -γ⁻¹ * hγ1,
        by linear_combination 4 * δ * γ⁻¹ ^ 2 * hγ1, by linear_combination δ * γ⁻¹ ^ 2 * hγ1,
        by linear_combination δ * γ⁻¹ ^ 2 * hγ1, by ring⟩
private theorem classify_stratumIII (h2 : (2 : F) ≠ 0) {M : StructMatrix F}
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) :
    ∃ (c : CNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  by_cases hα₄ : M.α₄ ≠ 0
  · exact classify_stratumIII_of_α₄_ne_zero hl1 hl2 hr1 hr2 hα₄
  · push Not at hα₄; by_cases hβ₁ : M.β₁ ≠ 0
    · let g₀ : GL (Fin 2) F := gl2Mk 0 1 1 0 (by simp); apply exists_class_of_changeBasis g₀
      have ht := (StructMatrix.traces_eq_zero_iff_of_changeBasis M g₀).mpr ⟨hl1, hl2, hr1, hr2⟩
      exact classify_stratumIII_of_α₄_ne_zero ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
        (by rw [StructMatrix.changeBasis_gl2Mk_α₄]; simpa using hβ₁)
    · push Not at hβ₁; obtain ⟨hα₃, hβ₄⟩ := zero_traces_rels hl2 hr2
      have hβ₂ : M.β₂ = -M.α₁ := by rw [StructMatrix.leftTrace₁_def] at hl1; linear_combination hl1
      have hβ₃ : M.β₃ = -M.α₁ := by rw [StructMatrix.rightTrace₁_def] at hr1; linear_combination hr1
      by_cases hα₂ : M.α₂ = 0
      · have hα₁ : M.α₁ ≠ 0 := fun h0 ↦ by
          rw [StructMatrix.isNonZeroMul_alg_iff] at hM
          simp [h0, hα₂, hα₃, hα₄, hβ₁, hβ₂, hβ₃, hβ₄] at hM
        exact stratumIII_to_algA12 hα₁ hα₂ (hα₃.trans hα₂) hβ₁ hβ₂ hβ₃ (by rw [hβ₄, hα₂, neg_zero])
      · obtain ⟨β₁', g, hg⟩ := kill_α₁_of_α₂_ne_zero h2 hα₃ hα₄ hβ₄ hα₂
        refine ⟨.a12 β₁', g, hg.trans ?_⟩
        rw [← StructMatrix.leftTrace₁_def, ← StructMatrix.rightTrace₁_def, hl1, hr1]; ext <;> simp

/-- **Theorem 2.5 (existence)**: every non-zero-mul `M : StructMatrix F` in characteristic
$\neq 2, 3$ is `GL (Fin 2) F`-equivalent to `c.toStructMatrix`. -/
theorem exists_changeBasis_classFormCharNe (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (M : StructMatrix F) (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ (c : ClassFormCharNe F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨x, y, z, w, g, hg⟩ := StructMatrix.exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
    exact ⟨.a1 x y z w, g, hg.trans (algA1_eq_mscA1 x y z w).symm⟩
  · push Not at hdet; by_cases hrt : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0
    · by_cases hlt : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0
      · exact classify_stratumIII h2 hM hlt.1 hlt.2 hrt.1 hrt.2
      · obtain ⟨g₀, ng1, ng2⟩ := exists_gl2_norm_vec hlt; apply exists_class_of_changeBasis g₀
        set P := M.changeBasis g₀; have hl1 := (M.leftTrace₁_changeBasis g₀).trans ng1
        have hl2 := (M.leftTrace₂_changeBasis g₀).trans ng2
        have hr1 : P.rightTrace₁ = 0 := by simp [P, StructMatrix.rightTrace₁_changeBasis, hrt]
        have hr2 : P.rightTrace₂ = 0 := by simp [P, StructMatrix.rightTrace₂_changeBasis, hrt]
        let z := zero_traces_rels hl2 hr2; obtain ⟨N, g, hg, hs⟩ := reduce_stratumII h2 z.1 z.2
        rw [← StructMatrix.leftTrace₁_def, ← StructMatrix.rightTrace₁_def, hl1, hr1] at hs
        rcases hs with ⟨β₁'⟩ | ⟨α₁', α₄', hα₄'⟩ | ⟨α₁', α₄'⟩ | ⟨α₁', hr⟩
        · exact ⟨.a8 β₁', g, hg.trans (by ext <;> simp)⟩
        · exact ⟨.a6 α₁' α₄' hα₄', g, hg.trans (by ext <;> simp)⟩
        · exact ⟨.a7 α₁' α₄', g, hg.trans (by ext <;> simp)⟩
        · have h3i : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
          obtain rfl : α₁' = (3 : F)⁻¹ := mul_left_cancel₀ h3 (by rw [h3i]; linear_combination -hr)
          refine ⟨.a9, g, hg.trans ?_⟩
          ext <;> first | (simp; done) | (simp only [s9, algA9_β₂]; linear_combination -h3i)
    · obtain ⟨g₀, ng1, ng2⟩ := exists_gl2_norm_vec hrt; apply exists_class_of_changeBasis g₀
      set P := M.changeBasis g₀; have hr1 := (M.rightTrace₁_changeBasis g₀).trans ng1
      have hr2 := (M.rightTrace₂_changeBasis g₀).trans ng2
      have hp0 : P.traceDet = 0 := not_ne_iff.mp fun hne ↦
        ((StructMatrix.traceDet_ne_zero_congr (M.changeBasisAlgEquiv g₀)).mpr hne) hdet
      have hl2 : P.leftTrace₂ = 0 := by
        rw [StructMatrix.traceDet_def, hr1, hr2] at hp0; linear_combination -hp0
      let z := zero_traces_rels hl2 hr2; obtain ⟨N, g, hg, hs⟩ := reduce_stratumII h2 z.1 z.2
      rw [← StructMatrix.rightTrace₁_def, hr1] at hs
      rcases hs with ⟨β₁'⟩ | ⟨α₁', α₄', hα₄'⟩ | ⟨α₁', α₄'⟩ | ⟨α₁', hrel⟩
      · exact ⟨.a4 β₁' (P.α₁ + P.β₂), g, hg.trans (by ext <;> simp)⟩
      · exact ⟨.a2 α₁' α₄' (P.α₁ + P.β₂ - α₁') hα₄', g, hg.trans (by ext <;> simp)⟩
      · exact ⟨.a3 α₁' α₄' (P.α₁ + P.β₂ - α₁'), g, hg.trans (by ext <;> simp)⟩
      · refine ⟨.a5 α₁', g, hg.trans ?_⟩
        ext <;> first | (simp; done) | (simp only [s5, algA5_β₂]; linear_combination hrel)

/-! ### 2. Within-family and cross-family parameter isomorphism characterizations -/

private def HasUnitTrace (M N : StructMatrix F) : Prop :=
  (M.rightTrace₁ = 1 ∧ M.rightTrace₂ = 0 ∧ N.rightTrace₁ = 1 ∧ N.rightTrace₂ = 0) ∨
  (M.leftTrace₁ = 1 ∧ M.leftTrace₂ = 0 ∧ N.leftTrace₁ = 1 ∧ N.leftTrace₂ = 0)
private theorem HasUnitTrace.symm {M N : StructMatrix F} (h : HasUnitTrace M N) :
    HasUnitTrace N M :=
  h.imp (fun ⟨a, b, c, d⟩ ↦ ⟨c, d, a, b⟩) (fun ⟨a, b, c, d⟩ ↦ ⟨c, d, a, b⟩)
private theorem lower_of_algEquiv {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) : ∃ c d : F, ∃ hd : d ≠ 0, M.changeBasis (gl2Lower c d hd) = N := by
  obtain ⟨g, hg⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  have hrow : g 0 0 = 1 ∧ g 0 1 = 0 := by
    rcases ht with ⟨hM1, hM2, hN1, hN2⟩ | ⟨hM1, hM2, hN1, hN2⟩
    · have h1 := congrArg (·.rightTrace₁) hg; have h2 := congrArg (·.rightTrace₂) hg
      simp only [StructMatrix.rightTrace₁_changeBasis, StructMatrix.rightTrace₂_changeBasis,
        hM1, hM2, hN1, hN2, mul_one, mul_zero, add_zero] at h1 h2; exact ⟨h1, h2⟩
    · have h1 := congrArg (·.leftTrace₁) hg; have h2 := congrArg (·.leftTrace₂) hg
      simp only [StructMatrix.leftTrace₁_changeBasis, StructMatrix.leftTrace₂_changeBasis,
        hM1, hM2, hN1, hN2, mul_one, mul_zero, add_zero] at h1 h2; exact ⟨h1, h2⟩
  have hd : g 1 1 ≠ 0 := by have h := gl2_det_ne_zero g; rw [hrow.1, hrow.2] at h; simpa using h
  have hgeq : g = gl2Lower (g 1 0) (g 1 1) hd := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Lower, hrow.1, hrow.2]
  exact ⟨g 1 0, g 1 1, hd, hgeq ▸ hg⟩

/-- Within-family isomorphism criterion for $A_3(\alpha_1, \alpha_4, \beta_2)$ in Theorem 2.5. -/
theorem nonempty_algEquiv_algA3_iff (α₁ α₄ β₂ α'₁ α'₄ β'₂ : F) :
    Nonempty ((algA3 α₁ α₄ β₂).Alg ≃ₙₐ[F] (algA3 α'₁ α'₄ β'₂).Alg) ↔
      α₁ = α'₁ ∧ β₂ = β'₂ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨rfl, rfl, a, ha, hα₄⟩ ↦ ?_⟩
  · obtain ⟨c, d, hd, hg⟩ := lower_of_algEquiv e (by simp [HasUnitTrace])
    obtain ⟨e1, e2, _, e4, _, e6, _, _⟩ := (gl2Lower_eq_iff ..).mp hg
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₂, algA3_β₄] at e1 e2 e4 e6
    have hc4 : c * α₄ = 0 := (mul_eq_zero.mp (by linear_combination -e2)).resolve_left hd
    exact ⟨by linear_combination -e1 - c * hc4, mul_left_cancel₀ hd (by linear_combination -e6),
      d, hd, e4⟩
  · refine (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mpr
      ⟨gl2Lower 0 a ha, (gl2Lower_eq_iff ..).mpr (by
        simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
        rw [hα₄]; ring8)⟩

/-- Within-family isomorphism criterion for $A_7(\alpha_1, \alpha_4)$ in Theorem 2.5. -/
theorem nonempty_algEquiv_algA7_iff (α₁ α₄ α'₁ α'₄ : F) :
    Nonempty ((algA7 α₁ α₄).Alg ≃ₙₐ[F] (algA7 α'₁ α'₄).Alg) ↔
      α₁ = α'₁ ∧ ∃ a : F, a ≠ 0 ∧ α'₄ = a ^ 2 * α₄ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨rfl, a, ha, hα₄⟩ ↦ ?_⟩
  · obtain ⟨c, d, hd, hg⟩ := lower_of_algEquiv e (by simp [HasUnitTrace])
    obtain ⟨e1, e2, _, e4, _, _, _, _⟩ := (gl2Lower_eq_iff ..).mp hg
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄] at e1 e2 e4
    have hc4 : c * α₄ = 0 := (mul_eq_zero.mp (by linear_combination -e2)).resolve_left hd
    exact ⟨by linear_combination -e1 - c * hc4, d, hd, e4⟩
  · refine (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mpr
      ⟨gl2Lower 0 a ha, (gl2Lower_eq_iff ..).mpr (by
        simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]
        rw [hα₄]; ring8)⟩

/-- Within-family isomorphism criterion for $A_{10}(\beta_1)$ in Theorem 2.5 (Erratum 1). -/
theorem nonempty_algEquiv_algA10_iff (h2 : (2 : F) ≠ 0) (β₁ β'₁ : F) :
    Nonempty ((algA10 β₁).Alg ≃ₙₐ[F] (algA10 β'₁).Alg) ↔
      β'₁ = β₁ ∨ β'₁ = 4 - β₁ ∨
        ∃ a : F, 2 * a + 1 ≠ 0 ∧ β₁ * a ^ 3 - 3 * a - 1 ≠ 0 ∧ β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 ∧
          β₁ ^ 2 * a ^ 3 + 6 * β₁ * a ^ 2 + 3 * β₁ * a + β₁ - 2 ≠ 0 ∧
          β'₁ = (β₁ ^ 2 * a ^ 3 + 6 * β₁ * a ^ 2 + 3 * β₁ * a + β₁ - 2) ^ 2 /
            (β₁ * a ^ 2 + β₁ * a + 1) ^ 3 := by
  rw [nonempty_algEquiv_iff_poly]; dsimp [IBC]; simp10
  have hrc {t s : F} (hs : s * (β₁ * t ^ 2 + β₁ * t + 1) = 1) :
      (β₁ * t ^ 2 - 1) * s - ((β₁ * t ^ 2 - 1) * s) ^ 2 + β₁ * ((2 * t + 1) * s) ^ 2 =
        (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) * s ^ 2 := by
    linear_combination -(β₁ * t ^ 2 - 1) * s * hs
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hdet, e00, e01, _, e03, e10, e11, _, e13⟩; by_cases hc : c = 0
    · left; subst hc; have ha : a ≠ 0 := fun h0 ↦ hdet (by rw [h0]; ring)
      obtain rfl : d = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (show a * (d - 1) = 0 by linear_combination -e01)).resolve_left ha)
      rcases mul_eq_zero.mp (show β₁ * b ^ 2 = 0 by linear_combination -e13) with rfl | hb2
      · linear_combination e10
      · obtain rfl : b = 0 := sq_eq_zero_iff.mp hb2; obtain rfl : a = 1 := by linear_combination e03
        linear_combination e10
    · set t := a * c⁻¹; set f₂ := β₁ * t ^ 2 + β₁ * t + 1
      have ha' : a = t * c := by dsimp [t]; rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
      have h01t : b + (t + 1) * d = t := mul_left_cancel₀ hc
        (by linear_combination -e01 + (1 - d) * ha')
      have h11t : β₁ * t * b - d = 1 := mul_left_cancel₀ hc
        (by linear_combination -e11 - β₁ * b * ha')
      have hbf : b * f₂ = 2 * t + 1 := by dsimp [f₂]; linear_combination h01t + (t + 1) * h11t
      have hdf : d * f₂ = β₁ * t ^ 2 - 1 := by dsimp [f₂]; linear_combination β₁ * t * h01t - h11t
      have hb_β' : b * β'₁ = (2 * t + 1) * c ^ 2 := by linear_combination e00 + 2 * c * ha'
      by_cases ht : 2 * t + 1 = 0
      · right; left; by_cases hb : b = 0
        · subst hb; rw [show d = -1 by linear_combination 2 * h01t - (d - 1) * ht] at e13 e10
          rw [show c = -2 by linear_combination e13] at ha' e10
          rw [mul_left_cancel₀ h2 (by linear_combination 2 * ha' - 2 * ht : 2 * a = 2 * 1)] at e10
          linear_combination -e10
        · have hβ4 : 4 - β₁ = 0 := mul_left_cancel₀ hb (by
            rw [mul_zero]; dsimp [f₂] at hbf
            linear_combination 4 * hbf - (b * β₁ * (2 * t + 1) - 4) * ht)
          rw [ht, zero_mul] at hb_β'
          linear_combination ((mul_eq_zero.mp hb_β').resolve_left hb) - hβ4
      · right; right; have hb : b ≠ 0 := fun h0 ↦ ht (by rw [← hbf, h0, zero_mul])
        have hf₂ : f₂ ≠ 0 := fun h0 ↦ ht (by rw [← hbf, h0, mul_zero]); set s := f₂⁻¹
        have hs : s * f₂ = 1 := inv_mul_cancel₀ hf₂; set f₁ := β₁ * t ^ 3 - 3 * t - 1
        set f₃ := β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2
        have hbs : b = (2 * t + 1) * s := by linear_combination s * hbf - b * hs
        have hds : d = (β₁ * t ^ 2 - 1) * s := by linear_combination s * hdf - d * hs
        have hcs : c = f₃ * s ^ 2 := by
          rw [show c = d - d ^ 2 + β₁ * b ^ 2 by linear_combination e13, hbs, hds]; exact hrc hs
        have hf₃ : f₃ ≠ 0 := fun h0 ↦ hc (by rw [hcs, h0, zero_mul])
        have hdet_eq : a * d - b * c = f₁ * f₃ * s ^ 3 := by rw [ha', hcs, hbs, hds]; ring
        refine ⟨t, ht, fun h0 ↦ hdet (by rw [hdet_eq]; dsimp [f₁]; rw [h0]; ring), hf₂, hf₃, ?_⟩
        rw [div_eq_mul_inv, ← inv_pow]; exact mul_left_cancel₀ hb (by rw [hb_β', hbs, hcs]; ring)
  · rintro (rfl | rfl | ⟨t, ht, hf₁, hf₂, hf₃, rfl⟩)
    · exact ⟨1, 0, 0, 1, by simp, by ring8⟩
    · exact ⟨1, 0, -2, -1, by norm_num, by ring8⟩
    · set s := (β₁ * t ^ 2 + β₁ * t + 1)⁻¹; have hs : s * _ = 1 := inv_mul_cancel₀ hf₂
      set f₃ := β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2
      set b := (2 * t + 1) * s; set d := (β₁ * t ^ 2 - 1) * s; set c := f₃ * s ^ 2; set a := t * c
      have hdet : a * d - b * c ≠ 0 := by
        rw [show a * d - b * c = (β₁ * t ^ 3 - 3 * t - 1) * f₃ * s ^ 3 by dsimp [a, b, c, d]; ring]
        exact mul_ne_zero (mul_ne_zero hf₁ hf₃) (pow_ne_zero 3 (inv_ne_zero hf₂))
      rw [div_eq_mul_inv, ← inv_pow]; refine ⟨a, b, c, d, hdet, ?_⟩; dsimp only [a, b, d]
      exact ⟨by dsimp [c]; ring, by linear_combination -c * t * hs,
        by linear_combination -c * t * hs,
        by dsimp [c, f₃]; linear_combination (2 * t + 1) * s * hs, by dsimp [c]; ring,
        by linear_combination -c * hs, by linear_combination -c * hs,
        by dsimp [c]; linear_combination -(hrc hs)⟩

/-- Within-family isomorphism criterion for $A_{11}(\beta_1)$ in Theorem 2.5. -/
theorem nonempty_algEquiv_algA11_iff (β₁ β'₁ : F) :
    Nonempty ((algA11 β₁).Alg ≃ₙₐ[F] (algA11 β'₁).Alg) ↔
      (∃ b : F, b ≠ 0 ∧ β'₁ = b ^ 3 * β₁) ∨ (∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 3 * β₁ ^ 2) := by
  rw [nonempty_algEquiv_iff_poly]; dsimp [IBC]; simp11; refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hdet, e00, e01, _, e03, e10, _, _, e13⟩
    rcases mul_eq_zero.mp (show c * d = 0 by linear_combination -e01) with rfl | rfl
    · left; have hd : d ≠ 0 := fun h0 ↦ hdet (by rw [h0]; ring)
      exact ⟨d, hd, mul_left_cancel₀ hd
        (by rw [show a = d ^ 2 by linear_combination e03] at e10; linear_combination e10)⟩
    · right; have hb : b ≠ 0 := fun h0 ↦ hdet (by rw [h0]; ring)
      exact ⟨b, hb, mul_left_cancel₀ hb
        (by rw [show c = β₁ * b ^ 2 by linear_combination e13] at e00; linear_combination e00)⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨u ^ 2, 0, 0, u, by simpa using pow_ne_zero 3 hu, by ring8⟩
    · by_cases hβ : β₁ = 0
      · subst hβ; exact ⟨1, 0, 0, 1, by simp, by ring8⟩
      · refine ⟨0, v, β₁ * v ^ 2, 0, ?_, by ring8⟩
        rw [show 0 * 0 - v * (β₁ * v ^ 2) = -(β₁ * v ^ 3) by ring]
        exact neg_ne_zero.mpr (mul_ne_zero hβ (pow_ne_zero 3 hv))

/-- Within-family isomorphism criterion for $A_{12}(\beta_1)$ in Theorem 2.5. -/
theorem nonempty_algEquiv_algA12_iff (h2 : (2 : F) ≠ 0) (β₁ β'₁ : F) :
    Nonempty ((algA12 β₁).Alg ≃ₙₐ[F] (algA12 β'₁).Alg) ↔ ∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 2 * β₁ := by
  rw [nonempty_algEquiv_iff_poly]; dsimp [IBC]; simp12
  refine ⟨?_, fun ⟨u, hu, hβ⟩ ↦ ⟨u, 0, 0, 1, by simpa using hu, by rw [hβ]; ring8⟩⟩
  rintro ⟨a, b, c, d, hdet, e00, e01, _, e03, e10, e11, _, e13⟩; by_cases hb : b = 0
  · subst hb; have ha : a ≠ 0 := fun h0 ↦ hdet (by rw [h0]; ring)
    obtain rfl : d = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (show a * (d - 1) = 0 by linear_combination -e01)).resolve_left ha)
    obtain rfl : c = 0 := (mul_eq_zero.mp (by linear_combination e11 : 2 * c = 0)).resolve_left h2
    exact ⟨a, ha, by linear_combination e10⟩
  · have h2d : 2 * d + 1 = 0 :=
      (mul_eq_zero.mp (show b * (2 * d + 1) = 0 by linear_combination -e03)).resolve_left hb
    have h4β : 4 * β₁ * b ^ 2 - 3 = 0 := by linear_combination -4 * e13 + (2 * d - 3) * h2d
    have hc : c = 2 * β₁ * a * b := by linear_combination 2 * e11 - c * h2d
    have hd' : 2 * (a * d - b * c) = -4 * a := by linear_combination a * h2d - 2 * b * hc - a * h4β
    have h2a : 2 * a ≠ 0 := fun h0 ↦ hdet (mul_left_cancel₀ h2
      (by rw [hd', mul_zero]; linear_combination -2 * h0))
    exact ⟨2 * a, h2a, mul_left_cancel₀ hb (by linear_combination e00 + 2 * a * hc)⟩

/-- Cross-family isomorphism criterion between $A_{10}(\beta_1)$ and $A_{11}(\beta'_1)$. -/
theorem nonempty_algEquiv_algA10_algA11_iff (β₁ β'₁ : F) :
    Nonempty ((algA10 β₁).Alg ≃ₙₐ[F] (algA11 β'₁).Alg) ↔
      ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧ β₁ = β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹ := by
  rw [poly_symm, nonempty_algEquiv_iff_poly]; dsimp [IBC]; simp11; simp10; refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hdet, e00, e01, _, e03, _, e11, _, _⟩
    have ha : a = c * d := by linear_combination e01
    have hd : d ≠ 0 := fun h0 ↦ hdet (by
      rw [h0] at ha e03 ⊢; rw [show a = 0 by linear_combination ha] at e03 ⊢
      rw [show b = 0 by linear_combination -e03]; ring)
    have hc : c ≠ 0 := fun h0 ↦ hdet (by rw [ha, h0]; ring)
    have hbd : β'₁ * b * d = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show c * (β'₁ * b * d - 1) = 0 by linear_combination -e11 - β'₁ * b * ha)).resolve_left hc)
    have hβ' : β'₁ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hbd, h0]; ring)
    have hc_eq : c * (β'₁ * d ^ 2) = β'₁ * d ^ 3 + 1 := by
      linear_combination -β'₁ * d * (ha - e03) + hbd
    have hdet_fac : (a * d - b * c) * (β'₁ * d) = c * (β'₁ * d ^ 3 - 1) := by
      linear_combination β'₁ * d ^ 2 * ha - c * hbd
    have hne1 : β'₁ ^ 2 * d ^ 6 ≠ 1 := fun h1 ↦ by
      have hprod : c * (β'₁ * d ^ 3 - 1) * (β'₁ * d ^ 2) = 0 := by
        linear_combination (β'₁ * d ^ 3 - 1) * hc_eq + sub_eq_zero.mpr h1
      rw [← hdet_fac] at hprod; exact (mul_ne_zero (mul_ne_zero hdet (mul_ne_zero hβ' hd))
        (mul_ne_zero hβ' (pow_ne_zero 2 hd))) hprod
    have hβ'd3 : β'₁ * d ^ 3 ≠ 0 := mul_ne_zero hβ' (pow_ne_zero 3 hd)
    refine ⟨d, hd, hβ', hne1, mul_right_cancel₀ hβ'd3 ?_⟩
    rw [show (β'₁ * d ^ 3 + 2 + (β'₁ * d ^ 3)⁻¹) * (β'₁ * d ^ 3) = (β'₁ * d ^ 3 + 1) ^ 2 by
      linear_combination inv_mul_cancel₀ hβ'd3, ← hc_eq]
    linear_combination β'₁ ^ 2 * d ^ 4 * e00 - β₁ * β'₁ * d ^ 3 * hbd
  · rintro ⟨t, ht, hβ', hne1, rfl⟩; have h1 := mul_ne_zero hβ' ht
    have h2 := mul_ne_zero hβ' (pow_ne_zero 2 ht); have h3 := mul_ne_zero hβ' (pow_ne_zero 3 ht)
    let b := (β'₁ * t)⁻¹; have hb : β'₁ * b * t = 1 := by linear_combination mul_inv_cancel₀ h1
    let c := t + (β'₁ * t ^ 2)⁻¹
    have hc_eq : c * (β'₁ * t ^ 2) = β'₁ * t ^ 3 + 1 := by linear_combination inv_mul_cancel₀ h2
    let q := β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹
    have hq1 : q * (β'₁ * t ^ 3) = (β'₁ * t ^ 3 + 1) ^ 2 := by linear_combination inv_mul_cancel₀ h3
    have hdet : c * t * t - b * c ≠ 0 := fun h0 ↦ hne1 <| sub_eq_zero.mp <| by
      linear_combination -(β'₁ * t ^ 3 - 1) * hc_eq + c * β'₁ * t ^ 2 * hb + β'₁ ^ 2 * t ^ 3 * h0
    refine ⟨c * t, b, c, t, hdet, mul_right_cancel₀ (pow_ne_zero 2 h2) ?_, by ring, by ring,
      mul_right_cancel₀ h1 (by linear_combination hc_eq - hb),
      mul_right_cancel₀ h2 ?_, by linear_combination -c * hb, by linear_combination -c * hb,
      mul_right_cancel₀ h2 (by linear_combination hc_eq - (β'₁ * b * t + 1) * hb)⟩
    · linear_combination (β'₁ * t ^ 3 + 1) ^ 2 * hb + (β'₁ * b * t) * hq1 -
        (c * (β'₁ * t ^ 2) + β'₁ * t ^ 3 + 1) * hc_eq
    · linear_combination hq1 - (c * (β'₁ * t ^ 2) + β'₁ * t ^ 3 + 1) * hc_eq

/-- Cross-family isomorphism criterion between $A_{10}(\beta_1)$ and $A_{12}(\beta'_1)$. -/
theorem nonempty_algEquiv_algA10_algA12_iff (β₁ β'₁ : F) :
    Nonempty ((algA10 β₁).Alg ≃ₙₐ[F] (algA12 β'₁).Alg) ↔
      ∃ t s : F, 2 * t - 1 ≠ 0 ∧ 2 * t + 1 ≠ 0 ∧ s ≠ 0 ∧
        β₁ = 2 * (2 * t + 1) ^ 2 * (1 - t) ∧ s ^ 2 * β'₁ = 1 - t ^ 2 := by
  rw [poly_symm, nonempty_algEquiv_iff_poly]; dsimp [IBC]; simp12; simp10; refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hdet, e00, e01, _, e03, _, _, _, e13⟩
    have ha : a = b * (2 * d + 1) := by linear_combination e03
    have hb : b ≠ 0 := fun h0 ↦ hdet (by rw [ha, h0]; ring)
    have hc : c = (2 * d + 1) * (1 - d) := mul_left_cancel₀ hb
      (by linear_combination -e01 + (1 - d) * ha)
    have hdet' : a * d - b * c = b * (2 * d + 1) * (2 * d - 1) := by rw [ha, hc]; ring
    exact ⟨d, b, fun h0 ↦ hdet (by rw [hdet', h0]; ring), fun h0 ↦ hdet (by rw [hdet', h0]; ring),
      hb, mul_left_cancel₀ hb (by rw [ha, hc] at e00; linear_combination e00),
      by rw [hc] at e13; linear_combination -e13⟩
  · rintro ⟨t, s, ht1, ht2, hs, rfl, hβ'⟩
    refine ⟨s * (2 * t + 1), s, (2 * t + 1) * (1 - t), t, ?_, by ring, by ring, by ring, by ring,
      by linear_combination -(2 * t + 1) ^ 2 * hβ', by linear_combination -(2 * t + 1) * hβ',
      by linear_combination -(2 * t + 1) * hβ', by linear_combination -hβ'⟩
    rw [show s * (2 * t + 1) * t - s * ((2 * t + 1) * (1 - t)) = s * (2 * t + 1) * (2 * t - 1)
      by ring]
    exact mul_ne_zero (mul_ne_zero hs ht2) ht1

/-- Cross-family isomorphism criterion between $A_{11}(\beta_1)$ and $A_{12}(\beta'_1)$. -/
theorem nonempty_algEquiv_algA11_algA12_iff (h2 : (2 : F) ≠ 0) (β₁ β'₁ : F) :
    Nonempty ((algA11 β₁).Alg ≃ₙₐ[F] (algA12 β'₁).Alg) ↔
      ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = t ^ 3 ∧ β'₁ = -(s ^ 2) := by
  rw [nonempty_algEquiv_iff_poly]; dsimp [IBC]; simp11; simp12; refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hdet, e00, e01, _, e03, _, _, _, e13⟩
    have ha : a = c * d := by linear_combination e01
    have hb : b = -(d ^ 2) := by linear_combination -e03
    have hd : d ≠ 0 := fun h0 ↦ hdet (by rw [ha, hb, h0]; ring); have hd1 := inv_mul_cancel₀ hd
    have hc : c ≠ 0 := fun h0 ↦ hdet (by rw [ha, h0]; ring); let q := 1 + d⁻¹ * d
    have hβd3 : β₁ * d ^ 3 = -1 := mul_left_cancel₀ hd (by rw [hb] at e13; linear_combination -e13)
    refine ⟨c * d⁻¹, -d⁻¹, mul_ne_zero hc (inv_ne_zero hd), neg_ne_zero.mpr (inv_ne_zero hd),
      mul_right_cancel₀ (pow_ne_zero 3 hd) (by linear_combination hβd3 + (q + (d⁻¹ * d) ^ 2) * hd1),
      mul_left_cancel₀ (pow_ne_zero 2 hd)
        (by rw [hb] at e00; linear_combination -e00 + c ^ 2 * q * hd1)⟩
  · rintro ⟨s, t, hs, ht, rfl, rfl⟩; have ht1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    let p := 1 + t * t⁻¹ + (t * t⁻¹) ^ 2
    refine ⟨s * t⁻¹ ^ 2, -(t⁻¹ ^ 2), -s * t⁻¹, -t⁻¹, ?_, by ring, by ring, by ring, by ring,
      by linear_combination -s ^ 2 * t⁻¹ * p * ht1, by linear_combination s * t⁻¹ * p * ht1,
      by linear_combination s * t⁻¹ * p * ht1, by linear_combination -t⁻¹ * p * ht1⟩
    rw [show s * t⁻¹ ^ 2 * (-t⁻¹) - -(t⁻¹ ^ 2) * (-s * t⁻¹) = -(2 * s * t⁻¹ ^ 3) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 hs) (pow_ne_zero 3 (inv_ne_zero ht)))

/-! ### 3. Stratum separation and `ClassFormCharNe.nonempty_algEquiv_iff_sameClass` -/

private theorem gl2_lin_eq_zero {g : GL (Fin 2) F} {u v : F}
    (h1 : g 0 0 * u + g 1 0 * v = 0) (h2 : g 0 1 * u + g 1 1 * v = 0) : u = 0 ∧ v = 0 :=
  ⟨mul_left_cancel₀ (gl2_det_ne_zero g) (by linear_combination g 1 1 * h1 - g 1 0 * h2),
   mul_left_cancel₀ (gl2_det_ne_zero g) (by linear_combination -g 0 1 * h1 + g 0 0 * h2)⟩
private theorem leftTrace_zero_of {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (h : N.leftTrace₁ = 0 ∧ N.leftTrace₂ = 0) : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 := by
  obtain ⟨g, rfl⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  exact gl2_lin_eq_zero ((M.leftTrace₁_changeBasis g).symm.trans h.1)
    ((M.leftTrace₂_changeBasis g).symm.trans h.2)
private theorem rightTrace_zero_of {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (h : N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0 := by
  obtain ⟨g, rfl⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  exact gl2_lin_eq_zero ((M.rightTrace₁_changeBasis g).symm.trans h.1)
    ((M.rightTrace₂_changeBasis g).symm.trans h.2)
private theorem algA1_eq_of_algEquiv {a b c d a' b' c' d' : F}
    (e : (algA1 a b c d).Alg ≃ₙₐ[F] (algA1 a' b' c' d').Alg) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨g, hg⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mp ⟨e⟩
  have hP := congrArg traceMatrix hg
  rw [traceMatrix_changeBasis, traceMatrix_algA1, traceMatrix_algA1, Matrix.one_mul] at hP
  have hg1 : g = 1 := Units.ext hP; rw [hg1, StructMatrix.changeBasis_one] at hg
  exact ⟨by simpa using congrArg (·.α₁) hg, by simpa using congrArg (·.α₂) hg,
    by simpa using congrArg (·.α₄) hg, by simpa using congrArg (·.β₁) hg⟩
private theorem eq_of_gl2Lower_zero_one {M N : StructMatrix F} {c d : F} {hd : d ≠ 0}
    (hg : M.changeBasis (gl2Lower c d hd) = N) (hc : c = 0) (hd1 : d = 1) : M = N := by
  rwa [show gl2Lower c d hd = 1 by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [gl2Lower, hc, hd1], StructMatrix.changeBasis_one] at hg
private theorem lower_eq_a2_a6 {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N) (hM4 : M.α₄ ≠ 0)
    (h : M.α₂ = 0 ∧ N.α₂ = 0 ∧ M.β₁ = 1 ∧ N.β₁ = 1) : M = N := by
  obtain ⟨c, d, hd, hg⟩ := lower_of_algEquiv e ht
  obtain ⟨_, e2, _, _, e5, _, _, _⟩ := (gl2Lower_eq_iff ..).mp hg; rw [h.1, h.2.1, zero_add] at e2
  have hc : c = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp e2.symm).resolve_left hd)).resolve_right hM4
  rw [hc, h.2.2.1, h.2.2.2] at e5; exact eq_of_gl2Lower_zero_one hg hc (by linear_combination e5)
private theorem lower_eq_a4_a8 (h2 : (2 : F) ≠ 0) {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (ht : HasUnitTrace M N)
    (h : M.α₄ = 0 ∧ M.α₂ = 1 ∧ M.α₃ = 1 ∧ N.α₂ = 1 ∧ M.α₁ = 0 ∧ N.α₁ = 0) : M = N := by
  obtain ⟨c, d, hd, hg⟩ := lower_of_algEquiv e ht
  obtain ⟨e1, e2, _, _, _, _, _, _⟩ := (gl2Lower_eq_iff ..).mp hg
  rw [h.1, h.2.1, h.2.2.2.1] at e2; rw [h.2.2.2.2.1, h.2.1, h.2.2.1, h.1, h.2.2.2.2.2] at e1
  exact eq_of_gl2Lower_zero_one hg
    ((mul_eq_zero.mp (show 2 * c = 0 by linear_combination -e1)).resolve_left h2)
    (by linear_combination -e2)
private theorem lower_eq_a5 {x y : F} (e : (algA5 x).Alg ≃ₙₐ[F] (algA5 y).Alg) : x = y := by
  obtain ⟨c, d, hd, hg⟩ := lower_of_algEquiv e (by simp [HasUnitTrace])
  obtain ⟨e1, _, _, _, _, _, _, _⟩ := (gl2Lower_eq_iff ..).mp hg
  simp only [algA5_α₁, algA5_α₂, algA5_α₃, algA5_α₄] at e1; linear_combination -e1
private def SubKindProp (M : StructMatrix F) : Fin 4 → Prop
  | 0 => M.α₄ = 0 ∧ M.α₂ ≠ 0 | 1 => M.α₂ = 0 ∧ M.α₄ ≠ 0 ∧ M.β₁ ≠ 0
  | 2 => M.α₂ = 0 ∧ M.α₄ = 0 ∧ M.β₂ + M.β₃ - M.α₁ = 0 ∧ M.β₁ ≠ 0 | 3 => M.α₂ = 0 ∧ M.β₁ = 0
private theorem subKind_lt {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) (ht : HasUnitTrace M N)
    (hM : M.α₃ = M.α₂ ∧ M.β₄ = -M.α₂) {k₁ k₂ : Fin 4}
    (hk₁ : SubKindProp M k₁) (hk₂ : SubKindProp N k₂) (hlt : k₁ < k₂) : False := by
  obtain ⟨c, d, hd, hg⟩ := lower_of_algEquiv e ht
  obtain ⟨e1, e2, _, e4, e5, _, _, _⟩ := (gl2Lower_eq_iff ..).mp hg
  fin_cases k₁ <;> fin_cases k₂ <;> try exact absurd hlt (by decide)
  all_goals dsimp [SubKindProp] at hk₁ hk₂
  all_goals try (rw [hk₁.1, hk₂.1] at e2; exact mul_ne_zero hd (by simpa using hk₁.2) e2.symm)
  · rw [hk₂.2.1] at e4; exact mul_ne_zero (pow_ne_zero 2 hd) hk₁.2.1 e4.symm
  · rw [hk₁.1, hk₂.1, zero_add] at e2
    have hc : c = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp e2.symm).resolve_left hd)).resolve_right hk₁.2.1
    rw [hc, hk₂.2] at e5; exact hk₁.2.2 (by linear_combination -e5)
  · have hn1 : N.α₁ = M.α₁ := by rw [e1, hM.1, hk₁.1, hk₁.2.1]; ring
    rw [hn1, hk₂.2, hM.2, hk₁.1] at e5; exact hk₁.2.2.2 (by linear_combination -c * hk₁.2.2.1 - e5)
private def tagGroup : CNe F → Fin 10
  | .a1 .. => 0 | .a2 .. => 1 | .a3 .. => 2 | .a4 .. => 3 | .a5 .. => 4
  | .a6 .. => 5 | .a7 .. => 6 | .a8 .. => 7 | .a9 => 8
  | .a10 .. => 9 | .a11 .. => 9 | .a12 .. => 9
private def S2aProp (M : StructMatrix F) (k : Fin 4) : Prop :=
  ¬ M.traceDet ≠ 0 ∧ M.rightTrace₁ = 1 ∧ M.rightTrace₂ = 0 ∧
    (M.α₃ = M.α₂ ∧ M.β₄ = -M.α₂) ∧ SubKindProp M k
private def S2bProp (M : StructMatrix F) (k : Fin 4) : Prop :=
  ¬ M.traceDet ≠ 0 ∧ (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) ∧
    M.leftTrace₁ = 1 ∧ M.leftTrace₂ = 0 ∧ (M.α₃ = M.α₂ ∧ M.β₄ = -M.α₂) ∧ SubKindProp M k
private def TagGroupProp (M : StructMatrix F) : Fin 10 → Prop
  | 0 => M.traceDet ≠ 0
  | 1 => S2aProp M 1 | 2 => S2aProp M 3 | 3 => S2aProp M 0 | 4 => S2aProp M 2
  | 5 => S2bProp M 1 | 6 => S2bProp M 3 | 7 => S2bProp M 0 | 8 => S2bProp M 2
  | 9 => ¬ M.traceDet ≠ 0 ∧ (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) ∧
      (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0)
private theorem tagGroupProp_of_tag (h3 : (3 : F) ≠ 0) (c : CNe F) :
    TagGroupProp c.toStructMatrix (tagGroup c) := by
  cases c with
  | a5 x => dsimp [tagGroup, TagGroupProp, S2aProp, SubKindProp]
            exact ⟨by simp, by simp, by simp, ⟨by simp, by simp⟩, by simp, by simp,
              by simp only [algA5_α₁, algA5_β₂, algA5_β₃]; ring, by simp⟩
  | a9 => dsimp [tagGroup, TagGroupProp, S2bProp, SubKindProp]
          exact ⟨by simp, ⟨by simp, by simp⟩, by simp [algA9_leftTrace₁ h3], by simp,
            ⟨by simp, by simp⟩, by simp, by simp,
            by simp only [algA9_α₁, algA9_β₂, algA9_β₃]; ring, by simp⟩
  | _ => simp [*, tagGroup, TagGroupProp, S2aProp, S2bProp, SubKindProp]
private theorem tagGroup_lt {M N : StructMatrix F} {g₁ g₂ : Fin 10} (e : M.Alg ≃ₙₐ[F] N.Alg)
    (p1 : TagGroupProp M g₁) (p2 : TagGroupProp N g₂) (hlt : g₁ < g₂) : False := by
  have hdet := StructMatrix.traceDet_ne_zero_congr e
  have hsub {k₁ k₂ : Fin 4} (ht : HasUnitTrace M N)
      (hM : M.α₃ = M.α₂ ∧ M.β₄ = -M.α₂) (hN : N.α₃ = N.α₂ ∧ N.β₄ = -N.α₂)
      (hk₁ : SubKindProp M k₁) (hk₂ : SubKindProp N k₂) : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · exact False.elim (subKind_lt e ht hM hk₁ hk₂ h)
    · rfl
    · exact False.elim (subKind_lt e.symm ht.symm hN hk₂ hk₁ h)
  fin_cases g₁ <;> fin_cases g₂ <;> try exact absurd hlt (by decide)
  all_goals dsimp only [TagGroupProp, S2aProp, S2bProp] at p1 p2
  all_goals first
    | exact p2.1 (hdet.mp p1)
    | (have h := (rightTrace_zero_of e p2.2.1).1; rw [p1.2.1] at h; exact absurd h one_ne_zero)
    | (have h := (leftTrace_zero_of e p2.2.2).1; rw [p1.2.2.1] at h; exact absurd h one_ne_zero)
    | (exact absurd (hsub (Or.inl ⟨p1.2.1, p1.2.2.1, p2.2.1, p2.2.2.1⟩)
         p1.2.2.2.1 p2.2.2.2.1 p1.2.2.2.2 p2.2.2.2.2) (by decide))
    | (exact absurd (hsub (Or.inr ⟨p1.2.2.1, p1.2.2.2.1, p2.2.2.1, p2.2.2.2.1⟩)
         p1.2.2.2.2.1 p2.2.2.2.2.1 p1.2.2.2.2.2 p2.2.2.2.2.2) (by decide))

/-- **Theorem 2.5 (uniqueness and parameter isomorphisms)**: two canonical Theorem 2.5 tags yield
isomorphic algebras over `F` ($\mathrm{Char}(F) \neq 2, 3$) iff `ClassFormCharNe.SameClass`. -/
theorem ClassFormCharNe.nonempty_algEquiv_iff_sameClass (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c₁ c₂ : ClassFormCharNe F) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂ := by
  have sym {A B : StructMatrix F} := (poly_symm A B).mp
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hsc ↦ ?_⟩
  · have htg : tagGroup c₁ = tagGroup c₂ := by
      rcases lt_trichotomy (tagGroup c₁) (tagGroup c₂) with h | h | h
      · exact False.elim (tagGroup_lt e (tagGroupProp_of_tag h3 c₁) (tagGroupProp_of_tag h3 c₂) h)
      · exact h
      · exact False.elim
          (tagGroup_lt e.symm (tagGroupProp_of_tag h3 c₂) (tagGroupProp_of_tag h3 c₁) h)
    rcases c₁ with ⟨⟩ | ⟨_, _, _, h4⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨_, _, h4⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      rcases c₂ with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      dsimp only [tagGroup] at htg
    all_goals try exact absurd htg (by decide)
    · exact algA1_eq_of_algEquiv e
    · have h := lower_eq_a2_a6 e (by simp [HasUnitTrace]) (by simpa using h4) (by simp)
      exact ⟨by simpa using congrArg (·.α₁) h, by simpa using congrArg (·.α₄) h,
        by simpa using congrArg (·.β₂) h⟩
    · exact (nonempty_algEquiv_algA3_iff ..).mp ⟨e⟩
    · have h := lower_eq_a4_a8 h2 e (by simp [HasUnitTrace]) (by simp)
      exact ⟨by simpa using congrArg (·.β₁) h, by simpa using congrArg (·.β₂) h⟩
    · exact lower_eq_a5 e
    · have h := lower_eq_a2_a6 e (by simp [HasUnitTrace]) (by simpa using h4) (by simp)
      exact ⟨by simpa using congrArg (·.α₁) h, by simpa using congrArg (·.α₄) h⟩
    · exact (nonempty_algEquiv_algA7_iff ..).mp ⟨e⟩
    · have h := lower_eq_a4_a8 h2 e (by simp [HasUnitTrace]) (by simp)
      change _ = _; simpa using congrArg (·.β₁) h
    · trivial
    · exact (nonempty_algEquiv_algA10_iff h2 ..).mp ⟨e⟩
    · exact (nonempty_algEquiv_algA10_algA11_iff ..).mp ⟨e⟩
    · exact (nonempty_algEquiv_algA10_algA12_iff ..).mp ⟨e⟩
    · exact (nonempty_algEquiv_algA10_algA11_iff ..).mp ⟨e.symm⟩
    · exact (nonempty_algEquiv_algA11_iff ..).mp ⟨e⟩
    · exact (nonempty_algEquiv_algA11_algA12_iff h2 ..).mp ⟨e⟩
    · exact (nonempty_algEquiv_algA10_algA12_iff ..).mp ⟨e.symm⟩
    · exact (nonempty_algEquiv_algA11_algA12_iff h2 ..).mp ⟨e.symm⟩
    · exact (nonempty_algEquiv_algA12_iff h2 ..).mp ⟨e⟩
  · match c₁, c₂, hsc with
    | .a1 .., .a1 .., ⟨rfl, rfl, rfl, rfl⟩ | .a2 .., .a2 .., ⟨rfl, rfl, rfl⟩
    | .a4 .., .a4 .., ⟨rfl, rfl⟩ | .a5 .., .a5 .., rfl | .a6 .., .a6 .., ⟨rfl, rfl⟩
    | .a8 .., .a8 .., rfl | .a9, .a9, _ => exact ⟨NonUnitalAlgEquiv.refl F _⟩
    | .a3 .., .a3 .., h => exact (nonempty_algEquiv_algA3_iff ..).mpr h
    | .a7 .., .a7 .., h => exact (nonempty_algEquiv_algA7_iff ..).mpr h
    | .a10 .., .a10 .., h => exact (nonempty_algEquiv_algA10_iff h2 ..).mpr h
    | .a11 .., .a11 .., h => exact (nonempty_algEquiv_algA11_iff ..).mpr h
    | .a12 .., .a12 .., h => exact (nonempty_algEquiv_algA12_iff h2 ..).mpr h
    | .a10 .., .a11 .., h => exact (nonempty_algEquiv_algA10_algA11_iff ..).mpr h
    | .a11 .., .a10 .., h => exact sym ((nonempty_algEquiv_algA10_algA11_iff ..).mpr h)
    | .a10 .., .a12 .., h => exact (nonempty_algEquiv_algA10_algA12_iff ..).mpr h
    | .a12 .., .a10 .., h => exact sym ((nonempty_algEquiv_algA10_algA12_iff ..).mpr h)
    | .a11 .., .a12 .., h => exact (nonempty_algEquiv_algA11_algA12_iff h2 ..).mpr h
    | .a12 .., .a11 .., h => exact sym ((nonempty_algEquiv_algA11_algA12_iff h2 ..).mpr h)

/-- `ClassFormCharNe.SameClass` is an equivalence relation in characteristic $\neq 2, 3$. -/
theorem ClassFormCharNe.instEquivalenceSameClass (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Equivalence (ClassFormCharNe.SameClass (F := F)) :=
  have iff := ClassFormCharNe.nonempty_algEquiv_iff_sameClass h2 h3
  ⟨fun c ↦ (iff c c).mp ⟨.refl F _⟩,
   fun h ↦ let ⟨e⟩ := (iff _ _).mpr h; (iff _ _).mp ⟨e.symm⟩,
   fun h₁ h₂ ↦ let ⟨e₁⟩ := (iff _ _).mpr h₁; let ⟨e₂⟩ := (iff _ _).mpr h₂
     (iff _ _).mp ⟨e₁.trans e₂⟩⟩

end ClassificationCharNe

/-! ### 4. Abstract two-dimensional classification (Theorem 2.5) and Erratum 1 counterexample -/

/-- **Theorem 2.5**: over any field `F` with $\mathrm{Char}(F) \neq 2, 3$, every two-dimensional
non-associative algebra `A` with non-zero multiplication is isomorphic to `c.toStructMatrix.Alg`
for a canonical tag `c : ClassFormCharNe F`, uniquely up to `ClassFormCharNe.SameClass`. -/
theorem exists_algEquiv_and_unique_classFormCharNe {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : ClassFormCharNe F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) ∧
      ∀ c' : ClassFormCharNe F, Nonempty (A ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c' := by
  obtain ⟨M, ⟨eM⟩⟩ := exists_algEquiv_structMatrix hdim
  obtain ⟨c, g, hg⟩ := exists_changeBasis_classFormCharNe h2 h3 M
    ((NonAssocAlgebra.isNonZeroMul_congr eM).mp hA)
  obtain ⟨ec⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis M c.toStructMatrix).mpr
    ⟨g, hg⟩
  let e := eM.trans ec; refine ⟨c, ⟨e⟩, fun c' ↦ ⟨fun ⟨e'⟩ ↦
      (ClassFormCharNe.nonempty_algEquiv_iff_sameClass h2 h3 c c').mp ⟨e.symm.trans e'⟩,
    fun hsc ↦ let ⟨ec'⟩ := (ClassFormCharNe.nonempty_algEquiv_iff_sameClass h2 h3 c c').mpr hsc
      ⟨e.trans ec'⟩⟩⟩

/-- **Erratum 1 counterexample**: over $\mathbb{Q}$, $A_{10}(4) \simeq A_{10}(0)$ (via
`gl2Mk 1 0 (-2) (-1)`), yet no $a \in \mathbb{Q}$ satisfies the literal guard of Theorem 2.5 in
`arXiv:2409.08814` (lines 162–163) with $\beta'_1(a) = 0$. -/
theorem erratum1_algA10_four_zero_rat :
    Nonempty ((algA10 (4 : ℚ)).Alg ≃ₙₐ[ℚ] (algA10 (0 : ℚ)).Alg) ∧
    ¬ ∃ a : ℚ, ((4 : ℚ) * a ^ 3 - 3 * a - 1) * (4 * a ^ 2 + 4 * a + 1) *
        (16 * a ^ 3 + 24 * a ^ 2 + 12 * a + 2) ≠ 0 ∧
      (0 : ℚ) = if a = -1 / 2 then 4 - 4
        else (16 * a ^ 3 + 24 * a ^ 2 + 12 * a + 2) ^ 2 / (4 * a ^ 2 + 4 * a + 1) ^ 3 := by
  refine ⟨(nonempty_algEquiv_algA10_iff (by norm_num) 4 0).mpr (Or.inr (Or.inl (by norm_num))), ?_⟩
  rintro ⟨a, hnz, heq⟩; by_cases ha : a = -1 / 2
  · subst ha; norm_num at hnz
  · simp only [ha, ↓reduceIte] at heq
    have hf2 : (4 : ℚ) * a ^ 2 + 4 * a + 1 ≠ 0 := fun h ↦ hnz (by rw [h]; ring)
    have hf3 : (16 : ℚ) * a ^ 3 + 24 * a ^ 2 + 12 * a + 2 ≠ 0 := fun h ↦ hnz (by rw [h]; ring)
    exact div_ne_zero (pow_ne_zero 2 hf3) (pow_ne_zero 3 hf2) heq.symm

end Papers.arxiv_2409_08814
