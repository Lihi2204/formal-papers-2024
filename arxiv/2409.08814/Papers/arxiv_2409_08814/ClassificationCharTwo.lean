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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2409_08814.ClassificationTags

import PaperLib.Algebra.Polynomial.QuadCubicClosed
import PaperLib.Algebra.TwoDimAlgebra.ClassificationCharNe
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras in Characteristic `2` (Theorem 2.6)

This module proves Theorem 2.6 of Sh. Eshmirzayev and U. Bekbaev, *A Description of Automorphisms
and Derivations of All Two-Dimensional Algebras over an Arbitrary Field* (`arXiv:2409.08814`, under
standard Lean axioms) over any field `F` with `(2 : F) = 0`: existence of `ClassFormCharTwo F`
canonical forms, exact `SameClass` isomorphism characterization across $A_{1,2} \dots A_{11,2}$,
and the compiled-source discrepancy witness `erratum2_algA8_one_algA10_zero`.

## Main declarations

- `Papers.arxiv_2409_08814.exists_changeBasis_classFormCharTwo`: basis reduction of any
  non-trivial `M : StructMatrix F` in characteristic `2` to `c.toStructMatrix`.
- `Papers.arxiv_2409_08814.ClassFormCharTwo.nonempty_algEquiv_iff_sameClass` and
  `Papers.arxiv_2409_08814.ClassFormCharTwo.nonempty_algEquiv_algA8Char2_algA10Char2_iff`: exact
  isomorphism characterizations and `ClassFormCharTwo.equivalence_sameClass`.
- `Papers.arxiv_2409_08814.exists_algEquiv_classFormCharTwo` and
  `Papers.arxiv_2409_08814.exists_algEquiv_and_unique_classFormCharTwo`: complete Theorem 2.6
  classification for abstract two-dimensional algebras `A` over `F` (`(2 : F) = 0`).
- `Papers.arxiv_2409_08814.erratum2_algA8_one_algA10_zero`: witness over
  `AlgebraicClosure (ZMod 2)` showing $A_{8,2}(1) \simeq A_{10,2}(0)$ while no $s \neq 0, 1$
  satisfies the unshifted equation $0 = (1 + s) / s$.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 2,
Theorem 2.6 (lines 193–305).

## Formalization Notes

In Theorem 2.6 (line 293), the cross-family criterion between $A_{8,2}(\beta_1)$ and
$A_{10,2}(\beta'_1)$ omits the Artin–Schreier shift $+ a + a^2$ from $A_{10,2}(\beta'_1) \simeq
A_{10,2}(\beta'_1 + a + a^2)$ (line 290); witnessed by `erratum2_algA8_one_algA10_zero` and
repaired in `ClassFormCharTwo.SameClass` and
`ClassFormCharTwo.nonempty_algEquiv_algA8Char2_algA10Char2_iff`. Line 227 also has a minor
typographical $\mathbb{F}^2$ for $\mathbb{F}^3$ in $\mathbf{c} = (\alpha_1, \beta_1, \beta_2)$.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra
open scoped CharTwo

local macro "ring2" : tactic =>
  `(tactic| first | ring1 | (apply sub_eq_zero.mp; (conv_lhs => ring_nf); simp))
local macro "lc2" ppSpace colGt e:term : tactic =>
  `(tactic| linear_combination (norm := ring2) ($e))
local macro "fs2" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring2))
local macro "rings6" : tactic => `(tactic| refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring2)
local macro "toSM" ppSpace colGt t:term : tactic => `(tactic| (change $t = _; ext <;> simp))

/-! ### 1. Characteristic-`2` arithmetic and polynomial basis-change helpers -/

section Helpers
open ClassFormCharTwo
variable {F : Type*} [Field F]

private theorem charTwo (h2 : (2 : F) = 0) : CharP F 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
private theorem char2_eq (h2 : (2 : F) = 0) {x y : F} (h : x + y = 0) : x = y := by
  linear_combination h - y * h2
private theorem char2_sq_eq_one_iff (h2 : (2 : F) = 0) {x : F} : x ^ 2 = 1 ↔ x = 1 := by
  have := charTwo h2; exact ⟨fun h ↦ char2_eq h2 (eq_zero_of_pow_eq_zero
    (by lc2 h : (x + 1) ^ 2 = 0)), fun h ↦ by rw [h, one_pow]⟩
private theorem exists_inv_eq {x : F} (hx : x ≠ 0) : ∃ v : F, x * v = 1 ∧ v ≠ 0 :=
  ⟨x⁻¹, mul_inv_cancel₀ hx, inv_ne_zero hx⟩
private theorem mul_inv_eq_iff {x y Δ : F} (hΔ : Δ ≠ 0) : x * Δ⁻¹ = y ↔ x = y * Δ :=
  ⟨fun h ↦ by rw [← h, mul_assoc, inv_mul_cancel₀ hΔ, mul_one],
   fun h ↦ by rw [h, mul_assoc, mul_inv_cancel₀ hΔ, mul_one]⟩
omit [Field F] in
private theorem ext_pairs {M N : StructMatrix F} : M = N ↔
    (M.α₁ = N.α₁ ∧ M.β₁ = N.β₁) ∧ (M.α₂ = N.α₂ ∧ M.β₂ = N.β₂) ∧
    (M.α₃ = N.α₃ ∧ M.β₃ = N.β₃) ∧ (M.α₄ = N.α₄ ∧ M.β₄ = N.β₄) :=
  StructMatrix.ext_iff.trans ⟨fun ⟨a, b, c, d, e, f, g, h⟩ ↦ ⟨⟨a, e⟩, ⟨b, f⟩, ⟨c, g⟩, ⟨d, h⟩⟩,
    fun ⟨⟨a, e⟩, ⟨b, f⟩, ⟨c, g⟩, ⟨d, h⟩⟩ ↦ ⟨a, b, c, d, e, f, g, h⟩⟩
private theorem cramer {a b c d x y r₁ r₂ : F} (h : a * d - b * c ≠ 0) :
    (d * r₁ - b * r₂) * (a * d - b * c)⁻¹ = x ∧ (-c * r₁ + a * r₂) * (a * d - b * c)⁻¹ = y ↔
      a * x + b * y = r₁ ∧ c * x + d * y = r₂ := by
  simp only [mul_inv_eq_iff h]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_right_cancel₀ h (by linear_combination -(a * h1 + b * h2)),
    mul_right_cancel₀ h (by linear_combination -(c * h1 + d * h2))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -d * h1 + b * h2, by linear_combination c * h1 - a * h2⟩⟩
private theorem exists_gl2Mk_of_algEquiv {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    ∃ (a b c d : F) (hdet : a * d - b * c ≠ 0), M.changeBasis (gl2Mk a b c d hdet) = N := by
  obtain ⟨g, hg⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  exact ⟨g 0 0, g 0 1, g 1 0, g 1 1, by simpa [Matrix.det_fin_two] using g.det_ne_zero,
    by rwa [Units.ext ((gl2Mk_val ..).trans (eq_mat2Mk g.val).symm)]⟩
private def IsLowerForm (M : StructMatrix F) : Prop := M.α₃ = M.α₂ ∧ M.β₄ = M.α₂
private theorem lower_changeBasis_iff (h2 : (2 : F) = 0) {M N : StructMatrix F}
    (hM : IsLowerForm M) (hN : IsLowerForm N) (c d : F) (hd : (1 : F) * d - 0 * c ≠ 0) :
    M.changeBasis (gl2Mk 1 0 c d hd) = N ↔
      N.α₁ = M.α₁ + M.α₄ * c ^ 2 ∧ N.α₂ = (M.α₂ + M.α₄ * c) * d ∧ N.α₄ = M.α₄ * d ^ 2 ∧
      c * N.α₁ + d * N.β₁ = M.β₁ + (M.β₂ + M.β₃) * c + M.α₂ * c ^ 2 ∧
      c * N.α₂ + d * N.β₂ = (M.β₂ + M.α₂ * c) * d ∧
      c * N.α₂ + d * N.β₃ = (M.β₃ + M.α₂ * c) * d := by
  have := charTwo h2; simp only [ext_pairs, M.changeBasis_gl2Mk_α₁, M.changeBasis_gl2Mk_α₂,
    M.changeBasis_gl2Mk_α₃, M.changeBasis_gl2Mk_α₄, M.changeBasis_gl2Mk_β₁, M.changeBasis_gl2Mk_β₂,
    M.changeBasis_gl2Mk_β₃, M.changeBasis_gl2Mk_β₄, cramer hd, hM.1, hM.2, hN.1, hN.2]
  exact ⟨fun ⟨⟨e0, e4⟩, ⟨e1, e5⟩, ⟨_, e6⟩, ⟨e3, _⟩⟩ ↦
    ⟨by lc2 e0, by lc2 e1, by lc2 e3, by lc2 e4, by lc2 e5, by lc2 e6⟩,
    fun ⟨e0, e1, e3, e4, e5, e6⟩ ↦ ⟨⟨by lc2 e0, by lc2 e4⟩, ⟨by lc2 e1, by lc2 e5⟩,
      ⟨by lc2 e1, by lc2 e6⟩, ⟨by lc2 e3, by lc2 (c * e3 + d * e1)⟩⟩⟩
private def IsStratumIII (M : StructMatrix F) : Prop :=
  M.α₃ = M.α₂ ∧ M.β₂ = M.α₁ ∧ M.β₃ = M.α₁ ∧ M.β₄ = M.α₂
private theorem isStratumIII_of_traces (h2 : (2 : F) = 0) {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0) : IsStratumIII M := by
  have := charTwo h2; simp only [StructMatrix.leftTrace₁_def, StructMatrix.leftTrace₂_def,
    StructMatrix.rightTrace₁_def, StructMatrix.rightTrace₂_def] at hl1 hl2 hr1 hr2
  exact ⟨by lc2 (hl2 + hr2), by lc2 hl1, by lc2 hr1, by lc2 hr2⟩
private def StratumIIISys (α₁ α₂ α₄ β₁ α'₁ α'₂ α'₄ β'₁ a b c d : F) : Prop :=
  a * α'₁ + b * β'₁ = α₁ * a ^ 2 + α₄ * c ^ 2 ∧
  a * α'₂ + b * α'₁ = α₁ * a * b + α₂ * (a * d + b * c) + α₄ * c * d ∧
  a * α'₄ + b * α'₂ = α₁ * b ^ 2 + α₄ * d ^ 2 ∧ c * α'₁ + d * β'₁ = β₁ * a ^ 2 + α₂ * c ^ 2 ∧
  c * α'₂ + d * α'₁ = β₁ * a * b + α₁ * (a * d + b * c) + α₂ * c * d ∧
  c * α'₄ + d * α'₂ = β₁ * b ^ 2 + α₂ * d ^ 2
private theorem stratumIII_changeBasis_iff (h2 : (2 : F) = 0) {M N : StructMatrix F}
    (hM : IsStratumIII M) (hN : IsStratumIII N) (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    M.changeBasis (gl2Mk a b c d hdet) = N ↔
      StratumIIISys M.α₁ M.α₂ M.α₄ M.β₁ N.α₁ N.α₂ N.α₄ N.β₁ a b c d := by
  have := charTwo h2; rcases hM with ⟨hM3, hMb2, hMb3, hMb4⟩; rcases hN with ⟨hN3, hNb2, hNb3, hNb4⟩
  simp only [ext_pairs, M.changeBasis_gl2Mk_α₁, M.changeBasis_gl2Mk_α₂, M.changeBasis_gl2Mk_α₃,
    M.changeBasis_gl2Mk_α₄, M.changeBasis_gl2Mk_β₁, M.changeBasis_gl2Mk_β₂, M.changeBasis_gl2Mk_β₃,
    M.changeBasis_gl2Mk_β₄, cramer hdet, StratumIIISys, hM3, hMb2, hMb3, hMb4, hN3, hNb2, hNb3,
    hNb4]
  exact ⟨fun ⟨⟨e0, e4⟩, ⟨e1, e5⟩, _, ⟨e3, e7⟩⟩ ↦
    ⟨by lc2 e0, by lc2 e1, by lc2 e3, by lc2 e4, by lc2 e5, by lc2 e7⟩,
    fun ⟨e0, e1, e3, e4, e5, e7⟩ ↦ ⟨⟨by lc2 e0, by lc2 e4⟩, ⟨by lc2 e1, by lc2 e5⟩,
      ⟨by lc2 e1, by lc2 e5⟩, ⟨by lc2 e3, by lc2 e7⟩⟩⟩
private abbrev mk20 (α₁ α₄ β₁ β₂ β₃ : F) : StructMatrix F := ⟨α₁, 0, 0, α₄, β₁, β₂, β₃, 0⟩
private abbrev mk21 (α₁ β₁ β₂ β₃ : F) : StructMatrix F := ⟨α₁, 1, 1, 0, β₁, β₂, β₃, 1⟩
private abbrev mkIII (α₁ α₂ α₄ β₁ : F) : StructMatrix F := ⟨α₁, α₂, α₂, α₄, β₁, α₁, α₁, α₂⟩
omit [Field F] in
private theorem isIII {x y z w : F} : IsStratumIII (mkIII x y z w) := ⟨rfl, rfl, rfl, rfl⟩
private theorem toSM_a1 (h2 : (2 : F) = 0) (x y z w : F) :
    (a1 x y z w).toStructMatrix = algA1 x y z w := algA1Char2_eq_algA1 h2 x y z w
private theorem toSM_a2 (x y z : F) (h) : (a2 x y z h).toStructMatrix = mk20 x y 1 z (1 + x) := by
  toSM (algA2Char2 x y z)
private theorem toSM_a3 (x y z : F) : (a3 x y z).toStructMatrix = mk20 x y 0 z (1 + x) := by
  toSM (algA3Char2 x y z)
private theorem toSM_a4 (x y z : F) : (a4 x y z).toStructMatrix = mk21 x y z (1 + x) := by
  toSM (algA4Char2 x y z)
private theorem toSM_a5 (x y : F) (h) : (a5 x y h).toStructMatrix = mk20 x y 1 (1 + x) x := by
  toSM (algA5Char2 x y)
private theorem toSM_a6 (x y : F) : (a6 x y).toStructMatrix = mk20 x y 0 (1 + x) x := by
  toSM (algA6Char2 x y)
private theorem toSM_a7 (x y : F) : (a7 x y).toStructMatrix = mk21 x y (1 + x) x := by
  toSM (algA7Char2 x y)
private theorem toSM_a8 (h2 : (2 : F) = 0) (b : F) : (a8 b).toStructMatrix = mkIII 0 1 1 b := by
  have := charTwo h2; toSM (algA8Char2 b)
private theorem toSM_a9 (b : F) : (a9 b).toStructMatrix = mkIII 0 0 1 b := by toSM (algA9Char2 b)
private theorem toSM_a10 (b : F) : (a10 b).toStructMatrix = mkIII 1 1 0 b := by toSM (algA10Char2 b)
private theorem toSM_a11 (b : F) : (a11 b).toStructMatrix = mkIII 0 1 0 b := by toSM (algA11Char2 b)
private theorem mkIII_algEquiv_iff (h2 : (2 : F) = 0) (α₁ α₂ α₄ β₁ α'₁ α'₂ α'₄ β'₁ : F) :
    Nonempty ((mkIII α₁ α₂ α₄ β₁).Alg ≃ₙₐ[F] (mkIII α'₁ α'₂ α'₄ β'₁).Alg) ↔
      ∃ a b c d : F, a * d - b * c ≠ 0 ∧ StratumIIISys α₁ α₂ α₄ β₁ α'₁ α'₂ α'₄ β'₁ a b c d :=
  ⟨fun ⟨e⟩ ↦ let ⟨a, b, c, d, hd, hg⟩ := exists_gl2Mk_of_algEquiv e
    ⟨a, b, c, d, hd, (stratumIII_changeBasis_iff h2 isIII isIII ..).mp hg⟩,
   fun ⟨a, b, c, d, hd, h⟩ ↦ (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mpr
    ⟨gl2Mk a b c d hd, (stratumIII_changeBasis_iff h2 isIII isIII ..).mpr h⟩⟩
end Helpers

/-! ### 2. Basis reduction to `ClassFormCharTwo` (Theorem 2.6 existence) -/

section Existence
variable {F : Type*} [Field F]

private theorem exists_gl2_trace_norm {x y z w : F} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hdet : z * y - w * x = 0) : ∃ g : GL (Fin 2) F,
      g 0 0 * x + g 1 0 * y = 1 ∧ g 0 1 * x + g 1 1 * y = 0 ∧ g 0 1 * z + g 1 1 * w = 0 := by
  by_cases hx : x = 0
  · have hy := hxy.resolve_left (not_not.mpr hx)
    have hz : z = 0 := mul_right_cancel₀ hy (by rw [hx] at hdet; linear_combination hdet)
    exact ⟨gl2Mk 0 1 y⁻¹ 0 (by simp [hy]), by simp [inv_mul_cancel₀ hy], by simp [hx], by simp [hz]⟩
  · exact ⟨gl2Mk x⁻¹ (-y) 0 x (by simp [hx]), by simp [inv_mul_cancel₀ hx],
      by simp only [gl2Mk_0_1, gl2Mk_1_1]; ring,
      by simp only [gl2Mk_0_1, gl2Mk_1_1]; linear_combination -hdet⟩
private theorem normalize_lower_char2 (h2 : (2 : F) = 0) {N : StructMatrix F} (hN : IsLowerForm N) :
    ∃ (c d : F) (hd : (1 : F) * d - 0 * c ≠ 0),
      let N' := N.changeBasis (gl2Mk 1 0 c d hd)
      (∃ a1 b1 b2 b3, N' = mk21 a1 b1 b2 b3) ∨ (∃ a1 a4 b2 b3, N' = mk20 a1 a4 0 b2 b3) ∨
      (∃ a1 a4 b2 b3, (a4 ≠ 0 ∨ (a4 = 0 ∧ b2 + b3 = a1)) ∧ N' = mk20 a1 a4 1 b2 b3) := by
  have := charTwo h2
  have mkL {N'} (h' : IsLowerForm N') {c d} {hd} := (lower_changeBasis_iff h2 hN h' c d hd).mpr
  by_cases hα₄ : N.α₄ ≠ 0
  · obtain ⟨c₀, hc⟩ : ∃ c₀, N.α₄ * c₀ = N.α₂ := ⟨N.α₄⁻¹ * N.α₂, mul_inv_cancel_left₀ hα₄ N.α₂⟩
    let a1 := N.α₁ + N.α₄ * c₀ ^ 2; let b2 := N.β₂ + N.α₂ * c₀; let b3 := N.β₃ + N.α₂ * c₀
    let b1 := c₀ * a1 + N.β₁ + (N.β₂ + N.β₃) * c₀ + N.α₂ * c₀ ^ 2; by_cases hb1 : b1 = 0
    · exact ⟨c₀, 1, by simp, .inr (.inl ⟨a1, N.α₄, b2, b3, mkL ⟨rfl, rfl⟩
        ⟨rfl, by lc2 hc, by ring, by dsimp [b1] at hb1; lc2 hb1, by ring, by ring⟩⟩)⟩
    · exact ⟨c₀, b1, by simpa using hb1, .inr (.inr ⟨a1, N.α₄ * b1 ^ 2, b2, b3,
        .inl (mul_ne_zero hα₄ (pow_ne_zero 2 hb1)), mkL ⟨rfl, rfl⟩
          ⟨rfl, by lc2 (b1 * hc), rfl, by dsimp [b1]; ring2, by ring, by ring⟩⟩)⟩
  · push Not at hα₄; by_cases hα₂ : N.α₂ ≠ 0
    · obtain ⟨v, hv, hv0⟩ := exists_inv_eq hα₂
      exact ⟨0, v, by simpa using hv0, .inl ⟨N.α₁, N.β₁ * N.α₂, N.β₂, N.β₃, mkL ⟨rfl, rfl⟩
        (by rw [hα₄]; exact ⟨by ring, by lc2 hv, by ring, by lc2 (N.β₁ * hv), by ring, by ring⟩)⟩⟩
    · push Not at hα₂; by_cases hb1 : N.β₁ = 0
      · refine ⟨0, 1, by simp, .inr (.inl ⟨N.α₁, 0, N.β₂, N.β₃, ?_⟩)⟩
        rw [show gl2Mk (1 : F) 0 0 1 _ = 1 from Units.ext (by simp), N.changeBasis_one]
        ext <;> simp [hα₂, hN.1.trans hα₂, hα₄, hb1, hN.2.trans hα₂]
      · by_cases hrel : N.β₂ + N.β₃ = N.α₁
        · exact ⟨0, N.β₁, by simpa using hb1, .inr (.inr ⟨N.α₁, 0, N.β₂, N.β₃, .inr ⟨rfl, hrel⟩,
            mkL ⟨rfl, rfl⟩ (by rw [hα₂, hα₄]; rings6)⟩)⟩
        · obtain ⟨c₀, hc⟩ : ∃ c₀, (N.β₂ + N.β₃ + N.α₁) * c₀ = N.β₁ := ⟨_, mul_inv_cancel_left₀
            (fun h0 ↦ hrel (char2_eq h2 h0)) N.β₁⟩
          exact ⟨c₀, 1, by simp, .inr (.inl ⟨N.α₁, 0, N.β₂, N.β₃, mkL ⟨rfl, rfl⟩
            (by rw [hα₂, hα₄]; exact ⟨by ring, by ring, by ring, by lc2 hc, by ring, by ring⟩)⟩)⟩
private theorem isLower_of_trace₂ (h2 : (2 : F) = 0) {N : StructMatrix F}
    (hl2 : N.leftTrace₂ = 0) (hr2 : N.rightTrace₂ = 0) : IsLowerForm N := by
  have := charTwo h2
  simp only [StructMatrix.leftTrace₂_def, StructMatrix.rightTrace₂_def] at hl2 hr2
  exact ⟨by lc2 (hl2 + hr2), by lc2 hr2⟩
private theorem lower_traces (h2 : (2 : F) = 0) {N : StructMatrix F}
    (hl2 : N.leftTrace₂ = 0) (hr2 : N.rightTrace₂ = 0) (c d : F) (hd : (1 : F) * d - 0 * c ≠ 0) :
    let N' := N.changeBasis (gl2Mk 1 0 c d hd)
    N'.β₂ = N.leftTrace₁ + N'.α₁ ∧ N'.β₃ = N.rightTrace₁ + N'.α₁ := by
  have := charTwo h2; have hl := N.leftTrace₁_changeBasis (gl2Mk 1 0 c d hd)
  have hr := N.rightTrace₁_changeBasis (gl2Mk 1 0 c d hd)
  rw [hl2, StructMatrix.leftTrace₁_def] at hl; rw [hr2, StructMatrix.rightTrace₁_def] at hr
  simp only [gl2Mk_0_0, gl2Mk_1_0, one_mul, mul_zero, add_zero] at hl hr
  exact ⟨by lc2 hl, by lc2 hr⟩
private theorem reduce_stratumIII_alpha4_ne_zero (h2 : (2 : F) = 0) {M : StructMatrix F}
    (hM : IsStratumIII M) (hα₄ : M.α₄ ≠ 0) :
    ∃ (c : ClassFormCharTwo F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have := charTwo h2; set γ := M.α₁ * M.α₄ + M.α₂ ^ 2; set δ := M.β₁ * M.α₄ ^ 2 + M.α₁ * M.α₂ * M.α₄
  let g₁ := gl2Mk M.α₄ 0 M.α₂ 1 (by simpa using hα₄)
  have hg₁ : M.changeBasis g₁ = mkIII γ 0 1 δ := (stratumIII_changeBasis_iff h2 hM isIII ..).mpr
    ⟨by dsimp [γ]; ring, by ring2, by ring, by dsimp [γ, δ]; ring2, by dsimp [γ]; ring, by ring⟩
  by_cases hγ : γ = 0
  · exact ⟨.a9 δ, g₁, by rw [hg₁, toSM_a9, hγ]⟩
  · obtain ⟨v, hv, hv0⟩ := exists_inv_eq hγ; by_cases hδ : δ = 0
    · exact ⟨.a11 γ, g₁ * gl2Mk 0 v 1 0 (by simpa using hv0), by
        rw [← M.changeBasis_mul, hg₁, toSM_a11, hδ, stratumIII_changeBasis_iff h2 isIII isIII]
        exact ⟨by lc2 hv, by ring, by lc2 (v * hv), by ring, by lc2 hv, by ring⟩⟩
    · exact ⟨.a8 (δ ^ 2 * v ^ 3), g₁ * gl2Mk 0 v (δ * v ^ 2) 0 (by simp [hv0, hδ]), by
        rw [← M.changeBasis_mul, hg₁, toSM_a8 h2, stratumIII_changeBasis_iff h2 isIII isIII]
        exact ⟨by ring, by ring, by lc2 (v * hv), by ring, by lc2 (δ * v ^ 2 * hv), by ring⟩⟩

/-- Theorem 2.6 (existence): over any field `F` with `(2 : F) = 0`, every structure-constants
matrix `M` with non-trivial multiplication reduces via `StructMatrix.changeBasis` to
`c.toStructMatrix` for some `c : ClassFormCharTwo F`. -/
theorem exists_changeBasis_classFormCharTwo (h2 : (2 : F) = 0) (M : StructMatrix F)
    (hmul : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ (c : ClassFormCharTwo F) (g : GL (Fin 2) F), M.changeBasis g = c.toStructMatrix := by
  have := charTwo h2; by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨w, x, y, z, g, hg⟩ := StructMatrix.exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
    exact ⟨.a1 w x y z, g, by rw [hg, toSM_a1 h2, algA1_eq_mscA1]⟩
  · push Not at hdet; by_cases hr : M.rightTrace₁ ≠ 0 ∨ M.rightTrace₂ ≠ 0
    · obtain ⟨g₁, er1, er2, el2⟩ := exists_gl2_trace_norm hr (M.traceDet_def ▸ hdet)
      have hr2 := (M.rightTrace₂_changeBasis g₁).trans er2
      have hl2 := (M.leftTrace₂_changeBasis g₁).trans el2
      obtain ⟨c, d, hcd, hcases⟩ := normalize_lower_char2 h2 (isLower_of_trace₂ h2 hl2 hr2)
      have hr1' := (lower_traces h2 hl2 hr2 c d hcd).2
      rw [(M.rightTrace₁_changeBasis g₁).trans er1] at hr1'
      have hm := (M.changeBasis_mul g₁ (gl2Mk 1 0 c d hcd)).symm
      rcases hcases with ⟨a1, b1, b2, b3, hg₂⟩ | ⟨a1, a4, b2, b3, hg₂⟩ | ⟨a1, a4, b2, b3, hc, hg₂⟩
      · rw [hg₂] at hr1'
        exact ⟨.a4 a1 b1 b2, _, hm.trans (by rw [hg₂, toSM_a4]; exact congrArg _ hr1')⟩
      · rw [hg₂] at hr1'
        exact ⟨.a3 a1 a4 b2, _, hm.trans (by rw [hg₂, toSM_a3]; exact congrArg _ hr1')⟩
      · rw [hg₂] at hr1'; dsimp only [mk20] at hr1'
        exact ⟨.a2 a1 a4 b2 (hc.imp_right fun ⟨h4, hr⟩ ↦ ⟨h4, by rw [hr1'] at hr; lc2 hr⟩), _,
          hm.trans (by rw [hg₂, toSM_a2, hr1'])⟩
    · push Not at hr; rcases hr with ⟨hr1, hr2⟩; by_cases hl : M.leftTrace₁ ≠ 0 ∨ M.leftTrace₂ ≠ 0
      · obtain ⟨g₁, el1, el2, _⟩ := exists_gl2_trace_norm (z := 0) (w := 0) hl (by simp)
        have hl2 := (M.leftTrace₂_changeBasis g₁).trans el2
        have hr1' : _ = (0 : F) := (M.rightTrace₁_changeBasis g₁).trans (by simp [hr1, hr2])
        have hr2' : _ = (0 : F) := (M.rightTrace₂_changeBasis g₁).trans (by simp [hr1, hr2])
        obtain ⟨c, d, hcd, hcases⟩ := normalize_lower_char2 h2 (isLower_of_trace₂ h2 hl2 hr2')
        obtain ⟨hb2', hb3'⟩ := lower_traces h2 hl2 hr2' c d hcd
        rw [(M.leftTrace₁_changeBasis g₁).trans el1] at hb2'; rw [hr1', zero_add] at hb3'
        have hm := (M.changeBasis_mul g₁ (gl2Mk 1 0 c d hcd)).symm
        rcases hcases with ⟨a1, b1, b2, b3, hg₂⟩ | ⟨a1, a4, b2, b3, hg₂⟩ | ⟨a1, a4, b2, b3, hc, hg₂⟩
        · rw [hg₂] at hb2' hb3'; dsimp only [mk21] at hb2' hb3'
          exact ⟨.a7 a1 b1, _, hm.trans (by rw [hg₂, toSM_a7, hb2', hb3'])⟩
        · rw [hg₂] at hb2' hb3'; dsimp only [mk20] at hb2' hb3'
          exact ⟨.a6 a1 a4, _, hm.trans (by rw [hg₂, toSM_a6, hb2', hb3'])⟩
        · rw [hg₂] at hb2' hb3'; dsimp only [mk20] at hb2' hb3'
          exact ⟨.a5 a1 a4 (hc.imp_right fun ⟨h4, hr⟩ ↦ ⟨by rw [hb2', hb3'] at hr; lc2 hr, h4⟩), _,
            hm.trans (by rw [hg₂, toSM_a5, hb2', hb3'])⟩
      · push Not at hl; rcases hl with ⟨hl1, hl2⟩
        have hS := isStratumIII_of_traces h2 hl1 hl2 hr1 hr2; by_cases hα₄ : M.α₄ ≠ 0
        · exact reduce_stratumIII_alpha4_ne_zero h2 hS hα₄
        · push Not at hα₄; by_cases hα₂ : M.α₂ ≠ 0
          · obtain ⟨v₂, hv₂, hv₂0⟩ := exists_inv_eq hα₂; by_cases hα₁ : M.α₁ ≠ 0
            · obtain ⟨v₁, hv₁, hv₁0⟩ := exists_inv_eq hα₁
              refine ⟨.a10 (M.β₁ * M.α₂ * v₁ ^ 2), gl2Mk v₁ 0 0 v₂ (by simp [hv₁0, hv₂0]), ?_⟩
              rw [toSM_a10, stratumIII_changeBasis_iff h2 hS isIII, hα₄]
              exact ⟨by lc2 (v₁ * hv₁), by lc2 (v₁ * hv₂), by ring,
                by lc2 (M.β₁ * v₁ ^ 2 * hv₂), by lc2 (v₂ * hv₁), by lc2 (v₂ * hv₂)⟩
            · push Not at hα₁; refine ⟨.a11 (M.β₁ * M.α₂), gl2Mk 1 0 0 v₂ (by simpa using hv₂0), ?_⟩
              rw [toSM_a11, stratumIII_changeBasis_iff h2 hS isIII, hα₁, hα₄]
              exact ⟨by ring, by lc2 hv₂, by ring, by lc2 (M.β₁ * hv₂), by ring, by lc2 (v₂ * hv₂)⟩
          · push Not at hα₂; by_cases hb1 : M.β₁ ≠ 0
            · let g₁ := gl2Mk (0 : F) 1 1 0 (by simp)
              obtain ⟨hl1', hl2', hr1', hr2'⟩ :=
                (M.traces_eq_zero_iff_of_changeBasis g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
              obtain ⟨c, g₂, hg₂⟩ := reduce_stratumIII_alpha4_ne_zero h2
                (isStratumIII_of_traces h2 hl1' hl2' hr1' hr2') (by
                  rw [M.changeBasis_gl2Mk_α₄]
                  simpa [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hα₂] using hb1)
              exact ⟨c, g₁ * g₂, by rw [← M.changeBasis_mul, hg₂]⟩
            · push Not at hb1; obtain ⟨v₁, hv₁, hv₁0⟩ := exists_inv_eq (x := M.α₁) (by
                rcases hS with ⟨h3, hb2, hb3, hb4⟩; rw [StructMatrix.isNonZeroMul_alg_iff] at hmul
                simpa [hα₂, h3.trans hα₂, hα₄, hb1, hb2, hb3, hb4.trans hα₂] using hmul)
              refine ⟨.a11 0, gl2Mk 0 v₁ 1 0 (by simpa using hv₁0), ?_⟩
              rw [toSM_a11, stratumIII_changeBasis_iff h2 hS isIII, hα₂, hα₄, hb1]
              exact ⟨by ring, by ring, by lc2 (v₁ * hv₁), by ring, by lc2 hv₁, by ring⟩

/-- Corollary of `exists_changeBasis_classFormCharTwo` at the `NonUnitalAlgEquiv` level. -/
theorem exists_algEquiv_structMatrix_classFormCharTwo (h2 : (2 : F) = 0) (M : StructMatrix F)
    (hmul : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : ClassFormCharTwo F, Nonempty (M.Alg ≃ₙₐ[F] c.toStructMatrix.Alg) :=
  let ⟨c, g, hg⟩ := exists_changeBasis_classFormCharTwo h2 M hmul
  ⟨c, (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis M c.toStructMatrix).mpr ⟨g, hg⟩⟩
end Existence

/-! ### 3. `SameClass` characterization (`nonempty_algEquiv_iff_sameClass`) -/

namespace ClassFormCharTwo
section SameClassProof
variable {F : Type*} [Field F]

private theorem sym {P : Prop} {A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Module F A] [Module F B] (h : Nonempty (A ≃ₙₐ[F] B) ↔ P) :
    Nonempty (B ≃ₙₐ[F] A) ↔ P := ⟨fun ⟨e⟩ ↦ h.mp ⟨e.symm⟩, fun hp ↦ let ⟨e⟩ := h.mpr hp; ⟨e.symm⟩⟩
private theorem not_iff {P : Prop} (h : ¬ P) : P ↔ False := iff_of_false h id
private abbrev EquivTag (c₁ c₂ : ClassFormCharTwo F) : Prop :=
  Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂
private def stratumIdx : ClassFormCharTwo F → Fin 4
  | a1 _ _ _ _ => 0 | a2 _ _ _ _ | a3 _ _ _ | a4 _ _ _ => 1
  | a5 _ _ _ | a6 _ _ | a7 _ _ => 2 | a8 _ | a9 _ | a10 _ | a11 _ => 3
private theorem traceMatrix_eq (M : StructMatrix F) :
    traceMatrix M = mat2Mk (M.α₁ + M.β₃) (M.α₂ + M.β₄) (M.α₁ + M.β₂) (M.α₃ + M.β₄) := by
  conv_lhs => rw [eq_mat2Mk (traceMatrix M)]
  simp [StructMatrix.rightTrace₁_def, StructMatrix.rightTrace₂_def,
    StructMatrix.leftTrace₁_def, StructMatrix.leftTrace₂_def]
local macro "tm4" : tactic =>
  `(tactic| (rw [traceMatrix_eq, mat2Mk_inj]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | ring2))
private theorem traceMatrix_stratum (h2 : (2 : F) = 0) (c : ClassFormCharTwo F) :
    match stratumIdx c with
    | 0 => traceMatrix c.toStructMatrix = mat2Mk 1 0 0 1
    | 1 => ∃ x : F, traceMatrix c.toStructMatrix = mat2Mk 1 0 x 0
    | 2 => traceMatrix c.toStructMatrix = mat2Mk 0 0 1 0
    | 3 => traceMatrix c.toStructMatrix = mat2Mk 0 0 0 0 := by
  have := charTwo h2; cases c <;> dsimp only [stratumIdx]
  · rw [toSM_a1 h2, traceMatrix_algA1, ← mat2Mk_one]
  (next => exact ⟨_, by rw [toSM_a2]; tm4⟩); (next => exact ⟨_, by rw [toSM_a3]; tm4⟩)
  (next => exact ⟨_, by rw [toSM_a4]; tm4⟩); (next => rw [toSM_a5]; tm4)
  (next => rw [toSM_a6]; tm4); (next => rw [toSM_a7]; tm4); (next => rw [toSM_a8 h2]; tm4)
  (next => rw [toSM_a9]; tm4); (next => rw [toSM_a10]; tm4); (next => rw [toSM_a11]; tm4)
private theorem stratumIdx_eq_of_algEquiv (h2 : (2 : F) = 0) {c₁ c₂ : ClassFormCharTwo F}
    (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) : stratumIdx c₁ = stratumIdx c₂ := by
  suffices ∀ {d₁ d₂ : ClassFormCharTwo F},
      (d₁.toStructMatrix.Alg ≃ₙₐ[F] d₂.toStructMatrix.Alg) → stratumIdx d₁ ≤ stratumIdx d₂ from
    le_antisymm (this e) (this e.symm)
  intro d₁ d₂ f; obtain ⟨a, b, c, d, hd, hg⟩ := exists_gl2Mk_of_algEquiv f
  have hm := traceMatrix_changeBasis d₁.toStructMatrix (gl2Mk a b c d hd); rw [hg, gl2Mk_val] at hm
  have t1 := traceMatrix_stratum h2 d₁; have t2 := traceMatrix_stratum h2 d₂
  rcases h1 : stratumIdx d₁ with ⟨i, hi⟩; rcases h2' : stratumIdx d₂ with ⟨j, hj⟩
  rw [h1] at t1; rw [h2'] at t2
  interval_cases i <;> interval_cases j <;> simp only [Fin.mk_le_mk] <;> try omega
  all_goals exfalso
  all_goals dsimp only at t1 t2
  all_goals try obtain ⟨x, t1⟩ := t1
  all_goals try obtain ⟨_, t2⟩ := t2
  all_goals rw [t1, t2, mul_mat2Mk, mat2Mk_inj] at hm
  · exact one_ne_zero (by linear_combination hm.2.2.2 - x * hm.2.1)
  · simpa using hm.1
  · simpa using hm.1
  · simpa using hm.1
  · simpa using hm.1
  · simpa using hm.2.2.1
private theorem low_iff (h2 : (2 : F) = 0) {c₁ c₂ : ClassFormCharTwo F}
    (hs : (stratumIdx c₁ = 1 ∧ stratumIdx c₂ = 1) ∨ (stratumIdx c₁ = 2 ∧ stratumIdx c₂ = 2)) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔
      ∃ (u d : F) (hd : (1 : F) * d - 0 * u ≠ 0),
        c₁.toStructMatrix.changeBasis (gl2Mk 1 0 u d hd) = c₂.toStructMatrix := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨u, d, hd, hg⟩ ↦
    (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mpr ⟨_, hg⟩⟩
  obtain ⟨a, b, u, d, hd, hg⟩ := exists_gl2Mk_of_algEquiv e
  have hm := traceMatrix_changeBasis c₁.toStructMatrix (gl2Mk a b u d hd); rw [hg, gl2Mk_val] at hm
  have t1 := traceMatrix_stratum h2 c₁; have t2 := traceMatrix_stratum h2 c₂
  have hab : a = 1 ∧ b = 0 := by
    rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rw [s1] at t1 <;> rw [s2] at t2 <;> dsimp only at t1 t2
    · rcases t1 with ⟨_, hx⟩; rcases t2 with ⟨_, hy⟩; rw [hx, hy, mul_mat2Mk, mat2Mk_inj] at hm
      exact ⟨by simpa using hm.1.symm, by simpa using hm.2.1.symm⟩
    · rw [t1, t2, mul_mat2Mk, mat2Mk_inj] at hm
      exact ⟨by simpa using hm.2.2.1.symm, by simpa using hm.2.2.2.symm⟩
  rcases hab with ⟨rfl, rfl⟩; exact ⟨u, d, hd, hg⟩
private theorem mk20_lower_mp (h2 : (2 : F) = 0) {α₁ α₄ β₁ β₂ β₃ α'₁ α'₄ β'₁ β'₂ β'₃ u d : F}
    (hd : (1 : F) * d - 0 * u ≠ 0)
    (hg : (mk20 α₁ α₄ β₁ β₂ β₃).changeBasis (gl2Mk 1 0 u d hd) = mk20 α'₁ α'₄ β'₁ β'₂ β'₃) :
    d ≠ 0 ∧ α₄ * u = 0 ∧ α₁ = α'₁ ∧ β₂ = β'₂ ∧ α'₄ = d ^ 2 * α₄ ∧
      u * α'₁ + d * β'₁ = β₁ + (β₂ + β₃) * u := by
  have := charTwo h2; have hd0 : d ≠ 0 := by simpa using hd
  obtain ⟨e0, e1, e3, e4, e5, _⟩ := (lower_changeBasis_iff h2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ u d hd).mp hg
  dsimp only [mk20] at e0 e1 e3 e4 e5
  have hu4 : α₄ * u = 0 := (mul_eq_zero.mp (by lc2 e1 : (α₄ * u) * d = 0)).resolve_right hd0
  exact ⟨hd0, hu4, by lc2 (e0 + u * hu4), mul_right_cancel₀ hd0 (by lc2 e5), by lc2 e3, by lc2 e4⟩
private theorem mk20_one_imp (h2 : (2 : F) = 0) {α₁ α₄ β₂ β₃ α'₁ α'₄ β'₂ β'₃ : F}
    (h : ∃ (u d : F) (hd : (1 : F) * d - 0 * u ≠ 0),
      (mk20 α₁ α₄ 1 β₂ β₃).changeBasis (gl2Mk 1 0 u d hd) = mk20 α'₁ α'₄ 1 β'₂ β'₃) :
    α₁ = α'₁ ∧ α₄ = α'₄ ∧ β₂ = β'₂ := by
  have := charTwo h2; obtain ⟨u, d, hd, hg⟩ := h
  obtain ⟨_, hu4, ha1, hb2, h4', e4⟩ := mk20_lower_mp h2 hd hg; refine ⟨ha1, ?_, hb2⟩
  by_cases h4 : α₄ = 0
  · rw [h4', h4, mul_zero]
  · rw [h4', show d = 1 by rw [(mul_eq_zero.mp hu4).resolve_left h4] at e4; lc2 e4, one_pow,
      one_mul]
private theorem mk20_zero_iff (h2 : (2 : F) = 0) {α₁ α₄ β₂ β₃ α'₁ α'₄ β'₂ β'₃ : F}
    (hβ₃ : α₁ = α'₁ → β₂ = β'₂ → β₃ = β'₃) :
    (∃ (u d : F) (hd : (1 : F) * d - 0 * u ≠ 0),
      (mk20 α₁ α₄ 0 β₂ β₃).changeBasis (gl2Mk 1 0 u d hd) = mk20 α'₁ α'₄ 0 β'₂ β'₃) ↔
      α₁ = α'₁ ∧ β₂ = β'₂ ∧ ∃ d : F, d ≠ 0 ∧ α'₄ = d ^ 2 * α₄ :=
  ⟨fun ⟨_, d, hd, hg⟩ ↦ let ⟨hd0, _, ha1, hb2, h4', _⟩ := mk20_lower_mp h2 hd hg
    ⟨ha1, hb2, d, hd0, h4'⟩,
   fun ⟨ha1, hb2, d, hd0, h4⟩ ↦ ⟨0, d, by simpa using hd0, by
    have hb3 := hβ₃ ha1 hb2; subst ha1 hb2 hb3 h4
    exact (lower_changeBasis_iff h2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ..).mpr (by rings6)⟩⟩
private theorem mk21_iff (h2 : (2 : F) = 0) {α₁ β₁ β₂ β₃ α'₁ β'₁ β'₂ β'₃ : F}
    (hβ₃ : α₁ = α'₁ → β₂ = β'₂ → β₃ = β'₃) :
    (∃ (u d : F) (hd : (1 : F) * d - 0 * u ≠ 0),
      (mk21 α₁ β₁ β₂ β₃).changeBasis (gl2Mk 1 0 u d hd) = mk21 α'₁ β'₁ β'₂ β'₃) ↔
      α₁ = α'₁ ∧ β₂ = β'₂ ∧ ∃ u : F, β'₁ = β₁ + (β₂ + β₃ + α₁) * u + u ^ 2 := by
  have := charTwo h2; refine ⟨fun ⟨u, d, hd, hg⟩ ↦ ?_, fun ⟨ha1, hb2, u, hb1⟩ ↦ ⟨u, 1, by simp, ?_⟩⟩
  · obtain ⟨e0, e1, _, e4, e5, _⟩ := (lower_changeBasis_iff h2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ u d hd).mp hg
    dsimp at e0 e1 e4 e5; have hd1 : d = 1 := (by lc2 e1); have ha1 : α₁ = α'₁ := by lc2 e0
    subst hd1 ha1; exact ⟨rfl, by lc2 e5, u, by lc2 e4⟩
  · have hb3 := hβ₃ ha1 hb2; subst ha1 hb2 hb3 hb1
    exact (lower_changeBasis_iff h2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ..).mpr (by rings6)
private theorem no_1_0 (h2 : (2 : F) = 0) {c₁ c₂ : ClassFormCharTwo F}
    {α₁ α₄ β₂ β₃ α'₁ α'₄ β'₂ β'₃ : F} (h1 : c₁.toStructMatrix = mk20 α₁ α₄ 1 β₂ β₃)
    (h2' : c₂.toStructMatrix = mk20 α'₁ α'₄ 0 β'₂ β'₃) (hcond : α₄ ≠ 0 ∨ β₂ + β₃ = α₁)
    (hs : (stratumIdx c₁ = 1 ∧ stratumIdx c₂ = 1) ∨ (stratumIdx c₁ = 2 ∧ stratumIdx c₂ = 2) := by
      first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ False := by
  have := charTwo h2; refine (low_iff h2 hs).trans (not_iff fun ⟨u, d, hd, hg⟩ ↦ ?_)
  rw [h1, h2'] at hg; obtain ⟨_, hu4, ha1, _, _, e4⟩ := mk20_lower_mp h2 hd hg
  rcases hcond with h4 | hrel
  · rw [(mul_eq_zero.mp hu4).resolve_left h4] at e4; exact one_ne_zero (α := F) (by lc2 e4)
  · rw [← ha1, hrel] at e4; exact one_ne_zero (α := F) (by lc2 e4)
private theorem no_20_21 (h2 : (2 : F) = 0) {c₁ c₂ : ClassFormCharTwo F}
    {α₁ α₄ β₁ β₂ β₃ α'₁ β'₁ β'₂ β'₃ : F}
    (h1 : c₁.toStructMatrix = mk20 α₁ α₄ β₁ β₂ β₃ := by
      first | exact toSM_a2 .. | exact toSM_a3 .. | exact toSM_a5 .. | exact toSM_a6 ..)
    (h2' : c₂.toStructMatrix = mk21 α'₁ β'₁ β'₂ β'₃ := by
      first | exact toSM_a4 .. | exact toSM_a7 ..)
    (hs : (stratumIdx c₁ = 1 ∧ stratumIdx c₂ = 1) ∨ (stratumIdx c₁ = 2 ∧ stratumIdx c₂ = 2) := by
      first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ False := by
  refine (low_iff h2 hs).trans (not_iff fun ⟨u, d, hd, hg⟩ ↦ ?_)
  rw [h1, h2'] at hg; have hd0 : d ≠ 0 := by simpa using hd
  obtain ⟨_, e1, e3, _, _, _⟩ := (lower_changeBasis_iff h2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ u d hd).mp hg
  dsimp at e1 e3; rw [(mul_eq_zero.mp e3.symm).resolve_right (pow_ne_zero 2 hd0)] at e1; simp at e1
private theorem a8_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a8 β₁) (a8 β'₁) := by
  have := charTwo h2; rw [EquivTag, toSM_a8 h2, toSM_a8 h2, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, e0, e1, e3, e4, e5, e7⟩ ↦ ?_, fun h ↦ ?_⟩
  · have ha : a = b + d ^ 2 := (by lc2 e3); have hc : c = d + d ^ 2 + β₁ * b ^ 2 := by lc2 e7
    have hbd : 1 + d ^ 2 + β₁ * b ^ 2 + β₁ * b * d = 0 := by
      by_cases hb : b = 0
      · subst hb; exact mul_left_cancel₀ (fun hd0 : d = 0 ↦ hdet (by rw [ha, hd0]; ring))
          (by lc2 (e5 + (1 + d) * hc))
      · exact mul_left_cancel₀ hb (by lc2 (e1 + (1 + d) * ha + (b + d) * hc))
    by_cases hb : b = 0
    · subst hb; have hd1 : d = 1 := (char2_sq_eq_one_iff h2).mp (by lc2 hbd); subst hd1
      exact .inl (by rw [ha, hc] at e4; lc2 e4)
    · by_cases hβ₁ : β₁ = 0
      · subst hβ₁; have hd1 : d = 1 := (char2_sq_eq_one_iff h2).mp (by lc2 hbd)
        exact .inl (mul_left_cancel₀ hb (by rw [hc, hd1] at e0; lc2 e0))
      · obtain ⟨u, hbu⟩ : ∃ u, β₁ * b * u = 1 + d :=
          ⟨_, mul_inv_cancel_left₀ (mul_ne_zero hβ₁ hb) _⟩
        have hden_b : b * (β₁ * u ^ 2 + β₁ * u + 1) = 1 := mul_left_cancel₀ (mul_ne_zero hβ₁ hb)
          (by lc2 ((β₁ * b * u + 1 + d + β₁ * b) * hbu + hbd))
        have hden_ne : β₁ * u ^ 2 + β₁ * u + 1 ≠ 0 := right_ne_zero_of_mul_eq_one hden_b
        have hd_eq : d = (β₁ * u ^ 2 + 1) * b := by lc2 (hden_b + hbu)
        have hc_eq : c = β₁ * b ^ 2 * (β₁ * u ^ 3 + u + 1) := by
          rw [show c = d + 1 + β₁ * b * d by lc2 (hc + hbd), hd_eq]
          lc2 (β₁ * b * u * hden_b + hbu + hd_eq)
        have ha_eq : a = u * c := by rw [ha, hd_eq, hc_eq]; lc2 (b * hden_b)
        refine .inr ⟨hβ₁, u,
          fun h0 ↦ hdet (by rw [hc_eq, h0, mul_zero] at ha_eq ⊢; rw [ha_eq]; ring), hden_ne, ?_⟩
        rw [eq_div_iff (pow_ne_zero 3 hden_ne)]
        exact mul_left_cancel₀ hb (calc b * (β'₁ * (β₁ * u ^ 2 + β₁ * u + 1) ^ 3)
            = c ^ 2 * (β₁ * u ^ 2 + β₁ * u + 1) ^ 3 := by lc2 ((β₁ * u ^ 2 + β₁ * u + 1) ^ 3 * e0)
          _ = b * (β₁ ^ 2 * (β₁ * u ^ 3 + u + 1) ^ 2) *
              (b * (β₁ * u ^ 2 + β₁ * u + 1)) ^ 3 := by rw [hc_eq]; ring
          _ = b * (β₁ ^ 2 * (β₁ * u ^ 3 + u + 1) ^ 2) := by rw [hden_b, one_pow, mul_one])
  · rcases h with rfl | ⟨hβ₁, u, hu3, hu2, hβ'⟩
    · exact ⟨1, 0, 0, 1, by simp, by rings6⟩
    · obtain ⟨b, hb, hb0⟩ := exists_inv_eq hu2
      rw [div_eq_mul_inv, ← inv_pow,
        show (β₁ * u ^ 2 + β₁ * u + 1)⁻¹ = b from
          mul_left_cancel₀ hu2 (by rw [mul_inv_cancel₀ hu2, hb])] at hβ'
      let d := (β₁ * u ^ 2 + 1) * b; let c := β₁ * b ^ 2 * (β₁ * u ^ 3 + u + 1); let a := u * c
      refine ⟨a, b, c, d, ?_, by rw [hβ']; dsimp [c]; ring, by dsimp [a, d]; lc2 (c * u * hb),
        by dsimp [a, c, d]; lc2 (b * hb), by rw [hβ']; dsimp [a, c, d]; ring,
        by dsimp [a, d]; lc2 (c * hb), by dsimp [c, d]; lc2 ((β₁ * b * u ^ 2 + b) * hb)⟩
      rw [show a * d - b * c = β₁ * b ^ 3 * (β₁ * u ^ 3 + u + 1) ^ 2 by dsimp [a, c, d]; ring2]
      simp [hβ₁, hb0, hu3]
private theorem a8_a9_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a8 β₁) (a9 β'₁) := by
  have := charTwo h2; rw [EquivTag, toSM_a8 h2, toSM_a9, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, e0, e1, e3, _, e5, _⟩ ↦ ?_, fun ⟨t, ht, hb', h6, hβ₁⟩ ↦ ?_⟩
  · have hc0 : c ≠ 0 := fun hc0 ↦ hdet (by rw [hc0] at e1 ⊢; lc2 e1)
    have hd0 : d ≠ 0 := fun hd0 ↦ hdet (by rw [hd0] at e1 ⊢; lc2 e1)
    have hb0 : b ≠ 0 := fun h ↦ hc0 (eq_zero_of_pow_eq_zero (by rw [h] at e0; lc2 e0 : c ^ 2 = 0))
    have hb' : β'₁ ≠ 0 := fun h ↦ hc0 (eq_zero_of_pow_eq_zero (by rw [h] at e0; lc2 e0 : c ^ 2 = 0))
    have hcbd : c * (b + d) = d ^ 3 := by lc2 (e1 + d * e3)
    have hbd0 : b + d ≠ 0 :=
      fun h ↦ hd0 (eq_zero_of_pow_eq_zero (by lc2 (hcbd + c * h) : d ^ 3 = 0))
    have hcb : c = β₁ * b * d := mul_left_cancel₀ hd0 (by lc2 (e5 + β₁ * b * e3))
    have hbt3 : β'₁ * (d * c⁻¹) ^ 3 = (b + d) * b⁻¹ := by
      field_simp [hc0, hb0]; lc2 (d ^ 3 * e0 + c ^ 2 * hcbd)
    refine ⟨d * c⁻¹, mul_ne_zero hd0 (inv_ne_zero hc0), hb', ?_, ?_⟩
    · rw [show β'₁ ^ 2 * (d * c⁻¹) ^ 6 = (β'₁ * (d * c⁻¹) ^ 3) ^ 2 by ring, ne_eq,
        char2_sq_eq_one_iff h2, hbt3]
      exact fun h1 ↦ hd0 (by have h := (mul_inv_eq_iff hb0).mp h1; lc2 h)
    · rw [hbt3]; field_simp [hb0, hbd0]; exact mul_left_cancel₀ hd0 (by lc2 (hcbd + (b + d) * hcb))
  · have hz1 : β'₁ * t ^ 3 + 1 ≠ 0 := fun h0 ↦ h6 (by
      have h1 := char2_eq h2 h0; lc2 ((β'₁ * t ^ 3 + 1) * h1))
    let w := (β'₁ * t ^ 3 + 1)⁻¹; let d := β'₁ * t ^ 2 * w; let b := d * w
    let c := β'₁ * t * w; let a := d ^ 2; have hw0 : w ≠ 0 := inv_ne_zero hz1
    refine ⟨a, b, c, d, ?_, by dsimp [a, b, c, d, w]; fs2, by dsimp [a, b, c, d, w]; fs2,
      by dsimp [a, d]; ring, by rw [hβ₁]; dsimp [a, b, c, d, w]; fs2,
      by rw [hβ₁]; dsimp [a, b, c, d, w]; fs2, by rw [hβ₁]; dsimp [a, b, c, d, w]; fs2⟩
    rw [show a * d - b * c = c * d by dsimp [a, b, c, d, w]; fs2]; dsimp [c, d]; simp [hb', ht, hw0]
private theorem a8_a10_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a8 β₁) (a10 β'₁) := by
  have := charTwo h2; rw [EquivTag, toSM_a8 h2, toSM_a10, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, e0, e1, e3, _, _, e7⟩ ↦ ?_,
    fun ⟨s, hs0, hs1, hβ₁, u, hβ'⟩ ↦ ?_⟩
  · have hb : b = d ^ 2 := (by lc2 e3); have hd0 : d ≠ 0 := fun hd0 ↦ hdet (by rw [hb, hd0]; ring)
    have h1d : 1 + d ≠ 0 := fun h0 ↦
      one_ne_zero (α := F) (by rw [hb, (char2_eq h2 h0).symm] at e1; lc2 e1)
    have hβd : 1 + d + β₁ * d ^ 3 = 0 := mul_left_cancel₀ hd0 (by rw [hb] at e7; lc2 e7)
    have hs0 : d⁻¹ + 1 ≠ 0 := fun h0 ↦ h1d (by rw [inv_eq_one.mp (char2_eq h2 h0)]; ring2)
    refine ⟨d⁻¹ + 1, hs0, fun h1 ↦ inv_ne_zero hd0 (by lc2 h1), by field_simp [hd0]; lc2 hβd,
      c * d⁻¹, ?_⟩
    rw [show (1 + (d⁻¹ + 1)) * (d⁻¹ + 1)⁻¹ = (1 + d)⁻¹ by fs2]
    apply mul_left_cancel₀ (mul_ne_zero h1d (pow_ne_zero 2 hd0))
    have hdv := mul_inv_cancel₀ hd0; have h1v := mul_inv_cancel₀ h1d
    lc2 ((1 + d) * e0 + e1 + ((1 + d) * β'₁ + 1 + c) * hb + d ^ 2 * h1v +
      (1 + d) * c * d * hdv + (1 + d) * c ^ 2 * (d * d⁻¹ + 1) * hdv)
  · have hs1' : s + 1 ≠ 0 := fun h0 ↦ hs1 (char2_eq h2 h0)
    let d := (s + 1)⁻¹; let b := d ^ 2; let c := u * d; let a := d * s⁻¹ + u * d ^ 2
    refine ⟨a, b, c, d, ?_, by rw [hβ']; dsimp [a, b, c, d]; fs2, by dsimp [a, b, c, d]; fs2,
      by dsimp [b]; ring, by rw [hβ₁, hβ']; dsimp [a, b, c, d]; fs2,
      by rw [hβ₁]; dsimp [a, b, c, d]; fs2, by rw [hβ₁]; dsimp [b, d]; fs2⟩
    rw [show a * d - b * c = d ^ 2 * s⁻¹ by dsimp [a, b, c]; ring]; simp [d, hs1', hs0]
private theorem a9_a10_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a9 β₁) (a10 β'₁) := by
  have := charTwo h2; rw [EquivTag, toSM_a9, toSM_a10, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, e0, e1, e3, _, _, e7⟩ ↦ ?_, fun ⟨s, t, hs, _, hβ₁, hq⟩ ↦ ?_⟩
  · have hb : b = d ^ 2 := (by lc2 e3); have hd0 : d ≠ 0 := fun hd0 ↦ hdet (by rw [hb, hd0]; ring)
    have hβs : β₁ = d⁻¹ ^ 3 := by
      field_simp [hd0]; exact mul_left_cancel₀ hd0 (by rw [hb] at e7; lc2 e7)
    have hcd : c ^ 2 + c * d + (β'₁ + 1) * d ^ 2 = 0 := by rw [hb] at e0 e1; lc2 (e0 + e1)
    by_cases hc0 : c = 0
    · have hb'1 : β'₁ + 1 = 0 :=
        (mul_eq_zero.mp (by rw [hc0] at hcd; simpa using hcd)).resolve_right (pow_ne_zero 2 hd0)
      exact ⟨d⁻¹, d⁻¹, inv_ne_zero hd0, inv_ne_zero hd0, hβs, by rw [hb'1]; ring2⟩
    · exact ⟨d⁻¹, c * (d ^ 2)⁻¹, by simp [hd0], by simp [hc0, hd0], hβs, by
        field_simp [hd0]; lc2 hcd⟩
  · let d := s⁻¹; let b := d ^ 2; let c := t * d ^ 2; let a := c * d + d ^ 2
    refine ⟨a, b, c, d, ?_, by dsimp [a, b, c, d]; field_simp [hs]; lc2 (s ^ 2 * hq),
      by dsimp [a, b]; ring2, by dsimp [b]; ring,
      by rw [hβ₁]; dsimp [a, c, d]; field_simp [hs]; lc2 (s * hq),
      by rw [hβ₁]; dsimp [a, b, c, d]; fs2, by rw [hβ₁]; dsimp [b, d]; fs2⟩
    rw [show a * d - b * c = d ^ 3 by dsimp [a, b]; ring2]; exact pow_ne_zero 3 (inv_ne_zero hs)
private theorem a8_a11_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a8 β₁) (a11 β'₁) := by
  have := charTwo h2; rw [EquivTag, toSM_a8 h2, toSM_a11, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, e0, e1, e3, _, _, e7⟩ ↦ ?_, by
    rintro ⟨rfl, u, rfl⟩; exact ⟨u + 1, 1, u, 1, by ring_nf; exact one_ne_zero, by rings6⟩⟩
  have hb : b = d ^ 2 := (by lc2 e3)
  have hacd : a + c * d ≠ 0 := fun h0 ↦ hdet (by rw [char2_eq h2 h0, hb]; ring)
  have hd1 : d = 1 := (char2_eq h2 ((mul_eq_zero.mp (by rw [hb] at e1; lc2 e1 :
    (a + c * d) * (1 + d) = 0)).resolve_left hacd)).symm
  have hb1 : b = 1 := by rw [hb, hd1, one_pow]
  exact ⟨by rw [hb1, hd1] at e7; lc2 e7, c, by rw [hb1] at e0; lc2 e0⟩
private theorem a9_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a9 β₁) (a9 β'₁) := by
  rw [EquivTag, toSM_a9, toSM_a9, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, e0, e1, e3, e4, _, e7⟩ ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (by linear_combination -e1 : c * d = 0) with hc0 | hd0
    · subst hc0; have hd0 : d ≠ 0 := fun hd0 ↦ hdet (by rw [hd0]; ring)
      exact .inl ⟨d, hd0, mul_left_cancel₀ hd0
        (by rw [show a = d ^ 2 by linear_combination e3] at e4; linear_combination e4)⟩
    · subst hd0; have hb0 : b ≠ 0 := fun hb0 ↦ hdet (by rw [hb0]; ring)
      exact .inr ⟨b, hb0, mul_left_cancel₀ hb0
        (by rw [show c = β₁ * b ^ 2 by linear_combination e7] at e0; linear_combination e0)⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u ^ 2, 0, 0, u, by simp [hu], by rings6⟩
    · by_cases hb1 : β₁ = 0
      · rw [hb1, zero_pow two_ne_zero, mul_zero]; exact ⟨1, 0, 0, 1, by simp, by rings6⟩
      · exact ⟨0, u, β₁ * u ^ 2, 0, by simp [hu, hb1], by rings6⟩
private theorem a10_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a10 β₁) (a10 β'₁) := by
  have := charTwo h2; rw [EquivTag, toSM_a10, toSM_a10, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, e0, _, e3, e4, _, e7⟩ ↦ ?_, by
    rintro ⟨u, rfl⟩; exact ⟨1, 0, u, 1, by simp, by rings6⟩⟩
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := mul_left_cancel₀ (fun h0 : a = 0 ↦ hdet (by rw [h0]; ring)) (by lc2 e0)
    have hd1 : d = 1 := mul_left_cancel₀ (fun h0 : d = 0 ↦ hdet (by rw [h0]; ring)) (by lc2 e7)
    exact ⟨c, by rw [ha1, hd1] at e4; lc2 e4⟩
  · rw [show b = 1 from mul_left_cancel₀ hb0 (by lc2 e3)] at e0 e7; exact ⟨a + d, by lc2 (e0 + e7)⟩
private theorem a11_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) : EquivTag (a11 β₁) (a11 β'₁) := by
  rw [EquivTag, toSM_a11, toSM_a11, mkIII_algEquiv_iff h2]
  refine ⟨fun ⟨a, b, c, d, hdet, _, _, e3, e4, _, e7⟩ ↦ ?_, by
    rintro ⟨u, v, hv, rfl⟩; exact ⟨v, 0, u * v, 1, by simpa using hv, by rings6⟩⟩
  have hb0 : b = 0 := by linear_combination e3
  subst hb0; have ha0 : a ≠ 0 := fun ha0 ↦ hdet (by rw [ha0]; ring)
  have hd1 : d = 1 := mul_left_cancel₀ (fun hd0 : d = 0 ↦ hdet (by rw [hd0]; ring))
    (by linear_combination -e7)
  exact ⟨c * a⁻¹, a, ha0, by rw [hd1] at e4; field_simp [ha0]; linear_combination e4⟩
private theorem not_a9_a11 (h2 : (2 : F) = 0) {β₁ β'₁ : F}
    (e : (a9 β₁).toStructMatrix.Alg ≃ₙₐ[F] (a11 β'₁).toStructMatrix.Alg) : False := by
  obtain ⟨a, b, c, d, hdet, _, e1, e3, _, _, _⟩ := (mkIII_algEquiv_iff h2 0 0 1 β₁ 0 1 0 β'₁).mp
    (by rw [← toSM_a9, ← toSM_a11]; exact ⟨e⟩)
  exact hdet (by linear_combination d * e1 - c * e3)
private theorem not_a10_a11 (h2 : (2 : F) = 0) {β₁ β'₁ : F}
    (e : (a10 β₁).toStructMatrix.Alg ≃ₙₐ[F] (a11 β'₁).toStructMatrix.Alg) : False := by
  have := charTwo h2
  obtain ⟨a, b, c, d, hdet, e0, e1, e3, _, _, _⟩ := (mkIII_algEquiv_iff h2 1 1 0 β₁ 0 1 0 β'₁).mp
    (by rw [← toSM_a10, ← toSM_a11]; exact ⟨e⟩)
  by_cases hb0 : b = 0
  · subst hb0; exact hdet (by rw [eq_zero_of_pow_eq_zero (by lc2 e0 : a ^ 2 = 0)]; ring)
  · apply hdet; rw [show b = 1 from mul_left_cancel₀ hb0 (by lc2 e3)] at e1 ⊢; lc2 e1

/-- Theorem 2.6 (`Nonempty (_ ≃ₙₐ[F] _) ↔ SameClass`): two canonical structure-constants algebras
in characteristic `2` are isomorphic if and only if their tags satisfy `SameClass`. -/
theorem nonempty_algEquiv_iff_sameClass (h2 : (2 : F) = 0) (c₁ c₂ : ClassFormCharTwo F) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂ := by
  have := charTwo h2; by_cases hst : stratumIdx c₁ = stratumIdx c₂
  · cases c₁ <;> cases c₂ <;> try (exfalso; dsimp only [stratumIdx] at hst; omega)
    · rename_i w x y z w' x' y' z'
      refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨rfl, rfl, rfl, rfl⟩ ↦ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
      obtain ⟨a, b, c, d, hdet, hg⟩ := exists_gl2Mk_of_algEquiv e
      have hm := traceMatrix_changeBasis (a1 w x y z).toStructMatrix (gl2Mk a b c d hdet)
      rw [hg, gl2Mk_val, toSM_a1 h2, toSM_a1 h2, traceMatrix_algA1, traceMatrix_algA1,
        Matrix.one_mul, ← mat2Mk_one, mat2Mk_inj] at hm; rcases hm with ⟨rfl, rfl, rfl, rfl⟩
      rw [show gl2Mk (1 : F) 0 0 1 hdet = 1 from Units.ext (by simp),
        StructMatrix.changeBasis_one, toSM_a1 h2, toSM_a1 h2] at hg
      exact ⟨by simpa using congrArg StructMatrix.α₁ hg, by simpa using congrArg StructMatrix.α₂ hg,
        by simpa using congrArg StructMatrix.α₄ hg, by simpa using congrArg StructMatrix.β₁ hg⟩
    · refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
      have h' := (low_iff h2 (.inl ⟨rfl, rfl⟩)).mp h; rw [toSM_a2, toSM_a2] at h'
      exact mk20_one_imp h2 h'
    · rename_i _ _ _ h _ _ _; exact no_1_0 h2 (toSM_a2 ..) (toSM_a3 ..)
        (h.imp_right fun ⟨_, hb2⟩ ↦ by rw [hb2]; ring2)
    (next => exact no_20_21 h2)
    · rename_i _ _ _ _ _ _ h'; exact sym (no_1_0 h2 (toSM_a2 ..) (toSM_a3 ..)
        (h'.imp_right fun ⟨_, hb2⟩ ↦ by rw [hb2]; ring2))
    · rw [low_iff h2 (.inl ⟨rfl, rfl⟩), toSM_a3, toSM_a3]
      exact mk20_zero_iff h2 fun ha _ ↦ congrArg (1 + ·) ha
    (next => exact no_20_21 h2); (next => exact sym (no_20_21 h2))
    (next => exact sym (no_20_21 h2))
    · rename_i α₁ β₁ β₂ _ _ _; rw [low_iff h2 (.inl ⟨rfl, rfl⟩), toSM_a4, toSM_a4]
      refine (mk21_iff h2 fun ha _ ↦ congrArg (1 + ·) ha).trans
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun u ↦ ?_)
      rw [show (β₂ + (1 + α₁) + α₁) * u = (1 + β₂) * u by ring2]
    · refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨NonUnitalAlgEquiv.refl F _⟩⟩
      have h' := (low_iff h2 (.inr ⟨rfl, rfl⟩)).mp h; rw [toSM_a5, toSM_a5] at h'
      exact (mk20_one_imp h2 h').imp_right And.left
    · rename_i _ _ h _ _; exact no_1_0 h2 (toSM_a5 ..) (toSM_a6 ..)
        (h.imp_right fun ⟨ha1, _⟩ ↦ by rw [ha1]; ring2)
    (next => exact no_20_21 h2)
    · rename_i _ _ _ _ h'; exact sym (no_1_0 h2 (toSM_a5 ..) (toSM_a6 ..)
        (h'.imp_right fun ⟨ha1, _⟩ ↦ by rw [ha1]; ring2))
    · rw [low_iff h2 (.inr ⟨rfl, rfl⟩), toSM_a6, toSM_a6]
      exact (mk20_zero_iff h2 fun ha _ ↦ ha).trans
        ⟨fun ⟨ha, _, h⟩ ↦ ⟨ha, h⟩, fun ⟨ha, h⟩ ↦ ⟨ha, congrArg (1 + ·) ha, h⟩⟩
    (next => exact no_20_21 h2); (next => exact sym (no_20_21 h2))
    (next => exact sym (no_20_21 h2))
    · rw [low_iff h2 (.inr ⟨rfl, rfl⟩), toSM_a7, toSM_a7]
      exact (mk21_iff h2 fun ha _ ↦ ha).trans ⟨fun ⟨ha, _, u, hu⟩ ↦ ⟨ha, u, by lc2 hu⟩,
        fun ⟨ha, u, hu⟩ ↦ ⟨ha, congrArg (1 + ·) ha, u, by lc2 hu⟩⟩
    (next => exact a8_iff h2 _ _); (next => exact a8_a9_iff h2 _ _)
    (next => exact a8_a10_iff h2 _ _); (next => exact a8_a11_iff h2 _ _)
    (next => exact sym (a8_a9_iff h2 _ _)); (next => exact a9_iff h2 _ _)
    (next => exact a9_a10_iff h2 _ _); (next => exact not_iff fun ⟨e⟩ ↦ not_a9_a11 h2 e)
    (next => exact sym (a8_a10_iff h2 _ _)); (next => exact sym (a9_a10_iff h2 _ _))
    (next => exact a10_iff h2 _ _); (next => exact not_iff fun ⟨e⟩ ↦ not_a10_a11 h2 e)
    (next => exact sym (a8_a11_iff h2 _ _)); (next => exact not_iff fun ⟨e⟩ ↦ not_a9_a11 h2 e.symm)
    (next => exact not_iff fun ⟨e⟩ ↦ not_a10_a11 h2 e.symm); (next => exact a11_iff h2 _ _)
  · refine iff_of_false (fun ⟨e⟩ ↦ hst (stratumIdx_eq_of_algEquiv h2 e)) ?_
    cases c₁ <;> cases c₂ <;> first | exact absurd rfl hst | exact id

/-- Exact isomorphism criterion between $A_{8,2}(\beta_1)$ and $A_{10,2}(\beta'_1)$ in
characteristic `2` (including the Artin–Schreier shift `+ a + a ^ 2`). -/
theorem nonempty_algEquiv_algA8Char2_algA10Char2_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA8Char2 β₁).Alg ≃ₙₐ[F] (algA10Char2 β'₁).Alg) ↔
      ∃ s : F, s ≠ 0 ∧ s ≠ 1 ∧ β₁ = s ^ 3 + s ∧ ∃ a : F, β'₁ = (1 + s) * s⁻¹ + a + a ^ 2 := by
  rw [← toStructMatrix_a8, ← toStructMatrix_a10]
  exact nonempty_algEquiv_iff_sameClass h2 (.a8 β₁) (.a10 β'₁)

/-- Theorem 2.6 (`SameClass → Nonempty (_ ≃ₙₐ[F] _)`). -/
theorem algEquiv_of_sameClass (h2 : (2 : F) = 0) {c₁ c₂ : ClassFormCharTwo F}
    (h : c₁.SameClass c₂) : Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) :=
  (nonempty_algEquiv_iff_sameClass h2 c₁ c₂).mpr h
/-- Theorem 2.6 (`(_ ≃ₙₐ[F] _) → SameClass`). -/
theorem sameClass_of_algEquiv (h2 : (2 : F) = 0) {c₁ c₂ : ClassFormCharTwo F}
    (e : c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) : c₁.SameClass c₂ :=
  (nonempty_algEquiv_iff_sameClass h2 c₁ c₂).mp ⟨e⟩
/-- Reflexivity of `ClassFormCharTwo.SameClass`. -/
@[simp] theorem sameClass_refl (c : ClassFormCharTwo F) : c.SameClass c := by
  cases c; all_goals first
    | exact ⟨rfl, rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | exact Or.inl rfl
    | exact ⟨rfl, rfl, 1, one_ne_zero, by ring⟩ | exact ⟨rfl, 1, one_ne_zero, by ring⟩
    | exact Or.inl ⟨1, one_ne_zero, by ring⟩ | exact ⟨0, 1, one_ne_zero, by ring⟩
    | exact ⟨rfl, rfl, 0, by ring⟩ | exact ⟨rfl, 0, by ring⟩ | exact ⟨0, by ring⟩
/-- Symmetry of `ClassFormCharTwo.SameClass` in characteristic `2`. -/
theorem sameClass_symm (h2 : (2 : F) = 0) {c₁ c₂ : ClassFormCharTwo F} (h : c₁.SameClass c₂) :
    c₂.SameClass c₁ := let ⟨e⟩ := algEquiv_of_sameClass h2 h; sameClass_of_algEquiv h2 e.symm
/-- Transitivity of `ClassFormCharTwo.SameClass` in characteristic `2`. -/
theorem sameClass_trans (h2 : (2 : F) = 0) {c₁ c₂ c₃ : ClassFormCharTwo F}
    (h₁₂ : c₁.SameClass c₂) (h₂₃ : c₂.SameClass c₃) : c₁.SameClass c₃ :=
  let ⟨e₁⟩ := algEquiv_of_sameClass h2 h₁₂; let ⟨e₂⟩ := algEquiv_of_sameClass h2 h₂₃
  sameClass_of_algEquiv h2 (e₁.trans e₂)
/-- `ClassFormCharTwo.SameClass` is an equivalence relation when `(2 : F) = 0`. -/
theorem equivalence_sameClass (h2 : (2 : F) = 0) : Equivalence (SameClass (F := F)) :=
  ⟨sameClass_refl, sameClass_symm h2, sameClass_trans h2⟩
end SameClassProof
end ClassFormCharTwo

/-! ### 4. Abstract two-dimensional classification and Erratum 2 counterexample -/

section AbstractAndErratum
/-- Theorem 2.6 for abstract two-dimensional algebras (existence). -/
theorem exists_algEquiv_classFormCharTwo {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) = 0) (hdim : Module.finrank F A = 2) (hmul : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : ClassFormCharTwo F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) := by
  obtain ⟨M, ⟨e₁⟩⟩ := exists_algEquiv_structMatrix hdim
  obtain ⟨c, ⟨e₂⟩⟩ := exists_algEquiv_structMatrix_classFormCharTwo h2 M
    ((NonAssocAlgebra.isNonZeroMul_congr e₁).mp hmul)
  exact ⟨c, ⟨e₁.trans e₂⟩⟩
/-- Complete Theorem 2.6 (existence and `SameClass`-uniqueness) for abstract 2D algebras. -/
theorem exists_algEquiv_and_unique_classFormCharTwo {F A : Type*} [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) = 0) (hdim : Module.finrank F A = 2) (hmul : NonAssocAlgebra.IsNonZeroMul A) :
    (∃ c : ClassFormCharTwo F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg)) ∧
      ∀ c₁ c₂ : ClassFormCharTwo F, Nonempty (A ≃ₙₐ[F] c₁.toStructMatrix.Alg) →
        Nonempty (A ≃ₙₐ[F] c₂.toStructMatrix.Alg) → c₁.SameClass c₂ :=
  ⟨exists_algEquiv_classFormCharTwo h2 hdim hmul,
    fun _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ ClassFormCharTwo.sameClass_of_algEquiv h2 (e₁.symm.trans e₂)⟩
/-- Erratum 2 counterexample (Theorem 2.6, line 293) over `AlgebraicClosure (ZMod 2)`:
`algA8Char2 1` and `algA10Char2 0` are isomorphic, yet the unshifted condition
`0 = (1 + s) / s` with `s ≠ 0, 1` and `1 = s ^ 3 + s` has no solution. -/
theorem erratum2_algA8_one_algA10_zero :
    Nonempty ((algA8Char2 (1 : AlgebraicClosure (ZMod 2))).Alg ≃ₙₐ[AlgebraicClosure (ZMod 2)]
      (algA10Char2 (0 : AlgebraicClosure (ZMod 2))).Alg) ∧
    ¬ ∃ s : AlgebraicClosure (ZMod 2), s ≠ 0 ∧ s ≠ 1 ∧
      (1 : AlgebraicClosure (ZMod 2)) = s ^ 3 + s ∧
      (0 : AlgebraicClosure (ZMod 2)) = (1 + s) / s := by
  let K := AlgebraicClosure (ZMod 2)
  have h2 : (2 : K) = 0 := by rw [← map_ofNat (algebraMap (ZMod 2) K) 2]; exact map_zero _
  have := charTwo h2; refine ⟨?_, fun ⟨s, hs0, hs1, _, hdiv⟩ ↦
    hs1 (char2_eq h2 ((div_eq_zero_iff.mp hdiv.symm).resolve_right hs0)).symm⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.isCubicClosedField K 1 0 1 1 one_ne_zero
  have hs_eq : (1 : K) = s ^ 3 + s := by lc2 hs
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_eq
  have hs1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs_eq
  obtain ⟨a, ha⟩ := (IsAlgClosed.isQuadClosedField K).exists_sq_add_self_eq ((1 + s) * s⁻¹)
  exact (ClassFormCharTwo.nonempty_algEquiv_iff_sameClass h2 (.a8 1) (.a10 0)).mpr
    ⟨s, hs0, hs1, hs_eq, a, by lc2 ha⟩
end AbstractAndErratum
end Papers.arxiv_2409_08814
