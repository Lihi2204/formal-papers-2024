/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "3-Heisenberg-Robertson-Schrodinger Uncertainty Principle", arXiv:2412.10396 (v1),
   https://arxiv.org/abs/2412.10396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10396.Defs

/-!
# 3-Heisenberg-Robertson-Schrodinger Uncertainty Principle

This module formalizes Theorem 2.7 (the main theorem) of
`HEISENBERG.tex`, including the triple-operator intersection domain
`D(ABC) ∩ D(ACB) ∩ D(BAC) ∩ D(BCA) ∩ D(CAB) ∩ D(CBA)`, the trilinear expansion of
`⟪Ax - ax, Bx - bx, Cx - cx⟫₃`, the 3-term AM-GM inequality, and the full 3-HRS inequality chain.

## Main declarations

* `Papers.«arxiv-2412.10396».TripleOperatorDomain`: Membership of `x` in the intersection
  `D(ABC) ∩ D(ACB) ∩ D(BAC) ∩ D(BCA) ∩ D(CAB) ∩ D(CBA)` for three partially defined operators.
* `Papers.«arxiv-2412.10396».threeInner_centered_expansion`: Exact trilinear identity
  `⟪Ax - ax, Bx - bx, Cx - cx⟫₃ = ⟪(ABC - aBC - bAC - cAB)x, x, x⟫₃ + 2abc`.
* `Papers.«arxiv-2412.10396».three_heisenberg_robertson_schrodinger`: Theorem 2.7 in
  `HEISENBERG.tex`.

## Source correspondence

* `three_heisenberg_robertson_schrodinger`: Theorem 2.7 (and Inequality (1) in the Abstract) in
  `HEISENBERG.tex` (arXiv:2412.10396v1).
-/

public section

namespace Papers.arxiv_2412_10396

section MainTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ThreeProductSpace X]

/-- Membership of `x : X` in the six-fold triple-operator intersection domain
`D(ABC) ∩ D(ACB) ∩ D(BAC) ∩ D(BCA) ∩ D(CAB) ∩ D(CBA)` for partially defined operators
`A, B, C : X →ₗ.[ℝ] X`. -/
structure TripleOperatorDomain (A B C : X →ₗ.[ℝ] X) (x : X) : Prop where
  /-- `x ∈ D(A)`. -/
  mem_A : x ∈ A.domain
  /-- `x ∈ D(B)`. -/
  mem_B : x ∈ B.domain
  /-- `x ∈ D(C)`. -/
  mem_C : x ∈ C.domain
  /-- `Cx ∈ D(B)` (for `D(BC)` and `D(ABC)`). -/
  mem_BC : C ⟨x, mem_C⟩ ∈ B.domain
  /-- `Bx ∈ D(C)` (for `D(CB)` and `D(ACB)`). -/
  mem_CB : B ⟨x, mem_B⟩ ∈ C.domain
  /-- `Cx ∈ D(A)` (for `D(AC)` and `D(BAC)`). -/
  mem_AC : C ⟨x, mem_C⟩ ∈ A.domain
  /-- `Ax ∈ D(C)` (for `D(CA)` and `D(BCA)`). -/
  mem_CA : A ⟨x, mem_A⟩ ∈ C.domain
  /-- `Bx ∈ D(A)` (for `D(AB)` and `D(CAB)`). -/
  mem_AB : B ⟨x, mem_B⟩ ∈ A.domain
  /-- `Ax ∈ D(B)` (for `D(BA)` and `D(CBA)`). -/
  mem_BA : A ⟨x, mem_A⟩ ∈ B.domain
  /-- `BCx ∈ D(A)` (`x ∈ D(ABC)`). -/
  mem_ABC : B ⟨C ⟨x, mem_C⟩, mem_BC⟩ ∈ A.domain
  /-- `CBx ∈ D(A)` (`x ∈ D(ACB)`). -/
  mem_ACB : C ⟨B ⟨x, mem_B⟩, mem_CB⟩ ∈ A.domain
  /-- `ACx ∈ D(B)` (`x ∈ D(BAC)`). -/
  mem_BAC : A ⟨C ⟨x, mem_C⟩, mem_AC⟩ ∈ B.domain
  /-- `CAx ∈ D(B)` (`x ∈ D(BCA)`). -/
  mem_BCA : C ⟨A ⟨x, mem_A⟩, mem_CA⟩ ∈ B.domain
  /-- `ABx ∈ D(C)` (`x ∈ D(CAB)`). -/
  mem_CAB : A ⟨B ⟨x, mem_B⟩, mem_AB⟩ ∈ C.domain
  /-- `BAx ∈ D(C)` (`x ∈ D(CBA)`). -/
  mem_CBA : B ⟨A ⟨x, mem_A⟩, mem_BA⟩ ∈ C.domain

omit [ThreeProductSpace X] in
/-- Every vector `x : X` belongs to `TripleOperatorDomain` for everywhere-defined operators
`T₁.toPMap ⊤`, `T₂.toPMap ⊤`, `T₃.toPMap ⊤`. -/
theorem tripleOperatorDomain_toPMap_top (T₁ T₂ T₃ : X →ₗ[ℝ] X) (x : X) :
    TripleOperatorDomain (T₁.toPMap ⊤) (T₂.toPMap ⊤) (T₃.toPMap ⊤) x where
  mem_A := trivial
  mem_B := trivial
  mem_C := trivial
  mem_BC := trivial
  mem_CB := trivial
  mem_AC := trivial
  mem_CA := trivial
  mem_AB := trivial
  mem_BA := trivial
  mem_ABC := trivial
  mem_ACB := trivial
  mem_BAC := trivial
  mem_BCA := trivial
  mem_CAB := trivial
  mem_CBA := trivial

private lemma am_gm_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u * v * w ≤ (1 / 27 : ℝ) * (u + v + w) ^ 3 := by
  have h1 : 0 ≤ (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by positivity
  have h2 : 0 ≤ u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by positivity
  linarith

private lemma threeInner_expand_sub (u₁ v₁ u₂ v₂ u₃ v₃ : X) :
    threeInner (u₁ - v₁) (u₂ - v₂) (u₃ - v₃) =
      threeInner u₁ u₂ u₃ - threeInner v₁ u₂ u₃ - threeInner u₁ v₂ u₃ -
        threeInner u₁ u₂ v₃ + threeInner v₁ v₂ u₃ + threeInner u₁ v₂ v₃ +
        threeInner v₁ u₂ v₃ - threeInner v₁ v₂ v₃ := by
  simp only [threeInner_sub_left, threeInner_sub_mid, threeInner_sub_right]
  ring

/-- Core trilinear identity in the proof of Theorem 2.7: for 3-self-adjoint operators
`A, B : X →ₗ.[ℝ] X`, a third operator `C : X →ₗ.[ℝ] X`, and `x` in the triple-operator domain
with `⟪x, x, x⟫₃ = 1`, setting `a = ⟪Ax, x, x⟫₃`, `b = ⟪Bx, x, x⟫₃`, `c = ⟪Cx, x, x⟫₃`, we have
`⟪Ax - ax, Bx - bx, Cx - cx⟫₃ = ⟪(ABC - aBC - bAC - cAB)x, x, x⟫₃ + 2abc`. -/
theorem threeInner_centered_expansion {A B C : X →ₗ.[ℝ] X}
    (hA : IsThreeSelfAdjoint A) (hB : IsThreeSelfAdjoint B)
    {x : X} (hx : TripleOperatorDomain A B C x) (hx1 : threeInner x x x = 1) :
    let ax := A ⟨x, hx.mem_A⟩
    let bx := B ⟨x, hx.mem_B⟩
    let cx := C ⟨x, hx.mem_C⟩
    let abx := A ⟨bx, hx.mem_AB⟩
    let acx := A ⟨cx, hx.mem_AC⟩
    let bcx := B ⟨cx, hx.mem_BC⟩
    let abcx := A ⟨bcx, hx.mem_ABC⟩
    let a := threeInner ax x x
    let b := threeInner bx x x
    let c := threeInner cx x x
    threeInner (ax - a • x) (bx - b • x) (cx - c • x) =
      threeInner (abcx - a • bcx - b • acx - c • abx) x x + 2 * a * b * c := by
  intro ax bx cx abx acx bcx abcx a b c
  have h1 : threeInner ax bx cx = threeInner abcx x x := by
    calc
      threeInner ax bx cx = threeInner ax x bcx :=
        hB.apply_mid_eq_right ⟨ax, hx.mem_BA⟩ ⟨x, hx.mem_B⟩ ⟨cx, hx.mem_BC⟩
      _ = threeInner x x abcx :=
        hA.apply_left_eq_right ⟨x, hx.mem_A⟩ ⟨x, hx.mem_A⟩ ⟨bcx, hx.mem_ABC⟩
      _ = threeInner abcx x x := threeInner_swap_outer _ _ _
  have h2 : threeInner x bx cx = threeInner bcx x x := by
    calc
      threeInner x bx cx = threeInner x x bcx :=
        hB.apply_mid_eq_right ⟨x, hx.mem_B⟩ ⟨x, hx.mem_B⟩ ⟨cx, hx.mem_BC⟩
      _ = threeInner bcx x x := threeInner_swap_outer _ _ _
  have h3 : threeInner ax x cx = threeInner acx x x := by
    calc
      threeInner ax x cx = threeInner x x acx :=
        hA.apply_left_eq_right ⟨x, hx.mem_A⟩ ⟨x, hx.mem_A⟩ ⟨cx, hx.mem_AC⟩
      _ = threeInner acx x x := threeInner_swap_outer _ _ _
  have h4 : threeInner ax bx x = threeInner abx x x := by
    calc
      threeInner ax bx x = threeInner x abx x :=
        hA.apply_left_eq_mid ⟨x, hx.mem_A⟩ ⟨bx, hx.mem_AB⟩ ⟨x, hx.mem_A⟩
      _ = threeInner abx x x := threeInner_swap_left _ _ _
  have h5 : threeInner x x cx = c := threeInner_swap_outer _ _ _
  have h6 : threeInner x bx x = b := threeInner_swap_left _ _ _
  rw [threeInner_expand_sub]
  simp only [threeInner_smul_left, threeInner_smul_mid, threeInner_smul_right,
    threeInner_sub_left]
  rw [h1, h2, h3, h4, h5, h6, hx1]
  have ha : threeInner ax x x = a := rfl
  rw [ha]
  ring

/-- **3-Heisenberg-Robertson-Schrodinger Uncertainty Principle** (Theorem 2.7 of
`HEISENBERG.tex`):
Let `X` be a 3-product space and `A, B, C : X →ₗ.[ℝ] X` be possibly unbounded 3-self-adjoint
operators. Then for all `x ∈ D(ABC) ∩ D(ACB) ∩ D(BAC) ∩ D(BCA) ∩ D(CAB) ∩ D(CBA)` with
`⟪x, x, x⟫₃ = 1`, setting `a = ⟪Ax, x, x⟫₃`, `b = ⟪Bx, x, x⟫₃`, `c = ⟪Cx, x, x⟫₃`, we have
```
  |⟪(ABC - aBC - bAC - cAB)x, x, x⟫₃ + 2abc|
    ≤ Δ_x(3, A) Δ_x(3, B) Δ_x(3, C)
    ≤ (1 / 27) (Δ_x(3, A) + Δ_x(3, B) + Δ_x(3, C))^3.
``` -/
theorem three_heisenberg_robertson_schrodinger {A B C : X →ₗ.[ℝ] X}
    (hA : IsThreeSelfAdjoint A) (hB : IsThreeSelfAdjoint B) (_hC : IsThreeSelfAdjoint C)
    {x : X} (hx : TripleOperatorDomain A B C x) (hx1 : threeInner x x x = 1) :
    let ax := A ⟨x, hx.mem_A⟩
    let bx := B ⟨x, hx.mem_B⟩
    let cx := C ⟨x, hx.mem_C⟩
    let abx := A ⟨bx, hx.mem_AB⟩
    let acx := A ⟨cx, hx.mem_AC⟩
    let bcx := B ⟨cx, hx.mem_BC⟩
    let abcx := A ⟨bcx, hx.mem_ABC⟩
    let a := threeInner ax x x
    let b := threeInner bx x x
    let c := threeInner cx x x
    let dA := threeUncertainty A x hx.mem_A
    let dB := threeUncertainty B x hx.mem_B
    let dC := threeUncertainty C x hx.mem_C
    |threeInner (abcx - a • bcx - b • acx - c • abx) x x + 2 * a * b * c| ≤
        dA * dB * dC ∧
      dA * dB * dC ≤ (1 / 27 : ℝ) * (dA + dB + dC) ^ 3 := by
  intro ax bx cx abx acx bcx abcx a b c dA dB dC
  refine ⟨?_, ?_⟩
  · have hexp := threeInner_centered_expansion hA hB hx hx1
    have hnorm := abs_threeInner_le (ax - a • x) (bx - b • x) (cx - c • x)
    rw [hexp] at hnorm
    exact hnorm
  · exact am_gm_three
      (threeUncertainty_nonneg A x hx.mem_A)
      (threeUncertainty_nonneg B x hx.mem_B)
      (threeUncertainty_nonneg C x hx.mem_C)

end MainTheorem

end Papers.arxiv_2412_10396
