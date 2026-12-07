module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Zsuzsa Weiner, "Points
   below a parabola in affine planes of prime order", arXiv:2411.19202,
   https://arxiv.org/abs/2411.19202, DOI: https://doi.org/10.36045/j.bbms.241203. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Plane Directions, Projection Functions, and the Kiss–Somlai Construction

This module formalizes Section 1 (`\section{Introduction}`) of Sam Adriaensen and Zsuzsa Weiner,
"Points below a parabola in affine planes of prime order" (`arXiv:2411.19202v2`).

## Main declarations

- `affineLine`: lines of `AG(2, q)` on `F × F` indexed by direction `d : Option F` (`some d` for
  slope `(d)` and `none` for direction `(\infty)`) and intercept `b : F`.
- `determinesDirection`: predicate stating that a point set `S : Finset (F × F)` contains two
  distinct points spanning a line in direction `d`.
- `projFn`: the projection function counting points of `S` on each line in direction `d`.
- `IsEquidistributed` / `IsSpecialDirection`: equidistributed and special directions of `S`.
- `kissSomlaiSet`: the Kiss–Somlai point set `{(x, y) ∈ 𝔽_p² | y < x}` of size `p(p - 1)/2`.
- `kissSomlai_special_directions`: proof that for prime `p > 2`, the special directions of
  `kissSomlaiSet p` are precisely `(0)`, `(1)`, and `(\infty)`.
- `KissSomlaiThreeSpecialDirectionsClassification`: literal statement of the second sentence of
  Result 1.1 without the standing `p ∣ S.card` hypothesis (refuted at `p = 5` in `Errata.lean`;
  the sharp `p ∣ S.card` classification is proved in `KissSomlaiClassification.lean`).

## Source correspondence

- `affineLine`, `determinesDirection`: Section 1 (`main.tex` lines 152–163).
- `IsEquidistributed`, `IsSpecialDirection`: Section 1 (`main.tex` lines 164–169).
- `kissSomlaiSet`, `card_kissSomlaiSet`, `kissSomlai_special_directions`,
  `KissSomlaiThreeSpecialDirectionsClassification`: Result 1.1 (`main.tex` lines 173–187).
- `projFn`: Definition 1.2 (`main.tex` lines 197–199).
-/

@[expose] public section

namespace Papers.arxiv_2411_19202

section AffineLines

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The affine line in `AG(2, q)` on `F × F` with direction `d : Option F` and parameter `b : F`:
for `some d` it is the line `Y = d * X + b`, and for `none` (direction `(\infty)`) it is the
vertical line `X + b = 0`. -/
def affineLine (d : Option F) (b : F) : Finset (F × F) :=
  match d with
  | some m => Finset.univ.filter fun P : F × F ↦ P.2 = m * P.1 + b
  | none => Finset.univ.filter fun P : F × F ↦ P.1 + b = 0

/-- Membership in an affine line of finite slope `some m`. -/
@[simp, grind =]
theorem mem_affineLine_some (m b : F) (P : F × F) :
    P ∈ affineLine (some m) b ↔ P.2 = m * P.1 + b := by
  simp [affineLine]

/-- Membership in a vertical affine line of direction `none`. -/
@[simp, grind =]
theorem mem_affineLine_none (b : F) (P : F × F) :
    P ∈ affineLine none b ↔ P.1 + b = 0 := by
  simp [affineLine]

/-- Explicit parameterization of a line of finite slope `some m`. -/
theorem affineLine_some_eq_image (m b : F) :
    affineLine (some m) b = Finset.univ.image fun x : F ↦ (x, m * x + b) := by
  ext ⟨x, y⟩
  simp only [mem_affineLine_some, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨x, rfl, h.symm⟩
  · rintro ⟨x', rfl, rfl⟩
    rfl

/-- Explicit parameterization of a vertical line of direction `none`. -/
theorem affineLine_none_eq_image (b : F) :
    affineLine none b = Finset.univ.image fun y : F ↦ (-b, y) := by
  ext ⟨x, y⟩
  simp only [mem_affineLine_none, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨y, ?_, rfl⟩
    exact (eq_neg_of_add_eq_zero_left h).symm
  · rintro ⟨y', rfl, rfl⟩
    exact neg_add_cancel b

/-- Every affine line in `AG(2, q)` contains exactly `q = Fintype.card F` points. -/
@[simp]
theorem card_affineLine (d : Option F) (b : F) :
    (affineLine d b).card = Fintype.card F := by
  cases d with
  | some m =>
    rw [affineLine_some_eq_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  | none =>
    rw [affineLine_none_eq_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ]

/-- Every affine line in `AG(2, q)` is nonempty. -/
theorem affineLine_nonempty (d : Option F) (b : F) :
    (affineLine d b).Nonempty := by
  rw [← Finset.card_pos, card_affineLine]
  exact Fintype.card_pos

/-- Distinct parallel lines in `AG(2, q)` are disjoint. -/
theorem disjoint_affineLine {d : Option F} {b₁ b₂ : F} (hb : b₁ ≠ b₂) :
    Disjoint (affineLine d b₁) (affineLine d b₂) := by
  rw [Finset.disjoint_left]
  intro P h₁ h₂
  cases d with
  | some m =>
    rw [mem_affineLine_some] at h₁ h₂
    exact hb (add_left_cancel (h₁.symm.trans h₂))
  | none =>
    rw [mem_affineLine_none] at h₁ h₂
    exact hb (add_left_cancel (h₁.trans h₂.symm))

/-- Parallel lines in `AG(2, q)` coincide if and only if their parameters are equal. -/
@[simp]
theorem affineLine_inj (d : Option F) (b₁ b₂ : F) :
    affineLine d b₁ = affineLine d b₂ ↔ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hb
  obtain ⟨P, hP⟩ := affineLine_nonempty d b₁
  exact Finset.disjoint_left.mp (disjoint_affineLine hb) hP (h ▸ hP)

/-- The parallel class of lines in direction `d` partitions `F × F`. -/
theorem biUnion_affineLine (d : Option F) :
    Finset.univ.biUnion (affineLine d) = (Finset.univ : Finset (F × F)) := by
  ext P
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  cases d with
  | some m =>
    refine ⟨P.2 - m * P.1, ?_⟩
    rw [mem_affineLine_some]
    ring
  | none =>
    refine ⟨-P.1, ?_⟩
    rw [mem_affineLine_none]
    exact add_neg_cancel P.1

/-- Two distinct points in `AG(2, q)` lie on a unique affine line. -/
theorem existsUnique_affineLine_of_ne {P Q : F × F} (hPQ : P ≠ Q) :
    ∃! l : Option F × F, P ∈ affineLine l.1 l.2 ∧ Q ∈ affineLine l.1 l.2 := by
  by_cases hx : P.1 = Q.1
  · have hy : P.2 ≠ Q.2 := fun hy ↦ hPQ (Prod.ext hx hy)
    refine ⟨(none, -P.1), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_affineLine_none]
      exact add_neg_cancel P.1
    · rw [mem_affineLine_none, ← hx]
      exact add_neg_cancel P.1
    · rintro ⟨d, b⟩ ⟨hP, hQ⟩
      cases d with
      | some m =>
        rw [mem_affineLine_some] at hP hQ
        exact absurd (hP.trans (hx ▸ hQ.symm)) hy
      | none =>
        rw [mem_affineLine_none] at hP
        ext
        · rfl
        · exact eq_neg_of_add_eq_zero_right hP
  · have hdx : Q.1 - P.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    let m : F := (Q.2 - P.2) * (Q.1 - P.1)⁻¹
    let b : F := P.2 - m * P.1
    refine ⟨(some m, b), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_affineLine_some]
      dsimp [b]
      ring
    · rw [mem_affineLine_some]
      dsimp [b, m]
      have hmul : (Q.2 - P.2) * (Q.1 - P.1)⁻¹ * Q.1 +
          (P.2 - (Q.2 - P.2) * (Q.1 - P.1)⁻¹ * P.1) =
          (Q.2 - P.2) * ((Q.1 - P.1) * (Q.1 - P.1)⁻¹) + P.2 := by ring
      rw [hmul, mul_inv_cancel₀ hdx, mul_one, sub_add_cancel]
    · rintro ⟨d, b'⟩ ⟨hP, hQ⟩
      cases d with
      | none =>
        rw [mem_affineLine_none] at hP hQ
        exact absurd (add_right_cancel (hP.trans hQ.symm)) hx
      | some m' =>
        rw [mem_affineLine_some] at hP hQ
        have hm' : m' = m := by
          dsimp [m]
          have hsub : Q.2 - P.2 = m' * (Q.1 - P.1) := by
            rw [hQ, hP]
            ring
          rw [hsub, mul_assoc, mul_inv_cancel₀ hdx, mul_one]
        have hb' : b' = b := by
          dsimp [b]
          rw [← hm', hP]
          ring
        exact Prod.ext (congrArg some hm') hb'

/-- A point set `S` in `AG(2, q)` determines direction `d` if `S` contains two distinct points
spanning a line of direction `d`. -/
def determinesDirection (S : Finset (F × F)) (d : Option F) : Prop :=
  ∃ P ∈ S, ∃ Q ∈ S, P ≠ Q ∧ ∃ b : F, P ∈ affineLine d b ∧ Q ∈ affineLine d b

/-- By the pigeonhole principle, any point set of size strictly greater than `q` in `AG(2, q)`
determines every direction. -/
theorem determinesDirection_of_card_gt {S : Finset (F × F)} (hS : Fintype.card F < S.card)
    (d : Option F) : determinesDirection S d := by
  let f : F × F → F := fun P ↦
    match d with
    | some m => P.2 - m * P.1
    | none => -P.1
  have hmaps : ∀ P ∈ S, f P ∈ (Finset.univ : Finset F) := fun _ _ ↦ Finset.mem_univ _
  have hcard : (Finset.univ : Finset F).card < S.card := by simpa using hS
  obtain ⟨P, hPS, Q, hQS, hPQ, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨P, hPS, Q, hQS, hPQ, f P, ?_, ?_⟩
  · cases d with
    | some m =>
      rw [mem_affineLine_some]
      dsimp [f]
      ring
    | none =>
      rw [mem_affineLine_none]
      dsimp [f]
      exact add_neg_cancel P.1
  · rw [hf]
    cases d with
    | some m =>
      rw [mem_affineLine_some]
      dsimp [f]
      ring
    | none =>
      rw [mem_affineLine_none]
      dsimp [f]
      exact add_neg_cancel Q.1

end AffineLines

section AffineLinear

variable {F : Type*} [Field F]

private lemma affineEquiv_apply_prod (φ : (F × F) ≃ᵃ[F] (F × F)) (P : F × F) :
    φ P = (P.1 * (φ.linear (1, 0)).1 + P.2 * (φ.linear (0, 1)).1 + (φ (0, 0)).1,
           P.1 * (φ.linear (1, 0)).2 + P.2 * (φ.linear (0, 1)).2 + (φ (0, 0)).2) := by
  have hP : P = P.1 • ((1 : F), (0 : F)) + P.2 • ((0 : F), (1 : F)) := by
    ext <;> simp
  have hmap : φ P = φ.linear P + φ (0, 0) := by
    have h := φ.map_vadd (0, 0) P
    have hp0 : P +ᵥ ((0 : F), (0 : F)) = P := Prod.ext (add_zero P.1) (add_zero P.2)
    rw [hp0] at h
    exact h
  rw [hmap, hP, map_add, map_smul, map_smul]
  ext <;> simp

private lemma affineEquiv_coeff_ne_zero (φ : (F × F) ≃ᵃ[F] (F × F)) {α β : F}
    (hαβ : α ≠ 0 ∨ β ≠ 0) :
    α * (φ.linear (1, 0)).1 + β * (φ.linear (1, 0)).2 ≠ 0 ∨
      α * (φ.linear (0, 1)).1 + β * (φ.linear (0, 1)).2 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h₁, h₂⟩ := h
  have hlin : ∀ v : F × F, α * (φ.linear v).1 + β * (φ.linear v).2 = 0 := by
    intro v
    have hv : v = v.1 • ((1 : F), (0 : F)) + v.2 • ((0 : F), (1 : F)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc
      α * (v.1 * (φ.linear (1, 0)).1 + v.2 * (φ.linear (0, 1)).1) +
          β * (v.1 * (φ.linear (1, 0)).2 + v.2 * (φ.linear (0, 1)).2)
        = v.1 * (α * (φ.linear (1, 0)).1 + β * (φ.linear (1, 0)).2) +
          v.2 * (α * (φ.linear (0, 1)).1 + β * (φ.linear (0, 1)).2) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  have h1 := hlin (φ.linear.symm (1, 0))
  have h2 := hlin (φ.linear.symm (0, 1))
  simp only [LinearEquiv.apply_symm_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  rcases hαβ with hα | hβ
  · exact hα h1
  · exact hβ h2

end AffineLinear

section AffineMaps

variable {F : Type*} [Field F] [DecidableEq F]

/-- Action of an affine equivalence `φ : (F × F) ≃ᵃ[F] (F × F)` on directions of `AG(2, q)`. -/
def affineEquivDir (φ : (F × F) ≃ᵃ[F] (F × F)) (d : Option F) : Option F :=
  let w₁ := φ.linear (1, 0)
  let w₂ := φ.linear (0, 1)
  let α := match d with | some m => -m | none => 1
  let β := match d with | some _ => 1 | none => 0
  let α' := α * w₁.1 + β * w₁.2
  let β' := α * w₂.1 + β * w₂.2
  if β' = 0 then none else some (-α' * β'⁻¹)

/-- Definitional unfolding of `affineEquivDir`. -/
theorem affineEquivDir_def (φ : (F × F) ≃ᵃ[F] (F × F)) (d : Option F) :
    affineEquivDir φ d =
      let w₁ := φ.linear (1, 0)
      let w₂ := φ.linear (0, 1)
      let α := match d with | some m => -m | none => 1
      let β := match d with | some _ => 1 | none => 0
      let α' := α * w₁.1 + β * w₁.2
      let β' := α * w₂.1 + β * w₂.2
      if β' = 0 then none else some (-α' * β'⁻¹) :=
  rfl

/-- Action of an affine equivalence `φ : (F × F) ≃ᵃ[F] (F × F)` on line parameters of `AG(2, q)`,
matching `affineEquivDir`. -/
def affineEquivIntercept (φ : (F × F) ≃ᵃ[F] (F × F)) (d : Option F) (b : F) : F :=
  let w₁ := φ.linear (1, 0)
  let w₂ := φ.linear (0, 1)
  let t := φ (0, 0)
  let α := match d with | some m => -m | none => 1
  let β := match d with | some _ => 1 | none => 0
  let γ := match d with | some _ => -b | none => b
  let α' := α * w₁.1 + β * w₁.2
  let β' := α * w₂.1 + β * w₂.2
  let γ' := α * t.1 + β * t.2 + γ
  if β' = 0 then γ' * α'⁻¹ else -γ' * β'⁻¹

/-- `affineEquivIntercept φ d` is a bijection on `F`. -/
theorem affineEquivIntercept_bijective (φ : (F × F) ≃ᵃ[F] (F × F)) (d : Option F) :
    Function.Bijective (affineEquivIntercept φ d) := by
  set w₁ := φ.linear (1, 0)
  set w₂ := φ.linear (0, 1)
  set t := φ (0, 0)
  let α : F := match d with | some m => -m | none => 1
  let β : F := match d with | some _ => 1 | none => 0
  let s : F := match d with | some _ => -1 | none => 1
  let c₀ : F := α * t.1 + β * t.2
  let α' : F := α * w₁.1 + β * w₁.2
  let β' : F := α * w₂.1 + β * w₂.2
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    cases d <;> simp [α, β]
  have hα'β' : α' ≠ 0 ∨ β' ≠ 0 := affineEquiv_coeff_ne_zero φ hαβ
  have hs : s ≠ 0 := by
    cases d <;> simp [s]
  by_cases hβ' : β' = 0
  · have hα' : α' ≠ 0 := by
      rcases hα'β' with h | h
      · exact h
      · exact absurd hβ' h
    have hform : ∀ b : F, affineEquivIntercept φ d b = (c₀ + s * b) * α'⁻¹ := by
      intro b
      dsimp [affineEquivIntercept]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hβ' h)]
      cases d <;> dsimp [c₀, α', α, β, s] <;> ring
    refine ⟨fun b₁ b₂ h ↦ ?_, fun y ↦ ?_⟩
    · rw [hform, hform] at h
      have h1 : c₀ + s * b₁ = c₀ + s * b₂ := mul_right_cancel₀ (inv_ne_zero hα') h
      exact mul_left_cancel₀ hs (add_left_cancel h1)
    · refine ⟨(y * α' - c₀) * s⁻¹, ?_⟩
      rw [hform]
      calc
        (c₀ + s * ((y * α' - c₀) * s⁻¹)) * α'⁻¹
          = (c₀ + (s * s⁻¹) * (y * α' - c₀)) * α'⁻¹ := by ring
        _ = (y * α') * α'⁻¹ := by rw [mul_inv_cancel₀ hs]; ring
        _ = y * (α' * α'⁻¹) := by ring
        _ = y := by rw [mul_inv_cancel₀ hα', mul_one]
  · have hform : ∀ b : F, affineEquivIntercept φ d b = -(c₀ + s * b) * β'⁻¹ := by
      intro b
      dsimp [affineEquivIntercept]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβ')]
      cases d <;> dsimp [c₀, β', α, β, s] <;> ring
    refine ⟨fun b₁ b₂ h ↦ ?_, fun y ↦ ?_⟩
    · rw [hform, hform] at h
      have h1 : -(c₀ + s * b₁) = -(c₀ + s * b₂) := mul_right_cancel₀ (inv_ne_zero hβ') h
      have h2 : c₀ + s * b₁ = c₀ + s * b₂ := neg_injective h1
      exact mul_left_cancel₀ hs (add_left_cancel h2)
    · refine ⟨(-y * β' - c₀) * s⁻¹, ?_⟩
      rw [hform]
      calc
        -(c₀ + s * ((-y * β' - c₀) * s⁻¹)) * β'⁻¹
          = -(c₀ + (s * s⁻¹) * (-y * β' - c₀)) * β'⁻¹ := by ring
        _ = (y * β') * β'⁻¹ := by rw [mul_inv_cancel₀ hs]; ring
        _ = y * (β' * β'⁻¹) := by ring
        _ = y := by rw [mul_inv_cancel₀ hβ', mul_one]

end AffineMaps

section Projection

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The projection function `pr_{S, d} : F → ℕ` of a point set `S` from direction `d`, mapping
`b : F` to the number of points of `S` on `affineLine d b`. -/
def projFn (S : Finset (F × F)) (d : Option F) (b : F) : ℕ :=
  (S.filter (· ∈ affineLine d b)).card

/-- Definitional unfolding of `projFn`. -/
theorem projFn_def (S : Finset (F × F)) (d : Option F) (b : F) :
    projFn S d b = (S.filter (· ∈ affineLine d b)).card :=
  rfl

/-- Evaluation of `projFn` in finite slope direction `some m`. -/
theorem projFn_some (S : Finset (F × F)) (m b : F) :
    projFn S (some m) b = (Finset.univ.filter fun x : F ↦ (x, m * x + b) ∈ S).card := by
  rw [projFn_def]
  refine Finset.card_bij (fun P _ ↦ P.1) (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ h ↦ ?_)
    (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, mem_affineLine_some] at hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hP.2]
    exact hP.1
  · simp only [Finset.mem_filter, mem_affineLine_some] at hP₁ hP₂
    exact Prod.ext h (hP₁.2.trans (h ▸ hP₂.2.symm))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨(x, m * x + b), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_affineLine_some, and_true]
    exact hx

/-- Evaluation of `projFn` in vertical direction `none`. -/
theorem projFn_none (S : Finset (F × F)) (b : F) :
    projFn S none b = (Finset.univ.filter fun y : F ↦ (-b, y) ∈ S).card := by
  rw [projFn_def]
  refine Finset.card_bij (fun P _ ↦ P.2) (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ h ↦ ?_)
    (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, mem_affineLine_none] at hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hx : P.1 = -b := eq_neg_of_add_eq_zero_left hP.2
    rw [← hx]
    exact hP.1
  · simp only [Finset.mem_filter, mem_affineLine_none] at hP₁ hP₂
    have hx₁ : P₁.1 = -b := eq_neg_of_add_eq_zero_left hP₁.2
    have hx₂ : P₂.1 = -b := eq_neg_of_add_eq_zero_left hP₂.2
    exact Prod.ext (hx₁.trans hx₂.symm) h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(-b, y), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_affineLine_none, neg_add_cancel, and_true]
    exact hy

/-- A point set determines direction `d` if and only if some line in direction `d` meets `S` in
at least two points. -/
theorem determinesDirection_iff_exists_two_le_projFn (S : Finset (F × F)) (d : Option F) :
    determinesDirection S d ↔ ∃ b : F, 2 ≤ projFn S d b := by
  constructor
  · rintro ⟨P, hPS, Q, hQS, hPQ, b, hPb, hQb⟩
    refine ⟨b, ?_⟩
    rw [projFn_def]
    change 1 < _
    rw [Finset.one_lt_card]
    exact ⟨P, Finset.mem_filter.mpr ⟨hPS, hPb⟩, Q, Finset.mem_filter.mpr ⟨hQS, hQb⟩, hPQ⟩
  · rintro ⟨b, hb⟩
    rw [projFn_def] at hb
    change 1 < _ at hb
    rw [Finset.one_lt_card] at hb
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hb
    rw [Finset.mem_filter] at hP hQ
    exact ⟨P, hP.1, Q, hQ.1, hPQ, b, hP.2, hQ.2⟩

/-- Every fiber count `projFn S d b` is at most `q = Fintype.card F`. -/
theorem projFn_le_card_field (S : Finset (F × F)) (d : Option F) (b : F) :
    projFn S d b ≤ Fintype.card F := by
  rw [projFn_def, ← card_affineLine d b]
  exact Finset.card_le_card fun P hP ↦ (Finset.mem_filter.mp hP).2

/-- Summing `projFn S d b` over all `b : F` yields the cardinality of `S`. -/
theorem sum_projFn_eq_card (S : Finset (F × F)) (d : Option F) :
    ∑ b : F, projFn S d b = S.card := by
  have hpart : S = Finset.univ.biUnion fun b : F ↦ S.filter (· ∈ affineLine d b) := by
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hP
      have hPu : P ∈ Finset.univ.biUnion (affineLine d) := by
        rw [biUnion_affineLine]
        exact Finset.mem_univ P
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hPu
      exact ⟨b, hP, hb⟩
    · rintro ⟨b, hP, _⟩
      exact hP
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset F)
      fun b ↦ S.filter (· ∈ affineLine d b) := by
    intro b₁ _ b₂ _ hb
    have hsub₁ : S.filter (· ∈ affineLine d b₁) ≤ affineLine d b₁ :=
      fun _ hP ↦ (Finset.mem_filter.mp hP).2
    have hsub₂ : S.filter (· ∈ affineLine d b₂) ≤ affineLine d b₂ :=
      fun _ hP ↦ (Finset.mem_filter.mp hP).2
    exact Disjoint.mono hsub₁ hsub₂ (disjoint_affineLine hb)
  calc
    ∑ b : F, projFn S d b = ∑ b : F, (S.filter (· ∈ affineLine d b)).card := rfl
    _ = (Finset.univ.biUnion fun b : F ↦ S.filter (· ∈ affineLine d b)).card :=
        (Finset.card_biUnion hdisj).symm
    _ = S.card := congrArg Finset.card hpart.symm

/-- The projection function of the complement `univ \ S` satisfies
`pr_{univ \ S, d}(b) = q - pr_{S, d}(b)`. -/
theorem projFn_compl (S : Finset (F × F)) (d : Option F) (b : F) :
    projFn (Finset.univ \ S) d b = Fintype.card F - projFn S d b := by
  have hsub : S.filter (· ∈ affineLine d b) ⊆ affineLine d b :=
    fun _ h ↦ (Finset.mem_filter.mp h).2
  have heq : (Finset.univ \ S).filter (· ∈ affineLine d b) =
      affineLine d b \ S.filter (· ∈ affineLine d b) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [projFn_def, heq, Finset.card_sdiff_of_subset hsub, card_affineLine, projFn_def]

/-- Preimage membership of an affine line under an affine equivalence `φ`. -/
theorem apply_mem_affineLine_iff (φ : (F × F) ≃ᵃ[F] (F × F)) (d : Option F) (b : F) (P : F × F) :
    φ P ∈ affineLine d b ↔ P ∈ affineLine (affineEquivDir φ d) (affineEquivIntercept φ d b) := by
  set w₁ := φ.linear (1, 0)
  set w₂ := φ.linear (0, 1)
  set t := φ (0, 0)
  let α : F := match d with | some m => -m | none => 1
  let β : F := match d with | some _ => 1 | none => 0
  let γ : F := match d with | some _ => -b | none => b
  let α' : F := α * w₁.1 + β * w₁.2
  let β' : F := α * w₂.1 + β * w₂.2
  let γ' : F := α * t.1 + β * t.2 + γ
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    cases d <;> simp [α, β]
  have hα'β' : α' ≠ 0 ∨ β' ≠ 0 := affineEquiv_coeff_ne_zero φ hαβ
  have hline : φ P ∈ affineLine d b ↔ α * (φ P).1 + β * (φ P).2 + γ = 0 := by
    cases d with
    | some m =>
      simp only [mem_affineLine_some, α, β, γ]
      constructor
      · intro h; rw [h]; ring
      · intro h; linear_combination h
    | none =>
      simp only [mem_affineLine_none, α, β, γ]
      constructor <;> intro h <;> linear_combination h
  have hpull : α * (φ P).1 + β * (φ P).2 + γ = α' * P.1 + β' * P.2 + γ' := by
    rw [affineEquiv_apply_prod]
    dsimp [α', β', γ', w₁, w₂, t]
    ring
  rw [hline, hpull]
  dsimp [affineEquivDir, affineEquivIntercept]
  change α' * P.1 + β' * P.2 + γ' = 0 ↔
    P ∈ affineLine (if β' = 0 then none else some (-α' * β'⁻¹))
      (if β' = 0 then γ' * α'⁻¹ else -γ' * β'⁻¹)
  split_ifs with hβ'
  · have hα' : α' ≠ 0 := by
      rcases hα'β' with h | h
      · exact h
      · exact absurd hβ' h
    rw [mem_affineLine_none, hβ', zero_mul, add_zero]
    constructor
    · intro h
      have h1 : P.1 * α' = -γ' := by linear_combination h
      calc
        P.1 + γ' * α'⁻¹ = P.1 * (α' * α'⁻¹) + γ' * α'⁻¹ := by rw [mul_inv_cancel₀ hα', mul_one]
        _ = (P.1 * α' + γ') * α'⁻¹ := by ring
        _ = 0 := by rw [h1, neg_add_cancel, zero_mul]
    · intro h
      have h1 : P.1 = -γ' * α'⁻¹ := by linear_combination h
      calc
        α' * P.1 + γ' = α' * (-γ' * α'⁻¹) + γ' := by rw [h1]
        _ = -(α' * α'⁻¹) * γ' + γ' := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hα']; ring
  · rw [mem_affineLine_some]
    constructor
    · intro h
      have h1 : β' * P.2 = -α' * P.1 - γ' := by linear_combination h
      calc
        P.2 = (β' * P.2) * β'⁻¹ := by
          rw [mul_comm β' P.2, mul_assoc, mul_inv_cancel₀ hβ', mul_one]
        _ = (-α' * P.1 - γ') * β'⁻¹ := by rw [h1]
        _ = -α' * β'⁻¹ * P.1 + -γ' * β'⁻¹ := by ring
    · intro h
      have h1 : β' * P.2 = -α' * P.1 - γ' := by
        calc
          β' * P.2 = β' * (-α' * β'⁻¹ * P.1 + -γ' * β'⁻¹) := by rw [h]
          _ = -(β' * β'⁻¹) * (α' * P.1) - (β' * β'⁻¹) * γ' := by ring
          _ = -α' * P.1 - γ' := by rw [mul_inv_cancel₀ hβ']; ring
      linear_combination h1

/-- Transformation law of `projFn` under an affine equivalence `φ : (F × F) ≃ᵃ[F] (F × F)`. -/
theorem projFn_image_affineEquiv (S : Finset (F × F)) (φ : (F × F) ≃ᵃ[F] (F × F))
    (d : Option F) (b : F) :
    projFn (S.image φ) d b = projFn S (affineEquivDir φ d) (affineEquivIntercept φ d b) := by
  rw [projFn_def, projFn_def]
  refine Finset.card_bij (fun Q _ ↦ φ.symm Q) (fun Q hQ ↦ ?_) (fun Q₁ _ Q₂ _ h ↦ ?_)
    (fun P hP ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_image] at hQ
    obtain ⟨⟨P, hPS, rfl⟩, hQl⟩ := hQ
    rw [AffineEquiv.symm_apply_apply, Finset.mem_filter]
    exact ⟨hPS, (apply_mem_affineLine_iff φ d b P).mp hQl⟩
  · exact φ.symm.injective h
  · simp only [Finset.mem_filter] at hP
    refine ⟨φ P, ?_, φ.symm_apply_apply P⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨P, hP.1, rfl⟩, (apply_mem_affineLine_iff φ d b P).mpr hP.2⟩

end Projection

section Equidistributed

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A direction `d` is equidistributed with respect to `S` if every line in direction `d`
intersects `S` in `⌊|S|/q⌋` or `⌈|S|/q⌉` points. -/
def IsEquidistributed (S : Finset (F × F)) (d : Option F) : Prop :=
  ∀ b : F, projFn S d b = S.card / Fintype.card F ∨
    projFn S d b = (S.card + Fintype.card F - 1) / Fintype.card F

/-- A direction `d` is a special direction of `S` if it is not equidistributed. -/
def IsSpecialDirection (S : Finset (F × F)) (d : Option F) : Prop :=
  ¬ IsEquidistributed S d

/-- Definitional unfolding of `IsEquidistributed`. -/
theorem isEquidistributed_def (S : Finset (F × F)) (d : Option F) :
    IsEquidistributed S d ↔
      ∀ b : F, projFn S d b = S.card / Fintype.card F ∨
        projFn S d b = (S.card + Fintype.card F - 1) / Fintype.card F :=
  Iff.rfl

/-- Definitional unfolding of `IsSpecialDirection`. -/
theorem isSpecialDirection_def (S : Finset (F × F)) (d : Option F) :
    IsSpecialDirection S d ↔ ¬ IsEquidistributed S d :=
  Iff.rfl

/-- Equivalence of `IsEquidistributed` with rational floor and ceiling bounds `⌊|S|/q⌋` and
`⌈|S|/q⌉`. -/
theorem isEquidistributed_iff_floor_ceil (S : Finset (F × F)) (d : Option F) :
    IsEquidistributed S d ↔
      ∀ b : F, (projFn S d b : ℤ) = ⌊(S.card : ℚ) / (Fintype.card F : ℚ)⌋ ∨
        (projFn S d b : ℤ) = ⌈(S.card : ℚ) / (Fintype.card F : ℚ)⌉ := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hq_pos : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr hq
  have hfloor : ⌊(S.card : ℚ) / (Fintype.card F : ℚ)⌋ = (S.card / Fintype.card F : ℕ) := by
    apply Int.le_antisymm
    · rw [Int.floor_le_iff, Int.cast_natCast, div_lt_iff₀ hq_pos]
      have hnat : S.card < (S.card / Fintype.card F + 1) * Fintype.card F := by
        have h1 := Nat.lt_div_mul_add hq (a := S.card)
        have h2 : (S.card / Fintype.card F + 1) * Fintype.card F =
            (S.card / Fintype.card F) * Fintype.card F + Fintype.card F := by ring
        omega
      exact_mod_cast hnat
    · rw [Int.le_floor, Int.cast_natCast, le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self S.card (Fintype.card F)
  have hceil : ⌈(S.card : ℚ) / (Fintype.card F : ℚ)⌉ =
      ((S.card + Fintype.card F - 1) / Fintype.card F : ℕ) := by
    have hneg : ⌈(S.card : ℚ) / (Fintype.card F : ℚ)⌉ =
        -⌊-((S.card : ℚ) / (Fintype.card F : ℚ))⌋ := rfl
    rw [hneg]
    apply Int.le_antisymm
    · rw [neg_le, Int.le_floor, Int.cast_neg, Int.cast_natCast, neg_le_neg_iff, div_le_iff₀ hq_pos]
      have hmod : S.card ≤ ((S.card + Fintype.card F - 1) / Fintype.card F) * Fintype.card F := by
        have h1 := Nat.lt_div_mul_add hq (a := S.card + Fintype.card F - 1)
        omega
      exact_mod_cast hmod
    · rw [le_neg, Int.floor_le_iff, Int.cast_neg, Int.cast_natCast]
      have hnat : ((S.card + Fintype.card F - 1) / Fintype.card F) * Fintype.card F <
          S.card + Fintype.card F := by
        have h1 : ((S.card + Fintype.card F - 1) / Fintype.card F) * Fintype.card F ≤
            S.card + Fintype.card F - 1 := Nat.div_mul_le_self _ _
        omega
      have h2 : (((S.card + Fintype.card F - 1) / Fintype.card F : ℕ) : ℚ) * Fintype.card F <
          (S.card : ℚ) + (Fintype.card F : ℚ) := by
        exact_mod_cast hnat
      rw [div_eq_mul_inv]
      have hmul := mul_lt_mul_of_pos_right (by linarith :
        -((S.card : ℚ)) < -((((S.card + Fintype.card F - 1) / Fintype.card F : ℕ) : ℚ) *
          Fintype.card F) + Fintype.card F) (inv_pos.mpr hq_pos)
      calc
        -((S.card : ℚ) * (Fintype.card F : ℚ)⁻¹)
          = -((S.card : ℚ)) * (Fintype.card F : ℚ)⁻¹ := by ring
        _ < (-((((S.card + Fintype.card F - 1) / Fintype.card F : ℕ) : ℚ) * Fintype.card F) +
            Fintype.card F) * (Fintype.card F : ℚ)⁻¹ := hmul
        _ = -(((S.card + Fintype.card F - 1) / Fintype.card F : ℕ) : ℚ) + 1 := by
          field_simp [hq_ne]
  constructor
  · intro h b
    rcases h b with hb | hb
    · left; rw [hfloor, hb]
    · right; rw [hceil, hb]
  · intro h b
    rcases h b with hb | hb
    · left; exact Nat.cast_injective (hb.trans hfloor)
    · right; exact Nat.cast_injective (hb.trans hceil)

/-- When `q` divides `|S|`, a direction `d` is equidistributed if and only if every line in
direction `d` meets `S` in `|S| / q` points. -/
theorem isEquidistributed_iff_const_of_dvd {S : Finset (F × F)} (hdvd : Fintype.card F ∣ S.card)
    (d : Option F) :
    IsEquidistributed S d ↔ ∀ b : F, projFn S d b = S.card / Fintype.card F := by
  obtain ⟨k, hk⟩ := hdvd
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have h1 : S.card / Fintype.card F = k := by
    rw [hk, Nat.mul_div_cancel_left k hq]
  have h2 : (S.card + Fintype.card F - 1) / Fintype.card F = k := by
    have heq : S.card + Fintype.card F - 1 = (Fintype.card F - 1) + Fintype.card F * k := by
      omega
    rw [heq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : Fintype.card F - 1 <
      Fintype.card F), zero_add]
  rw [IsEquidistributed]
  simp only [h1, h2, or_self]

/-- Characterization of special directions when `q` divides `|S|`. -/
theorem isSpecialDirection_iff_of_dvd {S : Finset (F × F)} (hdvd : Fintype.card F ∣ S.card)
    (d : Option F) :
    IsSpecialDirection S d ↔ ∃ b : F, projFn S d b ≠ S.card / Fintype.card F := by
  rw [IsSpecialDirection, isEquidistributed_iff_const_of_dvd hdvd]
  push Not
  rfl

/-- Taking the complement in `AG(2, q)` preserves special directions. -/
theorem isSpecialDirection_compl_iff (S : Finset (F × F)) (d : Option F) :
    IsSpecialDirection (Finset.univ \ S) d ↔ IsSpecialDirection S d := by
  suffices h : IsEquidistributed (Finset.univ \ S) d ↔ IsEquidistributed S d by
    simp only [IsSpecialDirection, h]
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hsub : S ⊆ Finset.univ := Finset.subset_univ S
  have hcard : (Finset.univ \ S).card = Fintype.card F * Fintype.card F - S.card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_prod]
  have hle : S.card ≤ Fintype.card F * Fintype.card F := by
    simpa [Fintype.card_prod] using Finset.card_le_univ S
  set q := Fintype.card F
  set k := S.card / q
  set r := S.card % q
  have hdiv : S.card = q * k + r := (Nat.div_add_mod S.card q).symm
  have hr : r < q := Nat.mod_lt S.card hq
  dsimp only [IsEquidistributed]
  simp only [projFn_compl]
  change (∀ b : F, q - projFn S d b = (Finset.univ \ S).card / q ∨
      q - projFn S d b = ((Finset.univ \ S).card + q - 1) / q) ↔
    (∀ b : F, projFn S d b = S.card / q ∨ projFn S d b = (S.card + q - 1) / q)
  by_cases hr0 : r = 0
  · have hS_eq : S.card = q * k := by omega
    have hSc_eq : (Finset.univ \ S).card = q * (q - k) := by
      rw [hcard, hS_eq, ← Nat.mul_sub]
    have hk_le : k ≤ q := by nlinarith
    have h1 : S.card / q = k := by rw [hS_eq, Nat.mul_div_cancel_left k hq]
    have h2 : (S.card + q - 1) / q = k := by
      have : S.card + q - 1 = (q - 1) + q * k := by omega
      rw [this, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    have h3 : (Finset.univ \ S).card / q = q - k := by
      rw [hSc_eq, Nat.mul_div_cancel_left (q - k) hq]
    have h4 : ((Finset.univ \ S).card + q - 1) / q = q - k := by
      have : (Finset.univ \ S).card + q - 1 = (q - 1) + q * (q - k) := by omega
      rw [this, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    simp only [h1, h2, h3, h4, or_self]
    refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
    · have hb := h b
      have hle_b : projFn S d b ≤ q := projFn_le_card_field S d b
      omega
    · have hb := h b
      omega
  · have h1 : S.card / q = k := rfl
    have h2 : (S.card + q - 1) / q = k + 1 := by
      have : S.card + q - 1 = (r - 1) + q * (k + 1) := by
        have hqk : q * (k + 1) = q * k + q := by ring
        omega
      rw [this, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    have hk1 : k + 1 ≤ q := by
      have hqk : q * k < q * q := by
        have : q * k + r ≤ q * q := by omega
        omega
      exact Nat.lt_of_mul_lt_mul_left hqk
    have hSc_eq : (Finset.univ \ S).card = q * (q - k - 1) + (q - r) := by
      rw [hcard, hdiv]
      have hmul : q * q = q * (q - k - 1) + q * k + q := by
        have hq_sub : q = (q - k - 1) + k + 1 := by omega
        calc
          q * q = q * ((q - k - 1) + k + 1) := by nth_rw 2 [hq_sub]
          _ = q * (q - k - 1) + q * k + q := by ring
      omega
    have h3 : (Finset.univ \ S).card / q = q - k - 1 := by
      have : (Finset.univ \ S).card = (q - r) + q * (q - k - 1) := by omega
      rw [this, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    have h4 : ((Finset.univ \ S).card + q - 1) / q = q - k := by
      have hmul : q * (q - k) = q * (q - k - 1) + q := by
        have hsub : q - k = (q - k - 1) + 1 := by omega
        conv_lhs => rw [hsub]
        ring
      have : (Finset.univ \ S).card + q - 1 = (q - r - 1) + q * (q - k) := by omega
      rw [this, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    simp only [h1, h2, h3, h4]
    refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
    · have hb := h b
      have hle_b : projFn S d b ≤ q := projFn_le_card_field S d b
      omega
    · have hb := h b
      omega

/-- Affine equivalences preserve equidistributed and special directions. -/
theorem isSpecialDirection_image_affineEquiv_iff (S : Finset (F × F))
    (φ : (F × F) ≃ᵃ[F] (F × F)) (d : Option F) :
    IsSpecialDirection (S.image φ) d ↔ IsSpecialDirection S (affineEquivDir φ d) := by
  suffices h : IsEquidistributed (S.image φ) d ↔ IsEquidistributed S (affineEquivDir φ d) by
    simp only [IsSpecialDirection, h]
  have hcard : (S.image φ).card = S.card := Finset.card_image_of_injective S φ.injective
  simp only [IsEquidistributed, hcard, projFn_image_affineEquiv]
  refine ⟨fun h b' ↦ ?_, fun h b ↦ h (affineEquivIntercept φ d b)⟩
  obtain ⟨b, rfl⟩ := (affineEquivIntercept_bijective φ d).surjective b'
  exact h b

end Equidistributed

section KissSomlai

/-- The Kiss–Somlai point set `{(x, y) ∈ 𝔽_p² | y < x}` in `AG(2, p)`, where `<` is induced by
canonical representatives in `{0, ..., p - 1}`. -/
def kissSomlaiSet (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun P : ZMod p × ZMod p ↦ P.2.val < P.1.val

/-- Membership criterion for `kissSomlaiSet p`. -/
theorem kissSomlaiSet_iff {p : ℕ} [NeZero p] (P : ZMod p × ZMod p) :
    P ∈ kissSomlaiSet p ↔ P.2.val < P.1.val := by
  simp [kissSomlaiSet]

/-- The Kiss–Somlai point set in `AG(2, p)` (`p > 0`) has cardinality `p * (p - 1) / 2`. -/
theorem card_kissSomlaiSet {p : ℕ} [NeZero p] :
    (kissSomlaiSet p).card = p * (p - 1) / 2 := by
  have hbij : (kissSomlaiSet p).card =
      ((Finset.range p).sigma fun i ↦ Finset.range i).card := by
    refine Finset.card_bij (fun P _ ↦ ⟨P.1.val, P.2.val⟩) (fun P hP ↦ ?_)
      (fun P₁ _ P₂ _ h ↦ ?_) (fun ⟨i, j⟩ hij ↦ ?_)
    · simp only [kissSomlaiSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨ZMod.val_lt P.1, hP⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext (ZMod.val_injective p h.1) (ZMod.val_injective p h.2)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hij
      refine ⟨((i : ZMod p), (j : ZMod p)), ?_, ?_⟩
      · simp only [kissSomlaiSet, Finset.mem_filter, Finset.mem_univ, true_and,
          ZMod.val_natCast_of_lt hij.1, ZMod.val_natCast_of_lt (hij.2.trans hij.1)]
        exact hij.2
      · simp [ZMod.val_natCast_of_lt hij.1, ZMod.val_natCast_of_lt (hij.2.trans hij.1)]
  rw [hbij, Finset.card_sigma]
  simp only [Finset.card_range, Finset.sum_range_id]

private lemma zmod_val_neg_one_eq {p : ℕ} [Fact p.Prime] :
    (-1 : ZMod p).val = p - 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h0 : ((-1 : ZMod p) + 1).val = 0 := by rw [neg_add_cancel, ZMod.val_zero]
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at h0
  have hdvd : p ∣ (-1 : ZMod p).val + 1 := Nat.dvd_of_mod_eq_zero h0
  have hlt : (-1 : ZMod p).val < p := ZMod.val_lt (-1)
  obtain ⟨c, hc⟩ := hdvd
  rcases c with _ | _ | c
  · omega
  · omega
  · nlinarith

private lemma zmod_val_add_one_eq_of_ne_neg_one {p : ℕ} [Fact p.Prime] {u : ZMod p}
    (hu : u ≠ -1) : (u + 1).val = u.val + 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hlt : u.val + 1 < p := by
    have hle : u.val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt u)
    have hne : u.val ≠ p - 1 := by
      intro hval
      apply hu
      apply ZMod.val_injective p
      exact hval.trans zmod_val_neg_one_eq.symm
    omega
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hlt]

private lemma projFn_kissSomlai_add_one {p : ℕ} [Fact p.Prime] {m : ZMod p}
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (b : ZMod p) :
    projFn (kissSomlaiSet p) (some m) (b + 1) = projFn (kissSomlaiSet p) (some m) b := by
  rw [projFn_some, projFn_some]
  simp only [kissSomlaiSet, Finset.mem_filter, Finset.mem_univ, true_and]
  set A := Finset.univ.filter fun x : ZMod p ↦ (m * x + b).val < x.val
  set B := Finset.univ.filter fun x : ZMod p ↦ (m * x + (b + 1)).val < x.val
  let x₁ : ZMod p := -m⁻¹ * (b + 1)
  let x₂ : ZMod p := -(b + 1) * (m - 1)⁻¹
  have hm1_sub : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have hx₁_eq : m * x₁ + b = -1 := by
    dsimp [x₁]
    calc
      m * (-m⁻¹ * (b + 1)) + b = -(m * m⁻¹) * (b + 1) + b := by ring
      _ = -(1 : ZMod p) * (b + 1) + b := by rw [mul_inv_cancel₀ hm0]
      _ = -1 := by ring
  have hx₂_eq : m * x₂ + (b + 1) = x₂ := by
    dsimp [x₂]
    calc
      m * (-(b + 1) * (m - 1)⁻¹) + (b + 1)
        = (m - 1) * (-(b + 1) * (m - 1)⁻¹) + -(b + 1) * (m - 1)⁻¹ + (b + 1) := by ring
      _ = ((m - 1) * (m - 1)⁻¹) * -(b + 1) + -(b + 1) * (m - 1)⁻¹ + (b + 1) := by ring
      _ = 1 * -(b + 1) + -(b + 1) * (m - 1)⁻¹ + (b + 1) := by rw [mul_inv_cancel₀ hm1_sub]
      _ = -(b + 1) * (m - 1)⁻¹ := by ring
  by_cases hx₁0 : x₁ = 0
  · have hAB : B = A := by
      ext x
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx0 : x = 0
      · subst hx0
        simp [ZMod.val_zero]
      · have hu_ne : m * x + b ≠ -1 := by
          intro h
          apply hx0
          rw [← hx₁0]
          have : m * x = m * x₁ := add_right_cancel (h.trans hx₁_eq.symm)
          exact mul_left_cancel₀ hm0 this
        have hx_ne : x ≠ x₂ := by
          intro h
          apply hx0
          have hb1 : b + 1 = 0 := by
            have := hx₁_eq
            rw [hx₁0, mul_zero, zero_add] at this
            linear_combination this
          rw [h]
          dsimp [x₂]
          rw [hb1, neg_zero, zero_mul]
        have hsucc : (m * x + (b + 1)).val = (m * x + b).val + 1 := by
          have : m * x + (b + 1) = (m * x + b) + 1 := by ring
          rw [this, zmod_val_add_one_eq_of_ne_neg_one hu_ne]
        have hne_val : (m * x + b).val + 1 ≠ x.val := by
          intro hval
          apply hx_ne
          have hmod : m * x + (b + 1) = x := by
            apply ZMod.val_injective p
            rw [hsucc, hval]
          have hsub : (m - 1) * x = -(b + 1) := by linear_combination hmod
          dsimp [x₂]
          calc
            x = ((m - 1) * (m - 1)⁻¹) * x := by rw [mul_inv_cancel₀ hm1_sub, one_mul]
            _ = ((m - 1) * x) * (m - 1)⁻¹ := by ring
            _ = -(b + 1) * (m - 1)⁻¹ := by rw [hsub]
        rw [hsucc]
        omega
    rw [hAB]
  · have hx₁_not_A : x₁ ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hx₁_eq, not_lt]
      exact (Nat.le_sub_one_of_lt (ZMod.val_lt x₁)).trans_eq zmod_val_neg_one_eq.symm
    have hx₂_in_A : x₂ ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx₂0 : x₂ ≠ 0 := by
        intro h
        apply hx₁0
        have hb1 : b + 1 = 0 := by
          have := hx₂_eq
          rw [h, mul_zero, zero_add] at this
          exact this
        dsimp [x₁]
        rw [hb1, mul_zero]
      have h2 : (m * x₂ + b) + 1 = x₂ := by linear_combination hx₂_eq
      have hu2 : m * x₂ + b ≠ -1 := by
        intro h
        apply hx₂0
        rw [← h2, h, neg_add_cancel]
      have hval2 : x₂.val = (m * x₂ + b).val + 1 := by
        conv_lhs => rw [← h2]
        exact zmod_val_add_one_eq_of_ne_neg_one hu2
      omega
    have hx₁_ne_x₂ : x₁ ≠ x₂ := by
      intro h
      apply hx₁0
      have h1 : m * x₁ + (b + 1) = 0 := by linear_combination hx₁_eq
      have h2 : m * x₁ + (b + 1) = x₁ := h ▸ hx₂_eq
      exact h2.symm.trans h1
    have hAB : B = insert x₁ (A.erase x₂) := by
      ext x
      simp only [B, A, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hx_eq₁ : x = x₁
      · subst hx_eq₁
        simp only [true_or, iff_true]
        have h1 : m * x₁ + (b + 1) = 0 := by linear_combination hx₁_eq
        rw [h1, ZMod.val_zero]
        exact Nat.pos_of_ne_zero fun h ↦ hx₁0 ((ZMod.val_eq_zero x₁).mp h)
      · by_cases hx_eq₂ : x = x₂
        · subst hx_eq₂
          simp [hx₁_ne_x₂.symm, hx₂_eq]
        · simp only [hx_eq₁, hx_eq₂, ne_eq, not_false_eq_true, true_and, false_or]
          have hu_ne : m * x + b ≠ -1 := by
            intro h
            apply hx_eq₁
            have : m * x = m * x₁ := add_right_cancel (h.trans hx₁_eq.symm)
            exact mul_left_cancel₀ hm0 this
          have hsucc : (m * x + (b + 1)).val = (m * x + b).val + 1 := by
            have : m * x + (b + 1) = (m * x + b) + 1 := by ring
            rw [this, zmod_val_add_one_eq_of_ne_neg_one hu_ne]
          have hne_val : (m * x + b).val + 1 ≠ x.val := by
            intro hval
            apply hx_eq₂
            have hmod : m * x + (b + 1) = x := by
              apply ZMod.val_injective p
              rw [hsucc, hval]
            have hsub : (m - 1) * x = -(b + 1) := by linear_combination hmod
            dsimp [x₂]
            calc
              x = ((m - 1) * (m - 1)⁻¹) * x := by rw [mul_inv_cancel₀ hm1_sub, one_mul]
              _ = ((m - 1) * x) * (m - 1)⁻¹ := by ring
              _ = -(b + 1) * (m - 1)⁻¹ := by rw [hsub]
          rw [hsucc]
          omega
    rw [hAB, Finset.card_insert_of_notMem, Finset.card_erase_of_mem hx₂_in_A]
    · have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x₂, hx₂_in_A⟩
      omega
    · intro hmem
      exact hx₁_not_A (Finset.mem_of_mem_erase hmem)

/-- For prime `p > 2`, the Kiss–Somlai point set in `AG(2, p)` has precisely three special
directions, namely `(0)`, `(1)`, and `(\infty)`. -/
theorem kissSomlai_special_directions {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (d : Option (ZMod p)) :
    IsSpecialDirection (kissSomlaiSet p) d ↔ d = some 0 ∨ d = some 1 ∨ d = none := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (Nat.ne_of_gt hp)
  obtain ⟨k, hk⟩ := hp_odd
  have hcard : (kissSomlaiSet p).card = p * k := by
    rw [card_kissSomlaiSet, hk]
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this, Nat.mul_div_assoc _ (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by omega)]
  have hdvd : Fintype.card (ZMod p) ∣ (kissSomlaiSet p).card := by
    rw [ZMod.card, hcard]
    exact dvd_mul_right p k
  have hdiv : (kissSomlaiSet p).card / Fintype.card (ZMod p) = k := by
    rw [ZMod.card, hcard, Nat.mul_div_cancel_left k hp_pos]
  rw [isSpecialDirection_iff_of_dvd hdvd, hdiv]
  have hk_pos : 0 < k := by omega
  cases d with
  | none =>
    simp only [reduceCtorEq, or_true, iff_true]
    refine ⟨0, ?_⟩
    rw [projFn_none]
    have hempty :
        (Finset.univ.filter fun y : ZMod p ↦ (-(0 : ZMod p), y) ∈ kissSomlaiSet p) = ∅ := by
      ext y
      simp [kissSomlaiSet]
    rw [hempty, Finset.card_empty]
    omega
  | some m =>
    simp only [Option.some.injEq, reduceCtorEq, or_false]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [true_or, iff_true]
      refine ⟨0, ?_⟩
      rw [projFn_some]
      have hset : (Finset.univ.filter fun x : ZMod p ↦
          (x, (0 : ZMod p) * x + 0) ∈ kissSomlaiSet p) = Finset.univ.erase 0 := by
        ext x
        simp only [kissSomlaiSet, zero_mul, add_zero, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, ne_eq, and_true]
        constructor
        · intro hx h0
          rw [h0, ZMod.val_zero] at hx
          omega
        · intro hx
          rw [ZMod.val_zero]
          exact Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      omega
    · by_cases hm1 : m = 1
      · subst hm1
        simp only [hm0, or_true, iff_true]
        refine ⟨0, ?_⟩
        rw [projFn_some]
        have hempty : (Finset.univ.filter fun x : ZMod p ↦
            (x, (1 : ZMod p) * x + 0) ∈ kissSomlaiSet p) = ∅ := by
          ext x
          simp [kissSomlaiSet]
        rw [hempty, Finset.card_empty]
        omega
      · simp only [hm0, hm1, or_self, iff_false, not_exists, not_not]
        have hconst : ∀ b : ZMod p,
            projFn (kissSomlaiSet p) (some m) b = projFn (kissSomlaiSet p) (some m) 0 := by
          have hnat : ∀ n : ℕ,
              projFn (kissSomlaiSet p) (some m) (n : ZMod p) =
                projFn (kissSomlaiSet p) (some m) 0 := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Nat.cast_succ, projFn_kissSomlai_add_one hm0 hm1, ih]
          intro b
          simpa [ZMod.natCast_zmod_val] using hnat b.val
        have hsum := sum_projFn_eq_card (kissSomlaiSet p) (some m)
        simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
          hcard] at hsum
        have hc0 : projFn (kissSomlaiSet p) (some m) 0 = k :=
          Nat.eq_of_mul_eq_mul_left hp_pos hsum
        intro b
        rw [hconst b, hc0]

/-- Literal un-divisibility-restricted statement of the second sentence of Result 1.1
(`main.tex` line 186), omitting the standing `p ∣ S.card` hypothesis from `main.tex` lines 168–169.
Refuted at `p = 5` by `not_kissSomlaiThreeSpecialDirectionsClassification_five` in `Errata.lean`;
see `kissSomlai_three_special_directions_classification` in `KissSomlaiClassification.lean` for the
sharp `p ∣ S.card` theorem. -/
def KissSomlaiThreeSpecialDirectionsClassification (p : ℕ) : Prop :=
  ∀ [Fact p.Prime], 2 < p →
    ∀ S : Finset (ZMod p × ZMod p),
      (∃ D : Finset (Option (ZMod p)),
        D.card = 3 ∧ ∀ d : Option (ZMod p), d ∈ D ↔ IsSpecialDirection S d) →
      ∃ φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p),
        S.image φ = kissSomlaiSet p ∨ S.image φ = Finset.univ \ kissSomlaiSet p

end KissSomlai

end Papers.arxiv_2411_19202
