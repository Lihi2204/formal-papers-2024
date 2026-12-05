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

public import Papers.arxiv_2411_19202.AffineDirections

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Proof of the Kiss–Somlai Uniqueness Classification (`Res:KissSomlai`)

This module proves the uniqueness half of Result 1.1 (`\label{Res:KissSomlai}`,
`[KS24, Theorem 1.1]`) in Section 1 of Sam Adriaensen and Zsuzsa Weiner, "Points below a parabola
in affine planes of prime order" (`arXiv:2411.19202v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with the standing divisibility assumption `p ∣ |S|` from
`main.tex` lines 168–169.

## Main declarations

- `kissSomlai_three_special_directions_classification`: for any prime `p > 2`, every subset
  `S : Finset (ZMod p × ZMod p)` of `AG(2, p)` with `p ∣ S.card` and `3` special directions is
  mapped by some affine equivalence `φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)` onto
  `kissSomlaiSet p` or its complement `Finset.univ \ kissSomlaiSet p`.

## Source correspondence

- `kissSomlai_three_special_directions_classification`: Result 1.1 (`\label{Res:KissSomlai}`,
  `main.tex` lines 168–169 and 177–187, `[KS24, Theorem 1.1]`).

## Formalization Notes

- Result 1.1 (`\label{Res:KissSomlai}`, `main.tex` line 186) omits the standing hypothesis
  `p ∣ |S|` from `main.tex` lines 168–169; see `Errata.lean` (`README.md#formalization-notes`) for
  the `p = 5`
  counterexample `not_kissSomlaiThreeSpecialDirectionsClassification_five`.
-/

public section

namespace Papers.arxiv_2411_19202

section KissSomlaiClassification

private def mkAffineEquiv2x2 {F : Type*} [Field F] (a b c d tx ty : F)
    (hdet : a * d - b * c ≠ 0) : (F × F) ≃ᵃ[F] (F × F) :=
  let δ := (a * d - b * c)⁻¹
  let lin : (F × F) ≃ₗ[F] (F × F) :=
    { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
      map_add' := fun u v ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
      map_smul' := fun r v ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
      invFun := fun w ↦ (δ * (d * w.1 - b * w.2), δ * (-c * w.1 + a * w.2))
      left_inv := fun v ↦ by
        ext <;> dsimp [δ]
        · calc
            (a * d - b * c)⁻¹ * (d * (a * v.1 + b * v.2) - b * (c * v.1 + d * v.2))
              = ((a * d - b * c)⁻¹ * (a * d - b * c)) * v.1 := by ring
            _ = v.1 := by rw [inv_mul_cancel₀ hdet, one_mul]
        · calc
            (a * d - b * c)⁻¹ * (-c * (a * v.1 + b * v.2) + a * (c * v.1 + d * v.2))
              = ((a * d - b * c)⁻¹ * (a * d - b * c)) * v.2 := by ring
            _ = v.2 := by rw [inv_mul_cancel₀ hdet, one_mul]
      right_inv := fun w ↦ by
        ext <;> dsimp [δ]
        · calc
            a * ((a * d - b * c)⁻¹ * (d * w.1 - b * w.2)) +
                b * ((a * d - b * c)⁻¹ * (-c * w.1 + a * w.2))
              = ((a * d - b * c) * (a * d - b * c)⁻¹) * w.1 := by ring
            _ = w.1 := by rw [mul_inv_cancel₀ hdet, one_mul]
        · calc
            c * ((a * d - b * c)⁻¹ * (d * w.1 - b * w.2)) +
                d * ((a * d - b * c)⁻¹ * (-c * w.1 + a * w.2))
              = ((a * d - b * c) * (a * d - b * c)⁻¹) * w.2 := by ring
            _ = w.2 := by rw [mul_inv_cancel₀ hdet, one_mul] }
  { toFun := fun P ↦ (a * P.1 + b * P.2 + tx, c * P.1 + d * P.2 + ty)
    invFun := fun Q ↦ lin.symm (Q.1 - tx, Q.2 - ty)
    left_inv := fun P ↦ by
      dsimp only
      have hsub :
          (a * P.1 + b * P.2 + tx - tx, c * P.1 + d * P.2 + ty - ty) = lin P :=
        Prod.ext (by dsimp [lin]; ring) (by dsimp [lin]; ring)
      rw [hsub, LinearEquiv.symm_apply_apply]
    right_inv := fun Q ↦ by
      dsimp only
      have hlin : lin (lin.symm (Q.1 - tx, Q.2 - ty)) = (Q.1 - tx, Q.2 - ty) :=
        LinearEquiv.apply_symm_apply lin _
      change ((lin (lin.symm (Q.1 - tx, Q.2 - ty))).1 + tx,
        (lin (lin.symm (Q.1 - tx, Q.2 - ty))).2 + ty) = Q
      rw [hlin]
      exact Prod.ext (sub_add_cancel Q.1 tx) (sub_add_cancel Q.2 ty)
    linear := lin
    map_vadd' := fun P v ↦ by
      change (a * (v.1 + P.1) + b * (v.2 + P.2) + tx,
          c * (v.1 + P.1) + d * (v.2 + P.2) + ty) =
        (a * v.1 + b * v.2 + (a * P.1 + b * P.2 + tx),
          c * v.1 + d * v.2 + (c * P.1 + d * P.2 + ty))
      exact Prod.ext (by ring) (by ring) }

private lemma affineEquivDir_symm_apply {p : ℕ} [Fact p.Prime] [DecidableEq (ZMod p)]
    (φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)) (d : Option (ZMod p)) :
    affineEquivDir φ.symm (affineEquivDir φ d) = d := by
  let P : ZMod p × ZMod p := (0, 0)
  let Q : ZMod p × ZMod p := match d with | some m => (1, m) | none => (0, 1)
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hPQ : P ≠ Q := by
    cases d with
    | some m => exact fun h ↦ h01 (congrArg Prod.fst h)
    | none => exact fun h ↦ h01 (congrArg Prod.snd h)
  have hP0 : P ∈ affineLine d 0 := by cases d <;> simp [P]
  have hQ0 : Q ∈ affineLine d 0 := by cases d <;> simp [Q]
  let b₁ := affineEquivIntercept φ d 0
  have hP₁ : φ.symm P ∈ affineLine (affineEquivDir φ d) b₁ :=
    (apply_mem_affineLine_iff φ d 0 (φ.symm P)).mp (by simpa using hP0)
  have hQ₁ : φ.symm Q ∈ affineLine (affineEquivDir φ d) b₁ :=
    (apply_mem_affineLine_iff φ d 0 (φ.symm Q)).mp (by simpa using hQ0)
  let d₂ := affineEquivDir φ.symm (affineEquivDir φ d)
  let b₂ := affineEquivIntercept φ.symm (affineEquivDir φ d) b₁
  have hP₂ : P ∈ affineLine d₂ b₂ :=
    (apply_mem_affineLine_iff φ.symm (affineEquivDir φ d) b₁ P).mp hP₁
  have hQ₂ : Q ∈ affineLine d₂ b₂ :=
    (apply_mem_affineLine_iff φ.symm (affineEquivDir φ d) b₁ Q).mp hQ₁
  obtain ⟨l, _, hl_uniq⟩ := existsUnique_affineLine_of_ne hPQ
  have heq : (d₂, b₂) = (d, (0 : ZMod p)) :=
    (hl_uniq (d₂, b₂) ⟨hP₂, hQ₂⟩).trans (hl_uniq (d, 0) ⟨hP0, hQ0⟩).symm
  exact congrArg Prod.fst heq

private def dirCovec {F : Type*} [Field F] (d : Option F) : F × F :=
  match d with
  | some m => (-m, 1)
  | none => (1, 0)

private lemma det_dirCovec_ne_zero {F : Type*} [Field F] {d₁ d₂ : Option F} (h : d₁ ≠ d₂) :
    (dirCovec d₁).1 * (dirCovec d₂).2 - (dirCovec d₁).2 * (dirCovec d₂).1 ≠ 0 := by
  cases d₁ with
  | none =>
    cases d₂ with
    | none => exact absurd rfl h
    | some m₂ => simp [dirCovec]
  | some m₁ =>
    cases d₂ with
    | none => simp [dirCovec]
    | some m₂ =>
      have hm : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr fun hm ↦ h (congrArg some hm.symm)
      dsimp [dirCovec]
      intro h0
      apply hm
      linear_combination h0

private lemma dir_of_scale_dirCovec {F : Type*} [Field F] [DecidableEq F] {c : F} (hc : c ≠ 0)
    (d : Option F) :
    (if c * (dirCovec d).2 = 0 then none
      else some (-(c * (dirCovec d).1) * (c * (dirCovec d).2)⁻¹)) = d := by
  cases d with
  | none => simp [dirCovec]
  | some m =>
    simp only [dirCovec, mul_one, hc, ↓reduceIte]
    congr 1
    calc
      -(c * -m) * c⁻¹ = m * (c * c⁻¹) := by ring
      _ = m := by rw [mul_inv_cancel₀ hc, mul_one]

private lemma exists_affineEquiv_three_dirs {F : Type*} [Field F] [DecidableEq F]
    {d₁ d₂ d₃ : Option F} (hd₁₂ : d₁ ≠ d₂) (hd₁₃ : d₁ ≠ d₃) (hd₂₃ : d₂ ≠ d₃) :
    ∃ ψ : (F × F) ≃ᵃ[F] (F × F),
      affineEquivDir ψ (some 0) = d₁ ∧
        affineEquivDir ψ (some 1) = d₂ ∧
        affineEquivDir ψ none = d₃ := by
  let u₁ := dirCovec d₁
  let u₂ := dirCovec d₂
  let u₃ := dirCovec d₃
  let Δ := u₃.1 * u₁.2 - u₃.2 * u₁.1
  have hΔ : Δ ≠ 0 := det_dirCovec_ne_zero hd₁₃.symm
  let c₁ := (u₃.1 * u₂.2 - u₃.2 * u₂.1) * Δ⁻¹
  let c₃ := (u₁.1 * u₂.2 - u₁.2 * u₂.1) * Δ⁻¹
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (det_dirCovec_ne_zero hd₂₃.symm) (inv_ne_zero hΔ)
  have hc₃ : c₃ ≠ 0 := mul_ne_zero (det_dirCovec_ne_zero hd₁₂) (inv_ne_zero hΔ)
  have hdet : (c₃ * u₃.1) * (c₁ * u₁.2) - (c₃ * u₃.2) * (c₁ * u₁.1) ≠ 0 := by
    have heq : (c₃ * u₃.1) * (c₁ * u₁.2) - (c₃ * u₃.2) * (c₁ * u₁.1) = c₃ * c₁ * Δ := by
      dsimp [Δ]; ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hc₃ hc₁) hΔ
  let ψ := mkAffineEquiv2x2 (c₃ * u₃.1) (c₃ * u₃.2) (c₁ * u₁.1) (c₁ * u₁.2) 0 0 hdet
  have hw₁ : ψ.linear (1, 0) = (c₃ * u₃.1, c₁ * u₁.1) := by
    ext <;> dsimp [ψ, mkAffineEquiv2x2] <;> ring
  have hw₂ : ψ.linear (0, 1) = (c₃ * u₃.2, c₁ * u₁.2) := by
    ext <;> dsimp [ψ, mkAffineEquiv2x2] <;> ring
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rw [affineEquivDir_def, hw₁, hw₂]
    simpa [u₁] using dir_of_scale_dirCovec hc₁ d₁
  · rw [affineEquivDir_def, hw₁, hw₂]
    dsimp only
    have hα : -(1 : F) * (c₃ * u₃.1) + 1 * (c₁ * u₁.1) = 1 * u₂.1 := by
      dsimp [c₁, c₃]
      calc
        -(1 : F) * ((u₁.1 * u₂.2 - u₁.2 * u₂.1) * Δ⁻¹ * u₃.1) +
            1 * ((u₃.1 * u₂.2 - u₃.2 * u₂.1) * Δ⁻¹ * u₁.1)
          = (Δ * Δ⁻¹) * u₂.1 := by dsimp [Δ]; ring
        _ = 1 * u₂.1 := by rw [mul_inv_cancel₀ hΔ]
    have hβ : -(1 : F) * (c₃ * u₃.2) + 1 * (c₁ * u₁.2) = 1 * u₂.2 := by
      dsimp [c₁, c₃]
      calc
        -(1 : F) * ((u₁.1 * u₂.2 - u₁.2 * u₂.1) * Δ⁻¹ * u₃.2) +
            1 * ((u₃.1 * u₂.2 - u₃.2 * u₂.1) * Δ⁻¹ * u₁.2)
          = (Δ * Δ⁻¹) * u₂.2 := by dsimp [Δ]; ring
        _ = 1 * u₂.2 := by rw [mul_inv_cancel₀ hΔ]
    rw [hα, hβ]
    exact dir_of_scale_dirCovec one_ne_zero d₂
  · rw [affineEquivDir_def, hw₁, hw₂]
    simpa [u₃] using dir_of_scale_dirCovec hc₃ d₃

private def lineParamThrough {F : Type*} [Field F] (x y : F) (d : Option F) : F :=
  match d with
  | some m => y - m * x
  | none => -x

private lemma sum_projFn_lineParamThrough {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (F × F)) (x y : F) :
    ∑ d : Option F, projFn S d (lineParamThrough x y d) =
      S.card + if (x, y) ∈ S then Fintype.card F else 0 := by
  simp_rw [projFn_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ Q : F × F,
      (∑ d : Option F, if Q ∈ affineLine d (lineParamThrough x y d) then 1 else 0) =
        1 + if Q = (x, y) then Fintype.card F else 0 := by
    intro Q
    by_cases hQ : Q = (x, y)
    · subst hQ
      have hall : ∀ d : Option F, (x, y) ∈ affineLine d (lineParamThrough x y d) := by
        intro d
        cases d with
        | none => simp [lineParamThrough]
        | some m => simp [lineParamThrough]
      simp [hall, Fintype.card_option]
      omega
    · simp only [hQ, ↓reduceIte, add_zero]
      by_cases hx : Q.1 = x
      · have hy : Q.2 ≠ y := fun hy ↦ hQ (Prod.ext hx hy)
        have hiff : ∀ d : Option F,
            Q ∈ affineLine d (lineParamThrough x y d) ↔ d = none := by
          intro d
          cases d with
          | none => simp [lineParamThrough, hx]
          | some m =>
            simp only [mem_affineLine_some, lineParamThrough, hx, reduceCtorEq, iff_false]
            intro h
            exact hy (by linear_combination h)
        simp [hiff]
      · let m₀ : F := (Q.2 - y) * (Q.1 - x)⁻¹
        have hdx : Q.1 - x ≠ 0 := sub_ne_zero.mpr hx
        have hiff : ∀ d : Option F,
            Q ∈ affineLine d (lineParamThrough x y d) ↔ d = some m₀ := by
          intro d
          cases d with
          | none =>
            simp only [mem_affineLine_none, lineParamThrough, reduceCtorEq, iff_false]
            intro h
            exact hx (by linear_combination h)
          | some m =>
            simp only [mem_affineLine_some, lineParamThrough, Option.some.injEq]
            constructor
            · intro h
              have hsub : Q.2 - y = m * (Q.1 - x) := by linear_combination h
              dsimp [m₀]
              rw [hsub, mul_assoc, mul_inv_cancel₀ hdx, mul_one]
            · rintro rfl
              dsimp [m₀]
              calc
                Q.2 = (Q.2 - y) * ((Q.1 - x) * (Q.1 - x)⁻¹) + y := by
                  rw [mul_inv_cancel₀ hdx, mul_one, sub_add_cancel]
                _ = (Q.2 - y) * (Q.1 - x)⁻¹ * Q.1 +
                    (y - (Q.2 - y) * (Q.1 - x)⁻¹ * x) := by ring
        simp [hiff]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  by_cases hmem : (x, y) ∈ S
  · simp only [hmem, ↓reduceIte]
    rw [← Finset.add_sum_erase S _ hmem]
    simp only [↓reduceIte]
    have hzero : ∑ Q ∈ S.erase (x, y), (if Q = (x, y) then Fintype.card F else 0) = 0 :=
      Finset.sum_eq_zero fun Q hQ ↦ by
        have hne : Q ≠ (x, y) := (Finset.mem_erase.mp hQ).1
        simp [hne]
    rw [hzero, add_zero]
  · simp only [hmem, ↓reduceIte]
    exact Finset.sum_eq_zero fun Q hQ ↦ by
      have hne : Q ≠ (x, y) := fun h ↦ hmem (h ▸ hQ)
      simp [hne]

private lemma three_dirs_projFn_sum_eq {p k : ℕ} [Fact p.Prime] (hp : 2 < p)
    {S' : Finset (ZMod p × ZMod p)} (hcard : S'.card = p * k)
    (hspec : ∀ d : Option (ZMod p), IsSpecialDirection S' d ↔ d = some 0 ∨ d = some 1 ∨ d = none)
    (x y : ZMod p) :
    projFn S' none (-x) + projFn S' (some 0) y + projFn S' (some 1) (y - x) =
      2 * k + if (x, y) ∈ S' then p else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdvd : Fintype.card (ZMod p) ∣ S'.card := by
    rw [ZMod.card, hcard]
    exact dvd_mul_right p k
  have hdiv : S'.card / Fintype.card (ZMod p) = k := by
    rw [ZMod.card, hcard, Nat.mul_div_cancel_left k hp_pos]
  have hpen := sum_projFn_lineParamThrough S' x y
  rw [Fintype.sum_option, ZMod.card, hcard] at hpen
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hsplit0 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun m ↦ projFn S' (some m) (lineParamThrough x y (some m))) (Finset.mem_univ 0)).symm
  have h1_mem : (1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
  have hsplit1 := (Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0)
    (fun m ↦ projFn S' (some m) (lineParamThrough x y (some m))) h1_mem).symm
  have hrest : ∑ m ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase 1,
      projFn S' (some m) (lineParamThrough x y (some m)) = (p - 2) * k := by
    have heq : ∀ m ∈ ((Finset.univ : Finset (ZMod p)).erase 0).erase 1,
        projFn S' (some m) (lineParamThrough x y (some m)) = k := by
      intro m hm
      have hm1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have hnotspec : ¬ IsSpecialDirection S' (some m) := by
        rw [hspec]
        simp [hm0, hm1]
      rw [isSpecialDirection_def, not_not,
        isEquidistributed_iff_const_of_dvd hdvd, hdiv] at hnotspec
      exact hnotspec _
    have hp11 : p - 1 - 1 = p - 2 := by omega
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem h1_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card, hp11]
  rw [hsplit0, hsplit1, hrest] at hpen
  dsimp [lineParamThrough] at hpen
  rw [zero_mul, sub_zero, one_mul] at hpen
  have hpk : p * k = (p - 2) * k + 2 * k := by
    have hp2 : p = (p - 2) + 2 := by omega
    conv_lhs => rw [hp2]
    ring
  omega

private lemma sum_zmod_val_eq_mul_half {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∑ x : ZMod p, x.val = p * ((p - 1) / 2) := by
  have hp_prime : p.Prime := Fact.out
  have hbij : (∑ x : ZMod p, x.val) = ∑ i ∈ Finset.range p, i := by
    refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun x₁ _ x₂ _ h ↦ ZMod.val_injective p h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    exact ⟨(i : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
  rw [hbij, Finset.sum_range_id]
  obtain ⟨m, hm⟩ := hp_prime.odd_of_ne_two (Nat.ne_of_gt hp)
  have hm1 : p - 1 = 2 * m := by omega
  have hm2 : (p - 1) / 2 = m := by omega
  rw [hm2, hm1, Nat.mul_div_assoc _ (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by omega)]

private lemma affine_mod_fiber_sum {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {g : ZMod p → ℕ} (hle : ∀ x, g x ≤ p)
    {c b : ZMod p} (hb : b ≠ 0) (hmod : ∀ x : ZMod p, (g x : ZMod p) = c + b * x) :
    (g (-b⁻¹ * c) = 0 ∨ g (-b⁻¹ * c) = p) ∧
      ∑ x : ZMod p, g x = g (-b⁻¹ * c) + p * ((p - 1) / 2) ∧
      (g (-b⁻¹ * c) = 0 → ∀ x : ZMod p, g x = (c + b * x).val) := by
  set x₀ : ZMod p := -b⁻¹ * c
  have hx₀_zero : c + b * x₀ = 0 := by
    dsimp [x₀]
    calc
      c + b * (-b⁻¹ * c) = c - (b * b⁻¹) * c := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hb]; ring
  have hval_ne : ∀ x : ZMod p, x ≠ x₀ → g x = (c + b * x).val := by
    intro x hx
    have hcb_ne : c + b * x ≠ 0 := by
      intro h0
      apply hx
      have hbx : b * x = b * x₀ := by linear_combination h0 - hx₀_zero
      exact mul_left_cancel₀ hb hbx
    have hlt : g x < p := by
      have hle_x := hle x
      have hne_p : g x ≠ p := by
        intro hp_eq
        apply hcb_ne
        rw [← hmod x, hp_eq, ZMod.natCast_self]
      omega
    rw [← hmod x, ZMod.val_natCast_of_lt hlt]
  have hx₀_cases : g x₀ = 0 ∨ g x₀ = p := by
    have h0 : (g x₀ : ZMod p) = 0 := (hmod x₀).trans hx₀_zero
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (g x₀) p).mp h0
    have hle₀ := hle x₀
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    rcases q with _ | _ | q
    · left; omega
    · right; omega
    · exfalso; nlinarith
  have hsum_erase : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase x₀, g x =
      p * ((p - 1) / 2) := by
    have hcongr : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase x₀, g x =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase x₀, (c + b * x).val :=
      Finset.sum_congr rfl fun x hx ↦ hval_ne x (Finset.mem_erase.mp hx).1
    have hbij : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase x₀, (c + b * x).val =
        ∑ X ∈ (Finset.univ : Finset (ZMod p)).erase 0, X.val := by
      refine Finset.sum_bij (fun x _ ↦ c + b * x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
        (fun X hX ↦ ?_) (fun _ _ ↦ rfl)
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        exact (Finset.mem_erase.mp hx).1 (mul_left_cancel₀ hb (by linear_combination h0 - hx₀_zero))
      · exact mul_left_cancel₀ hb (by linear_combination h)
      · refine ⟨b⁻¹ * (X - c), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq
          apply (Finset.mem_erase.mp hX).1
          have h1 : b * (b⁻¹ * (X - c)) = b * x₀ := congrArg (b * ·) heq
          have h2 : X - c = -c := by
            calc
              X - c = (b * b⁻¹) * (X - c) := by rw [mul_inv_cancel₀ hb, one_mul]
              _ = b * (b⁻¹ * (X - c)) := by ring
              _ = b * (-b⁻¹ * c) := h1
              _ = -(b * b⁻¹) * c := by ring
              _ = -c := by rw [mul_inv_cancel₀ hb]; ring
          linear_combination h2
        · calc
            c + b * (b⁻¹ * (X - c)) = c + (b * b⁻¹) * (X - c) := by ring
            _ = X := by rw [mul_inv_cancel₀ hb]; ring
    have h0_add := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun X ↦ X.val)
      (Finset.mem_univ 0)
    rw [ZMod.val_zero, zero_add] at h0_add
    rw [hcongr, hbij, h0_add, sum_zmod_val_eq_mul_half hp]
  have htot : ∑ x : ZMod p, g x = g x₀ + p * ((p - 1) / 2) := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ x₀), hsum_erase]
  refine ⟨hx₀_cases, htot, fun hg0 x ↦ ?_⟩
  by_cases hx : x = x₀
  · rw [hx, hg0, hx₀_zero, ZMod.val_zero]
  · exact hval_ne x hx

private lemma zmod_val_neg_one_sub {p : ℕ} [Fact p.Prime] (Y : ZMod p) :
    (-1 - Y).val = p - 1 - Y.val := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hY : Y.val < p := ZMod.val_lt Y
  let n : ℕ := p - 1 - Y.val
  have hn_lt : n < p := by omega
  have hcast : ((n : ℕ) : ZMod p) = -1 - Y := by
    have hadd : n + Y.val + 1 = p := by omega
    have hmod : (((n + Y.val + 1 : ℕ) : ZMod p)) = (p : ZMod p) := congrArg Nat.cast hadd
    push_cast at hmod
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at hmod
    linear_combination hmod
  rw [← hcast, ZMod.val_natCast_of_lt hn_lt]

private lemma zmod_val_sub_eq {p : ℕ} [Fact p.Prime] (X Y : ZMod p) :
    (Y - X).val = if Y.val < X.val then p + Y.val - X.val else Y.val - X.val := by
  have hX : X.val < p := ZMod.val_lt X
  have hY : Y.val < p := ZMod.val_lt Y
  split_ifs with hlt
  · let d : ℕ := p + Y.val - X.val
    have hd_lt : d < p := by omega
    have hcast : ((d : ℕ) : ZMod p) = Y - X := by
      have hadd : d + X.val = p + Y.val := by omega
      have hmod : (((d + X.val : ℕ) : ZMod p)) = ((p + Y.val : ℕ) : ZMod p) :=
        congrArg Nat.cast hadd
      push_cast at hmod
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_add] at hmod
      linear_combination hmod
    rw [← hcast, ZMod.val_natCast_of_lt hd_lt]
  · let d : ℕ := Y.val - X.val
    have hd_lt : d < p := by omega
    have hcast : ((d : ℕ) : ZMod p) = Y - X := by
      have hadd : d + X.val = Y.val := by omega
      have hmod : (((d + X.val : ℕ) : ZMod p)) = ((Y.val : ℕ) : ZMod p) :=
        congrArg Nat.cast hadd
      push_cast at hmod
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
      linear_combination hmod
    rw [← hcast, ZMod.val_natCast_of_lt hd_lt]

private lemma kissSomlai_std_dirs_analysis {p k : ℕ} [Fact p.Prime] (hp : 2 < p)
    {S' : Finset (ZMod p × ZMod p)} (hcard : S'.card = p * k)
    (hspec : ∀ d : Option (ZMod p), IsSpecialDirection S' d ↔ d = some 0 ∨ d = some 1 ∨ d = none) :
    (k = (p - 1) / 2 ∨ k = (p - 1) / 2 + 1) ∧
      (k = (p - 1) / 2 →
        ∃ τ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p),
          S'.image τ = kissSomlaiSet p) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hdvd : Fintype.card (ZMod p) ∣ S'.card := by
    rw [ZMod.card, hcard]; exact dvd_mul_right p k
  have hdiv : S'.card / Fintype.card (ZMod p) = k := by
    rw [ZMod.card, hcard, Nat.mul_div_cancel_left k hp_pos]
  let v : ZMod p → ℕ := fun x ↦ projFn S' none (-x)
  let u : ZMod p → ℕ := fun y ↦ projFn S' (some 0) y
  let w : ZMod p → ℕ := fun z ↦ projFn S' (some 1) z
  have hrel_nat : ∀ x y : ZMod p,
      v x + u y + w (y - x) = 2 * k + if (x, y) ∈ S' then p else 0 :=
    three_dirs_projFn_sum_eq hp hcard hspec
  have hrel_mod : ∀ x y : ZMod p,
      (v x : ZMod p) + (u y : ZMod p) + (w (y - x) : ZMod p) = 2 * (k : ZMod p) := by
    intro x y
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) (hrel_nat x y)
    push_cast at h
    rw [ZMod.natCast_self, ite_self, add_zero] at h
    exact h
  let a : ZMod p := (v 1 : ZMod p) - (v 0 : ZMod p)
  have hw_step : ∀ z : ZMod p, (w (z + 1) : ZMod p) = (w z : ZMod p) + a := by
    intro z
    have h1 := hrel_mod 1 (z + 1)
    have h0 := hrel_mod 0 (z + 1)
    rw [add_sub_cancel_right] at h1
    rw [sub_zero] at h0
    dsimp [a]
    linear_combination h0 - h1
  have hw_mod : ∀ z : ZMod p, (w z : ZMod p) = (w 0 : ZMod p) + a * z := by
    have hnat : ∀ n : ℕ, (w (n : ZMod p) : ZMod p) = (w 0 : ZMod p) + a * (n : ZMod p) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, hw_step, ih]
        ring
    intro z
    simpa [ZMod.natCast_zmod_val] using hnat z.val
  have hv_mod : ∀ x : ZMod p, (v x : ZMod p) = (v 0 : ZMod p) + a * x := by
    intro x
    have hx := hrel_mod x x
    have h0 := hrel_mod 0 x
    rw [sub_self] at hx
    rw [sub_zero, hw_mod x] at h0
    linear_combination hx - h0
  let c_u : ZMod p := 2 * (k : ZMod p) - (v 0 : ZMod p) - (w 0 : ZMod p)
  have hu_mod : ∀ y : ZMod p, (u y : ZMod p) = c_u + (-a) * y := by
    intro y
    have h0 := hrel_mod 0 y
    rw [sub_zero, hw_mod y] at h0
    dsimp [c_u]
    linear_combination h0
  have hv_le : ∀ x : ZMod p, v x ≤ p := fun x ↦ by
    simpa [v, ZMod.card] using projFn_le_card_field S' none (-x)
  have hu_le : ∀ y : ZMod p, u y ≤ p := fun y ↦ by
    simpa [u, ZMod.card] using projFn_le_card_field S' (some 0) y
  have hw_le : ∀ z : ZMod p, w z ≤ p := fun z ↦ by
    simpa [w, ZMod.card] using projFn_le_card_field S' (some 1) z
  have hv_sum : ∑ x : ZMod p, v x = p * k := by
    have hbij : (∑ x : ZMod p, v x) = ∑ b : ZMod p, projFn S' none b := by
      refine Finset.sum_bij (fun x _ ↦ -x) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ neg_injective h)
        (fun b _ ↦ ⟨-b, Finset.mem_univ _, neg_neg b⟩) (fun _ _ ↦ rfl)
    rw [hbij, sum_projFn_eq_card, hcard]
  have hu_sum : ∑ y : ZMod p, u y = p * k := (sum_projFn_eq_card S' (some 0)).trans hcard
  have hw_sum : ∑ z : ZMod p, w z = p * k := (sum_projFn_eq_card S' (some 1)).trans hcard
  have ha : a ≠ 0 := by
    intro ha0
    have hv_const_mod : ∀ x : ZMod p, (v x : ZMod p) = (v 0 : ZMod p) := fun x ↦ by
      rw [hv_mod x, ha0, zero_mul, add_zero]
    by_cases hv0 : (v 0 : ZMod p) = 0
    · have hv_0_or_p : ∀ x : ZMod p, v x = 0 ∨ v x = p := by
        intro x
        have h0 : (v x : ZMod p) = 0 := (hv_const_mod x).trans hv0
        obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (v x) p).mp h0
        have hlex := hv_le x
        rcases q with _ | _ | q
        · left; omega
        · right; omega
        · exfalso; nlinarith
      have hmem_iff : ∀ x y : ZMod p, (x, y) ∈ S' ↔ v x = p := by
        intro x y
        have hvf : v x = (Finset.univ.filter fun y' : ZMod p ↦ (x, y') ∈ S').card := by
          dsimp [v]
          rw [projFn_none, neg_neg]
        constructor
        · intro hxy
          have hpos : 0 < v x := by
            rw [hvf, Finset.card_pos]
            exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩
          rcases hv_0_or_p x with h0 | hp_eq
          · omega
          · exact hp_eq
        · intro hp_eq
          have heq_univ :
              (Finset.univ.filter fun y' : ZMod p ↦ (x, y') ∈ S') = Finset.univ := by
            refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
            rw [← hvf, hp_eq, Finset.card_univ, ZMod.card]
          have hy_mem : y ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ y
          rw [← heq_univ, Finset.mem_filter] at hy_mem
          exact hy_mem.2
      have hu_const : ∀ b : ZMod p, projFn S' (some 0) b =
          (Finset.univ.filter fun x : ZMod p ↦ v x = p).card := by
        intro b
        rw [projFn_some]
        congr 1
        ext x
        simp [hmem_iff]
      have hsum0 := sum_projFn_eq_card S' (some 0)
      simp only [hu_const, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
        hcard] at hsum0
      have hc_eq : (Finset.univ.filter fun x : ZMod p ↦ v x = p).card = k :=
        Nat.eq_of_mul_eq_mul_left hp_pos hsum0
      have hspec0 : IsSpecialDirection S' (some 0) := (hspec (some 0)).mpr (Or.inl rfl)
      rw [isSpecialDirection_iff_of_dvd hdvd, hdiv] at hspec0
      obtain ⟨b, hb⟩ := hspec0
      exact hb ((hu_const b).trans hc_eq)
    · have hv_const : ∀ x : ZMod p, v x = (v 0 : ZMod p).val := by
        intro x
        have hlt : v x < p := by
          have hlex := hv_le x
          have hnep : v x ≠ p := by
            intro hp_eq
            apply hv0
            rw [← hv_const_mod x, hp_eq, ZMod.natCast_self]
          omega
        rw [← hv_const_mod x, ZMod.val_natCast_of_lt hlt]
      have hnone_const : ∀ b : ZMod p, projFn S' none b = (v 0 : ZMod p).val := by
        intro b
        simpa [v] using hv_const (-b)
      have hsumn := sum_projFn_eq_card S' none
      simp only [hnone_const, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
        hcard] at hsumn
      have hc_eq : (v 0 : ZMod p).val = k := Nat.eq_of_mul_eq_mul_left hp_pos hsumn
      have hspecn : IsSpecialDirection S' none := (hspec none).mpr (Or.inr (Or.inr rfl))
      rw [isSpecialDirection_iff_of_dvd hdvd, hdiv] at hspecn
      obtain ⟨b, hb⟩ := hspecn
      exact hb ((hnone_const b).trans hc_eq)
  obtain ⟨hv_x0, hv_tot, hv_exact⟩ := affine_mod_fiber_sum hp hv_le ha hv_mod
  rw [hv_sum] at hv_tot
  have hk_cases : k = (p - 1) / 2 ∨ k = (p - 1) / 2 + 1 := by
    rcases hv_x0 with h0 | hp_eq
    · left
      rw [h0, zero_add] at hv_tot
      exact Nat.eq_of_mul_eq_mul_left hp_pos hv_tot
    · right
      have hmul : p + p * ((p - 1) / 2) = p * ((p - 1) / 2 + 1) := by ring
      rw [hp_eq, hmul] at hv_tot
      exact Nat.eq_of_mul_eq_mul_left hp_pos hv_tot
  refine ⟨hk_cases, fun hk ↦ ?_⟩
  subst hk
  have hv0_eq : v (-a⁻¹ * (v 0 : ZMod p)) = 0 := by omega
  have hv_val : ∀ x : ZMod p, v x = ((v 0 : ZMod p) + a * x).val := hv_exact hv0_eq
  obtain ⟨_, hu_tot, hu_exact⟩ := affine_mod_fiber_sum hp hu_le (neg_ne_zero.mpr ha) hu_mod
  rw [hu_sum] at hu_tot
  have hu_val : ∀ y : ZMod p, u y = (c_u + (-a) * y).val := hu_exact (by omega)
  obtain ⟨_, hw_tot, hw_exact⟩ := affine_mod_fiber_sum hp hw_le ha hw_mod
  rw [hw_sum] at hw_tot
  have hw_val : ∀ z : ZMod p, w z = ((w 0 : ZMod p) + a * z).val := hw_exact (by omega)
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, hm⟩ := hp_prime.odd_of_ne_two (Nat.ne_of_gt hp)
    omega
  have h2m_mod : 2 * (((p - 1) / 2 : ℕ) : ZMod p) = -1 := by
    have hadd : 2 * ((p - 1) / 2) + 1 = p := by omega
    have hcast : (((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p)) = (p : ZMod p) :=
      congrArg Nat.cast hadd
    push_cast at hcast
    rw [ZMod.natCast_self] at hcast
    linear_combination hcast
  have hdet : a * a - 0 * 0 ≠ 0 := by simpa using mul_ne_zero ha ha
  let τ := mkAffineEquiv2x2 a 0 0 a (v 0 : ZMod p) (-1 - c_u) hdet
  have hτ_fst : ∀ P : ZMod p × ZMod p, (τ P).1 = (v 0 : ZMod p) + a * P.1 := by
    intro P; dsimp [τ, mkAffineEquiv2x2]; ring
  have hτ_snd : ∀ P : ZMod p × ZMod p, (τ P).2 = (-1 - c_u) + a * P.2 := by
    intro P; dsimp [τ, mkAffineEquiv2x2]; ring
  have hmem : ∀ x y : ZMod p, (x, y) ∈ S' ↔ τ (x, y) ∈ kissSomlaiSet p := by
    intro x y
    set X := (τ (x, y)).1
    set Y := (τ (x, y)).2
    have hX : X = (v 0 : ZMod p) + a * x := hτ_fst (x, y)
    have hY : Y = (-1 - c_u) + a * y := hτ_snd (x, y)
    have hvx : v x = X.val := by rw [hv_val x, hX]
    have huy : u y = p - 1 - Y.val := by
      have hcu : c_u + (-a) * y = -1 - Y := by rw [hY]; ring
      rw [hu_val y, hcu, zmod_val_neg_one_sub Y]
    have hwyx : w (y - x) = (Y - X).val := by
      have hcw : (w 0 : ZMod p) + a * (y - x) = Y - X := by
        rw [hX, hY]
        dsimp [c_u]
        rw [h2m_mod]
        ring
      rw [hw_val (y - x), hcw]
    have hnat := hrel_nat x y
    rw [hvx, huy, hwyx, h2m, zmod_val_sub_eq X Y] at hnat
    have hXlt : X.val < p := ZMod.val_lt X
    have hYlt : Y.val < p := ZMod.val_lt Y
    rw [kissSomlaiSet_iff]
    change (x, y) ∈ S' ↔ Y.val < X.val
    by_cases hS : (x, y) ∈ S' <;> by_cases hlt : Y.val < X.val <;>
      simp only [hS, hlt, ↓reduceIte] at hnat ⊢ <;> omega
  refine ⟨τ, ?_⟩
  ext Q
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact (hmem x y).mp hxy
  · intro hQ
    refine ⟨τ.symm Q, ?_, τ.apply_symm_apply Q⟩
    rw [hmem (τ.symm Q).1 (τ.symm Q).2, Prod.mk.eta, τ.apply_symm_apply]
    exact hQ

/-- **Kiss–Somlai Uniqueness Classification (`[KS24, Theorem 1.1]`, Result `Res:KissSomlai`)**:
for any prime `p > 2`, every subset `S` of `AG(2, p)` whose cardinality is divisible by `p` and
which has exactly `3` special directions is mapped by some affine equivalence of
`ZMod p × ZMod p` to `kissSomlaiSet p` or its complement `Finset.univ \ kissSomlaiSet p`. -/
theorem kissSomlai_three_special_directions_classification {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {S : Finset (ZMod p × ZMod p)} (hdvd : p ∣ S.card)
    (hD : ∃ D : Finset (Option (ZMod p)),
      D.card = 3 ∧ ∀ d : Option (ZMod p), d ∈ D ↔ IsSpecialDirection S d) :
    ∃ φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p),
      S.image φ = kissSomlaiSet p ∨ S.image φ = Finset.univ \ kissSomlaiSet p := by
  classical
  obtain ⟨k, hcard⟩ := hdvd
  obtain ⟨D, hDcard, hDmem⟩ := hD
  obtain ⟨d₁, d₂, d₃, hd₁₂, hd₁₃, hd₂₃, rfl⟩ := Finset.card_eq_three.mp hDcard
  obtain ⟨ψ, hψ0, hψ1, hψn⟩ := exists_affineEquiv_three_dirs hd₁₂ hd₁₃ hd₂₃
  have hψ_inj : Function.Injective (affineEquivDir ψ) := fun x y hxy ↦ by
    have := congrArg (affineEquivDir ψ.symm) hxy
    rwa [affineEquivDir_symm_apply, affineEquivDir_symm_apply] at this
  let S' := S.image ψ
  have hS'_card : S'.card = p * k := (Finset.card_image_of_injective S ψ.injective).trans hcard
  have hS'_spec : ∀ d : Option (ZMod p),
      IsSpecialDirection S' d ↔ d = some 0 ∨ d = some 1 ∨ d = none := by
    intro d
    rw [isSpecialDirection_image_affineEquiv_iff, ← hDmem]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hψ0, ← hψ1, ← hψn, hψ_inj.eq_iff]
  obtain ⟨hk_cases, hk_half⟩ := kissSomlai_std_dirs_analysis hp hS'_card hS'_spec
  rcases hk_cases with hk | hk
  · obtain ⟨τ, hτ⟩ := hk_half hk
    refine ⟨ψ.trans τ, Or.inl ?_⟩
    rw [← hτ]
    ext Q
    simp only [S', Finset.mem_image]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨ψ P, ⟨P, hP, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨P, hP, rfl⟩
  · let S'' := Finset.univ \ S'
    have hS''_card : S''.card = p * ((p - 1) / 2) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S'), Finset.card_univ,
        Fintype.card_prod, ZMod.card, hS'_card, hk]
      obtain ⟨m, hm⟩ := ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp))
      have hm2 : (p - 1) / 2 = m := by omega
      rw [hm2, hm]
      ring_nf
      omega
    have hS''_spec : ∀ d : Option (ZMod p),
        IsSpecialDirection S'' d ↔ d = some 0 ∨ d = some 1 ∨ d = none := by
      intro d
      rw [isSpecialDirection_compl_iff, hS'_spec]
    obtain ⟨_, hk''_half⟩ := kissSomlai_std_dirs_analysis hp hS''_card hS''_spec
    obtain ⟨τ, hτ⟩ := hk''_half rfl
    refine ⟨ψ.trans τ, Or.inr ?_⟩
    have himg_compl : S''.image τ = Finset.univ \ (S'.image τ) := by
      ext Q
      simp only [S'', Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨P, hPn, rfl⟩ ⟨P', hP', hEq⟩
        exact hPn (τ.injective hEq ▸ hP')
      · intro hQn
        refine ⟨τ.symm Q, fun hmem ↦ hQn ⟨τ.symm Q, hmem, τ.apply_symm_apply Q⟩,
          τ.apply_symm_apply Q⟩
    rw [himg_compl] at hτ
    have hS'τ : S'.image τ = Finset.univ \ kissSomlaiSet p := by
      ext Q
      have hiff := Finset.ext_iff.mp hτ Q
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff ⊢
      tauto
    have htrans : S.image (ψ.trans τ) = S'.image τ := by
      ext Q
      simp only [S', Finset.mem_image]
      constructor
      · rintro ⟨P, hP, rfl⟩
        exact ⟨ψ P, ⟨P, hP, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
        exact ⟨P, hP, rfl⟩
    exact htrans.trans hS'τ

end KissSomlaiClassification

end Papers.arxiv_2411_19202
