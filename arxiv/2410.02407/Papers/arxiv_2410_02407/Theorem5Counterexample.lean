module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.SupportToolkit

/-!
# Counterexample to Unrepaired Theorem 5 (`ms.tex:331–340`)

Formalizes an explicit `d = 3`, `N = 16` Heisenberg–Weyl covariant qudit code
`theorem5CounterexampleCode` proving that the literal statement of Theorem 5 (`ms.tex:331–340`),
which omits condition `(C5)` (`CondC5`), is false (`literal_theorem5_counterexample`) under
standard Lean axioms.

The witness logical `|0̄⟩` is supported on six weight vectors in `Uset 3 16 0`:
`(13, 0, 3)`, `(0, 2, 14)`, `(7, 0, 9)`, `(0, 8, 8)`, `(3, 8, 5)`, and `(5, 10, 1)` with
squared amplitudes `4/21`, `8/63`, `8/63`, `1/9`, `8/63`, `20/63` and a negative sign on
`(7, 0, 9)`. Its intra-support `ℓ¹` distances exceed `4`, while cyclic shift by `1` places
`(13, 0, 3)` at distance `2` from `(14, 0, 2)` and `(7, 0, 9)` at distance `2` from
`(8, 0, 8)`. These two pairs cancel in `(C1)` and `(C2)` because
`√(4/21 · 8/63 · 42) - √(8/63 · 1/9 · 72) = 0`, yet fail to cancel against `opD 0`
(`14 - 8 = 6 ≠ 0`), violating `(C5)` and `IsQECC`.

## Main declarations

- `theorem5CounterexampleCode`: the `d = 3`, `N = 16` counterexample code.
- `theorem5CounterexampleCode_isQuditCode`: verification of `IsQuditCode`.
- `theorem5CounterexampleCode_condC1`, `theorem5CounterexampleCode_condC2`,
  `theorem5CounterexampleCode_condC3`, `theorem5CounterexampleCode_condC4`: verification of
  `(C1)`–`(C4)`.
- `theorem5CounterexampleCode_condC5_false`: disproof of `(C5)` on `opS 0 2` and `opD 0`.
- `theorem5CounterexampleCode_not_isQECC`: disproof of `IsQECC`.
- `literal_theorem5_counterexample`: existence counterexample to unrepaired Theorem 5.

## Source correspondence

- `ms.tex:331–340`: literal Theorem 5 without `(C5)`.

## Formalization Notes

- Refutes literal Theorem 5 (`ms.tex:331–340`); see `reduced_kl_conditions` in
  `KnillLaflamme.lean` for the repaired theorem including `(C5)`.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Weight vectors, amplitudes, and combinatorial separation -/

private theorem zmod3_ne01 : (0 : ZMod 3) ≠ 1 := by decide
private theorem zmod3_ne02 : (0 : ZMod 3) ≠ 2 := by decide
private theorem zmod3_ne12 : (1 : ZMod 3) ≠ 2 := by decide

private theorem zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private theorem fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private def mkW (a b c : ℕ) (h : a + b + c = 16) : WeightVec 3 16 :=
  ⟨fun ξ => if ξ = 0 then a else if ξ = 1 then b else c, by
    have hsum : ∑ ξ : ZMod 3, (if ξ = 0 then a else if ξ = 1 then b else c) = a + b + c := by
      change (∑ ξ : Fin 3, if ξ = 0 then a else if ξ = 1 then b else c) = a + b + c
      rw [Fin.sum_univ_three]
      simp [Fin.ext_iff]
    exact hsum.trans h⟩

private theorem mkW_zero (a b c : ℕ) (h : a + b + c = 16) : (mkW a b c h).1 0 = a := by
  simp [mkW]

private theorem mkW_one (a b c : ℕ) (h : a + b + c = 16) : (mkW a b c h).1 1 = b := by
  simp [mkW, zmod3_ne01.symm]

private theorem mkW_two (a b c : ℕ) (h : a + b + c = 16) : (mkW a b c h).1 2 = c := by
  simp [mkW, zmod3_ne02.symm, zmod3_ne12.symm]

private theorem weightedSum_mkW (a b c : ℕ) (h : a + b + c = 16) :
    weightedSum (mkW a b c h) = ((b + 2 * c : ℕ) : ZMod 3) := by
  rw [weightedSum_def]
  have hsum : ∑ ξ : ZMod 3, ξ * ((mkW a b c h).1 ξ : ZMod 3) =
      0 * ((mkW a b c h).1 0 : ZMod 3) + 1 * ((mkW a b c h).1 1 : ZMod 3) +
        2 * ((mkW a b c h).1 2 : ZMod 3) :=
    Fin.sum_univ_three (fun ξ : ZMod 3 => ξ * ((mkW a b c h).1 ξ : ZMod 3))
  rw [hsum, mkW_zero, mkW_one, mkW_two]
  push_cast
  ring

private theorem l1Dist_mkW (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (h₁ : a₁ + b₁ + c₁ = 16)
    (h₂ : a₂ + b₂ + c₂ = 16) :
    l1Dist (mkW a₁ b₁ c₁ h₁) (mkW a₂ b₂ c₂ h₂) =
      Int.natAbs ((a₁ : ℤ) - a₂) + Int.natAbs ((b₁ : ℤ) - b₂) +
        Int.natAbs ((c₁ : ℤ) - c₂) := by
  rw [l1Dist_def]
  change (∑ ξ : Fin 3,
      Int.natAbs (((mkW a₁ b₁ c₁ h₁).1 ξ : ℤ) - ((mkW a₂ b₂ c₂ h₂).1 ξ : ℤ))) = _
  rw [Fin.sum_univ_three]
  change Int.natAbs (((mkW a₁ b₁ c₁ h₁).1 0 : ℤ) - ((mkW a₂ b₂ c₂ h₂).1 0 : ℤ)) +
      Int.natAbs (((mkW a₁ b₁ c₁ h₁).1 1 : ℤ) - ((mkW a₂ b₂ c₂ h₂).1 1 : ℤ)) +
      Int.natAbs (((mkW a₁ b₁ c₁ h₁).1 2 : ℤ) - ((mkW a₂ b₂ c₂ h₂).1 2 : ℤ)) = _
  rw [mkW_zero, mkW_one, mkW_two, mkW_zero, mkW_one, mkW_two]

private theorem shiftWeight_mkW_one (a b c : ℕ) (h : a + b + c = 16) :
    shiftWeight (mkW a b c h) 1 = mkW c a b (by omega) := by
  ext ξ
  rw [shiftWeight_apply]
  rcases zmod3_cases ξ with rfl | rfl | rfl
  · have h01 : (0 : ZMod 3) - 1 = 2 := by decide
    rw [h01, mkW_two, mkW_zero]
  · have h11 : (1 : ZMod 3) - 1 = 0 := by decide
    rw [h11, mkW_zero, mkW_one]
  · have h21 : (2 : ZMod 3) - 1 = 1 := by decide
    rw [h21, mkW_one, mkW_two]

private def wVec : Fin 6 → WeightVec 3 16
  | 0 => mkW 13 0 3 (by decide)
  | 1 => mkW 0 2 14 (by decide)
  | 2 => mkW 7 0 9 (by decide)
  | 3 => mkW 0 8 8 (by decide)
  | 4 => mkW 3 8 5 (by decide)
  | 5 => mkW 5 10 1 (by decide)

private noncomputable def wProb : Fin 6 → ℝ
  | 0 => 4 / 21
  | 1 => 8 / 63
  | 2 => 8 / 63
  | 3 => 1 / 9
  | 4 => 8 / 63
  | 5 => 20 / 63

private noncomputable def wCoeff : Fin 6 → ℂ
  | 0 => (Real.sqrt (4 / 21 : ℝ) : ℂ)
  | 1 => (Real.sqrt (8 / 63 : ℝ) : ℂ)
  | 2 => -(Real.sqrt (8 / 63 : ℝ) : ℂ)
  | 3 => (Real.sqrt (1 / 9 : ℝ) : ℂ)
  | 4 => (Real.sqrt (8 / 63 : ℝ) : ℂ)
  | 5 => (Real.sqrt (20 / 63 : ℝ) : ℂ)

private theorem wVec_weightedSum_zero : ∀ i : Fin 6, weightedSum (wVec i) = 0 := by
  intro i
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [wVec, weightedSum_mkW]
      decide

private theorem wVec_l1Dist_gt_four :
    ∀ i j : Fin 6, i ≠ j → 4 < l1Dist (wVec i) (wVec j) := by
  intro i j hij
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hij | (simp only [wVec, l1Dist_mkW]; decide)

private theorem wVec_shift_l1Dist_gt_four :
    ∀ i j : Fin 6, (i, j) ≠ (0, 1) → (i, j) ≠ (2, 3) →
      4 < l1Dist (wVec i) (shiftWeight (wVec j) 1) := by
  intro i j h01 h23
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl h01
    | exact absurd rfl h23
    | (simp only [wVec, shiftWeight_mkW_one, l1Dist_mkW]; decide)

private theorem wVec_injective : Function.Injective wVec := by
  intro i j hij
  by_contra hne
  have hgt := wVec_l1Dist_gt_four i j hne
  rw [hij, l1Dist_self] at hgt
  omega

private def suppFinset : Finset (WeightVec 3 16) :=
  Finset.univ.image wVec

private noncomputable def coeffMap (u : WeightVec 3 16) : ℂ :=
  ∑ i : Fin 6, if wVec i = u then wCoeff i else 0

private theorem coeffMap_wVec (j : Fin 6) : coeffMap (wVec j) = wCoeff j := by
  rw [coeffMap, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [wVec_injective.ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem sum_suppFinset {α : Type*} [AddCommMonoid α] (f : WeightVec 3 16 → α) :
    ∑ u ∈ suppFinset, f u = ∑ i : Fin 6, f (wVec i) := by
  rw [suppFinset, Finset.sum_image]
  intro i _ j _ hij
  exact wVec_injective hij

private theorem wCoeff_normSq (i : Fin 6) : Complex.normSq (wCoeff i) = wProb i := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [wCoeff, wProb, Complex.normSq_neg, Complex.normSq_ofReal] <;>
    exact Real.mul_self_sqrt (by norm_num)

private theorem sum_wProb_eq_one : ∑ i : Fin 6, wProb i = 1 := by
  rw [Fin.sum_univ_six]
  norm_num [wProb]

private theorem wCoeff_conj (i : Fin 6) : starRingEnd ℂ (wCoeff i) = wCoeff i := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wCoeff]

private theorem ketZero_norm :
    ‖∑ u ∈ suppFinset, coeffMap u • symUnitVec u‖ = 1 := by
  rw [norm_sum_symUnitVec_eq_one_iff, sum_suppFinset]
  simp_rw [coeffMap_wVec, wCoeff_normSq]
  exact sum_wProb_eq_one

private theorem ketZero_opZ :
    opZ 3 16 (∑ u ∈ suppFinset, coeffMap u • symUnitVec u) =
      ∑ u ∈ suppFinset, coeffMap u • symUnitVec u := by
  refine opZ_sum_symUnitVec_eq_self suppFinset coeffMap fun u hu => ?_
  rw [suppFinset, Finset.mem_image] at hu
  rcases hu with ⟨i, _, rfl⟩
  rw [mem_Uset_iff]
  exact wVec_weightedSum_zero i

private theorem hCoprime16_3 : Nat.Coprime 16 3 := by decide

/-- Explicit `d = 3`, `N = 16` Heisenberg–Weyl covariant code serving as a counterexample to
unrepaired Theorem 5 (`ms.tex:331–340`). -/
noncomputable def theorem5CounterexampleCode : QuditSpace 3 →ₗᵢ[ℂ] symSpace 3 16 :=
  mkCodeFromZero hCoprime16_3 (∑ u ∈ suppFinset, coeffMap u • symUnitVec u)
    ketZero_norm ketZero_opZ

theorem theorem5CounterexampleCode_isQuditCode : IsQuditCode theorem5CounterexampleCode :=
  mkCodeFromZero_isQuditCode hCoprime16_3 (∑ u ∈ suppFinset, coeffMap u • symUnitVec u)
    ketZero_norm ketZero_opZ

/-! ### Moment identities and verification of `(C3)` and `(C4)` -/

private theorem sum_prob_coord (a : ZMod 3) :
    ∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 a : ℂ) = (16 / 3 : ℂ) := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    · rw [Fin.sum_univ_six]
      simp only [wVec, wProb, mkW_zero, mkW_one, mkW_two]
      norm_num

private theorem sum_prob_coord_mul (a b : ZMod 3) :
    ∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 a : ℂ) * ((wVec i).1 b : ℂ) =
      if a = b then (2992 / 63 : ℂ) else (1192 / 63 : ℂ) := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    · rw [Fin.sum_univ_six]
      simp only [wVec, wProb, mkW_zero, mkW_one, mkW_two, zmod3_ne01, zmod3_ne02, zmod3_ne12,
        zmod3_ne01.symm, zmod3_ne02.symm, zmod3_ne12.symm, ↓reduceIte]
      norm_num

theorem theorem5CounterexampleCode_condC3 : CondC3 theorem5CounterexampleCode := by
  rw [condC3_iff]
  refine ⟨0, fun k => ?_⟩
  rw [theorem5CounterexampleCode, inner_mkCodeFromZero_opD_sum, sum_suppFinset]
  simp_rw [coeffMap_wVec, wCoeff_normSq, mul_sub, Finset.sum_sub_distrib]
  rw [sum_prob_coord, sum_prob_coord, sub_self]

theorem theorem5CounterexampleCode_condC4 : CondC4 theorem5CounterexampleCode := by
  rw [condC4_iff]
  intro l hl
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases hl01 with rfl | rfl
  · refine ⟨(-200 / 7 : ℂ), fun k => ?_⟩
    rw [theorem5CounterexampleCode, inner_opD_opD_mkCodeFromZero_sum, sum_suppFinset]
    simp_rw [coeffMap_wVec, wCoeff_normSq]
    have h32 : ((3 - 2 : ℕ) : ZMod 3) = 1 := by decide
    simp only [Nat.cast_zero, h32]
    have hexp :
        ∑ i : Fin 6, (wProb i : ℂ) *
            ((((wVec i).1 (0 - k) : ℂ) - ((wVec i).1 (0 + 1 - k) : ℂ)) *
              (((wVec i).1 (1 - k) : ℂ) - ((wVec i).1 (1 + 1 - k) : ℂ))) =
          (∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 (0 - k) : ℂ) * ((wVec i).1 (1 - k) : ℂ)) -
          (∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 (0 - k) : ℂ) * ((wVec i).1 (2 - k) : ℂ)) -
          (∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 (1 - k) : ℂ) * ((wVec i).1 (1 - k) : ℂ)) +
          (∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 (1 - k) : ℂ) *
            ((wVec i).1 (2 - k) : ℂ)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h11 : (0 + 1 - k : ZMod 3) = 1 - k := by ring
      have h12 : (1 + 1 - k : ZMod 3) = 2 - k := by ring
      rw [h11, h12]
      ring
    rw [hexp, sum_prob_coord_mul, sum_prob_coord_mul, sum_prob_coord_mul, sum_prob_coord_mul]
    have hk01 : (0 - k : ZMod 3) ≠ 1 - k := fun h => zmod3_ne01 (sub_left_inj.mp h)
    have hk02 : (0 - k : ZMod 3) ≠ 2 - k := fun h => zmod3_ne02 (sub_left_inj.mp h)
    have hk12 : (1 - k : ZMod 3) ≠ 2 - k := fun h => zmod3_ne12 (sub_left_inj.mp h)
    simp only [hk01, hk02, hk12, ↓reduceIte]
    norm_num
  · refine ⟨(400 / 7 : ℂ), fun k => ?_⟩
    rw [theorem5CounterexampleCode, inner_opD_opD_mkCodeFromZero_sum, sum_suppFinset]
    simp_rw [coeffMap_wVec, wCoeff_normSq]
    have h32 : ((3 - 2 : ℕ) : ZMod 3) = 1 := by decide
    simp only [h32]
    have hexp :
        ∑ i : Fin 6, (wProb i : ℂ) *
            ((((wVec i).1 (1 - k) : ℂ) - ((wVec i).1 (1 + 1 - k) : ℂ)) *
              (((wVec i).1 (1 - k) : ℂ) - ((wVec i).1 (1 + 1 - k) : ℂ))) =
          (∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 (1 - k) : ℂ) * ((wVec i).1 (1 - k) : ℂ)) -
          2 * (∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 (1 - k) : ℂ) * ((wVec i).1 (2 - k) : ℂ)) +
          (∑ i : Fin 6, (wProb i : ℂ) * ((wVec i).1 (2 - k) : ℂ) *
            ((wVec i).1 (2 - k) : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (1 + 1 - k : ZMod 3) = 2 - k := by ring
      rw [h2]
      ring
    rw [hexp, sum_prob_coord_mul, sum_prob_coord_mul, sum_prob_coord_mul]
    have hk12 : (1 - k : ZMod 3) ≠ 2 - k := fun h => zmod3_ne12 (sub_left_inj.mp h)
    simp only [hk12, ↓reduceIte]
    norm_num

/-! ### Off-diagonal cancellation, `(C1)`, `(C2)`, and disproof of `(C5)` and `IsQECC` -/

private theorem double_sum_shift_one (F : WeightVec 3 16 → WeightVec 3 16 → ℂ)
    (hvan : ∀ u v, 4 < l1Dist u v → F u v = 0) :
    (∑ i : Fin 6, ∑ j : Fin 6,
      starRingEnd ℂ (wCoeff i) * wCoeff j * F (wVec i) (shiftWeight (wVec j) 1)) =
      wCoeff 0 * wCoeff 1 * F (wVec 0) (shiftWeight (wVec 1) 1) +
      wCoeff 2 * wCoeff 3 * F (wVec 2) (shiftWeight (wVec 3) 1) := by
  have hinner : ∀ i : Fin 6,
      (∑ j : Fin 6, starRingEnd ℂ (wCoeff i) * wCoeff j * F (wVec i) (shiftWeight (wVec j) 1)) =
        if i = 0 then wCoeff 0 * wCoeff 1 * F (wVec 0) (shiftWeight (wVec 1) 1)
        else if i = 2 then wCoeff 2 * wCoeff 3 * F (wVec 2) (shiftWeight (wVec 3) 1)
        else 0 := by
    intro i
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Finset.sum_eq_single (1 : Fin 6)]
      · simp [wCoeff_conj 0]
      · intro j _ hj1
        have hpair : ((0 : Fin 6), j) ≠ (0, 1) := fun h => hj1 (congrArg Prod.snd h)
        have hpair2 : ((0 : Fin 6), j) ≠ (2, 3) := by simp
        rw [hvan _ _ (wVec_shift_l1Dist_gt_four 0 j hpair hpair2), mul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hvan _ _ (wVec_shift_l1Dist_gt_four 1 j (by simp) (by simp)), mul_zero]
    · rw [Finset.sum_eq_single (3 : Fin 6)]
      · simp [wCoeff_conj 2]
      · intro j _ hj3
        have hpair2 : ((2 : Fin 6), j) ≠ (2, 3) := fun h => hj3 (congrArg Prod.snd h)
        rw [hvan _ _ (wVec_shift_l1Dist_gt_four 2 j (by simp) hpair2), mul_zero]
      · intro h; exact absurd (Finset.mem_univ 3) h
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hvan _ _ (wVec_shift_l1Dist_gt_four 3 j (by simp) (by simp)), mul_zero]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hvan _ _ (wVec_shift_l1Dist_gt_four 4 j (by simp) (by simp)), mul_zero]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hvan _ _ (wVec_shift_l1Dist_gt_four 5 j (by simp) (by simp)), mul_zero]
  simp_rw [hinner, Fin.sum_univ_six]
  simp

private theorem shift_v0_eq : shiftWeight (wVec 1) 1 = mkW 14 0 2 (by decide) :=
  shiftWeight_mkW_one 0 2 14 (by decide)

private theorem shift_v1_eq : shiftWeight (wVec 3) 1 = mkW 8 0 8 (by decide) :=
  shiftWeight_mkW_one 0 8 8 (by decide)

private theorem sqrt_cancel_real :
    Real.sqrt (4 / 21 : ℝ) * Real.sqrt (8 / 63 : ℝ) * Real.sqrt 42 =
      Real.sqrt (8 / 63 : ℝ) * Real.sqrt (1 / 9 : ℝ) * Real.sqrt 72 := by
  have hl : 0 ≤ Real.sqrt (4 / 21 : ℝ) * Real.sqrt (8 / 63 : ℝ) * Real.sqrt 42 := by positivity
  have hr : 0 ≤ Real.sqrt (8 / 63 : ℝ) * Real.sqrt (1 / 9 : ℝ) * Real.sqrt 72 := by positivity
  refine (sq_eq_sq₀ hl hr).mp ?_
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 21),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 63),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 42),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 9),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 72)]
  norm_num

private theorem wCoeff_sqrt_cancel :
    wCoeff 0 * wCoeff 1 * (Real.sqrt 42 : ℂ) +
      wCoeff 2 * wCoeff 3 * (Real.sqrt 72 : ℂ) = 0 := by
  have hreal : (Real.sqrt (4 / 21 : ℝ) : ℂ) * (Real.sqrt (8 / 63 : ℝ) : ℂ) *
      (Real.sqrt 42 : ℂ) =
      (Real.sqrt (8 / 63 : ℝ) : ℂ) * (Real.sqrt (1 / 9 : ℝ) : ℂ) * (Real.sqrt 72 : ℂ) := by
    exact_mod_cast sqrt_cancel_real
  simp only [wCoeff]
  linear_combination hreal

private noncomputable def flipPhase : FlipKind → Bool → ℂ
  | .sym, _ => 1
  | .antisym, true => -Complex.I
  | .antisym, false => Complex.I

private theorem flipOp_symUnitVec_phase {d N : ℕ} [NeZero d] (Γ : FlipKind) {p q : ZMod d}
    (hpq : p ≠ q) (u : WeightVec d N) :
    flipOp Γ p q (symUnitVec u) =
      (if hq : 0 < u.1 q then
          (flipPhase Γ true * (Real.sqrt (((u.1 p + 1) * u.1 q : ℕ) : ℝ) : ℂ)) •
            symUnitVec (stepWeight u p q hpq hq)
        else 0) +
      (if hp : 0 < u.1 p then
          (flipPhase Γ false * (Real.sqrt (((u.1 q + 1) * u.1 p : ℕ) : ℝ) : ℂ)) •
            symUnitVec (stepWeight u q p hpq.symm hp)
        else 0) := by
  cases Γ with
  | sym =>
    simp only [flipOp_sym, flipPhase, one_mul]
    exact opS_symUnitVec hpq u
  | antisym =>
    simp only [flipOp_antisym, flipPhase]
    exact opA_symUnitVec hpq u

private theorem inner_mkW_opS_mkW {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    (h1 : a + 0 + b = 16) (h2 : (a + 1) + 0 + (b - 1) = 16)
    {p q : ZMod 3} (hpq : p ≠ q) :
    ⟪symUnitVec (mkW a 0 b h1), opS p q (symUnitVec (mkW (a + 1) 0 (b - 1) h2))⟫_ℂ =
      (if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) then
        (Real.sqrt ((b * (a + 1) : ℕ) : ℝ) : ℂ) else 0) := by
  set u := mkW a 0 b h1
  set v := mkW (a + 1) 0 (b - 1) h2
  rw [opS_symUnitVec hpq v, inner_add_right]
  have h1c : ∀ (hq : 0 < v.1 q),
      ⟪symUnitVec u, (Real.sqrt (((v.1 p + 1) * v.1 q : ℕ) : ℝ) : ℂ) •
        symUnitVec (stepWeight v p q hpq hq)⟫_ℂ =
      if p = 2 ∧ q = 0 then (Real.sqrt ((b * (a + 1) : ℕ) : ℝ) : ℂ) else 0 := by
    intro hq
    rw [inner_smul_right (𝕜 := ℂ), inner_symUnitVec]
    rcases zmod3_cases p with rfl | rfl | rfl <;> rcases zmod3_cases q with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exfalso; simp [v, mkW_one] at hq
    · have hne : u ≠ stepWeight v 0 2 hpq hq := by
        intro heq
        have h0 := congrArg (fun t : WeightVec 3 16 => t.1 0) heq
        simp only [u, v, stepWeight_apply, mkW_zero, ↓reduceIte] at h0
        omega
      simp [hne, zmod3_ne02]
    · have hne : u ≠ stepWeight v 1 0 hpq hq := by
        intro heq
        have h1' := congrArg (fun t : WeightVec 3 16 => t.1 1) heq
        simp only [u, v, stepWeight_apply, mkW_one, ↓reduceIte] at h1'
        omega
      simp [hne, zmod3_ne12]
    · exact absurd rfl hpq
    · have hne : u ≠ stepWeight v 1 2 hpq hq := by
        intro heq
        have h1' := congrArg (fun t : WeightVec 3 16 => t.1 1) heq
        simp only [u, v, stepWeight_apply, mkW_one, ↓reduceIte] at h1'
        omega
      simp [hne, zmod3_ne12]
    · have heq : u = stepWeight v 2 0 hpq hq := by
        ext ξ
        rcases zmod3_cases ξ with rfl | rfl | rfl
        · simp [u, v, stepWeight_apply, mkW_zero, zmod3_ne02]
        · simp [u, v, stepWeight_apply, mkW_one, zmod3_ne01.symm, zmod3_ne12]
        · simp [u, v, stepWeight_apply, mkW_two]; omega
      simp [heq, v, mkW_zero, mkW_two, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    · exfalso; simp [v, mkW_one] at hq
    · exact absurd rfl hpq
  have h2c : ∀ (hp : 0 < v.1 p),
      ⟪symUnitVec u, (Real.sqrt (((v.1 q + 1) * v.1 p : ℕ) : ℝ) : ℂ) •
        symUnitVec (stepWeight v q p hpq.symm hp)⟫_ℂ =
      if p = 0 ∧ q = 2 then (Real.sqrt ((b * (a + 1) : ℕ) : ℝ) : ℂ) else 0 := by
    intro hp
    rw [inner_smul_right (𝕜 := ℂ), inner_symUnitVec]
    rcases zmod3_cases p with rfl | rfl | rfl <;> rcases zmod3_cases q with rfl | rfl | rfl
    · exact absurd rfl hpq
    · have hne : u ≠ stepWeight v 1 0 hpq.symm hp := by
        intro heq
        have h1' := congrArg (fun t : WeightVec 3 16 => t.1 1) heq
        simp only [u, v, stepWeight_apply, mkW_one, ↓reduceIte] at h1'
        omega
      simp [hne, zmod3_ne12]
    · have heq : u = stepWeight v 2 0 hpq.symm hp := by
        ext ξ
        rcases zmod3_cases ξ with rfl | rfl | rfl
        · simp [u, v, stepWeight_apply, mkW_zero, zmod3_ne02]
        · simp [u, v, stepWeight_apply, mkW_one, zmod3_ne01.symm, zmod3_ne12]
        · simp [u, v, stepWeight_apply, mkW_two]; omega
      simp [heq, v, mkW_zero, mkW_two, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    · exfalso; simp [v, mkW_one] at hp
    · exact absurd rfl hpq
    · exfalso; simp [v, mkW_one] at hp
    · have hne : u ≠ stepWeight v 0 2 hpq.symm hp := by
        intro heq
        have h0 := congrArg (fun t : WeightVec 3 16 => t.1 0) heq
        simp only [u, v, stepWeight_apply, mkW_zero, ↓reduceIte] at h0
        omega
      simp [hne, zmod3_ne02.symm]
    · have hne : u ≠ stepWeight v 1 2 hpq.symm hp := by
        intro heq
        have h1' := congrArg (fun t : WeightVec 3 16 => t.1 1) heq
        simp only [u, v, stepWeight_apply, mkW_one, ↓reduceIte] at h1'
        omega
      simp [hne, zmod3_ne02.symm]
    · exact absurd rfl hpq
  rcases zmod3_cases p with rfl | rfl | rfl <;> rcases zmod3_cases q with rfl | rfl | rfl
  · exact absurd rfl hpq
  · have hq0 : ¬ 0 < v.1 1 := by simp [v, mkW_one]
    have hp0 : 0 < v.1 0 := by simp [v, mkW_zero]
    simp only [hq0, hp0, ↓reduceDIte, inner_zero_right, zero_add, h2c hp0]
    simp [zmod3_ne12]
  · have hq0 : 0 < v.1 2 := by simp [v, mkW_two]; omega
    have hp0 : 0 < v.1 0 := by simp [v, mkW_zero]
    simp only [hq0, hp0, ↓reduceDIte, h1c hq0, h2c hp0]
    simp [zmod3_ne02]
  · have hq0 : 0 < v.1 0 := by simp [v, mkW_zero]
    have hp0 : ¬ 0 < v.1 1 := by simp [v, mkW_one]
    simp only [hq0, hp0, ↓reduceDIte, inner_zero_right, add_zero, h1c hq0]
    simp [zmod3_ne01.symm]
  · exact absurd rfl hpq
  · have hq0 : 0 < v.1 2 := by simp [v, mkW_two]; omega
    have hp0 : ¬ 0 < v.1 1 := by simp [v, mkW_one]
    simp only [hq0, hp0, ↓reduceDIte, inner_zero_right, add_zero, h1c hq0]
    simp [zmod3_ne01.symm, zmod3_ne12]
  · have hq0 : 0 < v.1 0 := by simp [v, mkW_zero]
    have hp0 : 0 < v.1 2 := by simp [v, mkW_two]; omega
    simp only [hq0, hp0, ↓reduceDIte, h1c hq0, h2c hp0]
    simp [zmod3_ne02.symm]
  · have hq0 : ¬ 0 < v.1 1 := by simp [v, mkW_one]
    have hp0 : 0 < v.1 2 := by simp [v, mkW_two]; omega
    simp only [hq0, hp0, ↓reduceDIte, inner_zero_right, zero_add, h2c hp0]
    simp [zmod3_ne02.symm]
  · exact absurd rfl hpq

private theorem inner_code_zero_opS_one {p q : ZMod 3} (hpq : p ≠ q) :
    ⟪theorem5CounterexampleCode (logicalKet 0),
      opS p q (theorem5CounterexampleCode (logicalKet 1))⟫_ℂ = 0 := by
  rw [theorem5CounterexampleCode, mkCodeFromZero_logicalKet_sum, mkCodeFromZero_logicalKet_sum,
    map_sum, sum_inner]
  simp_rw [sum_suppFinset, coeffMap_wVec, shiftWeight_zero, inner_sum, map_smul,
    inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), ← mul_assoc]
  rw [double_sum_shift_one (fun u v => ⟪symUnitVec u, opS p q (symUnitVec v)⟫_ℂ)
    fun u v hlt => by
      rw [← flipOp_sym]
      exact inner_symUnitVec_flipOp_eq_zero_of_ne .sym hpq (by omega)]
  rw [shift_v0_eq, shift_v1_eq]
  have h0 := inner_mkW_opS_mkW (a := 13) (b := 3) (by omega) (by omega)
    (by decide) (by decide) hpq
  have h1 := inner_mkW_opS_mkW (a := 7) (b := 9) (by omega) (by omega)
    (by decide) (by decide) hpq
  change ⟪symUnitVec (mkW 13 0 3 (by decide)),
      opS p q (symUnitVec (mkW 14 0 2 (by decide)))⟫_ℂ = _ at h0
  change ⟪symUnitVec (mkW 7 0 9 (by decide)),
      opS p q (symUnitVec (mkW 8 0 8 (by decide)))⟫_ℂ = _ at h1
  rw [show wVec 0 = mkW 13 0 3 (by decide) from rfl,
    show wVec 2 = mkW 7 0 9 (by decide) from rfl, h0, h1]
  split_ifs
  · simpa using wCoeff_sqrt_cancel
  · simp

theorem theorem5CounterexampleCode_condC1 : CondC1 theorem5CounterexampleCode := by
  rw [condC1_iff]
  intro i j hij n hn1 hn2
  have hn : n = 1 := by omega
  subst hn
  have h1 : ((1 : ℕ) : ZMod 3) = 1 := by decide
  rw [h1]
  have hij_cases : j = i + 1 ∨ i = j + 1 := by
    rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | (left; decide) | (right; decide)
  rcases hij_cases with rfl | rfl
  · have hshift := inner_opS_shift theorem5CounterexampleCode_isQuditCode 0 1 0 1 i
    simp only [zero_add, add_comm 1 i] at hshift
    rw [hshift]
    exact inner_code_zero_opS_one (fun h => zmod3_ne01 (sub_left_inj.mp h))
  · rw [← inner_conj_symm, inner_opS_left]
    have hshift := inner_opS_shift theorem5CounterexampleCode_isQuditCode 0 1 0 1 j
    simp only [zero_add, add_comm 1 j] at hshift
    rw [hshift, inner_code_zero_opS_one (fun h => zmod3_ne01 (sub_left_inj.mp h)), map_zero]

private theorem stepWeight_mkW_ne {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    (h1 : a + 0 + b = 16) (h2 : (a + 1) + 0 + (b - 1) = 16)
    {x y z w : ZMod 3} (hxy : x ≠ y) (hy : 0 < (mkW a 0 b h1).1 y)
    (hzw : z ≠ w) (hw : 0 < (mkW (a + 1) 0 (b - 1) h2).1 w)
    (hne : ¬ (x = 1 ∧ y = 2 ∧ z = 1 ∧ w = 0)) :
    stepWeight (mkW a 0 b h1) x y hxy hy ≠
      stepWeight (mkW (a + 1) 0 (b - 1) h2) z w hzw hw := by
  intro heq
  have hc0 := congrArg (fun t : WeightVec 3 16 => t.1 0) heq
  have hc1 := congrArg (fun t : WeightVec 3 16 => t.1 1) heq
  have hy_cases : y = 0 ∨ y = 2 := by
    rcases zmod3_cases y with rfl | rfl | rfl
    · left; rfl
    · exfalso; simp [mkW_one] at hy
    · right; rfl
  have hw_cases : w = 0 ∨ w = 2 := by
    rcases zmod3_cases w with rfl | rfl | rfl
    · left; rfl
    · exfalso; simp [mkW_one] at hw
    · right; rfl
  rcases zmod3_cases x with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl <;>
    rcases zmod3_cases z with rfl | rfl | rfl <;> rcases hw_cases with rfl | rfl <;>
    simp only [stepWeight_apply, mkW_zero, mkW_one, zmod3_ne01, zmod3_ne02, zmod3_ne12,
      zmod3_ne01.symm, ↓reduceIte] at hc0 hc1
  all_goals
    first
    | exact absurd rfl hxy
    | exact absurd rfl hzw
    | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
    | omega

private theorem inner_step_step_mkW {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    (h1 : a + 0 + b = 16) (h2 : (a + 1) + 0 + (b - 1) = 16)
    {x y z w : ZMod 3} (hxy : x ≠ y) (hzw : z ≠ w) (c₁ c₂ : ℂ) :
    ⟪if hy : 0 < (mkW a 0 b h1).1 y then
        (c₁ * (Real.sqrt ((((mkW a 0 b h1).1 x + 1) *
          (mkW a 0 b h1).1 y : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight (mkW a 0 b h1) x y hxy hy)
      else 0,
      if hw : 0 < (mkW (a + 1) 0 (b - 1) h2).1 w then
        (c₂ * (Real.sqrt ((((mkW (a + 1) 0 (b - 1) h2).1 z + 1) *
          (mkW (a + 1) 0 (b - 1) h2).1 w : ℕ) : ℝ) : ℂ)) •
          symUnitVec (stepWeight (mkW (a + 1) 0 (b - 1) h2) z w hzw hw)
      else 0⟫_ℂ =
      if x = 1 ∧ y = 2 ∧ z = 1 ∧ w = 0 then
        starRingEnd ℂ c₁ * c₂ * (Real.sqrt ((b * (a + 1) : ℕ) : ℝ) : ℂ)
      else 0 := by
  by_cases hcond : x = 1 ∧ y = 2 ∧ z = 1 ∧ w = 0
  · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
    simp only [↓reduceIte, true_and]
    have hy0 : 0 < (mkW a 0 b h1).1 2 := by simp [mkW_two]; omega
    have hw0 : 0 < (mkW (a + 1) 0 (b - 1) h2).1 0 := by simp [mkW_zero]
    rw [dite_eq_left hy0, dite_eq_left hw0,
      inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ)]
    have hstep : stepWeight (mkW a 0 b h1) 1 2 hxy hy0 =
        stepWeight (mkW (a + 1) 0 (b - 1) h2) 1 0 hzw hw0 := by
      ext ξ
      rcases zmod3_cases ξ with rfl | rfl | rfl
      · simp [stepWeight_apply, mkW_zero, zmod3_ne02]
      · simp [stepWeight_apply, mkW_one]
      · simp [stepWeight_apply, mkW_two, zmod3_ne12.symm, zmod3_ne02.symm]
    rw [hstep, inner_symUnitVec, ite_eq_left rfl, mul_one]
    simp only [mkW_zero, mkW_one, mkW_two, zero_add, one_mul, map_mul]
    have hconj1 : starRingEnd ℂ (Real.sqrt (b : ℝ) : ℂ) = (Real.sqrt (b : ℝ) : ℂ) := by simp
    have hsq : (Real.sqrt (b : ℝ) : ℂ) * (Real.sqrt ((a + 1 : ℕ) : ℝ) : ℂ) =
        (Real.sqrt ((b * (a + 1) : ℕ) : ℝ) : ℂ) := by
      exact_mod_cast (Real.sqrt_mul (Nat.cast_nonneg b) ((a + 1 : ℕ) : ℝ)).symm
    rw [hconj1]
    calc starRingEnd ℂ c₁ * (Real.sqrt (b : ℝ) : ℂ) *
          (c₂ * (Real.sqrt ((a + 1 : ℕ) : ℝ) : ℂ))
        = starRingEnd ℂ c₁ * c₂ *
            ((Real.sqrt (b : ℝ) : ℂ) * (Real.sqrt ((a + 1 : ℕ) : ℝ) : ℂ)) := by ring
      _ = starRingEnd ℂ c₁ * c₂ * (Real.sqrt ((b * (a + 1) : ℕ) : ℝ) : ℂ) := by rw [hsq]
  · rw [ite_eq_right hcond]
    split_ifs with hy hw
    · rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), inner_symUnitVec,
        ite_eq_right (stepWeight_mkW_ne ha hb h1 h2 hxy hy hzw hw hcond), mul_zero, mul_zero]
    · exact inner_zero_right _
    · exact inner_zero_left _
    · exact inner_zero_left _

private theorem inner_mkW_flipOp_flipOp_mkW {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    (h1 : a + 0 + b = 16) (h2 : (a + 1) + 0 + (b - 1) = 16)
    (Γ Υ : FlipKind) {p q r s : ZMod 3} (hpq : p ≠ q) (hrs : r ≠ s) :
    ⟪flipOp Γ p q (symUnitVec (mkW a 0 b h1)),
      flipOp Υ r s (symUnitVec (mkW (a + 1) 0 (b - 1) h2))⟫_ℂ =
      (if ((p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)) ∧ ((r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)) then
        starRingEnd ℂ (flipPhase Γ (decide (p = 1))) * flipPhase Υ (decide (r = 1))
      else 0) * (Real.sqrt ((b * (a + 1) : ℕ) : ℝ) : ℂ) := by
  rw [flipOp_symUnitVec_phase Γ hpq, flipOp_symUnitVec_phase Υ hrs]
  have hadd : ∀ x y z w : symSpace 3 16,
      ⟪x + y, z + w⟫_ℂ = ⟪x, z⟫_ℂ + ⟪x, w⟫_ℂ + ⟪y, z⟫_ℂ + ⟪y, w⟫_ℂ := fun x y z w => by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  rw [hadd,
    inner_step_step_mkW ha hb h1 h2 hpq hrs,
    inner_step_step_mkW ha hb h1 h2 hpq hrs.symm,
    inner_step_step_mkW ha hb h1 h2 hpq.symm hrs,
    inner_step_step_mkW ha hb h1 h2 hpq.symm hrs.symm]
  have hp2' : ∀ P : Prop, (q = 1 ∧ p = 2 ∧ P) ↔ (p = 2 ∧ q = 1 ∧ P) := fun _ => by tauto
  have hr2' : (s = 1 ∧ r = 0) ↔ (r = 0 ∧ s = 1) := and_comm
  simp only [hp2', hr2']
  by_cases hp : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) <;>
    by_cases hr : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [zmod3_ne12]
    · simp [zmod3_ne12]
    · simp [zmod3_ne12.symm]
    · simp [zmod3_ne12.symm]
  · rcases not_or.mp hr with ⟨hr1, hr2⟩
    simp [hr1, hr2]
  · rcases not_or.mp hp with ⟨hp1, hp2⟩
    have hna : ∀ P : Prop, ¬ (p = 1 ∧ q = 2 ∧ P) := fun _ ⟨h1, h2, _⟩ => hp1 ⟨h1, h2⟩
    have hnb : ∀ P : Prop, ¬ (p = 2 ∧ q = 1 ∧ P) := fun _ ⟨h1, h2, _⟩ => hp2 ⟨h1, h2⟩
    simp [hp1, hp2, hna, hnb]
  · rcases not_or.mp hp with ⟨hp1, hp2⟩
    have hna : ∀ P : Prop, ¬ (p = 1 ∧ q = 2 ∧ P) := fun _ ⟨h1, h2, _⟩ => hp1 ⟨h1, h2⟩
    have hnb : ∀ P : Prop, ¬ (p = 2 ∧ q = 1 ∧ P) := fun _ ⟨h1, h2, _⟩ => hp2 ⟨h1, h2⟩
    simp [hp1, hp2, hna, hnb]

private theorem inner_code_zero_flipOp_flipOp_one (Γ Υ : FlipKind) {p q r s : ZMod 3}
    (hpq : p ≠ q) (hrs : r ≠ s) :
    ⟪flipOp Γ p q (theorem5CounterexampleCode (logicalKet 0)),
      flipOp Υ r s (theorem5CounterexampleCode (logicalKet 1))⟫_ℂ = 0 := by
  rw [theorem5CounterexampleCode, mkCodeFromZero_logicalKet_sum, mkCodeFromZero_logicalKet_sum,
    map_sum, map_sum, sum_inner]
  simp_rw [sum_suppFinset, coeffMap_wVec, shiftWeight_zero, inner_sum, map_smul,
    inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), ← mul_assoc]
  rw [double_sum_shift_one _ fun u v hlt =>
    inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt Γ Υ hpq hrs hlt]
  rw [shift_v0_eq, shift_v1_eq]
  have h0 := inner_mkW_flipOp_flipOp_mkW (a := 13) (b := 3) (by omega) (by omega)
    (by decide) (by decide) Γ Υ hpq hrs
  have h1 := inner_mkW_flipOp_flipOp_mkW (a := 7) (b := 9) (by omega) (by omega)
    (by decide) (by decide) Γ Υ hpq hrs
  change ⟪flipOp Γ p q (symUnitVec (mkW 13 0 3 (by decide))),
      flipOp Υ r s (symUnitVec (mkW 14 0 2 (by decide)))⟫_ℂ = _ at h0
  change ⟪flipOp Γ p q (symUnitVec (mkW 7 0 9 (by decide))),
      flipOp Υ r s (symUnitVec (mkW 8 0 8 (by decide)))⟫_ℂ = _ at h1
  rw [show wVec 0 = mkW 13 0 3 (by decide) from rfl,
    show wVec 2 = mkW 7 0 9 (by decide) from rfl, h0, h1]
  set K : ℂ :=
    if ((p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)) ∧ ((r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)) then
      starRingEnd ℂ (flipPhase Γ (decide (p = 1))) * flipPhase Υ (decide (r = 1))
    else 0
  have h42 : ((3 * (13 + 1) : ℕ) : ℝ) = 42 := by norm_num
  have h72 : ((9 * (7 + 1) : ℕ) : ℝ) = 72 := by norm_num
  rw [h42, h72]
  linear_combination K * wCoeff_sqrt_cancel

theorem theorem5CounterexampleCode_condC2 : CondC2 theorem5CounterexampleCode := by
  rw [condC2_iff]
  intro Γ Υ p q r s hpq hq hrs hs
  rw [condC2Pair_iff]
  have hne : ∀ i j : ZMod 3, i ≠ j →
      ⟪flipOp Γ (p : ZMod 3) (q : ZMod 3) (theorem5CounterexampleCode (logicalKet i)),
        flipOp Υ (r : ZMod 3) (s : ZMod 3)
          (theorem5CounterexampleCode (logicalKet j))⟫_ℂ = 0 := by
    intro i j hij
    have hpqZ : (p : ZMod 3) ≠ (q : ZMod 3) := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (lt_trans hpq hq), ZMod.val_natCast_of_lt hq] at hv
      omega
    have hrsZ : (r : ZMod 3) ≠ (s : ZMod 3) := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (lt_trans hrs hs), ZMod.val_natCast_of_lt hs] at hv
      omega
    have hij_cases : j = i + 1 ∨ i = j + 1 := by
      rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;>
        first | exact absurd rfl hij | (left; decide) | (right; decide)
    rcases hij_cases with rfl | rfl
    · have hshift := inner_flipOp_flipOp_shift theorem5CounterexampleCode_isQuditCode Γ Υ 0 1
        (p : ZMod 3) (q : ZMod 3) (r : ZMod 3) (s : ZMod 3) i
      simp only [zero_add, add_comm 1 i] at hshift
      rw [hshift]
      exact inner_code_zero_flipOp_flipOp_one Γ Υ
        (fun h => hpqZ (sub_left_inj.mp h)) (fun h => hrsZ (sub_left_inj.mp h))
    · rw [← inner_conj_symm]
      have hshift := inner_flipOp_flipOp_shift theorem5CounterexampleCode_isQuditCode Υ Γ 0 1
        (r : ZMod 3) (s : ZMod 3) (p : ZMod 3) (q : ZMod 3) j
      simp only [zero_add, add_comm 1 j] at hshift
      rw [hshift, inner_code_zero_flipOp_flipOp_one Υ Γ
        (fun h => hrsZ (sub_left_inj.mp h)) (fun h => hpqZ (sub_left_inj.mp h)), map_zero]
  by_cases hpair : (p, q) = (r, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hpqZ : (p : ZMod 3) ≠ (q : ZMod 3) := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (lt_trans hpq hq), ZMod.val_natCast_of_lt hq] at hv
      omega
    have hdiag : ∀ (k : ZMod 3) (Γ' Υ' : FlipKind),
        ⟪flipOp Γ' (p : ZMod 3) (q : ZMod 3) (theorem5CounterexampleCode (logicalKet k)),
          flipOp Υ' (p : ZMod 3) (q : ZMod 3) (theorem5CounterexampleCode (logicalKet k))⟫_ℂ =
          if Γ' = Υ' then (3056 / 63 : ℂ) else 0 := by
      intro k Γ' Υ'
      rw [theorem5CounterexampleCode,
        inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist hCoprime16_3 suppFinset coeffMap
          ketZero_norm ketZero_opZ (fun u hu v hv huv => by
            rw [suppFinset, Finset.mem_image] at hu hv
            rcases hu with ⟨i, _, rfl⟩
            rcases hv with ⟨j, _, rfl⟩
            exact wVec_l1Dist_gt_four i j (fun hij => huv (congrArg wVec hij)))
          Γ' Υ' hpqZ hpqZ k,
        sum_suppFinset]
      simp_rw [coeffMap_wVec, wCoeff_normSq]
      have hpqk : (p : ZMod 3) - k ≠ (q : ZMod 3) - k := fun h => hpqZ (sub_left_inj.mp h)
      cases Γ' <;> cases Υ'
      · simp only [flipOp_sym, ↓reduceIte]
        have hterm : ∀ i : Fin 6,
            (wProb i : ℂ) * ⟪opS (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k)),
              opS (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k))⟫_ℂ =
              2 * ((wProb i : ℂ) * ((wVec i).1 ((p : ZMod 3) - k) : ℂ) *
                ((wVec i).1 ((q : ZMod 3) - k) : ℂ)) +
              (wProb i : ℂ) * ((wVec i).1 ((p : ZMod 3) - k) : ℂ) +
              (wProb i : ℂ) * ((wVec i).1 ((q : ZMod 3) - k) : ℂ) := fun i => by
          rw [inner_opS_opS_symUnitVec_self hpqZ (shiftWeight (wVec i) k)]
          simp only [shiftWeight_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prob_coord,
          sum_prob_coord_mul, ite_eq_right hpqk]
        norm_num
      · simp only [flipOp_sym, flipOp_antisym]
        have hterm : ∀ i : Fin 6,
            (wProb i : ℂ) * ⟪opS (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k)),
              opA (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k))⟫_ℂ =
              Complex.I * ((wProb i : ℂ) * ((wVec i).1 ((p : ZMod 3) - k) : ℂ) -
                (wProb i : ℂ) * ((wVec i).1 ((q : ZMod 3) - k) : ℂ)) := fun i => by
          rw [inner_opS_opA_symUnitVec_self hpqZ (shiftWeight (wVec i) k)]
          simp only [shiftWeight_apply]
          ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_prob_coord]
        ring_nf
        exact (ite_eq_right (by decide)).symm
      · simp only [flipOp_sym, flipOp_antisym]
        have hterm : ∀ i : Fin 6,
            (wProb i : ℂ) * ⟪opA (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k)),
              opS (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k))⟫_ℂ =
              Complex.I * ((wProb i : ℂ) * ((wVec i).1 ((q : ZMod 3) - k) : ℂ) -
                (wProb i : ℂ) * ((wVec i).1 ((p : ZMod 3) - k) : ℂ)) := fun i => by
          rw [inner_opA_opS_symUnitVec_self hpqZ (shiftWeight (wVec i) k)]
          simp only [shiftWeight_apply]
          ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_prob_coord]
        ring_nf
        exact (ite_eq_right (by decide)).symm
      · simp only [flipOp_antisym, ↓reduceIte]
        have hterm : ∀ i : Fin 6,
            (wProb i : ℂ) * ⟪opA (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k)),
              opA (p : ZMod 3) (q : ZMod 3) (symUnitVec (shiftWeight (wVec i) k))⟫_ℂ =
              2 * ((wProb i : ℂ) * ((wVec i).1 ((p : ZMod 3) - k) : ℂ) *
                ((wVec i).1 ((q : ZMod 3) - k) : ℂ)) +
              (wProb i : ℂ) * ((wVec i).1 ((p : ZMod 3) - k) : ℂ) +
              (wProb i : ℂ) * ((wVec i).1 ((q : ZMod 3) - k) : ℂ) := fun i => by
          rw [inner_opA_opA_symUnitVec_self hpqZ (shiftWeight (wVec i) k)]
          simp only [shiftWeight_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prob_coord,
          sum_prob_coord_mul, ite_eq_right hpqk]
        norm_num
    refine ⟨if Γ = Υ then (3056 / 63 : ℂ) else 0, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      simpa using hdiag i Γ Υ
    · simp only [hij, ↓reduceIte]
      exact hne i j hij
  · refine ⟨0, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hpqZ : (p : ZMod 3) ≠ (q : ZMod 3) := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (lt_trans hpq hq), ZMod.val_natCast_of_lt hq] at hv
        omega
      have hrsZ : (r : ZMod 3) ≠ (s : ZMod 3) := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (lt_trans hrs hs), ZMod.val_natCast_of_lt hs] at hv
        omega
      rw [theorem5CounterexampleCode,
        inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist hCoprime16_3 suppFinset coeffMap
          ketZero_norm ketZero_opZ (fun u hu v hv huv => by
            rw [suppFinset, Finset.mem_image] at hu hv
            rcases hu with ⟨a, _, rfl⟩
            rcases hv with ⟨b, _, rfl⟩
            exact wVec_l1Dist_gt_four a b (fun hab => huv (congrArg wVec hab)))
          Γ Υ hpqZ hrsZ i]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [inner_flipOp_flipOp_symUnitVec_ne_pair Γ Υ hpq hq hrs hs hpair, mul_zero]
    · simp only [hij, ↓reduceIte]
      exact hne i j hij

private theorem inner_opS02_opD0_witness :
    ⟪opS (0 : ZMod 3) (2 : ZMod 3) (theorem5CounterexampleCode (logicalKet 0)),
      opD (0 : ZMod 3) (theorem5CounterexampleCode (logicalKet 1))⟫_ℂ =
      6 * (wCoeff 0 * wCoeff 1 * (Real.sqrt 42 : ℂ)) := by
  rw [theorem5CounterexampleCode, mkCodeFromZero_logicalKet_sum, mkCodeFromZero_logicalKet_sum,
    map_sum, map_sum, sum_inner]
  simp_rw [sum_suppFinset, coeffMap_wVec, shiftWeight_zero, inner_sum, map_smul,
    inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), ← mul_assoc]
  rw [double_sum_shift_one
    (fun u v => ⟪opS (0 : ZMod 3) (2 : ZMod 3) (symUnitVec u), opD (0 : ZMod 3) (symUnitVec v)⟫_ℂ)
    fun u v hlt => by
      rw [← flipOp_sym]
      exact inner_flipOp_opD_symUnitVec_eq_zero_of_ne .sym zmod3_ne02 0 (by omega)]
  rw [shift_v0_eq, shift_v1_eq]
  have h0 := inner_mkW_opS_mkW (a := 13) (b := 3) (by omega) (by omega)
    (by decide) (by decide) zmod3_ne02
  have h1 := inner_mkW_opS_mkW (a := 7) (b := 9) (by omega) (by omega)
    (by decide) (by decide) zmod3_ne02
  change ⟪symUnitVec (mkW 13 0 3 (by decide)),
      opS 0 2 (symUnitVec (mkW 14 0 2 (by decide)))⟫_ℂ = _ at h0
  change ⟪symUnitVec (mkW 7 0 9 (by decide)),
      opS 0 2 (symUnitVec (mkW 8 0 8 (by decide)))⟫_ℂ = _ at h1
  simp only [true_and, true_or, ↓reduceIte] at h0 h1
  have hd0 : ⟪opS (0 : ZMod 3) (2 : ZMod 3) (symUnitVec (wVec 0)),
      opD (0 : ZMod 3) (symUnitVec (mkW 14 0 2 (by decide)))⟫_ℂ =
      14 * (Real.sqrt 42 : ℂ) := by
    rw [opD_symUnitVec, zero_add, mkW_zero, mkW_one, inner_smul_right (𝕜 := ℂ), inner_opS_left,
      show wVec 0 = mkW 13 0 3 (by decide) from rfl, h0]
    norm_num
  have hd1 : ⟪opS (0 : ZMod 3) (2 : ZMod 3) (symUnitVec (wVec 2)),
      opD (0 : ZMod 3) (symUnitVec (mkW 8 0 8 (by decide)))⟫_ℂ =
      8 * (Real.sqrt 72 : ℂ) := by
    rw [opD_symUnitVec, zero_add, mkW_zero, mkW_one, inner_smul_right (𝕜 := ℂ), inner_opS_left,
      show wVec 2 = mkW 7 0 9 (by decide) from rfl, h1]
    norm_num
  rw [hd0, hd1]
  linear_combination 8 * wCoeff_sqrt_cancel

private theorem inner_opS02_opD0_ne_zero :
    ⟪opS (0 : ZMod 3) (2 : ZMod 3) (theorem5CounterexampleCode (logicalKet 0)),
      opD (0 : ZMod 3) (theorem5CounterexampleCode (logicalKet 1))⟫_ℂ ≠ 0 := by
  rw [inner_opS02_opD0_witness]
  have hc0 : wCoeff 0 ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hc1 : wCoeff 1 ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have h42 : (Real.sqrt 42 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hc0 hc1) h42)

theorem theorem5CounterexampleCode_condC5_false : ¬ CondC5 theorem5CounterexampleCode := by
  intro hC5
  have h0 := (condC5_iff theorem5CounterexampleCode).mp hC5 .sym 0 2 0
    (by omega) (by omega) (by omega) 0 1 zmod3_ne01
  simp only [flipOp_sym, Nat.cast_zero, Nat.cast_ofNat] at h0
  exact inner_opS02_opD0_ne_zero h0

theorem theorem5CounterexampleCode_not_isQECC : ¬ IsQECC theorem5CounterexampleCode := by
  intro hQECC
  obtain ⟨c, hc⟩ := (isQECC_iff theorem5CounterexampleCode).mp hQECC
    (opS (0 : ZMod 3) (2 : ZMod 3))
      (opS_mem_errorBasis (p := 0) (q := 2) (by decide) (by decide))
    (opD (0 : ZMod 3)) (opD_mem_errorBasis (l := 0) (by decide))
  have h01 := hc 0 1
  simp only [zmod3_ne01, ↓reduceIte, mul_zero] at h01
  exact inner_opS02_opD0_ne_zero h01

/-- Disproof of the literal statement of Theorem 5 (`ms.tex:331–340`), which omits `(C5)`:
there exists a `d = 3`, `N = 16` Heisenberg–Weyl covariant code satisfying `(C1)`–`(C4)`
that fails the Knill–Laflamme error-correction condition `IsQECC`. -/
theorem literal_theorem5_counterexample :
    ∃ (C : QuditSpace 3 →ₗᵢ[ℂ] symSpace 3 16),
      IsQuditCode C ∧ CondC1 C ∧ CondC2 C ∧ CondC3 C ∧ CondC4 C ∧ ¬ IsQECC C :=
  ⟨theorem5CounterexampleCode,
    theorem5CounterexampleCode_isQuditCode,
    theorem5CounterexampleCode_condC1,
    theorem5CounterexampleCode_condC2,
    theorem5CounterexampleCode_condC3,
    theorem5CounterexampleCode_condC4,
    theorem5CounterexampleCode_not_isQECC⟩

end Papers.arxiv_2410_02407
