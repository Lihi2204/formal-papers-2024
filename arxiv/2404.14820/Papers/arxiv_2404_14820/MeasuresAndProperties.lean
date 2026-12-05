module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.LeastDistance

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factor Coincidence and Lemma 9 (Closest-Target Formulas for Zero-Handling Measures)

Formalizes the factor coincidence identities (`gMinus`/`gPlus`/`hPlus` vs.
`gNatMinus`/`gNatPlus`/`hNatPlus`), quasiconvex simplex optimization bounds, and Lemma 9
(`\label{Lemma9}`, `\eqref{FsD}`–`\eqref{FbD}`) of Hori and Sekitani (`arXiv:2404.14820`)
generalized to nonnegative nonzero DMUs under `\eqref{Vcon}` + `VconNonempty` + `\eqref{Ucon}`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section FactorCoincidence

/-- For strictly positive `x`, `gMinus x dMinus = gNatMinus x (fun i ↦ dMinus i / x i)`
(`manuscript_0419.tex:548-551`). -/
lemma gMinus_eq_gNatMinus_div {m : ℕ} {x : Fin m → ℝ} (dMinus : Fin m → ℝ) (hx : IsPosVec x) :
    gMinus x dMinus = gNatMinus x (fun i ↦ dMinus i / x i) := by
  rw [gMinus_def, gNatMinus_def, supportIdx_eq_univ_of_isPosVec hx]

/-- For strictly positive `x`, `gMinus x (fun i ↦ deltaMinus i * x i) = gNatMinus x deltaMinus`
(`manuscript_0419.tex:550`). -/
lemma gMinus_mul_eq_gNatMinus {m : ℕ} {x deltaMinus : Fin m → ℝ} (hx : IsPosVec x) :
    gMinus x (fun i ↦ deltaMinus i * x i) = gNatMinus x deltaMinus := by
  rw [gMinus_def, gNatMinus_def, supportIdx_eq_univ_of_isPosVec hx]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ mul_div_cancel_right₀ _ (hx i).ne'

/-- For strictly positive `y`, `gPlus y dPlus = gNatPlus y (fun r ↦ dPlus r / y r)`
(`manuscript_0419.tex:550`). -/
lemma gPlus_eq_gNatPlus_div_of_pos {s : ℕ} {y : Fin s → ℝ} (dPlus : Fin s → ℝ) (hy : IsPosVec y) :
    gPlus y dPlus = gNatPlus y (fun r ↦ dPlus r / y r) := by
  rw [gPlus_def, gNatPlus_def, supportIdx_eq_univ_of_isPosVec hy]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- For strictly positive `y`, `gPlus y (fun r ↦ deltaPlus r * y r) = gNatPlus y deltaPlus`. -/
lemma gPlus_mul_eq_gNatPlus_of_pos {s : ℕ} {y deltaPlus : Fin s → ℝ} (hy : IsPosVec y) :
    gPlus y (fun r ↦ deltaPlus r * y r) = gNatPlus y deltaPlus := by
  have hSum : ∑ r ∈ supportIdx y, deltaPlus r * y r / y r =
      ∑ r ∈ supportIdx y, deltaPlus r :=
    Finset.sum_congr rfl fun r _ ↦ mul_div_cancel_right₀ _ (hy r).ne'
  rw [gPlus_eq_gNatPlus_div_of_pos _ hy, gNatPlus_def, gNatPlus_def, hSum]

/-- For strictly positive `y`, `hPlus y dPlus = hNatPlus y (fun r ↦ dPlus r / y r)`. -/
lemma hPlus_eq_hNatPlus_div_of_pos {s : ℕ} [NeZero s] {y : Fin s → ℝ} (dPlus : Fin s → ℝ)
    (hy : IsPosVec y) :
    hPlus y dPlus = hNatPlus y (fun r ↦ dPlus r / y r) := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [hPlus_def, hNatPlus_def, supportIdx_eq_univ_of_isPosVec hy, Finset.card_univ,
    Fintype.card_fin, div_self hs, add_sub_cancel_right]

/-- For strictly positive `y`, `hPlus y (fun r ↦ deltaPlus r * y r) = hNatPlus y deltaPlus`. -/
lemma hPlus_mul_eq_hNatPlus_of_pos {s : ℕ} [NeZero s] {y deltaPlus : Fin s → ℝ}
    (hy : IsPosVec y) :
    hPlus y (fun r ↦ deltaPlus r * y r) = hNatPlus y deltaPlus := by
  have hSum : ∑ r ∈ supportIdx y, 1 / (1 + deltaPlus r * y r / y r) =
      ∑ r ∈ supportIdx y, 1 / (1 + deltaPlus r) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [mul_div_cancel_right₀ _ (hy r).ne']
  rw [hPlus_eq_hNatPlus_div_of_pos _ hy, hNatPlus_def, hNatPlus_def, hSum]

end FactorCoincidence

section SimplexOptimization

private lemma gNatMinus_le_one {m : ℕ} [NeZero m] {x deltaM : Fin m → ℝ}
    (hd : ∀ i ∈ supportIdx x, 0 ≤ deltaM i) :
    gNatMinus x deltaM ≤ 1 := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [gNatMinus_def]
  have hSum : 0 ≤ ∑ i ∈ supportIdx x, deltaM i := Finset.sum_nonneg hd
  linarith [div_nonneg hSum hm.le]

private lemma gNatMinus_le_of_le_support {m : ℕ} [NeZero m] {x d₁ d₂ : Fin m → ℝ}
    (hle : ∀ i ∈ supportIdx x, d₁ i ≤ d₂ i) :
    gNatMinus x d₂ ≤ gNatMinus x d₁ := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [gNatMinus_def, gNatMinus_def]
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum hle) hm.le) 1

private lemma gNatPlus_pos_of_nonneg {s : ℕ} [NeZero s] {y deltaP : Fin s → ℝ}
    (hd : ∀ r ∈ supportIdx y, 0 ≤ deltaP r) :
    0 < gNatPlus y deltaP := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rw [gNatPlus_def]
  have hDen : 0 < (s : ℝ) + ∑ r ∈ supportIdx y, deltaP r := by
    linarith [Finset.sum_nonneg hd]
  exact div_pos hs hDen

private lemma gNatPlus_le_one {s : ℕ} [NeZero s] {y deltaP : Fin s → ℝ}
    (hd : ∀ r ∈ supportIdx y, 0 ≤ deltaP r) :
    gNatPlus y deltaP ≤ 1 := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rw [gNatPlus_def]
  have hSum : 0 ≤ ∑ r ∈ supportIdx y, deltaP r := Finset.sum_nonneg hd
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private lemma gNatPlus_le_of_le_support {s : ℕ} [NeZero s] {y d₁ d₂ : Fin s → ℝ}
    (hd₁ : ∀ r ∈ supportIdx y, 0 ≤ d₁ r) (hle : ∀ r ∈ supportIdx y, d₁ r ≤ d₂ r) :
    gNatPlus y d₂ ≤ gNatPlus y d₁ := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rw [gNatPlus_def, gNatPlus_def]
  have hDen₁ : 0 < (s : ℝ) + ∑ r ∈ supportIdx y, d₁ r := by
    linarith [Finset.sum_nonneg hd₁]
  exact div_le_div_of_nonneg_left hs.le hDen₁
    (add_le_add_right (Finset.sum_le_sum hle) _)

private lemma hNatPlus_pos_of_nonneg {s : ℕ} [NeZero s] {y deltaP : Fin s → ℝ}
    (hyS : (supportIdx y).Nonempty) (hd : ∀ r ∈ supportIdx y, 0 ≤ deltaP r) :
    0 < hNatPlus y deltaP := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rw [hNatPlus_def]
  have hTermPos : ∀ r ∈ supportIdx y, 0 < 1 / (1 + deltaP r) := fun r hr ↦ by
    have : 0 < 1 + deltaP r := by linarith [hd r hr]
    exact one_div_pos.mpr this
  have hSumPos : 0 < (∑ r ∈ supportIdx y, 1 / (1 + deltaP r)) / (s : ℝ) :=
    div_pos (Finset.sum_pos hTermPos hyS) hs
  have hCardLe : ((supportIdx y).card : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (supportIdx y)).trans_eq (Fintype.card_fin s)
  have hRem : 0 ≤ 1 - ((supportIdx y).card : ℝ) / (s : ℝ) := by
    linarith [(div_le_one hs).mpr hCardLe]
  linarith

private lemma hNatPlus_le_one {s : ℕ} [NeZero s] {y deltaP : Fin s → ℝ}
    (hd : ∀ r ∈ supportIdx y, 0 ≤ deltaP r) :
    hNatPlus y deltaP ≤ 1 := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rw [hNatPlus_def]
  have hSumLe : ∑ r ∈ supportIdx y, 1 / (1 + deltaP r) ≤ ((supportIdx y).card : ℝ) := by
    calc ∑ r ∈ supportIdx y, 1 / (1 + deltaP r)
        ≤ ∑ _r ∈ supportIdx y, (1 : ℝ) := Finset.sum_le_sum fun r hr ↦ by
          have : 1 ≤ 1 + deltaP r := by linarith [hd r hr]
          exact div_le_one_of_le₀ this (by linarith)
      _ = ((supportIdx y).card : ℝ) := by simp
  linarith [div_le_div_of_nonneg_right hSumLe hs.le]

private lemma hNatPlus_le_of_le_support {s : ℕ} [NeZero s] {y d₁ d₂ : Fin s → ℝ}
    (hd₁ : ∀ r ∈ supportIdx y, 0 ≤ d₁ r) (hle : ∀ r ∈ supportIdx y, d₁ r ≤ d₂ r) :
    hNatPlus y d₂ ≤ hNatPlus y d₁ := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  rw [hNatPlus_def, hNatPlus_def]
  have hSum : ∑ r ∈ supportIdx y, 1 / (1 + d₂ r) ≤ ∑ r ∈ supportIdx y, 1 / (1 + d₁ r) := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr1 : 0 < 1 + d₁ r := by linarith [hd₁ r hr]
    exact one_div_le_one_div_of_le hr1 (by linarith [hle r hr])
  linarith [div_le_div_of_nonneg_right hSum hs.le]

private lemma hNatPlus_single {s : ℕ} [NeZero s] {y : Fin s → ℝ} {r₀ : Fin s}
    (hr₀ : r₀ ∈ supportIdx y) {d : ℝ} (hd : 0 ≤ d) :
    hNatPlus y (d • Pi.single r₀ 1) = 1 - d / ((s : ℝ) * (1 + d)) := by
  classical
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hd1 : 1 + d ≠ 0 := by linarith
  have hCardPos : 1 ≤ (supportIdx y).card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
  rw [hNatPlus_def, ← Finset.add_sum_erase (supportIdx y) _ hr₀]
  have hSelf : (d • Pi.single r₀ (1 : ℝ)) r₀ = d := by simp
  have hRest : ∑ r ∈ (supportIdx y).erase r₀, 1 / (1 + (d • Pi.single r₀ (1 : ℝ)) r) =
      ((supportIdx y).card : ℝ) - 1 := by
    have hEq : ∑ r ∈ (supportIdx y).erase r₀, 1 / (1 + (d • Pi.single r₀ (1 : ℝ)) r) =
        ∑ _r ∈ (supportIdx y).erase r₀, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      simp [Pi.single_eq_of_ne hne]
    rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hr₀,
      Nat.cast_sub hCardPos, Nat.cast_one]
  rw [hSelf, hRest]
  field_simp [hs, hd1]
  ring

private lemma simplex_fS_bound {m s : ℕ} [NeZero m] [NeZero s]
    (I : Finset (Fin m)) (J : Finset (Fin s))
    (deltaIn : Fin m → ℝ) (deltaOut : Fin s → ℝ)
    (w : Fin m → ℝ) (z : Fin s → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hz : ∀ r ∈ J, 0 ≤ z r)
    (hSum : ∑ i ∈ I, w i + ∑ r ∈ J, z r = 1)
    (hdOut : ∀ r ∈ J, 0 ≤ deltaOut r)
    {M : ℝ} (hMIn : ∀ i ∈ I, 1 - deltaIn i / (m : ℝ) ≤ M)
    (hMOut : ∀ r ∈ J, 1 / (1 + deltaOut r / (s : ℝ)) ≤ M) :
    (1 - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ)) *
        ((s : ℝ) / ((s : ℝ) + ∑ r ∈ J, z r * deltaOut r)) ≤ M := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hOutSumNonneg : 0 ≤ ∑ r ∈ J, z r * deltaOut r :=
    Finset.sum_nonneg fun r hr ↦ mul_nonneg (hz r hr) (hdOut r hr)
  have hDenPos : 0 < (s : ℝ) + ∑ r ∈ J, z r * deltaOut r := by linarith
  have hDenPos' : 0 < 1 + (∑ r ∈ J, z r * deltaOut r) / (s : ℝ) := by
    linarith [div_nonneg hOutSumNonneg hs.le]
  have hGPlusEq : (s : ℝ) / ((s : ℝ) + ∑ r ∈ J, z r * deltaOut r) =
      1 / (1 + (∑ r ∈ J, z r * deltaOut r) / (s : ℝ)) := by
    field_simp [hs.ne']
  rw [hGPlusEq, mul_one_div, div_le_iff₀ hDenPos']
  have hNum : 1 - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) =
      (∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ))) + ∑ r ∈ J, z r := by
    have h1 : (∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ))) =
        (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) := by
      calc ∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ))
          = ∑ i ∈ I, (w i - (w i * deltaIn i) * (1 / (m : ℝ))) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i ∈ I, w i) - ∑ i ∈ I, (w i * deltaIn i) * (1 / (m : ℝ)) :=
            Finset.sum_sub_distrib _ _
        _ = (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) := by
            rw [← Finset.sum_mul, mul_one_div]
    linarith
  have hNum' : 1 - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) ≤
      (∑ i ∈ I, w i * M) + ∑ r ∈ J, z r := by
    have h1 : ∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ)) =
        (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) := by
      have hSub : ∑ i ∈ I, (w i - (w i * deltaIn i) * (1 / (m : ℝ))) =
          (∑ i ∈ I, w i) - ∑ i ∈ I, (w i * deltaIn i) * (1 / (m : ℝ)) :=
        Finset.sum_sub_distrib _ _
      calc ∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ))
          = ∑ i ∈ I, (w i - (w i * deltaIn i) * (1 / (m : ℝ))) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) * (1 / (m : ℝ)) := by
            rw [hSub, ← Finset.sum_mul]
        _ = (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) := by
            rw [mul_one_div]
    have hLe : ∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ)) ≤ ∑ i ∈ I, w i * M :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hMIn i hi) (hw i hi)
    linarith
  have hRhs : M * (1 + (∑ r ∈ J, z r * deltaOut r) / (s : ℝ)) =
      (∑ i ∈ I, w i * M) + ∑ r ∈ J, z r * (M * (1 + deltaOut r / (s : ℝ))) := by
    have h1 : ∑ r ∈ J, z r * (M * (1 + deltaOut r / (s : ℝ))) =
        M * (∑ r ∈ J, z r) + M * ((∑ r ∈ J, z r * deltaOut r) / (s : ℝ)) := by
      have hSub : ∑ r ∈ J, (z r * M + M * ((z r * deltaOut r) * (1 / (s : ℝ)))) =
          (∑ r ∈ J, z r * M) + ∑ r ∈ J, M * ((z r * deltaOut r) * (1 / (s : ℝ))) :=
        Finset.sum_add_distrib
      calc ∑ r ∈ J, z r * (M * (1 + deltaOut r / (s : ℝ)))
          = ∑ r ∈ J, (z r * M + M * ((z r * deltaOut r) * (1 / (s : ℝ)))) :=
            Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (∑ r ∈ J, z r) * M + M * ((∑ r ∈ J, z r * deltaOut r) * (1 / (s : ℝ))) := by
            rw [hSub, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = M * (∑ r ∈ J, z r) + M * ((∑ r ∈ J, z r * deltaOut r) / (s : ℝ)) := by
            rw [mul_one_div]; ring
    have h2 : ∑ i ∈ I, w i * M = (∑ i ∈ I, w i) * M := (Finset.sum_mul _ _ _).symm
    rw [h1, h2]
    calc M * (1 + (∑ r ∈ J, z r * deltaOut r) / (s : ℝ))
        = M * 1 + M * ((∑ r ∈ J, z r * deltaOut r) / (s : ℝ)) := by ring
      _ = M * (∑ i ∈ I, w i + ∑ r ∈ J, z r) +
            M * ((∑ r ∈ J, z r * deltaOut r) / (s : ℝ)) := by rw [hSum]
      _ = (∑ i ∈ I, w i) * M +
            (M * ∑ r ∈ J, z r + M * ((∑ r ∈ J, z r * deltaOut r) / (s : ℝ))) := by ring
  have hRhsLe : (∑ i ∈ I, w i * M) + ∑ r ∈ J, z r ≤
      (∑ i ∈ I, w i * M) + ∑ r ∈ J, z r * (M * (1 + deltaOut r / (s : ℝ))) := by
    refine add_le_add le_rfl (Finset.sum_le_sum fun r hr ↦ ?_)
    have hdPos : 0 < 1 + deltaOut r / (s : ℝ) := by
      linarith [div_nonneg (hdOut r hr) hs.le]
    have h1 : 1 ≤ M * (1 + deltaOut r / (s : ℝ)) := (div_le_iff₀ hdPos).mp (hMOut r hr)
    calc z r = z r * 1 := (mul_one _).symm
      _ ≤ z r * (M * (1 + deltaOut r / (s : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (hz r hr)
  linarith [hNum', hRhsLe, hRhs]

private lemma inv_one_add_mul_le {a u : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u) :
    1 / (1 + a * u) ≤ (1 - a) + a / (1 + u) := by
  have h1 : 0 < 1 + a * u := by nlinarith
  have h2 : 0 < 1 + u := by linarith
  rw [div_le_iff₀ h1]
  have hDiff : ((1 - a) + a / (1 + u)) * (1 + a * u) - 1 =
      (a * (1 - a) * u ^ 2) / (1 + u) := by
    field_simp [h2.ne']
    ring
  have hNonneg : 0 ≤ (a * (1 - a) * u ^ 2) / (1 + u) := by
    have hNum : 0 ≤ a * (1 - a) * u ^ 2 := by
      exact mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (sq_nonneg u)
    exact div_nonneg hNum h2.le
  linarith

private lemma scalar_fB_bound {s : ℕ} [NeZero s] {K Z d : ℝ}
    (hK : 0 ≤ K) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) (hd : 0 ≤ d)
    (hKd : K ≤ d / ((s : ℝ) * (1 + d))) :
    ((1 - K) + Z * K) * (1 - Z * d / ((s : ℝ) * (1 + Z * d))) ≤ 1 - K := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hs : (0 : ℝ) < (s : ℝ) := by linarith
  have hDenPos : 0 < (s : ℝ) * (1 + Z * d) := mul_pos hs (by nlinarith)
  have h1dPos : 0 < (s : ℝ) * (1 + d) := mul_pos hs (by linarith)
  have hKdMul : K * (s : ℝ) * (1 + d) ≤ d := by
    have := (le_div_iff₀ h1dPos).mp hKd
    linarith
  have hPoly : 0 ≤ d - K * (s : ℝ) * (1 + d) := sub_nonneg.mpr hKdMul
  have hQuad : 0 ≤ Z * ((1 - K) * d - K * (s : ℝ) - Z * K * ((s : ℝ) - 1) * d) := by
    refine mul_nonneg hZ0 ?_
    have hZSub : Z * (K * ((s : ℝ) - 1) * d) ≤ 1 * (K * ((s : ℝ) - 1) * d) := by
      refine mul_le_mul_of_nonneg_right hZ1 ?_
      exact mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hs1)) hd
    nlinarith
  have hIdent : (1 - K) - ((1 - K) + Z * K) * (1 - Z * d / ((s : ℝ) * (1 + Z * d))) =
      (Z * ((1 - K) * d - K * (s : ℝ) - Z * K * ((s : ℝ) - 1) * d)) /
        ((s : ℝ) * (1 + Z * d)) := by
    field_simp [hDenPos.ne']
    ring
  have hDiff : 0 ≤ (1 - K) - ((1 - K) + Z * K) * (1 - Z * d / ((s : ℝ) * (1 + Z * d))) := by
    rw [hIdent]
    exact div_nonneg hQuad hDenPos.le
  linarith

private lemma simplex_fB_bound {m s : ℕ} [NeZero m] [NeZero s]
    (I : Finset (Fin m)) (J : Finset (Fin s)) (hJ : J.Nonempty)
    (hJCard : (J.card : ℝ) ≤ (s : ℝ))
    (deltaIn : Fin m → ℝ) (deltaOut : Fin s → ℝ)
    (w : Fin m → ℝ) (z : Fin s → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hz : ∀ r ∈ J, 0 ≤ z r)
    (hSum : ∑ i ∈ I, w i + ∑ r ∈ J, z r = 1)
    (hdOut : ∀ r ∈ J, 0 ≤ deltaOut r)
    {M : ℝ} (hMIn : ∀ i ∈ I, 1 - deltaIn i / (m : ℝ) ≤ M)
    (hMOut : ∀ r ∈ J, 1 - deltaOut r / ((s : ℝ) * (1 + deltaOut r)) ≤ M)
    (hMLeOne : M ≤ 1) :
    (1 - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ)) *
        ((∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) + 1 - (J.card : ℝ) / (s : ℝ)) ≤ M := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  let Z : ℝ := ∑ r ∈ J, z r
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg hz
  have hW0 : 0 ≤ ∑ i ∈ I, w i := Finset.sum_nonneg hw
  have hZ1 : Z ≤ 1 := by linarith
  let K : ℝ := 1 - M
  have hK0 : 0 ≤ K := sub_nonneg.mpr hMLeOne
  have hA : 1 - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) ≤ (1 - K) + Z * K := by
    have hNum : ∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ)) =
        (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) := by
      have hSub : ∑ i ∈ I, (w i - (w i * deltaIn i) * (1 / (m : ℝ))) =
          (∑ i ∈ I, w i) - ∑ i ∈ I, (w i * deltaIn i) * (1 / (m : ℝ)) :=
        Finset.sum_sub_distrib _ _
      calc ∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ))
          = ∑ i ∈ I, (w i - (w i * deltaIn i) * (1 / (m : ℝ))) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) * (1 / (m : ℝ)) := by
            rw [hSub, ← Finset.sum_mul]
        _ = (∑ i ∈ I, w i) - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ) := by
            rw [mul_one_div]
    have hLe : ∑ i ∈ I, w i * (1 - deltaIn i / (m : ℝ)) ≤ (∑ i ∈ I, w i) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hMIn i hi) (hw i hi)
    have hW : ∑ i ∈ I, w i = 1 - Z := by linarith
    rw [hW] at hLe
    have hAlg : (1 - Z) * M + Z = (1 - K) + Z * K := by dsimp [K]; ring
    linarith
  have hBNonneg : 0 ≤ (∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) +
      1 - (J.card : ℝ) / (s : ℝ) := by
    have hSumNonneg : 0 ≤ (∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun r hr ↦ by
        have : 0 ≤ 1 + z r * deltaOut r := by linarith [mul_nonneg (hz r hr) (hdOut r hr)]
        exact one_div_nonneg.mpr this) hs.le
    have hRem : 0 ≤ 1 - (J.card : ℝ) / (s : ℝ) := by linarith [(div_le_one hs).mpr hJCard]
    linarith
  rcases eq_or_lt_of_le hZ0 with hZeq | hZPos
  · have hzZero : ∀ r ∈ J, z r = 0 := by
      intro r hr
      have : ∑ r' ∈ J, z r' = 0 := hZeq.symm
      rw [Finset.sum_eq_zero_iff_of_nonneg hz] at this
      exact this r hr
    have hBEq : (∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) +
        1 - (J.card : ℝ) / (s : ℝ) = 1 := by
      have hSum1 : ∑ r ∈ J, 1 / (1 + z r * deltaOut r) = (J.card : ℝ) := by
        calc ∑ r ∈ J, 1 / (1 + z r * deltaOut r)
            = ∑ _r ∈ J, (1 : ℝ) := Finset.sum_congr rfl fun r hr ↦ by
              rw [hzZero r hr, zero_mul, add_zero, div_one]
          _ = (J.card : ℝ) := by simp
      rw [hSum1]
      ring
    rw [hBEq, mul_one]
    have hMLe : (1 - K) + Z * K = M := by rw [← hZeq]; dsimp [K]; ring
    linarith
  · have hBLe : (∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) +
        1 - (J.card : ℝ) / (s : ℝ) ≤
        ∑ r ∈ J, (z r / Z) * (1 - Z * deltaOut r / ((s : ℝ) * (1 + Z * deltaOut r))) := by
      have hTerm : ∀ r ∈ J, 1 / (1 + z r * deltaOut r) ≤
          (1 - z r / Z) + (z r / Z) / (1 + Z * deltaOut r) := by
        intro r hr
        have ha0 : 0 ≤ z r / Z := div_nonneg (hz r hr) hZPos.le
        have ha1 : z r / Z ≤ 1 := (div_le_one hZPos).mpr (Finset.single_le_sum hz hr)
        have hEq : z r * deltaOut r = (z r / Z) * (Z * deltaOut r) := by
          field_simp [hZPos.ne']
        rw [hEq]
        exact inv_one_add_mul_le ha0 ha1 (mul_nonneg hZPos.le (hdOut r hr))
      have hSumTerm : ∑ r ∈ J, 1 / (1 + z r * deltaOut r) ≤
          ((J.card : ℝ) - 1) + ∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r) := by
        calc ∑ r ∈ J, 1 / (1 + z r * deltaOut r)
            ≤ ∑ r ∈ J, ((1 - z r / Z) + (z r / Z) / (1 + Z * deltaOut r)) :=
              Finset.sum_le_sum hTerm
          _ = (∑ r ∈ J, (1 - z r / Z)) + ∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r) :=
              Finset.sum_add_distrib
          _ = ((J.card : ℝ) - 1) + ∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r) := by
              congr 1
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hZSum : ∑ r ∈ J, z r / Z = 1 := by
                have : ∑ r ∈ J, z r / Z = (∑ r ∈ J, z r) * Z⁻¹ := by
                  simp_rw [div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
                rw [this, mul_inv_cancel₀ hZPos.ne']
              linarith
      have hSumAlpha : ∑ r ∈ J, z r / Z = 1 := by
        have : ∑ r ∈ J, z r / Z = (∑ r ∈ J, z r) * Z⁻¹ := by
          simp_rw [div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
        rw [this, mul_inv_cancel₀ hZPos.ne']
      have hRhsEq : ∑ r ∈ J, (z r / Z) * (1 - Z * deltaOut r / ((s : ℝ) * (1 + Z * deltaOut r))) =
          (∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r)) / (s : ℝ) + 1 - 1 / (s : ℝ) := by
        calc ∑ r ∈ J, (z r / Z) * (1 - Z * deltaOut r / ((s : ℝ) * (1 + Z * deltaOut r)))
            = ∑ r ∈ J, ((z r / Z) / (1 + Z * deltaOut r) * (1 / (s : ℝ)) +
                (z r / Z) * (1 - 1 / (s : ℝ))) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hDen : 1 + Z * deltaOut r ≠ 0 := by
                linarith [mul_nonneg hZPos.le (hdOut r hr)]
              field_simp [hs.ne', hDen]
              ring
          _ = (∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r)) * (1 / (s : ℝ)) +
                (∑ r ∈ J, z r / Z) * (1 - 1 / (s : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ = (∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r)) / (s : ℝ) + 1 - 1 / (s : ℝ) := by
              rw [hSumAlpha, mul_one_div, one_mul]; ring
      have hDivLe := div_le_div_of_nonneg_right hSumTerm hs.le
      have hLeftAlg : (((J.card : ℝ) - 1) + ∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r)) / (s : ℝ) +
          1 - (J.card : ℝ) / (s : ℝ) =
          (∑ r ∈ J, (z r / Z) / (1 + Z * deltaOut r)) / (s : ℝ) + 1 - 1 / (s : ℝ) := by
        field_simp [hs.ne']; ring
      linarith [hDivLe, hLeftAlg, hRhsEq]
    have hScalar : ((1 - K) + Z * K) *
        ∑ r ∈ J, (z r / Z) * (1 - Z * deltaOut r / ((s : ℝ) * (1 + Z * deltaOut r))) ≤ M := by
      have hZKNonneg : 0 ≤ (1 - K) + Z * K := by
        obtain ⟨r₀, hr₀⟩ := hJ
        have hMNonneg : 0 ≤ M := by
          have h1 : 1 - deltaOut r₀ / ((s : ℝ) * (1 + deltaOut r₀)) ≤ M := hMOut r₀ hr₀
          have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
          have hDen : 0 < (s : ℝ) * (1 + deltaOut r₀) := mul_pos hs (by linarith [hdOut r₀ hr₀])
          have hFrac : deltaOut r₀ / ((s : ℝ) * (1 + deltaOut r₀)) ≤ 1 := by
            rw [div_le_one hDen]
            nlinarith [hdOut r₀ hr₀]
          linarith
        dsimp [K]
        nlinarith [hMNonneg, hK0, hZ0]
      rw [Finset.mul_sum]
      calc ∑ r ∈ J, ((1 - K) + Z * K) *
              ((z r / Z) * (1 - Z * deltaOut r / ((s : ℝ) * (1 + Z * deltaOut r))))
          = ∑ r ∈ J, (z r / Z) *
              (((1 - K) + Z * K) * (1 - Z * deltaOut r / ((s : ℝ) * (1 + Z * deltaOut r)))) :=
            Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ ∑ r ∈ J, (z r / Z) * M := by
            refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_
              (div_nonneg (hz r hr) hZPos.le)
            have hKd : K ≤ deltaOut r / ((s : ℝ) * (1 + deltaOut r)) := by
              have := hMOut r hr; dsimp [K]; linarith
            have hSb := scalar_fB_bound hK0 hZ0 hZ1 (hdOut r hr) hKd
            have hKM : 1 - K = M := by dsimp [K]; ring
            linarith
        _ = (∑ r ∈ J, z r / Z) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by
            have hSumAlpha : ∑ r ∈ J, z r / Z = 1 := by
              have : ∑ r ∈ J, z r / Z = (∑ r ∈ J, z r) * Z⁻¹ := by
                simp_rw [div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
              rw [this, mul_inv_cancel₀ hZPos.ne']
            rw [hSumAlpha, one_mul]
    have hStep1 : (1 - (∑ i ∈ I, w i * deltaIn i) / (m : ℝ)) *
        ((∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) + 1 - (J.card : ℝ) / (s : ℝ)) ≤
        ((1 - K) + Z * K) *
        ((∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) + 1 - (J.card : ℝ) / (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hA hBNonneg
    have hZKNonneg : 0 ≤ (1 - K) + Z * K := by
      obtain ⟨r₀, hr₀⟩ := hJ
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
      have hDen : 0 < (s : ℝ) * (1 + deltaOut r₀) := mul_pos hs (by linarith [hdOut r₀ hr₀])
      have hFrac : deltaOut r₀ / ((s : ℝ) * (1 + deltaOut r₀)) ≤ 1 := by
        rw [div_le_one hDen]; nlinarith [hdOut r₀ hr₀]
      have hMNonneg : 0 ≤ M := by linarith [hMOut r₀ hr₀]
      dsimp [K]; nlinarith
    have hStep2 : ((1 - K) + Z * K) *
        ((∑ r ∈ J, 1 / (1 + z r * deltaOut r)) / (s : ℝ) + 1 - (J.card : ℝ) / (s : ℝ)) ≤
        ((1 - K) + Z * K) *
        ∑ r ∈ J, (z r / Z) * (1 - Z * deltaOut r / ((s : ℝ) * (1 + Z * deltaOut r))) :=
      mul_le_mul_of_nonneg_left hBLe hZKNonneg
    exact hStep1.trans (hStep2.trans hScalar)

end SimplexOptimization

section Lemma9AndTheorems456

private lemma combo_mem_pps {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (I : Finset (Fin m)) (J : Finset (Fin s))
    (deltaIn : Fin m → ℝ) (deltaOut : Fin s → ℝ)
    (mu : Fin m → ℝ) (nu : Fin s → ℝ)
    (hmu : ∀ i ∈ I, 0 ≤ mu i) (hnu : ∀ r ∈ J, 0 ≤ nu r)
    (hSum : ∑ i ∈ I, mu i + ∑ r ∈ J, nu r = 1)
    (hPIn : ∀ i ∈ I, (x - (deltaIn i * x i) • Pi.single i 1, y) ∈ pps X Y P Q)
    (hPOut : ∀ r ∈ J, (x, y + (deltaOut r * y r) • Pi.single r 1) ∈ pps X Y P Q) :
    (fun i ↦ x i - (if i ∈ I then mu i * deltaIn i * x i else 0),
     fun r ↦ y r + (if r ∈ J then nu r * deltaOut r * y r else 0)) ∈ pps X Y P Q := by
  classical
  let w : Fin m ⊕ Fin s → ℝ := fun z ↦ match z with
    | .inl i => if i ∈ I then mu i else 0
    | .inr r => if r ∈ J then nu r else 0
  let f : Fin m ⊕ Fin s → (Fin m → ℝ) × (Fin s → ℝ) := fun z ↦ match z with
    | .inl i => if i ∈ I then (x - (deltaIn i * x i) • Pi.single i 1, y) else (x, y)
    | .inr r => if r ∈ J then (x, y + (deltaOut r * y r) • Pi.single r 1) else (x, y)
  have hwNonneg : ∀ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin s)), 0 ≤ w z := by
    rintro (i | r) _
    · dsimp [w]; split_ifs with hi
      · exact hmu i hi
      · exact le_rfl
    · dsimp [w]; split_ifs with hr
      · exact hnu r hr
      · exact le_rfl
  have hwSum : ∑ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin s)), w z = 1 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin m, w (.inl i) = ∑ i ∈ I, mu i := by
      simp [w, Finset.sum_ite_mem]
    have h2 : ∑ r : Fin s, w (.inr r) = ∑ r ∈ J, nu r := by
      simp [w, Finset.sum_ite_mem]
    rw [h1, h2, hSum]
  have hfMem : ∀ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin s)), f z ∈ pps X Y P Q := by
    rintro (i | r) _
    · dsimp [f]; split_ifs with hi
      · exact hPIn i hi
      · exact hxT
    · dsimp [f]; split_ifs with hr
      · exact hPOut r hr
      · exact hxT
  have hComb := Convex.sum_mem (convex_pps X Y P Q) hwNonneg hwSum hfMem
  have hSumEq : ∑ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin s)), w z • f z =
      (fun i ↦ x i - (if i ∈ I then mu i * deltaIn i * x i else 0),
       fun r ↦ y r + (if r ∈ J then nu r * deltaOut r * y r else 0)) := by
    ext k
    · rw [Prod.fst_sum, Finset.sum_apply]
      change (∑ z : Fin m ⊕ Fin s, w z * (f z).1 k) = _
      rw [Fintype.sum_sum_type]
      have h1 : ∑ i : Fin m, w (.inl i) * (f (.inl i)).1 k =
          (∑ i : Fin m, w (.inl i)) * x k - (if k ∈ I then mu k * deltaIn k * x k else 0) := by
        have hTerm : ∀ i : Fin m, w (.inl i) * (f (.inl i)).1 k =
            w (.inl i) * x k - (if i = k then (if k ∈ I then mu k * deltaIn k * x k else 0)
              else 0) := by
          intro i
          dsimp [w, f]
          by_cases hi : i ∈ I <;> by_cases hik : i = k
          · subst hik; simp [hi]; ring
          · simp [hi, hik]
          · subst hik; simp [hi]
          · simp [hi, hik]
        simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
        simp [Finset.mem_univ]
      have h2 : ∑ r : Fin s, w (.inr r) * (f (.inr r)).1 k = (∑ r : Fin s, w (.inr r)) * x k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp [f]; split_ifs <;> rfl
      have hwSum' : (∑ i : Fin m, w (.inl i)) + ∑ r : Fin s, w (.inr r) = 1 := by
        simpa [Fintype.sum_sum_type] using hwSum
      rw [h1, h2]
      calc (∑ i : Fin m, w (.inl i)) * x k - (if k ∈ I then mu k * deltaIn k * x k else 0) +
            (∑ r : Fin s, w (.inr r)) * x k
          = ((∑ i : Fin m, w (.inl i)) + ∑ r : Fin s, w (.inr r)) * x k -
              (if k ∈ I then mu k * deltaIn k * x k else 0) := by ring
        _ = x k - (if k ∈ I then mu k * deltaIn k * x k else 0) := by rw [hwSum', one_mul]
    · rw [Prod.snd_sum, Finset.sum_apply]
      change (∑ z : Fin m ⊕ Fin s, w z * (f z).2 k) = _
      rw [Fintype.sum_sum_type]
      have h1 : ∑ i : Fin m, w (.inl i) * (f (.inl i)).2 k = (∑ i : Fin m, w (.inl i)) * y k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [f]; split_ifs <;> rfl
      have h2 : ∑ r : Fin s, w (.inr r) * (f (.inr r)).2 k =
          (∑ r : Fin s, w (.inr r)) * y k + (if k ∈ J then nu k * deltaOut k * y k else 0) := by
        have hTerm : ∀ r : Fin s, w (.inr r) * (f (.inr r)).2 k =
            w (.inr r) * y k + (if r = k then (if k ∈ J then nu k * deltaOut k * y k else 0)
              else 0) := by
          intro r
          dsimp [w, f]
          by_cases hr : r ∈ J <;> by_cases hrk : r = k
          · subst hrk; simp [hr]; ring
          · simp [hr, hrk]
          · subst hrk; simp [hr]
          · simp [hr, hrk]
        simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
        simp [Finset.mem_univ]
      have hwSum' : (∑ i : Fin m, w (.inl i)) + ∑ r : Fin s, w (.inr r) = 1 := by
        simpa [Fintype.sum_sum_type] using hwSum
      rw [h1, h2]
      calc (∑ i : Fin m, w (.inl i)) * y k +
            ((∑ r : Fin s, w (.inr r)) * y k + (if k ∈ J then nu k * deltaOut k * y k else 0))
          = ((∑ i : Fin m, w (.inl i)) + ∑ r : Fin s, w (.inr r)) * y k +
              (if k ∈ J then nu k * deltaOut k * y k else 0) := by ring
        _ = y k + (if k ∈ J then nu k * deltaOut k * y k else 0) := by rw [hwSum', one_mul]
  simpa [hSumEq] using hComb

private lemma simplex_weights_of_natSlackFeasible {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q)
    (hdInPos : ∀ i ∈ supportIdx x, 0 < rayMaxIn X Y P Q x y i)
    (hdOutPos : ∀ r ∈ supportIdx y, 0 < rayMaxOut X Y P Q x y r)
    {dM : Fin m → ℝ} {dP : Fin s → ℝ}
    (hFeas : NatSlackFeasible X Y P Q x y dM dP) :
    ∃ (w : Fin m → ℝ) (z : Fin s → ℝ),
      (∀ i ∈ supportIdx x, 0 ≤ w i) ∧ (∀ r ∈ supportIdx y, 0 ≤ z r) ∧
      (∑ i ∈ supportIdx x, w i + ∑ r ∈ supportIdx y, z r = 1) ∧
      (∀ i ∈ supportIdx x, w i * rayMaxIn X Y P Q x y i ≤ dM i) ∧
      (∀ r ∈ supportIdx y, z r * rayMaxOut X Y P Q x y r ≤ dP r) := by
  obtain ⟨hxT, hx, hxNe, hy, hyNe⟩ := hxy
  obtain ⟨hdM, hdP, _, _, hFront⟩ := hFeas
  let dIn := rayMaxIn X Y P Q x y
  let dOut := rayMaxOut X Y P Q x y
  let muBar : Fin m → ℝ := fun i ↦ dM i / dIn i
  let nuBar : Fin s → ℝ := fun r ↦ dP r / dOut r
  let sigma : ℝ := ∑ i ∈ supportIdx x, muBar i + ∑ r ∈ supportIdx y, nuBar r
  have hmuBarNonneg : ∀ i ∈ supportIdx x, 0 ≤ muBar i := fun i hi ↦
    div_nonneg (hdM i) (hdInPos i hi).le
  have hnuBarNonneg : ∀ r ∈ supportIdx y, 0 ≤ nuBar r := fun r hr ↦
    div_nonneg (hdP r) (hdOutPos r hr).le
  have hSigmaPos : 0 < sigma := by
    by_contra hLe
    have hSig0 : sigma = 0 := le_antisymm (not_lt.mp hLe) (add_nonneg
      (Finset.sum_nonneg hmuBarNonneg) (Finset.sum_nonneg hnuBarNonneg))
    have hSum1 : ∑ i ∈ supportIdx x, muBar i = 0 := by
      linarith [Finset.sum_nonneg hmuBarNonneg, Finset.sum_nonneg hnuBarNonneg]
    have hSum2 : ∑ r ∈ supportIdx y, nuBar r = 0 := by
      linarith [Finset.sum_nonneg hmuBarNonneg, Finset.sum_nonneg hnuBarNonneg]
    rw [Finset.sum_eq_zero_iff_of_nonneg hmuBarNonneg] at hSum1
    rw [Finset.sum_eq_zero_iff_of_nonneg hnuBarNonneg] at hSum2
    have hPtEq : (fun i ↦ x i - dM i * x i, fun r ↦ y r + dP r * y r) = (x, y) := by
      ext k
      · by_cases hk : k ∈ supportIdx x
        · have hk0 : dM k = 0 := by
            have := hSum1 k hk; dsimp [muBar] at this
            exact (div_eq_zero_iff.mp this).resolve_right (hdInPos k hk).ne'
          simp [hk0]
        · have hxk : x k = 0 := le_antisymm (not_lt.mp (by simpa using hk)) (hx k)
          simp [hxk]
      · by_cases hk : k ∈ supportIdx y
        · have hk0 : dP k = 0 := by
            have := hSum2 k hk; dsimp [nuBar] at this
            exact (div_eq_zero_iff.mp this).resolve_right (hdOutPos k hk).ne'
          simp [hk0]
        · have hyk : y k = 0 := le_antisymm (not_lt.mp (by simpa using hk)) (hy k)
          simp [hyk]
    rw [hPtEq] at hFront
    have hDM0 := (DNatMinus_eq_zero_iff_mem_strongFrontier hX hV hVne hU
      ⟨hxT, hx, hxNe, hy, hyNe⟩).mpr hFront
    have hxS := supportIdx_nonempty_of_isNonnegVec_ne_zero hx hxNe
    obtain ⟨iMin, hiMin, hiMinEq⟩ := Finset.exists_mem_eq_inf' hxS dIn
    dsimp only at hiMin hiMinEq
    have h8 := lemma8 hX hV hVne hU ⟨hxT, hx, hxNe, hy, hyNe⟩
    dsimp only at h8
    have hPos : 0 < DNatMinus X Y P Q x y := by
      rw [h8.1.2, hiMinEq]; exact hdInPos iMin hiMin
    linarith
  have hSigmaGeOne : 1 ≤ sigma := by
    by_contra hLt
    have hSigLt : sigma < 1 := not_le.mp hLt
    let mu' : Fin m → ℝ := fun i ↦ muBar i / sigma
    let nu' : Fin s → ℝ := fun r ↦ nuBar r / sigma
    have hmu' : ∀ i ∈ supportIdx x, 0 ≤ mu' i := fun i hi ↦
      div_nonneg (hmuBarNonneg i hi) hSigmaPos.le
    have hnu' : ∀ r ∈ supportIdx y, 0 ≤ nu' r := fun r hr ↦
      div_nonneg (hnuBarNonneg r hr) hSigmaPos.le
    have hSum' : ∑ i ∈ supportIdx x, mu' i + ∑ r ∈ supportIdx y, nu' r = 1 := by
      have hS1 : ∑ i ∈ supportIdx x, mu' i = (∑ i ∈ supportIdx x, muBar i) * sigma⁻¹ := by
        simp_rw [mu', div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
      have hS2 : ∑ r ∈ supportIdx y, nu' r = (∑ r ∈ supportIdx y, nuBar r) * sigma⁻¹ := by
        simp_rw [nu', div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
      rw [hS1, hS2, ← add_mul, mul_inv_cancel₀ hSigmaPos.ne']
    have hPIn : ∀ i ∈ supportIdx x, (x - (dIn i * x i) • Pi.single i 1, y) ∈ pps X Y P Q :=
      fun i hi ↦ (rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyNe
        (mem_supportIdx_iff.mp hi)).2.1.1
    have hPOut : ∀ r ∈ supportIdx y, (x, y + (dOut r * y r) • Pi.single r 1) ∈ pps X Y P Q :=
      fun r hr ↦ (rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxT hy
        (mem_supportIdx_iff.mp hr)).2.1.1
    have hComb := combo_mem_pps hxT (supportIdx x) (supportIdx y) dIn dOut mu' nu'
      hmu' hnu' hSum' hPIn hPOut
    refine hFront.2 _ (fun k ↦ ?_) (fun l ↦ ?_) ?_ hComb
    · by_cases hk : k ∈ supportIdx x
      · simp only [hk, ↓reduceIte]
        have hEq : mu' k * dIn k = dM k / sigma := by
          calc mu' k * dIn k = (dM k / dIn k) * dIn k / sigma := by
                dsimp [mu', muBar]; ring
            _ = dM k / sigma := by rw [div_mul_cancel₀ _ (hdInPos k hk).ne']
        rw [hEq]
        have hLe : dM k ≤ dM k / sigma := le_div_self (hdM k) hSigmaPos hSigLt.le
        nlinarith [(mem_supportIdx_iff.mp hk)]
      · have hxk : x k = 0 := le_antisymm (not_lt.mp (by simpa using hk)) (hx k)
        simp [hk, hxk]
    · by_cases hl : l ∈ supportIdx y
      · simp only [hl, ↓reduceIte]
        have hEq : nu' l * dOut l = dP l / sigma := by
          calc nu' l * dOut l = (dP l / dOut l) * dOut l / sigma := by
                dsimp [nu', nuBar]; ring
            _ = dP l / sigma := by rw [div_mul_cancel₀ _ (hdOutPos l hl).ne']
        rw [hEq]
        have hLe : dP l ≤ dP l / sigma := le_div_self (hdP l) hSigmaPos hSigLt.le
        nlinarith [(mem_supportIdx_iff.mp hl)]
      · have hyl : y l = 0 := le_antisymm (not_lt.mp (by simpa using hl)) (hy l)
        simp [hl, hyl]
    · have hexPos : (∃ i ∈ supportIdx x, 0 < muBar i) ∨
          (∃ r ∈ supportIdx y, 0 < nuBar r) := by
        by_contra hNone
        rw [not_or] at hNone
        have h1 : ∀ i ∈ supportIdx x, muBar i = 0 := fun i hi ↦
          le_antisymm (not_lt.mp fun h ↦ hNone.1 ⟨i, hi, h⟩) (hmuBarNonneg i hi)
        have h2 : ∀ r ∈ supportIdx y, nuBar r = 0 := fun r hr ↦
          le_antisymm (not_lt.mp fun h ↦ hNone.2 ⟨r, hr, h⟩) (hnuBarNonneg r hr)
        have hSig0 : sigma = 0 := by
          dsimp [sigma]; rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2, add_zero]
        linarith
      rcases hexPos with ⟨i₀, hi₀, hmu₀⟩ | ⟨r₀, hr₀, hnu₀⟩
      · left; intro hEq
        have hk := congrFun hEq i₀
        simp only [hi₀, ↓reduceIte] at hk
        have hEqD : mu' i₀ * dIn i₀ = dM i₀ / sigma := by
          calc mu' i₀ * dIn i₀ = (dM i₀ / dIn i₀) * dIn i₀ / sigma := by
                dsimp [mu', muBar]; ring
            _ = dM i₀ / sigma := by rw [div_mul_cancel₀ _ (hdInPos i₀ hi₀).ne']
        have hdmPos : 0 < dM i₀ := by
          dsimp [muBar] at hmu₀
          exact (div_pos_iff_of_pos_right (hdInPos i₀ hi₀)).mp hmu₀
        have hStrict : dM i₀ < dM i₀ / sigma := (lt_div_iff₀ hSigmaPos).mpr (by nlinarith)
        have hxi₀ := mem_supportIdx_iff.mp hi₀
        nlinarith
      · right; intro hEq
        have hl := congrFun hEq r₀
        simp only [hr₀, ↓reduceIte] at hl
        have hEqD : nu' r₀ * dOut r₀ = dP r₀ / sigma := by
          calc nu' r₀ * dOut r₀ = (dP r₀ / dOut r₀) * dOut r₀ / sigma := by
                dsimp [nu', nuBar]; ring
            _ = dP r₀ / sigma := by rw [div_mul_cancel₀ _ (hdOutPos r₀ hr₀).ne']
        have hdpPos : 0 < dP r₀ := by
          dsimp [nuBar] at hnu₀
          exact (div_pos_iff_of_pos_right (hdOutPos r₀ hr₀)).mp hnu₀
        have hStrict : dP r₀ < dP r₀ / sigma := (lt_div_iff₀ hSigmaPos).mpr (by nlinarith)
        have hyr₀ := mem_supportIdx_iff.mp hr₀
        nlinarith
  let w : Fin m → ℝ := fun i ↦ muBar i / sigma
  let z : Fin s → ℝ := fun r ↦ nuBar r / sigma
  refine ⟨w, z, fun i hi ↦ div_nonneg (hmuBarNonneg i hi) hSigmaPos.le,
    fun r hr ↦ div_nonneg (hnuBarNonneg r hr) hSigmaPos.le, ?_, fun i hi ↦ ?_, fun r hr ↦ ?_⟩
  · have hS1 : ∑ i ∈ supportIdx x, w i = (∑ i ∈ supportIdx x, muBar i) * sigma⁻¹ := by
      simp_rw [w, div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
    have hS2 : ∑ r ∈ supportIdx y, z r = (∑ r ∈ supportIdx y, nuBar r) * sigma⁻¹ := by
      simp_rw [z, div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
    rw [hS1, hS2, ← add_mul, mul_inv_cancel₀ hSigmaPos.ne']
  · have hEq : w i * dIn i = dM i / sigma := by
      calc w i * dIn i = (dM i / dIn i) * dIn i / sigma := by dsimp [w, muBar]; ring
        _ = dM i / sigma := by rw [div_mul_cancel₀ _ (hdInPos i hi).ne']
    rw [hEq]
    exact div_le_self (hdM i) hSigmaGeOne
  · have hEq : z r * dOut r = dP r / sigma := by
      calc z r * dOut r = (dP r / dOut r) * dOut r / sigma := by dsimp [z, nuBar]; ring
        _ = dP r / sigma := by rw [div_mul_cancel₀ _ (hdOutPos r hr).ne']
    rw [hEq]
    exact div_le_self (hdP r) hSigmaGeOne

private lemma mul_le_one_of_le_one_nonneg_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  rcases le_or_gt a 0 with ha0 | haPos
  · exact (mul_nonpos_of_nonpos_of_nonneg ha0 hb0).trans zero_le_one
  · exact (mul_le_mul_of_nonneg_right ha hb0).trans (by linarith)

/-- **Lemma 9** (`\label{Lemma9}`, `\eqref{FsD}`–`\eqref{FbD}`, `manuscript_0419.tex:615-625`),
generalized to nonnegative nonzero DMUs `(X j ≥ 0, X j ≠ 0)` under repaired `\eqref{Vcon}` +
`VconNonempty` + `\eqref{Ucon}`: exact `max` formulas and sharp range bounds for `F_S^♮` and
`F_B^♮`. -/
theorem lemma9 {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    (F_SNat X Y P Q x y =
        max (1 - DNatMinus X Y P Q x y / (m : ℝ))
          (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) ∧
      0 < F_SNat X Y P Q x y ∧ F_SNat X Y P Q x y ≤ 1) ∧
    (F_BNat X Y P Q x y =
        max (1 - DNatMinus X Y P Q x y / (m : ℝ))
          (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) ∧
      1 - 1 / (s : ℝ) < F_BNat X Y P Q x y ∧ 0 < F_BNat X Y P Q x y ∧
      F_BNat X Y P Q x y ≤ 1) := by
  obtain ⟨hxT, hx, hxNe, hy, hyNe⟩ := hxy
  have hxS : (supportIdx x).Nonempty := supportIdx_nonempty_of_isNonnegVec_ne_zero hx hxNe
  have hyS : (supportIdx y).Nonempty := supportIdx_nonempty_of_isNonnegVec_ne_zero hy hyNe
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  let dIn := rayMaxIn X Y P Q x y
  let dOut := rayMaxOut X Y P Q x y
  have hdInProps : ∀ i ∈ supportIdx x, 0 ≤ dIn i ∧
      (x - (dIn i * x i) • Pi.single i 1, y) ∈ strongFrontier (pps X Y P Q) := fun i hi ↦ by
    have hA := rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyNe
      (mem_supportIdx_iff.mp hi)
    exact ⟨hA.1, hA.2.1⟩
  have hdOutProps : ∀ r ∈ supportIdx y, 0 ≤ dOut r ∧
      (x, y + (dOut r * y r) • Pi.single r 1) ∈ strongFrontier (pps X Y P Q) := fun r hr ↦ by
    have hA := rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxT hy
      (mem_supportIdx_iff.mp hr)
    exact ⟨hA.1, hA.2.1⟩
  have h8 := lemma8 hX hV hVne hU ⟨hxT, hx, hxNe, hy, hyNe⟩
  dsimp only at h8
  obtain ⟨iMin, hiMin, hiMinEq⟩ := Finset.exists_mem_eq_inf' hxS dIn
  obtain ⟨rMin, hrMin, hrMinEq⟩ := Finset.exists_mem_eq_inf' hyS dOut
  have hDM : DNatMinus X Y P Q x y = dIn iMin := h8.1.2.trans hiMinEq
  have hDP : DNatPlus X Y P Q x y = dOut rMin := h8.2.2.trans hrMinEq
  have hDMNonneg : 0 ≤ DNatMinus X Y P Q x y := hDM ▸ (hdInProps iMin hiMin).1
  have hDPNonneg : 0 ≤ DNatPlus X Y P Q x y := hDP ▸ (hdOutProps rMin hrMin).1
  have hBddS : BddAbove {val : ℝ | ∃ deltaM deltaP,
      NatSlackFeasible X Y P Q x y deltaM deltaP ∧
      val = gNatMinus x deltaM * gNatPlus y deltaP} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨dM, dP, ⟨hdM, hdP, _, _, _⟩, rfl⟩
    exact mul_le_one_of_le_one_nonneg_le_one
      (gNatMinus_le_one fun i _ ↦ hdM i)
      (gNatPlus_pos_of_nonneg fun r _ ↦ hdP r).le
      (gNatPlus_le_one fun r _ ↦ hdP r)
  have hBddB : BddAbove {val : ℝ | ∃ deltaM deltaP,
      NatSlackFeasible X Y P Q x y deltaM deltaP ∧
      val = gNatMinus x deltaM * hNatPlus y deltaP} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨dM, dP, ⟨hdM, hdP, _, _, _⟩, rfl⟩
    exact mul_le_one_of_le_one_nonneg_le_one
      (gNatMinus_le_one fun i _ ↦ hdM i)
      (hNatPlus_pos_of_nonneg hyS fun r _ ↦ hdP r).le
      (hNatPlus_le_one fun r _ ↦ hdP r)
  have hFeasIn : ∀ i ∈ supportIdx x, NatSlackFeasible X Y P Q x y (dIn i • Pi.single i 1) 0 ∧
      gNatMinus x (dIn i • Pi.single i 1) = 1 - dIn i / (m : ℝ) := by
    classical
    intro i hi
    refine ⟨⟨fun k ↦ by
        by_cases hk : k = i
        · simp [hk, (hdInProps i hi).1]
        · simp [hk],
      fun _ ↦ le_rfl,
      fun k hk ↦ by
        have hne : k ≠ i := fun hEq ↦ hk (hEq ▸ hi)
        simp [hne],
      fun _ _ ↦ rfl, ?_⟩, ?_⟩
    · have hFront := (hdInProps i hi).2
      have hEq1 : (fun k ↦ x k - (dIn i • Pi.single i (1 : ℝ)) k * x k) =
          x - (dIn i * x i) • Pi.single i 1 := by
        ext k; by_cases hk : k = i
        · simp [hk]
        · simp [hk]
      have hEq2 : (fun r ↦ y r + (0 : Fin s → ℝ) r * y r) = y := by ext r; simp
      rwa [hEq1, hEq2]
    · rw [gNatMinus_def]
      simp [Pi.single_apply, Finset.sum_ite_eq', hi]
  have hFeasOut : ∀ r ∈ supportIdx y, NatSlackFeasible X Y P Q x y 0 (dOut r • Pi.single r 1) ∧
      gNatPlus y (dOut r • Pi.single r 1) = 1 / (1 + dOut r / (s : ℝ)) ∧
      hNatPlus y (dOut r • Pi.single r 1) = 1 - dOut r / ((s : ℝ) * (1 + dOut r)) := by
    classical
    intro r hr
    refine ⟨⟨fun _ ↦ le_rfl,
      fun l ↦ by
        by_cases hl : l = r
        · simp [hl, (hdOutProps r hr).1]
        · simp [hl],
      fun _ _ ↦ rfl,
      fun l hl ↦ by
        have hne : l ≠ r := fun hEq ↦ hl (hEq ▸ hr)
        simp [hne], ?_⟩, ?_, hNatPlus_single hr (hdOutProps r hr).1⟩
    · have hFront := (hdOutProps r hr).2
      have hEq1 : (fun i ↦ x i - (0 : Fin m → ℝ) i * x i) = x := by ext i; simp
      have hEq2 : (fun l ↦ y l + (dOut r • Pi.single r (1 : ℝ)) l * y l) =
          y + (dOut r * y r) • Pi.single r 1 := by
        ext l; by_cases hl : l = r
        · simp [hl]
        · simp [hl]
      rwa [hEq1, hEq2]
    · rw [gNatPlus_def]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', hr, ↓reduceIte]
      field_simp [hs.ne']
  have hLowS : max (1 - DNatMinus X Y P Q x y / (m : ℝ))
      (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) ≤ F_SNat X Y P Q x y := by
    rw [F_SNat_def, max_le_iff]
    constructor
    · rw [hDM]
      refine le_csSup hBddS ⟨dIn iMin • Pi.single iMin 1, 0, (hFeasIn iMin hiMin).1, ?_⟩
      rw [(hFeasIn iMin hiMin).2, gNatPlus_zero, mul_one]
    · rw [hDP]
      refine le_csSup hBddS ⟨0, dOut rMin • Pi.single rMin 1, (hFeasOut rMin hrMin).1, ?_⟩
      rw [gNatMinus_zero, one_mul, (hFeasOut rMin hrMin).2.1]
  have hLowB : max (1 - DNatMinus X Y P Q x y / (m : ℝ))
      (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) ≤
      F_BNat X Y P Q x y := by
    rw [F_BNat_def, max_le_iff]
    constructor
    · rw [hDM]
      refine le_csSup hBddB ⟨dIn iMin • Pi.single iMin 1, 0, (hFeasIn iMin hiMin).1, ?_⟩
      rw [(hFeasIn iMin hiMin).2, hNatPlus_zero, mul_one]
    · rw [hDP]
      refine le_csSup hBddB ⟨0, dOut rMin • Pi.single rMin 1, (hFeasOut rMin hrMin).1, ?_⟩
      rw [gNatMinus_zero, one_mul, (hFeasOut rMin hrMin).2.2]
  have hUpperS : F_SNat X Y P Q x y ≤ max (1 - DNatMinus X Y P Q x y / (m : ℝ))
      (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) := by
    rw [F_SNat_def]
    refine csSup_le ⟨_, _, _, (hFeasOut rMin hrMin).1, rfl⟩ ?_
    rintro _ ⟨dM, dP, hFeas, rfl⟩
    have hdM := hFeas.1
    have hdP := hFeas.2.1
    by_cases hZero : (∃ i ∈ supportIdx x, dIn i = 0) ∨ (∃ r ∈ supportIdx y, dOut r = 0)
    · have hMax1 : max (1 - DNatMinus X Y P Q x y / (m : ℝ))
          (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) = 1 := by
        rcases hZero with ⟨i₀, hi₀, hdi₀⟩ | ⟨r₀, hr₀, hdr₀⟩
        · have hDM0 : DNatMinus X Y P Q x y = 0 := by
            refine le_antisymm ?_ hDMNonneg
            rw [h8.1.2]
            exact (Finset.inf'_le dIn hi₀).trans_eq hdi₀
          rw [hDM0, zero_div, sub_zero, max_eq_left]
          have hDen : 1 ≤ 1 + DNatPlus X Y P Q x y / (s : ℝ) := by
            linarith [div_nonneg hDPNonneg hs.le]
          exact div_le_one_of_le₀ hDen (by linarith)
        · have hDP0 : DNatPlus X Y P Q x y = 0 := by
            refine le_antisymm ?_ hDPNonneg
            rw [h8.2.2]
            exact (Finset.inf'_le dOut hr₀).trans_eq hdr₀
          rw [hDP0, zero_div, add_zero, div_one, max_eq_right]
          linarith [div_nonneg hDMNonneg hm.le]
      rw [hMax1]
      exact mul_le_one_of_le_one_nonneg_le_one (gNatMinus_le_one fun i _ ↦ hdM i)
        (gNatPlus_pos_of_nonneg fun r _ ↦ hdP r).le (gNatPlus_le_one fun r _ ↦ hdP r)
    · rw [not_or] at hZero
      push Not at hZero
      have hgPPos : 0 < gNatPlus y dP := gNatPlus_pos_of_nonneg fun r _ ↦ hdP r
      have hMNonneg : 0 ≤ max (1 - DNatMinus X Y P Q x y / (m : ℝ))
          (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) :=
        le_max_of_le_right (div_nonneg zero_le_one
          (add_nonneg zero_le_one (div_nonneg hDPNonneg hs.le)))
      rcases le_or_gt (gNatMinus x dM) 0 with hm0 | hmPos
      · exact (mul_nonpos_of_nonpos_of_nonneg hm0 hgPPos.le).trans hMNonneg
      · have hdInPos : ∀ i ∈ supportIdx x, 0 < dIn i := fun i hi ↦
          lt_of_le_of_ne (hdInProps i hi).1 (Ne.symm (hZero.1 i hi))
        have hdOutPos : ∀ r ∈ supportIdx y, 0 < dOut r := fun r hr ↦
          lt_of_le_of_ne (hdOutProps r hr).1 (Ne.symm (hZero.2 r hr))
        obtain ⟨w, z, hw, hz, hSumWZ, hLeM, hLeP⟩ := simplex_weights_of_natSlackFeasible
          hX hV hVne hU ⟨hxT, hx, hxNe, hy, hyNe⟩ hdInPos hdOutPos hFeas
        have hGMLe : gNatMinus x dM ≤ gNatMinus x (fun i ↦ w i * dIn i) :=
          gNatMinus_le_of_le_support hLeM
        have hGPLe : gNatPlus y dP ≤ gNatPlus y (fun r ↦ z r * dOut r) :=
          gNatPlus_le_of_le_support
            (fun r hr ↦ mul_nonneg (hz r hr) (hdOutPos r hr).le) hLeP
        have hMulLe : gNatMinus x dM * gNatPlus y dP ≤
            gNatMinus x (fun i ↦ w i * dIn i) * gNatPlus y (fun r ↦ z r * dOut r) :=
          mul_le_mul hGMLe hGPLe hgPPos.le (hmPos.le.trans hGMLe)
        have hMIn : ∀ i ∈ supportIdx x, 1 - dIn i / (m : ℝ) ≤
            max (1 - DNatMinus X Y P Q x y / (m : ℝ))
              (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) := fun i hi ↦ by
          refine le_max_of_le_left (sub_le_sub_left (div_le_div_of_nonneg_right ?_ hm.le) 1)
          rw [h8.1.2]; exact Finset.inf'_le dIn hi
        have hMOut : ∀ r ∈ supportIdx y, 1 / (1 + dOut r / (s : ℝ)) ≤
            max (1 - DNatMinus X Y P Q x y / (m : ℝ))
              (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) := fun r hr ↦ by
          refine le_max_of_le_right (one_div_le_one_div_of_le ?_ ?_)
          · linarith [div_nonneg hDPNonneg hs.le]
          · refine add_le_add_right (div_le_div_of_nonneg_right ?_ hs.le) 1
            rw [h8.2.2]; exact Finset.inf'_le dOut hr
        have hSimp := simplex_fS_bound (supportIdx x) (supportIdx y) dIn dOut w z hw hz hSumWZ
          (fun r hr ↦ (hdOutPos r hr).le) hMIn hMOut
        exact hMulLe.trans (by simpa [gNatMinus_def, gNatPlus_def] using hSimp)
  have hUpperB : F_BNat X Y P Q x y ≤ max (1 - DNatMinus X Y P Q x y / (m : ℝ))
      (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) := by
    rw [F_BNat_def]
    refine csSup_le ⟨_, _, _, (hFeasOut rMin hrMin).1, rfl⟩ ?_
    rintro _ ⟨dM, dP, hFeas, rfl⟩
    have hdM := hFeas.1
    have hdP := hFeas.2.1
    have hDenDPPos : 0 < (s : ℝ) * (1 + DNatPlus X Y P Q x y) := mul_pos hs (by linarith)
    by_cases hZero : (∃ i ∈ supportIdx x, dIn i = 0) ∨ (∃ r ∈ supportIdx y, dOut r = 0)
    · have hMax1 : max (1 - DNatMinus X Y P Q x y / (m : ℝ))
          (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) = 1 := by
        rcases hZero with ⟨i₀, hi₀, hdi₀⟩ | ⟨r₀, hr₀, hdr₀⟩
        · have hDM0 : DNatMinus X Y P Q x y = 0 := by
            refine le_antisymm ?_ hDMNonneg
            rw [h8.1.2]; exact (Finset.inf'_le dIn hi₀).trans_eq hdi₀
          rw [hDM0, zero_div, sub_zero, max_eq_left]
          linarith [div_nonneg hDPNonneg hDenDPPos.le]
        · have hDP0 : DNatPlus X Y P Q x y = 0 := by
            refine le_antisymm ?_ hDPNonneg
            rw [h8.2.2]; exact (Finset.inf'_le dOut hr₀).trans_eq hdr₀
          rw [hDP0, zero_div, sub_zero, max_eq_right]
          linarith [div_nonneg hDMNonneg hm.le]
      rw [hMax1]
      exact mul_le_one_of_le_one_nonneg_le_one (gNatMinus_le_one fun i _ ↦ hdM i)
        (hNatPlus_pos_of_nonneg hyS fun r _ ↦ hdP r).le (hNatPlus_le_one fun r _ ↦ hdP r)
    · rw [not_or] at hZero
      push Not at hZero
      have hhPPos : 0 < hNatPlus y dP := hNatPlus_pos_of_nonneg hyS fun r _ ↦ hdP r
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
      have hMNonneg : 0 ≤ max (1 - DNatMinus X Y P Q x y / (m : ℝ))
          (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) := by
        refine le_max_of_le_right ?_
        have hFrac : DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y)) ≤ 1 := by
          rw [div_le_one hDenDPPos]; nlinarith
        linarith
      rcases le_or_gt (gNatMinus x dM) 0 with hm0 | hmPos
      · exact (mul_nonpos_of_nonpos_of_nonneg hm0 hhPPos.le).trans hMNonneg
      · have hdInPos : ∀ i ∈ supportIdx x, 0 < dIn i := fun i hi ↦
          lt_of_le_of_ne (hdInProps i hi).1 (Ne.symm (hZero.1 i hi))
        have hdOutPos : ∀ r ∈ supportIdx y, 0 < dOut r := fun r hr ↦
          lt_of_le_of_ne (hdOutProps r hr).1 (Ne.symm (hZero.2 r hr))
        obtain ⟨w, z, hw, hz, hSumWZ, hLeM, hLeP⟩ := simplex_weights_of_natSlackFeasible
          hX hV hVne hU ⟨hxT, hx, hxNe, hy, hyNe⟩ hdInPos hdOutPos hFeas
        have hGMLe : gNatMinus x dM ≤ gNatMinus x (fun i ↦ w i * dIn i) :=
          gNatMinus_le_of_le_support hLeM
        have hHPLe : hNatPlus y dP ≤ hNatPlus y (fun r ↦ z r * dOut r) :=
          hNatPlus_le_of_le_support
            (fun r hr ↦ mul_nonneg (hz r hr) (hdOutPos r hr).le) hLeP
        have hMulLe : gNatMinus x dM * hNatPlus y dP ≤
            gNatMinus x (fun i ↦ w i * dIn i) * hNatPlus y (fun r ↦ z r * dOut r) :=
          mul_le_mul hGMLe hHPLe hhPPos.le (hmPos.le.trans hGMLe)
        have hCardLe : ((supportIdx y).card : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (supportIdx y)).trans_eq (Fintype.card_fin s)
        have hMLeOne : max (1 - DNatMinus X Y P Q x y / (m : ℝ))
            (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) ≤ 1 := by
          rw [max_le_iff]
          constructor
          · linarith [div_nonneg hDMNonneg hm.le]
          · linarith [div_nonneg hDPNonneg hDenDPPos.le]
        have hMIn : ∀ i ∈ supportIdx x, 1 - dIn i / (m : ℝ) ≤
            max (1 - DNatMinus X Y P Q x y / (m : ℝ))
              (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) := fun i hi ↦ by
          refine le_max_of_le_left (sub_le_sub_left (div_le_div_of_nonneg_right ?_ hm.le) 1)
          rw [h8.1.2]; exact Finset.inf'_le dIn hi
        have hMOut : ∀ r ∈ supportIdx y, 1 - dOut r / ((s : ℝ) * (1 + dOut r)) ≤
            max (1 - DNatMinus X Y P Q x y / (m : ℝ))
              (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) := fun r hr ↦ by
          refine le_max_of_le_right (sub_le_sub_left ?_ 1)
          have hLe : DNatPlus X Y P Q x y ≤ dOut r := by
            rw [h8.2.2]; exact Finset.inf'_le dOut hr
          have hDen2 : 0 < (s : ℝ) * (1 + dOut r) := mul_pos hs (by linarith [(hdOutProps r hr).1])
          rw [div_le_div_iff₀ hDenDPPos hDen2]
          nlinarith
        have hSimp := simplex_fB_bound (supportIdx x) (supportIdx y) hyS hCardLe dIn dOut
          w z hw hz hSumWZ (fun r hr ↦ (hdOutPos r hr).le) hMIn hMOut hMLeOne
        exact hMulLe.trans (by simpa [gNatMinus_def, hNatPlus_def] using hSimp)
  have hFSEq : F_SNat X Y P Q x y =
      max (1 - DNatMinus X Y P Q x y / (m : ℝ))
        (1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))) := le_antisymm hUpperS hLowS
  have hFBEq : F_BNat X Y P Q x y =
      max (1 - DNatMinus X Y P Q x y / (m : ℝ))
        (1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) :=
    le_antisymm hUpperB hLowB
  have hFSPos : 0 < F_SNat X Y P Q x y := by
    rw [hFSEq]
    have hDen : 0 < 1 + DNatPlus X Y P Q x y / (s : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hDPNonneg hs.le)
    exact lt_of_lt_of_le (one_div_pos.mpr hDen) (le_max_right _ _)
  have hFSLe : F_SNat X Y P Q x y ≤ 1 := by
    rw [hFSEq, max_le_iff]
    constructor
    · linarith [div_nonneg hDMNonneg hm.le]
    · exact div_le_one_of_le₀
        (by linarith [div_nonneg hDPNonneg hs.le])
        (add_nonneg zero_le_one (div_nonneg hDPNonneg hs.le))
  have hFBLt : 1 - 1 / (s : ℝ) < F_BNat X Y P Q x y := by
    rw [hFBEq]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hDen : 0 < (s : ℝ) * (1 + DNatPlus X Y P Q x y) := mul_pos hs (by linarith)
    have hFrac : DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y)) < 1 / (s : ℝ) := by
      rw [div_lt_div_iff₀ hDen hs]
      nlinarith
    linarith
  have hFBPos : 0 < F_BNat X Y P Q x y := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
    have hRem : 0 ≤ 1 - 1 / (s : ℝ) := by linarith [(div_le_one hs).mpr hs1]
    linarith
  have hFBLe : F_BNat X Y P Q x y ≤ 1 := by
    rw [hFBEq, max_le_iff]
    have hDen : 0 ≤ (s : ℝ) * (1 + DNatPlus X Y P Q x y) := mul_nonneg hs.le (by linarith)
    constructor
    · linarith [div_nonneg hDMNonneg hm.le]
    · linarith [div_nonneg hDPNonneg hDen]
  exact ⟨⟨hFSEq, hFSPos, hFSLe⟩, ⟨hFBEq, hFBLt, hFBPos, hFBLe⟩⟩

end Lemma9AndTheorems456

end Papers.arxiv_2404_14820
