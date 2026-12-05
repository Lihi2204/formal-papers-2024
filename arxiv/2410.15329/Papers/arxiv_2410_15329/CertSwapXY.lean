module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertXYCheck

/-!
# Polyhedral Branch-and-Bound Certificates for `\label{lem:swap_xy1}`

This module contains the verified rational branch-and-bound certificates proving the two
decomposed MILP lower bounds (`\eqref{eqn:break-up-milp}`, Section 5.1) on the strict-order
cone `0 < x < y < z`:
* `Δ₃(x, y, z) ≥ 1/12`, i.e., `Δ₃(x, y, z) - α₃ ≥ -1/60` (`15` branch-and-bound nodes), and
* `h₄(x, y, z) - h₄(y, x, z) ≥ -11/648` (`185` branch-and-bound nodes),
yielding `Δ₄(x, y, z) ≥ 43/648 > 1/20 = α₄`.
-/

public section

namespace Papers.arxiv_2410_15329

private def polyDelta3XYRaw : SymPoly := symDeltaSum 3

private def pruneDelta3XY : List (Option (LinAtom × List (ℕ × LinAtom))) :=
  [
    none, none, some (.nonneg ⟨1, (-1), 0⟩, xy_fk0), none, none, none, none, none,
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1), none, none,
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.nonneg ⟨1, (-2), 0⟩, xy_fk4), none, none, none, none, none,
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2), none, none, none, none,
    none, none, none, none, none, none, some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), none, none, none, none, none, none, none, none, none,
    none, some (.nonneg ⟨(-1), 1, (-1)⟩, xy_fk6), none, some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), none, none, none, none, some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), none, none, none, none, none, none,
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-1), 0⟩, xy_fk1), some (.pos ⟨1, (-1), 0⟩, xy_fk1),
    some (.pos ⟨1, (-2), 0⟩, xy_fk7), some (.pos ⟨1, (-2), 0⟩, xy_fk7),
    some (.nonneg ⟨1, (-4), 0⟩, xy_fk8), none, none, none, some (.nonneg ⟨2, (-2), 0⟩, xy_fk9),
    none, none, none, some (.nonneg ⟨1, (-1), (-1)⟩, xy_fk10), none, none, none, none, none,
    none, none, none, none, some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5),
    some (.pos ⟨(-1), 1, (-1)⟩, xy_fk5), none, none, some (.nonneg ⟨2, (-3), 0⟩, xy_fk11),
    none, some (.nonneg ⟨2, (-2), 0⟩, xy_fk9), none, none, none, none, none, none, none, none,
    none, some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨0, 1, (-1)⟩, xy_fk3), some (.pos ⟨0, 1, (-1)⟩, xy_fk3),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2),
    some (.pos ⟨1, 0, (-1)⟩, xy_fk2), some (.pos ⟨1, 0, (-1)⟩, xy_fk2)
  ]

private def polyDelta3XY : SymPoly := pruneTerms coneAtoms polyDelta3XYRaw pruneDelta3XY

private def certDelta3XY : BndCert :=
  (.branch (.nonneg ⟨(-1), (-1), 1⟩)
  xy_n1
  xy_n5)

private theorem certDelta3XY_valid :
    certDelta3XY.check polyDelta3XY 108 coneAtoms = true := by
  decide


/-- First decomposed MILP bound (Section 5.1, line 742): for all `0 < x < y < z`,
`Δ₃(x, y, z) - α₃ ≥ -1/60` (equivalently `Δ₃(x, y, z) ≥ 1/12`). -/
theorem delta3_sub_alpha3_ge_neg_one_sixtieth {x y z : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (-1 / 60 : ℝ) ≤ deltaSum 3 x y z - thresholdAlpha 3 := by
  have hctx := coneAtoms_holds hx hxy hyz
  have h1 := BndCert.sound polyDelta3XY 108 coneAtoms certDelta3XY certDelta3XY_valid hctx
  rw [polyDelta3XY, pruneTerms_eval coneAtoms polyDelta3XYRaw pruneDelta3XY hctx,
    polyDelta3XYRaw, symDeltaSum_eval 3 (by decide) x y z] at h1
  have ha : thresholdAlpha 3 = (1 / 10 : ℝ) := by norm_num [thresholdAlpha_def]
  norm_num at h1 ⊢
  linarith

/-- Second decomposed MILP bound (Section 5.1, line 743): for all `0 < x < y < z`,
`h₄(x, y, z) - h₄(y, x, z) ≥ -11/648`. -/
theorem roundElim4_sub_swap_ge_neg_eleven_648 {x y z : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (-11 / 648 : ℝ) ≤ roundElimFormula 4 x y z - roundElimFormula 4 y x z := by
  have hctx := coneAtoms_holds hx hxy hyz
  have h1 := BndCert.sound polyDiff4XYVal (-22) coneAtoms certDiff4XY certDiff4XY_valid hctx
  rw [← pruneDiff4XY_eq,
    pruneTerms_eval coneAtoms polyDiff4XYRaw (pruneDiff4XYPos ++ pruneDiff4XYNeg) hctx] at h1
  have hev : polyDiff4XYRaw.eval x y z = roundElimFormula 4 x y z - roundElimFormula 4 y x z := by
    rw [polyDiff4XYRaw_def, ← SymPoly.add_def]
    simp only [polyDiff4XYPosRaw_def, polyDiff4XYNegRaw_def, SymPoly.eval_add,
      SymPoly.eval_scale, SymPoly.eval_subst, symRoundElim_eval 4 (by decide), LinForm.eval_def]
    have hy : ((0 : ℤ) : ℝ) * x + ((1 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = y := by norm_num
    have hx' : ((1 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = x := by norm_num
    have hz' : ((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((1 : ℤ) : ℝ) * z = z := by norm_num
    rw [hy, hx', hz']
    ring
  rw [hev] at h1
  norm_num at h1 ⊢
  linarith

/-- Lemma 3 (`\label{lem:swap_xy1}`, Section 5.1): for all `0 < x < y < z`,
`Δ₄(x, y, z) ≥ 43/648 > 1/20 = (1/2)⁴ (4/5) = α₄`. -/
theorem lemma_swap_xy1 {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (43 / 648 : ℝ) ≤ deltaSum 4 x y z ∧ thresholdAlpha 4 < deltaSum 4 x y z := by
  have h1 := delta3_sub_alpha3_ge_neg_one_sixtieth hx hxy hyz
  have h2 := roundElim4_sub_swap_ge_neg_eleven_648 hx hxy hyz
  have hid := deltaSum_sub_alpha_succ 3 x y z
  have ha : thresholdAlpha 4 = (1 / 20 : ℝ) := by norm_num [thresholdAlpha_def]
  constructor <;> linarith

end Papers.arxiv_2410_15329
