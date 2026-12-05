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

public import Papers.arxiv_2410_15329.CertYZCheck

/-!
# Polyhedral Branch-and-Bound Certificates for `\label{lem:swap_yz1}`

This module contains the verified rational branch-and-bound certificates proving the two
decomposed MILP lower bounds (`\eqref{eqn:break-up-milp}`, Section 5.2) on the strict-order
cone `0 < x < y < z`:
* `Δ₃(y, z, x) ≥ 17/216`, i.e., `Δ₃(y, z, x) - α₃ ≥ -23/1080` (`29` branch-and-bound nodes), and
* `h₄(y, z, x) - h₄(z, y, x) ≥ -7/324` (`217` branch-and-bound nodes),
yielding `Δ₄(y, z, x) ≥ 37/648 > 1/20 = α₄`.
-/

public section

namespace Papers.arxiv_2410_15329

private def polyDelta3YZRaw : SymPoly :=
  (symDeltaSum 3).subst ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨1, 0, 0⟩

private def pruneDelta3YZ : List (Option (LinAtom × List (ℕ × LinAtom))) :=
  [
    none, some (.nonneg ⟨1, (-1), 0⟩, yz_fk0), some (.nonneg ⟨0, 1, (-1)⟩, yz_fk1),
    some (.nonneg ⟨1, 0, (-1)⟩, yz_fk2), none, some (.nonneg ⟨1, (-2), 0⟩, yz_fk3),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6), none, none, none, none,
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6), none, none,
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4), none, none,
    some (.nonneg ⟨(-1), 1, (-1)⟩, yz_fk7), none, none, some (.nonneg ⟨1, (-4), 0⟩, yz_fk8),
    some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9), none, none, none,
    some (.nonneg ⟨1, (-1), (-1)⟩, yz_fk10), none, none, none,
    some (.nonneg ⟨2, (-2), 0⟩, yz_fk11), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), none, none, none, none,
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), none, none,
    none, none, none, none, none, some (.nonneg ⟨2, (-2), 0⟩, yz_fk11), none,
    some (.nonneg ⟨2, (-3), 0⟩, yz_fk13), none, none, none, none, none, none, none, none,
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨0, 1, (-1)⟩, yz_fk5), some (.pos ⟨0, 1, (-1)⟩, yz_fk5),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6),
    some (.pos ⟨1, 0, (-1)⟩, yz_fk6), some (.pos ⟨1, 0, (-1)⟩, yz_fk6), none, none, none, none,
    none, none, some (.pos ⟨1, (-2), 0⟩, yz_fk9), some (.pos ⟨1, (-2), 0⟩, yz_fk9), none, none,
    none, none, some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4),
    some (.pos ⟨1, (-1), 0⟩, yz_fk4), some (.pos ⟨1, (-1), 0⟩, yz_fk4), none, none, none, none,
    none, none, none, none, none, none, some (.nonneg ⟨(-1), 1, (-1)⟩, yz_fk7), none,
    some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12), some (.pos ⟨(-1), 1, (-1)⟩, yz_fk12),
    some (.nonneg ⟨(-1), 1, (-2)⟩, yz_fk14), some (.nonneg ⟨2, 0, (-3)⟩, yz_fk15), none, none,
    none, none, none, none, some (.nonneg ⟨(-3), 1, (-1)⟩, yz_fk16), none
  ]

private def polyDelta3YZ : SymPoly := pruneTerms coneAtomsYZ polyDelta3YZRaw pruneDelta3YZ

private def certDelta3YZ : BndCert :=
  (.branch (.nonneg ⟨1, 1, (-1)⟩)
  yz_n12
  (.leaf [] [
      yz_eP 216 [yz_fk46, yz_fk47, yz_fk48, yz_fk5], yz_e0,
      yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk12],
      yz_e0,
      yz_eP 36 [yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk138],
      yz_e0, yz_eN (-36), yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk62],
      yz_eN (-36), yz_eP 0 [yz_fk139], yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
      yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
      yz_eP 6
        [
          yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
          yz_fk139, yz_fk58, yz_fk138
        ],
      yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
      yz_e0, yz_eN (-6), yz_eP 0 [yz_fk140], yz_eP 0 [yz_fk138],
      yz_eP 0 [yz_fk138], yz_eN (-6), yz_eN (-6), yz_eN (-6), yz_eN (-6),
      yz_eN (-6), yz_eN (-6), yz_eP 0 [yz_fk138], yz_eP 0 [yz_fk138],
      yz_eP 0 [yz_fk141], yz_eP 0 [yz_fk142], yz_eN (-6), yz_eN (-6),
      yz_eN (-6), yz_eP 0 [yz_fk143], yz_eN (-6), yz_eN (-6), yz_eN (-6),
      yz_eN (-6), yz_eP 0 [yz_fk62], yz_eN (-6), yz_eP 0 [yz_fk143],
      yz_eP 0 [yz_fk62], yz_eN (-6), yz_eN (-6)]))

private theorem certDelta3YZ_valid :
    certDelta3YZ.check polyDelta3YZ 102 coneAtomsYZ = true := by
  decide


/-- First decomposed MILP bound for `(y, z, x)` (Section 5.2, line 765): for all `0 < x < y < z`,
`Δ₃(y, z, x) - α₃ ≥ -23/1080` (equivalently `Δ₃(y, z, x) ≥ 17/216`). -/
theorem delta3_yzx_sub_alpha3_ge {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (-23 / 1080 : ℝ) ≤ deltaSum 3 y z x - thresholdAlpha 3 := by
  have hctx := coneAtomsYZ_holds hx hxy hyz
  have h1 := BndCert.sound polyDelta3YZ 102 coneAtomsYZ certDelta3YZ
    certDelta3YZ_valid hctx
  rw [polyDelta3YZ, pruneTerms_eval coneAtomsYZ polyDelta3YZRaw pruneDelta3YZ hctx] at h1
  have hev : polyDelta3YZRaw.eval x y z = deltaSum 3 y z x := by
    simp only [polyDelta3YZRaw, SymPoly.eval_subst, symDeltaSum_eval 3 (by decide),
      LinForm.eval_def]
    have hy : ((0 : ℤ) : ℝ) * x + ((1 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = y := by norm_num
    have hz' : ((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((1 : ℤ) : ℝ) * z = z := by norm_num
    have hx' : ((1 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = x := by norm_num
    rw [hy, hz', hx']
  rw [hev] at h1
  have ha : thresholdAlpha 3 = (1 / 10 : ℝ) := by norm_num [thresholdAlpha_def]
  norm_num at h1 ⊢
  linarith

/-- Second decomposed MILP bound for `(y, z, x)` (Section 5.2, line 766): for all `0 < x < y < z`,
`h₄(y, z, x) - h₄(z, y, x) ≥ -7/324`. -/
theorem roundElim4_yzx_sub_zyx_ge {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (-7 / 324 : ℝ) ≤ roundElimFormula 4 y z x - roundElimFormula 4 z y x := by
  have hctx := coneAtomsYZ_holds hx hxy hyz
  have h1 := BndCert.sound polyDiff4YZVal (-28) coneAtomsYZ certDiff4YZ
    certDiff4YZ_valid hctx
  rw [← pruneDiff4YZ_eq,
    pruneTerms_eval coneAtomsYZ polyDiff4YZRaw (pruneDiff4YZPos ++ pruneDiff4YZNeg) hctx] at h1
  have hev : polyDiff4YZRaw.eval x y z = roundElimFormula 4 y z x - roundElimFormula 4 z y x := by
    rw [polyDiff4YZRaw_def, ← SymPoly.add_def]
    simp only [polyDiff4YZPosRaw_def, polyDiff4YZNegRaw_def, SymPoly.eval_add,
      SymPoly.eval_subst, SymPoly.eval_scale, symRoundElim_eval 4 (by decide), LinForm.eval_def]
    have hy : ((0 : ℤ) : ℝ) * x + ((1 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = y := by norm_num
    have hz' : ((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((1 : ℤ) : ℝ) * z = z := by norm_num
    have hx' : ((1 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = x := by norm_num
    have h0 : ((0 : ℤ) : ℝ) * y + ((1 : ℤ) : ℝ) * z + ((0 : ℤ) : ℝ) * x = z := by norm_num
    have h1' : ((1 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z + ((0 : ℤ) : ℝ) * x = y := by norm_num
    have h2' : ((0 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z + ((1 : ℤ) : ℝ) * x = x := by norm_num
    rw [hy, hz', hx', h0, h1', h2']
    ring
  rw [hev] at h1
  norm_num at h1 ⊢
  linarith

/-- Lemma 4 (`\label{lem:swap_yz1}`, Section 5.2): for all `0 < x < y < z`,
`Δ₄(y, z, x) ≥ 37/648 > 1/20 = (1/2)⁴ (4/5) = α₄`. -/
theorem lemma_swap_yz1 {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (37 / 648 : ℝ) ≤ deltaSum 4 y z x ∧ thresholdAlpha 4 < deltaSum 4 y z x := by
  have h1 := delta3_yzx_sub_alpha3_ge hx hxy hyz
  have h2 := roundElim4_yzx_sub_zyx_ge hx hxy hyz
  have hid := deltaSum_sub_alpha_succ 3 y z x
  have ha : thresholdAlpha 4 = (1 / 20 : ℝ) := by norm_num [thresholdAlpha_def]
  constructor <;> linarith

end Papers.arxiv_2410_15329
