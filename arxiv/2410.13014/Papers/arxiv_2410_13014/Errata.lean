module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velibor Bojković, Jovana Nikolić, Mladen
   Zekić, "A note on rational surgeries on a Hopf link", arXiv:2410.13014 (v1),
   https://arxiv.org/abs/2410.13014, DOI: https://doi.org/10.21136/CMJ.2023.0144-22. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13014/README.md.
-/

public import Papers.arxiv_2410_13014.MainTheorem
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes Counterexamples (`arXiv:2410.13014v1`)

This module formalizes genuine-carrier counterexamples for every compiled mathematical statement or
proof-display step in `arXiv:2410.13014v1` that is mathematically false as printed under the
paper's standing assumptions:

1. **Section 3, Proposition 3.1 (line 346)**: the printed formula
   `e/f = [k_l; …, k₁ + b₀, …, bₘ]^{(-1)^{l+1}}` omits the `+ 1` on `bₘ` from
   `r/s = [b₀; b₁, …, bₘ + 1]` (and requires `l ≥ 1`). On `p/q = 2 = [2]`,
   `r/s = 3/2 = [1; 1 + 1]`, and `k = [0]` (`l = 1`), the true surgery manifold is `L(4, 3)` while
   the printed unedited formula yields `(2, 2)` whose surgery manifold is `L(3, 2)`, which is
   non-homeomorphic to `L(4, 3)` (`|π₁| = 4 ≠ 3`).
2. **Section 3, Lemma 3.3 (`\label{lem: rat func}`, line 386)**: the inductive `n ≥ 1` clause
   defines `[a₀; a₁, …, a_{n-1}, (aₙ + 1) / x]` instead of `[a₀; a₁, …, a_{n-1}, aₙ + 1 / x]`,
   refuted on the standard continued fraction `[0; 2]`.
3. **Section 3, Proof of Corollary 3.2 (lines 401–404)**: the displayed Theorem 1.1 evaluation of
   `([a₀; …, aₙ], [0; a₀, …, aₙ, l])` prints exponent `(-1)^n` (`n = as.length`) instead of
   `(-1)^{n+3} = (-1)^{n+1}` (`m = n + 2`), flipping `1/0` (`∞`) and `1/(-1)` (`-1`), witnessed by
   `p/q = 3/2 = [1; 2]` and `r/s = 3/4 = [0; 1, 2, 1]` (`n = 1`); the statement of Corollary 3.2
   itself remains true since `L(1, 0) ≅ L(1, -1) ≅ \mathbb{S}^3`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_13014

open Metric TauCeti
open scoped OnePoint

/-! ### 1. Proposition 3.1 printed formula without `+ 1` (`arXiv:2410.13014v1`, line 346) -/

/-- The `c/d` expression `[k_l; …, k₁, a₀, …, aₙ]^{(-1)^l}` in Proposition 3.1 (`l ≥ 1`,
`k = k₁ :: ks`). -/
def prop3_1_unedited_c (a₀ k₁ : ℤ) (as ks : List ℤ) : OnePoint ℚ :=
  projSignPow (cfEvalPrepend (k₁ :: ks).reverse a₀ as) (k₁ :: ks).length

/-- Definitional unfolding of `prop3_1_unedited_c`. -/
theorem prop3_1_unedited_c_def (a₀ k₁ : ℤ) (as ks : List ℤ) :
    prop3_1_unedited_c a₀ k₁ as ks =
      projSignPow (cfEvalPrepend (k₁ :: ks).reverse a₀ as) (k₁ :: ks).length :=
  (rfl)

/-- Literal printed unedited `e/f` formula `[k_l; …, k₁ + b₀, …, bₘ]^{(-1)^{l+1}}` in
Proposition 3.1 (line 346), omitting `+ 1` on `bₘ`. -/
def prop3_1_unedited_e (b₀ k₁ : ℤ) (bs ks : List ℤ) : OnePoint ℚ :=
  projSignPow (cfEvalPrepend ks.reverse (k₁ + b₀) bs) ((k₁ :: ks).length + 1)

/-- Definitional unfolding of `prop3_1_unedited_e`. -/
theorem prop3_1_unedited_e_def (b₀ k₁ : ℤ) (bs ks : List ℤ) :
    prop3_1_unedited_e b₀ k₁ bs ks =
      projSignPow (cfEvalPrepend ks.reverse (k₁ + b₀) bs) ((k₁ :: ks).length + 1) :=
  (rfl)

/-- **Erratum 1 (`arXiv:2410.13014v1`, Section 3, Proposition 3.1, line 346)**:
on `p/q = 2 = [2]`, `r/s = 3/2 = [1; 1 + 1]`, and `k = [0]` (`l = 1`), the true surgery manifold
`hopfSurgerySpace (cfEval 2 []) (cfEvalSnocAddOne 1 [1])` is `L(4, 3)`, whereas the printed
unedited formula gives `(2, 2)` whose surgery manifold is `L(3, 2)`, which is not homeomorphic to
`L(4, 3)`. -/
theorem erratum_prop3_1_unedited_counterexample :
    cfEval 2 [] = ((2 : ℚ) : OnePoint ℚ) ∧
      cfEvalSnocAddOne 1 [1] = (((3 / 2 : ℚ) : OnePoint ℚ)) ∧
      prop3_1_unedited_c 2 0 [] [] = ((2 : ℚ) : OnePoint ℚ) ∧
      prop3_1_unedited_e 1 0 [1] [] = ((2 : ℚ) : OnePoint ℚ) ∧
      (∃ (hcop43 : IsCoprime (4 : ℤ) 3) (hcop32 : IsCoprime (3 : ℤ) 2),
        Nonempty (hopfSurgerySpace (cfEval 2 []) (cfEvalSnocAddOne 1 [1]) ≃ₜ
          LensSpaceManifold 4 3 hcop43) ∧
        Nonempty (hopfSurgerySpace (prop3_1_unedited_c 2 0 [] [])
            (prop3_1_unedited_e 1 0 [1] []) ≃ₜ
          LensSpaceManifold 3 2 hcop32) ∧
        IsEmpty (LensSpaceManifold 4 3 hcop43 ≃ₜ LensSpaceManifold 3 2 hcop32)) ∧
      IsEmpty (hopfSurgerySpace (cfEval 2 []) (cfEvalSnocAddOne 1 [1]) ≃ₜ
        hopfSurgerySpace (prop3_1_unedited_c 2 0 [] []) (prop3_1_unedited_e 1 0 [1] [])) := by
  have hp : cfEval 2 [] = ((2 : ℚ) : OnePoint ℚ) := cfEval_nil 2
  have hr : cfEvalSnocAddOne 1 [1] = (((3 / 2 : ℚ) : OnePoint ℚ)) :=
    remark1_2_nonunique_presentation.2.1
  have hc : prop3_1_unedited_c 2 0 [] [] = ((2 : ℚ) : OnePoint ℚ) := by
    rw [prop3_1_unedited_c_def, List.reverse_singleton, List.length_singleton,
      cfEvalPrepend_cons_eq_cfEval, List.nil_append, cfEval_cons, cfEval_nil,
      projInv_coe_of_ne_zero (by norm_num), projAdd_coe, projSignPow_one,
      projInv_coe_of_ne_zero (by norm_num)]
    congr 1; norm_num
  have he : prop3_1_unedited_e 1 0 [1] [] = ((2 : ℚ) : OnePoint ℚ) := by
    rw [prop3_1_unedited_e_def, List.reverse_nil, List.length_singleton, cfEvalPrepend_nil,
      zero_add, cfEval_cons, cfEval_nil, projInv_coe_of_ne_zero (by norm_num), projAdd_coe,
      projSignPow_of_even (by decide)]
    congr 1; norm_num
  have hcop32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  obtain ⟨hcop43, h43', _⟩ := remark1_2_nonunique_presentation.2.2.2.2.2.2.2
  have h43 : Nonempty (hopfSurgerySpace (cfEval 2 []) (cfEvalSnocAddOne 1 [1]) ≃ₜ
      LensSpaceManifold 4 3 hcop43) := by
    rw [hp, hr]
    exact h43'
  have h32 : Nonempty (hopfSurgerySpace (prop3_1_unedited_c 2 0 [] [])
      (prop3_1_unedited_e 1 0 [1] []) ≃ₜ LensSpaceManifold 3 2 hcop32) := by
    rw [hc, he]
    have h := (slamDunk_hopfSurgery 2 (p := 2) (q := 1) (a := 3) (b := 2) (by decide) (by decide)
      (by decide) isCoprime_one_right hcop32 (by norm_num)).2
    have h2 : (((2 : ℤ) : ℚ) : OnePoint ℚ) = ((2 : ℚ) : OnePoint ℚ) := by congr 1
    have hdiv : ((((2 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ) : OnePoint ℚ) =
        ((2 : ℚ) : OnePoint ℚ) := by
      congr 1; norm_num
    rwa [h2, hdiv] at h
  have hdisj : IsEmpty (LensSpaceManifold 4 3 hcop43 ≃ₜ LensSpaceManifold 3 2 hcop32) := by
    refine ⟨fun φ ↦ ?_⟩
    have h4 : (4 : ℤ) ≠ 0 := by decide
    have h3 : (3 : ℤ) ≠ 0 := by decide
    let _ : NeZero (4 : ℤ).natAbs := ⟨Int.natAbs_ne_zero.mpr h4⟩
    let _ : NeZero (3 : ℤ).natAbs := ⟨Int.natAbs_ne_zero.mpr h3⟩
    have ψ :
        @TauCeti.LensSpace (4 : ℤ).natAbs ⟨Int.natAbs_ne_zero.mpr h4⟩ 1
            (rolfsenLensWeights 4 3 h4 hcop43) ≃ₜ
          @TauCeti.LensSpace (3 : ℤ).natAbs ⟨Int.natAbs_ne_zero.mpr h3⟩ 1
            (rolfsenLensWeights 3 2 h3 hcop32) :=
      (lensSpaceManifoldHomeomorphLensSpace h4 hcop43).symm.trans <|
        φ.trans (lensSpaceManifoldHomeomorphLensSpace h3 hcop32)
    have hcard := TauCeti.LensSpace.eq_of_homeomorph (m := (4 : ℤ).natAbs) (m' := (3 : ℤ).natAbs)
      (rolfsenLensWeights 4 3 h4 hcop43) (rolfsenLensWeights 3 2 h3 hcop32)
      (le_refl 1) (le_refl 1) ψ
    norm_num at hcard
  have hsurg_disj : IsEmpty (hopfSurgerySpace (cfEval 2 []) (cfEvalSnocAddOne 1 [1]) ≃ₜ
      hopfSurgerySpace (prop3_1_unedited_c 2 0 [] []) (prop3_1_unedited_e 1 0 [1] [])) := by
    refine ⟨fun ψ ↦ ?_⟩
    exact hdisj.false (h43.some.symm.trans (ψ.trans h32.some))
  exact ⟨hp, hr, hc, he, ⟨hcop43, hcop32, h43, h32, hdisj⟩, hsurg_disj⟩

/-! ### 2. Lemma 3.3 printed inductive clause `(aₙ + 1) / x` (`arXiv:2410.13014v1`, line 386) -/

/-- **Erratum 2 (`arXiv:2410.13014v1`, Section 3, Lemma 3.3,
line 386)**: the printed `n ≥ 1` clause `(aₙ + 1) / x` (`cfRatFuncUnedited`) disagrees with
Equation (3.1) on the standard continued fraction `[0; 2]`. -/
theorem erratum_lemma3_3_counterexample :
    IsStandardCF 0 [2] ∧
      cfRatFuncUnedited 0 [2] ≠
        (RatFunc.C (cfLastNum 0 [2] : ℚ) * RatFunc.X + RatFunc.C (cfPrevNum 0 [2] : ℚ)) /
          (RatFunc.C (cfLastDen 0 [2] : ℚ) * RatFunc.X + RatFunc.C (cfPrevDen 0 [2] : ℚ)) := by
  refine ⟨isStandardCF_singleton.mpr (by decide), ?_⟩
  rw [← cfRatFunc_eq_div_of_isStandardCF (isStandardCF_singleton.mpr (by decide))]
  exact cfRatFuncUnedited_ne_cfRatFunc_zero_two

/-! ### 3. Corollary 3.2 proof-display parity typo (`arXiv:2410.13014v1`, lines 401–404) -/

/-- **Erratum 3 (`arXiv:2410.13014v1`, Section 3, Proof of Corollary 3.2, lines 401–404)**:
for `p/q = 3/2 = [1; 2]` (`n = 1`, odd) and `r/s = 3/4 = [0; 1, 2, 1]` (`l = 1`, `3 * 3 - 2 * 4 =
1`), Theorem 1.1 evaluates `[-l + 1; -aₙ, …, -a₀, 0, a₀, …, aₙ]^{(-1)^k} - 1` with `k = n + 3 =
4` (even), producing `∞` (`1/0`), whereas the proof display prints exponent `(-1)^n` (`n = 1`, odd),
producing `-1` (`1/(-1)`). Both yield $\mathbb{S}^3$, so Corollary 3.2's theorem statement remains
valid. -/
theorem erratum_cor3_2_proof_parity_mismatch :
    cfEval 1 [2] = (((3 / 2 : ℚ) : OnePoint ℚ)) ∧
      cfEvalSnocAddOne 0 [1, 2] = (((3 / 4 : ℚ) : OnePoint ℚ)) ∧
      (3 : ℤ) * 3 - 2 * 4 = 1 ∧
      projSub (projSignPow (cfEval (-1 + 1) ((1 :: [2]).reverse.map (-·) ++ 0 :: 1 :: [2]))
          ([2].length + 3)) 1 = ∞ ∧
      projSub (projSignPow (cfEval (-1 + 1) ((1 :: [2]).reverse.map (-·) ++ 0 :: 1 :: [2]))
          ([2].length)) 1 = ((-1 : ℚ) : OnePoint ℚ) ∧
      (∞ : OnePoint ℚ) ≠ ((-1 : ℚ) : OnePoint ℚ) := by
  have hp : cfEval 1 [2] = (((3 / 2 : ℚ) : OnePoint ℚ)) := example1_4_hopfSurgery.1
  have hr : cfEvalSnocAddOne 0 [1, 2] = (((3 / 4 : ℚ) : OnePoint ℚ)) := example1_4_hopfSurgery.2.1
  have h_actual :=
    projSub_projSignPow_cfEval_neg_add_one_reverse_zero_append 1 1 [2] ([2].length + 3)
  have h_printed := projSub_projSignPow_cfEval_neg_add_one_reverse_zero_append 1 1 [2] ([2].length)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Even ([2].length + 3)) h] at h_actual
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬Even [2].length)] at h_printed
  exact ⟨hp, hr, by norm_num, h_actual, h_printed, OnePoint.infty_ne_coe (-1 : ℚ)⟩

end Papers.arxiv_2410_13014
