module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.DistinguisherBounds
public import Papers.arxiv_2412_15160.DistinguisherWitnesses
public import PaperLib.InformationTheory.Coding.RandomSchurBounds

/-!
# Schur-Square Distinguisher for Quasi-GRS and TGRS Codes

This module formalizes Sections 2.1.1 and 4 of Couvreur, Pratihar, Tanısalı, and Zappatore,
"On the structure of the Schur squares of Twisted Generalized Reed-Solomon codes and
application to cryptanalysis" (`arXiv:2412.15160v2`, `One_file.tex`), establishing Schur-square
dimension bounds for quasi-GRS codes, their shortenings, and Twisted Generalized Reed–Solomon
(TGRS) codes, together with repaired distinguisher parameter ranges and concrete non-vacuity
witnesses, all verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_15160.prop_randomsquare`,
  `Papers.arxiv_2412_15160.prop_randomsquaredim_repaired`:
  preliminary Schur-product dimension bounds and asymptotic full Schur-square dimension for random
  systematic codes with `k × (n k - k)` parity blocks satisfying `∀ᶠ k, (k + 1).choose 2 ≤ n k`.
* `Papers.arxiv_2412_15160.polyMaxDeg`,
  `Papers.arxiv_2412_15160.natDegree_le_polyMaxDeg`,
  `Papers.arxiv_2412_15160.le_degreeLT_polyMaxDeg_add_one`,
  `Papers.arxiv_2412_15160.exists_natDegree_eq_polyMaxDeg`,
  `Papers.arxiv_2412_15160.le_polyMaxDeg_of_isPolyQuasiGRS`,
  `Papers.arxiv_2412_15160.polyMaxDeg_eq_of_isPolyQuasiGRS_zero`,
  `Papers.arxiv_2412_15160.IsPolyQuasiGRS.ne_bot`,
  `Papers.arxiv_2412_15160.exists_natDegree_eq_polyMaxDeg_of_isPolyQuasiGRS`:
  maximal polynomial degree `d_ℓ` of a finite-dimensional polynomial subspace and its relation to
  `IsPolyQuasiGRS k ℓ P`.
* `Papers.arxiv_2412_15160.prop_dim_sq_qGRS`,
  `Papers.arxiv_2412_15160.prop_dim_sq_qGRS_int`:
  three-part upper bound on `Module.finrank F (schurSquare C)` for an `ℓ`-qGRS evaluation code
  and non-negativity of the `ℓ`-twist bound in `ℤ`.
* `Papers.arxiv_2412_15160.thm_dimCI2_repaired`,
  `Papers.arxiv_2412_15160.cor_sq_TGRS_repaired`:
  repaired shortened Schur-square upper bounds requiring `I.card ≤ k - ℓ` (and `ℓ ≤ k` for TGRS
  codes as in the TGRS definition).
* `Papers.arxiv_2412_15160.thm_distinguisher_range_repaired`:
  repaired distinguisher parameter regime `2 * (ℓ + 2) ≤ k` and
  `3 * ℓ ^ 2 + 13 * ℓ + 8 ≤ 2 * (Fintype.card ι - k)`.
* `Papers.arxiv_2412_15160.lem_one_twist_sq_bound`,
  `Papers.arxiv_2412_15160.thm_one_twist_distinguisher_range`:
  `1`-TGRS `min (3 * k - 1) (2 * k + t)` bounds and the `10 ≤ Fintype.card ι - k` distinguisher
  range.
* `Papers.arxiv_2412_15160.finrank_schurSquare_trsCode_zmod13_eta_two`,
  `Papers.arxiv_2412_15160.distinguisher_witness_zmod17`,
  `Papers.arxiv_2412_15160.distinguisher_witness_zmod19`:
  joint concrete non-vacuity checks over `ZMod 13`, `ZMod 17`, and `ZMod 19`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Preliminaries on Schur squares and empty-set shortening -/

section Preliminaries

/-- **Proposition `prop:randomsquare`**: for finite-dimensional linear codes `A` and `B`,
`dim (A ⋆ B) ≤ dim A * dim B` and `dim (A²) ≤ (dim A + 1).choose 2`. -/
theorem prop_randomsquare {F ι : Type*} [Field F] (A B : LinearCode F ι)
    [FiniteDimensional F A] [FiniteDimensional F B] :
    Module.finrank F (schurCode A B) ≤ Module.finrank F A * Module.finrank F B ∧
      Module.finrank F (schurSquare A) ≤ (Module.finrank F A + 1).choose 2 :=
  ⟨finrank_schurCode_le A B, finrank_schurSquare_le A⟩

/-- **Proposition `prop:randomsquaredim` (`One_file.tex:L367-372`, repaired)**: over a fixed finite
field `F`, the strict length condition `(k + 1).choose 2 < n k` alone does not imply
`Prob[dim A² < (k + 1).choose 2] = o(1)` (for `n k = (k + 1).choose 2 + 1` the failure probability
stays bounded below by a positive `F`-dependent constant; see
`erratum_randomsquaredim_v2_tight_length` in `Errata.lean`). Introducing the asymptotic slack
`(1 - α * k ^ (-ε))` for any `α > 0`, `ε < 1` (in particular `0 < ε < 1`), and any schedule
`n : ℕ → ℕ` eventually satisfying `(k + 1).choose 2 ≤ n k`, the proportion of `k × (n k - k)` parity
blocks `Rmat` whose systematic code has Schur-square dimension at most
`(k + 1).choose 2 * (1 - α * k ^ (-ε))` tends to `0` as `k → ∞`. -/
theorem prop_randomsquaredim_repaired {F : Type*} [Field F] [Fintype F]
    (n : ℕ → ℕ) {α ε : ℝ} (hα : 0 < α) (hε1 : ε < 1)
    (hn : ∀ᶠ k in Filter.atTop, (k + 1).choose 2 ≤ n k) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin (n k - k)) F ↦
          (Module.finrank F (schurSquare (systematicCode Rmat)) : ℝ) ≤
            ((k + 1).choose 2 : ℝ) * (1 - α * (k : ℝ) ^ (-ε))).card : ℝ) /
        (Fintype.card F : ℝ) ^ (k * (n k - k)))
      Filter.atTop (nhds 0) :=
  CodingTheory.tendsto_prob_finrank_schurSquare_systematicCode n hα hε1 hn

end Preliminaries

end Papers.arxiv_2412_15160
