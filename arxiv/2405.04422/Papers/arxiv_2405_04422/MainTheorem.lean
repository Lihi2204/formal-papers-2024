module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Graff, "Homotopy braid groups are
   torsion-free", arXiv:2405.04422 (v1), https://arxiv.org/abs/2405.04422 (DOI:
   https://doi.org/10.1093/imrn/rnaf275). Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.HomotopyBraid.HomotopyBraidGroup

import Papers.arxiv_2405_04422.AlgebraicObstruction
import Papers.arxiv_2405_04422.TorsionCharacterization

/-!
# Torsion-Freeness of Homotopy Braid Groups and Braid Groups

This module formalizes the concluding main results of Graff's paper on torsion in homotopy braid
groups (`Homotopybraidtorsion.tex`, end of Section 2.2 and
Introduction):

1. **Main Theorem (`homotopyBraidGroup_isMulTorsionFree`)**: for every number of strands `n`, the
   homotopy braid group `HomotopyBraidGroup n` is torsion-free (`IsMulTorsionFree`), obtained by
   combining the conjugacy characterization of torsion
   (`not_isMulTorsionFree_iff_exists_prime_isConj_lambda`) with the algebraic fixed-point
   obstruction (`HomotopyWeldedBraidGroup.not_isConj_lambda_ofHomotopyBraid`).
2. **Pure braid torsion-freeness (`TauCeti.BraidGroup.pureBraidGroup_isMulTorsionFree`)**: for
   every `n`, the classical pure braid group `TauCeti.BraidGroup.pureSubgroup n` is torsion-free.
3. **Braid group torsion-freeness (`TauCeti.BraidGroup.braidGroup_isMulTorsionFree`)**: as a
   corollary via the quotient homomorphism `HomotopyBraidGroup.mk n` whose kernel lies inside
   `TauCeti.BraidGroup.pureSubgroup n`, the braid group `TauCeti.BraidGroup n` is torsion-free for
   every `n` (recovering the Fadell–Neuwirth theorem).
4. **Intended-domain non-vacuity and Lin's question witnesses**: for every `3 ≤ n` (and concretely
   for `n = 3`), `HomotopyBraidGroup.mk n` is a surjective homomorphism from `TauCeti.BraidGroup n`
   onto a non-abelian torsion-free group, and `sigma 0` has infinite order in
   `HomotopyBraidGroup 3`.

## Main declarations

- `HomotopyBraidGroup.homotopyBraidGroup_isMulTorsionFree`: torsion-freeness of
  `HomotopyBraidGroup n` for every `n`.
- `HomotopyBraidGroup.homotopyBraid_eq_one_of_pow_eq_one`: elementwise power formulation of
  torsion-freeness in `HomotopyBraidGroup n`.
- `Papers.arxiv_2405_04422.TauCeti.BraidGroup.pureBraidGroup_isMulTorsionFree`: torsion-freeness of
  `TauCeti.BraidGroup.pureSubgroup n` for every `n`.
- `TauCeti.BraidGroup.braidGroup_isMulTorsionFree`: torsion-freeness of `TauCeti.BraidGroup n`
  for every `n`.
- `HomotopyBraidGroup.homotopyBraidGroup_three_nonabelian_and_torsionFree`: concrete `3`-strand
  witness that `HomotopyBraidGroup 3` is non-abelian, torsion-free, and contains an element
  `sigma 0` of infinite order.
- `HomotopyBraidGroup.homotopyBraidGroup_lin_quotient`: for every `3 ≤ n`, `HomotopyBraidGroup.mk n`
  is a surjective homomorphism onto a non-abelian torsion-free group (explicit answer to Lin's
  question).
- `HomotopyBraidGroup.homotopyBraidGroup_three_lin_quotient`: concrete `3`-strand witness for
  Lin's question.

## Source correspondence

- `Homotopybraidtorsion.tex`:
  - Theorem 2.9 (`\label{thmtorsionfree}`):
    `Papers.arxiv_2405_04422.HomotopyBraidGroup.homotopyBraidGroup_isMulTorsionFree`,
    `Papers.arxiv_2405_04422.HomotopyBraidGroup.homotopyBraid_eq_one_of_pow_eq_one`.
  - Proposition 2.10 (`\label{propPntorsionfree}`):
    `Papers.arxiv_2405_04422.TauCeti.BraidGroup.pureBraidGroup_isMulTorsionFree`.
  - Corollary 2.11 (`\label{coroBntorsionfree}`):
    `Papers.arxiv_2405_04422.TauCeti.BraidGroup.braidGroup_isMulTorsionFree`.
  - Introduction (lines 88–100, explicit answer to Lin's question):
    `HomotopyBraidGroup.homotopyBraidGroup_three_nonabelian_and_torsionFree`,
    `Papers.arxiv_2405_04422.HomotopyBraidGroup.homotopyBraidGroup_lin_quotient`,
    `Papers.arxiv_2405_04422.HomotopyBraidGroup.homotopyBraidGroup_three_lin_quotient`.
-/

public section

namespace Papers.arxiv_2405_04422

/-! ### 1. Torsion-Freeness of Homotopy Braid Groups -/

namespace HomotopyBraidGroup

open _root_.HomotopyBraidGroup

/-- The homotopy braid group `HomotopyBraidGroup n` is torsion-free for every number of strands
`n`. -/
theorem homotopyBraidGroup_isMulTorsionFree (n : ℕ) :
    IsMulTorsionFree (HomotopyBraidGroup n) := by
  by_contra h
  obtain ⟨p, hp, -, b, hconj⟩ :=
    (not_isMulTorsionFree_iff_exists_prime_isConj_lambda n).mp h
  exact HomotopyWeldedBraidGroup.not_isConj_lambda_ofHomotopyBraid hp.two_le b hconj

/-- Elementwise torsion-freeness of `HomotopyBraidGroup n`: if `β ^ k = 1` for a positive natural
number `k`, then `β = 1`. -/
theorem homotopyBraid_eq_one_of_pow_eq_one {n k : ℕ} {β : HomotopyBraidGroup n}
    (hk : 0 < k) (h : β ^ k = 1) : β = 1 := by
  have := homotopyBraidGroup_isMulTorsionFree n
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, h⟩).eq_one'

end HomotopyBraidGroup

/-! ### 2. Torsion-Freeness of Pure Braid Groups and Braid Groups -/

namespace TauCeti.BraidGroup

open _root_.TauCeti.BraidGroup

/-- The classical pure braid group `TauCeti.BraidGroup.pureSubgroup n` is torsion-free for every
number of strands `n`. -/
theorem pureBraidGroup_isMulTorsionFree (n : ℕ) :
    IsMulTorsionFree (TauCeti.BraidGroup.pureSubgroup n) :=
  isMulTorsionFree_pureSubgroup n

/-- The classical braid group `TauCeti.BraidGroup n` is torsion-free for every number of strands
`n`. -/
theorem braidGroup_isMulTorsionFree (n : ℕ) : IsMulTorsionFree (TauCeti.BraidGroup n) := by
  have := HomotopyBraidGroup.homotopyBraidGroup_isMulTorsionFree n
  have := pureBraidGroup_isMulTorsionFree n
  refine IsMulTorsionFree.of_not_isOfFinOrder fun b hb hfin ↦ hb ?_
  have hmk : HomotopyBraidGroup.mk n b = 1 :=
    ((HomotopyBraidGroup.mk n).isOfFinOrder hfin).eq_one'
  have hpure : b ∈ pureSubgroup n := HomotopyBraidGroup.ker_mk_le_pureSubgroup n hmk
  obtain ⟨k, hkpos, hbk⟩ := hfin.exists_pow_eq_one
  have hfinPure : IsOfFinOrder (⟨b, hpure⟩ : pureSubgroup n) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hkpos, Subtype.ext hbk⟩
  exact congrArg Subtype.val hfinPure.eq_one'

end TauCeti.BraidGroup

/-! ### 3. Intended-Domain Non-Vacuity and Lin's Question Witnesses -/

namespace HomotopyBraidGroup

open _root_.HomotopyBraidGroup

/-- Concrete `3`-strand witness: `HomotopyBraidGroup 3` is non-abelian, torsion-free, and its
generator `sigma 0` has infinite order. -/
theorem homotopyBraidGroup_three_nonabelian_and_torsionFree :
    (¬ Commute (sigma (0 : Fin (3 - 1))) (sigma (1 : Fin (3 - 1)))) ∧
      IsMulTorsionFree (HomotopyBraidGroup 3) ∧
      ¬ IsOfFinOrder (sigma (0 : Fin (3 - 1))) := by
  have hnc : ¬ Commute (sigma (0 : Fin (3 - 1))) (sigma (1 : Fin (3 - 1))) :=
    not_commute_sigma_three
  have htf : IsMulTorsionFree (HomotopyBraidGroup 3) :=
    homotopyBraidGroup_isMulTorsionFree 3
  refine ⟨hnc, htf, fun hfin ↦ hnc ?_⟩
  have h1 : sigma (0 : Fin (3 - 1)) = 1 := hfin.eq_one'
  rw [h1]
  exact Commute.one_left _

/-- Explicit answer to Lin's question for every `3 ≤ n`: the canonical projection
`mk n : TauCeti.BraidGroup n →* HomotopyBraidGroup n` is a surjective homomorphism onto a
non-abelian torsion-free group. -/
theorem homotopyBraidGroup_lin_quotient {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (mk n) ∧
      (¬ Commute (sigma (n := n) ⟨0, by omega⟩) (sigma (n := n) ⟨1, by omega⟩)) ∧
      IsMulTorsionFree (HomotopyBraidGroup n) := by
  refine ⟨mk_surjective n, ?_, homotopyBraidGroup_isMulTorsionFree n⟩
  intro hcomm
  have hp := congrArg (fun g : HomotopyBraidGroup n ↦ (permHom n g ⟨0, by omega⟩ : ℕ)) hcomm.eq
  simp only [map_mul, permHom_sigma, Equiv.Perm.mul_apply,
    TauCeti.BraidGroup.val_transposition_apply] at hp
  have h01 : (0 : ℕ) ≠ 1 := by omega
  have h02 : (0 : ℕ) ≠ 2 := by omega
  have h12 : (1 : ℕ) ≠ 2 := by omega
  simp [h01, h02, h12] at hp

/-- Concrete `3`-strand witness for Lin's question: `mk 3` maps `TauCeti.BraidGroup 3` surjectively
onto the non-abelian torsion-free group `HomotopyBraidGroup 3`. -/
theorem homotopyBraidGroup_three_lin_quotient :
    Function.Surjective (mk 3) ∧
      (¬ Commute (sigma (0 : Fin (3 - 1))) (sigma (1 : Fin (3 - 1)))) ∧
      IsMulTorsionFree (HomotopyBraidGroup 3) :=
  ⟨mk_surjective 3, not_commute_sigma_three, homotopyBraidGroup_isMulTorsionFree 3⟩

end HomotopyBraidGroup

end Papers.arxiv_2405_04422
