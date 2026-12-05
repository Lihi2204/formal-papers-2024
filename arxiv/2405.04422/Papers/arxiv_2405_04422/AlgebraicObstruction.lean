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

public import PaperLib.GroupTheory.HomotopyBraid.HomotopyWeldedBraid

/-!
# Algebraic Obstruction for Classical Conjugates of the Cyclic Virtual Braid

This module formalizes Section 2.2 ("An algebraic obstruction") of Graff's paper on torsion in
homotopy braid groups (`Homotopybraidtorsion.tex`):

1. **Classical monodromy invariance**: every classical homotopy welded braid
   `β ∈ (ofHomotopyBraid n).range` fixes the ordered product of generators
   `ReducedFreeGroup.orderedGenProd n` under `artinRep n`.
2. **Edge-case disproofs (`n = 0, 1`)**: on `0` or `1` strands `HomotopyWeldedBraidGroup n` is
   trivial, so `lambda n = 1` fixes every element of `ReducedFreeGroup n` under `artinRep n` and
   `lambda 1` is conjugate to the trivial classical braid.
3. **Sharp fixed-point obstruction (`2 ≤ n`)**: for every `2 ≤ n` and every
   `β : HomotopyWeldedBraidGroup n`, `artinRep n (lambda n)` does not fix
   `artinRep n β (ReducedFreeGroup.orderedGenProd n)`.
4. **No classical conjugate (`2 ≤ n`)**: consequently, for every `2 ≤ n`, `lambda n` is not
   conjugate in `HomotopyWeldedBraidGroup n` to any classical braid `ofHomotopyBraid n b`.

## Main declarations

- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.classical_fixes_orderedGenProd`:
  every classical homotopy welded braid fixes `ReducedFreeGroup.orderedGenProd n` under `artinRep`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_fixes_orderedGenProd_one`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_forall_ne_lambda_artinRep_one`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_fixes_orderedGenProd_zero`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_forall_ne_lambda_artinRep_zero`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.isConj_lambda_classical_one`:
  counterexamples for `n = 0, 1` refuting the unguarded fixed-point claim and showing that
  `lambda 1` is conjugate to a classical braid.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_ne_self_on_orderedGenProd`:
  sharp repaired fixed-point obstruction for `2 ≤ n`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_isConj_lambda_ofHomotopyBraid`:
  for `2 ≤ n`, `lambda n` is not conjugate to any classical homotopy braid `ofHomotopyBraid n b`.
- `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_ne_self_three`,
  `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_isConj_lambda_sigma_zero_three`:
  non-vacuity witnesses on `3` strands.

## Source correspondence

- `Homotopybraidtorsion.tex`:
  - Lemma 2.7 (`\label{lemclassicalcara}`):
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.classical_fixes_orderedGenProd`.
  - Lemma 2.8 (`\label{lemnofixptswelded}`):
    `HomotopyWeldedBraidGroup.lambda_artinRep_ne_self_on_orderedGenProd` (repaired with `2 ≤ n`),
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_fixes_orderedGenProd_one`,
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_forall_ne_lambda_artinRep_one`,
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_artinRep_fixes_orderedGenProd_zero`,
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_forall_ne_lambda_artinRep_zero`,
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.isConj_lambda_classical_one`.
  - Section 2.2 conjugacy obstruction (lines 437 and 469–473):
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.not_isConj_lambda_ofHomotopyBraid`.
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup

/-! ### 1. Classical Monodromy Invariance -/

section ClassicalCharacterization

/-- Every classical homotopy welded braid `β ∈ (ofHomotopyBraid n).range` fixes the ordered
product of generators `ReducedFreeGroup.orderedGenProd n` under `artinRep n`. -/
theorem classical_fixes_orderedGenProd {n : ℕ} {β : HomotopyWeldedBraidGroup n}
    (hβ : β ∈ (ofHomotopyBraid n).range) :
    artinRep n β (ReducedFreeGroup.orderedGenProd n) = ReducedFreeGroup.orderedGenProd n :=
  artinRep_orderedGenProd_of_mem_range_ofHomotopyBraid hβ

end ClassicalCharacterization

/-! ### 2. Edge-Case Disproofs for `n = 0, 1` -/

section EdgeCaseDisproofs

/-- On `1` strand, `lambda 1 = 1` fixes `artinRep 1 β (ReducedFreeGroup.orderedGenProd 1)` for
every `β : HomotopyWeldedBraidGroup 1`. -/
theorem lambda_artinRep_fixes_orderedGenProd_one (β : HomotopyWeldedBraidGroup 1) :
    artinRep 1 (lambda 1) (artinRep 1 β (ReducedFreeGroup.orderedGenProd 1)) =
      artinRep 1 β (ReducedFreeGroup.orderedGenProd 1) := by
  rw [subsingleton_one.elim (lambda 1) 1, map_one, MulAut.one_apply]

/-- Refutation of the unguarded fixed-point obstruction on `1` strand. -/
theorem not_forall_ne_lambda_artinRep_one :
    ¬ (∀ β : HomotopyWeldedBraidGroup 1,
      artinRep 1 (lambda 1) (artinRep 1 β (ReducedFreeGroup.orderedGenProd 1)) ≠
        artinRep 1 β (ReducedFreeGroup.orderedGenProd 1)) :=
  fun h ↦ h 1 (lambda_artinRep_fixes_orderedGenProd_one 1)

/-- On `0` strands, `lambda 0 = 1` fixes `artinRep 0 β (ReducedFreeGroup.orderedGenProd 0)` for
every `β : HomotopyWeldedBraidGroup 0`. -/
theorem lambda_artinRep_fixes_orderedGenProd_zero (β : HomotopyWeldedBraidGroup 0) :
    artinRep 0 (lambda 0) (artinRep 0 β (ReducedFreeGroup.orderedGenProd 0)) =
      artinRep 0 β (ReducedFreeGroup.orderedGenProd 0) := by
  rw [subsingleton_zero.elim (lambda 0) 1, map_one, MulAut.one_apply]

/-- Refutation of the unguarded fixed-point obstruction on `0` strands. -/
theorem not_forall_ne_lambda_artinRep_zero :
    ¬ (∀ β : HomotopyWeldedBraidGroup 0,
      artinRep 0 (lambda 0) (artinRep 0 β (ReducedFreeGroup.orderedGenProd 0)) ≠
        artinRep 0 β (ReducedFreeGroup.orderedGenProd 0)) :=
  fun h ↦ h 1 (lambda_artinRep_fixes_orderedGenProd_zero 1)

/-- On `1` strand, `lambda 1` is conjugate to a classical homotopy braid (namely `1`). -/
theorem isConj_lambda_classical_one :
    ∃ b : HomotopyBraidGroup 1, IsConj (lambda 1) (ofHomotopyBraid 1 b) :=
  ⟨1, by rw [map_one, subsingleton_one.elim (lambda 1) 1]⟩

end EdgeCaseDisproofs

/-! ### 3. Sharp Fixed-Point and Conjugacy Obstructions for `2 ≤ n` -/

section Obstruction

/-- Sharp fixed-point obstruction: for every `2 ≤ n` and every `β : HomotopyWeldedBraidGroup n`,
`artinRep n (lambda n)` does not fix `artinRep n β (ReducedFreeGroup.orderedGenProd n)`. -/
theorem lambda_artinRep_ne_self_on_orderedGenProd {n : ℕ} (hn : 2 ≤ n)
    (β : HomotopyWeldedBraidGroup n) :
    artinRep n (lambda n) (artinRep n β (ReducedFreeGroup.orderedGenProd n)) ≠
      artinRep n β (ReducedFreeGroup.orderedGenProd n) :=
  artinRep_lambda_ne_self_of_two_le hn β

/-- For every `2 ≤ n`, the cyclic virtual braid `lambda n` is not conjugate in
`HomotopyWeldedBraidGroup n` to any classical homotopy braid `ofHomotopyBraid n b`. -/
theorem not_isConj_lambda_ofHomotopyBraid {n : ℕ} (hn : 2 ≤ n) (b : HomotopyBraidGroup n) :
    ¬ IsConj (lambda n) (ofHomotopyBraid n b) := by
  rw [isConj_iff]
  rintro ⟨c, hc⟩
  have hfix : artinRep n (c * lambda n * c⁻¹) (ReducedFreeGroup.orderedGenProd n) =
      ReducedFreeGroup.orderedGenProd n :=
    hc ▸ classical_fixes_orderedGenProd ⟨b, rfl⟩
  have hstep :
      artinRep n (lambda n) (artinRep n c⁻¹ (ReducedFreeGroup.orderedGenProd n)) =
        artinRep n c⁻¹ (ReducedFreeGroup.orderedGenProd n) := by
    have h1 := congrArg (artinRep n c⁻¹) hfix
    rwa [← MulAut.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      map_mul, MulAut.mul_apply] at h1
  exact lambda_artinRep_ne_self_on_orderedGenProd hn c⁻¹ hstep

end Obstruction

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `3` strands: `artinRep 3 (lambda 3)` moves the image of
`ReducedFreeGroup.orderedGenProd 3` under the mixed classical/virtual braid `sigma 0 * rho 1`. -/
theorem lambda_artinRep_ne_self_three :
    artinRep 3 (lambda 3) (artinRep 3 (sigma 0 * rho 1) (ReducedFreeGroup.orderedGenProd 3)) ≠
      artinRep 3 (sigma 0 * rho 1) (ReducedFreeGroup.orderedGenProd 3) :=
  lambda_artinRep_ne_self_on_orderedGenProd (by decide) (sigma 0 * rho 1)

/-- Non-vacuity witness on `3` strands: `lambda 3` is not conjugate to the classical generator
`ofHomotopyBraid 3 (HomotopyBraidGroup.sigma 0)`. -/
theorem not_isConj_lambda_sigma_zero_three :
    ¬ IsConj (lambda 3) (ofHomotopyBraid 3 (HomotopyBraidGroup.sigma 0)) :=
  not_isConj_lambda_ofHomotopyBraid (by decide) (HomotopyBraidGroup.sigma 0)

end Witnesses

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
