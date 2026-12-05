module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Metatheory.PermAndScope
public import Papers.arxiv_2405_00440.Metatheory.RestrSatTheory
public import Papers.arxiv_2405_00440.Metatheory.RestrSatInversion
public import Papers.arxiv_2405_00440.Metatheory.NoStarArg
public import Papers.arxiv_2405_00440.Metatheory.WeakeningAndSubst
public import Papers.arxiv_2405_00440.Metatheory.SubjectReduction

/-!
# Metatheory of the $\mathsf{f}$-Cube Type System

This module re-exports all six metatheory components for the $\mathsf{f}$-cube (`HasTypeF`) and
$\lambda$-cube (`HasType`) typing systems from `arXiv:2405.00440` (Section 3, Definition
`defsystems`, Figure `newsimplifiedtypes`, and Section 4):

1. `PermAndScope`: variable permutation equivariance, well-scoping, and $\square$-absence.
2. `RestrSatTheory`: basic congruence, reflexivity, symmetry, transitivity, and weakening for
   restriction satisfaction `RestrSat`.
3. `RestrSatInversion`: $\Pi$-inversion lemmas for `RestrSat`.
4. `NoStarArg`: $\sharp$-degree bounds, `NoStarArg` preservation, and degree invariance under
   `RestrSat`.
5. `WeakeningAndSubst`: middle weakening and capture-avoiding substitution for `HasType`.
6. `SubjectReduction`: generation lemmas, invariants, correctness of types, degree uniqueness,
   context reduction, and subject reduction for `HasTypeF`.

## Main declarations

- `Papers.arxiv_2405_00440.HasTypeF.correctness_and_sharp`: correctness of types together with
  strict degree increment $\sharp(B) = \sharp(A) + 1$.
- `Papers.arxiv_2405_00440.HasTypeF.subst_head`: specialized head-variable substitution lemma
  for `HasTypeF`.
- `Papers.arxiv_2405_00440.HasTypeF.subject_reduction_with_ctx`: combined multi-step subject
  reduction and multi-step context reduction for `HasTypeF`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-- Combined correctness of types and degree increment for `HasTypeF`: if
$\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} A : B$, then $B = \square$ or $\Delta \vdash B : s$,
and $\sharp(B) = \sharp(A) + 1$. -/
theorem HasTypeF.correctness_and_sharp {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasTypeF R Δ A B) :
    (B = Term.sort .box ∨ ∃ s : CubeSort, HasTypeF R Δ B (Term.sort s)) ∧
      B.sharp = A.sharp + 1 :=
  ⟨h.correctness, h.sharp_eq⟩

/-- Specialized head-declaration substitution for `HasTypeF`: substituting a well-typed argument
$N : A$ (satisfying restriction $\rho$ when $\rho$ is nonempty) into $\Delta, x :^\rho A \vdash B :
C$
yields $\Delta \vdash B[x := N] : C[x := N]$. -/
theorem HasTypeF.subst_head {R : RuleSet} {Δ : Context} {x : Var} {ρ : Restriction}
    {A B C N : Term} (hB : HasTypeF R (Δ.snoc ⟨x, ρ, A⟩) B C)
    (hN : HasTypeF R Δ N A) (hsat : ρ.Nonempty → RestrSat (rdec Δ) N ρ) :
    HasTypeF R Δ (B.subst x N) (C.subst x N) := by
  rw [Context.snoc_eq_append] at hB
  have hs := HasType.subst (Δ₁ := Δ) (Δ₂ := []) hB hN (fun _ hne ↦ hsat hne)
  simpa [Context.subst_nil, List.append_nil] using hs

/-- Combined multi-step subject reduction and context reduction for `HasTypeF`. -/
theorem HasTypeF.subject_reduction_with_ctx {R : RuleSet} {Δ₁ Δ₂ : Context} {M₁ M₂ T : Term}
    (h : HasTypeF R Δ₁ M₁ T) (hΔ : Context.MultiBeta Δ₁ Δ₂)
    (hM : Term.MultiBeta M₁ M₂) : HasTypeF R Δ₂ M₂ T :=
  (h.ctx_multiBeta hΔ).subject_reduction_multi hM

end

end Papers.arxiv_2405_00440
