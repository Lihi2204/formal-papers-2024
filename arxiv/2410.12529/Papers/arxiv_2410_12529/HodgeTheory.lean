module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v1),
   https://arxiv.org/abs/2410.12529v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12529.GhzCohomology
public import Papers.arxiv_2410_12529.HodgeInnerProduct

/-!
# Entanglement Hodge Theory, Hodge Duality, and Cohomology Symmetry

This module formalizes Section 3.3 (specialization of Hodge theory to entanglement cohomology,
Hodge duality, and symmetry of entanglement Betti numbers and Poincaré polynomials; plus endpoint
vanishing from Section 3 and Section 4) of *Hodge Theory for Entanglement Cohomology*
(`arXiv:2410.12529v1`) under standard Lean axioms, re-exporting
`Papers.arxiv_2410_12529.HodgeInnerProduct` and `Papers.arxiv_2410_12529.GhzCohomology`:

1. **Embedding entanglement cohomology into `HilbertCochain` and specializing Hodge theory**:
   `EntanglementHilbertSpace ψ` and `entanglementHilbertDiff ψ`, submodule and cohomology
   identifications via `entanglementFormToSpaceEquiv` (`entanglementHilbertFormEquiv`), unique
   norm-minimizing harmonic representatives (`existsUnique_entanglementHarmonic_rep`,
   `entanglementInner_self_re_le_of_harmonic_rep`), the entanglement Hodge isomorphism
   `harmonicFormEquivEntanglementCohomology`, the entanglement Hodge decomposition
   `entanglementHodgeDecompositionEquiv`, and `entanglementLaplacian` with the quadratic-form
   identity `entanglementInner_entanglementLaplacian_self` and harmonicity equivalence
   `entanglementLaplacian_eq_zero_iff_mem_harmonic`.
2. **Endpoint vanishing, Hodge duality, and symmetry of cohomology and Poincaré polynomials**:
   non-vanishing of reduced support projections and injectivity of $d^0$ for arbitrary density
   matrices when $n \ge 1$ (`reducedSupportProj_ne_zero_of_isDensityMatrix`,
   `closedFormSubmodule_zero_eq_bot_of_isDensityMatrix`,
   `finrank_entanglementCohomology_zero_of_isDensityMatrix`, `finrank_exactFormSubmodule_one`),
   vanishing of $H^0(\rho)$ and $H^n(\rho)$ for normalized $n$-partite pure states ($n \ge 1$),
   stability of harmonic forms under the Hodge star (`hodgeStar_mem_harmonicFormSubmodule`), the
   conjugate-linear Hodge duality isomorphism `harmonicFormHodgeStarEquiv`
   ($\mathrm{Harm}^k(\rho) \simeq_{\text{conj}} \mathrm{Harm}^{n-k}(\rho)$), dimension symmetry
   $\dim_{\mathbb{C}} H^k(\rho) = \dim_{\mathbb{C}} H^{n-k}(\rho)$
   (`finrank_entanglementCohomology_eq_sub`, `nonempty_entanglementCohomologyLinearEquiv_sub`), and
   palindromic symmetry of `poincarePolynomial` (`coeff_poincarePolynomial_sub_one_symm`,
   `coeff_poincarePolynomial_symm`).

## Main declarations

- `Papers.arxiv-2410.12529.EntanglementHilbertSpace`,
  `Papers.arxiv-2410.12529.entanglementFormToSpaceEquiv`,
  `Papers.arxiv-2410.12529.entanglementHilbertDiff`,
  `Papers.arxiv-2410.12529.entanglementHilbertDiff_comp_entanglementHilbertDiff`,
  `Papers.arxiv-2410.12529.harmonicFormSubmoduleEquivCochain`,
  `Papers.arxiv-2410.12529.entanglementCohomologyEquivCochain`
- `Papers.arxiv-2410.12529.existsUnique_entanglementHarmonic_rep`,
  `Papers.arxiv-2410.12529.entanglementInner_self_re_le_of_harmonic_rep`,
  `Papers.arxiv-2410.12529.harmonicFormEquivEntanglementCohomology`,
  `Papers.arxiv-2410.12529.finrank_harmonicFormSubmodule_eq_cohomology`,
  `Papers.arxiv-2410.12529.entanglementHodgeDecompositionEquiv`,
  `Papers.arxiv-2410.12529.existsUnique_entanglementHodgeDecomposition_summands`,
  `Papers.arxiv-2410.12529.exists_entanglementHodgeDecomposition_succ`,
  `Papers.arxiv-2410.12529.entanglementLaplacian`,
  `Papers.arxiv-2410.12529.entanglementLaplacian_eq_zero_iff_mem_harmonic`,
  `Papers.arxiv-2410.12529.entanglementLaplacian_succ_eq_zero_iff`,
  `Papers.arxiv-2410.12529.ker_entanglementLaplacian`,
  `Papers.arxiv-2410.12529.entanglementInner_entanglementLaplacian_self`
- `Papers.arxiv-2410.12529.reducedSupportProj_ne_zero_of_isDensityMatrix`,
  `Papers.arxiv-2410.12529.closedFormSubmodule_zero_eq_bot_of_isDensityMatrix`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_zero_of_isDensityMatrix`,
  `Papers.arxiv-2410.12529.finrank_exactFormSubmodule_one`,
  `Papers.arxiv-2410.12529.closedFormSubmodule_zero_eq_bot`,
  `Papers.arxiv-2410.12529.harmonicFormSubmodule_zero_eq_bot`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_zero`,
  `Papers.arxiv-2410.12529.harmonicFormSubmodule_self_eq_bot`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_self`,
  `Papers.arxiv-2410.12529.hodgeStar_mem_harmonicFormSubmodule`,
  `Papers.arxiv-2410.12529.harmonicFormHodgeStarEquiv`,
  `Papers.arxiv-2410.12529.finrank_harmonicFormSubmodule_eq_sub`,
  `Papers.arxiv-2410.12529.nonempty_harmonicFormLinearEquiv_sub`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_eq_sub`,
  `Papers.arxiv-2410.12529.nonempty_entanglementCohomologyLinearEquiv_sub`,
  `Papers.arxiv-2410.12529.coeff_poincarePolynomial_sub_one_symm`,
  `Papers.arxiv-2410.12529.coeff_poincarePolynomial_symm`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 3 (lines 930 and 950–957):
  `harmonicFormSubmodule_zero_eq_bot`, `finrank_entanglementCohomology_zero`,
  `harmonicFormSubmodule_self_eq_bot`, `finrank_entanglementCohomology_self`.
- Section 3.3 (lines 1269–1274 and 1364–1422, specialization of Lemma 3.1, Theorem 3.1,
  Theorem 3.2, and Equations (108)–(115) `\label{harmonic_condition}`):
  `EntanglementHilbertSpace`, `entanglementHilbertDiff`, `existsUnique_entanglementHarmonic_rep`,
  `entanglementInner_self_re_le_of_harmonic_rep`, `harmonicFormEquivEntanglementCohomology`,
  `entanglementHodgeDecompositionEquiv`, `existsUnique_entanglementHodgeDecomposition_summands`,
  `exists_entanglementHodgeDecomposition_succ`, `entanglementLaplacian`,
  `entanglementLaplacian_eq_zero_iff_mem_harmonic`, `entanglementLaplacian_succ_eq_zero_iff`,
  `ker_entanglementLaplacian`, `entanglementInner_entanglementLaplacian_self`.
- Section 3.3 Theorem 3.3 (`\label{hodge_duality}`, Equations (116)–(119)) and Corollary 3.1
  (`\label{symmetry_corollary}`, Equations (120)–(121)):
  `hodgeStar_mem_harmonicFormSubmodule`, `harmonicFormHodgeStarEquiv`,
  `finrank_harmonicFormSubmodule_eq_sub`, `nonempty_harmonicFormLinearEquiv_sub`,
  `finrank_entanglementCohomology_eq_sub`, `nonempty_entanglementCohomologyLinearEquiv_sub`,
  `coeff_poincarePolynomial_sub_one_symm`, `coeff_poincarePolynomial_symm`.
- Section 4 (line 1697):
  `reducedSupportProj_ne_zero_of_isDensityMatrix`,
  `closedFormSubmodule_zero_eq_bot_of_isDensityMatrix`,
  `finrank_entanglementCohomology_zero_of_isDensityMatrix`, `finrank_exactFormSubmodule_one`.

## Formalization notes

None.
-/

public section
noncomputable section

open Matrix

namespace Papers.arxiv_2410_12529

/-! ### 1. Embedding Entanglement Cohomology into `HilbertCochain` and Specializing Hodge Theory -/
section EntanglementHilbertComplex
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- `ℤ`-graded Hilbert cochain carrier equipping degree `k : ℕ` with `EntanglementHilbertForm ψ k`
and negative degrees with the zero Hilbert space `PUnit`. -/
@[expose] def EntanglementHilbertSpace (ψ : FullState α) : ℤ → Type _
  | Int.ofNat k => EntanglementHilbertForm ψ k
  | Int.negSucc _ => PUnit
/-- Normed additive commutative group structure on `EntanglementHilbertSpace ψ i`. -/
instance instNormedAddCommGroupEntanglementHilbertSpace (ψ : FullState α) :
    ∀ i : ℤ, NormedAddCommGroup (EntanglementHilbertSpace ψ i)
  | Int.ofNat k => inferInstanceAs (NormedAddCommGroup (EntanglementHilbertForm ψ k))
  | Int.negSucc _ => inferInstanceAs (NormedAddCommGroup PUnit)
/-- Complex inner product space structure on `EntanglementHilbertSpace ψ i`. -/
instance instInnerProductSpaceEntanglementHilbertSpace (ψ : FullState α) :
    ∀ i : ℤ, InnerProductSpace ℂ (EntanglementHilbertSpace ψ i)
  | Int.ofNat k => inferInstanceAs (InnerProductSpace ℂ (EntanglementHilbertForm ψ k))
  | Int.negSucc _ => inferInstanceAs (InnerProductSpace ℂ PUnit)
/-- Finite-dimensionality of `EntanglementHilbertSpace ψ i` over $\mathbb{C}$. -/
instance instFiniteDimensionalEntanglementHilbertSpace (ψ : FullState α) :
    ∀ i : ℤ, FiniteDimensional ℂ (EntanglementHilbertSpace ψ i)
  | Int.ofNat k => inferInstanceAs (FiniteDimensional ℂ (EntanglementHilbertForm ψ k))
  | Int.negSucc _ => inferInstanceAs (FiniteDimensional ℂ PUnit)
/-- Canonical $\mathbb{C}$-linear equivalence between $\Omega^k(\ket{\psi}\bra{\psi})$ and the
degree-$(k : \mathbb{Z})$ Hilbert cochain space `EntanglementHilbertSpace ψ (k : ℕ)`, given by
`entanglementHilbertFormEquiv ψ k`. -/
def entanglementFormToSpaceEquiv (ψ : FullState α) (k : ℕ) :
    EntanglementForm (pureDensityMatrix ψ) k ≃ₗ[ℂ] EntanglementHilbertSpace ψ (k : ℕ) :=
  entanglementHilbertFormEquiv ψ k
theorem entanglementFormToSpaceEquiv_eq (ψ : FullState α) (k : ℕ) :
    (entanglementFormToSpaceEquiv ψ k :
      EntanglementForm (pureDensityMatrix ψ) k ≃ₗ[ℂ] EntanglementHilbertForm ψ k) =
      entanglementHilbertFormEquiv ψ k := by rfl
@[simp] theorem inner_entanglementFormToSpaceEquiv (ψ : FullState α) (k : ℕ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    inner ℂ (entanglementFormToSpaceEquiv ψ k ω) (entanglementFormToSpaceEquiv ψ k η) =
      entanglementInner ψ k η ω := by
  change inner ℂ (entanglementHilbertFormEquiv ψ k ω) (entanglementHilbertFormEquiv ψ k η) =
    entanglementInner ψ k η ω
  rw [inner_entanglementHilbertForm, entanglementHilbertFormEquiv_apply,
    entanglementHilbertFormEquiv_apply]
theorem norm_sq_entanglementFormToSpaceEquiv (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    ‖entanglementFormToSpaceEquiv ψ k ω‖ ^ 2 = (entanglementInner ψ k ω ω).re := by
  change ‖entanglementHilbertFormEquiv ψ k ω‖ ^ 2 = (entanglementInner ψ k ω ω).re
  rw [norm_sq_entanglementHilbertForm, entanglementHilbertFormEquiv_apply]
/-- `ℤ`-graded entanglement coboundary family `d^i` acting as `entanglementDiff (pureDensityMatrix
ψ) k` (transported along `entanglementHilbertFormEquiv`) on degree `i = (k : ℕ)` and `0` on `i <
0`. -/
def entanglementHilbertDiff (ψ : FullState α) :
    ∀ i : ℤ, EntanglementHilbertSpace ψ i →ₗ[ℂ] EntanglementHilbertSpace ψ (i + 1)
  | Int.ofNat k =>
      (entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap.comp
        ((entanglementDiff (pureDensityMatrix ψ) k).comp
          (entanglementHilbertFormEquiv ψ k).symm.toLinearMap)
  | Int.negSucc _ => 0
theorem entanglementHilbertDiff_ofNat (ψ : FullState α) (k : ℕ) :
    entanglementHilbertDiff ψ (k : ℕ) =
      (entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap.comp
        ((entanglementDiff (pureDensityMatrix ψ) k).comp
          (entanglementHilbertFormEquiv ψ k).symm.toLinearMap) := by rfl
@[simp] theorem entanglementHilbertDiff_negSucc (ψ : FullState α) (m : ℕ) :
    entanglementHilbertDiff ψ (Int.negSucc m) = 0 := by rfl
/-- Nilpotency $d^{i+1} \circ d^i = 0$ of the `ℤ`-graded entanglement coboundary family. -/
theorem entanglementHilbertDiff_comp_entanglementHilbertDiff (ψ : FullState α) (i : ℤ) :
    (entanglementHilbertDiff ψ (i + 1)).comp (entanglementHilbertDiff ψ i) = 0 := by
  cases i with
  | ofNat k =>
    change ((entanglementHilbertFormEquiv ψ (k + 2)).toLinearMap.comp
      ((entanglementDiff (pureDensityMatrix ψ) (k + 1)).comp
        (entanglementHilbertFormEquiv ψ (k + 1)).symm.toLinearMap)).comp
      ((entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap.comp
        ((entanglementDiff (pureDensityMatrix ψ) k).comp
          (entanglementHilbertFormEquiv ψ k).symm.toLinearMap)) = 0
    ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, entanglementDiff_entanglementDiff (posSemidef_pureDensityMatrix
      ψ), map_zero, LinearMap.zero_apply]
  | negSucc m => rw [entanglementHilbertDiff_negSucc, LinearMap.comp_zero]
private def shiftSuccEquiv (ψ : FullState α) (k : ℕ) :
    EntanglementHilbertSpace ψ ((k + 1 : ℕ) : ℤ) ≃ₗᵢ[ℂ] EntanglementHilbertSpace ψ ((k : ℕ) + 1) :=
  LinearIsometryEquiv.refl ℂ (EntanglementHilbertForm ψ (k + 1))
private lemma shiftSuccEquiv_eq_cochainShift (ψ : FullState α) (k : ℕ) :
    cochainShiftEquiv (EntanglementHilbertSpace ψ) (Nat.cast_add_one k) = shiftSuccEquiv ψ k := by
  rw [cochainShiftEquiv_def]
  have h : Nat.cast_add_one k = (rfl : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1) := Subsingleton.elim _ _
  rw [h]; rfl
private lemma entanglementHilbertDiff_ofNat_apply (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementHilbertDiff ψ (k : ℕ) (entanglementFormToSpaceEquiv ψ k ω) =
      shiftSuccEquiv ψ k
        (entanglementFormToSpaceEquiv ψ (k + 1) (entanglementDiff (pureDensityMatrix ψ) k ω)) := by
  change (entanglementHilbertFormEquiv ψ (k + 1)
      (entanglementDiff (pureDensityMatrix ψ) k
        ((entanglementHilbertFormEquiv ψ k).symm (entanglementHilbertFormEquiv ψ k ω))) :
        EntanglementHilbertForm ψ (k + 1)) =
    entanglementHilbertFormEquiv ψ (k + 1) (entanglementDiff (pureDensityMatrix ψ) k ω)
  rw [LinearEquiv.symm_apply_apply]
private lemma cochainCodiff_entanglementHilbertDiff_apply (ψ : FullState α) (k : ℕ)
    (η : EntanglementForm (pureDensityMatrix ψ) (k + 1)) :
    cochainCodiff (entanglementHilbertDiff ψ) (k : ℕ)
      (shiftSuccEquiv ψ k (entanglementFormToSpaceEquiv ψ (k + 1) η)) =
      entanglementFormToSpaceEquiv ψ k (entanglementCodiff ψ k η) := by
  refine ext_inner_right ℂ fun x ↦ ?_
  obtain ⟨ω, rfl⟩ := (entanglementFormToSpaceEquiv ψ k).surjective x
  rw [inner_cochainCodiff_left, entanglementHilbertDiff_ofNat_apply,
    (shiftSuccEquiv ψ k).inner_map_map, inner_entanglementFormToSpaceEquiv,
    inner_entanglementFormToSpaceEquiv, entanglementInner_entanglementCodiff_right]
private lemma dPrev_entanglementHilbertDiff_zero (ψ : FullState α) :
    dPrev (entanglementHilbertDiff ψ) (0 : ℕ) = 0 := by
  have hsub : Subsingleton (EntanglementHilbertSpace ψ ((0 : ℕ) - 1)) := by
    change Subsingleton PUnit; infer_instance
  ext x; rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
private lemma codiffPrev_entanglementHilbertDiff_zero (ψ : FullState α) :
    codiffPrev (entanglementHilbertDiff ψ) (0 : ℕ) = 0 := by
  rw [codiffPrev_def, dPrev_entanglementHilbertDiff_zero, map_zero]
private lemma dPrev_eq_of_eq_add_one {V : ℤ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) {i j : ℤ}
    (hj : j = i + 1) (hj_sub : j - 1 = i) (v : V i) :
    dPrev d j ((cochainShiftEquiv V hj_sub).symm v) = (cochainShiftEquiv V hj).symm (d i v) := by
  subst hj; obtain rfl : hj_sub = add_sub_cancel_right i 1 := Subsingleton.elim _ _
  rw [dPrev_add_one, LinearMap.comp_apply, cochainShiftEquiv_rfl]
  exact congrArg (d i) ((cochainShiftEquiv V (add_sub_cancel_right i 1)).apply_symm_apply v)
private lemma codiffPrev_eq_of_eq_add_one {V : ℤ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (d : ∀ i : ℤ, V i →ₗ[ℂ] V (i + 1)) {i j : ℤ}
    (hj : j = i + 1) (hj_sub : j - 1 = i) (w : V j) :
    codiffPrev d j w =
      (cochainShiftEquiv V hj_sub).symm (cochainCodiff d i (cochainShiftEquiv V hj w)) := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [inner_codiffPrev_left]; obtain ⟨v, rfl⟩ := (cochainShiftEquiv V hj_sub).symm.surjective u
  rw [dPrev_eq_of_eq_add_one d hj hj_sub v, (cochainShiftEquiv V hj_sub).symm.inner_map_map,
    inner_cochainCodiff_left]
  have hiso := (cochainShiftEquiv V hj).symm.inner_map_map (cochainShiftEquiv V hj w) (d i v)
  rw [LinearIsometryEquiv.symm_apply_apply] at hiso; exact hiso
/-- Membership in `CochainClosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ)` coincides with
`ClosedFormSubmodule (pureDensityMatrix ψ) k` under `entanglementFormToSpaceEquiv`. -/
theorem mem_cochainClosedSubmodule_entanglement_iff (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementFormToSpaceEquiv ψ k ω ∈
      CochainClosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) ↔
      ω ∈ ClosedFormSubmodule (pureDensityMatrix ψ) k := by
  rw [mem_cochainClosedSubmodule_iff, entanglementHilbertDiff_ofNat_apply,
    (shiftSuccEquiv ψ k).map_eq_zero_iff, (entanglementFormToSpaceEquiv ψ (k + 1)).map_eq_zero_iff,
    mem_closedFormSubmodule_iff]
/-- Membership in `CochainExactSubmodule (entanglementHilbertDiff ψ) (k : ℕ)` coincides with
`ExactFormSubmodule (pureDensityMatrix ψ) k` under `entanglementFormToSpaceEquiv`. -/
@[simp] theorem mem_cochainExactSubmodule_entanglement_iff (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementFormToSpaceEquiv ψ k ω ∈
      CochainExactSubmodule (entanglementHilbertDiff ψ) (k : ℕ) ↔
      ω ∈ ExactFormSubmodule (pureDensityMatrix ψ) k := by
  cases k with
  | zero =>
    rw [cochainExactSubmodule_def, exactFormSubmodule_zero, dPrev_entanglementHilbertDiff_zero,
      LinearMap.range_zero, Submodule.mem_bot, Submodule.mem_bot,
      (entanglementFormToSpaceEquiv ψ 0).map_eq_zero_iff]
  | succ k =>
    rw [mem_cochainExactSubmodule_iff, exactFormSubmodule_succ, LinearMap.mem_range]
    have hj_sub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by omega
    let ePrev := cochainShiftEquiv (EntanglementHilbertSpace ψ) hj_sub
    constructor
    · rintro ⟨lam, hlam⟩
      obtain ⟨η, hη⟩ := (entanglementFormToSpaceEquiv ψ k).surjective (ePrev lam)
      have hlam_eq : lam = ePrev.symm (entanglementFormToSpaceEquiv ψ k η) := by
        rw [hη, ePrev.symm_apply_apply]
      rw [hlam_eq, dPrev_eq_of_eq_add_one (entanglementHilbertDiff ψ) (Nat.cast_add_one k) hj_sub,
        shiftSuccEquiv_eq_cochainShift, entanglementHilbertDiff_ofNat_apply,
        LinearIsometryEquiv.symm_apply_apply] at hlam
      exact ⟨η, (entanglementFormToSpaceEquiv ψ (k + 1)).injective hlam⟩
    · rintro ⟨η, rfl⟩
      refine ⟨ePrev.symm (entanglementFormToSpaceEquiv ψ k η), ?_⟩
      rw [dPrev_eq_of_eq_add_one (entanglementHilbertDiff ψ) (Nat.cast_add_one k) hj_sub,
        shiftSuccEquiv_eq_cochainShift, entanglementHilbertDiff_ofNat_apply,
        LinearIsometryEquiv.symm_apply_apply]
/-- Membership in `CochainCoclosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ)` coincides with
`CoclosedFormSubmodule ψ k` under `entanglementFormToSpaceEquiv`. -/
theorem mem_cochainCoclosedSubmodule_entanglement_iff (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementFormToSpaceEquiv ψ k ω ∈
      CochainCoclosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) ↔
      ω ∈ CoclosedFormSubmodule ψ k := by
  cases k with
  | zero =>
    rw [mem_cochainCoclosedSubmodule_iff, coclosedFormSubmodule_zero,
      codiffPrev_entanglementHilbertDiff_zero, LinearMap.zero_apply]; simp
  | succ k =>
    have hj_sub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by omega
    rw [mem_cochainCoclosedSubmodule_iff, mem_coclosedFormSubmodule_succ_iff,
      codiffPrev_eq_of_eq_add_one (entanglementHilbertDiff ψ) (Nat.cast_add_one k) hj_sub,
      shiftSuccEquiv_eq_cochainShift,
      (cochainShiftEquiv (EntanglementHilbertSpace ψ) hj_sub).symm.map_eq_zero_iff,
      cochainCodiff_entanglementHilbertDiff_apply,
      (entanglementFormToSpaceEquiv ψ k).map_eq_zero_iff]
/-- Membership in `CochainCoexactSubmodule (entanglementHilbertDiff ψ) (k : ℕ)` coincides with
`CoexactFormSubmodule ψ k` under `entanglementFormToSpaceEquiv`. -/
@[simp] theorem mem_cochainCoexactSubmodule_entanglement_iff (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementFormToSpaceEquiv ψ k ω ∈
      CochainCoexactSubmodule (entanglementHilbertDiff ψ) (k : ℕ) ↔
      ω ∈ CoexactFormSubmodule ψ k := by
  rw [mem_cochainCoexactSubmodule_iff, mem_coexactFormSubmodule_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨η, hη⟩ := (entanglementFormToSpaceEquiv ψ (k + 1)).surjective
      ((shiftSuccEquiv ψ k).symm y)
    have hy_eq : y = shiftSuccEquiv ψ k (entanglementFormToSpaceEquiv ψ (k + 1) η) := by
      rw [hη, LinearIsometryEquiv.apply_symm_apply]
    rw [hy_eq, cochainCodiff_entanglementHilbertDiff_apply] at hy
    exact ⟨η, (entanglementFormToSpaceEquiv ψ k).injective hy⟩
  · rintro ⟨η, rfl⟩
    exact ⟨shiftSuccEquiv ψ k (entanglementFormToSpaceEquiv ψ (k + 1) η),
      cochainCodiff_entanglementHilbertDiff_apply ψ k η⟩
/-- Membership in `CochainHarmonicSubmodule (entanglementHilbertDiff ψ) (k : ℕ)` coincides with
`HarmonicFormSubmodule ψ k` under `entanglementFormToSpaceEquiv`. -/
theorem mem_cochainHarmonicSubmodule_entanglement_iff (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementFormToSpaceEquiv ψ k ω ∈
      CochainHarmonicSubmodule (entanglementHilbertDiff ψ) (k : ℕ) ↔
      ω ∈ HarmonicFormSubmodule ψ k := by
  rw [cochainHarmonicSubmodule_def, Submodule.mem_inf, harmonicFormSubmodule_def, Submodule.mem_inf,
    mem_cochainClosedSubmodule_entanglement_iff, mem_cochainCoclosedSubmodule_entanglement_iff]
private lemma submoduleMap_eq_of_mem_iff {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N) (P : Submodule ℂ M) (Q : Submodule ℂ N)
    (h : ∀ m : M, e m ∈ Q ↔ m ∈ P) : P.map e.toLinearMap = Q := by
  ext y; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨m, hm, hmy⟩ ↦ hmy ▸ (h m).mpr hm,
    fun hy ↦ ⟨e.symm y, (h (e.symm y)).mp (by rw [e.apply_symm_apply]; exact hy),
      e.apply_symm_apply y⟩⟩
private def submoduleEquivOfMemIff {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N) (P : Submodule ℂ M) (Q : Submodule ℂ N)
    (h : ∀ m : M, e m ∈ Q ↔ m ∈ P) : P ≃ₗ[ℂ] Q where
  toFun x := ⟨e x.1, (h x.1).mpr x.2⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)
  invFun y := ⟨e.symm y.1, (h (e.symm y.1)).mp (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
/-- Submodule image identification for closed forms under `entanglementFormToSpaceEquiv`. -/
theorem map_closedFormSubmodule_eq_cochain (ψ : FullState α) (k : ℕ) :
    (ClosedFormSubmodule (pureDensityMatrix ψ) k).map
      (entanglementFormToSpaceEquiv ψ k).toLinearMap =
      CochainClosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleMap_eq_of_mem_iff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainClosedSubmodule_entanglement_iff ψ k)
/-- Submodule image identification for exact forms under `entanglementFormToSpaceEquiv`. -/
theorem map_exactFormSubmodule_eq_cochain (ψ : FullState α) (k : ℕ) :
    (ExactFormSubmodule (pureDensityMatrix ψ) k).map
      (entanglementFormToSpaceEquiv ψ k).toLinearMap =
      CochainExactSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleMap_eq_of_mem_iff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainExactSubmodule_entanglement_iff ψ k)
/-- Submodule image identification for co-closed forms under `entanglementFormToSpaceEquiv`. -/
theorem map_coclosedFormSubmodule_eq_cochain (ψ : FullState α) (k : ℕ) :
    (CoclosedFormSubmodule ψ k).map (entanglementFormToSpaceEquiv ψ k).toLinearMap =
      CochainCoclosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleMap_eq_of_mem_iff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainCoclosedSubmodule_entanglement_iff ψ k)
/-- Submodule image identification for co-exact forms under `entanglementFormToSpaceEquiv`. -/
theorem map_coexactFormSubmodule_eq_cochain (ψ : FullState α) (k : ℕ) :
    (CoexactFormSubmodule ψ k).map (entanglementFormToSpaceEquiv ψ k).toLinearMap =
      CochainCoexactSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleMap_eq_of_mem_iff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainCoexactSubmodule_entanglement_iff ψ k)
/-- Submodule image identification for harmonic forms under `entanglementFormToSpaceEquiv`. -/
theorem map_harmonicFormSubmodule_eq_cochain (ψ : FullState α) (k : ℕ) :
    (HarmonicFormSubmodule ψ k).map (entanglementFormToSpaceEquiv ψ k).toLinearMap =
      CochainHarmonicSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleMap_eq_of_mem_iff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainHarmonicSubmodule_entanglement_iff ψ k)
private def closedFormSubmoduleEquivCochain (ψ : FullState α) (k : ℕ) :
    ClosedFormSubmodule (pureDensityMatrix ψ) k ≃ₗ[ℂ]
      CochainClosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleEquivOfMemIff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainClosedSubmodule_entanglement_iff ψ k)
private def exactFormSubmoduleEquivCochain (ψ : FullState α) (k : ℕ) :
    ExactFormSubmodule (pureDensityMatrix ψ) k ≃ₗ[ℂ]
      CochainExactSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleEquivOfMemIff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainExactSubmodule_entanglement_iff ψ k)
private def coexactFormSubmoduleEquivCochain (ψ : FullState α) (k : ℕ) :
    CoexactFormSubmodule ψ k ≃ₗ[ℂ]
      CochainCoexactSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleEquivOfMemIff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainCoexactSubmodule_entanglement_iff ψ k)
/-- Canonical $\mathbb{C}$-linear equivalence between `HarmonicFormSubmodule ψ k` and
`CochainHarmonicSubmodule (entanglementHilbertDiff ψ) (k : ℕ)`. -/
def harmonicFormSubmoduleEquivCochain (ψ : FullState α) (k : ℕ) :
    HarmonicFormSubmodule ψ k ≃ₗ[ℂ]
      CochainHarmonicSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
  submoduleEquivOfMemIff (entanglementFormToSpaceEquiv ψ k) _ _
    (mem_cochainHarmonicSubmodule_entanglement_iff ψ k)
@[simp, grind =] theorem harmonicFormSubmoduleEquivCochain_apply_coe (ψ : FullState α) (k : ℕ)
    (ω : HarmonicFormSubmodule ψ k) :
    (harmonicFormSubmoduleEquivCochain ψ k ω).1 = entanglementFormToSpaceEquiv ψ k ω.1 := by rfl
@[simp, grind =] theorem harmonicFormSubmoduleEquivCochain_symm_apply_coe (ψ : FullState α) (k : ℕ)
    (x : CochainHarmonicSubmodule (entanglementHilbertDiff ψ) (k : ℕ)) :
    ((harmonicFormSubmoduleEquivCochain ψ k).symm x).1 =
      (entanglementFormToSpaceEquiv ψ k).symm x.1 := by rfl
/-- Canonical $\mathbb{C}$-linear equivalence between `EntanglementCohomology (pureDensityMatrix
ψ) k` and `CochainCohomology (entanglementHilbertDiff ψ) (k : ℕ)`. -/
def entanglementCohomologyEquivCochain (ψ : FullState α) (k : ℕ) :
    EntanglementCohomology (pureDensityMatrix ψ) k ≃ₗ[ℂ]
      CochainCohomology (entanglementHilbertDiff ψ) (k : ℕ) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (closedFormSubmoduleEquivCochain ψ k).toLinearMap fun x hx ↦ by
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact (mem_cochainExactSubmodule_entanglement_iff ψ k x.1).mpr hx)
    (Submodule.mapQ _ _ (closedFormSubmoduleEquivCochain ψ k).symm.toLinearMap fun x hx ↦ by
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact (mem_cochainExactSubmodule_entanglement_iff ψ k
        ((entanglementFormToSpaceEquiv ψ k).symm x.1)).mp
        (by rw [LinearEquiv.apply_symm_apply]; exact hx))
    (by
      apply Submodule.quot_hom_ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply])
    (by
      apply Submodule.quot_hom_ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply])
@[simp] theorem entanglementCohomologyEquivCochain_mk (ψ : FullState α) (k : ℕ)
    (ω : ClosedFormSubmodule (pureDensityMatrix ψ) k) :
    entanglementCohomologyEquivCochain ψ k (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨entanglementFormToSpaceEquiv ψ k ω.1,
        (mem_cochainClosedSubmodule_entanglement_iff ψ k ω.1).mpr ω.2⟩ := by rfl
/-- Every harmonic entanglement $k$-form minimizes the real Hodge quadratic form
$\mathrm{Re}\,\langle \omega, \omega \rangle$ over all closed representatives $\omega$ in its
entanglement cohomology class, with equality if and only if $\omega = \eta$. -/
theorem entanglementInner_self_re_le_of_harmonic_rep (ψ : FullState α) (k : ℕ)
    {η : EntanglementForm (pureDensityMatrix ψ) k}
    {hη : η ∈ ClosedFormSubmodule (pureDensityMatrix ψ) k}
    (hharm : η ∈ HarmonicFormSubmodule ψ k)
    {ω : ClosedFormSubmodule (pureDensityMatrix ψ) k}
    (hclass : (Submodule.Quotient.mk ω : EntanglementCohomology (pureDensityMatrix ψ) k) =
      Submodule.Quotient.mk ⟨η, hη⟩) :
    (entanglementInner ψ k η η).re ≤ (entanglementInner ψ k ω.1 ω.1).re ∧
      ((entanglementInner ψ k η η).re = (entanglementInner ψ k ω.1 ω.1).re ↔ ω.1 = η) := by
  let xη := entanglementFormToSpaceEquiv ψ k η
  let xω : CochainClosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
    ⟨entanglementFormToSpaceEquiv ψ k ω.1,
      (mem_cochainClosedSubmodule_entanglement_iff ψ k ω.1).mpr ω.2⟩
  have hxη_cl : xη ∈ CochainClosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
    (mem_cochainClosedSubmodule_entanglement_iff ψ k η).mpr hη
  have hxη_cocl : xη ∈ CochainCoclosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
    cochainHarmonic_le_coclosed _ _ ((mem_cochainHarmonicSubmodule_entanglement_iff ψ k η).mpr
      hharm)
  have hmk : (Submodule.Quotient.mk xω : CochainCohomology (entanglementHilbertDiff ψ) (k : ℕ)) =
      Submodule.Quotient.mk ⟨xη, hxη_cl⟩ := by
    simpa only [entanglementCohomologyEquivCochain_mk] using
      congrArg (entanglementCohomologyEquivCochain ψ k) hclass
  obtain ⟨hle, heq_iff⟩ := norm_le_of_cochainHarmonic_rep (hη := hxη_cl) hxη_cocl hmk
  rw [← norm_sq_entanglementFormToSpaceEquiv ψ k η, ← norm_sq_entanglementFormToSpaceEquiv ψ k ω.1]
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) hle 2, ?_⟩
  rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact heq_iff.trans ⟨fun h ↦ (entanglementFormToSpaceEquiv ψ k).injective h,
    congrArg (entanglementFormToSpaceEquiv ψ k)⟩
/-- Every entanglement cohomology class $c \in H^k(\ket{\psi}\bra{\psi})$ contains a unique
harmonic representative $\eta \in \mathrm{Harm}^k(\ket{\psi}\bra{\psi})$. -/
theorem existsUnique_entanglementHarmonic_rep (ψ : FullState α) (k : ℕ)
    (c : EntanglementCohomology (pureDensityMatrix ψ) k) :
    ∃! η : EntanglementForm (pureDensityMatrix ψ) k,
      (∃ hη : η ∈ ClosedFormSubmodule (pureDensityMatrix ψ) k,
        (Submodule.Quotient.mk ⟨η, hη⟩ : EntanglementCohomology (pureDensityMatrix ψ) k) = c) ∧
      η ∈ HarmonicFormSubmodule ψ k := by
  obtain ⟨x, ⟨⟨hx_cl, hx_mk⟩, hx_cocl⟩, huniq⟩ := existsUnique_cochainHarmonic_rep
    (entanglementHilbertDiff_comp_entanglementHilbertDiff ψ) (k : ℕ)
    (entanglementCohomologyEquivCochain ψ k c)
  obtain ⟨η, rfl⟩ := (entanglementFormToSpaceEquiv ψ k).surjective x
  have hη_cl : η ∈ ClosedFormSubmodule (pureDensityMatrix ψ) k :=
    (mem_cochainClosedSubmodule_entanglement_iff ψ k η).mp hx_cl
  have hη_harm : η ∈ HarmonicFormSubmodule ψ k :=
    (mem_cochainHarmonicSubmodule_entanglement_iff ψ k η).mp
      (by rw [cochainHarmonicSubmodule_def]; exact ⟨hx_cl, hx_cocl⟩)
  have hη_mk : (Submodule.Quotient.mk ⟨η, hη_cl⟩ :
      EntanglementCohomology (pureDensityMatrix ψ) k) = c := by
    apply (entanglementCohomologyEquivCochain ψ k).injective
    simpa only [entanglementCohomologyEquivCochain_mk] using hx_mk
  refine ⟨η, ⟨⟨hη_cl, hη_mk⟩, hη_harm⟩, ?_⟩
  rintro η' ⟨⟨hη'_cl, hη'_mk⟩, hη'_harm⟩
  let x' := entanglementFormToSpaceEquiv ψ k η'
  have hx'_cl : x' ∈ CochainClosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
    (mem_cochainClosedSubmodule_entanglement_iff ψ k η').mpr hη'_cl
  have hx'_cocl : x' ∈ CochainCoclosedSubmodule (entanglementHilbertDiff ψ) (k : ℕ) :=
    cochainHarmonic_le_coclosed _ _
      ((mem_cochainHarmonicSubmodule_entanglement_iff ψ k η').mpr hη'_harm)
  have hx'_mk : (Submodule.Quotient.mk ⟨x', hx'_cl⟩ :
      CochainCohomology (entanglementHilbertDiff ψ) (k : ℕ)) =
      entanglementCohomologyEquivCochain ψ k c := by
    simpa only [entanglementCohomologyEquivCochain_mk] using
      congrArg (entanglementCohomologyEquivCochain ψ k) hη'_mk
  exact (entanglementFormToSpaceEquiv ψ k).injective (huniq x' ⟨⟨hx'_cl, hx'_mk⟩, hx'_cocl⟩)
/-- Every harmonic entanglement $k$-form is closed. -/
theorem harmonicForm_le_closed (ψ : FullState α) (k : ℕ) :
    HarmonicFormSubmodule ψ k ≤ ClosedFormSubmodule (pureDensityMatrix ψ) k := by
  rw [harmonicFormSubmodule_def]; exact inf_le_left
/-- **Entanglement Hodge Isomorphism ($\mathrm{Harm}^k(\rho) \simeq_{\mathbb{C}} H^k(\rho)$)**:
canonical $\mathbb{C}$-linear isomorphism sending each harmonic entanglement $k$-form to its
entanglement cohomology class. -/
def harmonicFormEquivEntanglementCohomology (ψ : FullState α) (k : ℕ) :
    HarmonicFormSubmodule ψ k ≃ₗ[ℂ] EntanglementCohomology (pureDensityMatrix ψ) k :=
  (harmonicFormSubmoduleEquivCochain ψ k).trans
    ((cochainHarmonicEquivCohomology
      (entanglementHilbertDiff_comp_entanglementHilbertDiff ψ) (k : ℕ)).trans
      (entanglementCohomologyEquivCochain ψ k).symm)
@[simp, grind =] theorem harmonicFormEquivEntanglementCohomology_apply (ψ : FullState α) (k : ℕ)
    (ω : HarmonicFormSubmodule ψ k) :
    harmonicFormEquivEntanglementCohomology ψ k ω =
      Submodule.Quotient.mk ⟨ω.1, harmonicForm_le_closed ψ k ω.2⟩ := by
  apply (entanglementCohomologyEquivCochain ψ k).injective
  simp [harmonicFormEquivEntanglementCohomology]
/-- Equality of dimensions $\dim_{\mathbb{C}} \mathrm{Harm}^k(\ket{\psi}\bra{\psi}) =
\dim_{\mathbb{C}} H^k(\ket{\psi}\bra{\psi})$. -/
theorem finrank_harmonicFormSubmodule_eq_cohomology (ψ : FullState α) (k : ℕ) :
    Module.finrank ℂ (HarmonicFormSubmodule ψ k) =
      Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) k) :=
  (harmonicFormEquivEntanglementCohomology ψ k).finrank_eq
/-- **Entanglement Hodge Decomposition Isomorphism**:
$\Omega^k(\ket{\psi}\bra{\psi}) \simeq_{\mathbb{C}} \mathrm{im}(d^{k-1}) \times
\mathrm{im}(\delta^k) \times \mathrm{Harm}^k(\ket{\psi}\bra{\psi})$. -/
def entanglementHodgeDecompositionEquiv (ψ : FullState α) (k : ℕ) :
    EntanglementForm (pureDensityMatrix ψ) k ≃ₗ[ℂ]
      ExactFormSubmodule (pureDensityMatrix ψ) k × CoexactFormSubmodule ψ k ×
        HarmonicFormSubmodule ψ k :=
  (entanglementFormToSpaceEquiv ψ k).trans
    ((cochainHodgeDecompositionEquiv
      (entanglementHilbertDiff_comp_entanglementHilbertDiff ψ) (k : ℕ)).trans
      (LinearEquiv.prodCongr (exactFormSubmoduleEquivCochain ψ k).symm
        (LinearEquiv.prodCongr (coexactFormSubmoduleEquivCochain ψ k).symm
          (harmonicFormSubmoduleEquivCochain ψ k).symm)))
@[simp, grind =] theorem entanglementHodgeDecompositionEquiv_symm_apply (ψ : FullState α) (k : ℕ)
    (t : ExactFormSubmodule (pureDensityMatrix ψ) k × CoexactFormSubmodule ψ k ×
      HarmonicFormSubmodule ψ k) :
    (entanglementHodgeDecompositionEquiv ψ k).symm t = t.1.1 + t.2.1.1 + t.2.2.1 := by
  dsimp only [entanglementHodgeDecompositionEquiv]
  simp only [LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    cochainHodgeDecompositionEquiv_symm_apply, harmonicFormSubmoduleEquivCochain_apply_coe]
  change (entanglementFormToSpaceEquiv ψ k).symm
    (entanglementFormToSpaceEquiv ψ k t.1.1 + entanglementFormToSpaceEquiv ψ k t.2.1.1 +
      entanglementFormToSpaceEquiv ψ k t.2.2.1) = t.1.1 + t.2.1.1 + t.2.2.1
  rw [← map_add, ← map_add, LinearEquiv.symm_apply_apply]
@[simp] theorem add_entanglementHodgeDecompositionEquiv_eq (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    (entanglementHodgeDecompositionEquiv ψ k ω).1.1 +
      (entanglementHodgeDecompositionEquiv ψ k ω).2.1.1 +
      (entanglementHodgeDecompositionEquiv ψ k ω).2.2.1 = ω := by
  simpa only [entanglementHodgeDecompositionEquiv_symm_apply] using
    (entanglementHodgeDecompositionEquiv ψ k).symm_apply_apply ω
/-- Every entanglement $k$-form $\omega$ decomposes uniquely into exact, co-exact, and harmonic
summands $\omega = u + v + \xi$. -/
theorem existsUnique_entanglementHodgeDecomposition_summands (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    ∃! t : ExactFormSubmodule (pureDensityMatrix ψ) k × CoexactFormSubmodule ψ k ×
        HarmonicFormSubmodule ψ k, ω = t.1.1 + t.2.1.1 + t.2.2.1 := by
  refine ⟨entanglementHodgeDecompositionEquiv ψ k ω,
    (add_entanglementHodgeDecompositionEquiv_eq ψ k ω).symm, fun t ht ↦ ?_⟩
  apply (entanglementHodgeDecompositionEquiv ψ k).symm.injective
  rw [entanglementHodgeDecompositionEquiv_symm_apply, LinearEquiv.symm_apply_apply, ht]
/-- Potential form of the entanglement Hodge decomposition at positive degree $k + 1$: every
$(k + 1)$-form $\omega$ decomposes as $\omega = d^k \lambda + \delta^{k+1} \eta + \xi$ with
$\lambda \in \Omega^k$, $\eta \in \Omega^{k+2}$, and $\xi \in \mathrm{Harm}^{k+1}$. -/
theorem exists_entanglementHodgeDecomposition_succ (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) (k + 1)) :
    ∃ (lam : EntanglementForm (pureDensityMatrix ψ) k)
      (η : EntanglementForm (pureDensityMatrix ψ) (k + 2))
      (ξ : HarmonicFormSubmodule ψ (k + 1)),
      ω = entanglementDiff (pureDensityMatrix ψ) k lam +
        entanglementCodiff ψ (k + 1) η + ξ.1 := by
  let t := entanglementHodgeDecompositionEquiv ψ (k + 1) ω
  obtain ⟨lam, hlam⟩ := mem_exactFormSubmodule_succ_iff.mp t.1.2
  obtain ⟨η, hη⟩ := mem_coexactFormSubmodule_iff.mp t.2.1.2
  refine ⟨lam, η, t.2.2, ?_⟩
  rw [hlam, hη]; exact (add_entanglementHodgeDecompositionEquiv_eq ψ (k + 1) ω).symm
/-- The entanglement Hodge Laplacian $\Delta^k : \Omega^k(\ket{\psi}\bra{\psi}) \to
\Omega^k(\ket{\psi}\bra{\psi})$, equal to $\delta^0 \circ d^0$ at degree $0$ and
$d^{k-1} \circ \delta^{k-1} + \delta^k \circ d^k$ at degree $k \ge 1$. -/
def entanglementLaplacian (ψ : FullState α) :
    ∀ k : ℕ, EntanglementForm (pureDensityMatrix ψ) k →ₗ[ℂ]
      EntanglementForm (pureDensityMatrix ψ) k
  | 0 => (entanglementCodiff ψ 0).comp (entanglementDiff (pureDensityMatrix ψ) 0)
  | k + 1 =>
      (entanglementDiff (pureDensityMatrix ψ) k).comp (entanglementCodiff ψ k) +
        (entanglementCodiff ψ (k + 1)).comp (entanglementDiff (pureDensityMatrix ψ) (k + 1))
@[simp] theorem entanglementLaplacian_zero_apply (ψ : FullState α)
    (ω : EntanglementForm (pureDensityMatrix ψ) 0) :
    entanglementLaplacian ψ 0 ω =
      entanglementCodiff ψ 0 (entanglementDiff (pureDensityMatrix ψ) 0 ω) := by rfl
@[simp] theorem entanglementLaplacian_succ_apply (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) (k + 1)) :
    entanglementLaplacian ψ (k + 1) ω =
      entanglementDiff (pureDensityMatrix ψ) k (entanglementCodiff ψ k ω) +
        entanglementCodiff ψ (k + 1) (entanglementDiff (pureDensityMatrix ψ) (k + 1) ω) := by rfl
private lemma entanglementFormToSpaceEquiv_entanglementLaplacian (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementFormToSpaceEquiv ψ k (entanglementLaplacian ψ k ω) =
      cochainLaplacian (entanglementHilbertDiff ψ) (k : ℕ)
        (entanglementFormToSpaceEquiv ψ k ω) := by
  cases k with
  | zero =>
    rw [cochainLaplacian_apply, codiffPrev_entanglementHilbertDiff_zero, LinearMap.zero_apply,
      map_zero, zero_add, entanglementHilbertDiff_ofNat_apply,
      cochainCodiff_entanglementHilbertDiff_apply, entanglementLaplacian_zero_apply]
  | succ k =>
    have hj_sub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by omega
    rw [cochainLaplacian_apply,
      codiffPrev_eq_of_eq_add_one (entanglementHilbertDiff ψ) (Nat.cast_add_one k) hj_sub,
      shiftSuccEquiv_eq_cochainShift, cochainCodiff_entanglementHilbertDiff_apply,
      dPrev_eq_of_eq_add_one (entanglementHilbertDiff ψ) (Nat.cast_add_one k) hj_sub,
      shiftSuccEquiv_eq_cochainShift, entanglementHilbertDiff_ofNat_apply,
      LinearIsometryEquiv.symm_apply_apply, entanglementHilbertDiff_ofNat_apply,
      cochainCodiff_entanglementHilbertDiff_apply, ← map_add, ← entanglementLaplacian_succ_apply]
/-- **Harmonic Characterization via the Entanglement Hodge Laplacian**:
$\Delta^k \omega = 0 \iff \omega \in \mathrm{Harm}^k(\ket{\psi}\bra{\psi})$. -/
theorem entanglementLaplacian_eq_zero_iff_mem_harmonic (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementLaplacian ψ k ω = 0 ↔ ω ∈ HarmonicFormSubmodule ψ k := by
  rw [← (entanglementFormToSpaceEquiv ψ k).map_eq_zero_iff,
    entanglementFormToSpaceEquiv_entanglementLaplacian,
    cochainLaplacian_eq_zero_iff_mem_harmonic
      (entanglementHilbertDiff_comp_entanglementHilbertDiff ψ) (k : ℕ),
    mem_cochainHarmonicSubmodule_entanglement_iff]
/-- At degree $k + 1$, $\Delta^{k+1} \omega = 0 \iff d^{k+1} \omega = 0 \wedge
\delta^k \omega = 0$. -/
theorem entanglementLaplacian_succ_eq_zero_iff (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) (k + 1)) :
    entanglementLaplacian ψ (k + 1) ω = 0 ↔
      entanglementDiff (pureDensityMatrix ψ) (k + 1) ω = 0 ∧ entanglementCodiff ψ k ω = 0 := by
  rw [entanglementLaplacian_eq_zero_iff_mem_harmonic, mem_harmonicFormSubmodule_succ_iff]
/-- Kernel equality $\ker(\Delta^k) = \mathrm{Harm}^k(\ket{\psi}\bra{\psi})$. -/
theorem ker_entanglementLaplacian (ψ : FullState α) (k : ℕ) :
    LinearMap.ker (entanglementLaplacian ψ k) = HarmonicFormSubmodule ψ k := by
  ext ω; exact entanglementLaplacian_eq_zero_iff_mem_harmonic ψ k ω
/-- Quadratic-form identity for the entanglement Hodge Laplacian:
$\langle \omega, \Delta^{k+1}\omega \rangle = \langle \delta^k\omega, \delta^k\omega \rangle +
\langle d^{k+1}\omega, d^{k+1}\omega \rangle$ (Section 3.3, Eqs. (108)–(115) of
`arXiv:2410.12529v1`). -/
theorem entanglementInner_entanglementLaplacian_self (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) (k + 1)) :
    entanglementInner ψ (k + 1) ω (entanglementLaplacian ψ (k + 1) ω) =
      entanglementInner ψ k (entanglementCodiff ψ k ω) (entanglementCodiff ψ k ω) +
        entanglementInner ψ (k + 2) (entanglementDiff (pureDensityMatrix ψ) (k + 1) ω)
          (entanglementDiff (pureDensityMatrix ψ) (k + 1) ω) := by
  rw [entanglementLaplacian_succ_apply, entanglementInner_add_right,
    ← entanglementInner_entanglementDiff_right, entanglementInner_entanglementCodiff_right]
end EntanglementHilbertComplex

/-! ### 2. Endpoint Vanishing, Hodge Duality, and Symmetry of Cohomology Dimensions -/
section HodgeDualityAndSymmetry
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
private lemma entanglementDiff_cast (ρ : FullOp α) {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (hq' : q₁ + 1 = q₂ + 1) (θ : EntanglementForm ρ q₁) :
    entanglementDiff ρ q₂ (entanglementFormCast ρ hq θ) =
      entanglementFormCast ρ hq' (entanglementDiff ρ q₁ θ) := by
  subst hq; obtain rfl : hq' = rfl := Subsingleton.elim _ _
  rw [entanglementFormCast_rfl, entanglementFormCast_rfl]
private lemma mem_harmonicFormSubmodule_of_pos_iff (ψ : FullState α) {k : ℕ} (hk : 1 ≤ k)
    {ω : EntanglementForm (pureDensityMatrix ψ) k} :
    ω ∈ HarmonicFormSubmodule ψ k ↔
      entanglementDiff (pureDensityMatrix ψ) k ω = 0 ∧
        entanglementCodiff ψ (k - 1)
          (entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_add_cancel hk).symm ω) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Subsingleton.elim (Nat.sub_add_cancel hk).symm (rfl : m + 1 = m + 1),
    entanglementFormCast_rfl, mem_harmonicFormSubmodule_succ_iff]; rfl
private lemma entanglementFormCast_mem_harmonicFormSubmodule (ψ : FullState α) {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) {ω : EntanglementForm (pureDensityMatrix ψ) k₁}
    (hω : ω ∈ HarmonicFormSubmodule ψ k₁) :
    entanglementFormCast (pureDensityMatrix ψ) hk ω ∈ HarmonicFormSubmodule ψ k₂ := by
  subst hk; simpa only [entanglementFormCast_rfl] using hω
/-- For $n \ge 1$ and a normalized pure state $\ket{\psi}$, the degree-$0$ coboundary $d^0$ is
injective, so $\ker(d^0) = \bot$. -/
theorem closedFormSubmodule_zero_eq_bot (hn : 1 ≤ n) {ψ : FullState α}
    (hψ : IsNormalizedState ψ) : ClosedFormSubmodule (pureDensityMatrix ψ) 0 = ⊥ := by
  rw [eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot, mem_closedFormSubmodule_iff] at *
  let e₀ := entanglementFormZeroEquiv hψ.isDensityMatrix_pureDensityMatrix
  apply e₀.symm.injective; rw [map_zero]
  have hc0 : coboundaryZero (pureDensityMatrix ψ) (e₀.symm ω) = 0 := by
    rw [← entanglementDiff_zero_comp_entanglementFormZeroEquiv hψ.isDensityMatrix_pureDensityMatrix,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e₀.apply_symm_apply, hω]
  let i₀ : Fin n := ⟨0, hn⟩
  have hcomp := congrArg (fun η : EntanglementForm (pureDensityMatrix ψ) 1 ↦
    η.1 ⟨{i₀}, Finset.card_singleton i₀⟩) hc0
  simp only [coboundaryZero_coe, ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_zero] at hcomp
  exact hcomp.resolve_right (hψ.reducedSupportProj_ne_zero {i₀})
/-- Endpoint vanishing $\mathrm{Harm}^0(\ket{\psi}\bra{\psi}) = \bot$ for $n \ge 1$ and normalized
$\ket{\psi}$. -/
theorem harmonicFormSubmodule_zero_eq_bot (hn : 1 ≤ n) {ψ : FullState α}
    (hψ : IsNormalizedState ψ) : HarmonicFormSubmodule ψ 0 = ⊥ := by
  rw [harmonicFormSubmodule_def, closedFormSubmodule_zero_eq_bot hn hψ, bot_inf_eq]
/-- Vanishing of degree-$0$ entanglement cohomology $\dim_{\mathbb{C}} H^0(\ket{\psi}\bra{\psi}) =
0$ for $n \ge 1$ and normalized $\ket{\psi}$. -/
theorem finrank_entanglementCohomology_zero (hn : 1 ≤ n) {ψ : FullState α}
    (hψ : IsNormalizedState ψ) :
    Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) 0) = 0 := by
  rw [← finrank_harmonicFormSubmodule_eq_cohomology, harmonicFormSubmodule_zero_eq_bot hn hψ,
    finrank_bot]
/-- Non-vanishing of every reduced support projection $s_I \ne 0$ for any density matrix $\rho$.
-/
theorem reducedSupportProj_ne_zero_of_isDensityMatrix {ρ : FullOp α} (hρ : ρ.IsDensityMatrix)
    (I : Finset (Fin n)) : reducedSupportProj ρ I ≠ 0 := by
  intro h0
  have hmul : reducedSupportProj ρ I * reducedDensity ρ I = reducedDensity ρ I := by
    rw [reducedSupportProj_def]
    exact supportProj_mul_of_posSemidef (PosSemidef.reducedDensity hρ.posSemidef I)
  have hρI0 : reducedDensity ρ I = 0 := by rw [← hmul, h0, Matrix.zero_mul]
  have htr : (reducedDensity ρ I).trace = 1 := (trace_reducedDensity ρ I).trans hρ.trace
  rw [hρI0, Matrix.trace_zero] at htr
  exact zero_ne_one htr
/-- For $n \ge 1$ and any density matrix $\rho$, the degree-$0$ coboundary $d^0$ is injective, so
$\ker(d^0) = \bot$. -/
theorem closedFormSubmodule_zero_eq_bot_of_isDensityMatrix (hn : 1 ≤ n) {ρ : FullOp α}
    (hρ : ρ.IsDensityMatrix) : ClosedFormSubmodule ρ 0 = ⊥ := by
  rw [eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot, mem_closedFormSubmodule_iff] at *
  let e₀ := entanglementFormZeroEquiv hρ
  apply e₀.symm.injective; rw [map_zero]
  have hc0 : coboundaryZero ρ (e₀.symm ω) = 0 := by
    rw [← entanglementDiff_zero_comp_entanglementFormZeroEquiv hρ,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e₀.apply_symm_apply, hω]
  let i₀ : Fin n := ⟨0, hn⟩
  have hcomp := congrArg (fun η : EntanglementForm ρ 1 ↦ η.1 ⟨{i₀}, Finset.card_singleton i₀⟩) hc0
  simp only [coboundaryZero_coe, ZeroMemClass.coe_zero, Pi.zero_apply, smul_eq_zero] at hcomp
  exact hcomp.resolve_right (reducedSupportProj_ne_zero_of_isDensityMatrix hρ {i₀})
/-- Vanishing of degree-$0$ entanglement cohomology $\dim_{\mathbb{C}} H^0(\rho) = 0$ for
$n \ge 1$ and any density matrix $\rho$. -/
theorem finrank_entanglementCohomology_zero_of_isDensityMatrix (hn : 1 ≤ n) {ρ : FullOp α}
    (hρ : ρ.IsDensityMatrix) : Module.finrank ℂ (EntanglementCohomology ρ 0) = 0 := by
  have hbot : ClosedFormSubmodule ρ 0 = ⊥ :=
    closedFormSubmodule_zero_eq_bot_of_isDensityMatrix hn hρ
  have hsub : Subsingleton (ClosedFormSubmodule ρ 0) :=
    Submodule.subsingleton_iff_eq_bot.mpr hbot
  exact Module.finrank_zero_of_subsingleton
/-- In any $n$-partite entanglement complex ($n \ge 1$) of a density matrix $\rho$, the space of
exact entanglement $1$-forms is one-dimensional: $\dim_{\mathbb{C}}(\mathrm{im}(d^0)) = 1$
(Section 4 of `arXiv:2410.12529v1`). -/
theorem finrank_exactFormSubmodule_one (hn : 1 ≤ n) {ρ : FullOp α} (hρ : ρ.IsDensityMatrix) :
    Module.finrank ℂ (ExactFormSubmodule ρ 1) = 1 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (entanglementDiff ρ 0)
  have hdim0 : Module.finrank ℂ (EntanglementForm ρ 0) = 1 := by
    rw [(entanglementFormZeroEquiv hρ).symm.finrank_eq, Module.finrank_self]
  have hker0 : Module.finrank ℂ (LinearMap.ker (entanglementDiff ρ 0)) = 0 := by
    rw [← closedFormSubmodule_def, closedFormSubmodule_zero_eq_bot_of_isDensityMatrix hn hρ,
      finrank_bot]
  rw [hker0, add_zero, hdim0, ← exactFormSubmodule_succ] at hrank
  exact hrank
/-- Endpoint vanishing $\mathrm{Harm}^n(\ket{\psi}\bra{\psi}) = \bot$ for $n \ge 1$ and normalized
$\ket{\psi}$. -/
theorem harmonicFormSubmodule_self_eq_bot (hn : 1 ≤ n) {ψ : FullState α}
    (hψ : IsNormalizedState ψ) : HarmonicFormSubmodule ψ n = ⊥ := by
  by_cases hn1 : n = 1
  · subst hn1; let ρ := pureDensityMatrix ψ
    have hdim0 : Module.finrank ℂ (EntanglementForm ρ 0) = 1 := by
      rw [(entanglementFormZeroEquiv hψ.isDensityMatrix_pureDensityMatrix).symm.finrank_eq,
        Module.finrank_self]
    have hdim1 : Module.finrank ℂ (EntanglementForm ρ 1) = 1 := by
      rw [finrank_entanglementForm_eq_sub ψ (le_refl 1), hdim0]
    have hker0 : Module.finrank ℂ (LinearMap.ker (entanglementDiff ρ 0)) = 0 := by
      rw [← closedFormSubmodule_def, closedFormSubmodule_zero_eq_bot (le_refl 1) hψ, finrank_bot]
    have hran1 : Module.finrank ℂ (ExactFormSubmodule ρ 1) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (entanglementDiff ρ 0)
      rw [hker0, add_zero, hdim0, ← exactFormSubmodule_succ] at h; exact h
    have hex_top : ExactFormSubmodule ρ 1 = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hran1.trans hdim1.symm)
    have hsub : Subsingleton (EntanglementCohomology ρ 1) := by
      refine Submodule.Quotient.subsingleton_iff.mpr ?_
      rw [eq_top_iff]; rintro ⟨ω, _⟩ _; rw [Submodule.mem_comap, Submodule.coe_subtype, hex_top]
      exact Submodule.mem_top
    have hfin0 : Module.finrank ℂ (HarmonicFormSubmodule ψ 1) = 0 := by
      rw [finrank_harmonicFormSubmodule_eq_cohomology]; exact Module.finrank_zero_of_subsingleton
    exact Submodule.finrank_eq_zero.mp hfin0
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot]
    have hδω : entanglementCodiff ψ m ω = 0 := (mem_harmonicFormSubmodule_succ_iff.mp hω).2
    rw [entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar_succ hn2 ψ
      (Nat.lt_succ_self m) ω, smul_eq_zero] at hδω
    have hc_ne : ((codiffConst (m + 1) (m + 1) : ℂ) * ((-1 : ℂ) ^ ((m + 1) * (m + 2)))) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (codiffConst_pos hn2 (by omega)
        (le_refl _)))) (pow_ne_zero _ (by norm_num))
    have hstar0 : hodgeStar ψ (m + 1 - (m + 1) + 1)
        (entanglementDiff (pureDensityMatrix ψ) (m + 1 - (m + 1)) (hodgeStar ψ (m + 1) ω)) = 0 :=
      (LinearEquiv.map_eq_zero_iff _).mp (hδω.resolve_left hc_ne)
    have hd0 : entanglementDiff (pureDensityMatrix ψ) (m + 1 - (m + 1))
        (hodgeStar ψ (m + 1) ω) = 0 :=
      (hodgeStarSemilinearEquiv ψ (by omega : m + 1 - (m + 1) + 1 ≤ m + 1)).injective
        (by simpa using hstar0)
    have hd0' : entanglementDiff (pureDensityMatrix ψ) 0
        (entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_self (m + 1))
          (hodgeStar ψ (m + 1) ω)) = 0 := by
      rw [entanglementDiff_cast (pureDensityMatrix ψ) (Nat.sub_self (m + 1))
        (by omega : m + 1 - (m + 1) + 1 = 0 + 1), hd0, map_zero]
    have hmem0 : entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_self (m + 1))
        (hodgeStar ψ (m + 1) ω) ∈ ClosedFormSubmodule (pureDensityMatrix ψ) 0 := hd0'
    rw [closedFormSubmodule_zero_eq_bot hn hψ, Submodule.mem_bot] at hmem0
    have hs0 : hodgeStar ψ (m + 1) ω = 0 := (LinearEquiv.map_eq_zero_iff _).mp hmem0
    exact (hodgeStarSemilinearEquiv ψ (le_refl (m + 1))).injective (by simpa using hs0)
/-- Vanishing of top-degree entanglement cohomology $\dim_{\mathbb{C}} H^n(\ket{\psi}\bra{\psi}) =
0$ for $n \ge 1$ and normalized $\ket{\psi}$. -/
theorem finrank_entanglementCohomology_self (hn : 1 ≤ n) {ψ : FullState α}
    (hψ : IsNormalizedState ψ) :
    Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) n) = 0 := by
  rw [← finrank_harmonicFormSubmodule_eq_cohomology, harmonicFormSubmodule_self_eq_bot hn hψ,
    finrank_bot]
/-- **Stability of Harmonic Forms under the Hodge Star**: for any normalized pure state
$\ket{\psi}$, degree $k \le n$, and harmonic $k$-form $\omega \in
\mathrm{Harm}^k(\ket{\psi}\bra{\psi})$, its Hodge dual $\ast \omega$ belongs to
$\mathrm{Harm}^{n-k}(\ket{\psi}\bra{\psi})$. -/
theorem hodgeStar_mem_harmonicFormSubmodule {ψ : FullState α} (hψ : IsNormalizedState ψ)
    {k : ℕ} (hk : k ≤ n) {ω : EntanglementForm (pureDensityMatrix ψ) k}
    (hω : ω ∈ HarmonicFormSubmodule ψ k) :
    hodgeStar ψ k ω ∈ HarmonicFormSubmodule ψ (n - k) := by
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl : k = 0 := by omega
    change hodgeStar ψ 0 ω ∈ HarmonicFormSubmodule ψ 0
    rw [mem_harmonicFormSubmodule_zero_iff]
    exact (instSubsingletonEntanglementFormOfGt (pureDensityMatrix ψ) (by omega : 0 < 1)).elim _ 0
  · have hn1 : 1 ≤ n := by omega
    by_cases hk0 : k = 0
    · subst hk0; rw [harmonicFormSubmodule_zero_eq_bot hn1 hψ, Submodule.mem_bot] at hω
      rw [hω, hodgeStar_zero]; exact Submodule.zero_mem _
    · by_cases hkn : k = n
      · subst hkn; rw [harmonicFormSubmodule_self_eq_bot hn1 hψ, Submodule.mem_bot] at hω
        rw [hω, hodgeStar_zero]; exact Submodule.zero_mem _
      · have hn2 : 2 ≤ n := by omega
        have hk1 : 1 ≤ k := by omega
        have hnk1 : 1 ≤ n - k := by omega
        obtain ⟨hdω, hδω⟩ := (mem_harmonicFormSubmodule_of_pos_iff ψ hk1).mp hω
        rw [mem_harmonicFormSubmodule_of_pos_iff ψ hnk1]; refine ⟨?_, ?_⟩
        · rw [entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar hn2 ψ hk1 hk ω,
            smul_eq_zero] at hδω
          have hc_ne : ((codiffConst n k : ℂ) * ((-1 : ℂ) ^ (n * (k + 1)))) ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (codiffConst_pos hn2 hk1 hk)))
              (pow_ne_zero _ (by norm_num))
          have hstar0 : hodgeStar ψ (n - k + 1)
              (entanglementDiff (pureDensityMatrix ψ) (n - k) (hodgeStar ψ k ω)) = 0 :=
            (LinearEquiv.map_eq_zero_iff _).mp (hδω.resolve_left hc_ne)
          exact (hodgeStarSemilinearEquiv ψ (by omega : n - k + 1 ≤ n)).injective
            (by simpa using hstar0)
        · rw [entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar hn2 ψ hnk1
            (Nat.sub_le n k) (hodgeStar ψ k ω)]
          have hss : hodgeStar ψ (n - k) (hodgeStar ψ k ω) =
              ((-1 : ℂ) ^ (k * (n - k))) •
                entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_sub_self hk).symm ω := by
            apply (entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_sub_self hk)).injective
            rw [hodgeStar_hodgeStar ψ hk ω, map_smul, entanglementFormCast_trans,
              entanglementFormCast_rfl]
          have hd_ss : entanglementDiff (pureDensityMatrix ψ) (n - (n - k))
              (hodgeStar ψ (n - k) (hodgeStar ψ k ω)) = 0 := by
            rw [hss, map_smul, entanglementDiff_cast (pureDensityMatrix ψ)
              (Nat.sub_sub_self hk).symm (by omega : k + 1 = n - (n - k) + 1) ω, hdω, map_zero,
              smul_zero]
          rw [hd_ss, hodgeStar_zero, map_zero, smul_zero]
/-- **Hodge Duality Isomorphism ($\mathrm{Harm}^k(\rho) \simeq_{\text{conj}}
\mathrm{Harm}^{n-k}(\rho)$)**: the Hodge star restricts to a conjugate-linear isomorphism between
harmonic $k$-forms and harmonic $(n - k)$-forms for any normalized pure state $\ket{\psi}$. -/
def harmonicFormHodgeStarEquiv {ψ : FullState α} (hψ : IsNormalizedState ψ) {k : ℕ}
    (hk : k ≤ n) :
    HarmonicFormSubmodule ψ k ≃ₛₗ[starRingEnd ℂ] HarmonicFormSubmodule ψ (n - k) where
  toFun ω := ⟨hodgeStar ψ k ω.1, hodgeStar_mem_harmonicFormSubmodule hψ hk ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (hodgeStar_add ψ k ω₁.1 ω₂.1)
  map_smul' c ω := Subtype.ext (hodgeStar_smul ψ k c ω.1)
  invFun η := ⟨(hodgeStarSemilinearEquiv ψ hk).symm η.1, by
    rw [hodgeStarSemilinearEquiv_symm_apply]
    exact Submodule.smul_mem _ _ (entanglementFormCast_mem_harmonicFormSubmodule ψ
      (Nat.sub_sub_self hk) (hodgeStar_mem_harmonicFormSubmodule hψ (Nat.sub_le n k) η.2))⟩
  left_inv ω := Subtype.ext (by
    change (hodgeStarSemilinearEquiv ψ hk).symm (hodgeStar ψ k ω.1) = ω.1
    rw [← hodgeStarSemilinearEquiv_apply ψ hk, LinearEquiv.symm_apply_apply])
  right_inv η := Subtype.ext (by
    change hodgeStar ψ k ((hodgeStarSemilinearEquiv ψ hk).symm η.1) = η.1
    rw [← hodgeStarSemilinearEquiv_apply ψ hk, LinearEquiv.apply_symm_apply])
@[simp, grind =] theorem harmonicFormHodgeStarEquiv_apply_coe {ψ : FullState α}
    (hψ : IsNormalizedState ψ) {k : ℕ} (hk : k ≤ n) (ω : HarmonicFormSubmodule ψ k) :
    (harmonicFormHodgeStarEquiv hψ hk ω).1 = hodgeStar ψ k ω.1 := by rfl
/-- Equality of harmonic dimensions $\dim_{\mathbb{C}} \mathrm{Harm}^k(\ket{\psi}\bra{\psi}) =
\dim_{\mathbb{C}} \mathrm{Harm}^{n-k}(\ket{\psi}\bra{\psi})$ for any normalized pure state
$\ket{\psi}$ and $k \le n$. -/
theorem finrank_harmonicFormSubmodule_eq_sub {ψ : FullState α} (hψ : IsNormalizedState ψ)
    {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (HarmonicFormSubmodule ψ k) =
      Module.finrank ℂ (HarmonicFormSubmodule ψ (n - k)) := by
  have hrank := lift_rank_eq_of_equiv_equiv (starRingEnd ℂ)
    (harmonicFormHodgeStarEquiv hψ hk).toAddEquiv
    ⟨fun r s h ↦ by simpa using congrArg (starRingEnd ℂ) h,
     fun r ↦ ⟨starRingEnd ℂ r, by simp⟩⟩
    (map_smulₛₗ (harmonicFormHodgeStarEquiv hψ hk))
  simpa [Module.finrank] using congrArg Cardinal.toNat hrank
/-- Existence of a $\mathbb{C}$-linear isomorphism $\mathrm{Harm}^k(\ket{\psi}\bra{\psi})
\simeq_{\mathbb{C}} \mathrm{Harm}^{n-k}(\ket{\psi}\bra{\psi})$ for normalized $\ket{\psi}$ and
$k \le n$. -/
theorem nonempty_harmonicFormLinearEquiv_sub {ψ : FullState α} (hψ : IsNormalizedState ψ)
    {k : ℕ} (hk : k ≤ n) :
    Nonempty (HarmonicFormSubmodule ψ k ≃ₗ[ℂ] HarmonicFormSubmodule ψ (n - k)) := by
  have : Module.Free ℂ (HarmonicFormSubmodule ψ k) :=
    Module.Free.of_divisionRing ℂ (HarmonicFormSubmodule ψ k)
  have : Module.Free ℂ (HarmonicFormSubmodule ψ (n - k)) :=
    Module.Free.of_divisionRing ℂ (HarmonicFormSubmodule ψ (n - k))
  exact ⟨LinearEquiv.ofFinrankEq _ _ (finrank_harmonicFormSubmodule_eq_sub hψ hk)⟩
/-- **Symmetry of Entanglement Cohomology Dimensions**: for any normalized pure state $\ket{\psi}$
and degree $k \le n$, $\dim_{\mathbb{C}} H^k(\ket{\psi}\bra{\psi}) =
\dim_{\mathbb{C}} H^{n-k}(\ket{\psi}\bra{\psi})$. -/
theorem finrank_entanglementCohomology_eq_sub {ψ : FullState α} (hψ : IsNormalizedState ψ)
    {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) k) =
      Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix ψ) (n - k)) := by
  rw [← finrank_harmonicFormSubmodule_eq_cohomology ψ k,
    ← finrank_harmonicFormSubmodule_eq_cohomology ψ (n - k),
    finrank_harmonicFormSubmodule_eq_sub hψ hk]
/-- Existence of a $\mathbb{C}$-linear isomorphism $H^k(\ket{\psi}\bra{\psi}) \simeq_{\mathbb{C}}
H^{n-k}(\ket{\psi}\bra{\psi})$ for any normalized pure state $\ket{\psi}$ and $k \le n$. -/
theorem nonempty_entanglementCohomologyLinearEquiv_sub {ψ : FullState α}
    (hψ : IsNormalizedState ψ) {k : ℕ} (hk : k ≤ n) :
    Nonempty (EntanglementCohomology (pureDensityMatrix ψ) k ≃ₗ[ℂ]
      EntanglementCohomology (pureDensityMatrix ψ) (n - k)) := by
  obtain ⟨e⟩ := nonempty_harmonicFormLinearEquiv_sub hψ hk
  exact ⟨(harmonicFormEquivEntanglementCohomology ψ k).symm.trans
    (e.trans (harmonicFormEquivEntanglementCohomology ψ (n - k)))⟩
/-- **Palindromic Symmetry of `poincarePolynomial` (by Cohomology Degree)**: for any normalized
pure state $\ket{\psi}$ and interior degree $1 \le k \le n - 1$, the degree-$(k - 1)$ and
degree-$(n - k - 1)$ coefficients of $P_{n-2}(x)$ coincide. -/
theorem coeff_poincarePolynomial_sub_one_symm {ψ : FullState α} (hψ : IsNormalizedState ψ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (poincarePolynomial (pureDensityMatrix ψ)).coeff (k - 1) =
      (poincarePolynomial (pureDensityMatrix ψ)).coeff (n - k - 1) := by
  rw [coeff_poincarePolynomial_sub_one _ hk1 hkn,
    coeff_poincarePolynomial_sub_one _ (by omega) (by omega),
    finrank_entanglementCohomology_eq_sub hψ (by omega)]
/-- **Palindromic Symmetry of `poincarePolynomial` (by Monomial Exponent)**: for any normalized
$n$-partite pure state $\ket{\psi}$ with $2 \le n$ and exponent $j \le n - 2$, the coefficients of
$x^j$ and $x^{n - 2 - j}$ in $P_{n-2}(x)$ agree. -/
theorem coeff_poincarePolynomial_symm {ψ : FullState α} (hψ : IsNormalizedState ψ)
    (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n - 2) :
    (poincarePolynomial (pureDensityMatrix ψ)).coeff j =
      (poincarePolynomial (pureDensityMatrix ψ)).coeff (n - 2 - j) := by
  have hj' : n - 2 - j = n - (j + 1) - 1 := by omega
  simpa [hj'] using coeff_poincarePolynomial_sub_one_symm hψ (k := j + 1) (by omega) (by omega)
end HodgeDualityAndSymmetry

end Papers.arxiv_2410_12529

