module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration
public import TauCeti.RepresentationTheory.SymmetricAlgebra.RegularRepresentation

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RepresentationTheory.SymmetricAlgebra.Reynolds
import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd

/-!
# Weyl-Orbit Evaluation and Shifted Coinvariant Ideals

This module formalizes the Weyl-orbit evaluation morphism on subgroup-invariant polynomials, its
surjectivity via `Wk`-summed Lagrange interpolation, the codimension of the positive and shifted
coinvariant ideals, the kernel identification, and the associated-graded ideal equality `gr(I_ρ) =
I_+` in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2411_11663.orbitEval`, `Papers.arxiv_2411_11663.shiftedWeylIdeal`,
  `Papers.arxiv_2411_11663.positiveWeylIdeal`, `Papers.arxiv_2411_11663.orbitLagrangeBasis`,
  `Papers.arxiv_2411_11663.invariantsFiltration`,
  `Papers.arxiv_2411_11663.invariantsFiltrationPrevious`.
- `Papers.arxiv_2411_11663.orbitEval_surjective`,
  `Papers.arxiv_2411_11663.positiveWeylIdeal_eq_under_hilbertIdeal`,
  `Papers.arxiv_2411_11663.finrank_quotient_positiveWeylIdeal`,
  `Papers.arxiv_2411_11663.finrank_quotient_shiftedWeylIdeal`,
  `Papers.arxiv_2411_11663.ker_orbitEval_eq_shiftedWeylIdeal`,
  `Papers.arxiv_2411_11663.orbitEvalQuotientAlgEquiv`,
  `Papers.arxiv_2411_11663.basisQuotientShiftedWeylIdealOfHomogeneous`,
  `Papers.arxiv_2411_11663.mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal`.
- `Papers.arxiv_2411_11663.finrank_quotient_positiveWeylIdeal_dual`,
  `Papers.arxiv_2411_11663.finrank_quotient_shiftedWeylIdeal_dual`,
  `Papers.arxiv_2411_11663.ker_orbitEval_dual_eq_shiftedWeylIdeal`,
  `Papers.arxiv_2411_11663.orbitEvalQuotientAlgEquiv_dual`.

## Source correspondence

- `main.tex`:
  - Introduction (`\eqref{thmCB}`, polynomial half of `\label{thm:structure}`):
    `positiveWeylIdeal`, `shiftedWeylIdeal`, `orbitEvalQuotientAlgEquiv_dual`.
  - Section 2 (`\eqref{evrho}`):
    `orbitEval`, `orbitEval_surjective`, `finrank_quotient_shiftedWeylIdeal`,
    `ker_orbitEval_eq_shiftedWeylIdeal`, `orbitEvalQuotientAlgEquiv`,
    `mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal`.

## Formalization Notes

- In the proof of Lemma 2.2 (`main.tex`, line 725,
  `arXiv:2411.11663v1`), defining $P_\sigma = \frac{1}{|W_\mathfrak{k}|}
  \sum_{w \in W_\mathfrak{k}} w Q_\sigma$ from $Q_\sigma$ satisfying $Q_\sigma(\sigma\rho) = 1$
  and $Q_\sigma(w\tau\rho) = 0$ for $(w, \tau) \ne (\mathrm{id}, \sigma)$ gives
  $P_\sigma(\sigma\rho) = \frac{1}{|W_\mathfrak{k}|}$ rather than $1$; omitting the
  $\frac{1}{|W_\mathfrak{k}|}$ prefactor gives the exact Kronecker delta interpolator
  (`orbitLagrangeBasis`), while surjectivity of $\mathrm{ev}_\rho$ itself holds unchanged
  (`orbitEval_surjective`).
-/

public section

namespace Papers.arxiv_2411_11663

open scoped DirectSum MonoidAlgebra

/-! ### Part A: General Finite-Group / Weyl-Orbit Evaluation -/

section OrbitEvalBasic

variable {K Wg V : Type*} [CommRing K] [Group Wg] [AddCommGroup V] [Module K V]

/-- Equivariance of `SymmetricAlgebra.lift` with respect to the contragredient action `ρW.dual`
and the induced symmetric-algebra action `ρW.symmetricAlgebra`. -/
theorem lift_dual_symmetricAlgebra (ρW : Representation K Wg V) (g w : Wg)
    (ρ : Module.Dual K V) (p : SymmetricAlgebra K V) :
    SymmetricAlgebra.lift (ρW.dual g ρ) (ρW.symmetricAlgebra w p) =
      SymmetricAlgebra.lift (ρW.dual (w⁻¹ * g) ρ) p := by
  rw [Representation.symmetricAlgebra_apply]
  have hcomp : (SymmetricAlgebra.lift (ρW.dual g ρ)).comp (SymmetricAlgebra.map K (ρW w)) =
      SymmetricAlgebra.lift (ρW.dual (w⁻¹ * g) ρ) :=
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun v ↦ by
      change SymmetricAlgebra.lift (ρW.dual g ρ)
          (SymmetricAlgebra.map K (ρW w) (SymmetricAlgebra.ι K V v)) =
        SymmetricAlgebra.lift (ρW.dual (w⁻¹ * g) ρ) (SymmetricAlgebra.ι K V v)
      rw [SymmetricAlgebra.map_apply_ι, SymmetricAlgebra.lift_ι_apply,
        SymmetricAlgebra.lift_ι_apply]
      simp [Representation.dual_apply, Module.Dual.transpose_apply, mul_inv_rev,
        Module.End.mul_eq_comp]
  exact DFunLike.congr_fun hcomp p

/-- Evaluating `SymmetricAlgebra.lift` at the zero functional coincides with the augmentation
`SymmetricAlgebra.algebraMapInv`. -/
theorem lift_zero_eq_algebraMapInv :
    SymmetricAlgebra.lift (0 : Module.Dual K V) = SymmetricAlgebra.algebraMapInv :=
  SymmetricAlgebra.algHom_ext <| LinearMap.ext fun v ↦ by
    change SymmetricAlgebra.lift (0 : Module.Dual K V) (SymmetricAlgebra.ι K V v) =
      SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι K V v)
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply, SymmetricAlgebra.algebraMapInv_ι]

/-- Every `Wg`-invariant element of `SymmetricAlgebra K V` is invariant under any subgroup
`Wk ≤ Wg`. -/
theorem symmetricAlgebraInvariants_le_comp_subtype (ρW : Representation K Wg V)
    (Wk : Subgroup Wg) :
    ρW.symmetricAlgebraInvariants ≤
      Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) := fun p hp ↦ by
  rw [Representation.mem_symmetricAlgebraInvariants] at hp ⊢
  intro w; rw [Representation.symmetricAlgebra_comp_apply]; exact hp w.1

/-- Membership in `Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)` unfolds to
invariance under all `w : Wk` via `ρW.symmetricAlgebra w.1`. -/
theorem mem_comp_subtype_symmetricAlgebraInvariants_iff (ρW : Representation K Wg V)
    (Wk : Subgroup Wg) (p : SymmetricAlgebra K V) :
    p ∈ Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ↔
      ∀ w : Wk, ρW.symmetricAlgebra w.1 p = p := by
  simp only [Representation.mem_symmetricAlgebraInvariants,
    Representation.symmetricAlgebra_comp_apply, Subgroup.coe_subtype]

/-- The Weyl-orbit evaluation algebra homomorphism `S(V)^{Wk} →ₐ[K] (W1 → K)` evaluating a
`Wk`-invariant element at every orbit point `σ • ρ` for `σ ∈ W1`. -/
noncomputable def orbitEval (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg)
    (ρ : Module.Dual K V) :
    Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) →ₐ[K] (W1 → K) :=
  AlgHom.pi fun σ : W1 ↦ (SymmetricAlgebra.lift (ρW.dual σ.1 ρ)).comp
    (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)).val

/-- Pointwise evaluation formula for `orbitEval`. -/
@[simp, grind =]
theorem orbitEval_apply (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg)
    (ρ : Module.Dual K V)
    (p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) (σ : W1) :
    orbitEval ρW Wk W1 ρ p σ = SymmetricAlgebra.lift (ρW.dual σ.1 ρ) p.1 := (rfl)

/-- The shifted Weyl ideal `I_ρ` inside `S(V)^{Wk}`, generated by all `Wg`-invariant elements of
`SymmetricAlgebra K V` vanishing at `ρ`. -/
noncomputable def shiftedWeylIdeal (ρW : Representation K Wg V) (Wk : Subgroup Wg)
    (ρ : Module.Dual K V) :
    Ideal (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) :=
  Ideal.span {p | p.1 ∈ ρW.symmetricAlgebraInvariants ∧ SymmetricAlgebra.lift ρ p.1 = 0}

/-- Unfolds `shiftedWeylIdeal`. -/
theorem shiftedWeylIdeal_def (ρW : Representation K Wg V) (Wk : Subgroup Wg) (ρ : Module.Dual K V) :
    shiftedWeylIdeal ρW Wk ρ =
      Ideal.span {p | p.1 ∈ ρW.symmetricAlgebraInvariants ∧ SymmetricAlgebra.lift ρ p.1 = 0} :=
  (rfl)

/-- Any `Wg`-invariant element vanishing at `ρ` belongs to `shiftedWeylIdeal ρW Wk ρ`. -/
theorem mem_shiftedWeylIdeal_of_mem {ρW : Representation K Wg V} {Wk : Subgroup Wg}
    {ρ : Module.Dual K V} {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)}
    (hp : p.1 ∈ ρW.symmetricAlgebraInvariants) (h0 : SymmetricAlgebra.lift ρ p.1 = 0) :
    p ∈ shiftedWeylIdeal ρW Wk ρ := Ideal.subset_span ⟨hp, h0⟩

/-- The positive-degree Weyl ideal `I_+` inside `S(V)^{Wk}`, generated by all `Wg`-invariant
elements of `SymmetricAlgebra K V` vanishing at `0` (without constant term). -/
noncomputable def positiveWeylIdeal (ρW : Representation K Wg V) (Wk : Subgroup Wg) :
    Ideal (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) :=
  Ideal.span {p | p.1 ∈ ρW.symmetricAlgebraInvariants ∧
    SymmetricAlgebra.lift (0 : Module.Dual K V) p.1 = 0}

/-- Unfolds `positiveWeylIdeal`. -/
theorem positiveWeylIdeal_def (ρW : Representation K Wg V) (Wk : Subgroup Wg) :
    positiveWeylIdeal ρW Wk = Ideal.span {p | p.1 ∈ ρW.symmetricAlgebraInvariants ∧
      SymmetricAlgebra.lift (0 : Module.Dual K V) p.1 = 0} := (rfl)

/-- `positiveWeylIdeal ρW Wk` agrees with `shiftedWeylIdeal ρW Wk 0`. -/
theorem positiveWeylIdeal_eq_shiftedWeylIdeal_zero (ρW : Representation K Wg V) (Wk : Subgroup Wg) :
    positiveWeylIdeal ρW Wk = shiftedWeylIdeal ρW Wk 0 := (rfl)

/-- Any `Wg`-invariant element vanishing at `0` belongs to `positiveWeylIdeal ρW Wk`. -/
theorem mem_positiveWeylIdeal_of_mem {ρW : Representation K Wg V} {Wk : Subgroup Wg}
    {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)}
    (hp : p.1 ∈ ρW.symmetricAlgebraInvariants)
    (h0 : SymmetricAlgebra.lift (0 : Module.Dual K V) p.1 = 0) :
    p ∈ positiveWeylIdeal ρW Wk := Ideal.subset_span ⟨hp, h0⟩

/-- A `Wg`-invariant element takes the same value at every `Wg`-translate `g • ρ` as at `ρ`. -/
theorem lift_dual_eq_of_mem_symmetricAlgebraInvariants {ρW : Representation K Wg V}
    {p : SymmetricAlgebra K V} (hp : p ∈ ρW.symmetricAlgebraInvariants)
    (g : Wg) (ρ : Module.Dual K V) :
    SymmetricAlgebra.lift (ρW.dual g ρ) p = SymmetricAlgebra.lift ρ p := by
  conv_lhs => rw [← (ρW.mem_symmetricAlgebraInvariants p).mp hp g]
  rw [lift_dual_symmetricAlgebra, inv_mul_cancel, map_one, one_apply_eq_self]

/-- Every element of `shiftedWeylIdeal ρW Wk ρ` lies in the kernel of `orbitEval ρW Wk W1 ρ`. -/
theorem shiftedWeylIdeal_le_ker_orbitEval (ρW : Representation K Wg V) (Wk : Subgroup Wg)
    (W1 : Finset Wg) (ρ : Module.Dual K V) :
    shiftedWeylIdeal ρW Wk ρ ≤ RingHom.ker (orbitEval ρW Wk W1 ρ).toRingHom := by
  rw [shiftedWeylIdeal_def, Ideal.span_le]; rintro p ⟨hp, h0⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]; ext σ
  exact (orbitEval_apply ρW Wk W1 ρ p σ).trans
    ((lift_dual_eq_of_mem_symmetricAlgebraInvariants hp σ.1 ρ).trans h0)

/-- The degree-`≤ d` filtration submodule on `S(V)^{Wk}`, induced by the word filtration of
`SymmetricAlgebra K V`. -/
noncomputable def invariantsFiltration (ρW : Representation K Wg V) (Wk : Subgroup Wg) (d : ℕ) :
    Submodule K (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) :=
  (TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι K V) d).comap
    (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)).val.toLinearMap

/-- Membership in `invariantsFiltration ρW Wk d` unfolds to `SymmetricAlgebra` word filtration. -/
@[simp, grind =] theorem mem_invariantsFiltration_iff {ρW : Representation K Wg V}
    {Wk : Subgroup Wg} {d : ℕ}
    {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)} :
    p ∈ invariantsFiltration ρW Wk d ↔
      p.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι K V) d := Iff.rfl

/-- The strictly-lower-degree `< d` filtration submodule on `S(V)^{Wk}`, induced by
`wordFiltrationPrevious` on `SymmetricAlgebra K V`. -/
noncomputable def invariantsFiltrationPrevious (ρW : Representation K Wg V) (Wk : Subgroup Wg)
    (d : ℕ) : Submodule K (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) :=
  (TauCeti.Algebra.wordFiltrationPrevious (SymmetricAlgebra.ι K V) d).comap
    (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)).val.toLinearMap

/-- Membership in `invariantsFiltrationPrevious ρW Wk d` unfolds to `wordFiltrationPrevious`. -/
@[simp, grind =] theorem mem_invariantsFiltrationPrevious_iff {ρW : Representation K Wg V}
    {Wk : Subgroup Wg} {d : ℕ}
    {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)} :
    p ∈ invariantsFiltrationPrevious ρW Wk d ↔
      p.1 ∈ TauCeti.Algebra.wordFiltrationPrevious (SymmetricAlgebra.ι K V) d := Iff.rfl

/-- Every `Wk`-invariant element lies in `invariantsFiltration ρW Wk d` for some `d : ℕ`. -/
theorem exists_mem_invariantsFiltration (ρW : Representation K Wg V) (Wk : Subgroup Wg)
    (p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) :
    ∃ d : ℕ, p ∈ invariantsFiltration ρW Wk d := by
  classical
  let supp := (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule K V) p.1).support
  refine ⟨supp.sup id, ?_⟩
  rw [mem_invariantsFiltration_iff,
    ← DirectSum.sum_support_decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule K V) p.1]
  exact Submodule.sum_mem _ fun n hn ↦ TauCeti.Algebra.wordFiltration_mono _
    (Finset.le_sup (f := id) hn)
    (TauCeti.Algebra.range_pow_le_wordFiltration _ n (SetLike.coe_mem _))

end OrbitEvalBasic

/-! ### Surjectivity of `orbitEval` via `Wk`-Summed Lagrange Interpolation -/

section OrbitEvalSurjective

variable {K Wg V : Type*} [Field K] [Group Wg] [AddCommGroup V] [Module K V] [Finite Wg]

private noncomputable def rawOrbitInterpolator [DecidableEq Wg] (ρW : Representation K Wg V)
    (ρ : Module.Dual K V) (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ))
    (σ : Wg) : SymmetricAlgebra K V :=
  let _ := Fintype.ofFinite Wg
  ∏ g ∈ Finset.univ.erase σ, if hne : g = σ then 1 else
    let hex : ∃ v : V, ρW.dual σ ρ v ≠ ρW.dual g ρ v := by
      by_contra! hall; exact hne (hReg (LinearMap.ext fun v ↦ (hall v).symm))
    let v := hex.choose
    (ρW.dual σ ρ v - ρW.dual g ρ v)⁻¹ • (SymmetricAlgebra.ι K V v - algebraMap K _ (ρW.dual g ρ v))

private theorem lift_rawOrbitInterpolator [DecidableEq Wg] (ρW : Representation K Wg V)
    (ρ : Module.Dual K V) (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) (σ g : Wg) :
    SymmetricAlgebra.lift (ρW.dual g ρ) (rawOrbitInterpolator ρW ρ hReg σ) =
      if g = σ then 1 else 0 := by
  let _ := Fintype.ofFinite Wg
  rw [rawOrbitInterpolator, map_prod]; split_ifs with hgs
  · subst hgs; refine Finset.prod_eq_one fun x hx ↦ ?_
    have hne := Finset.ne_of_mem_erase hx; rw [dite_eq_right hne]
    set hex : ∃ v : V, ρW.dual g ρ v ≠ ρW.dual x ρ v := by
      by_contra! hall; exact hne (hReg (LinearMap.ext fun v ↦ (hall v).symm))
    simp only [map_smul, map_sub, SymmetricAlgebra.lift_ι_apply, AlgHom.commutes,
      Algebra.algebraMap_self_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hex.choose_spec)
  · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hgs, Finset.mem_univ g⟩) ?_
    rw [dite_eq_right hgs]; simp

/-- Unnormalized `Wk`-summed Lagrange interpolator `P_σ = ∑_{w : Wk} w • Q_σ` inside
`S(V)^{Wk}`, evaluating to `1` at `σ • ρ` and `0` at `τ • ρ` for `τ ≠ σ` in `W1`. -/
noncomputable def orbitLagrangeBasis (ρW : Representation K Wg V) (Wk : Subgroup Wg)
    (W1 : Finset Wg) (ρ : Module.Dual K V)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) (σ : W1) :
    Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) := by
  classical
  let _ := Fintype.ofFinite Wk
  refine ⟨∑ w : Wk, ρW.symmetricAlgebra w.1 (rawOrbitInterpolator ρW ρ hReg σ.1), ?_⟩
  rw [mem_comp_subtype_symmetricAlgebraInvariants_iff]; intro u; rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w ↦ ?_
  change ρW.symmetricAlgebra u.1 (ρW.symmetricAlgebra w.1 _) = ρW.symmetricAlgebra (u.1 * w.1) _
  rw [map_mul, mul_apply_eq_comp]

/-- Under unique coset factorization `Wk × W1 → Wg`, `orbitLagrangeBasis` evaluates under
`orbitEval` to the Kronecker delta on `W1`. -/
theorem orbitEval_orbitLagrangeBasis (ρW : Representation K Wg V) (Wk : Subgroup Wg)
    (W1 : Finset Wg) (ρ : Module.Dual K V) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) [DecidableEq W1] (σ τ : W1) :
    orbitEval ρW Wk W1 ρ (orbitLagrangeBasis ρW Wk W1 ρ hReg σ) τ = if τ = σ then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite Wk
  rw [orbitEval_apply, orbitLagrangeBasis]; dsimp only; rw [map_sum]
  have hterm (w : Wk) :
      SymmetricAlgebra.lift (ρW.dual τ.1 ρ)
        (ρW.symmetricAlgebra w.1 (rawOrbitInterpolator ρW ρ hReg σ.1)) =
      if w = 1 ∧ τ = σ then 1 else 0 := by
    rw [lift_dual_symmetricAlgebra, lift_rawOrbitInterpolator]
    have hiff : w.1⁻¹ * τ.1 = σ.1 ↔ w = 1 ∧ τ = σ := by
      refine ⟨fun heq ↦ ?_, fun ⟨hw, hτ⟩ ↦ by subst hw hτ; simp⟩
      have hmul : w.1 * σ.1 = τ.1 := by rw [← heq, mul_inv_cancel_left]
      obtain ⟨_, -, huniq⟩ := hTrans τ.1
      have hpair : ((w, σ) : Wk × W1) = (1, τ) :=
        (huniq (w, σ) hmul).trans (huniq (1, τ) (one_mul τ.1)).symm
      exact ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2.symm⟩
    by_cases h : w = 1 ∧ τ = σ
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  simp_rw [hterm]; split_ifs with hτ
  · subst hτ; rw [Finset.sum_eq_single (1 : Wk)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h1; exact False.elim (h1 (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun w _ ↦ by simp [hτ]

/-- Scaling `orbitLagrangeBasis` by `(Nat.card Wk : K)⁻¹` evaluates at `σ` to
`(Nat.card Wk : K)⁻¹`, recording why the unnormalized `Wk`-sum gives `1` on the nose. -/
theorem orbitEval_inv_card_smul_orbitLagrangeBasis_self (ρW : Representation K Wg V)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) (σ : W1) :
    orbitEval ρW Wk W1 ρ ((Nat.card Wk : K)⁻¹ • orbitLagrangeBasis ρW Wk W1 ρ hReg σ) σ =
      (Nat.card Wk : K)⁻¹ := by
  classical
  rw [map_smul, Pi.smul_apply, orbitEval_orbitLagrangeBasis ρW Wk W1 ρ hTrans hReg σ σ,
    ite_eq_left rfl, smul_eq_mul, mul_one]

/-- Surjectivity of the Weyl-orbit evaluation map `orbitEval` when `W1` is a right coset
transversal for `Wk` in `Wg` and `ρ` has trivial `Wg`-stabilizer. -/
theorem orbitEval_surjective (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg)
    (ρ : Module.Dual K V) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) :
    Function.Surjective (orbitEval ρW Wk W1 ρ) := by
  classical
  intro a; refine ⟨∑ σ : W1, a σ • orbitLagrangeBasis ρW Wk W1 ρ hReg σ, ?_⟩
  ext τ; rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, orbitEval_orbitLagrangeBasis ρW Wk W1 ρ hTrans hReg,
    smul_eq_mul]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro σ _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

end OrbitEvalSurjective

/-! ### Codimension of `I_+` and `I_ρ`, Kernel of `orbitEval`, and Associated Graded Ideal -/

section OrbitEvalKernelAndCodim

open TauCeti.SymmetricAlgebra

variable {K Wg V : Type*} [Field K] [CharZero K] [Group Wg] [Finite Wg]
  [AddCommGroup V] [Module K V]

/-- Over a field of characteristic zero, `positiveWeylIdeal ρW Wk` is the contraction to
`S(V)^{Wk}` of the `Wg`-Hilbert ideal `ρW.symmetricAlgebraHilbertIdeal`. -/
theorem positiveWeylIdeal_eq_under_hilbertIdeal (ρW : Representation K Wg V) (Wk : Subgroup Wg) :
    positiveWeylIdeal ρW Wk =
      ρW.symmetricAlgebraHilbertIdeal.under
        (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) := by
  classical
  have : Fintype Wk := Fintype.ofFinite Wk
  have : Invertible (Fintype.card Wk : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine le_antisymm ?_ fun p hp ↦ ?_
  · rw [positiveWeylIdeal_def, Ideal.span_le]
    rintro p ⟨hp, h0⟩; rw [SetLike.mem_coe, Ideal.mem_under]
    refine ρW.mem_symmetricAlgebraHilbertIdeal_of_mem hp ?_
    rwa [mem_irrelevant_iff_algebraMapInv_eq_zero, ← lift_zero_eq_algebraMapInv]
  · rw [Ideal.mem_under, Subalgebra.algebraMap_apply, ρW.symmetricAlgebraHilbertIdeal_eq_span] at hp
    obtain ⟨N, f, g, hfg⟩ := Submodule.mem_span_set'.mp hp
    set Rk := Representation.symmetricAlgebraReynolds (ρW.comp Wk.subtype)
    rw [← Representation.symmetricAlgebraReynolds_coe (ρW.comp Wk.subtype) p, ← hfg, map_sum]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    obtain ⟨hgA, m, hm, hgm⟩ := (g j).2
    let gj' : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) :=
      ⟨(g j).1, symmetricAlgebraInvariants_le_comp_subtype ρW Wk hgA⟩
    have hmul : f j • (g j).1 = (gj' : SymmetricAlgebra K V) * f j := by rw [smul_eq_mul, mul_comm]
    rw [hmul, Representation.symmetricAlgebraReynolds_coe_mul]
    refine Ideal.mul_mem_right _ _ (mem_positiveWeylIdeal_of_mem hgA ?_)
    rw [lift_zero_eq_algebraMapInv, ← mem_irrelevant_iff_algebraMapInv_eq_zero]
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ hm hgm

/-- Every homogeneous element of `positiveWeylIdeal ρW Wk` of degree `d` agrees modulo
`invariantsFiltrationPrevious ρW Wk d` with an element of `shiftedWeylIdeal ρW Wk ρ` in
`invariantsFiltration ρW Wk d`. -/
theorem exists_mem_shiftedWeylIdeal_sub_mem_previous_of_mem_positiveWeylIdeal
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (ρ : Module.Dual K V) {d : ℕ}
    {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)}
    (hpd : p.1 ∈ homogeneousSubmodule K V d) (hp : p ∈ positiveWeylIdeal ρW Wk) :
    ∃ q ∈ shiftedWeylIdeal ρW Wk ρ,
      q ∈ invariantsFiltration ρW Wk d ∧ p - q ∈ invariantsFiltrationPrevious ρW Wk d := by
  classical
  have : Fintype Wk := Fintype.ofFinite Wk
  have : Invertible (Fintype.card Wk : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [positiveWeylIdeal_eq_under_hilbertIdeal, Ideal.mem_under, Subalgebra.algebraMap_apply] at hp
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hirr := ρW.symmetricAlgebraHilbertIdeal_le_irrelevant hp
    rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff,
      GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hpd] at hirr
    have hp0 : p = 0 := Subtype.ext hirr
    subst hp0
    exact ⟨0, Ideal.zero_mem _, Submodule.zero_mem _, by simp⟩
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    rw [ρW.symmetricAlgebraHilbertIdeal_eq_span] at hp
    obtain ⟨N, f, g, hfg⟩ := Submodule.mem_span_set'.mp hp
    set Rk := Representation.symmetricAlgebraReynolds (ρW.comp Wk.subtype)
    set π := DirectSum.decompose (homogeneousSubmodule K V)
    have hp_sum : p = ∑ j : Fin N,
        Rk (GradedRing.proj (homogeneousSubmodule K V) (d' + 1) (f j • (g j).1)) := by
      conv_lhs => rw [← Representation.symmetricAlgebraReynolds_coe (ρW.comp Wk.subtype) p,
        ← DirectSum.decompose_of_mem_same _ hpd]
      rw [← hfg, ← GradedRing.proj_apply, map_sum, map_sum]
    have hterm (j : Fin N) : ∃ qj ∈ shiftedWeylIdeal ρW Wk ρ,
        qj ∈ invariantsFiltration ρW Wk (d' + 1) ∧
          Rk (GradedRing.proj (homogeneousSubmodule K V) (d' + 1) (f j • (g j).1)) - qj ∈
            invariantsFiltrationPrevious ρW Wk (d' + 1) := by
      obtain ⟨hgA, m, hm, hgm⟩ := (g j).2
      rw [smul_eq_mul, GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_right_mem _ _ hgm]
      split_ifs with hmd
      · let gj' : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) :=
          ⟨(g j).1, symmetricAlgebraInvariants_le_comp_subtype ρW Wk hgA⟩
        let hj : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) :=
          Rk (π (f j) (d' + 1 - m))
        have hhj_hom : hj.1 ∈ homogeneousSubmodule K V (d' + 1 - m) :=
          Representation.coe_symmetricAlgebraReynolds_mem_homogeneousSubmodule _ (SetLike.coe_mem _)
        let cj : K := SymmetricAlgebra.lift ρ (g j).1
        let genj := gj' - algebraMap K _ cj
        have hgenj_mem : genj ∈ shiftedWeylIdeal ρW Wk ρ :=
          mem_shiftedWeylIdeal_of_mem (sub_mem hgA (Subalgebra.algebraMap_mem _ cj)) (by
            change SymmetricAlgebra.lift ρ ((g j).1 - algebraMap K _ cj) = 0; simp [cj])
        refine ⟨genj * hj, Ideal.mul_mem_right hj _ hgenj_mem, ?_, ?_⟩
        · rw [mem_invariantsFiltration_iff]
          have hsub_eq : (genj * hj).1 = (g j).1 * hj.1 - cj • hj.1 := by
            change ((gj' - algebraMap K _ cj) * hj).1 = _
            rw [sub_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one,
              smul_mul_assoc, one_mul, SetLike.val_smul]
          rw [hsub_eq]
          have hprod_hom : (g j).1 * hj.1 ∈ homogeneousSubmodule K V (d' + 1) := by
            have hadd : m + (d' + 1 - m) = d' + 1 := by omega
            exact hadd ▸ SetLike.GradedMul.mul_mem hgm hhj_hom
          exact sub_mem (TauCeti.Algebra.range_pow_le_wordFiltration _ (d' + 1) hprod_hom)
            (Submodule.smul_mem _ _ <| TauCeti.Algebra.wordFiltration_mono _ (by omega) <|
              TauCeti.Algebra.range_pow_le_wordFiltration _ (d' + 1 - m) hhj_hom)
        · have hrk_eq : Rk ((π (f j) (d' + 1 - m) : SymmetricAlgebra K V) * (g j).1) = gj' * hj :=
            by rw [mul_comm]; exact Representation.symmetricAlgebraReynolds_coe_mul _ gj' _
          rw [hrk_eq, mem_invariantsFiltrationPrevious_iff,
            TauCeti.Algebra.wordFiltrationPrevious_succ]
          have hdiff : (gj' * hj - genj * hj).1 = cj • hj.1 := by
            change (gj' * hj - (gj' - algebraMap K _ cj) * hj).1 = _
            rw [sub_mul, sub_sub_cancel, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
              one_mul, SetLike.val_smul]
          rw [hdiff]
          exact Submodule.smul_mem _ _ <| TauCeti.Algebra.wordFiltration_mono _ (by omega) <|
            TauCeti.Algebra.range_pow_le_wordFiltration _ (d' + 1 - m) hhj_hom
      · exact ⟨0, Ideal.zero_mem _, Submodule.zero_mem _, by simp⟩
    choose q hqI hqF hqPrev using hterm
    refine ⟨∑ j : Fin N, q j, Ideal.sum_mem _ fun j _ ↦ hqI j,
      Submodule.sum_mem _ fun j _ ↦ hqF j, ?_⟩
    rw [hp_sum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun j _ ↦ hqPrev j

/-- Linear isomorphism from `S(V)^{Wk} ⧸ positiveWeylIdeal ρW Wk` onto the `Wk`-invariants of
the `Wg`-coinvariant algebra. -/
noncomputable def positiveWeylQuotientEquivCoinvariantInvariants
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) :
    (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ positiveWeylIdeal ρW Wk) ≃ₗ[K]
      Representation.invariants (ρW.coinvariantAlgebra.comp Wk.subtype) := by
  classical
  have : Fintype Wk := Fintype.ofFinite Wk
  have : Invertible (Fintype.card Wk : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let φ : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) →ₗ[K]
      (SymmetricAlgebra K V ⧸ ρW.symmetricAlgebraHilbertIdeal) :=
    (Ideal.Quotient.mkₐ K ρW.symmetricAlgebraHilbertIdeal).toLinearMap.comp
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)).val.toLinearMap
  have hker : LinearMap.ker φ = (positiveWeylIdeal ρW Wk).restrictScalars K := by
    ext p
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem,
      positiveWeylIdeal_eq_under_hilbertIdeal, Ideal.mem_under, Subalgebra.algebraMap_apply]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hrange : LinearMap.range φ =
      Representation.invariants (ρW.coinvariantAlgebra.comp Wk.subtype) := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨p, rfl⟩; rw [Representation.mem_invariants]; intro w
      change ρW.coinvariantAlgebra w.1 (Ideal.Quotient.mk _ p.1) = Ideal.Quotient.mk _ p.1
      rw [Representation.coinvariantAlgebra_mk,
        (mem_comp_subtype_symmetricAlgebraInvariants_iff ρW Wk p.1).mp p.2 w]
    · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      set Rk := Representation.symmetricAlgebraReynolds (ρW.comp Wk.subtype)
      refine ⟨Rk q, ?_⟩
      change Ideal.Quotient.mkₐ K ρW.symmetricAlgebraHilbertIdeal (Rk q).1 =
        Ideal.Quotient.mk ρW.symmetricAlgebraHilbertIdeal q
      rw [Representation.coe_symmetricAlgebraReynolds_eq_sum, map_smul, map_sum]
      have hsum : ∑ g : Wk, (Ideal.Quotient.mkₐ K ρW.symmetricAlgebraHilbertIdeal)
            (Representation.symmetricAlgebra (ρW.comp Wk.subtype) g q) =
          ∑ _ : Wk, Ideal.Quotient.mk ρW.symmetricAlgebraHilbertIdeal q :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [Representation.symmetricAlgebra_comp_apply, Ideal.Quotient.mkₐ_eq_mk,
            ← Representation.coinvariantAlgebra_mk]
          exact hx w
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        invOf_mul_self, one_smul]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

private noncomputable def leftRegularWkInvariantsEquivFun (Wk : Subgroup Wg) (W1 : Finset Wg)
    (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g) :
    Representation.invariants ((Representation.leftRegular K Wg).comp Wk.subtype) ≃ₗ[K]
      (W1 → K) := by
  classical
  have : Fintype Wk := Fintype.ofFinite Wk
  let b := MonoidAlgebra.basis Wg K
  have hleft_basis (u x : Wg) : Representation.leftRegular K Wg u (b x) = b (u * x) := by
    change Representation.ofMulAction K Wg Wg u (MonoidAlgebra.basis Wg K x) =
      MonoidAlgebra.basis Wg K (u * x)
    rw [MonoidAlgebra.basis_apply, Representation.ofMulAction_single, smul_eq_mul,
      MonoidAlgebra.basis_apply]
  let fwd : Representation.invariants ((Representation.leftRegular K Wg).comp Wk.subtype) →ₗ[K]
      (W1 → K) :=
    { toFun := fun f σ ↦ b.repr f.1 σ.1, map_add' := fun _ _ ↦ funext fun _ ↦ by simp,
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  let bwd : (W1 → K) →ₗ[K]
      Representation.invariants ((Representation.leftRegular K Wg).comp Wk.subtype) :=
    { toFun := fun c ↦ ⟨∑ q : Wk × W1, c q.2 • b (q.1.1 * q.2.1), by
        rw [Representation.mem_invariants]; intro u
        change Representation.leftRegular K Wg u.1 _ = _
        rw [map_sum]
        refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.mulLeft u) (Equiv.refl W1)) _ _ fun q ↦ ?_
        change Representation.leftRegular K Wg u.1 (c q.2 • b (q.1.1 * q.2.1)) =
          c q.2 • b ((u.1 * q.1.1) * q.2.1)
        rw [map_smul, hleft_basis, mul_assoc]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply,
          SetLike.val_smul] }
  refine LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun c ↦ funext fun σ ↦ by
      change (Finsupp.lapply σ.1 (R := K)) (b.repr (∑ q : Wk × W1, c q.2 • b (q.1.1 * q.2.1))) =
        c σ
      rw [map_sum, map_sum, Finset.sum_eq_single ((1, σ) : Wk × W1)]
      · simp
      · intro q _ hne
        rw [Finsupp.lapply_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, ite_eq_right (fun heq ↦ by
            obtain ⟨_, -, huniq⟩ := hTrans σ.1
            exact hne ((huniq q heq).trans (huniq (1, σ) (one_mul σ.1)).symm)), smul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _)))
    (LinearMap.ext fun f ↦ Subtype.ext <| b.ext_elem fun g ↦ by
      change (Finsupp.lapply g (R := K))
        (b.repr (∑ q : Wk × W1, b.repr f.1 q.2.1 • b (q.1.1 * q.2.1))) = b.repr f.1 g
      obtain ⟨q₀, hq₀, huniq⟩ := hTrans g
      rw [map_sum, map_sum, Finset.sum_eq_single q₀]
      · rw [Finsupp.lapply_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, ite_eq_left hq₀, smul_eq_mul, mul_one]
        have hinv := f.2 q₀.1
        change Representation.leftRegular K Wg q₀.1.1 f.1 = f.1 at hinv
        have hlhs : b.repr (Representation.leftRegular K Wg q₀.1.1 f.1) (q₀.1.1 * q₀.2.1) =
            b.repr f.1 q₀.2.1 := by
          conv_lhs => rw [← b.linearCombination_repr f.1]
          change (Finsupp.lapply (q₀.1.1 * q₀.2.1) (R := K))
            (b.repr (Representation.leftRegular K Wg q₀.1.1
              (Finsupp.linearCombination K b (b.repr f.1)))) = _
          rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum,
            Finset.sum_eq_single q₀.2.1]
          · rw [Finsupp.lapply_apply, map_smul, hleft_basis, map_smul, Module.Basis.repr_self,
              Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          · intro x _ hx
            rw [Finsupp.lapply_apply, map_smul, hleft_basis, map_smul, Module.Basis.repr_self,
              Finsupp.smul_apply, Finsupp.single_apply,
              ite_eq_right (fun h ↦ hx (mul_left_cancel h)), smul_zero]
          · intro hnot
            have h0 : b.repr f.1 q₀.2.1 = 0 := Finsupp.notMem_support_iff.mp hnot
            rw [h0, zero_smul, map_zero, map_zero, map_zero]
        exact hlhs.symm.trans (by rw [hinv, hq₀])
      · intro q _ hne
        rw [Finsupp.lapply_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, ite_eq_right (fun heq ↦ hne (huniq q heq)), smul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _)))

/-- When `SymmetricAlgebra K V` is flat over `S(V)^{Wg}` and `ρW` is faithful, the quotient
`S(V)^{Wk} ⧸ positiveWeylIdeal ρW Wk` has dimension `W1.card`. -/
theorem finrank_quotient_positiveWeylIdeal [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g) :
    Module.finrank K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸
        positiveWeylIdeal ρW Wk) = W1.card := by
  obtain ⟨e⟩ := ρW.nonempty_equiv_coinvariantAlgebra_leftRegular hFaith
  rw [(positiveWeylQuotientEquivCoinvariantInvariants ρW Wk).finrank_eq,
    (e.res Wk.subtype).invariantsLinearEquiv.finrank_eq,
    (leftRegularWkInvariantsEquivFun Wk W1 hTrans).finrank_eq,
    Module.finrank_pi, Fintype.card_coe]

private theorem sub_sum_deg_eq_mem_positiveWeylIdeal {ι : Type*} [Fintype ι]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg)
    (b : ι → Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) (deg : ι → ℕ)
    (hb_hom : ∀ i, (b i).1 ∈ homogeneousSubmodule K V (deg i)) {d : ℕ}
    {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)}
    (hpd : p.1 ∈ homogeneousSubmodule K V d) (α₀ : ι → K)
    (hdiff : p - ∑ i, α₀ i • b i ∈ positiveWeylIdeal ρW Wk) :
    (p - ∑ i, (if deg i = d then α₀ i else 0) • b i).1 ∈ homogeneousSubmodule K V d ∧
      p - ∑ i, (if deg i = d then α₀ i else 0) • b i ∈ positiveWeylIdeal ρW Wk := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum]
    refine sub_mem hpd (Submodule.sum_mem _ fun i _ ↦ ?_)
    rw [SetLike.val_smul]
    by_cases hi : deg i = d
    · subst hi; exact Submodule.smul_mem _ _ (hb_hom i)
    · simp [hi]
  · rw [positiveWeylIdeal_eq_under_hilbertIdeal, Ideal.mem_under,
      Subalgebra.algebraMap_apply] at hdiff ⊢
    have hhom_J := ρW.isHomogeneous_symmetricAlgebraHilbertIdeal d hdiff
    have hproj_eq : (DirectSum.decompose (homogeneousSubmodule K V)
        (p - ∑ i, α₀ i • b i).1 d : SymmetricAlgebra K V) =
        (p - ∑ i, (if deg i = d then α₀ i else 0) • b i).1 := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_finsetSum, DirectSum.decompose_sub, DirectSum.sub_apply,
        Submodule.coe_sub, DirectSum.decompose_of_mem_same _ hpd]
      congr 1; rw [← GradedRing.proj_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [GradedRing.proj_apply, SetLike.val_smul, SetLike.val_smul]
      by_cases hi : deg i = d
      · rw [ite_eq_left hi]; subst hi
        exact DirectSum.decompose_of_mem_same _ (Submodule.smul_mem _ _ (hb_hom i))
      · simp only [ite_eq_right hi, zero_smul]
        exact DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ _ (hb_hom i)) hi
    rwa [hproj_eq] at hhom_J

/-- Strong degree-induction spanning theorem: if `b : ι → S(V)^{Wk}` is a finite family of
homogeneous `Wk`-invariants of degrees `deg i` whose classes span `S(V)^{Wk} ⧸ I_+`, then every
`p ∈ invariantsFiltration ρW Wk d` is congruent modulo `shiftedWeylIdeal ρW Wk ρ` to a `K`-linear
combination of `{b i | deg i ≤ d}`. -/
theorem exists_sum_of_mem_invariantsFiltration_of_span_positiveWeylIdeal
    {ι : Type*} [Fintype ι] (ρW : Representation K Wg V) (Wk : Subgroup Wg) (ρ : Module.Dual K V)
    (b : ι → Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) (deg : ι → ℕ)
    (hb_hom : ∀ i, (b i).1 ∈ homogeneousSubmodule K V (deg i))
    (hb_span : ⊤ ≤ Submodule.span K
      (Set.range fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i)))
    (d : ℕ) {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)}
    (hp : p ∈ invariantsFiltration ρW Wk d) :
    ∃ (c : ι → K) (r : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)),
      (∀ i, d < deg i → c i = 0) ∧ r ∈ shiftedWeylIdeal ρW Wk ρ ∧ p = ∑ i, c i • b i + r := by
  classical
  induction d using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    let pd : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) :=
      ⟨DirectSum.decompose (homogeneousSubmodule K V) p.1 d,
        Representation.isHomogeneous_symmetricAlgebraInvariants (ρW.comp Wk.subtype) d p.2⟩
    have hp_sub_pd : p - pd ∈ invariantsFiltrationPrevious ρW Wk d :=
      TauCeti.SymmetricAlgebra.sub_decompose_mem_wordFiltrationPrevious hp
    obtain ⟨α₀, hα₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hb_span Submodule.mem_top
      (x := Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) pd))
    let α : ι → K := fun i ↦ if deg i = d then α₀ i else 0
    have hα_sum : α₀.sum (fun i a ↦ a • Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i)) =
        Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (∑ i, α₀ i • b i) := by
      rw [Finsupp.sum_fintype α₀
        (fun i a ↦ a • Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i))
        (fun _ ↦ zero_smul K _), ← Ideal.Quotient.mkₐ_eq_mk K, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Ideal.Quotient.mkₐ_eq_mk]
    have hdiff_pos : pd - ∑ i, α₀ i • b i ∈ positiveWeylIdeal ρW Wk := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hα₀, hα_sum, sub_self]
    obtain ⟨hrem_hom, hrem_pos⟩ :=
      sub_sum_deg_eq_mem_positiveWeylIdeal ρW Wk b deg hb_hom (SetLike.coe_mem _) α₀ hdiff_pos
    obtain ⟨q₀, hq₀I, -, hq₀Prev⟩ :=
      exists_mem_shiftedWeylIdeal_sub_mem_previous_of_mem_positiveWeylIdeal ρW Wk ρ hrem_hom
        hrem_pos
    let p' : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) :=
      (p - pd) + ((pd - ∑ i, α i • b i) - q₀)
    have hp'_prev : p' ∈ invariantsFiltrationPrevious ρW Wk d := add_mem hp_sub_pd hq₀Prev
    have hp_eq : p = ∑ i, α i • b i + q₀ + p' := by dsimp only [p']; ring
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [mem_invariantsFiltrationPrevious_iff,
        TauCeti.Algebra.wordFiltrationPrevious_zero, Submodule.mem_bot] at hp'_prev
      have hp'0 : p' = 0 := Subtype.ext hp'_prev
      exact ⟨α, q₀, fun i hi ↦ by simp [α, hi.ne'], hq₀I, by rw [hp_eq, hp'0, add_zero]⟩
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      rw [mem_invariantsFiltrationPrevious_iff,
        TauCeti.Algebra.wordFiltrationPrevious_succ, ← mem_invariantsFiltration_iff] at hp'_prev
      obtain ⟨c', r', hc'0, hr'I, hp'_decomp⟩ := ih d' (Nat.lt_succ_self d') hp'_prev
      refine ⟨fun i ↦ α i + c' i, q₀ + r', fun i hi ↦ ?_, add_mem hq₀I hr'I, ?_⟩
      · simp [α, hi.ne', hc'0 i (Nat.lt_of_succ_lt hi)]
      · rw [hp_eq, hp'_decomp]; simp only [add_smul, Finset.sum_add_distrib]; ring

private theorem exists_homogeneous_basis_quotient_positiveWeylIdeal [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g) :
    ∃ (b : W1 → Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) (deg : W1 → ℕ),
      (∀ i, (b i).1 ∈ homogeneousSubmodule K V (deg i)) ∧
        LinearIndependent K (fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i)) ∧
        ⊤ ≤ Submodule.span K
          (Set.range fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i)) := by
  classical
  let S : Set (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸
      positiveWeylIdeal ρW Wk) :=
    {y | ∃ (n : ℕ) (p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)),
      p.1 ∈ homogeneousSubmodule K V n ∧ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) p = y}
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent K S
  have hspan_top : Submodule.span K t = ⊤ := by
    rw [htspan]; refine le_antisymm le_top fun y _ ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp_decomp : p = ∑ n ∈ (DirectSum.decompose (homogeneousSubmodule K V) p.1).support,
        ⟨DirectSum.decompose (homogeneousSubmodule K V) p.1 n,
          Representation.isHomogeneous_symmetricAlgebraInvariants
            (ρW.comp Wk.subtype) n p.2⟩ := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
      exact (DirectSum.sum_support_decompose (homogeneousSubmodule K V) p.1).symm
    rw [hp_decomp, ← Ideal.Quotient.mkₐ_eq_mk K, map_sum]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.subset_span ⟨n, _, SetLike.coe_mem _, rfl⟩
  let v₀ : Module.Basis t K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ positiveWeylIdeal ρW Wk) :=
    Module.Basis.mk htli (by rw [Subtype.range_coe, hspan_top])
  obtain ⟨eCoinv⟩ := ρW.nonempty_equiv_coinvariantAlgebra_leftRegular hFaith
  let eTot := (positiveWeylQuotientEquivCoinvariantInvariants ρW Wk).trans
    ((eCoinv.res Wk.subtype).invariantsLinearEquiv.trans
      (leftRegularWkInvariantsEquivFun Wk W1 hTrans))
  have : Module.Finite K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ positiveWeylIdeal ρW Wk) :=
    Module.Finite.equiv eTot.symm
  have : Finite t := Module.Finite.finite_basis v₀
  have : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t = Fintype.card W1 := by
    rw [← Module.finrank_eq_card_basis v₀,
      finrank_quotient_positiveWeylIdeal ρW Wk W1 hFaith hTrans, Fintype.card_coe]
  let e : W1 ≃ t := (Fintype.equivOfCardEq hcard).symm
  choose deg₀ b₀ hb₀ hmk₀ using fun x : t ↦ hts x.2
  refine ⟨fun i ↦ b₀ (e i), fun i ↦ deg₀ (e i), fun i ↦ hb₀ (e i), ?_, ?_⟩
  · have hcomp : (fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b₀ (e i))) =
        ((↑) : t → _) ∘ e := funext fun i ↦ hmk₀ (e i)
    rw [hcomp]; exact htli.comp e e.injective
  · have hrange : (Set.range fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b₀ (e i))) = t :=
      Set.ext fun y ↦ ⟨by rintro ⟨i, rfl⟩; dsimp only; rw [hmk₀]; exact (e i).2,
        fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp [hmk₀]⟩⟩
    rw [hrange, hspan_top]

private noncomputable def finsetLinearComb {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    (v : ι → M) : (ι → K) →ₗ[K] M where
  toFun c := ∑ i : ι, c i • v i
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [CharZero K] in
private theorem mk_sum_smul_add_eq {ι R : Type*} [Fintype ι] [CommRing R] [Algebra K R]
    (I : Ideal R) (c : ι → K) (b : ι → R) {r : R} (hr : r ∈ I) :
    Ideal.Quotient.mk I (∑ i : ι, c i • b i + r) = ∑ i : ι, c i • Ideal.Quotient.mk I (b i) := by
  have hr0 : (Ideal.Quotient.mkₐ K I) r = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hr
  rw [← Ideal.Quotient.mkₐ_eq_mk K, map_add, map_sum, hr0, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Ideal.Quotient.mkₐ_eq_mk]

private noncomputable def orbitEvalQuotientLift (ρW : Representation K Wg V)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V) :
    (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸
      shiftedWeylIdeal ρW Wk ρ) →ₐ[K] (W1 → K) :=
  Ideal.Quotient.liftₐ (shiftedWeylIdeal ρW Wk ρ) (orbitEval ρW Wk W1 ρ)
    (fun _ hp ↦ RingHom.mem_ker.mp (shiftedWeylIdeal_le_ker_orbitEval ρW Wk W1 ρ hp))

omit [CharZero K] [Finite Wg] in
private theorem orbitEvalQuotientLift_mk (ρW : Representation K Wg V)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    (p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) :
    orbitEvalQuotientLift ρW Wk W1 ρ (Ideal.Quotient.mk _ p) = orbitEval ρW Wk W1 ρ p := rfl

private theorem surjective_finsetLinearComb_shifted {ι : Type*} [Fintype ι]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (ρ : Module.Dual K V)
    (b : ι → Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) (deg : ι → ℕ)
    (hb_hom : ∀ i, (b i).1 ∈ homogeneousSubmodule K V (deg i))
    (hb_span : ⊤ ≤ Submodule.span K
      (Set.range fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i))) :
    Function.Surjective (finsetLinearComb (K := K)
      (fun i : ι ↦ Ideal.Quotient.mk (shiftedWeylIdeal ρW Wk ρ) (b i))) := fun q ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨d, hd⟩ := exists_mem_invariantsFiltration ρW Wk p
  obtain ⟨c, r, -, hrI, rfl⟩ :=
    exists_sum_of_mem_invariantsFiltration_of_span_positiveWeylIdeal
      ρW Wk ρ b deg hb_hom hb_span d hd
  exact ⟨c, (mk_sum_smul_add_eq _ c b hrI).symm⟩

/-- **Codimension of the shifted Weyl ideal `I_ρ`**: when `SymmetricAlgebra K V` is flat over
`S(V)^{Wg}`, `ρW` is faithful, `W1` is a right coset transversal for `Wk`, and `ρ` has trivial
`Wg`-stabilizer, `S(V)^{Wk} ⧸ shiftedWeylIdeal ρW Wk ρ` has dimension `W1.card`. -/
theorem finrank_quotient_shiftedWeylIdeal [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) :
    Module.finrank K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸
        shiftedWeylIdeal ρW Wk ρ) = W1.card := by
  obtain ⟨b, deg, hb_hom, -, hb_span⟩ :=
    exists_homogeneous_basis_quotient_positiveWeylIdeal ρW Wk W1 hFaith hTrans
  have hφ_surj := surjective_finsetLinearComb_shifted ρW Wk ρ b deg hb_hom hb_span
  have : Module.Finite K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ shiftedWeylIdeal ρW Wk ρ) :=
    Module.Finite.of_surjective _ hφ_surj
  have hcard_dom : Module.finrank K (W1 → K) = W1.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hdesc_surj : Function.Surjective (orbitEvalQuotientLift ρW Wk W1 ρ).toLinearMap := fun y ↦
    let ⟨p, hp⟩ := orbitEval_surjective ρW Wk W1 ρ hTrans hReg y; ⟨Ideal.Quotient.mk _ p, hp⟩
  exact le_antisymm (hcard_dom ▸ LinearMap.finrank_le_finrank_of_surjective hφ_surj)
    (hcard_dom ▸ LinearMap.finrank_le_finrank_of_surjective hdesc_surj)

private theorem orbitEvalQuotientLift_bijective [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) :
    Function.Bijective (orbitEvalQuotientLift ρW Wk W1 ρ) := by
  have hsurj : Function.Surjective (orbitEvalQuotientLift ρW Wk W1 ρ).toLinearMap := fun y ↦
    let ⟨p, hp⟩ := orbitEval_surjective ρW Wk W1 ρ hTrans hReg y; ⟨Ideal.Quotient.mk _ p, hp⟩
  obtain ⟨b, deg, hb_hom, -, hb_span⟩ :=
    exists_homogeneous_basis_quotient_positiveWeylIdeal ρW Wk W1 hFaith hTrans
  have : Module.Finite K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ shiftedWeylIdeal ρW Wk ρ) :=
    Module.Finite.of_surjective _ (surjective_finsetLinearComb_shifted ρW Wk ρ b deg hb_hom hb_span)
  have hfinrank : Module.finrank K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ shiftedWeylIdeal ρW Wk ρ) =
        Module.finrank K (W1 → K) := by
    rw [finrank_quotient_shiftedWeylIdeal ρW Wk W1 ρ hFaith hTrans hReg,
      Module.finrank_pi, Fintype.card_coe]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hsurj, hsurj⟩

/-- The Weyl-orbit evaluation `orbitEval ρW Wk W1 ρ` descends to a `K`-algebra isomorphism
`(S(V)^{Wk} ⧸ shiftedWeylIdeal ρW Wk ρ) ≃ₐ[K] (W1 → K)`. -/
noncomputable def orbitEvalQuotientAlgEquiv [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) :
    (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸
      shiftedWeylIdeal ρW Wk ρ) ≃ₐ[K] (W1 → K) :=
  AlgEquiv.ofBijective (orbitEvalQuotientLift ρW Wk W1 ρ)
    (orbitEvalQuotientLift_bijective ρW Wk W1 ρ hFaith hTrans hReg)

/-- Evaluates `orbitEvalQuotientAlgEquiv` on a quotient class `Ideal.Quotient.mk _ p`. -/
@[simp, grind =]
theorem orbitEvalQuotientAlgEquiv_mk [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ))
    (p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) :
    orbitEvalQuotientAlgEquiv ρW Wk W1 ρ hFaith hTrans hReg (Ideal.Quotient.mk _ p) =
      orbitEval ρW Wk W1 ρ p := by
  rw [orbitEvalQuotientAlgEquiv, AlgEquiv.ofBijective_apply, orbitEvalQuotientLift_mk]

/-- The kernel of `orbitEval ρW Wk W1 ρ` is equal to `shiftedWeylIdeal ρW Wk ρ`. -/
theorem ker_orbitEval_eq_shiftedWeylIdeal [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ)) :
    RingHom.ker (orbitEval ρW Wk W1 ρ).toRingHom = shiftedWeylIdeal ρW Wk ρ := by
  refine le_antisymm (fun p hp ↦ ?_) (shiftedWeylIdeal_le_ker_orbitEval ρW Wk W1 ρ)
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
  exact Ideal.Quotient.eq_zero_iff_mem.mp <|
    (orbitEvalQuotientAlgEquiv ρW Wk W1 ρ hFaith hTrans hReg).injective <| by
      rw [orbitEvalQuotientAlgEquiv_mk, hp, map_zero]

/-- Any homogeneous `K`-basis `b : ι → S(V)^{Wk}` of `S(V)^{Wk} ⧸ positiveWeylIdeal ρW Wk`
projects to a `K`-basis of `S(V)^{Wk} ⧸ shiftedWeylIdeal ρW Wk ρ`. -/
noncomputable def basisQuotientShiftedWeylIdealOfHomogeneous [FiniteDimensional K V]
    {ι : Type*} [Fintype ι]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ))
    (b : ι → Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) (deg : ι → ℕ)
    (hb_hom : ∀ i, (b i).1 ∈ homogeneousSubmodule K V (deg i))
    (v : Module.Basis ι K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ positiveWeylIdeal ρW Wk))
    (hbv : ∀ i, Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i) = v i) :
    Module.Basis ι K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ shiftedWeylIdeal ρW Wk ρ) :=
  by
  have hb_span : ⊤ ≤ Submodule.span K
      (Set.range fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i)) := by
    have hrange : (Set.range fun i ↦ Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i)) =
        Set.range v := by ext y; simp [hbv]
    rw [hrange, v.span_eq]
  have hφ_surj := surjective_finsetLinearComb_shifted ρW Wk ρ b deg hb_hom hb_span
  have : Module.Finite K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ shiftedWeylIdeal ρW Wk ρ) :=
    Module.Finite.equiv (orbitEvalQuotientAlgEquiv ρW Wk W1 ρ hFaith hTrans hReg).toLinearEquiv.symm
  have hfinrank : Module.finrank K (ι → K) = Module.finrank K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ shiftedWeylIdeal ρW Wk ρ) :=
    by rw [Module.finrank_pi, ← Module.finrank_eq_card_basis v,
      finrank_quotient_positiveWeylIdeal ρW Wk W1 hFaith hTrans,
      finrank_quotient_shiftedWeylIdeal ρW Wk W1 ρ hFaith hTrans hReg]
  have hφ_inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hφ_surj
  refine Module.Basis.mk
    (Fintype.linearIndependent_iff.mpr fun c hc ↦ congr_fun (hφ_inj (hc.trans (map_zero _).symm)))
    fun q _ ↦ ?_
  obtain ⟨c, rfl⟩ := hφ_surj q
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Evaluates `basisQuotientShiftedWeylIdealOfHomogeneous` at an index `i`. -/
@[simp, grind =]
theorem basisQuotientShiftedWeylIdealOfHomogeneous_apply [FiniteDimensional K V]
    {ι : Type*} [Fintype ι]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ))
    (b : ι → Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)) (deg : ι → ℕ)
    (hb_hom : ∀ i, (b i).1 ∈ homogeneousSubmodule K V (deg i))
    (v : Module.Basis ι K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ positiveWeylIdeal ρW Wk))
    (hbv : ∀ i, Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) (b i) = v i) (i : ι) :
    basisQuotientShiftedWeylIdealOfHomogeneous ρW Wk W1 ρ hFaith hTrans hReg b deg hb_hom v hbv i =
      Ideal.Quotient.mk (shiftedWeylIdeal ρW Wk ρ) (b i) := by
  rw [basisQuotientShiftedWeylIdealOfHomogeneous, Module.Basis.mk_apply]

/-- **Associated graded ideal identification (`gr(I_ρ) = I_+`)**: a homogeneous `Wk`-invariant `p`
of degree `d` lies in `positiveWeylIdeal ρW Wk` if and only if there exists
`q ∈ shiftedWeylIdeal ρW Wk ρ` of degree at most `d` such that `p - q` has degree strictly less
than `d`. -/
theorem mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal [FiniteDimensional K V]
    (ρW : Representation K Wg V) (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K V)
    [Module.Flat ρW.symmetricAlgebraInvariants (SymmetricAlgebra K V)]
    (hFaith : Function.Injective ρW) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ ρW.dual g ρ))
    {d : ℕ} {p : Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype)}
    (hpd : p.1 ∈ homogeneousSubmodule K V d) :
    p ∈ positiveWeylIdeal ρW Wk ↔
      ∃ q ∈ shiftedWeylIdeal ρW Wk ρ,
        q ∈ invariantsFiltration ρW Wk d ∧ p - q ∈ invariantsFiltrationPrevious ρW Wk d := by
  classical
  refine ⟨exists_mem_shiftedWeylIdeal_sub_mem_previous_of_mem_positiveWeylIdeal ρW Wk ρ hpd, ?_⟩
  rintro ⟨q, hqI, -, hpq_prev⟩
  obtain ⟨b, deg, hb_hom, hli_pos, hb_span⟩ :=
    exists_homogeneous_basis_quotient_positiveWeylIdeal ρW Wk W1 hFaith hTrans
  let vPos : Module.Basis W1 K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ positiveWeylIdeal ρW Wk) :=
    Module.Basis.mk hli_pos hb_span
  have hex_shift : ∃ vShift : Module.Basis W1 K
      (Representation.symmetricAlgebraInvariants (ρW.comp Wk.subtype) ⧸ shiftedWeylIdeal ρW Wk ρ),
      ∀ i : W1, vShift i = Ideal.Quotient.mk (shiftedWeylIdeal ρW Wk ρ) (b i) :=
    ⟨basisQuotientShiftedWeylIdealOfHomogeneous ρW Wk W1 ρ hFaith hTrans hReg b deg hb_hom vPos
      (fun i ↦ by dsimp only [vPos]; rw [Module.Basis.mk_apply]),
     fun i ↦ basisQuotientShiftedWeylIdealOfHomogeneous_apply
      ρW Wk W1 ρ hFaith hTrans hReg b deg hb_hom vPos _ i⟩
  obtain ⟨vShift, hvShift_apply⟩ := hex_shift
  let α₀ : W1 → K := fun i ↦ vPos.repr (Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) p) i
  let α : W1 → K := fun i ↦ if deg i = d then α₀ i else 0
  have hdiff_pos : p - ∑ i : W1, α₀ i • b i ∈ positiveWeylIdeal ρW Wk := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, map_sub, map_sum]
    have hsum_eq : ∑ i : W1, (Ideal.Quotient.mkₐ K (positiveWeylIdeal ρW Wk)) (α₀ i • b i) =
        ∑ i : W1, α₀ i • vPos i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, Ideal.Quotient.mkₐ_eq_mk]; dsimp only [vPos]; rw [Module.Basis.mk_apply]
    rw [hsum_eq, Ideal.Quotient.mkₐ_eq_mk,
      vPos.sum_repr (Ideal.Quotient.mk (positiveWeylIdeal ρW Wk) p), sub_self]
  obtain ⟨hrem_hom, hrem_pos⟩ :=
    sub_sum_deg_eq_mem_positiveWeylIdeal ρW Wk b deg hb_hom hpd α₀ hdiff_pos
  obtain ⟨r₀, hr₀I, -, hr₀_prev⟩ :=
    exists_mem_shiftedWeylIdeal_sub_mem_previous_of_mem_positiveWeylIdeal ρW Wk ρ hrem_hom hrem_pos
  let s := (p - q) - ((p - ∑ i : W1, α i • b i) - r₀)
  have hs_prev : s ∈ invariantsFiltrationPrevious ρW Wk d := sub_mem hpq_prev hr₀_prev
  have hs_mk : Ideal.Quotient.mk (shiftedWeylIdeal ρW Wk ρ) s = ∑ i : W1, α i • vShift i := by
    have hs_eq : s = ∑ i : W1, α i • b i + (r₀ - q) := by dsimp only [s]; ring
    rw [hs_eq, mk_sum_smul_add_eq _ α b (sub_mem hr₀I hqI)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hvShift_apply]
  have hα_zero : ∀ i : W1, α i = 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [mem_invariantsFiltrationPrevious_iff,
        TauCeti.Algebra.wordFiltrationPrevious_zero, Submodule.mem_bot] at hs_prev
      have hs0 : s = 0 := Subtype.ext hs_prev
      rw [hs0, map_zero] at hs_mk
      exact Fintype.linearIndependent_iff.mp vShift.linearIndependent α hs_mk.symm
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
      rw [mem_invariantsFiltrationPrevious_iff,
        TauCeti.Algebra.wordFiltrationPrevious_succ, ← mem_invariantsFiltration_iff] at hs_prev
      obtain ⟨c, r, hc0, hrI, hs_decomp⟩ :=
        exists_sum_of_mem_invariantsFiltration_of_span_positiveWeylIdeal
          ρW Wk ρ b deg hb_hom hb_span d' hs_prev
      have hs_mk2 : Ideal.Quotient.mk (shiftedWeylIdeal ρW Wk ρ) s = ∑ i : W1, c i • vShift i := by
        rw [hs_decomp, mk_sum_smul_add_eq _ c b hrI]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hvShift_apply]
      have hdiff_zero : ∑ i : W1, (α i - c i) • vShift i = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← hs_mk, ← hs_mk2, sub_self]
      have hα_eq_c := Fintype.linearIndependent_iff.mp vShift.linearIndependent _ hdiff_zero
      intro i
      by_cases hi : deg i = d' + 1
      · exact (sub_eq_zero.mp (hα_eq_c i)).trans (hc0 i (by omega))
      · dsimp only [α]; exact ite_eq_right hi
  have hsum_zero : ∑ i : W1, α i • b i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hα_zero i, zero_smul]
  rwa [hsum_zero, sub_zero] at hrem_pos

end OrbitEvalKernelAndCodim

/-! ### Pseudoreflection Group Specializations (`τ.dual`) -/

section PseudoreflectionSpecializations

variable {K Wg U : Type*} [Field K] [CharZero K] [Group Wg] [Finite Wg]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

omit [FiniteDimensional K U] in
private theorem flat_dual_of_pseudo (τ : Representation K Wg U)
    (hPseudo : τ.pseudoreflectionSubgroup = ⊤) :
    Module.Flat τ.dual.symmetricAlgebraInvariants (SymmetricAlgebra K (Module.Dual K U)) := by
  have := Fintype.ofFinite Wg
  have : Invertible (Fintype.card Wg : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have := τ.faithfullyFlat_symmetricAlgebra_dual_of_pseudoreflectionSubgroup_eq_top hPseudo
  infer_instance

/-- Finite-dimensionality of `S(U^*)^{Wk} ⧸ positiveWeylIdeal τ.dual Wk`. -/
theorem finite_quotient_positiveWeylIdeal_dual (τ : Representation K Wg U)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (hPseudo : τ.pseudoreflectionSubgroup = ⊤)
    (hFaith : Function.Injective τ) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g) :
    Module.Finite K
      (Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) ⧸
        positiveWeylIdeal τ.dual Wk) := by
  let _ := flat_dual_of_pseudo τ hPseudo
  obtain ⟨eCoinv⟩ := τ.dual.nonempty_equiv_coinvariantAlgebra_leftRegular
    (τ.dual_injective_iff.mpr hFaith)
  let eTot := (positiveWeylQuotientEquivCoinvariantInvariants τ.dual Wk).trans
    ((eCoinv.res Wk.subtype).invariantsLinearEquiv.trans
      (leftRegularWkInvariantsEquivFun Wk W1 hTrans))
  exact Module.Finite.equiv eTot.symm

/-- Specialization of `finrank_quotient_positiveWeylIdeal` to `τ.dual` for a faithful finite
representation `τ` generated by pseudoreflections. -/
theorem finrank_quotient_positiveWeylIdeal_dual (τ : Representation K Wg U)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (hPseudo : τ.pseudoreflectionSubgroup = ⊤)
    (hFaith : Function.Injective τ) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g) :
    Module.finrank K
      (Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) ⧸
        positiveWeylIdeal τ.dual Wk) = W1.card :=
  let _ := flat_dual_of_pseudo τ hPseudo
  finrank_quotient_positiveWeylIdeal τ.dual Wk W1 (τ.dual_injective_iff.mpr hFaith) hTrans

/-- Specialization of `finrank_quotient_shiftedWeylIdeal` to `τ.dual` for a faithful finite
representation `τ` generated by pseudoreflections. -/
theorem finrank_quotient_shiftedWeylIdeal_dual (τ : Representation K Wg U)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K (Module.Dual K U))
    (hPseudo : τ.pseudoreflectionSubgroup = ⊤) (hFaith : Function.Injective τ)
    (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ τ.dual.dual g ρ)) :
    Module.finrank K
      (Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) ⧸
        shiftedWeylIdeal τ.dual Wk ρ) = W1.card :=
  let _ := flat_dual_of_pseudo τ hPseudo
  finrank_quotient_shiftedWeylIdeal τ.dual Wk W1 ρ (τ.dual_injective_iff.mpr hFaith) hTrans hReg

/-- Specialization of `ker_orbitEval_eq_shiftedWeylIdeal` to `τ.dual` for a faithful finite
representation `τ` generated by pseudoreflections. -/
theorem ker_orbitEval_dual_eq_shiftedWeylIdeal (τ : Representation K Wg U)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K (Module.Dual K U))
    (hPseudo : τ.pseudoreflectionSubgroup = ⊤) (hFaith : Function.Injective τ)
    (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ τ.dual.dual g ρ)) :
    RingHom.ker (orbitEval τ.dual Wk W1 ρ).toRingHom = shiftedWeylIdeal τ.dual Wk ρ :=
  let _ := flat_dual_of_pseudo τ hPseudo
  ker_orbitEval_eq_shiftedWeylIdeal τ.dual Wk W1 ρ (τ.dual_injective_iff.mpr hFaith) hTrans hReg

/-- Specialization of `orbitEvalQuotientAlgEquiv` to `τ.dual` for a faithful finite representation
`τ` generated by pseudoreflections. -/
noncomputable def orbitEvalQuotientAlgEquiv_dual (τ : Representation K Wg U)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K (Module.Dual K U))
    (hPseudo : τ.pseudoreflectionSubgroup = ⊤) (hFaith : Function.Injective τ)
    (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ τ.dual.dual g ρ)) :
    (Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) ⧸
      shiftedWeylIdeal τ.dual Wk ρ) ≃ₐ[K] (W1 → K) :=
  let _ := flat_dual_of_pseudo τ hPseudo
  orbitEvalQuotientAlgEquiv τ.dual Wk W1 ρ (τ.dual_injective_iff.mpr hFaith) hTrans hReg

/-- Evaluates `orbitEvalQuotientAlgEquiv_dual` on a quotient class. -/
@[simp, grind =]
theorem orbitEvalQuotientAlgEquiv_dual_mk (τ : Representation K Wg U)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K (Module.Dual K U))
    (hPseudo : τ.pseudoreflectionSubgroup = ⊤) (hFaith : Function.Injective τ)
    (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ τ.dual.dual g ρ))
    (p : Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype)) :
    orbitEvalQuotientAlgEquiv_dual τ Wk W1 ρ hPseudo hFaith hTrans hReg
        (Ideal.Quotient.mk (shiftedWeylIdeal τ.dual Wk ρ) p) =
      orbitEval τ.dual Wk W1 ρ p := by
  let _ := flat_dual_of_pseudo τ hPseudo
  exact orbitEvalQuotientAlgEquiv_mk τ.dual Wk W1 ρ (τ.dual_injective_iff.mpr hFaith) hTrans hReg p

/-- Specialization of `basisQuotientShiftedWeylIdealOfHomogeneous` to `τ.dual` for a faithful
finite representation `τ` generated by pseudoreflections. -/
noncomputable def basisQuotientShiftedWeylIdealOfHomogeneous_dual {ι : Type*} [Fintype ι]
    (τ : Representation K Wg U) (Wk : Subgroup Wg) (W1 : Finset Wg)
    (ρ : Module.Dual K (Module.Dual K U)) (hPseudo : τ.pseudoreflectionSubgroup = ⊤)
    (hFaith : Function.Injective τ) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ τ.dual.dual g ρ))
    (b : ι → Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype)) (deg : ι → ℕ)
    (hb_hom : ∀ i,
      (b i).1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K U) (deg i))
    (v : Module.Basis ι K
      (Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) ⧸
        positiveWeylIdeal τ.dual Wk))
    (hbv : ∀ i, Ideal.Quotient.mk (positiveWeylIdeal τ.dual Wk) (b i) = v i) :
    Module.Basis ι K
      (Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) ⧸
        shiftedWeylIdeal τ.dual Wk ρ) :=
  let _ := flat_dual_of_pseudo τ hPseudo
  basisQuotientShiftedWeylIdealOfHomogeneous τ.dual Wk W1 ρ (τ.dual_injective_iff.mpr hFaith)
    hTrans hReg b deg hb_hom v hbv

/-- Evaluates `basisQuotientShiftedWeylIdealOfHomogeneous_dual` at an index `i`. -/
@[simp, grind =]
theorem basisQuotientShiftedWeylIdealOfHomogeneous_dual_apply {ι : Type*} [Fintype ι]
    (τ : Representation K Wg U) (Wk : Subgroup Wg) (W1 : Finset Wg)
    (ρ : Module.Dual K (Module.Dual K U)) (hPseudo : τ.pseudoreflectionSubgroup = ⊤)
    (hFaith : Function.Injective τ) (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ τ.dual.dual g ρ))
    (b : ι → Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype)) (deg : ι → ℕ)
    (hb_hom : ∀ i,
      (b i).1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K U) (deg i))
    (v : Module.Basis ι K
      (Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) ⧸
        positiveWeylIdeal τ.dual Wk))
    (hbv : ∀ i, Ideal.Quotient.mk (positiveWeylIdeal τ.dual Wk) (b i) = v i) (i : ι) :
    basisQuotientShiftedWeylIdealOfHomogeneous_dual τ Wk W1 ρ hPseudo hFaith hTrans hReg b deg
        hb_hom v hbv i =
      Ideal.Quotient.mk (shiftedWeylIdeal τ.dual Wk ρ) (b i) := by
  rw [basisQuotientShiftedWeylIdealOfHomogeneous_dual,
    basisQuotientShiftedWeylIdealOfHomogeneous_apply]

/-- Specialization of `mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal` to `τ.dual` for a
faithful finite representation `τ` generated by pseudoreflections. -/
theorem mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal_dual (τ : Representation K Wg U)
    (Wk : Subgroup Wg) (W1 : Finset Wg) (ρ : Module.Dual K (Module.Dual K U))
    (hPseudo : τ.pseudoreflectionSubgroup = ⊤) (hFaith : Function.Injective τ)
    (hTrans : ∀ g : Wg, ∃! q : Wk × W1, q.1.1 * q.2.1 = g)
    (hReg : Function.Injective (fun g : Wg ↦ τ.dual.dual g ρ)) {d : ℕ}
    {p : Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype)}
    (hpd : p.1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K U) d) :
    p ∈ positiveWeylIdeal τ.dual Wk ↔
      ∃ q ∈ shiftedWeylIdeal τ.dual Wk ρ,
        q ∈ invariantsFiltration τ.dual Wk d ∧ p - q ∈ invariantsFiltrationPrevious τ.dual Wk d :=
  let _ := flat_dual_of_pseudo τ hPseudo
  mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal τ.dual Wk W1 ρ
    (τ.dual_injective_iff.mpr hFaith) hTrans hReg hpd

end PseudoreflectionSpecializations

end Papers.arxiv_2411_11663
