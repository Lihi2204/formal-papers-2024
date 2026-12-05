module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Trace.Defs

import PaperLib.FieldTheory.Galois.ArtinSchreier
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Cyclic Additive Hilbert 90, Fixed-Field Generators, and Artin–Schreier Towers

This module develops the Galois-theoretic and Artin–Schreier tower infrastructure under standard
Lean axioms used across the classification of non-Abelian Galois extensions of degree `p ^ 3`
and `p ^ 4` in prime characteristic `p`:

1. **Fixed-field membership, telescoping sums, and commutator differences**: subgroup-closure
   characterizations of `IntermediateField.fixedField`, iterated automorphism actions on
   Artin–Schreier generators, commutator formulas for `(σ - 1)` across central/nilpotent group
   relations, and equivariance of `x ↦ x ^ p - x`.
2. **Cyclic additive Hilbert's Theorem 90**: characterization of `(σ - 1) b = a` via vanishing
   field trace `Algebra.trace F E a = 0` (and vanishing cyclic orbit sum) for any finite cyclic
   Galois extension, plus an ambient fixed-field subquotient version for `N ◁ M ≤ Gal(L/K₀)`.
3. **Fixed-field Artin–Schreier generator existence**: existence of `x` satisfying `σ x - x = 1`
   and `x ^ p - x ∈ F` for any cyclic prime-degree characteristic-`p` Galois step, both abstractly
   and inside an ambient Galois extension `L / K₀`.
4. **Iterated Artin–Schreier tower degree splitting and automorphism extensionality**: single-step
   degree bounds on `F ⊔ K₀⟮x⟯`, exact intermediate degrees and non-membership for 3-step (`p ^ 3`)
   and 4-step (`p ^ 4`) Artin–Schreier towers, automorphism extensionality on 2, 3, and 4
   generators, and Galois-group generation criteria from automorphism subgroup cardinalities.

## Main declarations

* `Papers.arxiv_2403_02442.mem_fixedField_closure_iff`,
  `Papers.arxiv_2403_02442.mem_fixedField_of_eq_closure_iff`,
  `Papers.arxiv_2403_02442.mem_fixedField_zpowers_iff`,
  `Papers.arxiv_2403_02442.notMem_fixedField_of_mem_of_aut_ne`
* `Papers.arxiv_2403_02442.sum_range_pow_aut_sub`,
  `Papers.arxiv_2403_02442.aut_pow_apply_eq_add_sum_range`,
  `Papers.arxiv_2403_02442.aut_pow_apply_of_sub_eq_of_fix`,
  `Papers.arxiv_2403_02442.aut_pow_apply_of_sub_eq_one`,
  `Papers.arxiv_2403_02442.aut_zmod_pow_apply_of_sub_eq_one`,
  `Papers.arxiv_2403_02442.aut_sub_comm_of_comm`,
  `Papers.arxiv_2403_02442.aut_sub_aut_sub_of_mul_eq`,
  `Papers.arxiv_2403_02442.aut_sub_pow_sub_self`,
  `Papers.arxiv_2403_02442.zmodCast_mul_pow_sub_self`
* `Papers.arxiv_2403_02442.algebraMap_trace_eq_sum_range_pow`,
  `Papers.arxiv_2403_02442.exists_aut_sub_eq_iff_trace_eq_zero`,
  `Papers.arxiv_2403_02442.exists_aut_sub_eq_iff_sum_range_eq_zero`,
  `Papers.arxiv_2403_02442.exists_mem_fixedField_aut_sub_eq`
* `Papers.arxiv_2403_02442.exists_artinSchreier_gen_of_cyclic_prime`,
  `Papers.arxiv_2403_02442.exists_fixedField_artinSchreier_gen`,
  `Papers.arxiv_2403_02442.sup_adjoin_simple_sub_of_mem`,
  `Papers.arxiv_2403_02442.sup_adjoin_simple_add_of_mem`
* `Papers.arxiv_2403_02442.finiteDimensional_adjoin_of_pow_sub_mem`,
  `Papers.arxiv_2403_02442.isGalois_adjoin_of_pow_sub_mem`,
  `Papers.arxiv_2403_02442.finrank_adjoin_le_of_pow_sub_mem`,
  `Papers.arxiv_2403_02442.finrank_adjoin_eq_iff_notMem`,
  `Papers.arxiv_2403_02442.finiteDimensional_sup_adjoin_of_pow_sub_mem`,
  `Papers.arxiv_2403_02442.isGalois_sup_adjoin_of_pow_sub_mem`,
  `Papers.arxiv_2403_02442.finrank_sup_adjoin_le_of_pow_sub_mem`,
  `Papers.arxiv_2403_02442.finrank_sup_adjoin_eq_iff_notMem`,
  `Papers.arxiv_2403_02442.adjoin_simple_sup_eq_top`,
  `Papers.arxiv_2403_02442.adjoin_top_of_sup_adjoin_eq_top`,
  `Papers.arxiv_2403_02442.finiteDimensional_sup_adjoin_of_finiteDimensional`,
  `Papers.arxiv_2403_02442.finrank_sup_adjoin_le_mul`,
  `Papers.arxiv_2403_02442.finrank_sup_adjoin_eq_mul_of_notMem`,
  `Papers.arxiv_2403_02442.exists_aut_fixing_of_sup_adjoin_eq_top`
* `Papers.arxiv_2403_02442.sup_adjoin_two_eq_adjoin`,
  `Papers.arxiv_2403_02442.sup_adjoin_three_eq_adjoin`,
  `Papers.arxiv_2403_02442.sup_adjoin_four_eq_adjoin`,
  `Papers.arxiv_2403_02442.artinSchreierTower3_finrank_and_notMem`,
  `Papers.arxiv_2403_02442.artinSchreierTower4_finrank_and_notMem`,
  `Papers.arxiv_2403_02442.algHom_ext_of_adjoin_eq_top`,
  `Papers.arxiv_2403_02442.algEquiv_ext_of_adjoin_eq_top`,
  `Papers.arxiv_2403_02442.algEquiv_ext_of_adjoin_two`,
  `Papers.arxiv_2403_02442.algEquiv_ext_of_adjoin_three`,
  `Papers.arxiv_2403_02442.algEquiv_ext_of_adjoin_four`,
  `Papers.arxiv_2403_02442.card_aut_dvd_finrank`,
  `Papers.arxiv_2403_02442.isGalois_and_closure_eq_top_of_card_aut_pow`

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 1 (tower setup `K₀ ⊂ K₁ ⊂ K₂ ⊂ K₃ ⊂ K₄` via central series fixed fields and cyclic
    Artin–Schreier generators satisfying `(σᵢ - 1) xᵢ = 1`).
  * Section 2, Proposition 2.2 (cyclic additive Hilbert's Theorem 90 descent on `K₁ / K₀`,
    commutator computation of `(σ₂ - 1) A`, and degree-`p ^ 3` converse tower splitting).
  * Section 3, Theorems 3.1 and 3.3 (cyclic additive Hilbert's Theorem 90 descent on `K₁ / K₀` and
    `J₂ / K₀`, commutator computations, and degree-`p ^ 4` converse tower splitting).

## Formalization Notes

None.
-/

public section

open Polynomial IntermediateField

namespace Papers.arxiv_2403_02442

/-! ### 1. Fixed-Field Membership, Telescoping Sums, and Commutator Differences -/

section FixedFieldAndDifferences

variable {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]

/-- An element `y : L` belongs to the fixed field of `Subgroup.closure S` if and only if every
generator `g ∈ S` fixes `y`. -/
theorem mem_fixedField_closure_iff (S : Set Gal(L/K₀)) (y : L) :
    y ∈ IntermediateField.fixedField (Subgroup.closure S) ↔ ∀ g ∈ S, g y = y := by
  rw [IntermediateField.mem_fixedField_iff]
  refine ⟨fun h g hg ↦ h g (Subgroup.subset_closure hg), fun h f hf ↦ ?_⟩
  induction hf using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => rfl
  | mul f₁ f₂ _ _ ih₁ ih₂ => rw [AlgEquiv.mul_apply, ih₂, ih₁]
  | inv f₁ _ ih₁ =>
    have hinv := congrArg (f₁⁻¹ : Gal(L/K₀)) ih₁
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at hinv
    exact hinv.symm

/-- Fixed-field membership criterion for a subgroup `N` equal to `Subgroup.closure S`. -/
theorem mem_fixedField_of_eq_closure_iff {N : Subgroup Gal(L/K₀)} {S : Set Gal(L/K₀)}
    (hN : N = Subgroup.closure S) (y : L) :
    y ∈ IntermediateField.fixedField N ↔ ∀ g ∈ S, g y = y := by
  subst hN
  exact mem_fixedField_closure_iff S y

/-- An element `y : L` belongs to `IntermediateField.fixedField (Subgroup.zpowers σ)` if and only
if `σ y = y`. -/
theorem mem_fixedField_zpowers_iff (σ : Gal(L/K₀)) (y : L) :
    y ∈ IntermediateField.fixedField (Subgroup.zpowers σ) ↔ σ y = y := by
  rw [Subgroup.zpowers_eq_closure, mem_fixedField_closure_iff, Set.forall_mem_singleton]

/-- If `σ ∈ M` moves `x : L`, then `x` does not lie in `IntermediateField.fixedField M`. -/
theorem notMem_fixedField_of_mem_of_aut_ne {M : Subgroup Gal(L/K₀)} {σ : Gal(L/K₀)}
    (hσ : σ ∈ M) {x : L} (hx : σ x ≠ x) :
    x ∉ IntermediateField.fixedField M :=
  fun hmem ↦ hx ((IntermediateField.mem_fixedField_iff M x).mp hmem σ hσ)

/-- Telescoping orbit sum identity `∑ j ∈ range n, (σ ^ j) (σ x - x) = (σ ^ n) x - x`. -/
theorem sum_range_pow_aut_sub (σ : Gal(L/K₀)) (n : ℕ) (x : L) :
    ∑ j ∈ Finset.range n, (σ ^ j) (σ x - x) = (σ ^ n) x - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    ring

/-- Iterated automorphism action expressed via the partial orbit sums of `σ x - x`. -/
theorem aut_pow_apply_eq_add_sum_range {σ : Gal(L/K₀)} {x a : L} (hx : σ x - x = a) (n : ℕ) :
    (σ ^ n) x = x + ∑ j ∈ Finset.range n, (σ ^ j) a := by
  have htel := sum_range_pow_aut_sub σ n x
  rw [hx] at htel
  linear_combination -htel

/-- If `σ x - x = c` and `σ c = c`, then `(σ ^ n) x = x + n * c` for every `n : ℕ`. -/
theorem aut_pow_apply_of_sub_eq_of_fix {σ : Gal(L/K₀)} {x c : L} (hx : σ x - x = c)
    (hc : σ c = c) (n : ℕ) :
    (σ ^ n) x = x + (n : L) * c := by
  have hpow (j : ℕ) : (σ ^ j) c = c := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hc]
  rw [aut_pow_apply_eq_add_sum_range hx n, Finset.sum_congr rfl fun j _ ↦ hpow j,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- If `σ x - x = 1`, then `(σ ^ n) x = x + n` for every `n : ℕ`. -/
theorem aut_pow_apply_of_sub_eq_one {σ : Gal(L/K₀)} {x : L} (hx : σ x - x = 1) (n : ℕ) :
    (σ ^ n) x = x + (n : L) := by
  simpa using aut_pow_apply_of_sub_eq_of_fix hx (map_one σ) n

/-- For prime `p`, if `σ x - x = 1`, then `(σ ^ c.val) x = x + ZMod.cast c` for every
`c : ZMod p`. -/
theorem aut_zmod_pow_apply_of_sub_eq_one {p : ℕ} [Fact p.Prime] {σ : Gal(L/K₀)}
    {x : L} (hx : σ x - x = 1) (c : ZMod p) :
    (σ ^ c.val) x = x + (ZMod.cast c : L) := by
  rw [aut_pow_apply_of_sub_eq_one hx c.val, ZMod.cast_eq_val]

/-- If `τ` and `σ` commute and `σ` fixes `τ x - x`, then `τ` fixes `σ x - x`. -/
theorem aut_sub_comm_of_comm {σ τ : Gal(L/K₀)} (hcomm : τ * σ = σ * τ) {x : L}
    (hfix : σ (τ x - x) = τ x - x) :
    τ (σ x - x) = σ x - x := by
  have h1 : τ (σ x) = (σ * τ) x := by rw [← AlgEquiv.mul_apply, hcomm]
  have h2 : σ (τ x) - σ x = τ x - x := by rw [← map_sub, hfix]
  rw [map_sub, h1, AlgEquiv.mul_apply]
  linear_combination h2

/-- Commutator difference formula: if `τ * σ = σ * τ * γ` where `γ x = x + d`, `d` is fixed by
both `σ` and `τ`, and `σ` fixes `τ x - x`, then `τ (σ x - x) - (σ x - x) = d`. -/
theorem aut_sub_aut_sub_of_mul_eq {σ τ γ : Gal(L/K₀)} (hrel : τ * σ = σ * τ * γ)
    {x d : L} (hγ : γ x = x + d) (hσd : σ d = d) (hτd : τ d = d)
    (hfix : σ (τ x - x) = τ x - x) :
    τ (σ x - x) - (σ x - x) = d := by
  have lhs_eq : (τ * σ) x = τ x + τ (σ x - x) := by
    rw [AlgEquiv.mul_apply, ← map_add, add_sub_cancel]
  have rhs_eq : (σ * τ * γ) x = σ x + (τ x - x) + d := by
    simp only [AlgEquiv.mul_apply, hγ, map_add, hτd, hσd]
    have h2 : σ (τ x) = σ x + (τ x - x) := by
      rw [← hfix, map_sub]
      ring
    rw [h2]
  have heq : τ x + τ (σ x - x) = σ x + (τ x - x) + d := by
    rw [← lhs_eq, hrel, rhs_eq]
  linear_combination heq

/-- In prime characteristic `p`, `(σ - 1)` commutes with the Artin–Schreier map `x ↦ x ^ p - x`. -/
theorem aut_sub_pow_sub_self (p : ℕ) [Fact p.Prime] [CharP L p] (σ : Gal(L/K₀)) (x : L) :
    σ (x ^ p - x) - (x ^ p - x) = (σ x - x) ^ p - (σ x - x) := by
  rw [map_sub, map_pow, sub_pow_char]
  ring

/-- In prime characteristic `p`, `x ↦ x ^ p - x` is `ZMod p`-linear via `ZMod.cast`. -/
theorem zmodCast_mul_pow_sub_self (p : ℕ) [Fact p.Prime] [CharP L p] (c : ZMod p) (x : L) :
    ((ZMod.cast c : L) * x) ^ p - (ZMod.cast c : L) * x = (ZMod.cast c : L) * (x ^ p - x) := by
  rw [mul_pow, ← ZMod.cast_pow' c p, ZMod.pow_card, mul_sub]

end FixedFieldAndDifferences

/-! ### 2. Cyclic Additive Hilbert's Theorem 90 and Ambient Fixed-Field Descent -/

section CyclicAdditiveHilbert90

private lemma orderOf_eq_finrank_of_zpowers_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {σ : Gal(E/F)} (hσ : Subgroup.zpowers σ = ⊤) :
    orderOf σ = Module.finrank F E := by
  rw [← Nat.card_zpowers, hσ, Subgroup.card_top, IsGalois.card_aut_eq_finrank]

/-- In a finite cyclic Galois extension `E / F` with `Subgroup.zpowers σ = ⊤`, the field trace of
`a : E` embeds into `E` as the orbit sum `∑ j ∈ Finset.range (Module.finrank F E), (σ ^ j) a`. -/
theorem algebraMap_trace_eq_sum_range_pow {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {σ : Gal(E/F)} (hσ : Subgroup.zpowers σ = ⊤)
    (a : E) :
    algebraMap F E (Algebra.trace F E a) =
      ∑ j ∈ Finset.range (Module.finrank F E), (σ ^ j) a := by
  classical
  have hg : ∀ τ : Gal(E/F), τ ∈ Subgroup.zpowers σ := fun τ ↦ hσ ▸ Subgroup.mem_top τ
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  rw [trace_eq_sum_automorphisms, ← orderOf_eq_finrank_of_zpowers_eq_top hσ, Finset.sum_range]
  exact (Fintype.sum_equiv ((finEquivZPowers hfin).trans (Equiv.subtypeUnivEquiv hg)) _ _
    fun j ↦ by simp [finEquivZPowers_apply]).symm

/-- **Cyclic additive Hilbert's Theorem 90**: in a finite Galois extension `E / F` whose Galois
group is generated by `σ`, an element `a : E` is of the form `σ b - b` if and only if
`Algebra.trace F E a = 0`. -/
theorem exists_aut_sub_eq_iff_trace_eq_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {σ : Gal(E/F)} (hσ : Subgroup.zpowers σ = ⊤)
    (a : E) :
    (∃ b : E, σ b - b = a) ↔ Algebra.trace F E a = 0 := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨b, rfl⟩
    rw [map_sub, Algebra.trace_eq_of_algEquiv, sub_self]
  · classical
    have hg : ∀ τ : Gal(E/F), τ ∈ Subgroup.zpowers σ := fun τ ↦ hσ ▸ Subgroup.mem_top τ
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    let S : ℕ → E := fun i ↦ ∑ j ∈ Finset.range i, (σ ^ j) a
    have hS_add (m n : ℕ) : S (m + n) = S m + (σ ^ m) (S n) := by
      simp only [S, Finset.sum_range_add, map_sum, pow_add, AlgEquiv.mul_apply]
    have hS_orderOf : S (orderOf σ) = 0 := by
      dsimp only [S]
      rw [orderOf_eq_finrank_of_zpowers_eq_top hσ, ← algebraMap_trace_eq_sum_range_pow hσ a,
        ha, map_zero]
    have hS_mod (i : ℕ) : S (i % orderOf σ) = S i := by
      conv_rhs => rw [← Nat.mod_add_div i (orderOf σ)]
      induction i / orderOf σ with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← add_assoc, hS_add, hS_orderOf, map_zero, add_zero, ih]
    let f : Gal(E/F) → E := fun τ ↦ S ((finEquivZPowers hfin).symm ⟨τ, hg τ⟩)
    have hf (i : ℕ) : f (σ ^ i) = S i := by
      simp only [f]
      rw [finEquivZPowers_symm_apply hfin i, hS_mod]
    have hcocycle : groupCohomology.IsCocycle₁ f := by
      intro τ₁ τ₂
      obtain ⟨m, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 (hg τ₁)
      obtain ⟨n, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 (hg τ₂)
      rw [← pow_add, hf, hf, hf, hS_add, AlgEquiv.smul_def, add_comm]
    obtain ⟨b, hb⟩ := TauCeti.isCoboundary₁_of_isCocycle₁_of_aut f hcocycle
    refine ⟨b, ?_⟩
    simpa only [AlgEquiv.smul_def, pow_one, S, Finset.sum_range_one, pow_zero,
      AlgEquiv.one_apply] using (hb σ).trans (hf 1)

/-- Cyclic additive Hilbert's Theorem 90 in terms of the explicit cyclic orbit sum. -/
theorem exists_aut_sub_eq_iff_sum_range_eq_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {σ : Gal(E/F)} (hσ : Subgroup.zpowers σ = ⊤)
    (a : E) :
    (∃ b : E, σ b - b = a) ↔ ∑ j ∈ Finset.range (Module.finrank F E), (σ ^ j) a = 0 := by
  rw [exists_aut_sub_eq_iff_trace_eq_zero hσ a, ← algebraMap_trace_eq_sum_range_pow hσ a,
    map_eq_zero_iff _ (algebraMap F E).injective]

private abbrev subquotientSubgroup {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [FiniteDimensional K₀ L] (N M : Subgroup Gal(L/K₀)) :
    Subgroup Gal(L/IntermediateField.fixedField M) :=
  (N.subgroupOf M).map (IntermediateField.subgroupEquivAlgEquiv M).toMonoidHom

private abbrev subquotientFixedField {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [FiniteDimensional K₀ L] (N M : Subgroup Gal(L/K₀)) :
    IntermediateField (IntermediateField.fixedField M) L :=
  IntermediateField.fixedField (subquotientSubgroup N M)

private theorem subquotientSubgroup_normal {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [FiniteDimensional K₀ L] {N M : Subgroup Gal(L/K₀)}
    (hNM : ∀ n ∈ N, ∀ m ∈ M, m * n * m⁻¹ ∈ N) :
    (subquotientSubgroup N M).Normal := by
  have hNM_sub : (N.subgroupOf M).Normal := ⟨fun n hn g ↦ hNM n.1 hn g.1 g.2⟩
  exact Subgroup.Normal.map hNM_sub
    (IntermediateField.subgroupEquivAlgEquiv M).toMonoidHom
    (IntermediateField.subgroupEquivAlgEquiv M).surjective

/-- Internal helper packaging the subquotient Galois extension `fixedField N / fixedField M` when
`N ≤ M ≤ Gal(L/K₀)` with `N` normal in `M` and `M = closure (insert σ N)`. -/
private theorem subquotient_galois_aux {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [FiniteDimensional K₀ L] {N M : Subgroup Gal(L/K₀)} (hNM_le : N ≤ M)
    (hNM : ∀ n ∈ N, ∀ m ∈ M, m * n * m⁻¹ ∈ N) {σ : Gal(L/K₀)} (hσM : σ ∈ M)
    (hM_gen : M = Subgroup.closure (insert σ (N : Set Gal(L/K₀)))) :
    let _ : (subquotientSubgroup N M).Normal := subquotientSubgroup_normal hNM
    ∃ σbar : Gal(subquotientFixedField N M / IntermediateField.fixedField M),
      (∀ x : L, x ∈ subquotientFixedField N M ↔ x ∈ IntermediateField.fixedField N) ∧
      (∀ x : subquotientFixedField N M, ((σbar x : subquotientFixedField N M) : L) = σ x) ∧
      Subgroup.zpowers σbar = ⊤ ∧
      Module.finrank (IntermediateField.fixedField M) (subquotientFixedField N M) =
        Nat.card M / Nat.card N := by
  let _ : (subquotientSubgroup N M).Normal := subquotientSubgroup_normal hNM
  dsimp only
  let K_M : IntermediateField K₀ L := IntermediateField.fixedField M
  let eM : M ≃* Gal(L/K_M) := IntermediateField.subgroupEquivAlgEquiv M
  let N' : Subgroup Gal(L/K_M) := subquotientSubgroup N M
  let F' : IntermediateField K_M L := subquotientFixedField N M
  let qEquiv : Gal(L/K_M) ⧸ N' ≃* Gal(F'/K_M) := IsGalois.normalAutEquivQuotient N'
  let σbar : Gal(F'/K_M) := qEquiv (QuotientGroup.mk (eM ⟨σ, hσM⟩))
  refine ⟨σbar, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [subquotientFixedField, IntermediateField.mem_fixedField_iff,
      subquotientSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Subgroup.mem_subgroupOf]
    exact ⟨fun h n hn ↦ h ⟨n, hNM_le hn⟩ hn, fun h m hm ↦ h m.1 hm⟩
  · intro x
    change ((IsGalois.normalAutEquivQuotient N' (QuotientGroup.mk (eM ⟨σ, hσM⟩)) x : F') : L) =
      σ x
    rw [IsGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes (eM ⟨σ, hσM⟩) F' x
  · have hcl : ∀ g ∈ Subgroup.closure (insert σ (N : Set Gal(L/K₀))),
        ∃ hmM : g ∈ M, (QuotientGroup.mk (s := N') (eM ⟨g, hmM⟩)) ∈
          Subgroup.zpowers (QuotientGroup.mk (s := N') (eM ⟨σ, hσM⟩)) := by
      intro g hg_cl
      induction hg_cl using Subgroup.closure_induction with
      | mem g hg =>
        rcases Set.mem_insert_iff.mp hg with rfl | hgN
        · exact ⟨hσM, Subgroup.mem_zpowers _⟩
        · refine ⟨hNM_le hgN, ?_⟩
          have h1 : (QuotientGroup.mk (s := N') (eM ⟨g, hNM_le hgN⟩)) = 1 :=
            (QuotientGroup.eq_one_iff (eM ⟨g, hNM_le hgN⟩)).mpr ⟨⟨g, hNM_le hgN⟩, hgN, rfl⟩
          rw [h1]
          exact one_mem _
      | one =>
        refine ⟨M.one_mem, ?_⟩
        have h1 : (⟨1, M.one_mem⟩ : M) = 1 := rfl
        rw [h1, map_one, QuotientGroup.mk_one]
        exact one_mem _
      | mul g₁ g₂ _ _ ih₁ ih₂ =>
        obtain ⟨hg₁, h₁⟩ := ih₁
        obtain ⟨hg₂, h₂⟩ := ih₂
        refine ⟨M.mul_mem hg₁ hg₂, ?_⟩
        have hmul : (⟨g₁ * g₂, M.mul_mem hg₁ hg₂⟩ : M) = ⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ := rfl
        rw [hmul, map_mul, QuotientGroup.mk_mul]
        exact mul_mem h₁ h₂
      | inv g₁ _ ih₁ =>
        obtain ⟨hg₁, h₁⟩ := ih₁
        refine ⟨M.inv_mem hg₁, ?_⟩
        have hinv : (⟨g₁⁻¹, M.inv_mem hg₁⟩ : M) = ⟨g₁, hg₁⟩⁻¹ := rfl
        rw [hinv, map_inv, QuotientGroup.mk_inv]
        exact inv_mem h₁
    rw [eq_top_iff]
    intro τ _
    obtain ⟨q, rfl⟩ := qEquiv.surjective τ
    obtain ⟨ρ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨g₀, hmM₀⟩, rfl⟩ := eM.surjective ρ
    obtain ⟨hmM, hmem_z⟩ := hcl g₀ (hM_gen ▸ hmM₀)
    have hsub : (⟨g₀, hmM⟩ : M) = ⟨g₀, hmM₀⟩ := Subtype.ext rfl
    rw [hsub] at hmem_z
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem_z
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hk]⟩
  · have hcard_N' : Nat.card N' = Nat.card N :=
      (Nat.card_congr (eM.subgroupMap (N.subgroupOf M)).symm.toEquiv).trans
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM_le).toEquiv)
    have hmul := Module.finrank_mul_finrank K_M F' L
    rw [IntermediateField.finrank_fixedField_eq_card N', hcard_N',
      IntermediateField.finrank_fixedField_eq_card M] at hmul
    exact Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' hmul

/-- **Ambient fixed-field cyclic additive Hilbert's Theorem 90**: given `N ≤ M ≤ Gal(L/K₀)` in a
finite field extension `L / K₀` with `N` normalized by `M` and `M = closure (insert σ N)`, any
`a ∈ fixedField N` whose cyclic orbit sum of length `Nat.card M / Nat.card N` under `σ` vanishes is
of the form `σ b - b` for some `b ∈ fixedField N`. -/
theorem exists_mem_fixedField_aut_sub_eq {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [FiniteDimensional K₀ L] {N M : Subgroup Gal(L/K₀)} (hNM_le : N ≤ M)
    (hNM : ∀ n ∈ N, ∀ m ∈ M, m * n * m⁻¹ ∈ N) {σ : Gal(L/K₀)} (hσM : σ ∈ M)
    (hM_gen : M = Subgroup.closure (insert σ (N : Set Gal(L/K₀))))
    {a : L} (ha : a ∈ IntermediateField.fixedField N)
    (hsum : ∑ j ∈ Finset.range (Nat.card M / Nat.card N), (σ ^ j) a = 0) :
    ∃ b ∈ IntermediateField.fixedField N, σ b - b = a := by
  let _ : (subquotientSubgroup N M).Normal := subquotientSubgroup_normal hNM
  obtain ⟨σbar, hmem_F', hσbar_apply, hσbar_gen, hfinrank⟩ :=
    subquotient_galois_aux hNM_le hNM hσM hM_gen
  let F' := subquotientFixedField N M
  let a' : F' := ⟨a, (hmem_F' a).mpr ha⟩
  have hpow_apply (j : ℕ) : (((σbar ^ j) a' : F') : L) = (σ ^ j) a := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, hσbar_apply, ih, pow_succ', AlgEquiv.mul_apply]
  have hsum_F' : ∑ j ∈ Finset.range (Module.finrank (IntermediateField.fixedField M) F'),
      (σbar ^ j) a' = 0 := by
    apply (IntermediateField.val F').injective
    rw [map_sum, map_zero, hfinrank]
    exact (Finset.sum_congr rfl fun j _ ↦ hpow_apply j).trans hsum
  obtain ⟨b', hb'⟩ := (exists_aut_sub_eq_iff_sum_range_eq_zero hσbar_gen a').mpr hsum_F'
  refine ⟨b'.1, (hmem_F' b'.1).mp b'.2, ?_⟩
  have hcoe := congrArg (IntermediateField.val F') hb'
  rw [map_sub, IntermediateField.coe_val, hσbar_apply b'] at hcoe
  exact hcoe

end CyclicAdditiveHilbert90

/-! ### 3. Cyclic Prime-Degree and Fixed-Field Artin–Schreier Generators -/

section ArtinSchreierGenerators

/-- Every cyclic Galois extension `E / F` of prime degree `p` in characteristic `p` with chosen
generator `σ : Gal(E/F)` admits an Artin–Schreier primitive element `x : E` satisfying
`σ x - x = 1` and `x ^ p - x = algebraMap F E β` for some `β : F`. -/
theorem exists_artinSchreier_gen_of_cyclic_prime {F E : Type*} [Field F] [Field E]
    [Algebra F E] {p : ℕ} [Fact p.Prime] [CharP F p] [IsGalois F E]
    (hdeg : Module.finrank F E = p) {σ : Gal(E/F)} (hσ : Subgroup.zpowers σ = ⊤) :
    ∃ (x : E) (β : F),
      F⟮x⟯ = ⊤ ∧ σ x - x = 1 ∧ x ^ p - x = algebraMap F E β ∧ x ∉ (⊥ : IntermediateField F E) := by
  have hfd : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (hdeg ▸ (Fact.out : p.Prime).pos)
  have hcharE : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have htr_one : Algebra.trace F E (1 : E) = 0 := by
    rw [← map_one (algebraMap F E), Algebra.trace_algebraMap, hdeg, nsmul_one, CharP.cast_eq_zero]
  obtain ⟨x, hx⟩ := (exists_aut_sub_eq_iff_trace_eq_zero hσ (1 : E)).mpr htr_one
  have hx_not_bot : x ∉ (⊥ : IntermediateField F E) := by
    intro hx_bot
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx_bot
    rw [← hy, σ.commutes, sub_self] at hx
    exact zero_ne_one hx
  have hsimple : IsSimpleOrder (IntermediateField F E) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F E (hdeg ▸ Fact.out)
  have htop : F⟮x⟯ = ⊤ := by
    rcases hsimple.eq_bot_or_eq_top F⟮x⟯ with hbot | htop
    · exact False.elim (hx_not_bot (hbot ▸ IntermediateField.mem_adjoin_simple_self F x))
    · exact htop
  have hfix_wp : σ (x ^ p - x) = x ^ p - x := by
    have hdiff := aut_sub_pow_sub_self p σ x
    rw [hx, one_pow, sub_self, sub_eq_zero] at hdiff
    exact hdiff
  have hwp_bot : x ^ p - x ∈ (⊥ : IntermediateField F E) := by
    rw [← IsGalois.fixedField_top, ← hσ, mem_fixedField_zpowers_iff]
    exact hfix_wp
  obtain ⟨β, hβ⟩ := IntermediateField.mem_bot.mp hwp_bot
  exact ⟨x, β, htop, hx, hβ.symm, hx_not_bot⟩

/-- **Ambient fixed-field Artin–Schreier generator existence**: given `N ≤ M ≤ Gal(L/K₀)` in a
finite characteristic-`p` field extension `L / K₀` with `N` normalized by `M`, `σ ∈ M`,
`M = closure (insert σ N)`, and `Nat.card M = p * Nat.card N`, there exists `x : L` generating
`fixedField N` over `fixedField M` with `σ x - x = 1`, fixed by `N`, and satisfying
`x ^ p - x ∈ fixedField M`. -/
theorem exists_fixedField_artinSchreier_gen {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [FiniteDimensional K₀ L] {p : ℕ} [Fact p.Prime] [CharP K₀ p]
    {N M : Subgroup Gal(L/K₀)} (hNM_le : N ≤ M)
    (hNM : ∀ n ∈ N, ∀ m ∈ M, m * n * m⁻¹ ∈ N) {σ : Gal(L/K₀)} (hσM : σ ∈ M)
    (hM_gen : M = Subgroup.closure (insert σ (N : Set Gal(L/K₀))))
    (hcard : Nat.card M = p * Nat.card N) :
    ∃ x : L,
      x ∈ IntermediateField.fixedField N ∧
      IntermediateField.fixedField M ⊔ K₀⟮x⟯ = IntermediateField.fixedField N ∧
      σ x - x = 1 ∧
      (∀ τ ∈ N, τ x = x) ∧
      x ^ p - x ∈ IntermediateField.fixedField M := by
  let _ : (subquotientSubgroup N M).Normal := subquotientSubgroup_normal hNM
  obtain ⟨σbar, hmem_F', hσbar_apply, hσbar_gen, hfinrank⟩ :=
    subquotient_galois_aux hNM_le hNM hσM hM_gen
  let K_M : IntermediateField K₀ L := IntermediateField.fixedField M
  let F' : IntermediateField K_M L := subquotientFixedField N M
  have hcharKM : CharP K_M p := charP_of_injective_algebraMap (algebraMap K₀ K_M).injective p
  have hdeg : Module.finrank K_M F' = p := by
    rw [hfinrank, hcard, Nat.mul_div_cancel _ Nat.card_pos]
  obtain ⟨x', β, hx'_top, hx'_aut, hx'_wp, -⟩ :=
    exists_artinSchreier_gen_of_cyclic_prime hdeg hσbar_gen
  let x : L := x'.1
  have hxN : x ∈ IntermediateField.fixedField N := (hmem_F' x).mp x'.2
  have hsup : IntermediateField.fixedField M ⊔ K₀⟮x⟯ = IntermediateField.fixedField N := by
    have hlift : K_M⟮x⟯ = F' := by
      have h := congrArg (IntermediateField.lift (F := F')) hx'_top
      rwa [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at h
    have hres := congrArg (IntermediateField.restrictScalars K₀) hlift
    rw [IntermediateField.restrictScalars_adjoin_eq_sup K₀ K_M {x}] at hres
    refine hres.trans ?_
    ext y
    exact hmem_F' y
  have hσx : σ x - x = 1 := by
    have hcoe := congrArg (IntermediateField.val F') hx'_aut
    rw [map_sub, map_one, IntermediateField.coe_val, hσbar_apply x'] at hcoe
    exact hcoe
  have hτx : ∀ τ ∈ N, τ x = x := (IntermediateField.mem_fixedField_iff N x).mp hxN
  have hwp : x ^ p - x ∈ IntermediateField.fixedField M := by
    have hcoe := congrArg (IntermediateField.val F') hx'_wp
    have hval : IntermediateField.val F' (algebraMap K_M F' β) = β.1 := rfl
    change x ^ p - x ∈ K_M
    have hx_eq : x ^ p - x = IntermediateField.val F' (x' ^ p - x') := rfl
    rw [hx_eq, hcoe, hval]
    exact β.2
  exact ⟨x, hxN, hsup, hσx, hτx, hwp⟩

/-- Gauge-shifting a generator `x` by `k ∈ F` preserves the compositum `F ⊔ K₀⟮x⟯`. -/
theorem sup_adjoin_simple_sub_of_mem {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {F : IntermediateField K₀ L} (x : L) {k : L} (hk : k ∈ F) :
    F ⊔ K₀⟮x - k⟯ = F ⊔ K₀⟮x⟯ := by
  have hsub : x ∈ F ⊔ K₀⟮x⟯ :=
    (le_sup_right : K₀⟮x⟯ ≤ F ⊔ K₀⟮x⟯) (IntermediateField.mem_adjoin_simple_self K₀ x)
  have hk_r : k ∈ F ⊔ K₀⟮x⟯ := (le_sup_left : F ≤ F ⊔ K₀⟮x⟯) hk
  have hsub' : x - k ∈ F ⊔ K₀⟮x - k⟯ :=
    (le_sup_right : K₀⟮x - k⟯ ≤ F ⊔ K₀⟮x - k⟯)
      (IntermediateField.mem_adjoin_simple_self K₀ (x - k))
  have hk_l : k ∈ F ⊔ K₀⟮x - k⟯ := (le_sup_left : F ≤ F ⊔ K₀⟮x - k⟯) hk
  apply le_antisymm
  · exact sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.mpr
      ((F ⊔ K₀⟮x⟯).sub_mem hsub hk_r))
  · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.mpr ?_)
    have hmem := (F ⊔ K₀⟮x - k⟯).add_mem hsub' hk_l
    rwa [sub_add_cancel] at hmem

/-- Gauge-shifting a generator `x` by adding `k ∈ F` preserves the compositum `F ⊔ K₀⟮x⟯`. -/
theorem sup_adjoin_simple_add_of_mem {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {F : IntermediateField K₀ L} (x : L) {k : L} (hk : k ∈ F) :
    F ⊔ K₀⟮x + k⟯ = F ⊔ K₀⟮x⟯ := by
  simpa [sub_neg_eq_add] using sup_adjoin_simple_sub_of_mem x (F.neg_mem hk)

end ArtinSchreierGenerators

/-! ### 4. Single-Step Artin–Schreier Compositum Bounds and Automorphisms -/

section SingleStepCompositum

variable {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]

/-- Internal helper converting `x ^ p - x ∈ F` into a root of `Polynomial.artinSchreier p`. -/
private lemma aeval_artinSchreier_of_pow_sub_mem {p : ℕ} (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    aeval x (Polynomial.artinSchreier p (⟨x ^ p - x, hx⟩ : F)) = 0 := by
  rw [Polynomial.aeval_artinSchreier_eq_zero_iff]
  rfl

/-- Internal helper equating membership in `(⊥ : IntermediateField F L)` with membership in `F`. -/
private lemma mem_bot_over_intermediateField_iff (F : IntermediateField K₀ L) (x : L) :
    x ∈ (⊥ : IntermediateField F L) ↔ x ∈ F := by
  rw [← IntermediateField.mem_restrictScalars K₀, IntermediateField.restrictScalars_bot_eq_self]

/-- Internal `F`-algebra equivalence between `F⟮x⟯` and `↥(F ⊔ K₀⟮x⟯)` via
`IntermediateField.inclusion le_sup_left`. -/
private noncomputable def adjoinEquivSupAdjoin (F : IntermediateField K₀ L) (x : L) :
    let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
    ↥(F⟮x⟯) ≃ₐ[F] ↥(F ⊔ K₀⟮x⟯) :=
  let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
  have hcarrier : ∀ y : L, y ∈ F⟮x⟯ ↔ y ∈ F ⊔ K₀⟮x⟯ := fun y ↦ by
    rw [← IntermediateField.mem_restrictScalars K₀,
      IntermediateField.restrictScalars_adjoin_eq_sup K₀ F {x}]
  { toFun := fun y ↦ ⟨y.1, (hcarrier y.1).mp y.2⟩
    invFun := fun y ↦ ⟨y.1, (hcarrier y.1).mpr y.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

/-- Internal `K₀`-algebra equivalence between `↥(F⟮x⟯)` and `↥(F ⊔ K₀⟮x⟯)`. -/
private noncomputable def adjoinEquivSupAdjoinBase (F : IntermediateField K₀ L) (x : L) :
    ↥(F⟮x⟯) ≃ₐ[K₀] ↥(F ⊔ K₀⟮x⟯) :=
  have hcarrier : ∀ y : L, y ∈ F⟮x⟯ ↔ y ∈ F ⊔ K₀⟮x⟯ := fun y ↦ by
    rw [← IntermediateField.mem_restrictScalars K₀,
      IntermediateField.restrictScalars_adjoin_eq_sup K₀ F {x}]
  { toFun := fun y ↦ ⟨y.1, (hcarrier y.1).mp y.2⟩
    invFun := fun y ↦ ⟨y.1, (hcarrier y.1).mpr y.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

/-- Viewing `x` inside `E := ↥(F ⊔ K₀⟮x⟯)` generates `E` as a simple extension over `F`. -/
theorem adjoin_simple_sup_eq_top (F : IntermediateField K₀ L) (x : L) :
    let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
    (F⟮(⟨x, (le_sup_right : K₀⟮x⟯ ≤ F ⊔ K₀⟮x⟯)
      (IntermediateField.mem_adjoin_simple_self K₀ x)⟩ :
      ↥(F ⊔ K₀⟮x⟯))⟯ : IntermediateField F ↥(F ⊔ K₀⟮x⟯)) = ⊤ := by
  let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
  dsimp only
  let e := adjoinEquivSupAdjoin F x
  have hgen := IntermediateField.adjoin_adjoinSimple_gen_eq_top (F := F) x
  have hmap := congrArg (IntermediateField.map e.toAlgHom) hgen
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hmap
  have htop_map : (⊤ : IntermediateField F ↥(F⟮x⟯)).map e.toAlgHom = ⊤ := by
    rw [← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top]
  exact hmap.trans htop_map

/-- If `F ⊔ K₀⟮x⟯ = ⊤`, then `x` generates `L` as a simple extension over `F`. -/
theorem adjoin_top_of_sup_adjoin_eq_top (F : IntermediateField K₀ L) {x : L}
    (htop : F ⊔ K₀⟮x⟯ = ⊤) :
    (F⟮x⟯ : IntermediateField F L) = ⊤ :=
  IntermediateField.restrictScalars_injective K₀ <| by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup K₀ F {x},
      IntermediateField.restrictScalars_top, htop]

variable {p : ℕ} [Fact p.Prime] [CharP K₀ p]

omit [CharP K₀ p] in
/-- If `x ^ p - x ∈ F`, then `F⟮x⟯` is finite-dimensional over `F`. -/
theorem finiteDimensional_adjoin_of_pow_sub_mem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    FiniteDimensional F ↥(F⟮x⟯) :=
  IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
    (Fact.out : p.Prime).one_lt (aeval_artinSchreier_of_pow_sub_mem F hx)

omit [Fact p.Prime] in
/-- If `x ^ p - x ∈ F`, then `F⟮x⟯` is Galois over `F`. -/
theorem isGalois_adjoin_of_pow_sub_mem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    IsGalois F ↥(F⟮x⟯) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K₀ F).injective p
  exact IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p
    (aeval_artinSchreier_of_pow_sub_mem F hx)

/-- If `x ^ p - x ∈ F`, then `Module.finrank F ↥(F⟮x⟯) ≤ p`. -/
theorem finrank_adjoin_le_of_pow_sub_mem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    Module.finrank F ↥(F⟮x⟯) ≤ p := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K₀ F).injective p
  by_cases hxF : x ∈ F
  · have hbot : (F⟮x⟯ : IntermediateField F L) = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr
        ((mem_bot_over_intermediateField_iff F x).mpr hxF)
    rw [hbot, IntermediateField.finrank_bot]
    exact (Fact.out : p.Prime).one_lt.le
  · have hnot : x ∉ (⊥ : IntermediateField F L) :=
      fun h ↦ hxF ((mem_bot_over_intermediateField_iff F x).mp h)
    rw [IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p
      (aeval_artinSchreier_of_pow_sub_mem F hx) hnot]

/-- Under `x ^ p - x ∈ F`, `Module.finrank F ↥(F⟮x⟯) = p` holds if and only if `x ∉ F`. -/
theorem finrank_adjoin_eq_iff_notMem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    Module.finrank F ↥(F⟮x⟯) = p ↔ x ∉ F := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K₀ F).injective p
  refine ⟨fun hdeg hxF ↦ ?_, fun hxF ↦ ?_⟩
  · have hbot : (F⟮x⟯ : IntermediateField F L) = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr
        ((mem_bot_over_intermediateField_iff F x).mpr hxF)
    rw [hbot, IntermediateField.finrank_bot] at hdeg
    exact (Fact.out : p.Prime).ne_one hdeg.symm
  · exact IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p
      (aeval_artinSchreier_of_pow_sub_mem F hx)
      (fun h ↦ hxF ((mem_bot_over_intermediateField_iff F x).mp h))

omit [CharP K₀ p] in
/-- Single-step finiteness: if `x ^ p - x ∈ F`, then `F ⊔ K₀⟮x⟯` is finite-dimensional over `F`
via `IntermediateField.inclusion le_sup_left`. -/
theorem finiteDimensional_sup_adjoin_of_pow_sub_mem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
    FiniteDimensional F ↥(F ⊔ K₀⟮x⟯) := by
  let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
  dsimp only
  have hfd := finiteDimensional_adjoin_of_pow_sub_mem F hx
  exact Module.Finite.equiv (adjoinEquivSupAdjoin F x).toLinearEquiv

omit [Fact p.Prime] in
/-- Single-step Galoisness: if `x ^ p - x ∈ F`, then `F ⊔ K₀⟮x⟯` is Galois over `F` via
`IntermediateField.inclusion le_sup_left`. -/
theorem isGalois_sup_adjoin_of_pow_sub_mem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
    IsGalois F ↥(F ⊔ K₀⟮x⟯) := by
  let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
  dsimp only
  have hgal := isGalois_adjoin_of_pow_sub_mem F hx
  exact IsGalois.of_algEquiv (adjoinEquivSupAdjoin F x)

/-- Single-step degree upper bound: if `x ^ p - x ∈ F`, then `Module.finrank F ↥(F ⊔ K₀⟮x⟯) ≤ p`. -/
theorem finrank_sup_adjoin_le_of_pow_sub_mem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
    Module.finrank F ↥(F ⊔ K₀⟮x⟯) ≤ p := by
  let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
  dsimp only
  rw [← (adjoinEquivSupAdjoin F x).toLinearEquiv.finrank_eq]
  exact finrank_adjoin_le_of_pow_sub_mem F hx

/-- Single-step degree equality characterization: under `x ^ p - x ∈ F`,
`Module.finrank F ↥(F ⊔ K₀⟮x⟯) = p` holds if and only if `x ∉ F`. -/
theorem finrank_sup_adjoin_eq_iff_notMem (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) :
    let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
    Module.finrank F ↥(F ⊔ K₀⟮x⟯) = p ↔ x ∉ F := by
  let _ : Algebra F ↥(F ⊔ K₀⟮x⟯) := (IntermediateField.inclusion le_sup_left).toAlgebra
  dsimp only
  rw [← (adjoinEquivSupAdjoin F x).toLinearEquiv.finrank_eq]
  exact finrank_adjoin_eq_iff_notMem F hx

omit [CharP K₀ p] in
/-- Over `[FiniteDimensional K₀ F]`, adjoining `x` with `x ^ p - x ∈ F` keeps `F ⊔ K₀⟮x⟯`
finite-dimensional over `K₀`. -/
theorem finiteDimensional_sup_adjoin_of_finiteDimensional (F : IntermediateField K₀ L)
    [FiniteDimensional K₀ F] {x : L} (hx : x ^ p - x ∈ F) :
    FiniteDimensional K₀ ↥(F ⊔ K₀⟮x⟯) := by
  have : FiniteDimensional F ↥(F⟮x⟯) := finiteDimensional_adjoin_of_pow_sub_mem F hx
  have : FiniteDimensional K₀ ↥(F⟮x⟯) := Module.Finite.trans F ↥(F⟮x⟯)
  exact Module.Finite.equiv (adjoinEquivSupAdjoinBase F x).toLinearEquiv

/-- Over `[FiniteDimensional K₀ F]`, if `x ^ p - x ∈ F`, then
`Module.finrank K₀ ↥(F ⊔ K₀⟮x⟯) ≤ Module.finrank K₀ F * p`. -/
theorem finrank_sup_adjoin_le_mul (F : IntermediateField K₀ L) [FiniteDimensional K₀ F]
    {x : L} (hx : x ^ p - x ∈ F) :
    Module.finrank K₀ ↥(F ⊔ K₀⟮x⟯) ≤ Module.finrank K₀ F * p := by
  rw [← (adjoinEquivSupAdjoinBase F x).toLinearEquiv.finrank_eq,
    ← Module.finrank_mul_finrank K₀ F ↥(F⟮x⟯)]
  exact Nat.mul_le_mul_left _ (finrank_adjoin_le_of_pow_sub_mem F hx)

/-- Over `[FiniteDimensional K₀ F]`, if `x ^ p - x ∈ F` and `x ∉ F`, then
`Module.finrank K₀ ↥(F ⊔ K₀⟮x⟯) = Module.finrank K₀ F * p`. -/
theorem finrank_sup_adjoin_eq_mul_of_notMem (F : IntermediateField K₀ L) [FiniteDimensional K₀ F]
    {x : L} (hx : x ^ p - x ∈ F) (hxF : x ∉ F) :
    Module.finrank K₀ ↥(F ⊔ K₀⟮x⟯) = Module.finrank K₀ F * p := by
  rw [← (adjoinEquivSupAdjoinBase F x).toLinearEquiv.finrank_eq,
    ← Module.finrank_mul_finrank K₀ F ↥(F⟮x⟯),
    (finrank_adjoin_eq_iff_notMem F hx).mpr hxF]

/-- If `x ^ p - x ∈ F`, `x ∉ F`, and `F ⊔ K₀⟮x⟯ = ⊤`, then `L / F` is Galois and there exists a
`K₀`-automorphism `σ : Gal(L/K₀)` fixing `F` pointwise and sending `x ↦ x + 1`. -/
theorem exists_aut_fixing_of_sup_adjoin_eq_top (F : IntermediateField K₀ L) {x : L}
    (hx : x ^ p - x ∈ F) (hxF : x ∉ F) (htop : F ⊔ K₀⟮x⟯ = ⊤) :
    IsGalois F L ∧ ∃ σ : Gal(L/K₀), (∀ y ∈ F, σ y = y) ∧ σ x = x + 1 := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K₀ F).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  let u : F := ⟨x ^ p - x, hx⟩
  have hy : x ^ p - x = algebraMap F L u := rfl
  have hgen : (F⟮x⟯ : IntermediateField F L) = ⊤ := adjoin_top_of_sup_adjoin_eq_top F htop
  have hgal : IsGalois F L := TauCeti.ArtinSchreier.isGalois hy hgen
  have hu : ∀ w : F, w ^ p - w ≠ u := by
    intro w hw
    have hθ : aeval x (Polynomial.artinSchreier p u) = 0 := aeval_artinSchreier_of_pow_sub_mem F hx
    have hw_root : aeval (algebraMap F L w) (Polynomial.artinSchreier p u) = 0 := by
      rw [Polynomial.aeval_artinSchreier_eq_zero_iff, ← map_pow, ← map_sub, hw]
    obtain ⟨c, hc⟩ :=
      (Polynomial.aeval_artinSchreier_eq_zero_iff_exists_zmod p hw_root x).mp hθ
    apply hxF
    rw [hc, ← ZMod.natCast_val c]
    exact F.add_mem w.2 (F.natCast_mem c.val)
  let σF : Gal(L/F) := (TauCeti.ArtinSchreier.autEquivZmod hy hgen hu).symm (.ofAdd 1)
  have hσFx : σF x = x + 1 := by
    have h := TauCeti.ArtinSchreier.autEquivZmod_symm_apply hy hgen hu (.ofAdd 1)
    rwa [toAdd_ofAdd, ZMod.cast_one (h := dvd_rfl)] at h
  exact ⟨hgal, σF.restrictScalars K₀, fun y hyF ↦ σF.commutes ⟨y, hyF⟩, hσFx⟩

end SingleStepCompositum

/-! ### 5. Iterated Artin–Schreier Towers, Extensionality, and Galois Group Generation -/

section IteratedTowers

/-- Two-element adjoin expressed as the supremum of simple extensions. -/
theorem sup_adjoin_two_eq_adjoin {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (x₁ x₂ : L) :
    K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ = IntermediateField.adjoin K₀ {x₁, x₂} := by
  rw [← IntermediateField.adjoin_union, Set.singleton_union]

/-- Three-element iterated compositum `K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯` equals
`IntermediateField.adjoin K₀ {x₁, x₂, x₃}`. -/
theorem sup_adjoin_three_eq_adjoin {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (x₁ x₂ x₃ : L) :
    K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = IntermediateField.adjoin K₀ {x₁, x₂, x₃} := by
  rw [sup_assoc, sup_adjoin_two_eq_adjoin x₂ x₃, ← IntermediateField.adjoin_union,
    Set.singleton_union]

/-- Four-element iterated compositum `K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯` equals
`IntermediateField.adjoin K₀ {x₁, x₂, x₃, x₄}`. -/
theorem sup_adjoin_four_eq_adjoin {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (x₁ x₂ x₃ x₄ : L) :
    K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ = IntermediateField.adjoin K₀ {x₁, x₂, x₃, x₄} := by
  have hassoc :
      K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ = K₀⟮x₁⟯ ⊔ (K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯) := by
    ac_rfl
  rw [hassoc, sup_adjoin_three_eq_adjoin x₂ x₃ x₄, ← IntermediateField.adjoin_union,
    Set.singleton_union]

private lemma eq_of_le_of_mul_eq {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hpos : 0 < A * B)
    (hmul : a * b = A * B) : a = A ∧ b = B := by
  have hA : 0 < A := Nat.pos_of_mul_pos_right hpos
  have hB : 0 < B := Nat.pos_of_mul_pos_left hpos
  exact ⟨by nlinarith, by nlinarith⟩

private lemma eq_of_le_of_mul_eq_pow_three {p d₁ d₂ d₃ : ℕ} (hp : 0 < p)
    (h₁ : d₁ ≤ p) (h₂ : d₂ ≤ p) (h₃ : d₃ ≤ p) (hmul : d₁ * d₂ * d₃ = p ^ 3) :
    d₁ = p ∧ d₂ = p ∧ d₃ = p := by
  have hp3 : d₁ * d₂ * d₃ = (p * p) * p := by linear_combination hmul
  obtain ⟨h12, hd3⟩ := eq_of_le_of_mul_eq (Nat.mul_le_mul h₁ h₂) h₃ (by positivity) hp3
  obtain ⟨hd1, hd2⟩ := eq_of_le_of_mul_eq h₁ h₂ (by positivity) h12
  exact ⟨hd1, hd2, hd3⟩

private lemma eq_of_le_of_mul_eq_pow_four {p d₁ d₂ d₃ d₄ : ℕ} (hp : 0 < p)
    (h₁ : d₁ ≤ p) (h₂ : d₂ ≤ p) (h₃ : d₃ ≤ p) (h₄ : d₄ ≤ p)
    (hmul : d₁ * d₂ * d₃ * d₄ = p ^ 4) :
    d₁ = p ∧ d₂ = p ∧ d₃ = p ∧ d₄ = p := by
  have hp4 : (d₁ * d₂ * d₃) * d₄ = p ^ 3 * p := by linear_combination hmul
  have h123_le : d₁ * d₂ * d₃ ≤ p ^ 3 := by
    simpa [pow_succ, pow_zero, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  obtain ⟨h123, hd4⟩ := eq_of_le_of_mul_eq h123_le h₄ (by positivity) hp4
  obtain ⟨hd1, hd2, hd3⟩ := eq_of_le_of_mul_eq_pow_three hp h₁ h₂ h₃ h123
  exact ⟨hd1, hd2, hd3, hd4⟩

private lemma finrank_sup_adjoin_eq_mul_adjoin {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (F : IntermediateField K₀ L) (x : L) :
    Module.finrank K₀ ↥(F ⊔ K₀⟮x⟯) = Module.finrank K₀ ↥F * Module.finrank F ↥(F⟮x⟯) := by
  rw [← (adjoinEquivSupAdjoinBase F x).toLinearEquiv.finrank_eq]
  exact (Module.finrank_mul_finrank K₀ F ↥(F⟮x⟯)).symm

private lemma finrank_adjoin_base_le {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [Fact p.Prime] [CharP K₀ p] {x₁ : L}
    (hx₁ : x₁ ^ p - x₁ ∈ (⊥ : IntermediateField K₀ L)) :
    Module.finrank K₀ ↥K₀⟮x₁⟯ ≤ p := by
  have h := finrank_sup_adjoin_le_mul (⊥ : IntermediateField K₀ L) hx₁
  rwa [bot_sup_eq, IntermediateField.finrank_bot, one_mul] at h

private lemma notMem_bot_of_finrank_adjoin_eq_prime {K₀ L : Type*} [Field K₀] [Field L]
    [Algebra K₀ L] {p : ℕ} [Fact p.Prime] {x₁ : L} (hd1 : Module.finrank K₀ ↥K₀⟮x₁⟯ = p) :
    x₁ ∉ (⊥ : IntermediateField K₀ L) := fun hmem ↦ by
  rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr hmem, IntermediateField.finrank_bot] at hd1
  exact (Fact.out : p.Prime).ne_one hd1.symm

/-- **Three-step Artin–Schreier tower degree splitting**: if `K₁ = K₀⟮x₁⟯`, `K₂ = K₁ ⊔ K₀⟮x₂⟯`,
and `K₃ = K₂ ⊔ K₀⟮x₃⟯ = ⊤` satisfy `x₁ ^ p - x₁ ∈ ⊥`, `x₂ ^ p - x₂ ∈ K₁`, `x₃ ^ p - x₃ ∈ K₂`,
and `Module.finrank K₀ L = p ^ 3`, then `L / K₀` is finite-dimensional, each `xᵢ` is outside the
preceding layer, `[K₁ : K₀] = p`, and `[K₂ : K₀] = p ^ 2`. -/
theorem artinSchreierTower3_finrank_and_notMem {K₀ L : Type*} [Field K₀] [Field L]
    [Algebra K₀ L] {p : ℕ} [Fact p.Prime] [CharP K₀ p] {x₁ x₂ x₃ : L}
    (hx₁ : x₁ ^ p - x₁ ∈ (⊥ : IntermediateField K₀ L))
    (hx₂ : x₂ ^ p - x₂ ∈ K₀⟮x₁⟯)
    (hx₃ : x₃ ^ p - x₃ ∈ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯)
    (htop : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ = ⊤)
    (hdeg : Module.finrank K₀ L = p ^ 3) :
    FiniteDimensional K₀ L ∧
      x₁ ∉ (⊥ : IntermediateField K₀ L) ∧
      x₂ ∉ K₀⟮x₁⟯ ∧
      x₃ ∉ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ∧
      Module.finrank K₀ ↥K₀⟮x₁⟯ = p ∧
      Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯) = p ^ 2 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hfd : FiniteDimensional K₀ L :=
    FiniteDimensional.of_finrank_pos (hdeg ▸ pow_pos hp_pos 3)
  let K₁ : IntermediateField K₀ L := K₀⟮x₁⟯
  let K₂ : IntermediateField K₀ L := K₁ ⊔ K₀⟮x₂⟯
  have hfin_K₂ := finrank_sup_adjoin_eq_mul_adjoin K₁ x₂
  have hfin_K₃ := finrank_sup_adjoin_eq_mul_adjoin K₂ x₃
  have hK₃_deg : Module.finrank K₀ ↥(K₂ ⊔ K₀⟮x₃⟯) = p ^ 3 := by
    change Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯) = p ^ 3
    rw [htop, IntermediateField.finrank_top', hdeg]
  rw [hfin_K₂] at hfin_K₃
  obtain ⟨hd1, hd2, hd3⟩ := eq_of_le_of_mul_eq_pow_three hp_pos (finrank_adjoin_base_le hx₁)
    (finrank_adjoin_le_of_pow_sub_mem K₁ hx₂) (finrank_adjoin_le_of_pow_sub_mem K₂ hx₃)
    (hfin_K₃.symm.trans hK₃_deg)
  exact ⟨hfd, notMem_bot_of_finrank_adjoin_eq_prime hd1,
    (finrank_adjoin_eq_iff_notMem K₁ hx₂).mp hd2,
    (finrank_adjoin_eq_iff_notMem K₂ hx₃).mp hd3, hd1, by rw [hfin_K₂, hd1, hd2, sq]⟩

/-- **Four-step Artin–Schreier tower degree splitting**: if `K₁ = K₀⟮x₁⟯`, `K₂ = K₁ ⊔ K₀⟮x₂⟯`,
`K₃ = K₂ ⊔ K₀⟮x₃⟯`, and `K₄ = K₃ ⊔ K₀⟮x₄⟯ = ⊤` satisfy `x₁ ^ p - x₁ ∈ ⊥`, `x₂ ^ p - x₂ ∈ K₁`,
`x₃ ^ p - x₃ ∈ K₂`, `x₄ ^ p - x₄ ∈ K₃`, and `Module.finrank K₀ L = p ^ 4`, then `L / K₀` is
finite-dimensional, each `xᵢ` is outside the preceding layer, and `[Kᵢ : K₀] = p ^ i` for
`i = 1, 2, 3`. -/
theorem artinSchreierTower4_finrank_and_notMem {K₀ L : Type*} [Field K₀] [Field L]
    [Algebra K₀ L] {p : ℕ} [Fact p.Prime] [CharP K₀ p] {x₁ x₂ x₃ x₄ : L}
    (hx₁ : x₁ ^ p - x₁ ∈ (⊥ : IntermediateField K₀ L))
    (hx₂ : x₂ ^ p - x₂ ∈ K₀⟮x₁⟯)
    (hx₃ : x₃ ^ p - x₃ ∈ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯)
    (hx₄ : x₄ ^ p - x₄ ∈ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯)
    (htop : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ = ⊤)
    (hdeg : Module.finrank K₀ L = p ^ 4) :
    FiniteDimensional K₀ L ∧
      x₁ ∉ (⊥ : IntermediateField K₀ L) ∧
      x₂ ∉ K₀⟮x₁⟯ ∧
      x₃ ∉ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ∧
      x₄ ∉ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ∧
      Module.finrank K₀ ↥K₀⟮x₁⟯ = p ∧
      Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯) = p ^ 2 ∧
      Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯) = p ^ 3 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hfd : FiniteDimensional K₀ L :=
    FiniteDimensional.of_finrank_pos (hdeg ▸ pow_pos hp_pos 4)
  let K₁ : IntermediateField K₀ L := K₀⟮x₁⟯
  let K₂ : IntermediateField K₀ L := K₁ ⊔ K₀⟮x₂⟯
  let K₃ : IntermediateField K₀ L := K₂ ⊔ K₀⟮x₃⟯
  have hfin_K₂ := finrank_sup_adjoin_eq_mul_adjoin K₁ x₂
  have hfin_K₃ := finrank_sup_adjoin_eq_mul_adjoin K₂ x₃
  have hfin_K₄ := finrank_sup_adjoin_eq_mul_adjoin K₃ x₄
  have hK₄_deg : Module.finrank K₀ ↥(K₃ ⊔ K₀⟮x₄⟯) = p ^ 4 := by
    change Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯) = p ^ 4
    rw [htop, IntermediateField.finrank_top', hdeg]
  have hprod :
      Module.finrank K₀ ↥K₁ * Module.finrank K₁ ↥(K₁⟮x₂⟯) * Module.finrank K₂ ↥(K₂⟮x₃⟯) *
        Module.finrank K₃ ↥(K₃⟮x₄⟯) = p ^ 4 := by
    rw [← hfin_K₂, ← hfin_K₃, ← hfin_K₄, hK₄_deg]
  obtain ⟨hd1, hd2, hd3, hd4⟩ := eq_of_le_of_mul_eq_pow_four hp_pos (finrank_adjoin_base_le hx₁)
    (finrank_adjoin_le_of_pow_sub_mem K₁ hx₂) (finrank_adjoin_le_of_pow_sub_mem K₂ hx₃)
    (finrank_adjoin_le_of_pow_sub_mem K₃ hx₄) hprod
  have hK₂_deg : Module.finrank K₀ ↥K₂ = p ^ 2 := by rw [hfin_K₂, hd1, hd2, sq]
  have hK₃_deg : Module.finrank K₀ ↥K₃ = p ^ 3 := by rw [hfin_K₃, hK₂_deg, hd3]; ring
  exact ⟨hfd, notMem_bot_of_finrank_adjoin_eq_prime hd1,
    (finrank_adjoin_eq_iff_notMem K₁ hx₂).mp hd2,
    (finrank_adjoin_eq_iff_notMem K₂ hx₃).mp hd3,
    (finrank_adjoin_eq_iff_notMem K₃ hx₄).mp hd4, hd1, hK₂_deg, hK₃_deg⟩

/-- Two `K₀`-algebra homomorphisms out of `L` agree if `IntermediateField.adjoin K₀ S = ⊤` and
they agree on every generator in `S`. -/
theorem algHom_ext_of_adjoin_eq_top {K₀ L M : Type*} [Field K₀] [Field L] [Field M]
    [Algebra K₀ L] [Algebra K₀ M] {S : Set L} (htop : IntermediateField.adjoin K₀ S = ⊤)
    {f g : L →ₐ[K₀] M} (h : ∀ x ∈ S, f x = g x) :
    f = g := by
  ext y
  have hy : y ∈ IntermediateField.adjoin K₀ S := htop.symm ▸ IntermediateField.mem_top
  exact IntermediateField.adjoin_induction K₀ h
    (fun c ↦ by rw [f.commutes, g.commutes])
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun a _ ha ↦ by rw [map_inv₀, map_inv₀, ha])
    (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb]) hy

/-- Two `K₀`-automorphisms of `L` agree if `IntermediateField.adjoin K₀ S = ⊤` and they agree on
every generator in `S`. -/
theorem algEquiv_ext_of_adjoin_eq_top {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {S : Set L} (htop : IntermediateField.adjoin K₀ S = ⊤) {f g : Gal(L/K₀)}
    (h : ∀ x ∈ S, f x = g x) :
    f = g :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext_of_adjoin_eq_top htop h)

/-- Automorphism extensionality on two field generators `x₁, x₂`. -/
theorem algEquiv_ext_of_adjoin_two {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {x₁ x₂ : L} (htop : IntermediateField.adjoin K₀ {x₁, x₂} = ⊤)
    {f g : Gal(L/K₀)} (h₁ : f x₁ = g x₁) (h₂ : f x₂ = g x₂) :
    f = g := by
  refine algEquiv_ext_of_adjoin_eq_top htop ?_
  rintro x (rfl | rfl)
  · exact h₁
  · exact h₂

/-- Automorphism extensionality on three field generators `x₁, x₂, x₃`. -/
theorem algEquiv_ext_of_adjoin_three {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {x₁ x₂ x₃ : L} (htop : IntermediateField.adjoin K₀ {x₁, x₂, x₃} = ⊤)
    {f g : Gal(L/K₀)} (h₁ : f x₁ = g x₁) (h₂ : f x₂ = g x₂) (h₃ : f x₃ = g x₃) :
    f = g := by
  refine algEquiv_ext_of_adjoin_eq_top htop ?_
  rintro x (rfl | rfl | rfl)
  · exact h₁
  · exact h₂
  · exact h₃

/-- Automorphism extensionality on four field generators `x₁, x₂, x₃, x₄`. -/
theorem algEquiv_ext_of_adjoin_four {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {x₁ x₂ x₃ x₄ : L} (htop : IntermediateField.adjoin K₀ {x₁, x₂, x₃, x₄} = ⊤)
    {f g : Gal(L/K₀)} (h₁ : f x₁ = g x₁) (h₂ : f x₂ = g x₂) (h₃ : f x₃ = g x₃)
    (h₄ : f x₄ = g x₄) :
    f = g := by
  refine algEquiv_ext_of_adjoin_eq_top htop ?_
  rintro x (rfl | rfl | rfl | rfl)
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- For any finite field extension `L / K₀`, `Nat.card Gal(L/K₀)` divides `Module.finrank K₀ L`. -/
theorem card_aut_dvd_finrank {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [FiniteDimensional K₀ L] :
    Nat.card Gal(L/K₀) ∣ Module.finrank K₀ L := by
  use Module.finrank K₀ (IntermediateField.fixedField (⊤ : Subgroup Gal(L/K₀)))
  rw [mul_comm, ← Subgroup.card_top (G := Gal(L/K₀)),
    ← IntermediateField.finrank_fixedField_eq_card (⊤ : Subgroup Gal(L/K₀))]
  exact (Module.finrank_mul_finrank K₀
    (IntermediateField.fixedField (⊤ : Subgroup Gal(L/K₀))) L).symm

/-- **Galoisness and group generation from a prime-power subgroup**: in a finite extension `L / K₀`
of degree `p ^ (n + 1)` (`p` prime), if `H : Subgroup Gal(L/K₀)` has cardinality `p ^ n` and fixes
`x : L`, while `σ : Gal(L/K₀)` satisfies `σ x ≠ x`, then `L / K₀` is Galois, `Gal(L/K₀)` is
generated by `insert σ H`, and `Nat.card Gal(L/K₀) = p ^ (n + 1)`. -/
theorem isGalois_and_closure_eq_top_of_card_aut_pow {K₀ L : Type*} [Field K₀] [Field L]
    [Algebra K₀ L] [FiniteDimensional K₀ L] {p n : ℕ} [Fact p.Prime]
    (hdeg : Module.finrank K₀ L = p ^ (n + 1)) {H : Subgroup Gal(L/K₀)}
    (hcard : Nat.card H = p ^ n) {x : L} (hH : ∀ τ ∈ H, τ x = x) {σ : Gal(L/K₀)}
    (hσ : σ x ≠ x) :
    IsGalois K₀ L ∧
      Subgroup.closure (insert σ (H : Set Gal(L/K₀))) = ⊤ ∧
      Nat.card Gal(L/K₀) = p ^ (n + 1) := by
  let G' : Subgroup Gal(L/K₀) := Subgroup.closure (insert σ (H : Set Gal(L/K₀)))
  have hHG' : H ≤ G' := fun τ hτ ↦ Subgroup.subset_closure (Set.mem_insert_of_mem σ hτ)
  have hσ_not_H : σ ∉ H := fun hmem ↦ hσ (hH σ hmem)
  have hσ_G' : σ ∈ G' := Subgroup.subset_closure (Set.mem_insert σ _)
  let K : Subgroup G' := H.subgroupOf G'
  have hcard_K : Nat.card K = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHG').toEquiv
  have hK_ne_top : K ≠ ⊤ := fun htop ↦
    hσ_not_H (Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨σ, hσ_G'⟩ : G')))
  have hidx_mul : K.index * Nat.card K = Nat.card G' := K.index_mul_card
  have hidx_ne_one : K.index ≠ 1 := mt Subgroup.index_eq_one.mp hK_ne_top
  have hidx_pos : 0 < K.index := by
    by_contra h0
    push Not at h0
    have hidx0 : K.index = 0 := Nat.le_zero.mp h0
    rw [hidx0, zero_mul] at hidx_mul
    exact Nat.card_pos.ne hidx_mul
  have hcard_lt : Nat.card H < Nat.card G' := by
    rw [← hcard_K, ← hidx_mul]
    have h1lt : 1 < K.index := by omega
    exact lt_mul_of_one_lt_left Nat.card_pos h1lt
  have hdvd_aut : Nat.card G' ∣ p ^ (n + 1) :=
    (Subgroup.card_dvd_of_le (le_top : G' ≤ ⊤)).trans
      (Subgroup.card_top (G := Gal(L/K₀)).symm ▸ (hdeg ▸ card_aut_dvd_finrank))
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd_aut
  rw [hcard, hk_eq] at hcard_lt
  have hn_lt_k : n < k :=
    (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard_lt
  have hk_eq_succ : k = n + 1 := by omega
  rw [hk_eq_succ] at hk_eq
  have hcard_le : Nat.card Gal(L/K₀) ≤ p ^ (n + 1) :=
    Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos (n + 1)) (hdeg ▸ card_aut_dvd_finrank)
  have hG'_le : Nat.card G' ≤ Nat.card Gal(L/K₀) := by
    rw [← Subgroup.card_top (G := Gal(L/K₀))]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le le_top)
  have hcard_aut : Nat.card Gal(L/K₀) = p ^ (n + 1) := by omega
  have hgal : IsGalois K₀ L := IsGalois.of_card_aut_eq_finrank K₀ L (hcard_aut.trans hdeg.symm)
  have hG'_idx : G'.index = 1 := by
    have hmul := G'.index_mul_card
    rw [hk_eq, hcard_aut] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos (n + 1))
      (hmul.trans (one_mul _).symm)
  exact ⟨hgal, Subgroup.index_eq_one.mp hG'_idx, hcard_aut⟩

end IteratedTowers

end Papers.arxiv_2403_02442
