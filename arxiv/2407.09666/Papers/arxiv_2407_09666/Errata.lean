module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Berele, Peter Danchev, Bridget Eileen
   Tenner, "Two-Term Polynomial Identities", arXiv:2407.09666, https://arxiv.org/abs/2407.09666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09666.Defs
public import Papers.arxiv_2407_09666.BlockSubgroups
public import Papers.arxiv_2407_09666.SpecialCases
public import Papers.arxiv_2407_09666.GeneralAndQNeOne
public import Papers.arxiv_2407_09666.FiniteGeneration
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Counterexamples for Source Discrepancies

This module provides compiling, genuine-carrier counterexamples (satisfying all standing
assumptions of Berele–Danchev–Tenner, `arXiv:2407.09666`) for the five mathematical
discrepancies recorded in `README.md#formalization-notes`:

1. **`thm:Consequences` (`main.tex:240-242`)**: in the commutative free quotient
   `FreeQuotient (nonUnitalTIdealSpan ℚ {permPolyNat ℚ _ (swap 0 1)})`, the transposition
   `(0 2) ∈ H_3` is not equal to `permStep i τ` for any `i : Fin 4` and `τ ∈ S_2`; subgroup
   closure under composition in `S_k` is essential.
2. **`lem:increasing n` (`main.tex:348-350`)**: in `NonUnitalFreeAlgebra ℚ ℕ` at `k = 3, a = 1,
   b = 1`, `S(3; 1, 1) = ⊥ ≤ H_3`, while `(0 1) ∈ S(4; 2, 2) \ H_4`.
3. **`thm:main` (`main.tex:379-382`)**: the positive-degree ideal `extPlus5` of
   `ExteriorAlgebra ℚ (Fin 5 → ℚ)` satisfies `f_{(13)(24)}` (which fixes neither `0` nor `3`)
   yet fails eventual commutativity of degree `5` (`n + 1`), attaining it at degree `6` (`n + 2`).
4. **Boundary-case omissions**: `lem:if one odd` at `k = 2`, `thm:eventually commutative` at
   `n = 1`, and `lem:5.2`/`lem:5.3` at `n = 1` fail on `NonUnitalFreeAlgebra ℚ ℕ` (and
   `commutatorTIdeal ℚ`).
5. **`thm:general sigma` (`main.tex:541-543`) and `q ≠ 1` general Lemma (`main.tex:584-586`)**:
   the quotient of `NonUnitalFreeAlgebra ℚ ℕ` by all products of degree `≥ 10` satisfies both
   `f_σ` (`q = 1`) and `x_1⋯x_{10} = 2 x_σ` (`q = 2 ≠ 1`) for `σ = embedMiddle 3 4 (0 1 2)`
   (`i = 3, j = 6, n = 10`), yet at `k = 9 ≥ 2(j - i) + 1 = 7` fails `f_{(3 4)}`.
-/

public section

namespace Papers.arxiv_2407_09666

open Equiv Equiv.Perm NonUnitalFreeAlgebra FreeSemigroup

/-! ### Helper: Non-satisfaction of nontrivial permutation identities in the free algebra -/

private lemma lift_of_val {k : ℕ} (w : FreeSemigroup (Fin k)) :
    lift (fun i : Fin k ↦ NonUnitalFreeAlgebra.of (R := ℚ) i.1) w =
      MonoidAlgebra.single (FreeSemigroup.map Fin.val w) (1 : ℚ) := by
  induction w with
  | ih1 x => rfl
  | ih2 u v ihu ihv =>
    rw [map_mul, ihu, ihv, MonoidAlgebra.single_mul_single, one_mul, map_mul]

private lemma lift_freeMonoid_ofFin {k : ℕ} (hk : 0 < k) (f : Fin k → ℕ) :
    FreeMonoid.toList (lift (FreeMonoid.of : ℕ → FreeMonoid ℕ) (ofFin hk f)) = List.ofFn f := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [FreeSemigroup.ofFin_one]
    · have hk' : 0 < k := Nat.pos_of_ne_zero hk0
      rw [FreeSemigroup.ofFin_succ hk', map_mul, FreeSemigroup.lift_of, FreeMonoid.toList_mul,
        FreeMonoid.toList_of, ih hk' (f ∘ Fin.succ), List.ofFn_succ]
      rfl

/-- The free non-unital `ℚ`-algebra `NonUnitalFreeAlgebra ℚ ℕ` satisfies no nontrivial
permutation identity `f_σ` (`σ ≠ 1`). -/
theorem not_satisfiesPermId_nonUnitalFreeAlgebra {k : ℕ} (hk : 0 < k) {σ : Perm (Fin k)}
    (hσ : σ ≠ 1) :
    ¬ SatisfiesPermId ℚ (NonUnitalFreeAlgebra ℚ ℕ) hk σ := by
  intro hsat
  have hv := (satisfiesPermId_iff_eval_eq hk σ).mp hsat
    (fun i : Fin k ↦ NonUnitalFreeAlgebra.of (R := ℚ) i.1)
  rw [lift_of_val, lift_of_val] at hv
  have hw : FreeSemigroup.map Fin.val (permWord hk 1) =
      FreeSemigroup.map Fin.val (permWord hk σ) := by
    by_contra hne
    have hcoeff := congrArg (fun p : NonUnitalFreeAlgebra ℚ ℕ ↦
      MonoidAlgebra.coeff p (FreeSemigroup.map Fin.val (permWord hk 1))) hv
    simp [MonoidAlgebra.coeff_single, hne] at hcoeff
  rw [permWord_def, permWord_def, FreeSemigroup.map_ofFin, FreeSemigroup.map_ofFin] at hw
  have hlist := congrArg (fun w ↦ FreeMonoid.toList (lift (FreeMonoid.of : ℕ → FreeMonoid ℕ) w)) hw
  rw [lift_freeMonoid_ofFin hk, lift_freeMonoid_ofFin hk] at hlist
  apply hσ; ext i
  have hi := congrArg (fun l : List ℕ ↦ l[i.1]?) hlist
  simpa using hi.symm

/-! ### Erratum 1: `thm:Consequences` (`main.tex:240-242`) -/

section Erratum1

/-- The `T_0`-ideal generated by `x_0 x_1 - x_1 x_0` (`f_{(0 1)}`). -/
noncomputable def commIdeal : NonUnitalTIdeal ℚ ℕ :=
  nonUnitalTIdealSpan ℚ {permPolyNat ℚ (by omega : 0 < 2) (swap 0 1)}

/-- Counterexample for `thm:Consequences` (`main.tex:240-242`): in `A = FreeQuotient commIdeal`,
the `T_0`-ideal of identities of `A` is generated by `{f_σ | σ ∈ H_2}`, `(0 2) ∈ H_3`, yet no
single `permStep i τ` (`i : Fin 4`, `τ : Perm (Fin 2)`) equals `(0 2)`. -/
theorem erratum_thm_consequences :
    let A := FreeQuotient commIdeal
    (ordinaryTIdeal_toNonUnitalTIdeal ℚ A ℕ =
      nonUnitalTIdealSpan ℚ
        ((permPolyNat ℚ (by omega : 0 < 2)) ''
          (permSubgroup ℚ A (by omega : 0 < 2) : Set (Perm (Fin 2))))) ∧
    swap (0 : Fin 3) 2 ∈ permSubgroup ℚ A (by omega : 0 < 3) ∧
    ∀ (i : Fin 4) (τ : Perm (Fin 2)), permStep i τ ≠ swap (0 : Fin 3) 2 := by
  dsimp only
  have hswap2 : SatisfiesPermId ℚ (FreeQuotient commIdeal) (by omega : 0 < 2) (swap 0 1) :=
    (satisfiesPermId_freeQuotient_iff (by omega : 0 < 2) (swap 0 1)).mpr
      (subset_nonUnitalTIdealSpan rfl)
  refine ⟨?_, ?_, ?_⟩
  · apply NonUnitalTIdeal.ext; intro f
    constructor
    · intro hf
      rw [mem_ordinaryTIdeal_toNonUnitalTIdeal_iff, satisfiesPoly_freeQuotient_iff] at hf
      refine nonUnitalTIdealSpan_mono ?_ hf
      rintro g rfl
      exact ⟨swap 0 1, (mem_permSubgroup_iff _).mpr hswap2, rfl⟩
    · intro hf
      have hle : nonUnitalTIdealSpan ℚ
          ((permPolyNat ℚ (by omega : 0 < 2)) ''
            (permSubgroup ℚ (FreeQuotient commIdeal) (by omega : 0 < 2) : Set (Perm (Fin 2)))) ≤
          ordinaryTIdeal_toNonUnitalTIdeal ℚ (FreeQuotient commIdeal) ℕ := by
        rw [nonUnitalTIdealSpan_le_iff]
        rintro _ ⟨τ, hτ, rfl⟩
        exact (mem_ordinaryTIdeal_toNonUnitalTIdeal_iff).mpr
          ((satisfiesPermId_iff_nat (by omega : 0 < 2) τ).mp ((mem_permSubgroup_iff _).mp hτ))
      exact hle hf
  · have hdeg2 : IsEventuallyCommutativeDeg ℚ (FreeQuotient commIdeal) 2 := by
      rw [isEventuallyCommutativeDeg_iff_permSubgroup_eq_top le_rfl, eq_top_iff]
      intro τ _
      generalize h0 : τ 0 = v0; generalize h1 : τ 1 = v1
      fin_cases v0 <;> fin_cases v1
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
      · have : τ = 1 := by apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
        rw [this]; exact Subgroup.one_mem _
      · have : τ = swap 0 1 := by
          apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
        rw [this]; exact (mem_permSubgroup_iff _).mpr hswap2
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    exact (mem_permSubgroup_iff _).mpr
      (isEventuallyCommutativeDeg_satisfiesPermId (isEventuallyCommutativeDeg_succ hdeg2) _)
  · intro i τ hEq
    have hτ : τ = 1 ∨ τ = swap 0 1 := by
      generalize h0 : τ 0 = v0; generalize h1 : τ 1 = v1
      fin_cases v0 <;> fin_cases v1
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
      · left; apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
      · right; apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    rcases hτ with rfl | rfl
    · rw [permStep_one] at hEq
      have := congrArg (fun p : Perm (Fin 3) ↦ p 0) hEq; simp at this
    · fin_cases i
      · have := congrArg (fun p : Perm (Fin 3) ↦ p 0) hEq
        change permStep 0 (swap (0 : Fin 2) 1) 0 = (swap (0 : Fin 3) 2) 0 at this
        rw [permStep_zero_apply_zero] at this; simp at this
      · have := congrArg (fun p : Perm (Fin 3) ↦ p 2) hEq
        have h1 : (⟨1, by omega⟩ : Fin 4) = ((0 : Fin 2).castSucc).succ := rfl
        have h2 : (2 : Fin 3) = ((swap (0 : Fin 2) 1).symm 0).succ := by decide
        change permStep ⟨1, by omega⟩ (swap (0 : Fin 2) 1) 2 = (swap (0 : Fin 3) 2) 2 at this
        rw [h1, h2, permStep_succ_castSucc_apply_symm_succ] at this; simp at this
      · have := congrArg (fun p : Perm (Fin 3) ↦ p 1) hEq
        have h1 : (⟨2, by omega⟩ : Fin 4) = ((1 : Fin 2).castSucc).succ := rfl
        have h2 : (1 : Fin 3) = ((swap (0 : Fin 2) 1).symm 1).succ := by decide
        change permStep ⟨2, by omega⟩ (swap (0 : Fin 2) 1) 1 = (swap (0 : Fin 3) 2) 1 at this
        rw [h1, h2, permStep_succ_castSucc_apply_symm_succ] at this
        exact absurd this (by decide)
      · have := congrArg (fun p : Perm (Fin 3) ↦ p 2) hEq
        change permStep (Fin.last 3) (swap (0 : Fin 2) 1) (Fin.last 2) =
          (swap (0 : Fin 3) 2) 2 at this
        rw [permStep_last_apply_last] at this; simp at this

end Erratum1

/-! ### Erratum 2: `lem:increasing n` (`main.tex:348-350`) -/

section Erratum2

/-- Counterexample for `lem:increasing n` (`main.tex:348-350`): in `A = NonUnitalFreeAlgebra ℚ ℕ`
at `k = 3, a = 1, b = 1`, `S(3; 1, 1) ≤ H_3`, yet `(0 1) ∈ S(4; 2, 2) \ H_4`. -/
theorem erratum_lem_increasing_n :
    blockGenSubgroup 3 1 1 ≤ permSubgroup ℚ (NonUnitalFreeAlgebra ℚ ℕ) (by omega : 0 < 3) ∧
    swap (0 : Fin 4) 1 ∈ blockGenSubgroup 4 2 2 ∧
    swap (0 : Fin 4) 1 ∉ permSubgroup ℚ (NonUnitalFreeAlgebra ℚ ℕ) (by omega : 0 < 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [blockGenSubgroup_le_iff]
    constructor
    · intro τ hτ
      have h1 : τ = 1 := by
        apply Equiv.ext; intro x
        have hx1 := mem_firstBlockSubgroup.mp hτ 1 (by decide)
        have hx2 := mem_firstBlockSubgroup.mp hτ 2 (by decide)
        fin_cases x
        · generalize h0 : τ 0 = v0; fin_cases v0
          · exact h0
          · exact absurd (τ.injective (h0.trans hx1.symm)) (by decide)
          · exact absurd (τ.injective (h0.trans hx2.symm)) (by decide)
        · exact hx1
        · exact hx2
      rw [h1]; exact Subgroup.one_mem _
    · intro τ hτ
      have h1 : τ = 1 := by
        apply Equiv.ext; intro x
        have hx0 := mem_lastBlockSubgroup.mp hτ 0 (by decide)
        have hx1 := mem_lastBlockSubgroup.mp hτ 1 (by decide)
        fin_cases x
        · exact hx0
        · exact hx1
        · generalize h2 : τ 2 = v2; fin_cases v2
          · exact absurd (τ.injective (h2.trans hx0.symm)) (by decide)
          · exact absurd (τ.injective (h2.trans hx1.symm)) (by decide)
          · exact h2
      rw [h1]; exact Subgroup.one_mem _
  · exact firstBlockSubgroup_le_blockGenSubgroup 4 2 2 (mem_firstBlockSubgroup.mpr fun x hx ↦
      Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega)
        (by intro h; subst h; omega))
  · rw [mem_permSubgroup_iff]
    exact not_satisfiesPermId_nonUnitalFreeAlgebra (by omega : 0 < 4)
      (by intro h; have := congrArg (fun p : Perm (Fin 4) ↦ p 0) h; simp at this)

end Erratum2

/-! ### Erratum 3: `thm:main` (`main.tex:379-382`) at `n = 4, σ = (13)(24)` -/

section Erratum3

/-- Standard `Finset (Fin 5)` basis of `ExteriorAlgebra ℚ (Fin 5 → ℚ)`. -/
noncomputable def extBasis5 : Module.Basis (Finset (Fin 5)) ℚ (ExteriorAlgebra ℚ (Fin 5 → ℚ)) :=
  (Pi.basisFun ℚ (Fin 5)).ExteriorAlgebra

private lemma extBasis5_mul_of_not_disjoint {s t : Finset (Fin 5)} (h : ¬ Disjoint s t) :
    extBasis5 s * extBasis5 t = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℚ (Fin 5))
    (⟨s, rfl⟩ : Set.powersetCard (Fin 5) s.card) (⟨t, rfl⟩ : Set.powersetCard (Fin 5) t.card) h

private lemma extBasis5_mul_of_disjoint {s t : Finset (Fin 5)} (h : Disjoint s t) :
    ∃ c : ℤˣ, extBasis5 s * extBasis5 t = c • extBasis5 (s ∪ t) := by
  let s' : Set.powersetCard (Fin 5) s.card := ⟨s, rfl⟩
  let t' : Set.powersetCard (Fin 5) t.card := ⟨t, rfl⟩
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℚ (Fin 5)) s' t' h
  refine ⟨Equiv.Perm.sign (Set.powersetCard.permOfDisjoint (s := s') (t := t') h), ?_⟩
  simpa [extBasis5, s', t', Set.powersetCard.disjUnion, Finset.disjUnion_eq_union] using hmul

private lemma extBasis5_singleton (i : Fin 5) :
    extBasis5 {i} = ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 5) i) := by
  have hcard : ({i} : Finset (Fin 5)).card = 1 := Finset.card_singleton i
  rw [extBasis5, ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℚ (Fin 5)) hcard]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply]
  congr 2
  have hmem : (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hcard)) 0 ∈
      ({i} : Finset (Fin 5)) :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard hcard) _).mp (Set.mem_range_self (0 : Fin 1))
  exact Finset.mem_singleton.mp hmem

private lemma extBasis5_empty : extBasis5 ∅ = 1 := by
  rw [extBasis5, ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℚ (Fin 5)) Finset.card_empty]
  simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply]

private lemma extBasis5_mul_repr_empty {s t : Finset (Fin 5)} (hs : s ≠ ∅) :
    extBasis5.repr (extBasis5 s * extBasis5 t) ∅ = 0 := by
  by_cases h : Disjoint s t
  · rcases extBasis5_mul_of_disjoint h with ⟨c, hc⟩
    rw [hc, Units.smul_def, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply]
    have hne : s ∪ t ≠ ∅ := by intro hu; exact hs (Finset.union_eq_empty.mp hu).1
    simp [hne]
  · simp [extBasis5_mul_of_not_disjoint h]

/-- The positive-degree ideal of `ExteriorAlgebra ℚ (Fin 5 → ℚ)` as a genuine non-unital
associative `ℚ`-algebra (`NonUnitalSubalgebra`). -/
noncomputable def extPlus5 : NonUnitalSubalgebra ℚ (ExteriorAlgebra ℚ (Fin 5 → ℚ)) where
  carrier := {x | extBasis5.repr x ∅ = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change extBasis5.repr (x + y) ∅ = 0
    rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change extBasis5.repr (c • x) ∅ = 0
    rw [map_smul, Finsupp.smul_apply, hx, smul_zero]
  mul_mem' {x y} hx hy := by
    have hx' : x = ∑ s ∈ Finset.univ.erase ∅, (extBasis5.repr x s) • extBasis5 s := by
      have hsum := (extBasis5.sum_repr x).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 5))), hx, zero_smul,
        zero_add] at hsum
      exact hsum
    have hy' : y = ∑ t ∈ Finset.univ.erase ∅, (extBasis5.repr y t) • extBasis5 t := by
      have hsum := (extBasis5.sum_repr y).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 5))), hy, zero_smul,
        zero_add] at hsum
      exact hsum
    change extBasis5.repr (x * y) ∅ = 0
    rw [hx', hy', Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, Finsupp.smul_apply]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    simp [extBasis5_mul_repr_empty (Finset.ne_of_mem_erase hs)]

private lemma extPlus5_eq_sum (x : extPlus5) :
    (x : ExteriorAlgebra ℚ (Fin 5 → ℚ)) =
      ∑ s ∈ Finset.univ.erase ∅, (extBasis5.repr x s) • extBasis5 s := by
  have hsum := (extBasis5.sum_repr (x : ExteriorAlgebra ℚ (Fin 5 → ℚ))).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 5))), x.2, zero_smul,
    zero_add] at hsum
  exact hsum

private lemma ext_iota_mul_iota_swap (u v : Fin 5 → ℚ) :
    ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v =
      -(ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ u) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℚ) (u + v)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma ext_iota_mul_iota_comm (u v : Fin 5 → ℚ) (z : ExteriorAlgebra ℚ (Fin 5 → ℚ)) :
    (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * z =
      z * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap r => rw [Algebra.commutes]
  | ι w =>
    calc (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * ExteriorAlgebra.ι ℚ w
        = ExteriorAlgebra.ι ℚ u * (ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ w) := mul_assoc _ _ _
      _ = -(ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ w) * ExteriorAlgebra.ι ℚ v := by
          rw [ext_iota_mul_iota_swap v w, mul_neg, ← mul_assoc, neg_mul]
      _ = ExteriorAlgebra.ι ℚ w * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) := by
          rw [ext_iota_mul_iota_swap u w, neg_neg, mul_assoc]
  | mul x y ihx ihy =>
    calc (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * (x * y)
        = ((ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * x) * y := (mul_assoc _ _ _).symm
      _ = (x * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v)) * y := by rw [ihx]
      _ = x * ((ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) * y) := mul_assoc _ _ _
      _ = x * (y * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v)) := by rw [ihy]
      _ = (x * y) * (ExteriorAlgebra.ι ℚ u * ExteriorAlgebra.ι ℚ v) := (mul_assoc _ _ _).symm
  | add x y ihx ihy => rw [mul_add, add_mul, ihx, ihy]

private lemma extBasis5_prod4_comm (s₀ s₁ s₂ s₃ : Finset (Fin 5))
    (h0 : s₀ ≠ ∅) (h1 : s₁ ≠ ∅) (h2 : s₂ ≠ ∅) (h3 : s₃ ≠ ∅) :
    (extBasis5 s₀ * extBasis5 s₁) * (extBasis5 s₂ * extBasis5 s₃) =
      (extBasis5 s₂ * extBasis5 s₃) * (extBasis5 s₀ * extBasis5 s₁) := by
  have hc0 : 1 ≤ s₀.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  have hc1 : 1 ≤ s₁.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h1)
  have hc2 : 1 ≤ s₂.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h2)
  have hc3 : 1 ≤ s₃.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h3)
  by_cases hd01 : Disjoint s₀ s₁
  · by_cases hd23 : Disjoint s₂ s₃
    · rcases extBasis5_mul_of_disjoint hd01 with ⟨c01, h01⟩
      rcases extBasis5_mul_of_disjoint hd23 with ⟨c23, h23⟩
      by_cases hd : Disjoint (s₀ ∪ s₁) (s₂ ∪ s₃)
      · have htot : s₀.card + s₁.card + s₂.card + s₃.card ≤ 5 := by
          have h12 := Finset.card_union_of_disjoint hd01
          have h34 := Finset.card_union_of_disjoint hd23
          have hall := Finset.card_union_of_disjoint hd
          have hle : ((s₀ ∪ s₁) ∪ (s₂ ∪ s₃)).card ≤ 5 :=
            (Finset.card_le_univ _).trans (by simp)
          omega
        rcases (by omega : (s₀.card = 1 ∧ s₁.card = 1) ∨ (s₂.card = 1 ∧ s₃.card = 1)) with
          ⟨h0e, h1e⟩ | ⟨h2e, h3e⟩
        · rcases Finset.card_eq_one.mp h0e with ⟨a, rfl⟩
          rcases Finset.card_eq_one.mp h1e with ⟨b, rfl⟩
          rw [extBasis5_singleton, extBasis5_singleton]
          exact ext_iota_mul_iota_comm _ _ _
        · rcases Finset.card_eq_one.mp h2e with ⟨a, rfl⟩
          rcases Finset.card_eq_one.mp h3e with ⟨b, rfl⟩
          rw [extBasis5_singleton, extBasis5_singleton]
          exact (ext_iota_mul_iota_comm _ _ _).symm
      · rw [h01, h23, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          extBasis5_mul_of_not_disjoint hd,
          extBasis5_mul_of_not_disjoint (fun h ↦ hd h.symm)]
        simp
    · rw [extBasis5_mul_of_not_disjoint hd23, mul_zero, zero_mul]
  · rw [extBasis5_mul_of_not_disjoint hd01, zero_mul, mul_zero]

private lemma extBasis5_foldl_zero_or_basis (l : List (Finset (Fin 5))) (hl : ∀ s ∈ l, s ≠ ∅) :
    (l.map extBasis5).foldl (· * ·) (1 : ExteriorAlgebra ℚ (Fin 5 → ℚ)) = 0 ∨
    ∃ (u : Finset (Fin 5)) (c : ℤˣ), l.length ≤ u.card ∧
      (l.map extBasis5).foldl (· * ·) 1 = c • extBasis5 u := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inr ⟨∅, 1, by simp, by simp [extBasis5_empty]⟩
  | append_singleton l a ih =>
    have hl' : ∀ s ∈ l, s ≠ ∅ := fun s hs ↦ hl s (List.mem_append_left _ hs)
    have ha : a ≠ ∅ := hl a (List.mem_append_right _ (List.mem_singleton_self a))
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih hl' with h0 | ⟨u, c, hlen, hc⟩
    · exact Or.inl (by rw [h0, zero_mul])
    · rw [hc, smul_mul_assoc]
      by_cases hd : Disjoint u a
      · rcases extBasis5_mul_of_disjoint hd with ⟨d, hd'⟩
        refine Or.inr ⟨u ∪ a, c * d, ?_, ?_⟩
        · have hca : 1 ≤ a.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
          rw [List.length_append, List.length_singleton, Finset.card_union_of_disjoint hd]
          omega
        · rw [hd', mul_smul]
      · exact Or.inl (by rw [extBasis5_mul_of_not_disjoint hd, smul_zero])

private lemma extBasis5_prod6_eq_zero (s₀ s₁ s₂ s₃ s₄ s₅ : Finset (Fin 5))
    (h0 : s₀ ≠ ∅) (h1 : s₁ ≠ ∅) (h2 : s₂ ≠ ∅) (h3 : s₃ ≠ ∅) (h4 : s₄ ≠ ∅) (h5 : s₅ ≠ ∅) :
    extBasis5 s₀ * (extBasis5 s₁ * (extBasis5 s₂ *
      (extBasis5 s₃ * (extBasis5 s₄ * extBasis5 s₅)))) = 0 := by
  let l : List (Finset (Fin 5)) := [s₀, s₁, s₂, s₃, s₄, s₅]
  have hl : ∀ s ∈ l, s ≠ ∅ := by
    intro s hs; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases extBasis5_foldl_zero_or_basis l hl with h0' | ⟨u, _, hlen, _⟩
  · simpa [l, mul_assoc] using h0'
  · have hle : u.card ≤ 5 := (Finset.card_le_univ u).trans (by simp)
    simp only [l, List.length_cons, List.length_nil] at hlen
    omega

private lemma extPlus5_prod6_eq_zero (v : Fin 6 → extPlus5) :
    ((v 0 : ExteriorAlgebra ℚ (Fin 5 → ℚ)) * (v 1 * (v 2 * (v 3 * (v 4 * v 5))))) = 0 := by
  have heq : ∀ i : Fin 6, (v i : ExteriorAlgebra ℚ (Fin 5 → ℚ)) =
      ∑ s ∈ Finset.univ.erase ∅, (extBasis5.repr (v i) s) • extBasis5 s :=
    fun i ↦ extPlus5_eq_sum (v i)
  rw [heq 0, heq 1, heq 2, heq 3, heq 4, heq 5]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  refine Finset.sum_eq_zero fun s₅ hs₅ ↦ ?_
  rw [smul_eq_zero]; right
  refine Finset.sum_eq_zero fun s₄ hs₄ ↦ ?_
  rw [smul_eq_zero]; right
  refine Finset.sum_eq_zero fun s₃ hs₃ ↦ ?_
  rw [smul_eq_zero]; right
  refine Finset.sum_eq_zero fun s₂ hs₂ ↦ ?_
  rw [smul_eq_zero]; right
  refine Finset.sum_eq_zero fun s₁ hs₁ ↦ ?_
  rw [smul_eq_zero]; right
  refine Finset.sum_eq_zero fun s₀ hs₀ ↦ ?_
  rw [extBasis5_prod6_eq_zero s₀ s₁ s₂ s₃ s₄ s₅ (Finset.ne_of_mem_erase hs₀)
    (Finset.ne_of_mem_erase hs₁) (Finset.ne_of_mem_erase hs₂) (Finset.ne_of_mem_erase hs₃)
    (Finset.ne_of_mem_erase hs₄) (Finset.ne_of_mem_erase hs₅), smul_zero]

private lemma extBasis5_prod5_ne_zero :
    extBasis5 {0} * (extBasis5 {1} * (extBasis5 {2} * (extBasis5 {3} * extBasis5 {4}))) ≠ 0 := by
  rcases extBasis5_mul_of_disjoint (show Disjoint ({3} : Finset (Fin 5)) {4} by decide) with
    ⟨c34, h34⟩
  rcases extBasis5_mul_of_disjoint (show Disjoint ({2} : Finset (Fin 5)) ({3} ∪ {4}) by decide)
    with ⟨c234, h234⟩
  rcases extBasis5_mul_of_disjoint
    (show Disjoint ({1} : Finset (Fin 5)) ({2} ∪ ({3} ∪ {4})) by decide) with ⟨c1234, h1234⟩
  rcases extBasis5_mul_of_disjoint
    (show Disjoint ({0} : Finset (Fin 5)) ({1} ∪ ({2} ∪ ({3} ∪ {4}))) by decide) with
    ⟨c01234, h01234⟩
  simp only [h34, h234, h1234, h01234, mul_smul_comm]
  intro h0
  have hrepr := congrArg (fun x ↦ extBasis5.repr x ({0} ∪ ({1} ∪ ({2} ∪ ({3} ∪ {4}))))) h0
  simp only [map_zero, Finsupp.zero_apply, Units.smul_def, map_zsmul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same] at hrepr
  simp only [zsmul_eq_mul, mul_one] at hrepr
  have hne : ∀ c : ℤˣ, ((c : ℤ) : ℚ) ≠ 0 := fun c ↦ Int.cast_ne_zero.mpr (Units.ne_zero c)
  exact mul_ne_zero (hne c34) (mul_ne_zero (hne c234) (mul_ne_zero (hne c1234) (hne c01234))) hrepr

private lemma lift_permWord_four {A : Type*} [Semigroup A] (v : Fin 4 → A) (σ : Perm (Fin 4)) :
    lift v (permWord (by omega : 0 < 4) σ) =
      v (σ 0) * (v (σ 1) * (v (σ 2) * v (σ 3))) := by
  simp [permWord_def, FreeSemigroup.ofFin_succ, FreeSemigroup.ofFin_one]

private lemma lift_permWord_five {A : Type*} [Semigroup A] (v : Fin 5 → A) (σ : Perm (Fin 5)) :
    lift v (permWord (by omega : 0 < 5) σ) =
      v (σ 0) * (v (σ 1) * (v (σ 2) * (v (σ 3) * v (σ 4)))) := by
  simp [permWord_def, FreeSemigroup.ofFin_succ, FreeSemigroup.ofFin_one]

/-- Counterexample for `thm:main` (`main.tex:379-382`) at `n = 4`: the positive-degree ideal
`extPlus5` of `ExteriorAlgebra ℚ (Fin 5 → ℚ)` satisfies `f_{(13)(24)}` (where `(13)(24)` fixes
neither `0` nor `3`), fails eventual commutativity of degree `5` (`n + 1`), and attains eventual
commutativity of degree `6` (`n + 2`). -/
theorem erratum_thm_main_four :
    let σ : Perm (Fin 4) := swap 0 2 * swap 1 3
    σ 0 ≠ 0 ∧ σ 3 ≠ 3 ∧
    SatisfiesPermId ℚ extPlus5 (by omega : 0 < 4) σ ∧
    ¬ IsEventuallyCommutativeDeg ℚ extPlus5 5 ∧
    IsEventuallyCommutativeDeg ℚ extPlus5 6 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [satisfiesPermId_iff_eval_eq]
    intro v
    apply Subtype.ext
    have hL : (lift v (permWord (by omega : 0 < 4) 1) : ExteriorAlgebra ℚ (Fin 5 → ℚ)) =
        ((v 0 : ExteriorAlgebra ℚ (Fin 5 → ℚ)) * v 1) * (v 2 * v 3) := by
      rw [lift_permWord_four]
      simp [mul_assoc]
    have hR : (lift v (permWord (by omega : 0 < 4) (swap 0 2 * swap 1 3)) :
          ExteriorAlgebra ℚ (Fin 5 → ℚ)) =
        ((v 2 : ExteriorAlgebra ℚ (Fin 5 → ℚ)) * v 3) * (v 0 * v 1) := by
      rw [lift_permWord_four]
      simp only [NonUnitalSubalgebra.coe_mul, Equiv.Perm.mul_apply, mul_assoc]
      rw [show (swap (0 : Fin 4) 2) ((swap 1 3) 0) = 2 by decide,
        show (swap (0 : Fin 4) 2) ((swap 1 3) 1) = 3 by decide,
        show (swap (0 : Fin 4) 2) ((swap 1 3) 2) = 0 by decide,
        show (swap (0 : Fin 4) 2) ((swap 1 3) 3) = 1 by decide]
    rw [hL, hR]
    have hcomm : ∀ x₀ x₁ x₂ x₃ : extPlus5,
        ((x₀ : ExteriorAlgebra ℚ (Fin 5 → ℚ)) * x₁) * (x₂ * x₃) =
          ((x₂ : ExteriorAlgebra ℚ (Fin 5 → ℚ)) * x₃) * (x₀ * x₁) := by
      intro x₀ x₁ x₂ x₃
      rw [extPlus5_eq_sum x₀, extPlus5_eq_sum x₁, extPlus5_eq_sum x₂, extPlus5_eq_sum x₃]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm (s := Finset.univ.erase ∅) (t := Finset.univ.erase ∅)]
      conv_lhs =>
        arg 2; ext s₂
        rw [Finset.sum_comm]
        arg 2; ext s₁
        rw [Finset.sum_comm]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2; ext s₁
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext s₁; arg 2; ext s₀
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ hs₁ ↦ Finset.sum_congr rfl fun s₀ hs₀ ↦
        Finset.sum_congr rfl fun s₃ hs₃ ↦ Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
      rw [extBasis5_prod4_comm s₀ s₁ s₂ s₃ (Finset.ne_of_mem_erase hs₀)
        (Finset.ne_of_mem_erase hs₁) (Finset.ne_of_mem_erase hs₂) (Finset.ne_of_mem_erase hs₃)]
      congr 1; ring
    exact hcomm (v 0) (v 1) (v 2) (v 3)
  · intro hec
    have hsw := (satisfiesPermId_iff_eval_eq (by omega : 0 < 5) (swap (0 : Fin 5) 1)).mp
      (isEventuallyCommutativeDeg_satisfiesPermId hec (swap 0 1))
    let e : Fin 5 → extPlus5 := fun i ↦
      ⟨extBasis5 {i}, by
        change extBasis5.repr (extBasis5 {i}) ∅ = 0
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        simp [Finset.singleton_ne_empty]⟩
    have hv := congrArg Subtype.val (hsw e)
    have hL : (lift e (permWord (by omega : 0 < 5) 1) : ExteriorAlgebra ℚ (Fin 5 → ℚ)) =
        extBasis5 {0} * (extBasis5 {1} * (extBasis5 {2} * (extBasis5 {3} * extBasis5 {4}))) := by
      rw [lift_permWord_five]
      simp [e]
    have hR : (lift e (permWord (by omega : 0 < 5) (swap 0 1)) : ExteriorAlgebra ℚ (Fin 5 → ℚ)) =
        extBasis5 {1} * (extBasis5 {0} * (extBasis5 {2} * (extBasis5 {3} * extBasis5 {4}))) := by
      rw [lift_permWord_five]
      simp only [NonUnitalSubalgebra.coe_mul]
      rw [show (swap (0 : Fin 5) 1) 0 = 1 by decide,
        show (swap (0 : Fin 5) 1) 1 = 0 by decide,
        show (swap (0 : Fin 5) 1) 2 = 2 by decide,
        show (swap (0 : Fin 5) 1) 3 = 3 by decide,
        show (swap (0 : Fin 5) 1) 4 = 4 by decide]
    rw [hL, hR] at hv
    have hneg : extBasis5 {1} * extBasis5 {0} = -(extBasis5 {0} * extBasis5 {1}) := by
      rw [extBasis5_singleton, extBasis5_singleton]
      exact ext_iota_mul_iota_swap _ _
    have hanti : extBasis5 {1} * (extBasis5 {0} *
        (extBasis5 {2} * (extBasis5 {3} * extBasis5 {4}))) =
        -(extBasis5 {0} * (extBasis5 {1} *
          (extBasis5 {2} * (extBasis5 {3} * extBasis5 {4})))) := by
      rw [← mul_assoc, hneg, neg_mul, mul_assoc]
    rw [hanti] at hv
    have h2 : (2 : ℚ) • (extBasis5 {0} * (extBasis5 {1} *
        (extBasis5 {2} * (extBasis5 {3} * extBasis5 {4})))) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hv
    have hzero : extBasis5 {0} * (extBasis5 {1} *
        (extBasis5 {2} * (extBasis5 {3} * extBasis5 {4}))) = 0 := by
      have := congrArg ((2 : ℚ)⁻¹ • ·) h2
      simpa [smul_smul] using this
    exact extBasis5_prod5_ne_zero hzero
  · rw [isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ 6), eq_top_iff]
    intro τ _
    rw [mem_permSubgroup_iff, satisfiesPermId_iff_eval_eq]
    intro v
    apply Subtype.ext
    have hval : ∀ μ : Perm (Fin 6),
        (lift v (permWord (by omega : 0 < 6) μ) : ExteriorAlgebra ℚ (Fin 5 → ℚ)) = 0 := fun μ ↦ by
      have h1 : (lift v (permWord (by omega : 0 < 6) μ) : ExteriorAlgebra ℚ (Fin 5 → ℚ)) =
          ((v (μ 0) : ExteriorAlgebra ℚ (Fin 5 → ℚ)) * (v (μ 1) * (v (μ 2) *
            (v (μ 3) * (v (μ 4) * v (μ 5)))))) := by
        simp [permWord_def, FreeSemigroup.ofFin_succ, FreeSemigroup.ofFin_one]
      rw [h1]
      exact extPlus5_prod6_eq_zero (v ∘ μ)
    rw [hval 1, hval τ]

end Erratum3

/-! ### Erratum 4: Boundary-case omissions (`k = 2` and `n = 1`) -/

section Erratum4

private lemma length_ofFin_eq {k : ℕ} (hk : 0 < k) (f : Fin k → ℕ) :
    (ofFin hk f).length = k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [FreeSemigroup.ofFin_one]
    · have hk' : 0 < k := Nat.pos_of_ne_zero hk0
      rw [FreeSemigroup.ofFin_succ hk', FreeSemigroup.length_mul, FreeSemigroup.length_of,
        ih hk' (f ∘ Fin.succ)]
      omega

private lemma length_pos (w : FreeSemigroup ℕ) : 0 < w.length := by
  induction w with
  | ih1 _ => simp
  | ih2 u v ihu ihv => rw [FreeSemigroup.length_mul]; omega

/-- Counterexamples for the boundary-case omissions on `A = NonUnitalFreeAlgebra ℚ ℕ` (and
`commutatorTIdeal ℚ`):
1. `lem:if one odd` (`main.tex:459-461`) at `k = 2`: `A_2 = ⊥ ≤ H_2`, yet `A` is not eventually
   commutative of degree `3`.
2. `thm:eventually commutative` (`main.tex:479-481`) at `n = 1` (`1 ≡ 1 [MOD 4]`): `A` is
   `1`-generalized commutative, yet not eventually commutative of degree `3`.
3. `lem:5.2` and `lem:5.3` (`main.tex:633, 643`) at `n = 1`: `commutatorDeg ℚ 1 = ⊥`, so the
   `S`-ideal generated by `C_1 ∩ varsBelow ℚ 1` is `⊥ ≠ (commutatorGe ℚ 1).toTwoSidedIdeal`, and
   for `I = commutatorTIdeal ℚ` with `s₀ = ∅`, `[x_0, x_1] ∈ I` is not congruent modulo
   `nonUnitalTIdealSpan ℚ (∅ ∪ C_1) = ⊥` to any element of degree `< 1`. -/
theorem erratum_boundary_cases :
    let A := NonUnitalFreeAlgebra ℚ ℕ
    (alternatingGroup (Fin 2) ≤ permSubgroup ℚ A (by omega : 0 < 2) ∧
      ¬ IsEventuallyCommutativeDeg ℚ A 3) ∧
    (1 % 4 = 1 ∧ IsGeneralizedCommutative ℚ A 1 ∧ ¬ IsEventuallyCommutativeDeg ℚ A 3) ∧
    (commutatorDeg ℚ 1 = ⊥ ∧
      freeSIdealClosure ℚ ((commutatorDeg ℚ 1 : Set A) ∩ varsBelow ℚ 1) ≠
        (commutatorGe ℚ 1).toTwoSidedIdeal ∧
      ∃ g ∈ commutatorTIdeal ℚ, ∀ f ∈ nonUnitalTIdealSpan ℚ (∅ ∪ (commutatorDeg ℚ 1 : Set A)),
        g - f ∉ degLtSubmodule ℚ ℕ 1) := by
  dsimp only
  have hnot3 : ¬ IsEventuallyCommutativeDeg ℚ (NonUnitalFreeAlgebra ℚ ℕ) 3 := fun h ↦
    not_satisfiesPermId_nonUnitalFreeAlgebra (by omega : 0 < 3)
      (by intro h1; have := congrArg (fun p : Perm (Fin 3) ↦ p 0) h1; simp at this)
      (isEventuallyCommutativeDeg_satisfiesPermId h (swap 0 1))
  have hc1_bot : commutatorDeg ℚ 1 = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    obtain ⟨hcomm, hhom⟩ := mem_commutatorDeg_iff.mp hf
    have hab : abelianizeHom ℚ f = 0 := mem_commutator_iff_abelianizeHom_eq_zero.mp hcomm
    rw [Submodule.mem_bot]
    ext w
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hlen : w.length = 1
    · have hw_of : ∃ i : ℕ, w = FreeSemigroup.of i := by
        rcases w with ⟨a, l⟩
        cases l with
        | nil => exact ⟨a, rfl⟩
        | cons b l' => simp [FreeSemigroup.length] at hlen
      rcases hw_of with ⟨i, rfl⟩
      have hcoeff := congrArg (fun p : MvPolynomial ℕ ℚ ↦ p.coeff (Finsupp.single i 1)) hab
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      have hfsum : f = ∑ u ∈ f.coeff.support, MonoidAlgebra.single u (f.coeff u) :=
        (MonoidAlgebra.sum_coeff_single f).symm
      rw [hfsum, map_sum, MvPolynomial.coeff_sum] at hcoeff
      have hterm' : ∀ u ∈ f.coeff.support,
          (abelianizeHom ℚ (MonoidAlgebra.single u (f.coeff u))).coeff (Finsupp.single i 1) =
            if u = FreeSemigroup.of i then f.coeff u else 0 := by
        intro u hu
        have hdu : u.length = 1 := by
          by_contra hne
          exact Finsupp.mem_support_iff.mp hu (hhom u hne)
        rcases u with ⟨j, l⟩
        cases l with
        | nil =>
          change (abelianizeHom ℚ
            (MonoidAlgebra.single (FreeSemigroup.of j) (f.coeff ⟨j, []⟩))).coeff
            (Finsupp.single i 1) = _
          rw [abelianizeHom_single, MvPolynomial.coeff_monomial, wordDegree_of]
          by_cases hij : j = i
          · subst hij
            have heq : (⟨j, []⟩ : FreeSemigroup ℕ) = FreeSemigroup.of j := rfl
            simp [heq]
          · have hne_s : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun h ↦
              hij (by have := congrArg (fun d : ℕ →₀ ℕ ↦ d j) h; simp [hij] at this)
            have hne_of : (⟨j, []⟩ : FreeSemigroup ℕ) ≠ FreeSemigroup.of i := fun h ↦
              hij (congrArg FreeSemigroup.head h)
            simp [hne_s, hne_of]
        | cons b l' => simp [FreeSemigroup.length] at hdu
      rw [Finset.sum_congr rfl hterm', Finset.sum_ite_eq'] at hcoeff
      split_ifs at hcoeff with hmem
      · exact hcoeff
      · exact Finsupp.notMem_support_iff.mp hmem
    · exact hhom w hlen
  have hcomm_ne0 : permPolyNat ℚ (by omega : 0 < 2) (swap 0 1) ≠ 0 := by
    intro h0
    have hsat : SatisfiesPermId ℚ (NonUnitalFreeAlgebra ℚ ℕ) (by omega : 0 < 2) (swap 0 1) := by
      rw [satisfiesPermId_iff_nat]
      intro v; rw [h0, map_zero]
    exact not_satisfiesPermId_nonUnitalFreeAlgebra (by omega : 0 < 2)
      (by intro h1; have := congrArg (fun p : Perm (Fin 2) ↦ p 0) h1; simp at this) hsat
  have hcomm_mem_ge : permPolyNat ℚ (by omega : 0 < 2) (swap 0 1) ∈ commutatorGe ℚ 1 := by
    rw [mem_commutatorGe_iff]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [mem_commutator_iff_abelianizeHom_eq_zero, permPolyNat_def, permPoly_def, map_sub,
        map_sub]
      simp only [NonUnitalFreeAlgebra.permMonomial_def, NonUnitalFreeAlgebra.rename_single,
        abelianizeHom_single]
      have hdeg : wordDegree (FreeSemigroup.map Fin.val (permWord (by omega : 0 < 2) 1)) =
          wordDegree (FreeSemigroup.map Fin.val (permWord (by omega : 0 < 2) (swap 0 1))) := by
        have h1 : FreeSemigroup.map Fin.val (permWord (by omega : 0 < 2) 1) =
            FreeSemigroup.of 0 * FreeSemigroup.of 1 := by
          simp [permWord_def, FreeSemigroup.ofFin_succ, FreeSemigroup.ofFin_one]
        have h2 : FreeSemigroup.map Fin.val (permWord (by omega : 0 < 2) (swap 0 1)) =
            FreeSemigroup.of 1 * FreeSemigroup.of 0 := by
          simp [permWord_def, FreeSemigroup.ofFin_succ, FreeSemigroup.ofFin_one]
        rw [h1, h2, wordDegree_mul, wordDegree_mul, add_comm]
      rw [hdeg, sub_self]
    · have hlen := length_pos w; omega
  refine ⟨⟨?_, hnot3⟩, ⟨rfl, ?_, hnot3⟩, ⟨hc1_bot, ?_, ?_⟩⟩
  · intro τ hτ
    have h1 : τ = 1 := by
      have hsign : Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp hτ
      generalize h0 : τ 0 = v0; generalize h1 : τ 1 = v1
      fin_cases v0 <;> fin_cases v1
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
      · apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
      · exfalso
        have hsw : τ = swap 0 1 := by apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
        rw [hsw] at hsign; exact absurd hsign (by decide)
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    rw [h1]; exact Subgroup.one_mem _
  · rw [isGeneralizedCommutative_iff]
    refine ⟨by omega, fun _ ↦ ?_⟩
    rw [show (Fin.revPerm : Perm (Fin 1)) = 1 by ext x; fin_cases x; rfl]
    exact satisfiesPermId_one _
  · intro heq
    have hbot_s : IsFreeSIdeal ℚ (⊥ : TwoSidedIdeal (NonUnitalFreeAlgebra ℚ ℕ)) := by
      rw [isFreeSIdeal_iff]
      refine ⟨fun c f hf ↦ ?_, fun σ f hf ↦ ?_⟩
      · rw [TwoSidedIdeal.mem_bot] at hf ⊢; rw [hf, smul_zero]
      · rw [TwoSidedIdeal.mem_bot] at hf ⊢; rw [hf, map_zero]
    have hbot : freeSIdealClosure ℚ
        ((commutatorDeg ℚ 1 : Set (NonUnitalFreeAlgebra ℚ ℕ)) ∩ varsBelow ℚ 1) = ⊥ := by
      rw [hc1_bot, eq_bot_iff, freeSIdealClosure_le_iff hbot_s]
      rintro x ⟨hx, _⟩; exact hx
    rw [hbot] at heq
    have hmem : permPolyNat ℚ (by omega : 0 < 2) (swap 0 1) ∈
        (commutatorGe ℚ 1).toTwoSidedIdeal := hcomm_mem_ge
    rw [← heq] at hmem
    exact hcomm_ne0 hmem
  · refine ⟨permPolyNat ℚ (by omega : 0 < 2) (swap 0 1), ?_, ?_⟩
    · rw [mem_commutatorTIdeal]
      exact (mem_commutatorGe_iff.mp hcomm_mem_ge).1
    · intro f hf hdeg
      have hf0 : f = 0 := by
        have hle : nonUnitalTIdealSpan ℚ
            (∅ ∪ (commutatorDeg ℚ 1 : Set (NonUnitalFreeAlgebra ℚ ℕ))) ≤ ⊥ := by
          rw [hc1_bot, nonUnitalTIdealSpan_le_iff]
          rintro x (hx | hx)
          · exact hx.elim
          · exact hx
        exact hle hf
      rw [hf0, sub_zero] at hdeg
      apply hcomm_ne0
      ext w
      rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact mem_degLtSubmodule_iff.mp hdeg w (by have := length_pos w; omega)

end Erratum4

/-! ### Erratum 5: `thm:general sigma` (`main.tex:541-543`) and `q ≠ 1` (`main.tex:584-586`) -/

section Erratum5

private lemma coeff_mul_eq_zero_of_length_lt_add {d₁ d₂ : ℕ} (a b : NonUnitalFreeAlgebra ℚ ℕ)
    (ha : ∀ w : FreeSemigroup ℕ, w.length < d₁ → a.coeff w = 0)
    (hb : ∀ w : FreeSemigroup ℕ, w.length < d₂ → b.coeff w = 0)
    (w : FreeSemigroup ℕ) (hw : w.length < d₁ + d₂) :
    (a * b).coeff w = 0 := by
  have hasum : a = ∑ u ∈ a.coeff.support, MonoidAlgebra.single u (a.coeff u) :=
    (MonoidAlgebra.sum_coeff_single a).symm
  have hbsum : b = ∑ v ∈ b.coeff.support, MonoidAlgebra.single v (b.coeff v) :=
    (MonoidAlgebra.sum_coeff_single b).symm
  rw [hasum, hbsum, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with heq
  · subst heq
    have hge1 : d₁ ≤ u.length := by
      by_contra h; exact Finsupp.mem_support_iff.mp hu (ha u (lt_of_not_ge h))
    have hge2 : d₂ ≤ v.length := by
      by_contra h; exact Finsupp.mem_support_iff.mp hv (hb v (lt_of_not_ge h))
    rw [FreeSemigroup.length_mul] at hw; omega
  · rfl

private lemma coeff_hom_single_eq_zero_of_length_lt
    (φ : NonUnitalFreeAlgebra ℚ ℕ →ₙₐ[ℚ] NonUnitalFreeAlgebra ℚ ℕ)
    (w : FreeSemigroup ℕ) (u : FreeSemigroup ℕ) (hu : u.length < w.length) :
    (φ (MonoidAlgebra.single w (1 : ℚ))).coeff u = 0 := by
  induction w generalizing u with
  | ih1 i =>
    have hpos := length_pos u
    rw [FreeSemigroup.length_of] at hu; omega
  | ih2 i w₂ ih₁ ih₂ =>
    have hmul : MonoidAlgebra.single (FreeSemigroup.of i * w₂) (1 : ℚ) =
        MonoidAlgebra.single (FreeSemigroup.of i) (1 : ℚ) * MonoidAlgebra.single w₂ (1 : ℚ) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, map_mul]
    rw [FreeSemigroup.length_mul] at hu
    exact coeff_mul_eq_zero_of_length_lt_add _ _ ih₁ ih₂ u hu

/-- The `T_0`-ideal of all polynomials in `NonUnitalFreeAlgebra ℚ ℕ` supported on words of
length `≥ 10`. -/
noncomputable def degGe10Ideal : NonUnitalTIdeal ℚ ℕ where
  toTwoSidedIdeal := TwoSidedIdeal.mk'
    {f : NonUnitalFreeAlgebra ℚ ℕ | ∀ w : FreeSemigroup ℕ, w.length < 10 → f.coeff w = 0}
    (fun w _ ↦ by simp)
    (fun {f g} hf hg w hw ↦ by
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hf w hw, hg w hw, add_zero])
    (fun {f} hf w hw ↦ by rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, hf w hw, neg_zero])
    (fun {a f} hf w hw ↦ coeff_mul_eq_zero_of_length_lt_add (d₁ := 0) (d₂ := 10) a f
      (fun _ h ↦ by omega) hf w (by omega))
    (fun {f b} hf w hw ↦ coeff_mul_eq_zero_of_length_lt_add (d₁ := 10) (d₂ := 0) f b
      hf (fun _ h ↦ by omega) w (by omega))
  smul_mem' c {f} hf w hw := by
    change (c • f - 0).coeff w = 0
    have hf' : f.coeff w = 0 := by simpa using hf w hw
    rw [sub_zero, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf', smul_zero]
  hom_mem' φ {f} hf w hw := by
    change (φ f - 0).coeff w = 0
    rw [sub_zero]
    have hfsum : f = ∑ u ∈ f.coeff.support,
        (f.coeff u) • MonoidAlgebra.single u (1 : ℚ) := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ext v; simp [MonoidAlgebra.coeff_single]
    rw [hfsum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    have hge10 : 10 ≤ u.length := by
      by_contra h
      have hfu : f.coeff u = 0 := by simpa using hf u (lt_of_not_ge h)
      exact Finsupp.mem_support_iff.mp hu hfu
    rw [coeff_hom_single_eq_zero_of_length_lt φ u w (by omega), smul_zero]

/-- Counterexample for `thm:general sigma` (`main.tex:541-543`) and the `q ≠ 1` general Lemma
(`main.tex:584-586`): in `A = FreeQuotient degGe10Ideal`, for `i = 3, j = 6, n = 10` and
`σ = embedMiddle 3 4 (Fin.cycleRange 2)`, `σ` fixes `< 3` and `≥ 6` without fixing `3` or `5`,
`A` satisfies BOTH `f_σ` (`q = 1`) and `x_1⋯x_{10} = 2 x_σ` (`q = 2 ≠ 1`), yet at
`k = 9 ≥ 2 * (6 - 3) + 1 = 7`, `τ = swap ⟨3, _⟩ ⟨4, _⟩` fixes `< 3` and `≥ 9 - 4 = 5` while
`¬ SatisfiesPermId ℚ A (by omega : 0 < 9) τ`. -/
theorem erratum_general_sigma_degree_bound :
    let A := FreeQuotient degGe10Ideal
    let σ : Perm (Fin 10) := embedMiddle 3 4 (Fin.cycleRange (2 : Fin 3))
    let τ : Perm (Fin 9) := swap ⟨3, by omega⟩ ⟨4, by omega⟩
    (∀ x : Fin 10, x.1 < 3 → σ x = x) ∧
    (∀ x : Fin 10, 6 ≤ x.1 → σ x = x) ∧
    σ ⟨3, by omega⟩ ≠ ⟨3, by omega⟩ ∧
    σ ⟨5, by omega⟩ ≠ ⟨5, by omega⟩ ∧
    SatisfiesPermId ℚ A (by omega : 0 < 10) σ ∧
    SatisfiesQPermId ℚ A (by omega : 0 < 10) (2 : ℚ) σ ∧
    (2 * (6 - 3) + 1 ≤ 9) ∧
    (∀ x : Fin 9, x.1 < 3 → τ x = x) ∧
    (∀ x : Fin 9, 9 - (10 - 6) ≤ x.1 → τ x = x) ∧
    ¬ SatisfiesPermId ℚ A (by omega : 0 < 9) τ := by
  dsimp only
  have hmem10 : ∀ (q : ℚ) (μ : Perm (Fin 10)),
      qPermPolyNat ℚ (by omega : 0 < 10) q μ ∈ degGe10Ideal := by
    intro q μ w hw
    change (qPermPolyNat ℚ (by omega : 0 < 10) q μ - 0).coeff w = 0
    rw [sub_zero, qPermPolyNat_def, qPermPoly_def, map_sub, map_smul,
      MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    simp only [NonUnitalFreeAlgebra.permMonomial_def, NonUnitalFreeAlgebra.rename_single,
      MonoidAlgebra.coeff_single]
    have h1 : FreeSemigroup.map Fin.val (permWord (by omega : 0 < 10) 1) ≠ w := by
      intro heq; rw [← heq, permWord_def, FreeSemigroup.map_ofFin, length_ofFin_eq] at hw; omega
    have h2 : FreeSemigroup.map Fin.val (permWord (by omega : 0 < 10) μ) ≠ w := by
      intro heq; rw [← heq, permWord_def, FreeSemigroup.map_ofFin, length_ofFin_eq] at hw; omega
    simp [h1, h2]
  refine ⟨fun x hx ↦ embedMiddle_apply_lt _ hx, fun x hx ↦ embedMiddle_apply_ge _ hx,
    ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have h3 : (⟨3, by omega⟩ : Fin 10) = middleEmb 3 3 4 0 := Fin.ext (by rw [middleEmb_apply]; rfl)
    rw [h3, embedMiddle_apply_middle]
    intro h
    have hv := congrArg Fin.val h
    rw [middleEmb_apply, middleEmb_apply] at hv
    have h0 : (Fin.cycleRange (2 : Fin 3) 0).1 = 1 := by decide
    rw [h0] at hv; simp at hv
  · have h5 : (⟨5, by omega⟩ : Fin 10) = middleEmb 3 3 4 2 := Fin.ext (by rw [middleEmb_apply]; rfl)
    rw [h5, embedMiddle_apply_middle]
    intro h
    have hv := congrArg Fin.val h
    rw [middleEmb_apply, middleEmb_apply] at hv
    have h2 : (Fin.cycleRange (2 : Fin 3) 2).1 = 0 := by decide
    rw [h2] at hv; simp at hv
  · rw [satisfiesPermId_freeQuotient_iff, ← qPermPolyNat_one]
    exact hmem10 1 _
  · rw [satisfiesQPermId_freeQuotient_iff]
    exact hmem10 2 _
  · intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; simp at hx)
      (by intro h; subst h; simp at hx)
  · intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; simp at hx)
      (by intro h; subst h; simp at hx)
  · rw [satisfiesPermId_freeQuotient_iff]
    intro hmem
    have hne : permPolyNat ℚ (by omega : 0 < 9)
        (swap (⟨3, by omega⟩ : Fin 9) ⟨4, by omega⟩) ≠ 0 := by
      intro h0
      have hsat : SatisfiesPermId ℚ (NonUnitalFreeAlgebra ℚ ℕ) (by omega : 0 < 9)
          (swap (⟨3, by omega⟩ : Fin 9) ⟨4, by omega⟩) := by
        rw [satisfiesPermId_iff_nat]; intro v; rw [h0, map_zero]
      exact not_satisfiesPermId_nonUnitalFreeAlgebra (by omega : 0 < 9)
        (by intro h1; have := congrArg (fun p : Perm (Fin 9) ↦ p ⟨3, by omega⟩) h1; simp at this)
        hsat
    apply hne
    ext w
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hlt : w.length < 10
    · simpa using hmem w hlt
    · rw [permPolyNat_def, permPoly_def, map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      simp only [NonUnitalFreeAlgebra.permMonomial_def, NonUnitalFreeAlgebra.rename_single,
        MonoidAlgebra.coeff_single]
      have h1 : FreeSemigroup.map Fin.val (permWord (by omega : 0 < 9) 1) ≠ w := by
        intro heq; rw [← heq, permWord_def, FreeSemigroup.map_ofFin, length_ofFin_eq] at hlt; omega
      have h2 : FreeSemigroup.map Fin.val
          (permWord (by omega : 0 < 9) (swap (3 : Fin 9) 4)) ≠ w := by
        intro heq; rw [← heq, permWord_def, FreeSemigroup.map_ofFin, length_ofFin_eq] at hlt; omega
      simp [h1, h2]

end Erratum5

end Papers.arxiv_2407_09666
