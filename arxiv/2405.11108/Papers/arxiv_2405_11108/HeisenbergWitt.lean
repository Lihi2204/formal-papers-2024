module

public import Papers.arxiv_2405_11108.HeisenbergWittDefs
public import Papers.arxiv_2405_11108.WittGroup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# $\frac{1}{2}$-Derivations and Transposed Poisson Structures on $HW_n(G)$

Classifies all $\frac{1}{2}$-derivations and transposed Poisson algebra structures on the
not-finitely graded Heisenberg-Witt Lie algebra `HeisenbergWitt G n` (`HW_n(G)`) over `ℂ` for
every nontrivial additive subgroup `G : AddSubgroup ℂ` and every `n : ℤ`.

## Main declarations

- `Papers.arxiv_2405_11108.wittToHeisenberg`, `Papers.arxiv_2405_11108.projWitt`: Lie
  algebra embedding `WittGroup G n →ₗ⁅ℂ⁆ HeisenbergWitt G n` and linear projection onto `L`.
- `Papers.arxiv_2405_11108.homogeneous_halfDeriv_L_lVal`,
  `Papers.arxiv_2405_11108.homogeneous_halfDeriv_H_lVal`,
  `Papers.arxiv_2405_11108.homogeneous_halfDeriv_H_hVal`,
  `Papers.arxiv_2405_11108.homogeneous_halfDeriv_L_hVal`,
  `Papers.arxiv_2405_11108.homogeneous_halfDeriv_recurrence`: classification of homogeneous
  `1/2`-derivations on `HeisenbergWitt G n` and the recurrence `(n10)`.
- `Papers.arxiv_2405_11108.halfDeriv_zero`, `Papers.arxiv_2405_11108.shiftSumZero`,
  `Papers.arxiv_2405_11108.isHalfDerivation_shiftSum_zero`: complete classification of
  `1/2`-derivations on `HeisenbergWitt G 0` (`n = 0`).
- `Papers.arxiv_2405_11108.halfDeriv_trivial_of_ne_zero`,
  `Papers.arxiv_2405_11108.main3_ne_zero_literal`,
  `Papers.arxiv_2405_11108.errata_main3_no_nonzero_finsupp`,
  `Papers.arxiv_2405_11108.errata_main3_clause_i_counterexample`,
  `Papers.arxiv_2405_11108.errata_main3_clause_ii_counterexample`: sharp triviality for
  `n ≠ 0` and statement errata refutations for the recurrence clauses `(i)` and `(ii)`.
- `Papers.arxiv_2405_11108.eq_zero_of_isTransposedPoissonMul`,
  `Papers.arxiv_2405_11108.not_isTransposedPoissonAlgebra`: absence of nontrivial transposed
  Poisson structures on `HeisenbergWitt G n` for all `n : ℤ`.

## Source correspondence

From `main.tex` (`\section{... HW_n(G)}`, `arXiv:2405.11108`):
- Theorem `\label{main3}` (`main.tex:1066-1068, 1071-1091`), Part `n = 0`: `halfDeriv_zero`,
  `isHalfDerivation_shiftSum_zero`.
- Proof Parts I–III (`main.tex:1180-1337`), equations `(\ref{n1})`–`(\ref{n28})` and `(\ref{n10})`:
  `homogeneous_halfDeriv_H_lVal`, `homogeneous_halfDeriv_H_hVal`,
  `homogeneous_halfDeriv_L_hVal`, `homogeneous_halfDeriv_recurrence`.
- Theorem `\label{main3}`, Part `n ≠ 0` (`main.tex:1076-1090`):
  `halfDeriv_trivial_of_ne_zero`, `main3_ne_zero_literal`.
- Final Theorem (`main.tex:1340-1350, 1353-1361`): `eq_zero_of_isTransposedPoissonMul`,
  `not_isTransposedPoissonAlgebra`.

## Formalization Notes

In Theorem `\label{main3}` (`main.tex:1076-1090`, `arXiv:2405.11108`), when `n ≠ 0` and
`d ≠ 0`:
1. Because every element of `HW_n(G)` has finite support, any finitely supported sequence
   satisfying `(\ref{n10})` is identically zero (`errata_main3_no_nonzero_finsupp`), so every
   `1/2`-derivation of `HW_n(G)` is trivial (`halfDeriv_trivial_of_ne_zero`).
2. Clause `(i)` (`main.tex:1086`) starts the product at `p = 1` instead of `p = 0`, omitting the
   factor `m` (`errata_main3_clause_i_counterexample`).
3. Clause `(ii)` (`main.tex:1088`) uses `t < 0` in the product upper bound `∏_{p=1}^t` (empty
   product) and writes `d^t` instead of `d^{-t}` (`errata_main3_clause_ii_counterexample`).
4. In the final theorem (`main.tex:1353-1354`), the `n = 0` sum omits `d = 0` (`0 ∈ G ∩ ℤ`),
   which is eliminated by equating `L`- and `H`-components in `eq_zero_of_isTransposedPoissonMul`.
-/

public section

namespace Papers.arxiv_2405_11108

section WittSubalgebraEmbedding

private lemma wittGroupIndexEquiv_apply (G : AddSubgroup ℂ) (α : G) (i : ℤ) :
    wittGroupIndexEquiv G (α, i) = (α, intSubmonoidEquiv i) := rfl

private lemma wittDeriv_domCongr (G : AddSubgroup ℂ) (n : ℤ)
    (u : AddMonoidAlgebra ℂ (G × ℤ)) :
    AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) (hwDeriv G n u) =
      wittDeriv G intSubmonoid ⟨(n : ℂ), n, rfl⟩
        (AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) u) := by
  induction u using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨g, i⟩
    simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    rw [hwDeriv_single, map_add, map_smul, map_smul, AddMonoidAlgebra.domCongr_single,
      AddMonoidAlgebra.domCongr_single, wittGroupIndexEquiv_apply, wittGroupIndexEquiv_apply,
      wittDeriv_single]
    have h1 : (intSubmonoidEquiv i : ℂ) = (i : ℂ) := by rw [intSubmonoidEquiv_apply]
    have h2 : intSubmonoidEquiv i + (⟨(n : ℂ), n, rfl⟩ : intSubmonoid) =
        intSubmonoidEquiv (i + n) := by
      rw [← intSubmonoidEquiv_apply n, ← map_add]
    rw [h1, h2]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

private lemma domCongr_symm_wittDeriv (G : AddSubgroup ℂ) (n : ℤ)
    (v : AddMonoidAlgebra ℂ (G × intSubmonoid)) :
    (AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).symm
        (wittDeriv G intSubmonoid ⟨(n : ℂ), n, rfl⟩ v) =
      hwDeriv G n ((AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).symm v) := by
  let e := AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)
  apply e.injective
  rw [e.apply_symm_apply, wittDeriv_domCongr, e.apply_symm_apply]

/-- Canonical Lie algebra embedding of `WittGroup G n` onto the `L`-subalgebra of
`HeisenbergWitt G n`. -/
@[expose] noncomputable def wittToHeisenberg (G : AddSubgroup ℂ) (n : ℤ) :
    WittGroup G n →ₗ⁅ℂ⁆ HeisenbergWitt G n where
  toFun x := ⟨(AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).symm x.val, 0⟩
  map_add' _ _ := HeisenbergWitt.ext (by simp) (by simp)
  map_smul' _ _ := HeisenbergWitt.ext (by simp) (by simp)
  map_lie' {x y} := by
    apply HeisenbergWitt.ext
    · simp only [WittAlgebra.lie_val, LinearMap.wronskianBracket_apply, map_sub, map_mul,
        domCongr_symm_wittDeriv, HeisenbergWitt.lie_lVal]
    · simp

/-- Explicit component evaluation of `wittToHeisenberg`. -/
theorem wittToHeisenberg_apply (G : AddSubgroup ℂ) (n : ℤ) (x : WittGroup G n) :
    wittToHeisenberg G n x =
      ⟨(AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).symm x.val, 0⟩ := rfl

/-- `wittToHeisenberg` sends the Witt basis element `WittGroup.L α i` to
`HeisenbergWitt.L G n α i`. -/
@[simp]
theorem wittToHeisenberg_L (G : AddSubgroup ℂ) (n : ℤ) (α : G) (i : ℤ) :
    wittToHeisenberg G n (WittGroup.L α i) = HeisenbergWitt.L G n α i := by
  apply HeisenbergWitt.ext
  · rw [wittToHeisenberg_apply, WittGroup.L_def, WittAlgebra.L_val, HeisenbergWitt.L_lVal]
    let e := AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)
    apply e.injective
    rw [e.apply_symm_apply, AddMonoidAlgebra.domCongr_single, wittGroupIndexEquiv_apply,
      intSubmonoidEquiv_apply]
  · simp [wittToHeisenberg_apply]

/-- `wittToHeisenberg` preserves `G`-grading. -/
theorem wittToHeisenberg_mem_grading (G : AddSubgroup ℂ) (n : ℤ) {d : G}
    {x : WittGroup G n} (hx : x ∈ WittAlgebra.grading G intSubmonoid ⟨(n : ℂ), n, rfl⟩ d) :
    wittToHeisenberg G n x ∈ HeisenbergWitt.grading G n d := by
  rw [HeisenbergWitt.mem_grading_iff]
  intro g i hgd
  rw [WittAlgebra.mem_grading_iff] at hx
  refine ⟨?_, by simp [wittToHeisenberg_apply]⟩
  rw [wittToHeisenberg_apply]
  change ((AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).symm x.val).coeff (g, i) = 0
  have he : ((AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).symm x.val).coeff (g, i) =
      x.val.coeff (wittGroupIndexEquiv G (g, i)) := by
    let e := AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)
    have h1 := AddMonoidAlgebra.coeff_domCongr (R := ℂ) (A := ℂ) (wittGroupIndexEquiv G)
      (e.symm x.val) (wittGroupIndexEquiv G (g, i))
    rw [e.apply_symm_apply, (wittGroupIndexEquiv G).symm_apply_apply] at h1
    exact h1.symm
  rw [he, wittGroupIndexEquiv_apply]
  exact hx g (intSubmonoidEquiv i) hgd

/-- Canonical `ℂ`-linear projection of `HeisenbergWitt G n` onto `WittGroup G n` retaining the
`L`-component and annihilating the `H`-component. -/
@[expose] noncomputable def projWitt (G : AddSubgroup ℂ) (n : ℤ) :
    HeisenbergWitt G n →ₗ[ℂ] WittGroup G n where
  toFun x := ⟨AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) x.lVal⟩
  map_add' _ _ := WittAlgebra.ext (by simp)
  map_smul' _ _ := WittAlgebra.ext (by simp)

/-- Explicit component evaluation of `projWitt`. -/
theorem projWitt_apply (G : AddSubgroup ℂ) (n : ℤ) (x : HeisenbergWitt G n) :
    projWitt G n x = ⟨AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) x.lVal⟩ := rfl

/-- `projWitt` sends `HeisenbergWitt.L G n α i` to `WittGroup.L α i`. -/
@[simp]
theorem projWitt_L (G : AddSubgroup ℂ) (n : ℤ) (α : G) (i : ℤ) :
    projWitt G n (HeisenbergWitt.L G n α i) = WittGroup.L α i := by
  apply WittAlgebra.ext
  rw [projWitt_apply, HeisenbergWitt.L_lVal, AddMonoidAlgebra.domCongr_single,
    wittGroupIndexEquiv_apply, intSubmonoidEquiv_apply, WittGroup.L_def, WittAlgebra.L_val]

/-- `projWitt` annihilates `HeisenbergWitt.H G n α i`. -/
@[simp]
theorem projWitt_H (G : AddSubgroup ℂ) (n : ℤ) (α : G) (i : ℤ) :
    projWitt G n (HeisenbergWitt.H G n α i) = 0 := by
  apply WittAlgebra.ext
  simp [projWitt_apply]

/-- `projWitt` is a left inverse to `wittToHeisenberg`. -/
@[simp]
theorem projWitt_wittToHeisenberg (G : AddSubgroup ℂ) (n : ℤ) (x : WittGroup G n) :
    projWitt G n (wittToHeisenberg G n x) = x := by
  apply WittAlgebra.ext
  rw [projWitt_apply, wittToHeisenberg_apply]
  exact (AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).apply_symm_apply x.val

/-- `projWitt` preserves `G`-grading. -/
theorem projWitt_mem_grading (G : AddSubgroup ℂ) (n : ℤ) {d : G}
    {x : HeisenbergWitt G n} (hx : x ∈ HeisenbergWitt.grading G n d) :
    projWitt G n x ∈ WittAlgebra.grading G intSubmonoid ⟨(n : ℂ), n, rfl⟩ d := by
  rw [WittAlgebra.mem_grading_iff]
  intro g f hgd
  rw [HeisenbergWitt.mem_grading_iff] at hx
  rw [projWitt_apply]
  change (AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) x.lVal).coeff (g, f) = 0
  rw [AddMonoidAlgebra.coeff_domCongr]
  exact (hx g (intSubmonoidEquiv.symm f) hgd).1

/-- `projWitt` intertwines right brackets with `wittToHeisenberg G n y` into `WittGroup G n`. -/
theorem projWitt_lie_wittToHeisenberg (G : AddSubgroup ℂ) (n : ℤ)
    (x : HeisenbergWitt G n) (y : WittGroup G n) :
    projWitt G n ⁅x, wittToHeisenberg G n y⁆ = ⁅projWitt G n x, y⁆ := by
  apply WittAlgebra.ext
  simp only [projWitt_apply, wittToHeisenberg_apply, HeisenbergWitt.lie_lVal,
    WittAlgebra.lie_val, LinearMap.wronskianBracket_apply, map_sub, map_mul]
  rw [(AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).apply_symm_apply,
    wittDeriv_domCongr,
    (AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)).apply_symm_apply,
    wittDeriv_domCongr]

/-- `projWitt` intertwines left brackets with `wittToHeisenberg G n y` into `WittGroup G n`. -/
theorem projWitt_wittToHeisenberg_lie (G : AddSubgroup ℂ) (n : ℤ)
    (y : WittGroup G n) (x : HeisenbergWitt G n) :
    projWitt G n ⁅wittToHeisenberg G n y, x⁆ = ⁅y, projWitt G n x⁆ := by
  rw [← lie_skew, map_neg, projWitt_lie_wittToHeisenberg, lie_skew]

private lemma isHomogeneousDeltaDerivation_projWitt_comp {G : AddSubgroup ℂ} {n : ℤ} {d : G}
    {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ) :
    LieAlgebra.IsHomogeneousDeltaDerivation
      (WittAlgebra.grading G intSubmonoid ⟨(n : ℂ), n, rfl⟩) ((2 : ℂ)⁻¹) d
      (projWitt G n ∘ₗ ψ ∘ₗ (wittToHeisenberg G n).toLinearMap) := by
  rw [LieAlgebra.isHomogeneousDeltaDerivation_iff]
  refine ⟨?_, fun g x hx ↦
    projWitt_mem_grading G n (hψ.map_mem (wittToHeisenberg_mem_grading G n hx))⟩
  rw [LieAlgebra.isDeltaDerivation_iff]
  intro x y
  change projWitt G n (ψ (wittToHeisenberg G n ⁅x, y⁆)) =
    (2 : ℂ)⁻¹ • (⁅projWitt G n (ψ (wittToHeisenberg G n x)), y⁆ +
      ⁅x, projWitt G n (ψ (wittToHeisenberg G n y))⁆)
  rw [LieHom.map_lie,
    hψ.isDeltaDerivation.map_lie (wittToHeisenberg G n x) (wittToHeisenberg G n y),
    map_smul, map_add, projWitt_lie_wittToHeisenberg, projWitt_wittToHeisenberg_lie]

end WittSubalgebraEmbedding

section HomogeneousHalfDeriv

private lemma exists_ne_zero_of_ne_bot {G : AddSubgroup ℂ} (hG : G ≠ ⊥) :
    ∃ α : G, α ≠ 0 := by
  by_contra h
  push Not at h
  apply hG
  ext x
  simp only [AddSubgroup.mem_bot]
  exact ⟨fun hx ↦ congrArg Subtype.val (h ⟨x, hx⟩), fun hx ↦ hx ▸ G.zero_mem⟩

private lemma coe_ne_zero_of_ne_zero {G : AddSubgroup ℂ} {α : G} (hα : α ≠ 0) :
    (α : ℂ) ≠ 0 :=
  mt ZeroMemClass.coe_eq_zero.mp hα

private lemma lVal_sum {G : AddSubgroup ℂ} {n : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → HeisenbergWitt G n) : (∑ i ∈ s, f i).lVal = ∑ i ∈ s, (f i).lVal :=
  map_sum (AddMonoidHom.mk ⟨fun x : HeisenbergWitt G n ↦ x.lVal, rfl⟩ fun _ _ ↦ rfl) f s

private lemma hVal_sum {G : AddSubgroup ℂ} {n : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → HeisenbergWitt G n) : (∑ i ∈ s, f i).hVal = ∑ i ∈ s, (f i).hVal :=
  map_sum (AddMonoidHom.mk ⟨fun x : HeisenbergWitt G n ↦ x.hVal, rfl⟩ fun _ _ ↦ rfl) f s

private lemma addMonoidAlgebra_coeff_sum_eval {G : AddSubgroup ℂ} {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℂ (G × ℤ)) (p : G × ℤ) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma coeff_mul_single {G : AddSubgroup ℂ} (u : AddMonoidAlgebra ℂ (G × ℤ))
    (β g : G) (j k : ℤ) :
    (u * AddMonoidAlgebra.single (β, j) (1 : ℂ)).coeff (g, k) = u.coeff (g - β, k - j) := by
  induction u using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨g', i'⟩
    simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, AddMonoidAlgebra.single_mul_single,
      mul_one, Prod.mk_add_mk, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff]
    have hiff : (g' + β = g ∧ i' + j = k) ↔ (g' = g - β ∧ i' = k - j) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨eq_sub_of_add_eq h1, eq_sub_of_add_eq h2⟩,
       fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, sub_add_cancel], by rw [h2, sub_add_cancel]⟩⟩
    simp only [hiff]
  | add x y hx hy => simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx]

private lemma coeff_single_mul {G : AddSubgroup ℂ} (u : AddMonoidAlgebra ℂ (G × ℤ))
    (α g : G) (i k : ℤ) :
    (AddMonoidAlgebra.single (α, i) (1 : ℂ) * u).coeff (g, k) = u.coeff (g - α, k - i) := by
  rw [mul_comm, coeff_mul_single]

private lemma coeff_hwDeriv (G : AddSubgroup ℂ) (n : ℤ)
    (u : AddMonoidAlgebra ℂ (G × ℤ)) (g : G) (k : ℤ) :
    (hwDeriv G n u).coeff (g, k) =
      (g : ℂ) * u.coeff (g, k) + ((k : ℂ) - n) * u.coeff (g, k - n) := by
  induction u using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨g', i'⟩
    simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, hwDeriv_single,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Prod.ext_iff]
    by_cases hg : g' = g
    · subst hg
      by_cases hi : i' = k
      · subst hi
        by_cases hn : n = 0
        · subst hn; simp
        · have hne1 : ¬ i' + n = i' := by omega
          have hne2 : ¬ i' = i' - n := by omega
          simp [hne1, hne2]
      · by_cases hin : i' + n = k
        · have hisub : i' = k - n := eq_sub_of_add_eq hin
          subst hisub; simp [hi]
        · have hne : ¬ i' = k - n := fun h ↦ hin (by omega)
          simp [hi, hin, hne]
    · simp [hg]
  | add x y hx hy =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]; ring
  | smul r x hx =>
    simp only [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hx]; ring

private lemma lie_L_left_lVal_coeff (G : AddSubgroup ℂ) (n : ℤ)
    (α β d : G) (i k : ℤ) (x : HeisenbergWitt G n) :
    (⁅HeisenbergWitt.L G n α i, x⁆).lVal.coeff (α + β + d, k) =
      ((β : ℂ) + d - α) * x.lVal.coeff (β + d, k - i) +
        ((k : ℂ) - 2 * i - n) * x.lVal.coeff (β + d, k - i - n) := by
  have h1 : α + β + d - α = β + d := by abel
  rw [HeisenbergWitt.lie_lVal, HeisenbergWitt.L_lVal, hwDeriv_single, mul_add, mul_smul_comm,
    mul_smul_comm, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    coeff_single_mul, coeff_mul_single, coeff_mul_single, h1, coeff_hwDeriv, AddSubgroup.coe_add]
  have hk : k - (i + n) = k - i - n := by omega
  rw [hk]; push_cast; ring

private lemma lie_L_left_hVal_coeff (G : AddSubgroup ℂ) (n : ℤ)
    (α β d : G) (i k : ℤ) (x : HeisenbergWitt G n) :
    (⁅HeisenbergWitt.L G n α i, x⁆).hVal.coeff (α + β + d, k) =
      ((β : ℂ) + d) * x.hVal.coeff (β + d, k - i) +
        ((k : ℂ) - i - n) * x.hVal.coeff (β + d, k - i - n) := by
  have h1 : α + β + d - α = β + d := by abel
  rw [HeisenbergWitt.lie_hVal, HeisenbergWitt.L_lVal, HeisenbergWitt.L_hVal, map_zero, mul_zero,
    sub_zero, coeff_single_mul, h1, coeff_hwDeriv, AddSubgroup.coe_add]
  push_cast; ring

private lemma lie_H_right_hVal_coeff (G : AddSubgroup ℂ) (n : ℤ)
    (α β d : G) (j k : ℤ) (x : HeisenbergWitt G n) :
    (⁅x, HeisenbergWitt.H G n β j⁆).hVal.coeff (α + β + d, k) =
      (β : ℂ) * x.lVal.coeff (α + d, k - j) +
        (j : ℂ) * x.lVal.coeff (α + d, k - j - n) := by
  have h1 : α + β + d - β = α + d := by abel
  have hk : k - (j + n) = k - j - n := by omega
  rw [HeisenbergWitt.lie_hVal, HeisenbergWitt.H_lVal, HeisenbergWitt.H_hVal, zero_mul, sub_zero,
    hwDeriv_single, mul_add, mul_smul_comm, mul_smul_comm, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, coeff_mul_single,
    coeff_mul_single, h1, hk]

private lemma lie_L_right_hVal_coeff (G : AddSubgroup ℂ) (n : ℤ)
    (α β d : G) (j k : ℤ) (x : HeisenbergWitt G n) :
    (⁅x, HeisenbergWitt.L G n β j⁆).hVal.coeff (α + β + d, k) =
      -(((α : ℂ) + d) * x.hVal.coeff (α + d, k - j) +
        ((k : ℂ) - j - n) * x.hVal.coeff (α + d, k - j - n)) := by
  rw [← lie_skew, HeisenbergWitt.neg_hVal, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    add_comm α β, add_assoc β α d, ← add_assoc β α d, lie_L_left_hVal_coeff]

private lemma lie_H_left_hVal_coeff (G : AddSubgroup ℂ) (n : ℤ)
    (α β d : G) (i k : ℤ) (x : HeisenbergWitt G n) :
    (⁅HeisenbergWitt.H G n α i, x⁆).hVal.coeff (α + β + d, k) =
      -((α : ℂ) * x.lVal.coeff (β + d, k - i) +
        (i : ℂ) * x.lVal.coeff (β + d, k - i - n)) := by
  rw [← lie_skew, HeisenbergWitt.neg_hVal, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    add_comm α β, add_assoc β α d, ← add_assoc β α d, lie_H_right_hVal_coeff]

/-- The `L`-component of a homogeneous `1/2`-derivation `ψ` of `HeisenbergWitt G n` (`G ≠ ⊥`)
on `HeisenbergWitt.L G n α i` is shifted multiplication by `(ψ (HeisenbergWitt.L G n 0 0)).lVal`. -/
theorem homogeneous_halfDeriv_L_lVal {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} {d : G}
    {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ)
    (α : G) (i : ℤ) :
    (ψ (HeisenbergWitt.L G n α i)).lVal =
      AddMonoidAlgebra.single (α, i) 1 * (ψ (HeisenbergWitt.L G n 0 0)).lVal := by
  let ψW := projWitt G n ∘ₗ ψ ∘ₗ (wittToHeisenberg G n).toLinearMap
  have hw := homogeneous_halfDeriv_wittAlgebra hG (isHomogeneousDeltaDerivation_projWitt_comp hψ)
    (WittGroup.L α i)
  let e := AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)
  have hval := congrArg (fun z : WittGroup G n ↦ e.symm z.val) hw
  have hL : ψW (WittGroup.L α i) = projWitt G n (ψ (HeisenbergWitt.L G n α i)) := by simp [ψW]
  have h0 : (0 : intSubmonoid) = ⟨((0 : ℤ) : ℂ), 0, rfl⟩ := Subtype.ext Int.cast_zero.symm
  have hL0 : ψW (WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ 0 0) =
      projWitt G n (ψ (HeisenbergWitt.L G n 0 0)) := by
    rw [h0, ← WittGroup.L_def]; simp [ψW]
  rw [hL, hL0, projWitt_apply, projWitt_apply] at hval
  change e.symm (e (ψ (HeisenbergWitt.L G n α i)).lVal) =
    e.symm ((WittGroup.L α i).val * e (ψ (HeisenbergWitt.L G n 0 0)).lVal) at hval
  rw [e.symm_apply_apply, map_mul, e.symm_apply_apply] at hval
  rw [hval]
  congr 1
  rw [WittGroup.L_def, WittAlgebra.L_val]
  apply e.injective
  rw [e.apply_symm_apply, AddMonoidAlgebra.domCongr_single, wittGroupIndexEquiv_apply,
    intSubmonoidEquiv_apply]

/-- Coefficient formula for the `L`-component of `ψ (HeisenbergWitt.L G n α i)`. -/
theorem homogeneous_halfDeriv_L_lVal_coeff {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} {d : G}
    {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ)
    (α : G) (i k : ℤ) :
    (ψ (HeisenbergWitt.L G n α i)).lVal.coeff (α + d, k) =
      (ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k - i) := by
  rw [homogeneous_halfDeriv_L_lVal hG hψ α i, coeff_single_mul, add_sub_cancel_left]

/-- Part I of Theorem `main3`: for any homogeneous `1/2`-derivation `ψ` of `HeisenbergWitt G n`
(`G ≠ ⊥`), `(ψ (HeisenbergWitt.H G n α i)).lVal = 0`. -/
theorem homogeneous_halfDeriv_H_lVal {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} {d : G}
    {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ)
    (α : G) (i : ℤ) :
    (ψ (HeisenbergWitt.H G n α i)).lVal = 0 := by
  let f : G → ℤ → ℤ → ℂ := fun g m k ↦ (ψ (HeisenbergWitt.H G n g m)).lVal.coeff (g + d, k)
  have hhalf := (isHalfDerivation_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hψ.isDeltaDerivation
  have hn1 : ∀ (a b : G) (p q k : ℤ),
      (b : ℂ) * f a p (k - q) + (q : ℂ) * f a p (k - q - n) =
        (a : ℂ) * f b q (k - p) + (p : ℂ) * f b q (k - p - n) := by
    intro a b p q k
    have hbr := hhalf (HeisenbergWitt.H G n a p) (HeisenbergWitt.H G n b q)
    rw [HeisenbergWitt.lie_H_H, map_zero, smul_zero] at hbr
    have hc := congrArg (fun z : HeisenbergWitt G n ↦ z.hVal.coeff (a + b + d, k)) hbr.symm
    rw [HeisenbergWitt.add_hVal, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      HeisenbergWitt.zero_hVal, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      lie_H_right_hVal_coeff, lie_H_left_hVal_coeff] at hc
    change (b : ℂ) * f a p (k - q) + (q : ℂ) * f a p (k - q - n) +
      -((a : ℂ) * f b q (k - p) + (p : ℂ) * f b q (k - p - n)) = 0 at hc
    exact sub_eq_zero.mp (by linear_combination hc)
  obtain ⟨α₀, hα₀⟩ := exists_ne_zero_of_ne_bot hG
  have hα₀c : (α₀ : ℂ) ≠ 0 := coe_ne_zero_of_ne_zero hα₀
  have hf00 : ∀ k : ℤ, f 0 0 k = 0 := fun k ↦ by
    have h := hn1 0 α₀ 0 0 k
    simp only [AddSubgroup.coe_zero, Int.cast_zero, zero_mul, sub_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hα₀c
  have hfneg : ∀ (a : G) (k : ℤ), f (-a) 0 k = -f a 0 k := fun a k ↦ by
    by_cases ha : a = 0
    · subst ha; simp [hf00 k]
    · have h := hn1 a (-a) 0 0 k
      simp only [AddSubgroup.coe_neg, Int.cast_zero, zero_mul, sub_zero, add_zero] at h
      have h' : (a : ℂ) * (f (-a) 0 k + f a 0 k) = 0 := by linear_combination -h
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp h').resolve_left (coe_ne_zero_of_ne_zero ha))
  have hn3 : ∀ (a b : G) (p q k : ℤ),
      2 * ((b : ℂ) * f (a + b) (p + q) k + (q : ℂ) * f (a + b) (p + q + n) k) =
        ((b : ℂ) + d - a) * f b q (k - p) + ((k : ℂ) - 2 * p - n) * f b q (k - p - n) := by
    intro a b p q k
    have hbr := hhalf (HeisenbergWitt.L G n a p) (HeisenbergWitt.H G n b q)
    rw [HeisenbergWitt.lie_L_H, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul] at hbr
    have hc := congrArg (fun z : HeisenbergWitt G n ↦ z.lVal.coeff (a + b + d, k)) hbr
    rw [HeisenbergWitt.add_lVal, HeisenbergWitt.add_lVal, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      HeisenbergWitt.smul_lVal, HeisenbergWitt.smul_lVal, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, HeisenbergWitt.lie_lVal, HeisenbergWitt.H_lVal, zero_mul, map_zero, mul_zero,
      sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, zero_add,
      lie_L_left_lVal_coeff] at hc
    change 2 * (b : ℂ) * f (a + b) (p + q) k + 2 * (q : ℂ) * f (a + b) (p + q + n) k =
      ((b : ℂ) + d - a) * f b q (k - p) + ((k : ℂ) - 2 * p - n) * f b q (k - p - n) at hc
    linear_combination hc
  have hn2 : ∀ (a : G) (k : ℤ),
      ((d : ℂ) - 2 * a) * f (-a) 0 k + ((k : ℂ) - n) * f (-a) 0 (k - n) = 0 := fun a k ↦ by
    have h := hn3 a (-a) 0 0 k
    rw [add_neg_cancel, add_zero, Int.cast_zero, zero_mul, add_zero, sub_zero,
      AddSubgroup.coe_neg] at h
    simp only [hf00, mul_zero] at h
    linear_combination -h
  have hfa0 : ∀ (a : G) (k : ℤ), f a 0 k = 0 := fun a k ↦ by
    by_cases ha : a = 0
    · subst ha; exact hf00 k
    · have h1 := hn2 a k; have h2 := hn2 (-a) k
      rw [neg_neg, AddSubgroup.coe_neg] at h2; rw [hfneg, hfneg] at h1
      have h4a : (4 : ℂ) * (a : ℂ) * f a 0 k = 0 := by linear_combination h1 + h2
      exact (mul_eq_zero.mp h4a).resolve_left
        (mul_ne_zero (by norm_num) (coe_ne_zero_of_ne_zero ha))
  have hf_all : ∀ (a : G) (p k : ℤ), f a p k = 0 := fun a p k ↦ by
    have h := hn1 a α₀ p 0 k
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero, hfa0, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hα₀c
  apply AddMonoidAlgebra.coeff_inj.mp
  ext ⟨g, k⟩
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hg : g = α + d
  · subst hg; exact hf_all α i k
  · have hmem : ψ (HeisenbergWitt.H G n α i) ∈ HeisenbergWitt.grading G n (d + α) :=
      hψ.map_mem (HeisenbergWitt.H_mem_grading G n α i)
    rw [HeisenbergWitt.mem_grading_iff, add_comm d α] at hmem
    exact (hmem g k hg).1

/-- Part II (coefficients) of Theorem `main3`: for any homogeneous `1/2`-derivation `ψ` of
`HeisenbergWitt G n` (`G ≠ ⊥`), `(ψ (HeisenbergWitt.H G n α i)).hVal.coeff (α + d, k)` equals
`(ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k - i)` and satisfies `(n10)`. -/
theorem homogeneous_halfDeriv_H_hVal_and_recurrence {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {n : ℤ} {d : G} {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ) :
    (∀ (α : G) (i k : ℤ),
      (ψ (HeisenbergWitt.H G n α i)).hVal.coeff (α + d, k) =
        (ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k - i)) ∧
    (∀ k : ℤ,
      (d : ℂ) * (ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k) +
        ((k : ℂ) - n) * (ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k - n) = 0) := by
  let a : ℤ → ℂ := fun k ↦ (ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k)
  let c : G → ℤ → ℤ → ℂ := fun g m k ↦ (ψ (HeisenbergWitt.H G n g m)).hVal.coeff (g + d, k)
  have hhalf := (isHalfDerivation_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hψ.isDeltaDerivation
  have hn4 : ∀ (α β : G) (i j k : ℤ),
      2 * ((β : ℂ) * c (α + β) (i + j) k + (j : ℂ) * c (α + β) (i + j + n) k) =
        (β : ℂ) * a (k - j - i) + (j : ℂ) * a (k - j - n - i) +
          ((β : ℂ) + d) * c β j (k - i) + ((k : ℂ) - i - n) * c β j (k - i - n) := by
    intro α β i j k
    have hbr := hhalf (HeisenbergWitt.L G n α i) (HeisenbergWitt.H G n β j)
    rw [HeisenbergWitt.lie_L_H, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul] at hbr
    have hc := congrArg (fun z : HeisenbergWitt G n ↦ z.hVal.coeff (α + β + d, k)) hbr
    rw [HeisenbergWitt.add_hVal, HeisenbergWitt.add_hVal, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      HeisenbergWitt.smul_hVal, HeisenbergWitt.smul_hVal, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, lie_H_right_hVal_coeff, lie_L_left_hVal_coeff,
      homogeneous_halfDeriv_L_lVal_coeff hG hψ α i (k - j),
      homogeneous_halfDeriv_L_lVal_coeff hG hψ α i (k - j - n)] at hc
    change 2 * (β : ℂ) * c (α + β) (i + j) k + 2 * (j : ℂ) * c (α + β) (i + j + n) k =
      (β : ℂ) * a (k - j - i) + (j : ℂ) * a (k - j - n - i) +
        (((β : ℂ) + d) * c β j (k - i) + ((k : ℂ) - i - n) * c β j (k - i - n)) at hc
    linear_combination hc
  have hn7 : ∀ (β : G) (i k : ℤ),
      2 * (β : ℂ) * c β i k =
        (β : ℂ) * a (k - i) + ((β : ℂ) + d) * c β 0 (k - i) +
          ((k : ℂ) - i - n) * c β 0 (k - i - n) := fun β i k ↦ by
    have h := hn4 0 β i 0 k
    simp only [zero_add, add_zero, Int.cast_zero, zero_mul, sub_zero] at h
    linear_combination h
  have hn8 : ∀ (β : G) (i k : ℤ),
      2 * (β : ℂ) * c 0 i k =
        (β : ℂ) * a (k - i) + ((β : ℂ) + d) * c β 0 (k - i) +
          ((k : ℂ) - i - n) * c β 0 (k - i - n) := fun β i k ↦ by
    have h := hn4 (-β) β i 0 k
    simp only [neg_add_cancel, add_zero, Int.cast_zero, zero_mul, sub_zero] at h
    linear_combination h
  have hceq : ∀ (β : G) (i k : ℤ), c β i k = c 0 i k := fun β i k ↦ by
    by_cases hβ : β = 0
    · subst hβ; rfl
    · have hdiff : 2 * (β : ℂ) * (c β i k - c 0 i k) = 0 := by
        linear_combination hn7 β i k - hn8 β i k
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
        (mul_ne_zero (by norm_num) (coe_ne_zero_of_ne_zero hβ)))
  have hn9 : ∀ k : ℤ, (d : ℂ) * c 0 0 k + ((k : ℂ) - n) * c 0 0 (k - n) = 0 := fun k ↦ by
    have h := hn7 0 0 k
    simp only [AddSubgroup.coe_zero, mul_zero, zero_mul, zero_add, sub_zero, Int.cast_zero] at h
    exact h.symm
  obtain ⟨α₀, hα₀⟩ := exists_ne_zero_of_ne_bot hG
  have hα₀c : (α₀ : ℂ) ≠ 0 := coe_ne_zero_of_ne_zero hα₀
  have hc00 : ∀ k : ℤ, c 0 0 k = a k := fun k ↦ by
    have h := hn7 α₀ 0 k
    simp only [sub_zero, Int.cast_zero] at h
    rw [hceq α₀ 0 k, hceq α₀ 0 (k - n)] at h
    have hdiff : (α₀ : ℂ) * (c 0 0 k - a k) = 0 := by linear_combination h + hn9 k
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hα₀c)
  have hrec : ∀ k : ℤ, (d : ℂ) * a k + ((k : ℂ) - n) * a (k - n) = 0 := fun k ↦ by
    simpa only [hc00] using hn9 k
  have hc_all : ∀ (β : G) (i k : ℤ), c β i k = a (k - i) := fun β i k ↦ by
    rw [hceq β i k]
    have h := hn7 α₀ i k
    rw [hceq α₀ i k, hceq α₀ 0 (k - i), hceq α₀ 0 (k - i - n), hc00, hc00] at h
    have hsub : ((k - i : ℤ) : ℂ) - n = (k : ℂ) - i - n := by push_cast; ring
    have hrec_i := hrec (k - i); rw [hsub] at hrec_i
    have hdiff : 2 * (α₀ : ℂ) * (c 0 i k - a (k - i)) = 0 := by linear_combination h + hrec_i
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) hα₀c))
  exact ⟨hc_all, hrec⟩

/-- Part II (`H`-component) of Theorem `main3`: `(ψ (HeisenbergWitt.H G n α i)).hVal` is shifted
multiplication by `(ψ (HeisenbergWitt.L G n 0 0)).lVal`. -/
theorem homogeneous_halfDeriv_H_hVal {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} {d : G}
    {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ)
    (α : G) (i : ℤ) :
    (ψ (HeisenbergWitt.H G n α i)).hVal =
      AddMonoidAlgebra.single (α, i) 1 * (ψ (HeisenbergWitt.L G n 0 0)).lVal := by
  have hc := (homogeneous_halfDeriv_H_hVal_and_recurrence hG hψ).1
  apply AddMonoidAlgebra.coeff_inj.mp
  ext ⟨g, k⟩
  rw [coeff_single_mul]
  by_cases hg : g = α + d
  · subst hg; rw [add_sub_cancel_left]; exact hc α i k
  · have hmemH : ψ (HeisenbergWitt.H G n α i) ∈ HeisenbergWitt.grading G n (d + α) :=
      hψ.map_mem (HeisenbergWitt.H_mem_grading G n α i)
    have hmemL0 : ψ (HeisenbergWitt.L G n 0 0) ∈ HeisenbergWitt.grading G n (d + 0) :=
      hψ.map_mem (HeisenbergWitt.L_mem_grading G n 0 0)
    rw [HeisenbergWitt.mem_grading_iff, add_comm d α] at hmemH
    rw [HeisenbergWitt.mem_grading_iff, add_zero] at hmemL0
    have hga : g - α ≠ d := fun h ↦ hg (by rw [← h, add_sub_cancel])
    rw [(hmemH g k hg).2, (hmemL0 (g - α) (k - i) hga).1]

/-- Equation `(\ref{n10})` for a homogeneous `1/2`-derivation of `HeisenbergWitt G n` (`G ≠ ⊥`). -/
theorem homogeneous_halfDeriv_recurrence {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} {d : G}
    {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ)
    (k : ℤ) :
    (d : ℂ) * (ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k) +
      ((k : ℂ) - n) * (ψ (HeisenbergWitt.L G n 0 0)).lVal.coeff (d, k - n) = 0 :=
  (homogeneous_halfDeriv_H_hVal_and_recurrence hG hψ).2 k

/-- Part III of Theorem `main3`: for any homogeneous `1/2`-derivation `ψ` of `HeisenbergWitt G n`
(`G ≠ ⊥`), `(ψ (HeisenbergWitt.L G n α i)).hVal = 0`. -/
theorem homogeneous_halfDeriv_L_hVal {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} {d : G}
    {ψ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d ψ)
    (α : G) (i : ℤ) :
    (ψ (HeisenbergWitt.L G n α i)).hVal = 0 := by
  let b : G → ℤ → ℤ → ℂ := fun g m k ↦ (ψ (HeisenbergWitt.L G n g m)).hVal.coeff (g + d, k)
  have hhalf := (isHalfDerivation_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hψ.isDeltaDerivation
  have hn11 : ∀ (α β : G) (i j k : ℤ),
      2 * (((β : ℂ) - α) * b (α + β) (i + j) k + ((j : ℂ) - i) * b (α + β) (i + j + n) k) =
        ((β : ℂ) + d) * b β j (k - i) + ((k : ℂ) - i - n) * b β j (k - i - n) -
          (((α : ℂ) + d) * b α i (k - j) + ((k : ℂ) - j - n) * b α i (k - j - n)) := by
    intro α β i j k
    have hbr := hhalf (HeisenbergWitt.L G n α i) (HeisenbergWitt.L G n β j)
    rw [HeisenbergWitt.lie_L_L, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul] at hbr
    have hc := congrArg (fun z : HeisenbergWitt G n ↦ z.hVal.coeff (α + β + d, k)) hbr
    rw [HeisenbergWitt.add_hVal, HeisenbergWitt.add_hVal, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      HeisenbergWitt.smul_hVal, HeisenbergWitt.smul_hVal, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, lie_L_right_hVal_coeff, lie_L_left_hVal_coeff] at hc
    change 2 * ((β : ℂ) - α) * b (α + β) (i + j) k +
        2 * ((j : ℂ) - i) * b (α + β) (i + j + n) k =
      -(((α : ℂ) + d) * b α i (k - j) + ((k : ℂ) - j - n) * b α i (k - j - n)) +
        (((β : ℂ) + d) * b β j (k - i) + ((k : ℂ) - i - n) * b β j (k - i - n)) at hc
    linear_combination hc
  have hn12 : ∀ (α : G) (k : ℤ),
      ((d : ℂ) - α) * b α 0 k + ((k : ℂ) - n) * b α 0 (k - n) =
        (d : ℂ) * b 0 0 k + ((k : ℂ) - n) * b 0 0 (k - n) := fun α k ↦ by
    have h := hn11 α 0 0 0 k
    simp only [AddSubgroup.coe_zero, add_zero, zero_sub, Int.cast_zero, sub_zero, zero_mul] at h
    linear_combination h
  have hb_symm : ∀ (α : G) (k : ℤ), b α 0 k + b (-α) 0 k = 2 * b 0 0 k := fun α k ↦ by
    by_cases hα : α = 0
    · subst hα; simp; ring
    · have h11 := hn11 α (-α) 0 0 k
      simp only [add_neg_cancel, add_zero, sub_self, Int.cast_zero, zero_mul, sub_zero,
        AddSubgroup.coe_neg] at h11
      have h12 := hn12 α k; have h13 := hn12 (-α) k; rw [AddSubgroup.coe_neg] at h13
      have heq : 2 * (α : ℂ) * (b α 0 k + b (-α) 0 k - 2 * b 0 0 k) = 0 := by
        linear_combination h11 + h13 - h12
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
        (mul_ne_zero (by norm_num) (coe_ne_zero_of_ne_zero hα)))
  have hb_zero_dep : ∀ (α : G) (k : ℤ), b α 0 k = b 0 0 k := fun α k ↦ by
    by_cases hα : α = 0
    · subst hα; rfl
    · have h12 := hn12 α k; have h13 := hn12 (-α) k; rw [AddSubgroup.coe_neg] at h13
      have hadd := hb_symm α k; have hadd_n := hb_symm α (k - n)
      have hdiff : (α : ℂ) * (b α 0 k - b (-α) 0 k) = 0 := by
        linear_combination -h12 - h13 + (d : ℂ) * hadd + ((k : ℂ) - n) * hadd_n
      have heq := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (coe_ne_zero_of_ne_zero hα))
      linear_combination (hadd + heq) / 2
  have hn23 : ∀ (α : G) (i k : ℤ),
      ((d : ℂ) + α) * b α i k - 4 * (α : ℂ) * b 0 i k - 2 * (i : ℂ) * b 0 (i + n) k =
        ((d : ℂ) - α) * b 0 0 (k - i) - ((k : ℂ) - n) * b α i (k - n) +
          ((k : ℂ) - i - n) * b 0 0 (k - i - n) := fun α i k ↦ by
    have h := hn11 α (-α) i 0 k
    simp only [add_neg_cancel, add_zero, AddSubgroup.coe_neg, Int.cast_zero, zero_sub,
      sub_zero] at h
    rw [hb_zero_dep (-α) (k - i), hb_zero_dep (-α) (k - i - n)] at h
    linear_combination h
  have hn24 : ∀ (α : G) (i k : ℤ),
      ((d : ℂ) - α) * b α i k - 2 * (i : ℂ) * b α (i + n) k =
        (d : ℂ) * b 0 0 (k - i) - ((k : ℂ) - n) * b α i (k - n) +
          ((k : ℂ) - i - n) * b 0 0 (k - i - n) := fun α i k ↦ by
    have h := hn11 α 0 i 0 k
    simp only [add_zero, AddSubgroup.coe_zero, Int.cast_zero, zero_sub, sub_zero] at h
    rw [hb_zero_dep 0 (k - i), hb_zero_dep 0 (k - i - n)] at h
    linear_combination h
  have hn25 : ∀ (α : G) (i k : ℤ),
      4 * (α : ℂ) * b 0 i k - 2 * (α : ℂ) * b α i k - (α : ℂ) * b 0 0 (k - i) =
        2 * (i : ℂ) * b α (i + n) k - 2 * (i : ℂ) * b 0 (i + n) k := fun α i k ↦ by
    linear_combination hn24 α i k - hn23 α i k
  have hn26 : ∀ (α : G) (i k : ℤ),
      2 * (α : ℂ) * b α i k - (α : ℂ) * b 0 0 (k - i) =
        2 * (i : ℂ) * b α (i + n) k - 2 * (i : ℂ) * b 0 (i + n) k := fun α i k ↦ by
    have h := hn11 α 0 0 i k
    simp only [add_zero, zero_add, AddSubgroup.coe_zero, Int.cast_zero, sub_zero] at h
    rw [hb_zero_dep α (k - i), hb_zero_dep α (k - i - n)] at h
    have h0 := hn23 0 i k
    simp only [AddSubgroup.coe_zero, add_zero, mul_zero, zero_mul, sub_zero] at h0
    linear_combination -h - h0
  have hb_indep : ∀ (α : G) (i k : ℤ), b α i k = b 0 i k := fun α i k ↦ by
    by_cases hα : α = 0
    · subst hα; rfl
    · have h4a : 4 * (α : ℂ) * (b α i k - b 0 i k) = 0 := by
        linear_combination hn26 α i k - hn25 α i k
      exact sub_eq_zero.mp ((mul_eq_zero.mp h4a).resolve_left
        (mul_ne_zero (by norm_num) (coe_ne_zero_of_ne_zero hα)))
  obtain ⟨α₀, hα₀⟩ := exists_ne_zero_of_ne_bot hG
  have hn28 : ∀ (i k : ℤ), 2 * b 0 i k = b 0 0 (k - i) := fun i k ↦ by
    have h := hn26 α₀ i k
    rw [hb_indep α₀ i k, hb_indep α₀ (i + n) k] at h
    have hdiff : (α₀ : ℂ) * (2 * b 0 i k - b 0 0 (k - i)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (coe_ne_zero_of_ne_zero hα₀))
  have hb00 : ∀ k : ℤ, b 0 0 k = 0 := fun k ↦ by
    have h := hn28 0 k; rw [sub_zero] at h; linear_combination h
  have hb_all : ∀ (α : G) (i k : ℤ), b α i k = 0 := fun α i k ↦ by
    rw [hb_indep]; have h := hn28 i k; rw [hb00] at h; linear_combination h / 2
  apply AddMonoidAlgebra.coeff_inj.mp
  ext ⟨g, k⟩
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hg : g = α + d
  · subst hg; exact hb_all α i k
  · have hmem : ψ (HeisenbergWitt.L G n α i) ∈ HeisenbergWitt.grading G n (d + α) :=
      hψ.map_mem (HeisenbergWitt.L_mem_grading G n α i)
    rw [HeisenbergWitt.mem_grading_iff, add_comm d α] at hmem
    exact (hmem g k hg).2

private lemma gradeProj_isHomogeneous {G : AddSubgroup ℂ} {n : ℤ}
    {φ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n} (hφ : IsHalfDerivation φ) (d : G) :
    LieAlgebra.IsHomogeneousDeltaDerivation (HeisenbergWitt.grading G n) ((2 : ℂ)⁻¹) d
      (LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d) :=
  (isHalfDerivation_def φ ▸ hφ).isHomogeneousDeltaDerivation_gradeProj
    (HeisenbergWitt.grading G n) d

private lemma decompose_grading_lVal_coeff {G : AddSubgroup ℂ} {n : ℤ}
    (y : HeisenbergWitt G n) (d : G) (k : ℤ) :
    (DirectSum.decompose (HeisenbergWitt.grading G n) y d : HeisenbergWitt G n).lVal.coeff
        (d, k) =
      y.lVal.coeff (d, k) := by
  classical
  have hsum := DirectSum.sum_support_decompose (HeisenbergWitt.grading G n) y
  let S := (DirectSum.decompose (HeisenbergWitt.grading G n) y).support
  have hzero : ∀ b : G, b ≠ d →
      (DirectSum.decompose (HeisenbergWitt.grading G n) y b : HeisenbergWitt G n).lVal.coeff
        (d, k) = 0 := fun b hbd ↦
    ((HeisenbergWitt.mem_grading_iff G n).mp
      ((DirectSum.decompose (HeisenbergWitt.grading G n) y b).2) d k hbd.symm).1
  conv_rhs => rw [← hsum]
  rw [lVal_sum, addMonoidAlgebra_coeff_sum_eval]
  by_cases hd : d ∈ S
  · exact (Finset.sum_eq_single d (fun b _ hbd ↦ hzero b hbd) fun hnd ↦ (hnd hd).elim).symm
  · have hz : DirectSum.decompose (HeisenbergWitt.grading G n) y d = 0 := by
      by_contra hne; exact hd (DFinsupp.mem_support_iff.mpr hne)
    rw [hz, ZeroMemClass.coe_zero, HeisenbergWitt.zero_lVal, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply, Finset.sum_eq_zero fun b hb ↦ hzero b fun h ↦ hd (h ▸ hb)]

private lemma gradeProj_eq_zero_of_L_zero_eq_zero {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ}
    {φ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n} (hφ : IsHalfDerivation φ)
    {d : G} (hd : LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d
      (HeisenbergWitt.L G n 0 0) = 0) (α : G) (i : ℤ) :
    LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d (HeisenbergWitt.L G n α i) = 0 ∧
      LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d (HeisenbergWitt.H G n α i) = 0 := by
  have hψ := gradeProj_isHomogeneous hφ d
  refine ⟨HeisenbergWitt.ext ?_ (by rw [homogeneous_halfDeriv_L_hVal hG hψ α i,
      HeisenbergWitt.zero_hVal]),
    HeisenbergWitt.ext (by rw [homogeneous_halfDeriv_H_lVal hG hψ α i,
      HeisenbergWitt.zero_lVal]) ?_⟩
  · rw [homogeneous_halfDeriv_L_lVal hG hψ α i, hd, HeisenbergWitt.zero_lVal, mul_zero]
  · rw [homogeneous_halfDeriv_H_hVal hG hψ α i, hd, HeisenbergWitt.zero_lVal, mul_zero,
      HeisenbergWitt.zero_hVal]

private lemma halfDeriv_eq_sum_gradeProj_basis {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ}
    {φ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n} (hφ : IsHalfDerivation φ) :
    ∃ T : Finset G,
      (∀ d ∉ T,
        LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d (HeisenbergWitt.L G n 0 0) = 0) ∧
      ∀ (α : G) (i : ℤ),
        φ (HeisenbergWitt.L G n α i) =
          ∑ d ∈ T, LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d
            (HeisenbergWitt.L G n α i) ∧
        φ (HeisenbergWitt.H G n α i) =
          ∑ d ∈ T, LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d
            (HeisenbergWitt.H G n α i) := by
  classical
  let T := (DirectSum.decompose (HeisenbergWitt.grading G n)
    (φ (HeisenbergWitt.L G n 0 0))).support
  have hT_L0 : ∀ d ∉ T,
      LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d (HeisenbergWitt.L G n 0 0) = 0 := by
    intro d hd
    rw [LieAlgebra.gradeProj_of_mem (HeisenbergWitt.grading G n) φ d
      (HeisenbergWitt.L_mem_grading G n 0 0), add_zero]
    have hz : DirectSum.decompose (HeisenbergWitt.grading G n)
        (φ (HeisenbergWitt.L G n 0 0)) d = 0 := by
      by_contra hne; exact hd (DFinsupp.mem_support_iff.mpr hne)
    rw [hz, ZeroMemClass.coe_zero]
  have hrep : ∀ (x : HeisenbergWitt G n) (α : G),
      x ∈ HeisenbergWitt.grading G n α →
      (∀ d ∉ T, LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d x = 0) →
      φ x = ∑ d ∈ T, LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d x := by
    intro x α hx hzero
    let S := (DirectSum.decompose (HeisenbergWitt.grading G n) (φ x)).support
    let S' := S.image (fun m ↦ m - α)
    have h1 : φ x = ∑ m ∈ S, (DirectSum.decompose (HeisenbergWitt.grading G n) (φ x) m :
        HeisenbergWitt G n) :=
      (DirectSum.sum_support_decompose (HeisenbergWitt.grading G n) (φ x)).symm
    have h2 : ∑ m ∈ S, (DirectSum.decompose (HeisenbergWitt.grading G n) (φ x) m :
        HeisenbergWitt G n) =
        ∑ d ∈ S', LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d x := by
      rw [Finset.sum_image (fun _ _ _ _ hm ↦ sub_left_inj.mp hm)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [LieAlgebra.gradeProj_of_mem (HeisenbergWitt.grading G n) φ (m - α) hx, sub_add_cancel]
    have h3 : ∑ d ∈ S', LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d x =
        ∑ d ∈ S' ∪ T, LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d x := by
      refine Finset.sum_subset Finset.subset_union_left fun d _ hdS' ↦ ?_
      rw [LieAlgebra.gradeProj_of_mem (HeisenbergWitt.grading G n) φ d hx]
      have hndS : d + α ∉ S := fun hm ↦
        hdS' (Finset.mem_image.mpr ⟨d + α, hm, add_sub_cancel_right d α⟩)
      have hz : DirectSum.decompose (HeisenbergWitt.grading G n) (φ x) (d + α) = 0 := by
        by_contra hne; exact hndS (DFinsupp.mem_support_iff.mpr hne)
      rw [hz, ZeroMemClass.coe_zero]
    have h4 : ∑ d ∈ T, LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d x =
        ∑ d ∈ S' ∪ T, LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d x :=
      Finset.sum_subset Finset.subset_union_right fun d _ hdT ↦ hzero d hdT
    rw [h1, h2, h3, ← h4]
  refine ⟨T, hT_L0, fun α i ↦ ⟨hrep (HeisenbergWitt.L G n α i) α
      (HeisenbergWitt.L_mem_grading G n α i)
      (fun d hd ↦ (gradeProj_eq_zero_of_L_zero_eq_zero hG hφ (hT_L0 d hd) α i).1),
    hrep (HeisenbergWitt.H G n α i) α (HeisenbergWitt.H_mem_grading G n α i)
      (fun d hd ↦ (gradeProj_eq_zero_of_L_zero_eq_zero hG hφ (hT_L0 d hd) α i).2)⟩⟩

end HomogeneousHalfDeriv

section Main3Zero

private noncomputable def shiftZeroElem (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ) :
    AddMonoidAlgebra ℂ (G × ℤ) := by
  classical
  exact a.sum fun k c ↦
    if hk : (k : ℂ) ∈ G then AddMonoidAlgebra.single (⟨(k : ℂ), hk⟩, -k) c else 0

private lemma shiftZeroElem_eq_attach_sum (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ)
    (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G) :
    shiftZeroElem G a =
      a.support.attach.sum fun k ↦
        AddMonoidAlgebra.single
          (⟨(k.1 : ℂ), ha k.1 (Finsupp.mem_support_iff.mp k.2)⟩, -k.1) (a k.1) := by
  unfold shiftZeroElem
  rw [Finsupp.sum, ← Finset.sum_attach a.support]
  exact Finset.sum_congr rfl fun k _ ↦ dite_eq_left (ha k.1 (Finsupp.mem_support_iff.mp k.2))

private lemma shiftZeroElem_coeff_mem (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ)
    (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G) {k : ℤ} (hk : (k : ℂ) ∈ G) :
    (shiftZeroElem G a).coeff (⟨(k : ℂ), hk⟩, -k) = a k := by
  classical
  rw [shiftZeroElem_eq_attach_sum G a ha, addMonoidAlgebra_coeff_sum_eval]
  by_cases hks : k ∈ a.support
  · rw [Finset.sum_eq_single ⟨k, hks⟩]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
    · intro m _ hm
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro heq
      exact hm (Subtype.ext (by have h2 := (Prod.ext_iff.mp heq).2; dsimp; omega))
    · intro hns; exact (hns (Finset.mem_attach a.support ⟨k, hks⟩)).elim
  · rw [Finsupp.notMem_support_iff.mp hks, Finset.sum_eq_zero]
    intro m _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    intro heq
    have h2 := (Prod.ext_iff.mp heq).2
    have hm : m.1 = k := by omega
    exact hks (hm ▸ m.2)

private lemma shiftZeroElem_coeff_ne_zero (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ)
    (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G) {g : G} {m : ℤ} (hgm : (g : ℂ) + m ≠ 0) :
    (shiftZeroElem G a).coeff (g, m) = 0 := by
  rw [shiftZeroElem_eq_attach_sum G a ha, addMonoidAlgebra_coeff_sum_eval, Finset.sum_eq_zero]
  intro k _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
  intro heq
  rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
  apply hgm
  have h1c : (k.1 : ℂ) = (g : ℂ) := congrArg Subtype.val h1
  have h2c : -(k.1 : ℂ) = (m : ℂ) := by simpa using congrArg (Int.cast (R := ℂ)) h2
  linear_combination -h1c - h2c

private lemma hwDeriv_shiftZeroElem (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ) :
    hwDeriv G 0 (shiftZeroElem G a) = 0 := by
  classical
  unfold shiftZeroElem
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : (k : ℂ) ∈ G
  · rw [dite_eq_left hk]
    let g0 : G := ⟨(k : ℂ), hk⟩
    have hs : AddMonoidAlgebra.single (g0, -k) (a k) =
        (a k) • AddMonoidAlgebra.single (g0, -k) (1 : ℂ) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, hwDeriv_single, add_zero]
    change (a k) • ((k : ℂ) • AddMonoidAlgebra.single (g0, -k) (1 : ℂ) +
      ((-k : ℤ) : ℂ) • AddMonoidAlgebra.single (g0, -k) (1 : ℂ)) = 0
    rw [← add_smul, Int.cast_neg, add_neg_cancel, zero_smul, smul_zero]
  · rw [dite_eq_right hk, map_zero]

/-- Explicit `1/2`-derivation on `HeisenbergWitt G 0` determined by a finitely supported sequence
`a : ℤ →₀ ℂ` supported on `G ∩ ℤ`. -/
noncomputable def shiftSumZero (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ) :
    HeisenbergWitt G 0 →ₗ[ℂ] HeisenbergWitt G 0 where
  toFun x := ⟨x.lVal * shiftZeroElem G a, x.hVal * shiftZeroElem G a⟩
  map_add' _ _ := HeisenbergWitt.ext (add_mul _ _ _) (add_mul _ _ _)
  map_smul' _ _ := HeisenbergWitt.ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _)

private lemma shiftSumZero_apply (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ) (x : HeisenbergWitt G 0) :
    shiftSumZero G a x = ⟨x.lVal * shiftZeroElem G a, x.hVal * shiftZeroElem G a⟩ := rfl

private lemma isHalfDerivation_shiftSumZero (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ) :
    IsHalfDerivation (shiftSumZero G a) := by
  rw [isHalfDerivation_iff (by norm_num : (2 : ℂ) ≠ 0)]
  intro x y
  have hD := (LinearMap.isMulDerivation_iff).mp (isMulDerivation_hwDeriv G 0)
  have hmul : ∀ u : AddMonoidAlgebra ℂ (G × ℤ),
      hwDeriv G 0 (u * shiftZeroElem G a) = shiftZeroElem G a * hwDeriv G 0 u := fun u ↦ by
    rw [hD u (shiftZeroElem G a), hwDeriv_shiftZeroElem G a, mul_zero, zero_add, mul_comm]
  apply HeisenbergWitt.ext
  · simp only [shiftSumZero_apply, HeisenbergWitt.smul_lVal, HeisenbergWitt.lie_lVal,
      HeisenbergWitt.add_lVal, hmul]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; ring
  · simp only [shiftSumZero_apply, HeisenbergWitt.smul_hVal, HeisenbergWitt.lie_hVal,
      HeisenbergWitt.add_hVal, hmul]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; ring

private lemma shiftSumZero_L_aux (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ)
    (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G) (α : G) (i : ℤ) :
    shiftSumZero G a (HeisenbergWitt.L G 0 α i) =
      a.support.attach.sum fun k ↦
        a k.1 • HeisenbergWitt.L G 0
          (α + ⟨(k.1 : ℂ), ha k.1 (Finsupp.mem_support_iff.mp k.2)⟩) (i - k.1) := by
  apply HeisenbergWitt.ext
  · rw [shiftSumZero_apply]; dsimp only
    rw [HeisenbergWitt.L_lVal, shiftZeroElem_eq_attach_sum G a ha, Finset.mul_sum, lVal_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk, ← sub_eq_add_neg,
      HeisenbergWitt.smul_lVal, HeisenbergWitt.L_lVal, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  · rw [shiftSumZero_apply]; dsimp only
    rw [HeisenbergWitt.L_hVal, zero_mul, hVal_sum]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      rw [HeisenbergWitt.smul_hVal, HeisenbergWitt.L_hVal, smul_zero]).symm

private lemma shiftSumZero_H_aux (G : AddSubgroup ℂ) (a : ℤ →₀ ℂ)
    (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G) (α : G) (i : ℤ) :
    shiftSumZero G a (HeisenbergWitt.H G 0 α i) =
      a.support.attach.sum fun k ↦
        a k.1 • HeisenbergWitt.H G 0
          (α + ⟨(k.1 : ℂ), ha k.1 (Finsupp.mem_support_iff.mp k.2)⟩) (i - k.1) := by
  apply HeisenbergWitt.ext
  · rw [shiftSumZero_apply]; dsimp only
    rw [HeisenbergWitt.H_lVal, zero_mul, lVal_sum]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      rw [HeisenbergWitt.smul_lVal, HeisenbergWitt.H_lVal, smul_zero]).symm
  · rw [shiftSumZero_apply]; dsimp only
    rw [HeisenbergWitt.H_hVal, shiftZeroElem_eq_attach_sum G a ha, Finset.mul_sum, hVal_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk, ← sub_eq_add_neg,
      HeisenbergWitt.smul_hVal, HeisenbergWitt.H_hVal, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]

/-- Converse of the `n = 0` classification: every finitely supported sequence `a : ℤ →₀ ℂ`
supported on `G ∩ ℤ` defines a valid `1/2`-derivation `shiftSumZero G a` on `HeisenbergWitt G 0`
with the explicit `L_{α+k, i-k}` and `H_{α+k, i-k}` shift action. -/
theorem isHalfDerivation_shiftSum_zero {G : AddSubgroup ℂ} (a : ℤ →₀ ℂ)
    (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G) :
    IsHalfDerivation (shiftSumZero G a) ∧
      ∀ (α : G) (i : ℤ),
        shiftSumZero G a (HeisenbergWitt.L G 0 α i) =
          a.support.attach.sum (fun k ↦
            a k.1 • HeisenbergWitt.L G 0
              (α + ⟨(k.1 : ℂ), ha k.1 (Finsupp.mem_support_iff.mp k.2)⟩) (i - k.1)) ∧
        shiftSumZero G a (HeisenbergWitt.H G 0 α i) =
          a.support.attach.sum (fun k ↦
            a k.1 • HeisenbergWitt.H G 0
              (α + ⟨(k.1 : ℂ), ha k.1 (Finsupp.mem_support_iff.mp k.2)⟩) (i - k.1)) :=
  ⟨isHalfDerivation_shiftSumZero G a,
    fun α i ↦ ⟨shiftSumZero_L_aux G a ha α i, shiftSumZero_H_aux G a ha α i⟩⟩

/-- Complete classification of `1/2`-derivations on `HeisenbergWitt G 0` (`G ≠ ⊥`, `n = 0`):
every `1/2`-derivation is `shiftSumZero G a` for a finitely supported sequence `a : ℤ →₀ ℂ`
supported on `{k : ℤ | (k : ℂ) ∈ G}`. -/
theorem halfDeriv_zero {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {φ : HeisenbergWitt G 0 →ₗ[ℂ] HeisenbergWitt G 0} (hφ : IsHalfDerivation φ) :
    ∃ (a : ℤ →₀ ℂ) (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G),
      φ = shiftSumZero G a ∧
      ∀ (α : G) (i : ℤ),
        φ (HeisenbergWitt.L G 0 α i) =
          a.support.attach.sum (fun k ↦
            a k.1 • HeisenbergWitt.L G 0
              (α + ⟨(k.1 : ℂ), ha k.1 (Finsupp.mem_support_iff.mp k.2)⟩) (i - k.1)) ∧
        φ (HeisenbergWitt.H G 0 α i) =
          a.support.attach.sum (fun k ↦
            a k.1 • HeisenbergWitt.H G 0
              (α + ⟨(k.1 : ℂ), ha k.1 (Finsupp.mem_support_iff.mp k.2)⟩) (i - k.1)) := by
  classical
  let w0 : AddMonoidAlgebra ℂ (G × ℤ) := (φ (HeisenbergWitt.L G 0 0 0)).lVal
  let S : Finset ℤ := w0.coeff.support.image (fun p ↦ -p.2)
  let a : ℤ →₀ ℂ := Finsupp.onFinset S
    (fun k ↦ if hk : (k : ℂ) ∈ G then w0.coeff (⟨(k : ℂ), hk⟩, -k) else 0)
    (fun k hkne ↦ by
      by_cases hk : (k : ℂ) ∈ G
      · rw [dite_eq_left hk] at hkne
        exact Finset.mem_image.mpr
          ⟨(⟨(k : ℂ), hk⟩, -k), Finsupp.mem_support_iff.mpr hkne, neg_neg k⟩
      · exact (hkne (dite_eq_right hk)).elim)
  have ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G := fun k hkne ↦ by
    by_contra hk; exact hkne (dite_eq_right hk)
  obtain ⟨T, _, hsum⟩ := halfDeriv_eq_sum_gradeProj_basis hG hφ
  have hrec0 : ∀ (g : G) (m : ℤ), ((g : ℂ) + m) * w0.coeff (g, m) = 0 := fun g m ↦ by
    have hr := homogeneous_halfDeriv_recurrence hG (gradeProj_isHomogeneous hφ g) m
    have hlval : (LieAlgebra.gradeProj (HeisenbergWitt.grading G 0) φ g
        (HeisenbergWitt.L G 0 0 0)).lVal.coeff (g, m) = w0.coeff (g, m) := by
      rw [LieAlgebra.gradeProj_of_mem (HeisenbergWitt.grading G 0) φ g
        (HeisenbergWitt.L_mem_grading G 0 0 0), add_zero]
      exact decompose_grading_lVal_coeff (φ (HeisenbergWitt.L G 0 0 0)) g m
    rw [sub_zero, Int.cast_zero, sub_zero, hlval] at hr
    linear_combination hr
  have hw0_eq : w0 = shiftZeroElem G a := by
    apply AddMonoidAlgebra.coeff_inj.mp
    ext ⟨g, m⟩
    by_cases hgm : (g : ℂ) + m = 0
    · have hmg : ((-m : ℤ) : ℂ) = (g : ℂ) := by rw [Int.cast_neg]; linear_combination -hgm
      have hmemG : ((-m : ℤ) : ℂ) ∈ G := hmg ▸ g.2
      have hgeq : g = ⟨((-m : ℤ) : ℂ), hmemG⟩ := Subtype.ext hmg.symm
      have h_rhs := shiftZeroElem_coeff_mem G a ha hmemG
      rw [neg_neg] at h_rhs
      rw [hgeq, h_rhs]
      change w0.coeff (⟨((-m : ℤ) : ℂ), hmemG⟩, m) =
        if hk : ((-m : ℤ) : ℂ) ∈ G then w0.coeff (⟨((-m : ℤ) : ℂ), hk⟩, -(-m)) else 0
      rw [dite_eq_left hmemG, neg_neg]
    · rw [(mul_eq_zero.mp (hrec0 g m)).resolve_left hgm, shiftZeroElem_coeff_ne_zero G a ha hgm]
  have hphi_eq : φ = shiftSumZero G a := by
    apply HeisenbergWitt.linearMap_ext
    · intro α i
      rw [(hsum α i).1, shiftSumZero_apply, HeisenbergWitt.L_lVal, HeisenbergWitt.L_hVal,
        zero_mul, ← hw0_eq]
      apply HeisenbergWitt.ext
      · rw [lVal_sum]
        have h0_sum : ∑ d ∈ T,
            (LieAlgebra.gradeProj (HeisenbergWitt.grading G 0) φ d
              (HeisenbergWitt.L G 0 α i)).lVal =
            AddMonoidAlgebra.single (α, i) 1 *
              ∑ d ∈ T, (LieAlgebra.gradeProj (HeisenbergWitt.grading G 0) φ d
                (HeisenbergWitt.L G 0 0 0)).lVal := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦
            homogeneous_halfDeriv_L_lVal hG (gradeProj_isHomogeneous hφ d) α i
        rw [h0_sum, ← lVal_sum, ← (hsum 0 0).1]
      · rw [hVal_sum]
        exact Finset.sum_eq_zero fun d _ ↦
          homogeneous_halfDeriv_L_hVal hG (gradeProj_isHomogeneous hφ d) α i
    · intro α i
      rw [(hsum α i).2, shiftSumZero_apply, HeisenbergWitt.H_lVal, HeisenbergWitt.H_hVal,
        zero_mul, ← hw0_eq]
      apply HeisenbergWitt.ext
      · rw [lVal_sum]
        exact Finset.sum_eq_zero fun d _ ↦
          homogeneous_halfDeriv_H_lVal hG (gradeProj_isHomogeneous hφ d) α i
      · rw [hVal_sum]
        have h0_sum : ∑ d ∈ T,
            (LieAlgebra.gradeProj (HeisenbergWitt.grading G 0) φ d
              (HeisenbergWitt.H G 0 α i)).hVal =
            AddMonoidAlgebra.single (α, i) 1 *
              ∑ d ∈ T, (LieAlgebra.gradeProj (HeisenbergWitt.grading G 0) φ d
                (HeisenbergWitt.L G 0 0 0)).lVal := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦
            homogeneous_halfDeriv_H_hVal hG (gradeProj_isHomogeneous hφ d) α i
        rw [h0_sum, ← lVal_sum, ← (hsum 0 0).1]
  refine ⟨a, ha, hphi_eq, fun α i ↦ ?_⟩
  rw [hphi_eq]
  exact ⟨shiftSumZero_L_aux G a ha α i, shiftSumZero_H_aux G a ha α i⟩

end Main3Zero

section Main3NeZeroAndErrata

/-- Impossibility theorem for `main.tex:1076-1090`: when `d ≠ 0` and `n ≠ 0`, no nonzero finitely
supported sequence `a : ℤ →₀ ℂ` satisfies the recurrence `(n10)`. -/
theorem errata_main3_no_nonzero_finsupp {d : ℂ} (hd : d ≠ 0) {n : ℤ} (hn : n ≠ 0)
    (a : ℤ →₀ ℂ) (hrec : ∀ k : ℤ, d * a k + ((k : ℂ) - n) * a (k - n) = 0) :
    a = 0 := by
  by_contra hne
  have hsupp : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · let kMax := a.support.max' hsupp
    have hnot : kMax - n ∉ a.support := fun h ↦
      not_lt_of_ge (Finset.le_max' a.support (kMax - n) h) (by omega)
    have hr := hrec kMax
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, add_zero] at hr
    exact (Finsupp.mem_support_iff.mp (Finset.max'_mem a.support hsupp))
      ((mul_eq_zero.mp hr).resolve_left hd)
  · let kMin := a.support.min' hsupp
    have hnot : kMin - n ∉ a.support := fun h ↦
      not_lt_of_ge (Finset.min'_le a.support (kMin - n) h) (by omega)
    have hr := hrec kMin
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, add_zero] at hr
    exact (Finsupp.mem_support_iff.mp (Finset.min'_mem a.support hsupp))
      ((mul_eq_zero.mp hr).resolve_left hd)

private lemma sum_eq_zero_if_branch {G : AddSubgroup ℂ} {n : ℤ} {T : Finset G}
    (f : G → HeisenbergWitt G n) (v : HeisenbergWitt G n)
    (hf : ∀ d ∈ T, f d = if d = 0 then v else 0) (hv0 : 0 ∉ T → v = 0) :
    ∑ d ∈ T, f d = v := by
  classical
  rw [Finset.sum_congr rfl hf]
  by_cases h0T : 0 ∈ T
  · exact Finset.sum_eq_single 0 (fun _ _ hd0 ↦ ite_eq_right hd0)
      (fun h0' ↦ (h0' h0T).elim) |>.trans (ite_eq_left rfl)
  · rw [hv0 h0T]
    exact Finset.sum_eq_zero fun _ hdT ↦ ite_eq_right (fun (h : _ = 0) ↦ h0T (h ▸ hdT))

/-- Sharp classification of `1/2`-derivations on `HeisenbergWitt G n` when `n ≠ 0` and `G ≠ ⊥`:
every `1/2`-derivation is trivial (`c • LinearMap.id`). -/
theorem halfDeriv_trivial_of_ne_zero {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} (hn : n ≠ 0)
    {φ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n} (hφ : IsHalfDerivation φ) :
    IsTrivialHalfDerivation φ := by
  classical
  let c : ℂ := (φ (HeisenbergWitt.L G n 0 0)).lVal.coeff (0, 0)
  obtain ⟨T, hT_L0, hsum⟩ := halfDeriv_eq_sum_gradeProj_basis hG hφ
  have hcomp_ne_zero : ∀ d : G, d ≠ 0 →
      LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d (HeisenbergWitt.L G n 0 0) = 0 := by
    intro d hd
    let ψd := LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ d
    have hψd := gradeProj_isHomogeneous hφ d
    have hinj : Set.InjOn (fun k : ℤ ↦ (d, k))
        ((fun k ↦ (d, k)) ⁻¹' ↑(ψd (HeisenbergWitt.L G n 0 0)).lVal.coeff.support) :=
      fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2
    let seq : ℤ →₀ ℂ := (ψd (HeisenbergWitt.L G n 0 0)).lVal.coeff.comapDomain (fun k ↦ (d, k)) hinj
    have hseq0 : seq = 0 := by
      refine errata_main3_no_nonzero_finsupp (coe_ne_zero_of_ne_zero hd) hn seq fun k ↦ ?_
      rw [Finsupp.comapDomain_apply, Finsupp.comapDomain_apply]
      exact homogeneous_halfDeriv_recurrence hG hψd k
    have hlval0 : (ψd (HeisenbergWitt.L G n 0 0)).lVal = 0 := by
      apply AddMonoidAlgebra.coeff_inj.mp
      ext ⟨g, k⟩
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hg : g = d
      · subst hg
        have hseq_eval : seq k = 0 := by rw [hseq0]; rfl
        rw [Finsupp.comapDomain_apply] at hseq_eval
        exact hseq_eval
      · have hmem := hψd.map_mem (HeisenbergWitt.L_mem_grading G n 0 0)
        rw [HeisenbergWitt.mem_grading_iff, add_zero] at hmem
        exact (hmem g k hg).1
    exact HeisenbergWitt.ext hlval0
      (by rw [homogeneous_halfDeriv_L_hVal hG hψd 0 0, HeisenbergWitt.zero_hVal])
  have hcomp0_L0 :
      LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ 0 (HeisenbergWitt.L G n 0 0) =
        c • HeisenbergWitt.L G n 0 0 := by
    let ψ0 := LieAlgebra.gradeProj (HeisenbergWitt.grading G n) φ 0
    have hψ0 := gradeProj_isHomogeneous hφ 0
    apply HeisenbergWitt.ext
    · apply AddMonoidAlgebra.coeff_inj.mp
      ext ⟨g, k⟩
      rw [HeisenbergWitt.smul_lVal, HeisenbergWitt.L_lVal, AddMonoidAlgebra.coeff_smul,
        AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hg : g = 0
      · subst hg
        by_cases hk : k = 0
        · subst hk
          rw [ite_eq_left rfl, mul_one,
            LieAlgebra.gradeProj_of_mem (HeisenbergWitt.grading G n) φ 0
              (HeisenbergWitt.L_mem_grading G n 0 0), add_zero]
          exact decompose_grading_lVal_coeff (φ (HeisenbergWitt.L G n 0 0)) 0 0
        · rw [ite_eq_right (fun h ↦ hk (Prod.ext_iff.mp h).2.symm), mul_zero]
          have hr := homogeneous_halfDeriv_recurrence hG hψ0 (k + n)
          rw [AddSubgroup.coe_zero, zero_mul, zero_add, add_sub_cancel_right] at hr
          rw [show ((k + n : ℤ) : ℂ) - n = (k : ℂ) by push_cast; ring] at hr
          exact (mul_eq_zero.mp hr).resolve_left (Int.cast_ne_zero.mpr hk)
      · rw [ite_eq_right (fun h ↦ hg (Prod.ext_iff.mp h).1.symm), mul_zero]
        have hmem := hψ0.map_mem (HeisenbergWitt.L_mem_grading G n 0 0)
        rw [HeisenbergWitt.mem_grading_iff, add_zero] at hmem
        exact (hmem g k hg).1
    · rw [homogeneous_halfDeriv_L_hVal hG hψ0 0 0, HeisenbergWitt.smul_hVal,
        HeisenbergWitt.L_hVal, smul_zero]
  have hc0_of_not : 0 ∉ T → c = 0 := fun h0T ↦ by
    have h0_eq := hT_L0 0 h0T
    rw [hcomp0_L0] at h0_eq
    simpa [HeisenbergWitt.smul_lVal, HeisenbergWitt.L_lVal] using
      congrArg (fun z : HeisenbergWitt G n ↦ z.lVal.coeff (0, 0)) h0_eq
  rw [isTrivialHalfDerivation_iff]
  refine ⟨c, HeisenbergWitt.linearMap_ext G n (fun α i ↦ ?_) (fun α i ↦ ?_)⟩
  · rw [(hsum α i).1, LinearMap.smul_apply, LinearMap.id_apply]
    refine sum_eq_zero_if_branch _ _ (fun d _ ↦ ?_) (fun h0T ↦ by rw [hc0_of_not h0T, zero_smul])
    by_cases hd0 : d = 0
    · subst hd0; rw [ite_eq_left rfl]
      apply HeisenbergWitt.ext
      · rw [homogeneous_halfDeriv_L_lVal hG (gradeProj_isHomogeneous hφ 0) α i, hcomp0_L0,
          HeisenbergWitt.smul_lVal, HeisenbergWitt.L_lVal, mul_smul_comm,
          AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, add_zero, mul_one,
          HeisenbergWitt.smul_lVal, HeisenbergWitt.L_lVal]
      · rw [homogeneous_halfDeriv_L_hVal hG (gradeProj_isHomogeneous hφ 0) α i,
          HeisenbergWitt.smul_hVal, HeisenbergWitt.L_hVal, smul_zero]
    · rw [ite_eq_right hd0]
      exact (gradeProj_eq_zero_of_L_zero_eq_zero hG hφ (hcomp_ne_zero d hd0) α i).1
  · rw [(hsum α i).2, LinearMap.smul_apply, LinearMap.id_apply]
    refine sum_eq_zero_if_branch _ _ (fun d _ ↦ ?_) (fun h0T ↦ by rw [hc0_of_not h0T, zero_smul])
    by_cases hd0 : d = 0
    · subst hd0; rw [ite_eq_left rfl]
      apply HeisenbergWitt.ext
      · rw [homogeneous_halfDeriv_H_lVal hG (gradeProj_isHomogeneous hφ 0) α i,
          HeisenbergWitt.smul_lVal, HeisenbergWitt.H_lVal, smul_zero]
      · rw [homogeneous_halfDeriv_H_hVal hG (gradeProj_isHomogeneous hφ 0) α i, hcomp0_L0,
          HeisenbergWitt.smul_lVal, HeisenbergWitt.L_lVal, mul_smul_comm,
          AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, add_zero, mul_one,
          HeisenbergWitt.smul_hVal, HeisenbergWitt.H_hVal]
    · rw [ite_eq_right hd0]
      exact (gradeProj_eq_zero_of_L_zero_eq_zero hG hφ (hcomp_ne_zero d hd0) α i).2

/-- Literal form of the `n ≠ 0` clause of Theorem `main3`, satisfied because every
`1/2`-derivation of `HeisenbergWitt G n` (`n ≠ 0`, `G ≠ ⊥`) is a scalar multiple of the identity
(`a = 0`). -/
theorem main3_ne_zero_literal {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ} (hn : n ≠ 0)
    {φ : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n} (hφ : IsHalfDerivation φ) :
    ∃ (a00 : ℂ) (a : (G × ℤ) →₀ ℂ),
      (∀ (α : G) (i : ℤ),
        φ (HeisenbergWitt.L G n α i) =
          a.sum (fun p c ↦
            if p.1 ≠ 0 then c • HeisenbergWitt.L G n (α + p.1) (p.2 + i) else 0) +
            a00 • HeisenbergWitt.L G n α i) ∧
      (∀ (α : G) (i : ℤ),
        φ (HeisenbergWitt.H G n α i) =
          a.sum (fun p c ↦
            if p.1 ≠ 0 then c • HeisenbergWitt.H G n (α + p.1) (p.2 + i) else 0) +
            a00 • HeisenbergWitt.H G n α i) ∧
      (∀ d : G, d ≠ 0 → ∀ k : ℤ, 0 < k → a (d, k * n) = 0) ∧
      (∀ d : G, d ≠ 0 → ∀ t : ℤ, 0 < t → ∀ m : ℤ, 1 ≤ m → m ≤ |n| - 1 →
        a (d, t * n + m) =
          (-1 : ℂ) ^ t * (d : ℂ) ^ (-t) *
            (∏ p ∈ Finset.Icc (1 : ℤ) (t - 1), ((p : ℂ) * n + m)) * a (d, m)) ∧
      (∀ d : G, d ≠ 0 → ∀ t : ℤ, t < 0 → ∀ m : ℤ, 0 ≤ m → m ≤ |n| - 1 →
        a (d, t * n + m) =
          (d : ℂ) ^ t *
            (∏ p ∈ Finset.Icc (1 : ℤ) t, ((p : ℂ) * n - m))⁻¹ * a (d, m)) := by
  obtain ⟨c, rfl⟩ := (isTrivialHalfDerivation_iff).mp (halfDeriv_trivial_of_ne_zero hG hn hφ)
  refine ⟨c, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp⟩

private noncomputable def counterSeqI (k : ℤ) : ℂ :=
  if k % 3 = 2 then
    if 0 ≤ k / 3 then
      (-1 : ℂ) ^ (k / 3).toNat * ∏ p ∈ Finset.range (k / 3).toNat, (3 * (p : ℂ) + 2)
    else
      (∏ p ∈ Finset.range (- (k / 3)).toNat, (3 * (p : ℂ) + 1))⁻¹
  else 0

private lemma counterSeqI_rec (k : ℤ) :
    (1 : ℂ) * counterSeqI k + ((k : ℂ) - 3) * counterSeqI (k - 3) = 0 := by
  unfold counterSeqI
  rw [show (k - 3) % 3 = k % 3 by omega]
  by_cases hm : k % 3 = 2
  · rw [ite_eq_left hm, ite_eq_left hm, show (k - 3) / 3 = k / 3 - 1 by omega]
    by_cases hpos : 0 ≤ k / 3
    · rw [ite_eq_left hpos]
      by_cases h0 : k / 3 = 0
      · rw [ite_eq_right (by omega : ¬ 0 ≤ k / 3 - 1), h0, show k = 2 by omega]; norm_num
      · rw [ite_eq_left (by omega : 0 ≤ k / 3 - 1)]
        let t : ℕ := (k / 3 - 1).toNat
        have hk : (k : ℂ) - 3 = 3 * (t : ℂ) + 2 := by
          exact_mod_cast (show k - 3 = 3 * (t : ℤ) + 2 by omega)
        rw [show (k / 3).toNat = t + 1 by omega, hk, pow_succ, Finset.prod_range_succ]; ring
    · rw [ite_eq_right hpos, ite_eq_right (by omega : ¬ 0 ≤ k / 3 - 1)]
      have hs_pos : 0 < (- (k / 3)).toNat := by omega
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs_pos)
      have hk : (k : ℂ) - 3 = -(4 + (u : ℂ) * 3) := by
        exact_mod_cast (show k - 3 = -(4 + (u : ℤ) * 3) by omega)
      have hcast : (3 * ((u + 1 : ℕ) : ℂ) + 1) = 4 + (u : ℂ) * 3 := by push_cast; ring
      have hne : (4 + (u : ℂ) * 3) ≠ 0 := by exact_mod_cast (show 4 + u * 3 ≠ 0 by omega)
      rw [hu, show (- (k / 3 - 1)).toNat = u + 2 by omega, hk, Finset.prod_range_succ (n := u + 1),
        hcast, mul_inv_rev, neg_mul, ← mul_assoc (4 + (u : ℂ) * 3), mul_inv_cancel₀ hne]
      ring
  · rw [ite_eq_right hm, ite_eq_right hm]; ring

/-- Counterexample to literal clause `(i)` (`main.tex:1086`): for `n = 3, d = 1`, an explicit
nonzero sequence satisfies `(n10)` with `a 2 = 1` and `a 5 = -2`, whereas literal clause `(i)`
(`t = 1, m = 2`) evaluates to `-1 ≠ -2`. -/
theorem errata_main3_clause_i_counterexample :
    ∃ a : ℤ → ℂ,
      (∀ k : ℤ, (1 : ℂ) * a k + ((k : ℂ) - 3) * a (k - 3) = 0) ∧
      a 2 = 1 ∧ a 5 = -2 ∧
      (-1 : ℂ) ^ (1 : ℤ) * (1 : ℂ) ^ (-1 : ℤ) *
          (∏ p ∈ Finset.Icc (1 : ℤ) (1 - 1), ((p : ℂ) * 3 + 2)) * a 2 ≠
        a (1 * 3 + 2) := by
  refine ⟨counterSeqI, counterSeqI_rec, by simp [counterSeqI], by simp [counterSeqI], ?_⟩
  have ha2 : counterSeqI 2 = 1 := by simp [counterSeqI]
  have ha5 : counterSeqI 5 = -2 := by simp [counterSeqI]
  rw [show (1 : ℤ) * 3 + 2 = 5 by norm_num, ha2, ha5]; simp

private noncomputable def counterSeqII (k : ℤ) : ℂ :=
  if k % 2 = 1 then
    if 0 ≤ k / 2 then
      (-(2 : ℂ)⁻¹) ^ (k / 2).toNat * ∏ p ∈ Finset.range (k / 2).toNat, (2 * (p : ℂ) + 1)
    else
      (2 : ℂ) ^ (- (k / 2)).toNat * (∏ p ∈ Finset.range (- (k / 2)).toNat, (2 * (p : ℂ) + 1))⁻¹
  else 0

private lemma counterSeqII_rec (k : ℤ) :
    (2 : ℂ) * counterSeqII k + ((k : ℂ) - 2) * counterSeqII (k - 2) = 0 := by
  unfold counterSeqII
  rw [show (k - 2) % 2 = k % 2 by omega]
  by_cases hm : k % 2 = 1
  · rw [ite_eq_left hm, ite_eq_left hm, show (k - 2) / 2 = k / 2 - 1 by omega]
    by_cases hpos : 0 ≤ k / 2
    · rw [ite_eq_left hpos]
      by_cases h0 : k / 2 = 0
      · rw [ite_eq_right (by omega : ¬ 0 ≤ k / 2 - 1), h0, show k = 1 by omega]; norm_num
      · rw [ite_eq_left (by omega : 0 ≤ k / 2 - 1)]
        let t : ℕ := (k / 2 - 1).toNat
        have hk : (k : ℂ) - 2 = 2 * (t : ℂ) + 1 := by
          exact_mod_cast (show k - 2 = 2 * (t : ℤ) + 1 by omega)
        rw [show (k / 2).toNat = t + 1 by omega, hk, pow_succ, Finset.prod_range_succ]; ring
    · rw [ite_eq_right hpos, ite_eq_right (by omega : ¬ 0 ≤ k / 2 - 1)]
      let u : ℕ := (- (k / 2)).toNat - 1
      have hu : (- (k / 2)).toNat = u + 1 := by omega
      have hk : (k : ℂ) - 2 = -(3 + (u : ℂ) * 2) := by
        exact_mod_cast (show k - 2 = -(3 + (u : ℤ) * 2) by omega)
      have hcast : (2 * ((u + 1 : ℕ) : ℂ) + 1) = 3 + (u : ℂ) * 2 := by push_cast; ring
      have hne : (3 + (u : ℂ) * 2) ≠ 0 := by exact_mod_cast (show 3 + u * 2 ≠ 0 by omega)
      rw [hu, show (- (k / 2 - 1)).toNat = u + 2 by omega, hk, pow_succ (n := u + 1),
        Finset.prod_range_succ (n := u + 1), hcast, mul_inv_rev]
      have hinv : (3 + (u : ℂ) * 2) * (3 + (u : ℂ) * 2)⁻¹ = 1 := mul_inv_cancel₀ hne
      linear_combination -((2 : ℂ) ^ (u + 1) * 2 *
        (∏ p ∈ Finset.range (u + 1), (2 * (p : ℂ) + 1))⁻¹) * hinv
  · rw [ite_eq_right hm, ite_eq_right hm]; ring

/-- Counterexample to literal clause `(ii)` (`main.tex:1088`): for `n = 2, d = 2`, an explicit
nonzero sequence satisfies `(n10)` with `a 1 = 1` and `a (-1) = 2`, whereas literal clause `(ii)`
(`t = -1, m = 1`) evaluates to `2⁻¹ ≠ 2`. -/
theorem errata_main3_clause_ii_counterexample :
    ∃ a : ℤ → ℂ,
      (∀ k : ℤ, (2 : ℂ) * a k + ((k : ℂ) - 2) * a (k - 2) = 0) ∧
      a 1 = 1 ∧ a (-1) = 2 ∧
      (2 : ℂ) ^ (-1 : ℤ) *
          (∏ p ∈ Finset.Icc (1 : ℤ) (-1), ((p : ℂ) * 2 - 1))⁻¹ * a 1 ≠
        a ((-1) * 2 + 1) := by
  refine ⟨counterSeqII, counterSeqII_rec, by simp [counterSeqII], by simp [counterSeqII], ?_⟩
  have ha1 : counterSeqII 1 = 1 := by simp [counterSeqII]
  have ha_neg1 : counterSeqII (-1) = 2 := by simp [counterSeqII]
  rw [show (-1 : ℤ) * 2 + 1 = -1 by norm_num, ha1, ha_neg1]; norm_num

end Main3NeZeroAndErrata

section TransposedPoisson

/-- Every transposed Poisson multiplication on `HeisenbergWitt G n` (`G ≠ ⊥`, all `n : ℤ`) is
identically zero. -/
theorem eq_zero_of_isTransposedPoissonMul {G : AddSubgroup ℂ} (hG : G ≠ ⊥) (n : ℤ)
    {mul : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 := by
  have hhalf : ∀ x : HeisenbergWitt G n, IsHalfDerivation (mul x) := fun x ↦ by
    rw [isHalfDerivation_def]
    exact hmul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)) x
  by_cases hn : n = 0
  · subst hn
    have ha_zero_of_mul : ∀ (a : ℤ →₀ ℂ) (ha : ∀ k : ℤ, a k ≠ 0 → (k : ℂ) ∈ G),
        AddMonoidAlgebra.single ((0 : G), (0 : ℤ)) (1 : ℂ) * shiftZeroElem G a = 0 →
        a = 0 := fun a ha hm ↦ by
      ext k; simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hk : (k : ℂ) ∈ G
      · have hc := congrArg (fun u : AddMonoidAlgebra ℂ (G × ℤ) ↦ u.coeff (⟨(k : ℂ), hk⟩, -k)) hm
        rw [coeff_single_mul, sub_zero, sub_zero, shiftZeroElem_coeff_mem G a ha hk,
          AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
        exact hc
      · by_contra hne; exact hk (ha k hne)
    have hHL_zero : ∀ (β : G) (j : ℤ) (x : HeisenbergWitt G 0),
        mul (HeisenbergWitt.H G 0 β j) x = 0 := fun β j x ↦ by
      obtain ⟨aH, haH, hφH, _⟩ := halfDeriv_zero hG (hhalf (HeisenbergWitt.H G 0 β j))
      obtain ⟨aL, haL, hφL, _⟩ := halfDeriv_zero hG (hhalf (HeisenbergWitt.L G 0 0 0))
      have hl := congrArg HeisenbergWitt.lVal
        (hmul.mul_comm (HeisenbergWitt.L G 0 0 0) (HeisenbergWitt.H G 0 β j)).symm
      rw [hφH, hφL, shiftSumZero_apply, shiftSumZero_apply, HeisenbergWitt.L_lVal,
        HeisenbergWitt.H_lVal, zero_mul] at hl
      rw [hφH, ha_zero_of_mul aH haH hl]
      apply HeisenbergWitt.ext <;> simp [shiftSumZero_apply, shiftZeroElem]
    have hLL_zero : ∀ (α : G) (i : ℤ) (x : HeisenbergWitt G 0),
        mul (HeisenbergWitt.L G 0 α i) x = 0 := fun α i x ↦ by
      obtain ⟨aL, haL, hφL, _⟩ := halfDeriv_zero hG (hhalf (HeisenbergWitt.L G 0 α i))
      have hcomm := hmul.mul_comm (HeisenbergWitt.L G 0 α i) (HeisenbergWitt.H G 0 0 0)
      rw [hHL_zero 0 0 (HeisenbergWitt.L G 0 α i)] at hcomm
      have hh := congrArg HeisenbergWitt.hVal hcomm
      rw [hφL, shiftSumZero_apply, HeisenbergWitt.H_hVal, HeisenbergWitt.zero_hVal] at hh
      rw [hφL, ha_zero_of_mul aL haL hh]
      apply HeisenbergWitt.ext <;> simp [shiftSumZero_apply, shiftZeroElem]
    apply LinearMap.ext; intro x
    have hx0 : mul x = 0 := HeisenbergWitt.linearMap_ext (G := G) (n := 0)
      (fun α i ↦ by change mul x (HeisenbergWitt.L G 0 α i) = 0; rw [hmul.mul_comm, hLL_zero])
      (fun α i ↦ by change mul x (HeisenbergWitt.H G 0 α i) = 0; rw [hmul.mul_comm, hHL_zero])
    rw [hx0, LinearMap.zero_apply]
  · have hscal : ∀ x : HeisenbergWitt G n, ∃ c : ℂ, mul x = c • LinearMap.id := fun x ↦
      (isTrivialHalfDerivation_iff).mp (halfDeriv_trivial_of_ne_zero hG hn (hhalf x))
    obtain ⟨cL, hcL⟩ := hscal (HeisenbergWitt.L G n 0 0)
    obtain ⟨cH, hcH⟩ := hscal (HeisenbergWitt.H G n 0 0)
    have hcomm := hmul.mul_comm (HeisenbergWitt.L G n 0 0) (HeisenbergWitt.H G n 0 0)
    rw [show mul (HeisenbergWitt.L G n 0 0) (HeisenbergWitt.H G n 0 0) =
        cL • HeisenbergWitt.H G n 0 0 by rw [hcL]; rfl,
      show mul (HeisenbergWitt.H G n 0 0) (HeisenbergWitt.L G n 0 0) =
        cH • HeisenbergWitt.L G n 0 0 by rw [hcH]; rfl] at hcomm
    have hcL0 : cL = 0 := by
      simpa [HeisenbergWitt.smul_hVal, HeisenbergWitt.H_hVal, HeisenbergWitt.L_hVal] using
        congrArg (fun z : HeisenbergWitt G n ↦ z.hVal.coeff (0, 0)) hcomm
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    obtain ⟨cx, hcx⟩ := hscal x
    have hxeq : mul x (HeisenbergWitt.L G n 0 0) = 0 := by
      rw [hmul.mul_comm, hcL, hcL0, zero_smul, LinearMap.zero_apply]
    rw [hcx, LinearMap.smul_apply, LinearMap.id_apply] at hxeq
    have hcx0 : cx = 0 := by
      simpa [HeisenbergWitt.smul_lVal, HeisenbergWitt.L_lVal] using
        congrArg (fun z : HeisenbergWitt G n ↦ z.lVal.coeff (0, 0)) hxeq
    rw [hcx, hcx0, zero_smul, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]

/-- There exist no nontrivial transposed Poisson algebra structures on `HeisenbergWitt G n` for
any nontrivial `G : AddSubgroup ℂ` and any `n : ℤ`. -/
theorem not_isTransposedPoissonAlgebra {G : AddSubgroup ℂ} (hG : G ≠ ⊥) (n : ℤ)
    (mul : HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n →ₗ[ℂ] HeisenbergWitt G n) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul := fun htp ↦
  htp.mul_ne_zero (eq_zero_of_isTransposedPoissonMul hG n htp.isTransposedPoissonMul)

end TransposedPoisson

end Papers.arxiv_2405_11108
