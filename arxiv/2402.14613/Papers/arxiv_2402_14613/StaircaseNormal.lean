module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.GeneralizedCRT
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Multiplicity
public import Papers.arxiv_2402_14613.LinearizedCriteria

import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Staircase Polynomials, Normality of $\phi$-Products, and Generalized Twisted Fields

Subsection 4.2 of Kölsch, Krompholz, and Kyureghyan (*Factorization and irreducibility of composed
products*, `arXiv:2402.14613v1`): non-normality of $\alpha + \beta + d$, staircase-polynomial
normality for bilinear $\phi$-products, and normality of Albert generalized twisted field products.

## Main declarations

- `mul_mem_normalElements_of_coprime`: $\alpha \beta \in \mathcal{N}_q(mn)$ for coprime $m, n > 0$.
- `add_add_const_notMem_normalElements`, `add_notMem_normalElements`.
- `staircasePoly`, `phiOp_bilinearQPoly_mem_normalElements_iff`.
- `staircasePolyFromOne`, `staircasePoly_from_one_counterexample`: lower-index $k = 1$ witness.
- `satisfiesConjugateCancellation_albert_add`, `satisfiesConjugateCancellation_albert_sub`.
- `dvd_X_pow_sub_one_and_X_pow_add_one_iff_of_even`, `isCoprime_X_pow_sub_one_X_pow_add_one_iff`.
- `albert_add_mem_normalElements_iff`, `albert_add_mem_normalElements_iff_factorization`,
  `albert_sub_notMem_normalElements`.

## Source correspondence

- `conjugate-cancellation.tex` lines 856–966.

## Formalization Notes

- **Lower summation index in Definition 4.4 (`conjugate-cancellation.tex:892, 906`,
  `arXiv:2402.14613v1`)**: Definition 4.4 prints $e = \sum_{k=1}^{mn-1} c_{k \bmod m, k \bmod n}
  X^k$, omitting $c_{0, 0} X^0$, whereas the proof of Theorem 4.5 (`lines 899–901`) sums over
  $k = 0, \dots, mn - 1$. At $(q, m, n) = (2, 2, 3)$ and $\phi(X, Y) = X Y$ ($c_{0, 0} = 1$, $0$
  elsewhere), $\phi(\alpha, \beta) = \alpha \beta \in \mathcal{N}_2(6)$ while the $k \ge 1$ sum is
  $0$, which is not coprime to $X^6 - 1$ (`staircasePoly_from_one_counterexample`). `staircasePoly`
  sums over $0 \le k < mn$, under which `phiOp_bilinearQPoly_mem_normalElements_iff` holds.
-/

public section

open scoped IntermediateField Polynomial
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### 1. CRT Residue Bijection, Normal Products, and Non-Normality of Sums -/

private noncomputable def crtEquiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    Fin (m * n) ≃ Fin m × Fin n :=
  let τ : Fin (m * n) → Fin m × Fin n :=
    fun k ↦ (⟨(k : ℕ) % m, Nat.mod_lt _ hm⟩, ⟨(k : ℕ) % n, Nat.mod_lt _ hn⟩)
  have hτ_inj : Function.Injective τ := fun k₁ k₂ hk ↦ by
    have hm_eq : Nat.ModEq m (k₁ : ℕ) (k₂ : ℕ) := congrArg (fun p : Fin m × Fin n ↦ (p.1 : ℕ)) hk
    have hn_eq : Nat.ModEq n (k₁ : ℕ) (k₂ : ℕ) := congrArg (fun p : Fin m × Fin n ↦ (p.2 : ℕ)) hk
    have hmn_eq := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm_eq, hn_eq⟩
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] using hmn_eq)
  Equiv.ofBijective τ ((Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, by simp⟩)

private lemma crtEquiv_apply {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (k : Fin (m * n)) :
    crtEquiv hm hn hcop k = (⟨(k : ℕ) % m, Nat.mod_lt _ hm⟩, ⟨(k : ℕ) % n, Nat.mod_lt _ hn⟩) := rfl

private lemma pow_natCard_pow_mod_of_mem_frobeniusPow {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] {m : ℕ} {x : K}
    (hx : x ∈ IntermediateField.frobeniusPow F K m) (r : ℕ) :
    x ^ Nat.card F ^ r = x ^ Nat.card F ^ (r % m) := by
  have h := frobZPow_eq_of_modEq hx (Int.natCast_modEq_iff.mpr (Nat.mod_modEq r m).symm)
  rwa [frobZPow_natCast, frobZPow_natCast] at h

private lemma mem_normalElements_iff_of_mem {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {m : ℕ} {γ : K} (hγ : γ ∈ IntermediateField.frobeniusPow F K m) :
    γ ∈ normalElements F K m ↔
      FiniteField.IsNormalElement F (⟨γ, hγ⟩ : IntermediateField.frobeniusPow F K m) := by
  rw [mem_normalElements]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hγ, fun [Fintype F] ↦ by convert h⟩⟩

section NormalSumAndProduct

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

private lemma mem_normalElements_iff_linearIndependent {m : ℕ} (hm : 0 < m) {γ : K}
    (hγ : γ ∈ IntermediateField.frobeniusPow F K m) :
    γ ∈ normalElements F K m ↔ LinearIndependent F (fun k : Fin m ↦ γ ^ Nat.card F ^ (k : ℕ)) := by
  let instF : Fintype F := Fintype.ofFinite F; let E := IntermediateField.frobeniusPow F K m
  have hdegE : Module.finrank F E = m := finrank_frobeniusPow_eq hm
  rw [mem_normalElements_iff_of_mem hγ, FiniteField.isNormalElement_def,
    (E.val.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr E.val.injective)).symm]
  refine ⟨fun hli ↦ ?_, fun hli ↦ ?_⟩
  · convert hli.comp (finCongr hdegE.symm) (Equiv.injective _) using 1; ext k
    simp [FiniteField.frobeniusOrbitTuple_apply, Nat.card_eq_fintype_card]
  · convert hli.comp (finCongr hdegE) (Equiv.injective _) using 1; ext k
    simp [FiniteField.frobeniusOrbitTuple_apply, Nat.card_eq_fintype_card]

/-- If `m, n > 0` are coprime, `α ∈ normalElements F K m`, and `β ∈ normalElements F K n`, then
`α * β ∈ normalElements F K (m * n)`. -/
theorem mul_mem_normalElements_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {α β : K}
    (hα : α ∈ normalElements F K m) (hβ : β ∈ normalElements F K n) :
    α * β ∈ normalElements F K (m * n) := by
  let instF : Fintype F := Fintype.ofFinite F
  let M := IntermediateField.frobeniusPow F K m; let N := IntermediateField.frobeniusPow F K n
  have hfdM : FiniteDimensional F M := finiteDimensional_frobeniusPow_of_pos F K hm
  have hfdN : FiniteDimensional F N := finiteDimensional_frobeniusPow_of_pos F K hn
  have hdegM : Module.finrank F M = m := finrank_frobeniusPow_eq hm
  have hdegN : Module.finrank F N = n := finrank_frobeniusPow_eq hn
  obtain ⟨hα_mem, hα_norm⟩ := mem_normalElements.mp hα
  obtain ⟨hβ_mem, hβ_norm⟩ := mem_normalElements.mp hβ
  have hmul_mem : α * β ∈ IntermediateField.frobeniusPow F K (m * n) :=
    mul_mem (IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_right m n) hα_mem)
      (IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_left n m) hβ_mem)
  rw [mem_normalElements_iff_linearIndependent (Nat.mul_pos hm hn) hmul_mem]
  have hcop' : Nat.Coprime (Module.finrank F M) (Module.finrank F N) := by rwa [hdegM, hdegN]
  have hprod := FiniteField.IsNormalElement.mul_of_coprime hα_norm hβ_norm hcop'
  have hsup : Module.finrank F ↥(M ⊔ N) = m * n := by
    rw [FiniteField.finrank_sup_eq_mul_of_coprime hcop', hdegM, hdegN]
  have hli := (M ⊔ N).val.toLinearMap.linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr (M ⊔ N).val.injective) |>.mpr
    ((FiniteField.isNormalElement_def F _).mp hprod)
  convert hli.comp (finCongr hsup.symm) (Equiv.injective _) using 1; ext k
  simp [FiniteField.frobeniusOrbitTuple_apply, Nat.card_eq_fintype_card]

private lemma sum_two_opposite_eq_zero {R : Type*} [Ring R] {m : ℕ} (hm : 1 < m) :
    ∑ i : Fin m, (if (i : ℕ) = 0 then (1 : R) else if (i : ℕ) = 1 then -1 else 0) = 0 := by
  let i₀ : Fin m := ⟨0, zero_lt_one.trans hm⟩; let i₁ : Fin m := ⟨1, hm⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin m)))]
  · rw [Finset.sum_pair hne]; simp [i₀, i₁]
  · intro i _ hi; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [show (i : ℕ) ≠ 0 from fun h ↦ hi.1 (Fin.ext h),
      show (i : ℕ) ≠ 1 from fun h ↦ hi.2 (Fin.ext h)]

/-- **Non-Normality of Diamond-Sum Elements**: for coprime `m, n > 1`, `α ∈ normalElements F K m`,
`β ∈ normalElements F K n`, and `d : F`, `α + β + algebraMap F K d ∉ normalElements F K (m * n)`. -/
theorem add_add_const_notMem_normalElements {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {α β : K}
    (hα : α ∈ normalElements F K m) (hβ : β ∈ normalElements F K n) (d : F) :
    α + β + algebraMap F K d ∉ normalElements F K (m * n) := by
  let instF : Fintype F := Fintype.ofFinite F
  have hm0 : 0 < m := zero_lt_one.trans hm; have hn0 : 0 < n := zero_lt_one.trans hn
  intro hmem
  have hli := (mem_normalElements_iff_linearIndependent (Nat.mul_pos hm0 hn0)
    (mem_normalElements.mp hmem).1).mp hmem
  let e := crtEquiv hm0 hn0 hcop
  let u : Fin m → F := fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0
  let v : Fin n → F := fun j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -1 else 0
  let s : Fin (m * n) → F := fun k ↦ u (e k).1 * v (e k).2
  have hu_sum : ∑ i : Fin m, u i = 0 := sum_two_opposite_eq_zero hm
  have hv_sum : ∑ j : Fin n, v j = 0 := sum_two_opposite_eq_zero hn
  have hα_mem := (mem_normalElements.mp hα).1; have hβ_mem := (mem_normalElements.mp hβ).1
  have hfrob : ∀ k : Fin (m * n), (α + β + algebraMap F K d) ^ Nat.card F ^ (k : ℕ) =
      α ^ Nat.card F ^ ((e k).1 : ℕ) + β ^ Nat.card F ^ ((e k).2 : ℕ) + algebraMap F K d := by
    intro k
    have h1 : (α + β + algebraMap F K d) ^ Nat.card F ^ (k : ℕ) =
        (FiniteField.frobeniusAlgHom F K ^ (k : ℕ)) (α + β + algebraMap F K d) := by
      rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
    rw [h1, map_add, map_add, AlgHom.commutes]
    simp only [TauCeti.FiniteField.frobeniusAlgHom_pow_apply]
    rw [pow_natCard_pow_mod_of_mem_frobeniusPow hα_mem,
      pow_natCard_pow_mod_of_mem_frobeniusPow hβ_mem]; rfl
  have hrel : ∑ k : Fin (m * n), s k • (α + β + algebraMap F K d) ^ Nat.card F ^ (k : ℕ) = 0 := by
    simp_rw [hfrob, s]
    let g : Fin m × Fin n → K := fun p ↦ (u p.1 * v p.2) •
      (α ^ Nat.card F ^ (p.1 : ℕ) + β ^ Nat.card F ^ (p.2 : ℕ) + algebraMap F K d)
    change ∑ k : Fin (m * n), g (e k) = 0; rw [e.sum_comp, Fintype.sum_prod_type]
    simp_rw [g, smul_add, Finset.sum_add_distrib]
    have hrow : ∀ x : Fin m → K, ∑ i : Fin m, ∑ j : Fin n, (u i * v j) • x i = 0 := fun x ↦ by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp_rw [mul_comm (u i) (v _), ← smul_smul, ← Finset.sum_smul, hv_sum, zero_smul]
    have hB : ∑ i : Fin m, ∑ j : Fin n, (u i * v j) • β ^ Nat.card F ^ (j : ℕ) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp_rw [← smul_smul, ← Finset.sum_smul, hu_sum, zero_smul]
    rw [hrow (fun i ↦ α ^ Nat.card F ^ (i : ℕ)), hB, hrow (fun _ ↦ algebraMap F K d),
      add_zero, add_zero]
  have hs0 := Fintype.linearIndependent_iff.mp hli s hrel (e.symm (⟨0, hm0⟩, ⟨0, hn0⟩))
  simp [s, u, v] at hs0

/-- Specialization of `add_add_const_notMem_normalElements` at `d = 0`. -/
theorem add_notMem_normalElements {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hcop : Nat.Coprime m n)
    {α β : K} (hα : α ∈ normalElements F K m) (hβ : β ∈ normalElements F K n) :
    α + β ∉ normalElements F K (m * n) := by
  simpa using add_add_const_notMem_normalElements hm hn hcop hα hβ 0

end NormalSumAndProduct

/-! ### 2. Staircase Polynomials, Normality Criterion, and Lower-Index Counterexample -/

/-- The staircase polynomial $\sum_{k=0}^{mn-1} c_{k \bmod m, k \bmod n} X^k \in R[X]$ of `C`. -/
noncomputable def staircasePoly {R : Type*} [Semiring R] {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) R) : R[X] :=
  ∑ k : Fin (m * n),
    Polynomial.C (C ⟨(k : ℕ) % m, Nat.mod_lt _ (by have := k.2; rcases m with _ | m <;> omega)⟩
      ⟨(k : ℕ) % n, Nat.mod_lt _ (by have := k.2; rcases n with _ | n <;> omega)⟩) * X ^ (k : ℕ)

/-- Definitional unfolding of `staircasePoly`. -/
theorem staircasePoly_def {R : Type*} [Semiring R] {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) :
    staircasePoly C = ∑ k : Fin (m * n),
      Polynomial.C (C ⟨(k : ℕ) % m, Nat.mod_lt _ (by have := k.2; rcases m with _ | m <;> omega)⟩
        ⟨(k : ℕ) % n, Nat.mod_lt _ (by have := k.2; rcases n with _ | n <;> omega)⟩) *
        X ^ (k : ℕ) := by rfl

/-- Range-sum presentation of `staircasePoly C` for positive dimensions `m, n > 0`. -/
theorem staircasePoly_eq_sum_range {R : Type*} [Semiring R] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : Matrix (Fin m) (Fin n) R) :
    staircasePoly C = ∑ k ∈ Finset.range (m * n),
      Polynomial.C (C ⟨k % m, Nat.mod_lt k hm⟩ ⟨k % n, Nat.mod_lt k hn⟩) * X ^ k := by
  have hcongr : staircasePoly C = ∑ k : Fin (m * n),
      Polynomial.C (C ⟨(k : ℕ) % m, Nat.mod_lt _ hm⟩ ⟨(k : ℕ) % n, Nat.mod_lt _ hn⟩) *
        X ^ (k : ℕ) := rfl
  rw [hcongr]; exact Fin.sum_univ_eq_sum_range
    (fun k ↦ Polynomial.C (C ⟨k % m, Nat.mod_lt k hm⟩ ⟨k % n, Nat.mod_lt k hn⟩) * X ^ k) (m * n)

/-- **Staircase-Polynomial Normality Criterion**: for coprime `m, n > 0`, `C`, `α ∈ normalElements
F K m`, and `β ∈ normalElements F K n`, `phiOp F K (bilinearQPoly F C) α β` belongs to
`normalElements F K (m * n)` iff `IsCoprime (staircasePoly C) (X ^ (m * n) - 1)`. -/
theorem phiOp_bilinearQPoly_mem_normalElements_iff {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) {α β : K}
    (hα : α ∈ normalElements F K m) (hβ : β ∈ normalElements F K n) :
    phiOp F K (bilinearQPoly F C) α β ∈ normalElements F K (m * n) ↔
      IsCoprime (staircasePoly C) (Polynomial.X ^ (m * n) - 1) := by
  let instF : Fintype F := Fintype.ofFinite F; have hmn : 0 < m * n := Nat.mul_pos hm hn
  let E := IntermediateField.frobeniusPow F K (m * n)
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hmn
  have hfinE : Finite E := Module.finite_of_finite F
  have hdegE : Module.finrank F E = m * n := finrank_frobeniusPow_eq hmn
  obtain ⟨hγ_mem, hγ_norm⟩ :=
    mem_normalElements.mp (mul_mem_normalElements_of_coprime hm hn hcop hα hβ)
  let γ : E := ⟨α * β, hγ_mem⟩
  let y : E := Polynomial.aeval (FiniteField.frobeniusLinearMap F E) (staircasePoly C) γ
  have hfrob_pow : ∀ (d : ℕ) (z : E),
      (FiniteField.frobeniusLinearMap F E ^ d) z = z ^ Fintype.card F ^ d := fun d ↦ by
    induction d with
    | zero => intro z; simp
    | succ d ih =>
      intro z; rw [pow_succ', mul_apply_eq_comp, FiniteField.frobeniusLinearMap_apply, ih z,
        ← pow_mul, ← pow_succ]
  have hy_val : (y : K) = phiOp F K (bilinearQPoly F C) α β := by
    have hy1 : y = ∑ k : Fin (m * n),
        (C ⟨(k : ℕ) % m, Nat.mod_lt _ hm⟩ ⟨(k : ℕ) % n, Nat.mod_lt _ hn⟩) •
          ((FiniteField.frobeniusLinearMap F E ^ (k : ℕ)) γ) := by
      simp only [y, staircasePoly_def, map_sum, map_mul, aeval_X_pow, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one (R := F) (A := Module.End F E),
        smul_mul_assoc, one_mul, LinearMap.smul_apply]
    rw [show (y : K) = E.val y from rfl, hy1, map_sum, phiOp_bilinearQPoly]
    let e := crtEquiv hm hn hcop
    let g : Fin m × Fin n → K :=
      fun p ↦ algebraMap F K (C p.1 p.2) * α ^ Nat.card F ^ (p.1 : ℕ) * β ^ Nat.card F ^ (p.2 : ℕ)
    have hterm : ∀ k : Fin (m * n),
        E.val ((C ⟨(k : ℕ) % m, Nat.mod_lt _ hm⟩ ⟨(k : ℕ) % n, Nat.mod_lt _ hn⟩) •
          ((FiniteField.frobeniusLinearMap F E ^ (k : ℕ)) γ)) = g (e k) := fun k ↦ by
      rw [map_smul, Algebra.smul_def, hfrob_pow, map_pow, ← Nat.card_eq_fintype_card]
      change algebraMap F K _ * (α * β) ^ Nat.card F ^ (k : ℕ) = _
      rw [mul_pow, pow_natCard_pow_mod_of_mem_frobeniusPow (mem_normalElements.mp hα).1,
        pow_natCard_pow_mod_of_mem_frobeniusPow (mem_normalElements.mp hβ).1]
      simp only [g, e, crtEquiv_apply, mul_assoc]
    simp_rw [hterm]; rw [e.sum_comp, Fintype.sum_prod_type]
  rw [← hy_val, mem_normalElements_iff_of_mem y.2,
    FiniteField.isNormalElement_aeval_frobeniusLinearMap_iff hγ_norm, hdegE]

/-- The literal $k = 1$-indexed sum $\sum_{k=1}^{mn-1} c_{k \bmod m, k \bmod n} X^k$ printed in
`conjugate-cancellation.tex:892` (omitting $c_{0, 0} X^0$). -/
noncomputable def staircasePolyFromOne {R : Type*} [Semiring R] {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) R) : R[X] :=
  ∑ k : Fin (m * n), if (k : ℕ) = 0 then 0 else
    Polynomial.C (C ⟨(k : ℕ) % m, Nat.mod_lt _ (by have := k.2; rcases m with _ | m <;> omega)⟩
      ⟨(k : ℕ) % n, Nat.mod_lt _ (by have := k.2; rcases n with _ | n <;> omega)⟩) * X ^ (k : ℕ)

/-- For `m, n > 0`, `staircasePolyFromOne C` equals the `Finset.Ico 1 (m * n)` sum printed in
`conjugate-cancellation.tex:892`. -/
theorem staircasePolyFromOne_eq_sum_Ico {R : Type*} [Semiring R] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : Matrix (Fin m) (Fin n) R) :
    staircasePolyFromOne C = ∑ k ∈ Finset.Ico 1 (m * n),
      Polynomial.C (C ⟨k % m, Nat.mod_lt k hm⟩ ⟨k % n, Nat.mod_lt k hn⟩) * X ^ k := by
  have hcongr : staircasePolyFromOne C = ∑ k : Fin (m * n), if (k : ℕ) = 0 then 0 else
      Polynomial.C (C ⟨(k : ℕ) % m, Nat.mod_lt _ hm⟩ ⟨(k : ℕ) % n, Nat.mod_lt _ hn⟩) *
        X ^ (k : ℕ) := rfl
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then 0 else
    Polynomial.C (C ⟨k % m, Nat.mod_lt k hm⟩ ⟨k % n, Nat.mod_lt k hn⟩) * X ^ k)]
  have hsplit : Finset.range (m * n) = insert 0 (Finset.Ico 1 (m * n)) := by
    ext k; have := Nat.mul_pos hm hn
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun k hk ↦ ite_eq_right (by simp at hk; omega)

/-- **Counterexample to the $k = 1$ Summation Index (`conjugate-cancellation.tex:892, 906`)**:
at `F = ZMod 2`, `K = AlgebraicClosure (ZMod 2)`, `m = 2`, `n = 3`, and `C 0 0 = 1` (`0` elsewhere),
normal elements `α, β` exist and satisfy `phiOp F K (bilinearQPoly F C) α β = α * β ∈
normalElements F K 6`, yet `staircasePolyFromOne C = 0` is not coprime to `X ^ 6 - 1`. -/
theorem staircasePoly_from_one_counterexample :
    let C : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
      Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i = 0 ∧ j = 0 then 1 else 0
    Nat.Coprime 2 3 ∧
      (∃ α ∈ normalElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 2,
        ∃ β ∈ normalElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 3,
          phiOp (ZMod 2) (AlgebraicClosure (ZMod 2)) (bilinearQPoly (ZMod 2) C) α β ∈
            normalElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 6) ∧
      staircasePolyFromOne C = 0 ∧
      ¬ IsCoprime (staircasePolyFromOne C) (Polynomial.X ^ (2 * 3) - 1) := by
  intro C; have hcop : Nat.Coprime 2 3 := by decide
  obtain ⟨α, hα⟩ := normalElements_nonempty (ZMod 2) (AlgebraicClosure (ZMod 2)) (m := 2) (by omega)
  obtain ⟨β, hβ⟩ := normalElements_nonempty (ZMod 2) (AlgebraicClosure (ZMod 2)) (m := 3) (by omega)
  have hphi :
      phiOp (ZMod 2) (AlgebraicClosure (ZMod 2)) (bilinearQPoly (ZMod 2) C) α β = α * β := by
    rw [phiOp_bilinearQPoly, Finset.sum_eq_single (0 : Fin 2), Finset.sum_eq_single (0 : Fin 3)]
    · simp [C]
    · intro j _ hj; simp [C, hj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ 0))
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [C, hi]
    · exact fun h ↦ False.elim (h (Finset.mem_univ 0))
  have hnorm : phiOp (ZMod 2) (AlgebraicClosure (ZMod 2)) (bilinearQPoly (ZMod 2) C) α β ∈
      normalElements (ZMod 2) (AlgebraicClosure (ZMod 2)) 6 :=
    hphi ▸ mul_mem_normalElements_of_coprime (by omega) (by omega) hcop hα hβ
  have hfrom1 : staircasePolyFromOne C = 0 := by
    rw [staircasePolyFromOne]; refine Finset.sum_eq_zero fun k _ ↦ ?_; fin_cases k <;> simp [C]
  refine ⟨hcop, ⟨α, hα, β, hβ, hnorm⟩, hfrom1, ?_⟩
  rw [hfrom1, isCoprime_zero_left]; intro hunit
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg6 : (Polynomial.X ^ (2 * 3) - 1 : (ZMod 2)[X]).natDegree = 2 * 3 := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := 2 * 3) (1 : ZMod 2)
  omega

/-! ### 3. Conjugate Cancellation for Albert Generalized Twisted Fields -/

private lemma linearIndependent_pair_X_pow_ne {F : Type*} [Field F] {q r : ℕ} (hq : 1 < q)
    (hr : r ≠ 0) {c : F} (hc : c ≠ 0) :
    LinearIndependent F ![Polynomial.X, Polynomial.C c * (Polynomial.X : F[X]) ^ q ^ r] := by
  have hexp : q ^ r ≠ 1 := ((Nat.one_lt_pow_iff hr).mpr hq).ne'
  rw [Fintype.linearIndependent_iff]; intro a ha s
  have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) ha
  have hcr := congrArg (fun p : F[X] ↦ p.coeff (q ^ r)) ha
  rw [Fin.sum_univ_two] at hc1 hcr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.coeff_add,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, smul_eq_mul, coeff_zero] at hc1 hcr
  have ha0 : a 0 = 0 := by simpa [hexp.symm] using hc1
  have ha1 : a 1 = 0 := (mul_eq_zero.mp (by simpa [hexp, ha0] using hcr)).resolve_right hc
  fin_cases s <;> assumption

section AlbertConjugateCancellation

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

private lemma satisfiesConjugateCancellation_albert_aux {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {k ℓ : ℕ} (hk : ¬ m ∣ k) (hℓ : ¬ n ∣ ℓ) {c : F} (hc : c ≠ 0) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
      (fun α β ↦ α ^ Nat.card F ^ k * β + algebraMap F K c * (α * β ^ Nat.card F ^ ℓ)) m n := by
  have hm0 : 0 < m := zero_lt_one.trans hm; have hn0 : 0 < n := zero_lt_one.trans hn
  have hq : 1 < Nat.card F := Finite.one_lt_card
  let u : Fin 2 → F[X] := ![(Polynomial.X : F[X]) ^ Nat.card F ^ (k % m), Polynomial.X]
  let v : Fin 2 → F[X] := ![Polynomial.X, Polynomial.C c * X ^ Nat.card F ^ (ℓ % n)]
  have hu_q : ∀ s, (u s).IsQLinearized (Nat.card F) := fun s ↦ by
    fin_cases s <;> [exact IsQLinearized.X_pow _ _; exact IsQLinearized.X _]
  have hv_q : ∀ s, (v s).IsQLinearized (Nat.card F) := fun s ↦ by
    fin_cases s <;> [exact IsQLinearized.X _; exact IsQLinearized.C_mul_X_pow _ _ c]
  have hu_deg : ∀ s, (u s).natDegree < Nat.card F ^ m := fun s ↦ by
    fin_cases s
    · simpa [u] using (Nat.pow_lt_pow_iff_right hq).mpr (Nat.mod_lt k hm0)
    · simp only [u, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, natDegree_X]
      exact one_lt_pow₀ hq hm0.ne'
  have hv_deg : ∀ s, (v s).natDegree < Nat.card F ^ n := fun s ↦ by
    fin_cases s
    · simp only [v, Fin.zero_eta, Matrix.cons_val_zero, natDegree_X]; exact one_lt_pow₀ hq hn0.ne'
    · exact (Polynomial.natDegree_C_mul_X_pow_le c _).trans_lt
        ((Nat.pow_lt_pow_iff_right hq).mpr (Nat.mod_lt ℓ hn0))
  have hu_lin : LinearIndependent F u := by
    have hv1 := linearIndependent_pair_X_pow_ne hq (mt Nat.dvd_of_mod_eq_zero hk)
      (one_ne_zero : (1 : F) ≠ 0)
    let swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    convert hv1.comp swap swap.injective using 1; ext s; fin_cases s <;> simp [u, swap]
  have hv_lin : LinearIndependent F v :=
    linearIndependent_pair_X_pow_ne hq (mt Nat.dvd_of_mod_eq_zero hℓ) hc
  have hcc_phi : SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
      (phiOp F K (bivariateTensorSum u v)) m n := by
    rw [satisfiesConjugateCancellation_normalElements_iff_forall hm0 hn0 hcop
      hu_q hv_q hu_deg hv_deg hu_lin hv_lin]
    intro α hα β hβ
    have hα_p := normalElements_subset_primitiveElements F K hm0 hα
    have hβ_p := normalElements_subset_primitiveElements F K hn0 hβ
    refine ⟨le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun s ↦ ?_))
        ?_, le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun s ↦ ?_))
        ?_⟩
    · fin_cases s
      · simpa only [SetLike.mem_coe, u, Fin.zero_eta, Matrix.cons_val_zero, aeval_X_pow] using
          pow_mem (mem_normalElements.mp hα).1 _
      · simpa only [SetLike.mem_coe, u, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          aeval_X] using (mem_normalElements.mp hα).1
    · rw [← (mem_primitiveElements.mp hα_p).2, IntermediateField.adjoin_le_iff]
      have hmem1 : α ∈ Set.range (fun s : Fin 2 ↦ aeval α (u s)) := ⟨1, by simp [u]⟩
      exact Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin F _ hmem1)
    · fin_cases s
      · simpa only [SetLike.mem_coe, v, Fin.zero_eta, Matrix.cons_val_zero, aeval_X] using
          (mem_normalElements.mp hβ).1
      · simpa only [SetLike.mem_coe, v, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          map_mul, aeval_C, aeval_X_pow] using mul_mem (IntermediateField.algebraMap_mem _ _)
          (pow_mem (mem_normalElements.mp hβ).1 _)
    · rw [← (mem_primitiveElements.mp hβ_p).2, IntermediateField.adjoin_le_iff]
      have hmem0 : β ∈ Set.range (fun s : Fin 2 ↦ aeval β (v s)) := ⟨0, by simp [v]⟩
      exact Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin F _ hmem0)
  have heval_eq : ∀ {x y : K}, x ∈ IntermediateField.frobeniusPow F K m →
      y ∈ IntermediateField.frobeniusPow F K n → phiOp F K (bivariateTensorSum u v) x y =
        x ^ Nat.card F ^ k * y + algebraMap F K c * (x * y ^ Nat.card F ^ ℓ) := by
    intro x y hx hy; rw [phiOp_bivariateTensorSum, Fin.sum_univ_two]
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, aeval_X_pow, aeval_X, map_mul,
      aeval_C, ← pow_natCard_pow_mod_of_mem_frobeniusPow hx k,
      ← pow_natCard_pow_mod_of_mem_frobeniusPow hy ℓ]; ring
  rw [satisfiesConjugateCancellation_def] at hcc_phi ⊢
  intro r hr α hα_sl β hβ_sl
  have hα_m := (mem_normalElements.mp (mem_primitiveSlice.mp hα_sl).1).1
  have hβ_n := (mem_normalElements.mp (mem_primitiveSlice.mp hβ_sl).1).1
  have hα'_m := (mem_normalElements.mp ((isFrobeniusInvariant_normalElements F K m).frobZPow_mem
    (mem_primitiveSlice.mp hα_sl).1 r)).1
  have hβ'_n := (mem_normalElements.mp ((isFrobeniusInvariant_normalElements F K n).frobZPow_mem
    (mem_primitiveSlice.mp hβ_sl).1 r)).1
  have hstep := hcc_phi r hr hα_sl hβ_sl
  rwa [heval_eq hα_m hβ_n, heval_eq hα'_m hβ_n, heval_eq hα_m hβ'_n] at hstep

/-- For `1 < m`, `1 < n` coprime with `¬ m ∣ k` and `¬ n ∣ ℓ`, the generalized twisted field sum
`(α, β) ↦ α ^ Nat.card F ^ k * β + α * β ^ Nat.card F ^ ℓ` satisfies conjugate cancellation on
`normalElements F K m × normalElements F K n`. -/
theorem satisfiesConjugateCancellation_albert_add {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {k ℓ : ℕ} (hk : ¬ m ∣ k) (hℓ : ¬ n ∣ ℓ) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
      (fun α β ↦ α ^ Nat.card F ^ k * β + α * β ^ Nat.card F ^ ℓ) m n := by
  simpa using
    satisfiesConjugateCancellation_albert_aux (F := F) (K := K) hm hn hcop hk hℓ one_ne_zero

/-- For `1 < m`, `1 < n` coprime with `¬ m ∣ k` and `¬ n ∣ ℓ`, the generalized twisted field
difference `(α, β) ↦ α ^ Nat.card F ^ k * β - α * β ^ Nat.card F ^ ℓ` satisfies conjugate
cancellation on `normalElements F K m × normalElements F K n`. -/
theorem satisfiesConjugateCancellation_albert_sub {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) {k ℓ : ℕ} (hk : ¬ m ∣ k) (hℓ : ¬ n ∣ ℓ) :
    SatisfiesConjugateCancellation F K (normalElements F K m) (normalElements F K n)
      (fun α β ↦ α ^ Nat.card F ^ k * β - α * β ^ Nat.card F ^ ℓ) m n := by
  simpa [sub_eq_add_neg] using
    satisfiesConjugateCancellation_albert_aux (F := F) (K := K) hm hn hcop hk hℓ
      (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))

end AlbertConjugateCancellation

/-! ### 4. Binomial GCD and Coprimality Formulas (`ringChar F ≠ 2`) -/

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h2 ↦ by
  have hdvd : ringChar F ∣ 2 := by simpa using ringChar.dvd h2
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · exact hchar ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  · rw [h0] at hdvd; norm_num at hdvd

/-- Universal-divisor characterization of $\gcd(X^i - 1, X^r + 1) = X^{\gcd(i, r)} + 1$ when
`i / Nat.gcd i r` is even (`0 < i`): over any field `F`, `h : F[X]` divides both `X ^ i - 1` and
`X ^ r + 1` if and only if `h ∣ X ^ Nat.gcd i r + 1`. -/
theorem dvd_X_pow_sub_one_and_X_pow_add_one_iff_of_even {F : Type*} [Field F] {i r : ℕ}
    (hi : 0 < i) (heven : Even (i / Nat.gcd i r)) (h : F[X]) :
    (h ∣ Polynomial.X ^ i - 1 ∧ h ∣ Polynomial.X ^ r + 1) ↔
      h ∣ Polynomial.X ^ Nat.gcd i r + 1 := by
  set g := Nat.gcd i r; have hg : 0 < g := Nat.gcd_pos_of_pos_left r hi
  set a := i / g; set b := r / g
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hi (Nat.gcd_dvd_left i r)) hg
  have hi_eq : i = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left i r)).symm
  have hr_eq : r = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right i r)).symm
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hb_odd : Odd b := Nat.not_even_iff_odd.mp fun hb_ev ↦ by
    have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (even_iff_two_dvd.mp heven) (even_iff_two_dvd.mp hb_ev)
    rw [hcop.gcd_eq_one] at h2; omega
  constructor
  · rintro ⟨hdvd_i, hdvd_r⟩
    let I : Ideal F[X] := Ideal.span {h}; let π : F[X] →+* F[X] ⧸ I := Ideal.Quotient.mk I
    let x : F[X] ⧸ I := π (X ^ g)
    have hxa : x ^ a = 1 := sub_eq_zero.mp (by
      rw [← map_pow, ← pow_mul, ← hi_eq, ← map_one π, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_i))
    have hxb : x ^ b = -1 := eq_neg_of_add_eq_zero_left (by
      rw [← map_pow, ← pow_mul, ← hr_eq, ← map_one π, ← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd_r))
    let ux : (F[X] ⧸ I)ˣ := ⟨x, x ^ (a - 1),
      by rw [← pow_succ', Nat.sub_add_cancel ha_pos, hxa],
      by rw [← pow_succ, Nat.sub_add_cancel ha_pos, hxa]⟩
    have hux_a : ux ^ (a : ℤ) = 1 := by ext; simp [ux, hxa]
    have hux_b : ux ^ (b : ℤ) = -1 := by ext; simp [ux, hxb]
    let p : ℤ := Nat.gcdA a b; let q : ℤ := Nat.gcdB a b
    have hbez : (a : ℤ) * p + (b : ℤ) * q = 1 := by
      have h := Nat.gcd_eq_gcd_ab a b; rwa [hcop.gcd_eq_one, Nat.cast_one, eq_comm] at h
    have hq_odd : Odd q := by
      rcases Int.even_or_odd q with ⟨t, ht⟩ | hodd
      · obtain ⟨m', hm'⟩ := heven
        have hcontra : 2 * ((m' : ℤ) * p + (b : ℤ) * t) = 1 := calc
          2 * ((m' : ℤ) * p + (b : ℤ) * t) = ((m' : ℤ) + (m' : ℤ)) * p + (b : ℤ) * (t + t) := by
            ring
          _ = (a : ℤ) * p + (b : ℤ) * q := by
            rw [show (a : ℤ) = (m' : ℤ) + (m' : ℤ) by exact_mod_cast hm', ← ht]
          _ = 1 := hbez
        omega
      · exact hodd
    have hux_eq : ux = -1 := calc
      ux = ux ^ (1 : ℤ) := (zpow_one ux).symm
      _ = (ux ^ (a : ℤ)) ^ p * (ux ^ (b : ℤ)) ^ q := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, hbez]
      _ = -1 := by
        obtain ⟨t, ht⟩ := hq_odd
        rw [hux_a, one_zpow, one_mul, hux_b, ht, zpow_add, zpow_one, zpow_mul]
        have hsq : (-1 : (F[X] ⧸ I)ˣ) ^ (2 : ℤ) = 1 := by ext; simp
        rw [hsq, one_zpow, one_mul]
    have hx_neg : π (X ^ g + 1) = 0 := by
      rw [map_add, map_one]; change x + 1 = 0
      rw [show x = -1 from congrArg Units.val hux_eq, neg_add_cancel]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx_neg)
  · intro hdvd
    let I₀ := Ideal.span ({X ^ g + 1} : Set F[X]); let π₀ := Ideal.Quotient.mk I₀
    have hx₀ : π₀ (X ^ g) = -1 := eq_neg_of_add_eq_zero_left (by
      rw [← map_one π₀, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _)
    have hdvd1 : (X ^ g + 1 : F[X]) ∣ X ^ i - 1 := by
      rw [hi_eq, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
        pow_mul, map_pow, hx₀, heven.neg_one_pow, sub_self]
    have hdvd2 : (X ^ g + 1 : F[X]) ∣ X ^ r + 1 := by
      rw [hr_eq, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one,
        pow_mul, map_pow, hx₀, hb_odd.neg_one_pow, neg_add_cancel]
    exact ⟨dvd_trans hdvd hdvd1, dvd_trans hdvd hdvd2⟩

/-- **Binomial Coprimality Formula**: over any field `F` with `ringChar F ≠ 2` and any `0 < i` and
`r : ℕ`, `X ^ i - 1` and `X ^ r + 1` are coprime in `F[X]` iff `Odd (i / Nat.gcd i r)`. -/
theorem isCoprime_X_pow_sub_one_X_pow_add_one_iff {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {i : ℕ} (hi : 0 < i) (r : ℕ) :
    IsCoprime (Polynomial.X ^ i - 1 : F[X]) (Polynomial.X ^ r + 1) ↔ Odd (i / Nat.gcd i r) := by
  set g := Nat.gcd i r; have hg : 0 < g := Nat.gcd_pos_of_pos_left r hi
  rcases Nat.even_or_odd (i / g) with heven | hodd
  · rw [iff_false_right (Nat.not_odd_iff_even.mpr heven)]; rintro ⟨U, V, hUV⟩
    have hdvd := (dvd_X_pow_sub_one_and_X_pow_add_one_iff_of_even (F := F) hi heven
      (X ^ g + 1)).mpr (dvd_refl _)
    have hdvd1 : (X ^ g + 1 : F[X]) ∣ 1 := by
      have hsum := dvd_add (dvd_mul_of_dvd_right hdvd.1 U) (dvd_mul_of_dvd_right hdvd.2 V)
      rwa [hUV] at hsum
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1)
    have hdeg_g : (X ^ g + 1 : F[X]).natDegree = g := by simp
    omega
  · rw [iff_true_right hodd]; classical
    let P : F[X] := X ^ i - 1; let Q : F[X] := X ^ r + 1; let d : F[X] := EuclideanDomain.gcd P Q
    let I : Ideal F[X] := Ideal.span {d}; let π : F[X] →+* F[X] ⧸ I := Ideal.Quotient.mk I
    let x : F[X] ⧸ I := π (X ^ g); set a := i / g; set b := r / g
    have hi_eq : i = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left i r)).symm
    have hr_eq : r = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right i r)).symm
    have hxa : x ^ a = 1 := sub_eq_zero.mp (by
      rw [← map_pow, ← pow_mul, ← hi_eq, ← map_one π, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (EuclideanDomain.gcd_dvd_left P Q)))
    have hxb : x ^ b = -1 := eq_neg_of_add_eq_zero_left (by
      rw [← map_pow, ← pow_mul, ← hr_eq, ← map_one π, ← map_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (EuclideanDomain.gcd_dvd_right P Q)))
    have h1_eq_neg1 : (1 : F[X] ⧸ I) = -1 := calc
      (1 : F[X] ⧸ I) = (x ^ a) ^ b := by rw [hxa, one_pow]
      _ = (x ^ b) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = -1 := by rw [hxb, hodd.neg_one_pow]
    have h2_zero : π (Polynomial.C (2 : F)) = 0 := by
      rw [show (Polynomial.C (2 : F) : F[X]) = 2 from map_ofNat Polynomial.C 2, map_ofNat]
      calc (2 : F[X] ⧸ I) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := by nth_rw 1 [h1_eq_neg1]
        _ = 0 := neg_add_cancel 1
    have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    have h1_zero : π 1 = 0 := calc
      π 1 = π (Polynomial.C (2 : F)⁻¹) * π (Polynomial.C (2 : F)) := by
        rw [← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ h2F, Polynomial.C_1]
      _ = 0 := by rw [h2_zero, mul_zero]
    obtain ⟨u, hu⟩ := isUnit_of_dvd_one
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1_zero))
    have hbez : (u : F[X]) = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by
      rw [hu]; exact EuclideanDomain.gcd_eq_gcd_ab P Q
    refine ⟨(↑u⁻¹ : F[X]) * EuclideanDomain.gcdA P Q, (↑u⁻¹ : F[X]) * EuclideanDomain.gcdB P Q, ?_⟩
    calc (↑u⁻¹ : F[X]) * EuclideanDomain.gcdA P Q * P +
          (↑u⁻¹ : F[X]) * EuclideanDomain.gcdB P Q * Q
        = (↑u⁻¹ : F[X]) * (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) := by ring
      _ = (↑u⁻¹ : F[X]) * (u : F[X]) := by rw [← hbez]
      _ = 1 := Units.inv_mul u

/-! ### 5. Normality of Albert Generalized Twisted Field Operations -/

private lemma odd_div_gcd_iff_two_pow_factorization_dvd {N D : ℕ} (hN : 0 < N) :
    Odd (N / Nat.gcd N D) ↔ 2 ^ N.factorization 2 ∣ D := by
  set v := N.factorization 2; have hv_dvd : 2 ^ v ∣ N := Nat.ordProj_dvd N 2
  have hv_ndvd : ¬ 2 ^ (v + 1) ∣ N := Nat.pow_succ_factorization_not_dvd hN.ne' Nat.prime_two
  have hmul : Nat.gcd N D * (N / Nat.gcd N D) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N D)
  constructor
  · intro hodd; have hodd_mod := Nat.odd_iff.mp hodd
    have hcop : Nat.Coprime (2 ^ v) (N / Nat.gcd N D) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by omega).pow_left v
    have hv_mul : 2 ^ v ∣ Nat.gcd N D * (N / Nat.gcd N D) := by rwa [hmul]
    exact dvd_trans (hcop.dvd_of_dvd_mul_right hv_mul) (Nat.gcd_dvd_right N D)
  · intro hdvd; by_contra hnot_odd
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
    have hN_eq : Nat.gcd N D * 2 * u = N := by
      calc Nat.gcd N D * 2 * u = Nat.gcd N D * (2 * u) := by ring
        _ = N := by rw [← hu, hmul]
    refine hv_ndvd ?_; rw [← hN_eq, pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (Nat.dvd_gcd hv_dvd hdvd) (dvd_refl 2)) u

private lemma emultiplicity_two_eq_factorization {m : ℕ} (hm : m ≠ 0) :
    emultiplicity 2 m = (m.factorization 2 : ℕ∞) :=
  emultiplicity_eq_of_dvd_of_not_dvd (Nat.ordProj_dvd m 2)
    (Nat.pow_succ_factorization_not_dvd hm Nat.prime_two)

private lemma singleMatrix_phiOp_and_staircase {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (i₀ : Fin m) (j₀ : Fin n)
    (c : F) (α β : K) :
    let C := Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i = i₀ ∧ j = j₀ then c else 0
    phiOp F K (bilinearQPoly F C) α β =
        algebraMap F K c * α ^ Nat.card F ^ (i₀ : ℕ) * β ^ Nat.card F ^ (j₀ : ℕ) ∧
      staircasePoly C = Polynomial.C c * X ^ ((crtEquiv hm hn hcop).symm (i₀, j₀) : ℕ) := by
  intro C; constructor
  · rw [phiOp_bilinearQPoly, Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
    · simp [C]
    · intro j _ hj; simp [C, hj]
    · exact fun h ↦ False.elim (h (Finset.mem_univ j₀))
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [C, hi]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i₀))
  · rw [staircasePoly_def]
    let e := crtEquiv hm hn hcop; let s₀ := e.symm (i₀, j₀)
    rw [Finset.sum_eq_single s₀]
    · have hs₀ : e s₀ = (i₀, j₀) := e.apply_symm_apply _
      have h1 : (⟨(s₀ : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m) = i₀ := congrArg Prod.fst hs₀
      have h2 : (⟨(s₀ : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n) = j₀ := congrArg Prod.snd hs₀
      simp [C, h1, h2, s₀, e]
    · intro r _ hr
      have hne : e r ≠ (i₀, j₀) := fun h ↦ hr (e.injective (h.trans (e.apply_symm_apply _).symm))
      have hnot : ¬ ((⟨(r : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m) = i₀ ∧
          (⟨(r : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n) = j₀) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp [C, hnot]
    · exact fun h ↦ False.elim (h (Finset.mem_univ s₀))

section AlbertNormal

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

private lemma albert_linear_mem_normalElements_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {α β : K}
    (hα : α ∈ normalElements F K m) (hβ : β ∈ normalElements F K n) (k ℓ : ℕ) (c : F) :
    α ^ Nat.card F ^ k * β + algebraMap F K c * (α * β ^ Nat.card F ^ ℓ) ∈
        normalElements F K (m * n) ↔
      IsCoprime
        (X ^ ((crtEquiv hm hn hcop).symm (⟨k % m, Nat.mod_lt k hm⟩, ⟨0, hn⟩) : ℕ) + Polynomial.C c *
          X ^ ((crtEquiv hm hn hcop).symm (⟨0, hm⟩, ⟨ℓ % n, Nat.mod_lt ℓ hn⟩) : ℕ))
        (X ^ (m * n) - 1) := by
  let i₀ : Fin m := ⟨k % m, Nat.mod_lt k hm⟩; let j₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin m := ⟨0, hm⟩; let j₁ : Fin n := ⟨ℓ % n, Nat.mod_lt ℓ hn⟩
  let C₁ : Matrix (Fin m) (Fin n) F :=
    Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  let C₂ : Matrix (Fin m) (Fin n) F :=
    Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i = i₁ ∧ j = j₁ then c else 0
  obtain ⟨hφ₁, hst₁⟩ := singleMatrix_phiOp_and_staircase (F := F) hm hn hcop i₀ j₀ 1 α β
  obtain ⟨hφ₂, hst₂⟩ := singleMatrix_phiOp_and_staircase (F := F) hm hn hcop i₁ j₁ c α β
  have hsum_eq : α ^ Nat.card F ^ k * β + algebraMap F K c * (α * β ^ Nat.card F ^ ℓ) =
      phiOp F K (bilinearQPoly F (C₁ + C₂)) α β := by
    have hadd : phiOp F K (bilinearQPoly F (C₁ + C₂)) α β =
        phiOp F K (bilinearQPoly F C₁) α β + phiOp F K (bilinearQPoly F C₂) α β := by
      simp only [phiOp_bilinearQPoly, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [hadd, hφ₁, hφ₂]
    simp only [i₀, j₀, i₁, j₁, map_one, one_mul, pow_zero, pow_one, mul_assoc,
      ← pow_natCard_pow_mod_of_mem_frobeniusPow (mem_normalElements.mp hα).1 k,
      ← pow_natCard_pow_mod_of_mem_frobeniusPow (mem_normalElements.mp hβ).1 ℓ]
  have hst_add : staircasePoly (C₁ + C₂) = staircasePoly C₁ + staircasePoly C₂ := by
    simp only [staircasePoly_def, Matrix.add_apply, Polynomial.C_add, add_mul,
      Finset.sum_add_distrib]
  rw [hsum_eq, phiOp_bilinearQPoly_mem_normalElements_iff hm hn hcop (C₁ + C₂) hα hβ,
    hst_add, hst₁, hst₂, Polynomial.C_1, one_mul]

/-- **Normality Criterion for Albert Generalized Twisted Field Sums**: for coprime `m, n > 0`,
`α ∈ normalElements F K m`, `β ∈ normalElements F K n`, and arbitrary exponents `k, ℓ : ℕ`,
`α ^ Nat.card F ^ k * β + α * β ^ Nat.card F ^ ℓ ∈ normalElements F K (m * n)` iff
`ringChar F ≠ 2` and either both `m, n` are odd, or `m` is even with
`emultiplicity 2 m ≤ emultiplicity 2 k`, or `n` is even with
`emultiplicity 2 n ≤ emultiplicity 2 ℓ`. -/
theorem albert_add_mem_normalElements_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {α β : K}
    (hα : α ∈ normalElements F K m) (hβ : β ∈ normalElements F K n) (k ℓ : ℕ) :
    α ^ Nat.card F ^ k * β + α * β ^ Nat.card F ^ ℓ ∈ normalElements F K (m * n) ↔
      ringChar F ≠ 2 ∧ ((Odd m ∧ Odd n) ∨ (Even m ∧ emultiplicity 2 m ≤ emultiplicity 2 k) ∨
        (Even n ∧ emultiplicity 2 n ≤ emultiplicity 2 ℓ)) := by
  have h1 := albert_linear_mem_normalElements_iff hm hn hcop hα hβ k ℓ 1
  simp only [map_one, one_mul] at h1; rw [h1]
  let e := crtEquiv hm hn hcop
  let i₀ : Fin m := ⟨k % m, Nat.mod_lt k hm⟩; let j₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin m := ⟨0, hm⟩; let j₁ : Fin n := ⟨ℓ % n, Nat.mod_lt ℓ hn⟩
  set s := (e.symm (i₀, j₀) : ℕ); set t := (e.symm (i₁, j₁) : ℕ)
  change IsCoprime (X ^ s + X ^ t : F[X]) (X ^ (m * n) - 1) ↔ _
  by_cases hchar : ringChar F = 2
  · refine ⟨fun ⟨U, V, hUV⟩ ↦ ?_, fun h ↦ False.elim (h.1 hchar)⟩
    have h2F : (2 : F) = 0 := by
      have : CharP F (ringChar F) := ringChar.charP F
      have h0 : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
      rw [hchar] at h0; exact_mod_cast h0
    have hev := congrArg (Polynomial.eval (1 : F)) hUV
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, one_pow, sub_self,
      mul_zero, add_zero, one_add_one_eq_two, h2F] at hev
    exact False.elim (zero_ne_one hev)
  · simp only [hchar, ne_eq, not_false_eq_true, true_and]
    have hmn : 0 < m * n := Nat.mul_pos hm hn
    have hX_cop : ∀ u : ℕ, IsCoprime (X ^ u : F[X]) (X ^ (m * n) - 1) := fun u ↦
      (IsCoprime.pow_left ⟨X ^ (m * n - 1), -1, by rw [← pow_succ, Nat.sub_add_cancel hmn]; ring⟩)
    set D := Int.natAbs ((t : ℤ) - (s : ℤ))
    have hcop_D : IsCoprime (X ^ s + X ^ t : F[X]) (X ^ (m * n) - 1) ↔
        IsCoprime (X ^ (m * n) - 1 : F[X]) (X ^ D + 1) := by
      rcases le_total s t with hst | hts
      · have hfac : (X ^ s + X ^ t : F[X]) = X ^ s * (X ^ D + 1) := by
          rw [show D = t - s by omega, mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hst,
            add_comm]
        rw [hfac, IsCoprime.mul_left_iff, and_iff_right_of_imp fun _ ↦ hX_cop s, isCoprime_comm]
      · have hfac : (X ^ s + X ^ t : F[X]) = X ^ t * (X ^ D + 1) := by
          rw [show D = s - t by omega, mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hts]
        rw [hfac, IsCoprime.mul_left_iff, and_iff_right_of_imp fun _ ↦ hX_cop t, isCoprime_comm]
    rw [hcop_D, isCoprime_X_pow_sub_one_X_pow_add_one_iff hchar hmn D,
      odd_div_gcd_iff_two_pow_factorization_dvd hmn]
    have hdvd_int : (2 ^ (m * n).factorization 2 ∣ D) ↔
        (2 ^ (m * n).factorization 2 : ℤ) ∣ (t : ℤ) - (s : ℤ) := by
      rw [← Int.natCast_dvd, Nat.cast_pow, Nat.cast_ofNat]
    rw [hdvd_int]
    have hsm : (s : ℤ) ≡ (k : ℤ) [ZMOD m] := Int.natCast_modEq_iff.mpr
      (show s % m = k % m from congrArg Fin.val (congrArg Prod.fst (e.apply_symm_apply (i₀, j₀))))
    have htm : (t : ℤ) ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrArg Prod.fst (e.apply_symm_apply (i₁, j₁))))))
    have hsn : (s : ℤ) ≡ 0 [ZMOD n] := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mod_eq_zero (congrArg Fin.val (congrArg Prod.snd (e.apply_symm_apply (i₀, j₀))))))
    have htn : (t : ℤ) ≡ (ℓ : ℤ) [ZMOD n] := Int.natCast_modEq_iff.mpr
      (show t % n = ℓ % n from congrArg Fin.val (congrArg Prod.snd (e.apply_symm_apply (i₁, j₁))))
    have hnot_both : ¬ (Even m ∧ Even n) := fun ⟨hm_ev, hn_ev⟩ ↦ by
      have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hm_ev) (even_iff_two_dvd.mp hn_ev)
      rw [hcop.gcd_eq_one] at h2; omega
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hn_odd : Odd n := (Nat.even_or_odd n).resolve_left fun hn_ev ↦ hnot_both ⟨hm_ev, hn_ev⟩
      have hodd_neg : ¬ (Odd m ∧ Odd n) := fun h ↦ (Nat.not_even_iff_odd.mpr h.1) hm_ev
      simp only [hodd_neg, hm_ev, Nat.not_even_iff_odd.mpr hn_odd, false_or, true_and, false_and,
        or_false]
      rw [Int.two_pow_factorization_dvd_sub_of_modEq hm hn hcop (even_iff_two_dvd.mp hm_ev) hsm htm]
      norm_cast; rw [pow_dvd_iff_le_emultiplicity, emultiplicity_two_eq_factorization hm.ne']
    · rcases Nat.even_or_odd n with hn_ev | hn_odd
      · have hodd_neg : ¬ (Odd m ∧ Odd n) := fun h ↦ (Nat.not_even_iff_odd.mpr h.2) hn_ev
        simp only [hodd_neg, Nat.not_even_iff_odd.mpr hm_odd, hn_ev, false_and, false_or, true_and]
        have hneg : ((2 ^ (m * n).factorization 2 : ℤ) ∣ (t : ℤ) - (s : ℤ)) ↔
            ((2 ^ (n * m).factorization 2 : ℤ) ∣ (s : ℤ) - (t : ℤ)) := by
          rw [mul_comm m n, show (s : ℤ) - (t : ℤ) = -((t : ℤ) - (s : ℤ)) by ring, dvd_neg]
        rw [hneg, Int.two_pow_factorization_dvd_sub_of_modEq hn hm hcop.symm
          (even_iff_two_dvd.mp hn_ev) htn hsn]
        norm_cast; rw [pow_dvd_iff_le_emultiplicity, emultiplicity_two_eq_factorization hn.ne']
      · simp only [hm_odd, hn_odd, and_self, true_or, iff_true]
        have hnot2 : ¬ 2 ∣ m * n := fun h2 ↦
          (Nat.prime_two.dvd_mul.mp h2).elim
            (fun h2m ↦ (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m))
            (fun h2n ↦ (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr h2n))
        rw [Nat.factorization_eq_zero_of_not_dvd hnot2, pow_zero]; exact one_dvd _

/-- Positive-exponent `Nat.factorization` formulation of `albert_add_mem_normalElements_iff`. -/
theorem albert_add_mem_normalElements_iff_factorization {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {α β : K} (hα : α ∈ normalElements F K m)
    (hβ : β ∈ normalElements F K n) {k ℓ : ℕ} (hk : k ≠ 0) (hℓ : ℓ ≠ 0) :
    α ^ Nat.card F ^ k * β + α * β ^ Nat.card F ^ ℓ ∈ normalElements F K (m * n) ↔
      ringChar F ≠ 2 ∧ ((Odd m ∧ Odd n) ∨ (Even m ∧ m.factorization 2 ≤ k.factorization 2) ∨
        (Even n ∧ n.factorization 2 ≤ ℓ.factorization 2)) := by
  rw [albert_add_mem_normalElements_iff hm hn hcop hα hβ k ℓ,
    emultiplicity_two_eq_factorization hm.ne', emultiplicity_two_eq_factorization hk,
    emultiplicity_two_eq_factorization hn.ne', emultiplicity_two_eq_factorization hℓ]
  simp only [Nat.cast_le]

/-- **Non-Normality of Albert Generalized Twisted Field Differences**: for coprime `m, n > 0`,
`α ∈ normalElements F K m`, `β ∈ normalElements F K n`, and any `k, ℓ : ℕ`,
`α ^ Nat.card F ^ k * β - α * β ^ Nat.card F ^ ℓ ∉ normalElements F K (m * n)`. -/
theorem albert_sub_notMem_normalElements {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {α β : K}
    (hα : α ∈ normalElements F K m) (hβ : β ∈ normalElements F K n) (k ℓ : ℕ) :
    α ^ Nat.card F ^ k * β - α * β ^ Nat.card F ^ ℓ ∉ normalElements F K (m * n) := by
  have h1 := albert_linear_mem_normalElements_iff hm hn hcop hα hβ k ℓ (-1)
  simp only [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at h1; rw [h1]
  rintro ⟨U, V, hUV⟩; have hev := congrArg (Polynomial.eval (1 : F)) hUV
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, one_pow, sub_self,
    mul_zero, add_zero] at hev
  exact zero_ne_one hev

end AlbertNormal
end Papers.arxiv_2402_14613
