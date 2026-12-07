module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Join, Emmanuel Delaleau, Michel
   Fliess, "The Euler-Lagrange equation and optimal control: Preliminary results",
   arXiv:2410.07040, https://arxiv.org/abs/2410.07040. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Module-Theoretic Setting for Linear Time-Invariant Systems

Formalization of Section 2 of Join, Delaleau, and Fliess,
*The Euler-Lagrange equation and optimal control: Preliminary results* (`arXiv:2410.07040`):

1. **Differential operator ring $\mathbb{R}[\frac{d}{dt}]$**: polynomial differential operators
   `evalDiffOp` acting on smooth real-valued trajectories via `iteratedDeriv`, satisfying the
   composition-to-multiplication homomorphism law `evalDiffOp_mul`.
2. **Torsion, freeness, and rank**: equivalence between `Module.IsTorsion ℝ[X] M` and
   `FiniteDimensional ℝ M` for finitely generated `ℝ[X]`-modules, torsion-free splitting
   $M \simeq M_{\mathrm{tor}} \oplus (M / M_{\mathrm{tor}})$, vanishing rank characterization,
   and submodule rank additivity.
3. **LTI systems, dynamics, stability, controllability, and observability**: module-theoretic
   definitions of LTI systems, independent control variables, stability via eigenvalues of the
   complexified derivative endomorphism on $\mathbb{C} \otimes_{\mathbb{R}} V_{\mathbb{R}}$,
   controllability as module freeness, flat outputs as module bases, the controllability
   canonical form of Eq. (2), and observability from a flat output.
4. **Transfer matrices and SISO transfer functions**: realization of the transfer matrix over
   `RatFunc ℝ` via $\mathbb{R}(s) \otimes_{\mathbb{R}[s]} \Lambda$, and the non-vanishing
   constant-term property $b_0 \neq 0$ for minimum-phase invertible SISO systems.

## Main declarations

- `Papers.arxiv_2410_07040.evalDiffOp`, `Papers.arxiv_2410_07040.evalDiffOp_mul`
- `Papers.arxiv_2410_07040.isTorsion_iff_finiteDimensional`
- `Papers.arxiv_2410_07040.exists_torsion_directSum_free`
- `Papers.arxiv_2410_07040.isTorsion_iff_finrank_zero`
- `Papers.arxiv_2410_07040.finrank_submodule_le_and_quotient`
- `Papers.arxiv_2410_07040.IsLTISystem`, `Papers.arxiv_2410_07040.IsLTIDynamics`
- `Papers.arxiv_2410_07040.finrank_eq_of_isLTIDynamics`
- `Papers.arxiv_2410_07040.IsStableLTIDynamics`
- `Papers.arxiv_2410_07040.IsControllableLTI`, `Papers.arxiv_2410_07040.IsFlatOutput`
- `Papers.arxiv_2410_07040.companionMatrix`, `Papers.arxiv_2410_07040.companionInput`
- `Papers.arxiv_2410_07040.isControllable_companion`,
  `Papers.arxiv_2410_07040.isControllable_companion_two`,
  `Papers.arxiv_2410_07040.canonicalForm_quotient_finrank`
- `Papers.arxiv_2410_07040.IsObservableLTI`, `Papers.arxiv_2410_07040.isObservableLTI_of_flat`
- `Papers.arxiv_2410_07040.transferMatrix`, `Papers.arxiv_2410_07040.IsMinimumPhasePoly`
- `Papers.arxiv_2410_07040.coeff_zero_ne_zero_of_isMinimumPhasePoly`

## Source correspondence

Compiled `Conf_0.tex`, Section 2:
- Eq. (1): `exists_torsion_directSum_free`
- Eq. (2): `companionMatrix`, `companionInput`, `isControllable_companion`,
  `isControllable_companion_two`, `canonicalForm_quotient_finrank`
-/

public section

namespace Papers.arxiv_2410_07040

open Polynomial TensorProduct
open scoped Matrix

/-! ### 1. Differential operator ring $\mathbb{R}[\frac{d}{dt}]$ -/

section DiffOp

/-- Evaluation of a polynomial differential operator $P(\frac{d}{dt}) = \sum_{\alpha} a_\alpha
\frac{d^\alpha}{dt^\alpha} \in \mathbb{R}[X]$ on a real-valued function $w : \mathbb{R} \to
\mathbb{R}$ at $t \in \mathbb{R}$. -/
noncomputable def evalDiffOp (p : ℝ[X]) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ p.support, p.coeff i * iteratedDeriv i w t

lemma evalDiffOp_def (p : ℝ[X]) (w : ℝ → ℝ) (t : ℝ) :
    evalDiffOp p w t = ∑ i ∈ p.support, p.coeff i * iteratedDeriv i w t := by
  rfl

@[simp]
lemma evalDiffOp_zero (w : ℝ → ℝ) (t : ℝ) : evalDiffOp 0 w t = 0 := by
  simp [evalDiffOp]

@[simp]
lemma evalDiffOp_C (a : ℝ) (w : ℝ → ℝ) (t : ℝ) : evalDiffOp (C a) w t = a * w t := by
  by_cases ha : a = 0
  · subst ha; simp
  · simp [evalDiffOp, Polynomial.support_C ha]

@[simp]
lemma evalDiffOp_X (w : ℝ → ℝ) (t : ℝ) : evalDiffOp X w t = deriv w t := by
  simp [evalDiffOp, Polynomial.support_X]

@[simp]
lemma evalDiffOp_monomial (k : ℕ) (a : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    evalDiffOp (monomial k a) w t = a * iteratedDeriv k w t := by
  by_cases ha : a = 0
  · subst ha; simp
  · simp [evalDiffOp, Polynomial.support_monomial k ha]

lemma evalDiffOp_eq_sum_range (p : ℝ[X]) (N : ℕ) (hN : p.natDegree ≤ N) (w : ℝ → ℝ) (t : ℝ) :
    evalDiffOp p w t = ∑ i ∈ Finset.range (N + 1), p.coeff i * iteratedDeriv i w t := by
  unfold evalDiffOp
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Polynomial.le_natDegree_of_mem_supp i hi).trans hN
  · simp [Polynomial.notMem_support_iff.mp hi]

lemma evalDiffOp_add (p q : ℝ[X]) (w : ℝ → ℝ) (t : ℝ) :
    evalDiffOp (p + q) w t = evalDiffOp p w t + evalDiffOp q w t := by
  let N := max p.natDegree q.natDegree
  rw [evalDiffOp_eq_sum_range (p + q) N (Polynomial.natDegree_add_le p q),
    evalDiffOp_eq_sum_range p N (le_max_left _ _),
    evalDiffOp_eq_sum_range q N (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [add_mul]

lemma evalDiffOp_smul (a : ℝ) (p : ℝ[X]) (w : ℝ → ℝ) (t : ℝ) :
    evalDiffOp (a • p) w t = a * evalDiffOp p w t := by
  by_cases ha : a = 0
  · subst ha; simp
  · unfold evalDiffOp
    have hsupp : (a • p).support = p.support := by
      ext i
      simp [ha]
    rw [hsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_assoc]

private lemma iteratedDeriv_comp_iteratedDeriv (k j : ℕ) (w : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv j w) = iteratedDeriv (k + j) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiff_infty_iteratedDeriv (j : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j w) := by
  rw [contDiff_infty]
  intro n
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
  · rw [iteratedDeriv_comp_iteratedDeriv]
    exact hw.continuous_iteratedDeriv (m + j)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + j))).le
  · rw [iteratedDeriv_comp_iteratedDeriv]
    exact hw.differentiable_iteratedDeriv (m + j)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + j)))

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f j)) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ ∑ j ∈ s, f j x) t = ∑ j ∈ s, iteratedDeriv k (f j) t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x := by
      ext x
      simp [Finset.sum_insert ha]
    have hfa : ContDiff ℝ (⊤ : ℕ∞) (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑ j ∈ s, f j x) :=
      ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hle : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)).le
    rw [hsum, iteratedDeriv_add (hfa.contDiffAt.of_le hle) (hfs.contDiffAt.of_le hle),
      Finset.sum_insert ha, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma evalDiffOp_monomial_mul (k : ℕ) (a : ℝ) (q : ℝ[X]) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    evalDiffOp (monomial k a * q) w = fun t ↦ evalDiffOp (monomial k a) (evalDiffOp q w) t := by
  ext t
  rw [evalDiffOp_monomial]
  have hdeg : (monomial k a * q).natDegree ≤ k + q.natDegree :=
    (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add_right (Polynomial.natDegree_monomial_le a) _)
  rw [evalDiffOp_eq_sum_range _ (k + q.natDegree) hdeg]
  have hq_eq : evalDiffOp q w = fun s ↦ ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j * iteratedDeriv j w s := by
    ext s
    exact evalDiffOp_eq_sum_range q q.natDegree le_rfl w s
  rw [hq_eq]
  have hdiff : ∀ j ∈ Finset.range (q.natDegree + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ q.coeff j * iteratedDeriv j w s) := by
    intro j _
    exact contDiff_const.mul (contDiff_infty_iteratedDeriv j hw)
  rw [iteratedDeriv_finset_sum _ _ hdiff]
  have hterm : ∀ j ∈ Finset.range (q.natDegree + 1),
      iteratedDeriv k (fun s ↦ q.coeff j * iteratedDeriv j w s) t =
        q.coeff j * iteratedDeriv (k + j) w t := by
    intro j _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_iteratedDeriv]
  rw [Finset.sum_congr rfl fun j hj ↦ hterm j hj, Finset.mul_sum]
  rw [← Finset.sum_subset (f := fun i ↦ (monomial k a * q).coeff i * iteratedDeriv i w t)
    (s₁ := Finset.image (fun j ↦ k + j) (Finset.range (q.natDegree + 1)))
    (s₂ := Finset.range (k + q.natDegree + 1))]
  · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ Nat.add_left_cancel h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm k j, Polynomial.coeff_monomial_mul]
    ring
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro i hi hnot
    have hcoeff : (monomial k a * q).coeff i = 0 := by
      by_cases hik : k ≤ i
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
        rw [Nat.add_comm k j, Polynomial.coeff_monomial_mul]
        have hj : j ∉ Finset.range (q.natDegree + 1) := by
          intro hjmem
          exact hnot (Finset.mem_image.mpr ⟨j, hjmem, rfl⟩)
        rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega : p.1 ≠ k), zero_mul]
    rw [hcoeff, zero_mul]

/-- Composition of polynomial differential operators corresponds to multiplication in `ℝ[X]` on
smooth trajectories: $P(\frac{d}{dt})(Q(\frac{d}{dt}) w) = (PQ)(\frac{d}{dt}) w$. -/
theorem evalDiffOp_mul (p q : ℝ[X]) {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    evalDiffOp (p * q) w = fun t ↦ evalDiffOp p (evalDiffOp q w) t := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    ext t
    rw [add_mul, evalDiffOp_add, ih₁, ih₂, evalDiffOp_add]
  | monomial k a =>
    exact evalDiffOp_monomial_mul k a q hw

end DiffOp

/-! ### 2. Basics on finitely generated $\mathbb{R}[X]$-modules -/

section ModuleBasics

variable {M : Type*} [AddCommGroup M] [Module ℝ[X] M]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma C_smul_eq_smul {N : Type*} [AddCommGroup N] [Module ℝ[X] N] [Module ℝ N]
    [IsScalarTower ℝ ℝ[X] N] (r : ℝ) (x : N) :
    (C (R := ℝ) r) • x = r • x := by
  rw [← Polynomial.algebraMap_eq]
  exact IsScalarTower.algebraMap_smul ℝ[X] r x

/-- Section 2.1: A finitely generated $\mathbb{R}[X]$-module $M$ is torsion if and only if its
dimension as an $\mathbb{R}$-vector space is finite. -/
theorem isTorsion_iff_finiteDimensional [Module ℝ M] [IsScalarTower ℝ ℝ[X] M]
    [Module.Finite ℝ[X] M] :
    Module.IsTorsion ℝ[X] M ↔ FiniteDimensional ℝ M := by
  constructor
  · intro htor
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℝ[X]) (M := M)
    classical
    have hann : ∀ x : M, ∃ p : ℝ[X], p ≠ 0 ∧ p • x = 0 := by
      intro x
      obtain ⟨⟨p, hp⟩, hpx⟩ := @htor x
      exact ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, hpx⟩
    choose poly hpoly_ne hpoly_smul using hann
    let B : Finset M := S.biUnion fun x ↦
      (Finset.range ((poly x).natDegree + 1)).image fun k : ℕ ↦ (X : ℝ[X]) ^ k • x
    rw [FiniteDimensional]
    refine ⟨⟨B, eq_top_iff.mpr fun m _ ↦ ?_⟩⟩
    have hX_closed : ∀ y ∈ Submodule.span ℝ (B : Set M),
        (X : ℝ[X]) • y ∈ Submodule.span ℝ (B : Set M) := by
      intro y hy
      refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
        (fun u v _ _ hu hv ↦ by rw [smul_add]; exact add_mem hu hv)
        (fun r u _ hu ↦ by
          rw [← C_smul_eq_smul r, ← mul_smul, mul_comm, mul_smul, C_smul_eq_smul]
          exact Submodule.smul_mem _ r hu) hy
      rw [Finset.mem_coe, Finset.mem_biUnion] at hb
      rcases hb with ⟨s, hs, hb⟩
      rw [Finset.mem_image] at hb
      rcases hb with ⟨k, hk, rfl⟩
      by_cases hdeg0 : (poly s).natDegree = 0
      · have hC : poly s = C ((poly s).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : (poly s).coeff 0 ≠ 0 := fun h0 ↦ hpoly_ne s (by rw [hC, h0, map_zero])
        have hs0 : s = 0 := by
          have h1 : ((poly s).coeff 0) • s = 0 := by
            rw [← C_smul_eq_smul, ← hC]
            exact hpoly_smul s
          exact (smul_eq_zero.mp h1).resolve_left hc0
        simp [hs0]
      · have hmod : (((X : ℝ[X]) ^ (k + 1)) % poly s) • s =
            (X : ℝ[X]) • ((X : ℝ[X]) ^ k • s) := by
          have hdiv := EuclideanDomain.div_add_mod ((X : ℝ[X]) ^ (k + 1)) (poly s)
          calc
            (((X : ℝ[X]) ^ (k + 1)) % poly s) • s =
                (poly s * ((X : ℝ[X]) ^ (k + 1) / poly s) +
                  ((X : ℝ[X]) ^ (k + 1)) % poly s) • s := by
              rw [add_smul, mul_smul, smul_comm, hpoly_smul s, smul_zero, zero_add]
            _ = ((X : ℝ[X]) ^ (k + 1)) • s := by rw [hdiv]
            _ = (X : ℝ[X]) • ((X : ℝ[X]) ^ k • s) := by
              rw [pow_succ', mul_smul]
        rw [← hmod, Polynomial.as_sum_range' (((X : ℝ[X]) ^ (k + 1)) % poly s)
          ((poly s).natDegree + 1)
          (Nat.lt_succ_of_lt (Polynomial.natDegree_mod_lt ((X : ℝ[X]) ^ (k + 1)) hdeg0)),
          Finset.sum_smul]
        refine sum_mem fun j hj ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, mul_smul, C_smul_eq_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨s, hs, ?_⟩
        rw [Finset.mem_image]
        exact ⟨j, hj, rfl⟩
    have hm : m ∈ Submodule.span ℝ[X] (S : Set M) := hS ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ ?_) (zero_mem _)
      (fun a b _ _ ha hb ↦ add_mem ha hb) (fun q y _ hy ↦ ?_) hm
    · apply Submodule.subset_span
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨x, Finset.mem_coe.mp hx, ?_⟩
      rw [Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩
    · induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [add_smul]
        exact add_mem ih₁ ih₂
      | monomial k a =>
        rw [← C_mul_X_pow_eq_monomial, mul_smul, C_smul_eq_smul]
        refine Submodule.smul_mem _ a ?_
        induction k with
        | zero => simpa using hy
        | succ k ih =>
          rw [pow_succ', mul_smul]
          exact hX_closed _ ih
  · intro hfin x
    let N := Module.finrank ℝ M
    have hnot : ¬ LinearIndependent ℝ (fun k : Fin (N + 1) ↦ (X : ℝ[X]) ^ k.val • x) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      simp [N] at hcard
    rw [Fintype.not_linearIndependent_iff] at hnot
    obtain ⟨g, hsum, k₀, hk₀⟩ := hnot
    let p : ℝ[X] := ∑ k : Fin (N + 1), monomial k.val (g k)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hcoeff : p.coeff k₀.val = 0 := by simp [hp0]
      simp only [p, coeff_finset_sum, coeff_monomial] at hcoeff
      rw [Finset.sum_eq_single k₀] at hcoeff
      · simp [hk₀] at hcoeff
      · intro k _ hk
        have hne : k.val ≠ k₀.val := Fin.val_ne_of_ne hk
        simp [hne]
      · intro hk
        exact (hk (Finset.mem_univ k₀)).elim
    refine ⟨⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp_ne⟩, ?_⟩
    change p • x = 0
    simp only [p, Finset.sum_smul]
    convert hsum using 2 with k
    rw [← C_mul_X_pow_eq_monomial, mul_smul, C_smul_eq_smul]

/-- Equation (1): Every finitely generated $\mathbb{R}[X]$-module $M$
decomposes as $M \simeq M_{\mathrm{tor}} \oplus (M / M_{\mathrm{tor}})$, where $M_{\mathrm{tor}}$
is the torsion submodule and $M / M_{\mathrm{tor}}$ is free. -/
theorem exists_torsion_directSum_free [Module.Finite ℝ[X] M] :
    Module.Free ℝ[X] (M ⧸ Submodule.torsion ℝ[X] M) ∧
      Nonempty (M ≃ₗ[ℝ[X]] Submodule.torsion ℝ[X] M × (M ⧸ Submodule.torsion ℝ[X] M)) := by
  refine ⟨Module.free_of_finite_type_torsion_free', ?_⟩
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id
    (Submodule.torsion ℝ[X] M).mkQ_surjective
  exact ⟨(lequivProdOfRightSplitExact (Submodule.torsion ℝ[X] M).injective_subtype
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hf).symm⟩

/-- Section 2.1: A finitely generated $\mathbb{R}[X]$-module $M$ is torsion if and only if its
rank over $\mathbb{R}[X]$ is zero. -/
theorem isTorsion_iff_finrank_zero [Module.Finite ℝ[X] M] :
    Module.IsTorsion ℝ[X] M ↔ Module.finrank ℝ[X] M = 0 := by
  constructor
  · intro htor
    rw [Module.finrank_eq_zero_iff]
    intro x
    obtain ⟨⟨p, hp⟩, hpx⟩ := @htor x
    exact ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, hpx⟩
  · intro hrank x
    have hdep : ¬ LinearIndependent ℝ[X] (fun _ : Unit ↦ x) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      simp [hrank] at hcard
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hsum, _, hg0⟩ := hdep
    simp only [Fintype.univ_punit, Finset.sum_singleton] at hsum
    exact ⟨⟨g (), mem_nonZeroDivisors_iff_ne_zero.mpr hg0⟩, hsum⟩

/-- Section 2.1: For any submodule $M' \subseteq M$ of a finitely generated $\mathbb{R}[X]$-module,
$\mathrm{rk}(M') \le \mathrm{rk}(M)$ and $\mathrm{rk}(M / M') + \mathrm{rk}(M') = \mathrm{rk}(M)$.
-/
theorem finrank_submodule_le_and_quotient [Module.Finite ℝ[X] M] (M' : Submodule ℝ[X] M) :
    Module.finrank ℝ[X] M' ≤ Module.finrank ℝ[X] M ∧
      Module.finrank ℝ[X] (M ⧸ M') + Module.finrank ℝ[X] M' = Module.finrank ℝ[X] M :=
  ⟨Submodule.finrank_le M', Submodule.finrank_quotient_add_finrank M'⟩

end ModuleBasics

/-! ### 3. LTI systems, dynamics, stability, controllability, and observability -/

section LTISystems

/-- Section 2.2: A linear time-invariant (LTI) system $\Lambda$ is a finitely generated
$\mathbb{R}[X]$-module. -/
def IsLTISystem (M : Type*) [AddCommGroup M] [Module ℝ[X] M] : Prop :=
  Module.Finite ℝ[X] M

/-- Section 2.2: An LTI dynamics $(\Lambda, \mathbf{u})$ with $m$ independent control variables
$\mathbf{u} = (u_1, \dots, u_m)$ is a finitely generated $\mathbb{R}[X]$-module $\Lambda$ such
that $\Lambda / \mathrm{span}_{\mathbb{R}[X]}(\mathbf{u})$ is torsion and $\mathbf{u}$ is
$\mathbb{R}[X]$-linearly independent. -/
def IsLTIDynamics {m : ℕ} (M : Type*) [AddCommGroup M] [Module ℝ[X] M]
    (u : Fin m → M) : Prop :=
  Module.Finite ℝ[X] M ∧
    Module.IsTorsion ℝ[X] (M ⧸ Submodule.span ℝ[X] (Set.range u)) ∧
    LinearIndependent ℝ[X] u

/-- Section 2.2: In an LTI dynamics with $m$ independent control variables, $\mathrm{rk}(\Lambda) =
m$. -/
theorem finrank_eq_of_isLTIDynamics {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ[X] M]
    {u : Fin m → M} (hdyn : IsLTIDynamics M u) :
    Module.finrank ℝ[X] M = m := by
  rcases hdyn with ⟨_, htor, hli⟩
  let U := Submodule.span ℝ[X] (Set.range u)
  have hquot : Module.finrank ℝ[X] (M ⧸ U) = 0 :=
    (isTorsion_iff_finrank_zero).mp htor
  have hadd := Submodule.finrank_quotient_add_finrank U
  have hU : Module.finrank ℝ[X] U = m := by
    have b : Module.Basis (Fin m) ℝ[X] U := Module.Basis.span hli
    simpa using Module.finrank_eq_card_basis b
  omega

/-- Multiplication by $X = \frac{d}{dt}$ as an $\mathbb{R}$-linear endomorphism of an
$\mathbb{R}[X]$-module equipped with a compatible $\mathbb{R}$-vector space structure. -/
noncomputable def derivEndo (V : Type*) [AddCommGroup V] [Module ℝ[X] V] [Module ℝ V]
    [IsScalarTower ℝ ℝ[X] V] : V →ₗ[ℝ] V where
  toFun v := (X : ℝ[X]) • v
  map_add' v₁ v₂ := smul_add (X : ℝ[X]) v₁ v₂
  map_smul' r v := by
    simp only [RingHom.id_apply]
    rw [← C_smul_eq_smul r (x := v), ← C_smul_eq_smul r (x := (X : ℝ[X]) • v),
      ← mul_smul, mul_comm, mul_smul]

/-- Section 2.2 (Stability): An LTI dynamics $(\Lambda, \mathbf{u})$ is stable if every complex
eigenvalue $\lambda \in \mathbb{C}$ of the $\mathbb{C}$-linear extension of $\frac{d}{dt}$ on
$V_{\mathbb{C}} = \mathbb{C} \otimes_{\mathbb{R}} (\Lambda / \mathrm{span}_{\mathbb{R}[X]}
(\mathbf{u}))$ has strictly negative real part ($\mathrm{Re}(\lambda) < 0$). -/
def IsStableLTIDynamics {m : ℕ} (M : Type*) [AddCommGroup M] [Module ℝ[X] M]
    [Module ℝ M] [IsScalarTower ℝ ℝ[X] M] (u : Fin m → M) : Prop :=
  IsLTIDynamics M u ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (LinearMap.baseChange ℂ
        (derivEndo (M ⧸ Submodule.span ℝ[X] (Set.range u)))) μ → μ.re < 0

/-- Section 2.2: Input-output invertibility of an LTI system with output variables $\mathbf{y}$:
the quotient $\Lambda / \mathrm{span}_{\mathbb{R}[X]}(\mathbf{y})$ is torsion. -/
def IsInvertibleIO {p : ℕ} (M : Type*) [AddCommGroup M] [Module ℝ[X] M]
    (y : Fin p → M) : Prop :=
  Module.IsTorsion ℝ[X] (M ⧸ Submodule.span ℝ[X] (Set.range y))

/-- Section 2.3: A controllable LTI system is a finitely generated free $\mathbb{R}[X]$-module. -/
@[expose] def IsControllableLTI (M : Type*) [AddCommGroup M] [Module ℝ[X] M] : Prop :=
  Module.Finite ℝ[X] M ∧ Module.Free ℝ[X] M

/-- Section 2.3: A flat (or basic) output $\mathbf{z} = (z_1, \dots, z_m)$ is a finite
$\mathbb{R}[X]$-basis of $\Lambda$. -/
@[expose] def IsFlatOutput {m : ℕ} (M : Type*) [AddCommGroup M] [Module ℝ[X] M]
    (z : Fin m → M) : Prop :=
  LinearIndependent ℝ[X] z ∧ Submodule.span ℝ[X] (Set.range z) = ⊤

/-- Section 2.4: An input-output LTI system $(\Lambda, \mathbf{u}, \mathbf{y})$ is observable if
$\Lambda = \mathrm{span}_{\mathbb{R}[X]}(\mathbf{u}, \mathbf{y})$. -/
@[expose] def IsObservableLTI {m p : ℕ} (M : Type*) [AddCommGroup M] [Module ℝ[X] M]
    (u : Fin m → M) (y : Fin p → M) : Prop :=
  Submodule.span ℝ[X] (Set.range u ∪ Set.range y) = ⊤

/-- Section 2.4 (Observability with respect to a flat output): If $\mathbf{y}$ is a flat output
of $\Lambda$, then $\Lambda = \mathrm{span}_{\mathbb{R}[X]}(\mathbf{y})$ and hence $(\Lambda,
\mathbf{u}, \mathbf{y})$ is observable for any control variables $\mathbf{u}$. -/
theorem isObservableLTI_of_flat {m p : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ[X] M]
    (u : Fin m → M) {y : Fin p → M} (hy : IsFlatOutput M y) :
    Submodule.span ℝ[X] (Set.range y) = ⊤ ∧ IsObservableLTI M u y := by
  refine ⟨hy.2, ?_⟩
  unfold IsObservableLTI
  rw [eq_top_iff, ← hy.2]
  exact Submodule.span_mono Set.subset_union_right

/-! ### 4. Controllability canonical form (Eq. 2) -/

/-- State transition matrix $A \in \mathbb{R}^{n \times n}$ of the controllability canonical form
Eq. (2): $\dot{x}_i = x_{i+1}$ for $i < n - 1$ and $\dot{x}_{n-1} =
-\sum_{j=0}^{n-1} a_j x_j + b u$. -/
def companionMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 < n then
      if j.val = i.val + 1 then 1 else 0
    else
      -a j

/-- Input column matrix $B \in \mathbb{R}^{n \times 1}$ of Eq. (2), with entry $b$
in the last coordinate ($i = n - 1$) and $0$ elsewhere. -/
def companionInput {n : ℕ} (b : ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.val + 1 = n then b else 0

/-- Section 2.3, Eq. (2): In the module realization $\Lambda_1 = \mathbb{R}[X]$
with flat output $x_1 = 1$ and control variable $u = b^{-1}(X^n + \sum_{i=0}^{n-1} a_i X^i)$
($b \neq 0$), $\Lambda_1$ is controllable of rank $1$ with basis $x_1 = 1$, and the quotient
$\Lambda_1 / \mathrm{span}_{\mathbb{R}[X]}(u)$ has $\mathbb{R}$-dimension $n$. -/
theorem canonicalForm_quotient_finrank {n : ℕ} (a : Fin n → ℝ) {b : ℝ} (hb : b ≠ 0) :
    let u : ℝ[X] := C b⁻¹ * (X ^ n + ∑ i : Fin n, C (a i) * X ^ i.val)
    IsControllableLTI ℝ[X] ∧
      IsFlatOutput ℝ[X] (fun _ : Fin 1 ↦ (1 : ℝ[X])) ∧
      Module.finrank ℝ (ℝ[X] ⧸ Ideal.span ({u} : Set ℝ[X])) = n := by
  intro u
  have hsum_deg : (∑ i : Fin n, C (a i) * X ^ i.val).natDegree < n ∨ n = 0 := by
    by_cases hn0 : n = 0
    · exact Or.inr hn0
    · left
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero hn0, fun i _ ↦ ?_⟩
      calc
        (C (a i) * X ^ i.val).natDegree ≤ (C (a i)).natDegree + (X ^ i.val).natDegree :=
          Polynomial.natDegree_mul_le
        _ = i.val := by simp
        _ < n := i.isLt
  have hu_deg : u.natDegree = n := by
    have hp_deg : (X ^ n + ∑ i : Fin n, C (a i) * X ^ i.val).natDegree = n := by
      rcases hsum_deg with hlt | rfl
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt),
          Polynomial.natDegree_X_pow]
      · simp
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hb), hp_deg]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hmul : C b * u = X ^ n + ∑ i : Fin n, C (a i) * X ^ i.val := by
      simp [u, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hb]
    rw [hu0, mul_zero] at hmul
    have hcoeff := congr_arg (fun p : ℝ[X] ↦ p.coeff n) hmul
    simp only [coeff_zero, coeff_add, coeff_X_pow, ↓reduceIte, coeff_finset_sum] at hcoeff
    have hsum0 : ∑ i : Fin n, (C (a i) * X ^ i.val).coeff n = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_C_mul, coeff_X_pow]
      simp [Nat.ne_of_gt i.isLt]
    rw [hsum0, add_zero] at hcoeff
    exact zero_ne_one hcoeff
  refine ⟨⟨inferInstance, inferInstance⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simpa using hg
  · rw [eq_top_iff]
    intro p _
    rw [Set.range_const]
    exact Submodule.mem_span_singleton.mpr ⟨p, mul_one p⟩
  · cases n with
    | zero =>
      have hu_unit : IsUnit u := by
        simp only [u, pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hb))
      have htop : Ideal.span ({u} : Set ℝ[X]) = ⊤ := Ideal.span_singleton_eq_top.mpr hu_unit
      have : Subsingleton (ℝ[X] ⧸ Ideal.span ({u} : Set ℝ[X])) := by
        rw [htop]
        infer_instance
      exact Module.finrank_zero_of_subsingleton
    | succ m =>
      let n' := m + 1
      let I := Ideal.span ({u} : Set ℝ[X])
      let v : Fin n' → (ℝ[X] ⧸ I) := fun k ↦ Ideal.Quotient.mk I (X ^ k.val)
      have hv_li : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let q : ℝ[X] := ∑ k : Fin n', C (g k) * X ^ k.val
        have hq_mem : q ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          have hmap : Ideal.Quotient.mk I q = ∑ k : Fin n', g k • v k := by
            simp only [q, v, map_sum, map_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change C (g k) • (Ideal.Quotient.mk I) (X ^ k.val) =
              g k • (Ideal.Quotient.mk I) (X ^ k.val)
            exact C_smul_eq_smul _ _
          rw [hmap, hg]
        rw [Ideal.mem_span_singleton] at hq_mem
        obtain ⟨r, hr⟩ := hq_mem
        have hq0 : q = 0 := by
          by_contra hq_ne
          have hr_ne : r ≠ 0 := fun hr0 ↦ hq_ne (by simp [hr, hr0])
          have hdeg_le : q.natDegree < n' := by
            refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
            rw [Finset.fold_max_lt]
            refine ⟨Nat.succ_pos m, fun k _ ↦ ?_⟩
            calc
              (C (g k) * X ^ k.val).natDegree ≤ (C (g k)).natDegree + (X ^ k.val).natDegree :=
                Polynomial.natDegree_mul_le
              _ = k.val := by simp
              _ < n' := k.isLt
          have hdeg_mul : (u * r).natDegree = n' + r.natDegree := by
            rw [Polynomial.natDegree_mul hu_ne hr_ne, hu_deg]
          rw [hr, hdeg_mul] at hdeg_le
          omega
        intro k
        have hk := congr_arg (fun p : ℝ[X] ↦ p.coeff k.val) hq0
        simp only [q, coeff_finset_sum, coeff_C_mul, coeff_X_pow, coeff_zero] at hk
        rw [Finset.sum_eq_single k] at hk
        · simpa using hk
        · intro j _ hj
          have hne : k.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hk'
          exact (hk' (Finset.mem_univ k)).elim
      have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
        have hmod_eq : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (p % u) := by
          rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨p / u, ?_⟩
          have hdiv := EuclideanDomain.div_add_mod p u
          linear_combination -hdiv
        rw [hmod_eq]
        have hlt : (p % u).natDegree < n' := by
          have hlt0 := Polynomial.natDegree_mod_lt p (by
            change u.natDegree ≠ 0
            rw [hu_deg]
            exact Nat.succ_ne_zero m)
          simpa [hu_deg, n'] using hlt0
        rw [Polynomial.as_sum_range' (p % u) n' hlt, map_sum]
        refine sum_mem fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [← C_mul_X_pow_eq_monomial, map_mul]
        have hsmul : (Ideal.Quotient.mk I) (C ((p % u).coeff k)) *
            (Ideal.Quotient.mk I) (X ^ k) =
            (p % u).coeff k • (Ideal.Quotient.mk I) (X ^ k) := by
          change C ((p % u).coeff k) • (Ideal.Quotient.mk I) (X ^ k) =
            (p % u).coeff k • (Ideal.Quotient.mk I) (X ^ k)
          exact C_smul_eq_smul _ _
        rw [hsmul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨k, hk⟩, rfl⟩
      let b_quot : Module.Basis (Fin n') ℝ (ℝ[X] ⧸ I) := Module.Basis.mk hv_li hv_span.ge
      simpa using Module.finrank_eq_card_basis b_quot

/-- Section 2.3, Eq. (2): For every $n \in \mathbb{N}$, the controllable canonical form pair
`(companionMatrix a, companionInput b)` with $b \neq 0$ satisfies Kalman's matrix controllability
criterion `Matrix.IsControllable`. -/
theorem isControllable_companion {n : ℕ} (a : Fin n → ℝ) {b : ℝ} (hb : b ≠ 0) :
    Matrix.IsControllable (companionMatrix a) (companionInput b) := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin, eq_top_iff]
  intro v _
  let R := Matrix.reachableSubmoduleUpTo (companionMatrix a) (companionInput b) n
  let e₀ : Fin 1 → ℝ := fun _ ↦ 1
  let c : ℕ → Fin n → ℝ := fun k ↦ (companionMatrix a ^ k * companionInput b) *ᵥ e₀
  have hc_mem : ∀ k < n, c k ∈ R :=
    fun k hk ↦ Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo hk e₀
  have hc_zero : c 0 = fun i ↦ if i.val + 1 = n then b else 0 := by
    ext i
    simp [c, e₀, companionInput, Matrix.mulVec, dotProduct]
  have hc_succ : ∀ k (i : Fin n) (hi : i.val + 1 < n),
      c (k + 1) i = c k ⟨i.val + 1, hi⟩ := by
    intro k i hi
    have hpow : c (k + 1) = (companionMatrix a) *ᵥ c k := by
      simp [c, pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hpow, Matrix.mulVec, dotProduct]
    have hrow : ∀ j : Fin n, companionMatrix a i j * c k j =
        if j = ⟨i.val + 1, hi⟩ then c k ⟨i.val + 1, hi⟩ else 0 := by
      intro j
      simp only [companionMatrix, Matrix.of_apply, hi, ↓reduceIte]
      by_cases hj : j = ⟨i.val + 1, hi⟩
      · subst hj; simp
      · have hjv : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
        simp [hj, hjv]
    simp [hrow]
  have hc_anti : ∀ k : ℕ, ∀ i : Fin n,
      (i.val + k + 1 < n → c k i = 0) ∧ (i.val + k + 1 = n → c k i = b) := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [hc_zero]
      constructor
      · intro hlt
        simp [Nat.ne_of_lt hlt]
      · intro heq
        simp [heq]
    | succ k ih =>
      intro i
      constructor
      · intro hlt
        have hi : i.val + 1 < n := by omega
        rw [hc_succ k i hi]
        exact (ih ⟨i.val + 1, hi⟩).1 (by simp; omega)
      · intro heq
        have hi : i.val + 1 < n := by omega
        rw [hc_succ k i hi]
        exact (ih ⟨i.val + 1, hi⟩).2 (by simp; omega)
  have hsingle : ∀ k : ℕ, (hk : k < n) →
      Pi.single (⟨n - 1 - k, by omega⟩ : Fin n) (1 : ℝ) ∈ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i₀ : Fin n := ⟨n - 1 - k, by omega⟩
      let tail : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ i₀.val < j.val)
      let w : Fin n → ℝ := c k - ∑ j ∈ tail, c k j • Pi.single j (1 : ℝ)
      have htail_mem : (∑ j ∈ tail, c k j • Pi.single j (1 : ℝ)) ∈ R := by
        refine Submodule.sum_mem R fun j hj ↦ Submodule.smul_mem R _ ?_
        have hlt : i₀.val < j.val := (Finset.mem_filter.mp hj).2
        have hkj : n - 1 - j.val < k := by dsimp [i₀] at hlt; omega
        have hmem := ih (n - 1 - j.val) hkj (by omega)
        have hj_eq : (⟨n - 1 - (n - 1 - j.val), by omega⟩ : Fin n) = j := by
          ext; dsimp; omega
        rwa [hj_eq] at hmem
      have hw_mem : w ∈ R := Submodule.sub_mem R (hc_mem k hk) htail_mem
      have hw_eq : w = b • Pi.single i₀ (1 : ℝ) := by
        ext l
        have hsum_eval :
            (∑ j ∈ tail, c k j • Pi.single j (1 : ℝ)) l = if l ∈ tail then c k l else 0 := by
          rw [Finset.sum_apply]
          by_cases hl : l ∈ tail
          · rw [Finset.sum_eq_single l]
            · simp [hl]
            · intro j _ hjl
              simp [hjl]
            · intro hnot; exact (hnot hl).elim
          · rw [Finset.sum_eq_zero]
            · simp [hl]
            · intro j hj
              have hjl : l ≠ j := fun h ↦ hl (h ▸ hj)
              simp [hjl]
        simp only [w, Pi.sub_apply, hsum_eval, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hl_eq : l = i₀
        · have hnot : i₀ ∉ tail := by simp [tail]
          have hval : c k i₀ = b := (hc_anti k i₀).2 (by dsimp [i₀]; omega)
          simp [hl_eq, hnot, hval]
        · have hne_val : l.val ≠ i₀.val := fun h ↦ hl_eq (Fin.ext h)
          by_cases hgt : i₀.val < l.val
          · have hl_in : l ∈ tail := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hgt⟩
            simp [hl_eq, hl_in]
          · have hlt : l.val + k + 1 < n := by dsimp [i₀] at hne_val hgt; omega
            have hl_not : l ∉ tail := fun h ↦ hgt (Finset.mem_filter.mp h).2
            have hval : c k l = 0 := (hc_anti k l).1 hlt
            simp [hl_eq, hl_not, hval]
      have hsingle_eq : Pi.single i₀ (1 : ℝ) = b⁻¹ • w := by
        rw [hw_eq, smul_smul, inv_mul_cancel₀ hb, one_smul]
      rw [hsingle_eq]
      exact Submodule.smul_mem R _ hw_mem
  have hv_eq : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro j _ hjl
      simp [hjl]
    · intro hl
      exact (hl (Finset.mem_univ l)).elim
  rw [hv_eq]
  refine Submodule.sum_mem R fun i _ ↦ Submodule.smul_mem R _ ?_
  have hmem := hsingle (n - 1 - i.val) (by omega)
  have hi_eq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
    ext; dsimp; omega
  rwa [hi_eq] at hmem

/-- For $n = 2$, the controllable canonical form pair `(companionMatrix a, companionInput b)` with
$b \neq 0$ satisfies Kalman's matrix controllability criterion `Matrix.IsControllable`. -/
theorem isControllable_companion_two (a : Fin 2 → ℝ) {b : ℝ} (hb : b ≠ 0) :
    Matrix.IsControllable (companionMatrix a) (companionInput b) :=
  isControllable_companion a hb

/-! ### 5. Transfer matrix and minimum-phase SISO transfer functions -/

/-- Section 2.5: Transfer matrix $\mathcal{M} \in \mathbb{R}(s)^{p \times m}$ relating outputs
$\hat{y}_\beta = 1 \otimes y_\beta$ to an $\mathbb{R}(s)$-basis $\hat{u}_\alpha = 1 \otimes
u_\alpha$ in $\mathbb{R}(s) \otimes_{\mathbb{R}[s]} \Lambda$ where $\mathbb{R}(s) =
\mathrm{RatFunc}\,\mathbb{R}$. -/
noncomputable def transferMatrix {m p : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ[X] M]
    (u : Fin m → M) (y : Fin p → M)
    (hu : LinearIndependent (RatFunc ℝ) (fun α : Fin m ↦ (1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] u α))
    (hspan : Submodule.span (RatFunc ℝ)
      (Set.range (fun α : Fin m ↦ (1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] u α)) = ⊤) :
    Matrix (Fin p) (Fin m) (RatFunc ℝ) :=
  let b : Module.Basis (Fin m) (RatFunc ℝ) (RatFunc ℝ ⊗[ℝ[X]] M) := Module.Basis.mk hu hspan.ge
  Matrix.of fun β α ↦ b.repr ((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] y β) α

theorem transferMatrix_spec {m p : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ[X] M]
    (u : Fin m → M) (y : Fin p → M)
    (hu : LinearIndependent (RatFunc ℝ) (fun α : Fin m ↦ (1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] u α))
    (hspan : Submodule.span (RatFunc ℝ)
      (Set.range (fun α : Fin m ↦ (1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] u α)) = ⊤)
    (β : Fin p) :
    (1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] y β =
      ∑ α : Fin m, transferMatrix u y hu hspan β α • ((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] u α) := by
  let b : Module.Basis (Fin m) (RatFunc ℝ) (RatFunc ℝ ⊗[ℝ[X]] M) := Module.Basis.mk hu hspan.ge
  have hsum := b.sum_repr ((1 : RatFunc ℝ) ⊗ₜ[ℝ[X]] y β)
  rw [← hsum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [transferMatrix, b]

/-- Section 2.5 (Transfer function): A nonzero polynomial $a(s) \in \mathbb{R}[s]$ is minimum-phase
if either $a$ is a nonzero constant ($\deg a = 0$) or every complex root of $a$ has strictly
negative real part ($\mathrm{Re}(z) < 0$). -/
def IsMinimumPhasePoly (a : ℝ[X]) : Prop :=
  a ≠ 0 ∧ (a.natDegree = 0 ∨ ∀ z : ℂ, Polynomial.aeval z a = 0 → z.re < 0)

/-- Section 4.1 (line 339): If the numerator polynomial $b(s) = \sum_\beta b_\beta s^\beta$ of a
SISO transfer function is minimum-phase (`IsMinimumPhasePoly b`), then its constant term
$b_0 = b.\mathrm{coeff}\,0$ is nonzero. -/
theorem coeff_zero_ne_zero_of_isMinimumPhasePoly {b : ℝ[X]} (hb : IsMinimumPhasePoly b) :
    b.coeff 0 ≠ 0 := by
  rcases hb with ⟨hb_ne, hdeg | hroots⟩
  · intro h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [h0, map_zero] at hC
    exact hb_ne hC
  · intro h0
    have heval0 : Polynomial.aeval (0 : ℂ) b = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      simp [h0]
    have hlt := hroots 0 heval0
    simp at hlt

end LTISystems

end Papers.arxiv_2410_07040
