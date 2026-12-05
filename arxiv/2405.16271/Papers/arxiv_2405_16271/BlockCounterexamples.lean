module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_16271/README.md.
-/

public import Mathlib.Algebra.Ring.Rat
public import Papers.arxiv_2405_16271.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Lie.Derivation.Quotient

/-!
# Sharpness Counterexamples for Multi-Block Closed Products

This module provides characteristic-zero (`ℚ`-algebra) commutative-algebra counterexamples
establishing the necessity of the repaired hypotheses in the multi-block closed-product criteria
from Sections 5.3 and 5.4 of Levin and Zuevsky, *The hierarchies of identities and closed products
for multiple complexes* (`arXiv:2405.16271`). All derivations are constructed directly via
`TauCeti.derivationEquivDerivationLieAlgebra` and `TauCeti.derivationQuotientHom`, and every
counterexample satisfies all standing finite-order and distributed-power hypotheses.

## Main declarations

* `Papers.arxiv_2405_16271.exists_counterexample_singleDiff_blocks_case2`:
  Section 5.3, Case 2 (`identZ.tex`, lines 3334–3379): `{d_a ψ, ψ} ∈ I(2)` fails to force
  `d_a`-closedness when `k' = 1` and `q_1 = 1`.
* `Papers.arxiv_2405_16271.exists_counterexample_multiDiff_cond1`:
  Section 5.4, Condition 1 (`identZ.tex`, lines 3475–3485): a maximal-order bound on a single
  block does not annihilate `d_a^r` of a multi-block product.
* `Papers.arxiv_2405_16271.exists_counterexample_multiDiff_cond2`:
  Section 5.4, Condition 2 (`identZ.tex`, lines 3488–3492): matching a single block to a distinct
  block at maximal power minus one does not force `d_a`-closedness of the whole product.
-/

public section

namespace Papers.arxiv_2405_16271

section BlockCounterexamples

private lemma isDistributedIdeal_pair_of_mul_eq_zero_comm' {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] {x y : B} (hxx : x * x = 0) (hxy : x * y = 0) (hyy : y * y = 0) :
    IsDistributedIdeal R 2 {x, y} := by
  rw [isDistributedIdeal_iff]
  intro l f s hs hfs
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
  rw [multiProd_apply, Fin.prod_ofFn, ← Finset.prod_mul_prod_compl ({i, j} : Finset (Fin l)) f,
    Finset.prod_pair hij]
  have hi : f i = x ∨ f i = y := by simpa using hfs i (by simp)
  have hj : f j = x ∨ f j = y := by simpa using hfs j (by simp)
  have hmul : f i * f j = 0 := by
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [hi, hj, hxx]
    · rw [hi, hj, hxy]
    · rw [hi, hj, mul_comm, hxy]
    · rw [hi, hj, hyy]
  rw [hmul, zero_mul]

private lemma mem_stableDerivations_ideal_span' {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] (D : TauCeti.derivationLieAlgebra R P) {S : Set P}
    (hS : ∀ g ∈ S, (D : Module.End R P) g ∈ Ideal.span S) :
    D ∈ TauCeti.stableDerivations R ((Ideal.span S).restrictScalars R) := by
  rw [TauCeti.mem_stableDerivations]
  intro x hx
  have hx' : x ∈ Ideal.span S := hx
  change (D : Module.End R P) x ∈ Ideal.span S
  refine Submodule.span_induction (fun g hg ↦ hS g hg) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact (Ideal.span S).add_mem hu hv)
    (fun r u hu hDu ↦ by
      rw [smul_eq_mul, TauCeti.derivationLieAlgebra.leibniz]
      exact (Ideal.span S).add_mem ((Ideal.span S).mul_mem_left _ hu)
        ((Ideal.span S).mul_mem_left _ hDu)) hx'

private lemma coeff_eq_zero_of_mem_ideal_span' {σ : Type*} {P : (σ →₀ ℕ) → Prop}
    (hdown : ∀ m₁ m₂, P (m₁ + m₂) → P m₂) {S : Set (MvPolynomial σ ℚ)}
    (hS : ∀ g ∈ S, ∀ m, P m → g.coeff m = 0) :
    ∀ f ∈ Ideal.span S, ∀ m, P m → f.coeff m = 0 := by
  classical
  intro f hf
  refine Submodule.span_induction (fun g hg ↦ hS g hg) (fun m _ ↦ by simp)
    (fun u v _ _ hu hv m hm ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hu m hm, hv m hm, add_zero])
    (fun p u _ hu m hm ↦ ?_) hf
  rw [smul_eq_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [hu ab.2 (hdown ab.1 ab.2 (Finset.mem_antidiagonal.mp hab ▸ hm)), mul_zero]

private lemma mk_ne_zero_of_monomial_pred' {σ : Type*} {P : (σ →₀ ℕ) → Prop}
    (hdown : ∀ m₁ m₂, P (m₁ + m₂) → P m₂) {S : Set (MvPolynomial σ ℚ)}
    (hS : ∀ g ∈ S, ∀ m, P m → g.coeff m = 0)
    {f : MvPolynomial σ ℚ} {m : σ →₀ ℕ} (hm : P m) (hcoeff : f.coeff m ≠ 0) :
    Ideal.Quotient.mk (Ideal.span S) f ≠ 0 := fun h0 ↦
  hcoeff (coeff_eq_zero_of_mem_ideal_span' hdown hS f (Ideal.Quotient.eq_zero_iff_mem.mp h0) m hm)

private lemma isClosedCompletion_pair_univ' {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (D : TauCeti.derivationLieAlgebra R B) (f : Fin 2 → B) :
    IsClosedCompletion R D f {0, 1} :=
  isClosedCompletion_of_forall_compl_eq_zero fun j hj ↦
    absurd (by fin_cases j <;> simp : j ∈ ({0, 1} : Finset (Fin 2))) (Finset.mem_compl.mp hj)

private lemma coeff_X_pow_mul_X_pow' {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (i j : σ)
    (a b : ℕ) :
    (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℚ).coeff m =
      if Finsupp.single i a + Finsupp.single j b = m then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

private lemma coeff_X_mul_X' {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (i j : σ) :
    (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℚ).coeff m =
      if Finsupp.single i 1 + Finsupp.single j 1 = m then 1 else 0 := by
  simpa using coeff_X_pow_mul_X_pow' m i j 1 1

/-- Counterexample for Section 5.3, Case 2 (`identZ.tex`, lines 3334–3379): when `p_1 = 2 ≠ 1`
with `p_1 + 1 = p(φ) = 3` and there is a single undifferentiated block of multiplicity `q_1 = 1`,
`{D ψ, ψ} ∈ I(2)` does not force `D (multiProd ℚ 2 ![D^2 φ, ψ]) = 0`, even in a commutative
`ℚ`-algebra where all factors have finite maximal differential order and finite distributed
maximal power `2`. -/
theorem exists_counterexample_singleDiff_blocks_case2 :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A)
      (D : TauCeti.derivationLieAlgebra ℚ A) (φ ψ : A),
      HasMaxDiffOrder D φ 3 ∧
      ((D : Module.End ℚ A) ^ 2) φ ≠ 0 ∧
      HasMaxDiffOrder D ψ 2 ∧
      (D : Module.End ℚ A) ψ ≠ 0 ∧
      HasDistributedMaxPower ℚ (((D : Module.End ℚ A) ^ 2) φ) 2 ∧
      HasDistributedMaxPower ℚ ψ 2 ∧
      HasDistributedMaxPower ℚ ((D : Module.End ℚ A) ψ) 2 ∧
      IsDistributedIdeal ℚ 2 {(D : Module.End ℚ A) ψ, ψ} ∧
      VanishesPair ℚ ((D : Module.End ℚ A) ψ) ψ ∧
      multiProd ℚ 2 ![((D : Module.End ℚ A) ^ 2) φ, ψ] ≠ 0 ∧
      IsClosedCompletion ℚ D ![((D : Module.End ℚ A) ^ 2) φ, ψ] {0, 1} ∧
      (D : Module.End ℚ A) (multiProd ℚ 2 ![((D : Module.End ℚ A) ^ 2) φ, ψ]) ≠ 0 := by
  let P := MvPolynomial (Fin 5) ℚ
  let a : P := MvPolynomial.X 0
  let b : P := MvPolynomial.X 1
  let c : P := MvPolynomial.X 2
  let x : P := MvPolynomial.X 3
  let y : P := MvPolynomial.X 4
  let gens : Set P := {a * a, a * b, a * c, b * b, b * c, c * c, x * x, x * y, y * y}
  let I : Ideal P := Ideal.span gens
  let Da : TauCeti.derivationLieAlgebra ℚ P :=
    TauCeti.derivationEquivDerivationLieAlgebra
      (b • MvPolynomial.pderiv (0 : Fin 5) + c • MvPolynomial.pderiv (1 : Fin 5) +
        y • MvPolynomial.pderiv (3 : Fin 5))
  have hDa_apply : ∀ f : P, (Da : Module.End ℚ P) f =
      b * MvPolynomial.pderiv 0 f + c * MvPolynomial.pderiv 1 f +
        y * MvPolynomial.pderiv 3 f := fun f ↦ by
    simp [Da, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  have hDa_a : (Da : Module.End ℚ P) a = b := by simp [hDa_apply, a, MvPolynomial.pderiv_X]
  have hDa_b : (Da : Module.End ℚ P) b = c := by simp [hDa_apply, b, MvPolynomial.pderiv_X]
  have hDa_c : (Da : Module.End ℚ P) c = 0 := by simp [hDa_apply, c, MvPolynomial.pderiv_X]
  have hDa_x : (Da : Module.End ℚ P) x = y := by simp [hDa_apply, x, MvPolynomial.pderiv_X]
  have hDa_y : (Da : Module.End ℚ P) y = 0 := by simp [hDa_apply, y, MvPolynomial.pderiv_X]
  have hDa_I : Da ∈ TauCeti.stableDerivations ℚ (I.restrictScalars ℚ) := by
    refine mem_stableDerivations_ideal_span' Da fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_a, mul_comm b a]
      exact I.add_mem (Ideal.subset_span (by simp [gens])) (Ideal.subset_span (by simp [gens]))
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_a, hDa_b]
      exact I.add_mem (Ideal.subset_span (by simp [gens])) (Ideal.subset_span (by simp [gens]))
    · simp only [TauCeti.derivationLieAlgebra.leibniz, hDa_a, hDa_c, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_b, mul_comm c b]
      exact I.add_mem (Ideal.subset_span (by simp [gens])) (Ideal.subset_span (by simp [gens]))
    · simp only [TauCeti.derivationLieAlgebra.leibniz, hDa_b, hDa_c, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_c]
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x, mul_comm y x]
      exact I.add_mem (Ideal.subset_span (by simp [gens])) (Ideal.subset_span (by simp [gens]))
    · simp only [TauCeti.derivationLieAlgebra.leibniz, hDa_x, hDa_y, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_y]
  let D : TauCeti.derivationLieAlgebra ℚ (P ⧸ I) :=
    TauCeti.derivationQuotientHom ℚ I ⟨Da, hDa_I⟩
  have hD_mk : ∀ f : P, (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Da : Module.End ℚ P) f) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ I ⟨Da, hDa_I⟩
  let pred (m : Fin 5 →₀ ℕ) : Prop := m 0 + m 1 + m 2 ≤ 1 ∧ m 3 + m 4 ≤ 1
  have hdown : ∀ m₁ m₂ : Fin 5 →₀ ℕ, pred (m₁ + m₂) → pred m₂ := by
    intro m₁ m₂ ⟨h1, h2⟩; simp only [Finsupp.add_apply] at h1 h2; exact ⟨by omega, by omega⟩
  have hpred : ∀ g ∈ gens, ∀ m, pred m → g.coeff m = 0 := by
    intro g hg m ⟨h1, h2⟩
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [coeff_X_mul_X']; split_ifs with heq; · subst heq; simp at h1 h2
        · rfl
  have hDa_a' : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I b := by
    rw [hD_mk, hDa_a]
  have hDa_b' : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I b) = Ideal.Quotient.mk I c := by
    rw [hD_mk, hDa_b]
  have hDa_c' : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I c) = 0 := by
    rw [hD_mk, hDa_c, map_zero]
  have hDa_x' : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I y := by
    rw [hD_mk, hDa_x]
  have hDa_y' : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I y) = 0 := by
    rw [hD_mk, hDa_y, map_zero]
  have hD2_a : ((D : Module.End ℚ (P ⧸ I)) ^ 2) (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I c := by rw [pow_two, mul_apply_eq_comp, hDa_a', hDa_b']
  have hmk_zero : ∀ g ∈ gens, Ideal.Quotient.mk I g = 0 := fun g hg ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
  have hideal : IsDistributedIdeal ℚ 2
      {(D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x), Ideal.Quotient.mk I x} := by
    rw [hDa_x']
    exact isDistributedIdeal_pair_of_mul_eq_zero_comm'
      (by rw [← map_mul]; exact hmk_zero _ (by simp [gens]))
      (by rw [mul_comm, ← map_mul]; exact hmk_zero _ (by simp [gens]))
      (by rw [← map_mul]; exact hmk_zero _ (by simp [gens]))
  refine ⟨P ⧸ I, inferInstance, inferInstance, D, Ideal.Quotient.mk I a, Ideal.Quotient.mk I x,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hideal, hideal.vanishesPair (by simp) (by simp), ?_,
    isClosedCompletion_pair_univ' _ _, ?_⟩
  · rw [hasMaxDiffOrder_iff, pow_succ', mul_apply_eq_comp, hD2_a, hDa_c']
  · rw [hD2_a]
    exact mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 2 1) ⟨by simp, by simp⟩
      (by simp [c, MvPolynomial.coeff_X])
  · rw [hasMaxDiffOrder_iff, pow_two, mul_apply_eq_comp, hDa_x', hDa_y']
  · rw [hDa_x']
    exact mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 4 1) ⟨by simp, by simp⟩
      (by simp [y, MvPolynomial.coeff_X])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, hD2_a, sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, hDa_x', sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · simp only [multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hD2_a, ← map_mul]
    exact mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 2 1 + Finsupp.single 3 1)
      ⟨by simp, by simp⟩ (by rw [coeff_X_mul_X']; simp)
  · simp only [multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hD2_a, TauCeti.derivationLieAlgebra.leibniz, hDa_c', zero_mul, zero_add, hDa_x', ← map_mul]
    exact mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 2 1 + Finsupp.single 4 1)
      ⟨by simp, by simp⟩ (by rw [coeff_X_mul_X']; simp)

/-- Counterexample for Section 5.4, Condition 1 (`identZ.tex`, lines 3475–3485): requiring the
maximal-order bound on only one block (`∃ i`) does not imply
`((d a : Module.End ℚ A) ^ r) (multiProd ℚ 2 f) = 0` for any `r ≥ 1`, even in a commutative
`ℚ`-algebra where both factors have finite maximal differential order and finite distributed
maximal power `2`, the product is nonzero, and the completion is closed. -/
theorem exists_counterexample_multiDiff_cond1 {r : ℕ} (hr : 1 ≤ r) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A)
      (d : DiffDir → TauCeti.derivationLieAlgebra ℚ A) (a : DiffDir) (φ₀ φ₁ : A),
      SatisfiesCommRel d (fun _ _ ↦ 1) ∧
      multiProd ℚ 2 ![φ₀, φ₁] ≠ 0 ∧
      HasMaxDiffOrder (d a) φ₀ 1 ∧
      HasMaxDiffOrder (d a) φ₀ r ∧
      HasMaxDiffOrder (d a) φ₁ (r + 1) ∧
      HasDistributedMaxPower ℚ φ₀ 2 ∧
      HasDistributedMaxPower ℚ φ₁ 2 ∧
      IsClosedCompletion ℚ (d a) ![φ₀, φ₁] {0, 1} ∧
      ((d a : Module.End ℚ A) ^ r) (multiProd ℚ 2 ![φ₀, φ₁]) ≠ 0 := by
  let P := MvPolynomial (Fin 3) ℚ
  let x₀ : P := MvPolynomial.X 0
  let x₁ : P := MvPolynomial.X 1
  let x₂ : P := MvPolynomial.X 2
  let gens : Set P :=
    {x₀ * x₀} ∪ { g : P | ∃ u v : ℕ, u + v = r + 1 ∧ g = x₁ ^ u * x₂ ^ v }
  let I : Ideal P := Ideal.span gens
  let Da : TauCeti.derivationLieAlgebra ℚ P :=
    TauCeti.derivationEquivDerivationLieAlgebra (x₂ • MvPolynomial.pderiv (1 : Fin 3))
  have hDa_apply : ∀ f : P, (Da : Module.End ℚ P) f = x₂ * MvPolynomial.pderiv 1 f := fun f ↦ by
    simp [Da, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  have hDa_x0 : (Da : Module.End ℚ P) x₀ = 0 := by simp [hDa_apply, x₀, MvPolynomial.pderiv_X]
  have hDa_pow2 : ∀ v : ℕ, (Da : Module.End ℚ P) (x₂ ^ v) = 0 := fun v ↦ by
    rw [hDa_apply, MvPolynomial.pderiv_pow]; simp [x₂, MvPolynomial.pderiv_X]
  have hDa_mon : ∀ u v : ℕ, (Da : Module.End ℚ P) (x₁ ^ u * x₂ ^ v) =
      (u : ℚ) • (x₁ ^ (u - 1) * x₂ ^ (v + 1)) := fun u v ↦ by
    rw [TauCeti.derivationLieAlgebra.leibniz, hDa_pow2, mul_zero, add_zero, hDa_apply,
      MvPolynomial.pderiv_pow]
    cases u with
    | zero => simp
    | succ u' =>
      simp only [x₁, x₂, MvPolynomial.pderiv_X, Nat.add_sub_cancel, Pi.single_eq_same,
        Algebra.smul_def, map_natCast]
      ring
  have hDa_I : Da ∈ TauCeti.stableDerivations ℚ (I.restrictScalars ℚ) := by
    refine mem_stableDerivations_ideal_span' Da fun g hg ↦ ?_
    rcases hg with rfl | ⟨u, v, huv, rfl⟩
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x0]
    · rw [hDa_mon]
      cases u with
      | zero => simp
      | succ u' =>
        rw [Nat.add_sub_cancel, MvPolynomial.smul_eq_C_mul]
        exact I.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨u', v + 1, by omega, rfl⟩))
  let da : TauCeti.derivationLieAlgebra ℚ (P ⧸ I) :=
    TauCeti.derivationQuotientHom ℚ I ⟨Da, hDa_I⟩
  have hda_mk : ∀ f : P, (da : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Da : Module.End ℚ P) f) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ I ⟨Da, hDa_I⟩
  have hda_pow_mk : ∀ (k : ℕ) (f : P),
      ((da : Module.End ℚ (P ⧸ I)) ^ k) (Ideal.Quotient.mk I f) =
        Ideal.Quotient.mk I (((Da : Module.End ℚ P) ^ k) f) := by
    intro k f; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih, hda_mk]
  have hDa_pow_x1 : ∀ k j : ℕ, ((Da : Module.End ℚ P) ^ k) (x₁ ^ j) =
      (j.descFactorial k : ℚ) • (x₁ ^ (j - k) * x₂ ^ k) := by
    intro k; induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [pow_succ', mul_apply_eq_comp, ih j, map_smul, hDa_mon, smul_smul,
        Nat.descFactorial_succ, Nat.cast_mul, mul_comm, Nat.sub_sub]
  have hDa_pow_mul_x0 : ∀ (k : ℕ) (f : P),
      ((Da : Module.End ℚ P) ^ k) (x₀ * f) = x₀ * ((Da : Module.End ℚ P) ^ k) f := by
    intro k f; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
        TauCeti.derivationLieAlgebra.leibniz, hDa_x0, zero_mul, zero_add]
  let d : DiffDir → TauCeti.derivationLieAlgebra ℚ (P ⧸ I) := fun _ ↦ da
  let pred (m : Fin 3 →₀ ℕ) : Prop := m 0 ≤ 1 ∧ m 1 + m 2 ≤ r
  have hdown : ∀ m₁ m₂ : Fin 3 →₀ ℕ, pred (m₁ + m₂) → pred m₂ := by
    intro m₁ m₂ ⟨h1, h2⟩; simp only [Finsupp.add_apply] at h1 h2; exact ⟨by omega, by omega⟩
  have hpred : ∀ g ∈ gens, ∀ m, pred m → g.coeff m = 0 := by
    intro g hg m ⟨h1, h2⟩
    rcases hg with rfl | ⟨u, v, huv, rfl⟩
    · rw [coeff_X_mul_X']; split_ifs with heq; · subst heq; simp at h1
      · rfl
    · rw [coeff_X_pow_mul_X_pow']; split_ifs with heq; · subst heq; simp at h2; omega
      · rfl
  refine ⟨P ⧸ I, inferInstance, inferInstance, d, .horiz, Ideal.Quotient.mk I x₀,
    Ideal.Quotient.mk I (x₁ ^ r), ?_, ?_, ?_, ?_, ?_, ?_, ?_, isClosedCompletion_pair_univ' _ _,
    ?_⟩
  · rw [satisfiesCommRel_iff]; intro _ _ _; simp [d]
  · simp only [multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_mul]
    exact mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 0 1 + Finsupp.single 1 r)
      ⟨by simp, by simp⟩ (by
        rw [show x₀ * x₁ ^ r = x₀ ^ 1 * x₁ ^ r by simp, coeff_X_pow_mul_X_pow']; simp)
  · rw [hasMaxDiffOrder_iff, pow_one]; dsimp only [d]; rw [hda_mk, hDa_x0, map_zero]
  · rw [hasMaxDiffOrder_iff]; dsimp only [d]
    exact Module.End.pow_map_zero_of_le hr (by rw [pow_one, hda_mk, hDa_x0, map_zero])
  · rw [hasMaxDiffOrder_iff]; dsimp only [d]
    rw [hda_pow_mk, hDa_pow_x1, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self r)]
    simp
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, sq, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, sq, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    have hsplit : x₁ ^ r * x₁ ^ r = x₁ ^ (r - 1) * (x₁ ^ (r + 1) * x₂ ^ 0) := by
      rw [pow_zero, mul_one, ← pow_add, ← pow_add]; congr 1; omega
    rw [hsplit]
    exact I.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨r + 1, 0, by omega, rfl⟩))
  · simp only [multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one, d]
    rw [← map_mul, hda_pow_mk, hDa_pow_mul_x0, hDa_pow_x1, Nat.descFactorial_self, Nat.sub_self,
      pow_zero, one_mul, mul_smul_comm]
    refine mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 0 1 + Finsupp.single 2 r)
      ⟨by simp, by simp⟩ ?_
    rw [MvPolynomial.coeff_smul, show x₀ * x₂ ^ r = x₀ ^ 1 * x₂ ^ r by simp,
      coeff_X_pow_mul_X_pow']
    simp only [↓reduceIte, smul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)

/-- Counterexample for Section 5.4, Condition 2 (`identZ.tex`, lines 3488–3492): having one block
whose `d a`-derivative matches a distinct block at maximal power minus one does not force
`d a (multiProd ℚ 2 f) = 0` when the second block is not itself annihilated or matched, even in a
commutative `ℚ`-algebra where both factors have finite maximal differential order and finite
distributed maximal power. -/
theorem exists_counterexample_multiDiff_cond2 :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A)
      (d : DiffDir → TauCeti.derivationLieAlgebra ℚ A) (a : DiffDir) (φ : A),
      SatisfiesCommRel d (fun _ _ ↦ 1) ∧
      multiProd ℚ 2 ![evalDiffWord d [] φ, evalDiffWord d [(a, 1)] φ] ≠ 0 ∧
      HasMaxDiffOrder (d a) (evalDiffWord d [] φ) 3 ∧
      HasMaxDiffOrder (d a) (evalDiffWord d [(a, 1)] φ) 2 ∧
      HasDistributedMaxPower ℚ (evalDiffWord d [] φ) 3 ∧
      HasDistributedMaxPower ℚ (evalDiffWord d [(a, 1)] φ) 2 ∧
      IsClosedCompletion ℚ (d a) ![evalDiffWord d [] φ, evalDiffWord d [(a, 1)] φ] {0, 1} ∧
      (d a : Module.End ℚ A)
        (multiProd ℚ 2 ![evalDiffWord d [] φ, evalDiffWord d [(a, 1)] φ]) ≠ 0 := by
  let P := MvPolynomial (Fin 3) ℚ
  let x₀ : P := MvPolynomial.X 0
  let x₁ : P := MvPolynomial.X 1
  let x₂ : P := MvPolynomial.X 2
  let gens : Set P := {x₀ ^ 3, x₀ ^ 2 * x₁, x₀ ^ 2 * x₂, x₁ * x₁, x₁ * x₂, x₂ * x₂}
  let I : Ideal P := Ideal.span gens
  let Da : TauCeti.derivationLieAlgebra ℚ P :=
    TauCeti.derivationEquivDerivationLieAlgebra
      (x₁ • MvPolynomial.pderiv (0 : Fin 3) + x₂ • MvPolynomial.pderiv (1 : Fin 3))
  have hDa_apply : ∀ f : P,
      (Da : Module.End ℚ P) f = x₁ * MvPolynomial.pderiv 0 f + x₂ * MvPolynomial.pderiv 1 f :=
    fun f ↦ by simp [Da, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  have hDa_x0 : (Da : Module.End ℚ P) x₀ = x₁ := by simp [hDa_apply, x₀, MvPolynomial.pderiv_X]
  have hDa_x1 : (Da : Module.End ℚ P) x₁ = x₂ := by simp [hDa_apply, x₁, MvPolynomial.pderiv_X]
  have hDa_x2 : (Da : Module.End ℚ P) x₂ = 0 := by simp [hDa_apply, x₂, MvPolynomial.pderiv_X]
  have hDa_I : Da ∈ TauCeti.stableDerivations ℚ (I.restrictScalars ℚ) := by
    refine mem_stableDerivations_ideal_span' Da fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · have h : (Da : Module.End ℚ P) (x₀ ^ 3) = (3 : P) * (x₀ ^ 2 * x₁) := by
        rw [hDa_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow]
        simp [x₀, x₁, MvPolynomial.pderiv_X]; ring
      rw [h]; exact I.mul_mem_left 3 (Ideal.subset_span (by simp [gens]))
    · have h : (Da : Module.End ℚ P) (x₀ ^ 2 * x₁) =
          (2 : P) * (x₀ * (x₁ * x₁)) + x₀ ^ 2 * x₂ := by
        rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, hDa_apply, MvPolynomial.pderiv_pow,
          MvPolynomial.pderiv_pow]
        simp [x₀, x₁, x₂, MvPolynomial.pderiv_X]; ring
      rw [h]
      exact I.add_mem (I.mul_mem_left 2 (I.mul_mem_left _ (Ideal.subset_span (by simp [gens]))))
        (Ideal.subset_span (by simp [gens]))
    · have h : (Da : Module.End ℚ P) (x₀ ^ 2 * x₂) = (2 : P) * (x₀ * (x₁ * x₂)) := by
        rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x2, mul_zero, add_zero, hDa_apply,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow]
        simp [x₀, x₁, x₂, MvPolynomial.pderiv_X]; ring
      rw [h]; exact I.mul_mem_left 2 (I.mul_mem_left _ (Ideal.subset_span (by simp [gens])))
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, mul_comm x₂ x₁]
      exact I.add_mem (Ideal.subset_span (by simp [gens])) (Ideal.subset_span (by simp [gens]))
    · simp only [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, hDa_x2, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x2]
  let da : TauCeti.derivationLieAlgebra ℚ (P ⧸ I) :=
    TauCeti.derivationQuotientHom ℚ I ⟨Da, hDa_I⟩
  have hda_mk : ∀ f : P, (da : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Da : Module.End ℚ P) f) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ I ⟨Da, hDa_I⟩
  let d : DiffDir → TauCeti.derivationLieAlgebra ℚ (P ⧸ I) := fun _ ↦ da
  let pred (m : Fin 3 →₀ ℕ) : Prop := m 0 ≤ 1 ∧ m 1 + m 2 ≤ 1
  have hdown : ∀ m₁ m₂ : Fin 3 →₀ ℕ, pred (m₁ + m₂) → pred m₂ := by
    intro m₁ m₂ ⟨h1, h2⟩; simp only [Finsupp.add_apply] at h1 h2; exact ⟨by omega, by omega⟩
  have hpred : ∀ g ∈ gens, ∀ m, pred m → g.coeff m = 0 := by
    intro g hg m ⟨h1, h2⟩
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq; · subst heq; simp at h1
      · rfl
    · rw [show x₀ ^ 2 * x₁ = x₀ ^ 2 * x₁ ^ 1 by simp, coeff_X_pow_mul_X_pow']
      split_ifs with heq; · subst heq; simp at h1
      · rfl
    · rw [show x₀ ^ 2 * x₂ = x₀ ^ 2 * x₂ ^ 1 by simp, coeff_X_pow_mul_X_pow']
      split_ifs with heq; · subst heq; simp at h1
      · rfl
    · rw [coeff_X_mul_X']; split_ifs with heq; · subst heq; simp at h2
      · rfl
    · rw [coeff_X_mul_X']; split_ifs with heq; · subst heq; simp at h2
      · rfl
    · rw [coeff_X_mul_X']; split_ifs with heq; · subst heq; simp at h2
      · rfl
  have hda0 : (da : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₀) = Ideal.Quotient.mk I x₁ := by
    rw [hda_mk, hDa_x0]
  have hda1 : (da : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₁) = Ideal.Quotient.mk I x₂ := by
    rw [hda_mk, hDa_x1]
  have hda2 : (da : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₂) = 0 := by
    rw [hda_mk, hDa_x2, map_zero]
  have hsq1 : Ideal.Quotient.mk I x₁ * Ideal.Quotient.mk I x₁ = 0 := by
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [gens]))
  refine ⟨P ⧸ I, inferInstance, inferInstance, d, .horiz, Ideal.Quotient.mk I x₀, ?_, ?_, ?_, ?_,
    ?_, ?_, isClosedCompletion_pair_univ' _ _, ?_⟩
  · rw [satisfiesCommRel_iff]; intro _ _ _; simp [d]
  · simp only [multiProd_two, evalDiffWord_nil, evalDiffWord_singleton, LinearMap.id_apply,
      pow_one, d, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hda0, ← map_mul]
    exact mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 0 1 + Finsupp.single 1 1)
      ⟨by simp, by simp⟩ (by rw [coeff_X_mul_X']; simp)
  · rw [hasMaxDiffOrder_iff, evalDiffWord_nil, LinearMap.id_apply]
    have h3 : ((d .horiz : Module.End ℚ (P ⧸ I)) ^ 3) (Ideal.Quotient.mk I x₀) =
        (da : Module.End ℚ _) ((da : Module.End ℚ _) ((da : Module.End ℚ _)
          (Ideal.Quotient.mk I x₀))) := by
      simp only [d]; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, pow_one]
    rw [h3, hda0, hda1, hda2]
  · rw [hasMaxDiffOrder_iff, evalDiffWord_singleton, pow_one]
    simp only [d, pow_two, mul_apply_eq_comp, hda0, hda1, hda2]
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, evalDiffWord_nil, LinearMap.id_apply,
      ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [gens]))
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, evalDiffWord_singleton, pow_one]
    simp only [d]; rw [hda0, sq]; exact hsq1
  · simp only [multiProd_two, evalDiffWord_nil, evalDiffWord_singleton, LinearMap.id_apply,
      pow_one, d, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hda0, TauCeti.derivationLieAlgebra.leibniz, hda0, hda1, hsq1, zero_add, ← map_mul]
    exact mk_ne_zero_of_monomial_pred' hdown hpred (m := Finsupp.single 0 1 + Finsupp.single 2 1)
      ⟨by simp, by simp⟩ (by rw [coeff_X_mul_X']; simp)

end BlockCounterexamples

end Papers.arxiv_2405_16271
