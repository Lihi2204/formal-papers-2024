module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2405_16271.Defs

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Lie.Derivation.Quotient

/-!
# Sharpness Counterexamples for Pair Transfer, Single-Element, and Two-Element Closed Products

This module provides commutative-algebra counterexamples establishing the necessity of the
repaired hypotheses in the pair-transfer deduction from Section 3.1 (`2`-torsion-freeness /
characteristic-`2` sharpness) and the closed-product criteria from Sections 4.3 and 5.1 of Levin
and Zuevsky, *The hierarchies of identities and closed products for multiple complexes*
(`arXiv:2405.16271`). All derivations are constructed directly via
`TauCeti.derivationEquivDerivationLieAlgebra` and `TauCeti.derivationQuotientHom`, and every
counterexample satisfies all standing finite-order and distributed-power hypotheses.

## Main declarations

* `Papers.arxiv_2405_16271.exists_counterexample_vanishesPair_deriv_charTwo`:
  Section 3.1 (`identZ.tex`, lines 2205–2207): `(φ, ψ) ∈ I(2)` and `D^2 φ = D^2 ψ = 0` fail to
  imply `(D φ, D ψ) ∈ I(2)` in characteristic `2` (`ZMod 2`) without `2`-torsion-freeness.
* `Papers.arxiv_2405_16271.exists_counterexample_block_self_pair_card_one`:
  Section 4.3, Case 1, Condition 2 (`identZ.tex`, lines 2998–3037): `d^{p_s + 1} φ, d^{p_s} φ ∈
  I(2)` fails to force `d`-closedness when `q_s = 1`.
* `Papers.arxiv_2405_16271.exists_counterexample_paired_block_order_ineq`:
  Section 4.3, Case 2, Condition 2 (`identZ.tex`, lines 3052–3102): `p_1 + 1 = p(φ)` and
  `2 p_1 ≥ p(φ)` fail to force `d`-closedness without a distributed maximal-power bound.
* `Papers.arxiv_2405_16271.exists_counterexample_twoElem_case3`:
  Section 5.1, Case 3 (`identZ.tex`, lines 3264–3286): `{d_a φ, ψ} ∈ I(2)` and
  `d_a d_{\bar a} φ = d_{\bar a} d_a φ = 0` do not imply `d_a(d_{\bar a} φ · ψ) = 0` without
  `d_a ∘ d_{\bar a} = 0`.
-/

public section

namespace Papers.arxiv_2405_16271

section Counterexamples

private lemma isDistributedIdeal_pair_of_mul_eq_zero_comm {R B : Type*} [CommRing R] [CommRing B]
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

private lemma mem_stableDerivations_ideal_span {R P : Type*} [CommRing R] [CommRing P]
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

private lemma map_eq_zero_of_mem_ideal_span {P Q : Type*} [CommRing P] [CommRing Q]
    (φ : P →+* Q) {S : Set P} (hS : ∀ g ∈ S, φ g = 0) :
    ∀ x ∈ Ideal.span S, φ x = 0 := fun x hx ↦
  Submodule.span_induction (fun g hg ↦ hS g hg) (map_zero φ)
    (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun r u _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hx

private lemma coeff_eq_zero_of_mem_ideal_span {K σ : Type*} [CommRing K] {P : (σ →₀ ℕ) → Prop}
    (hdown : ∀ m₁ m₂, P (m₁ + m₂) → P m₂) {S : Set (MvPolynomial σ K)}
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

private lemma mk_ne_zero_of_monomial_pred {K σ : Type*} [CommRing K] {P : (σ →₀ ℕ) → Prop}
    (hdown : ∀ m₁ m₂, P (m₁ + m₂) → P m₂) {S : Set (MvPolynomial σ K)}
    (hS : ∀ g ∈ S, ∀ m, P m → g.coeff m = 0)
    {f : MvPolynomial σ K} {m : σ →₀ ℕ} (hm : P m) (hcoeff : f.coeff m ≠ 0) :
    Ideal.Quotient.mk (Ideal.span S) f ≠ 0 := fun h0 ↦
  hcoeff (coeff_eq_zero_of_mem_ideal_span hdown hS f (Ideal.Quotient.eq_zero_iff_mem.mp h0) m hm)

private lemma mk_ne_zero_of_dualNumber_eval {σ : Type*} {S : Set (MvPolynomial σ ℚ)}
    {v : σ → DualNumber ℚ} {p : MvPolynomial σ ℚ}
    (hS : ∀ g ∈ S, (MvPolynomial.aeval v).toRingHom g = 0)
    (hp : (MvPolynomial.aeval v).toRingHom p = DualNumber.eps) :
    Ideal.Quotient.mk (Ideal.span S) p ≠ 0 := by
  intro h0
  have hval := map_eq_zero_of_mem_ideal_span (MvPolynomial.aeval v).toRingHom hS p
    (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  rw [hp] at hval
  have h1 : (DualNumber.eps : DualNumber ℚ).snd = (0 : DualNumber ℚ).snd :=
    congrArg TrivSqZeroExt.snd hval
  simp at h1

private lemma isClosedCompletion_singleton_univ {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (D : TauCeti.derivationLieAlgebra R B) (f : Fin 1 → B) :
    IsClosedCompletion R D f {0} :=
  isClosedCompletion_of_forall_compl_eq_zero fun j hj ↦
    absurd (by fin_cases j; simp : j ∈ ({0} : Finset (Fin 1))) (Finset.mem_compl.mp hj)

private lemma isClosedCompletion_pair_univ {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (D : TauCeti.derivationLieAlgebra R B) (f : Fin 2 → B) :
    IsClosedCompletion R D f {0, 1} :=
  isClosedCompletion_of_forall_compl_eq_zero fun j hj ↦
    absurd (by fin_cases j <;> simp : j ∈ ({0, 1} : Finset (Fin 2))) (Finset.mem_compl.mp hj)

private lemma coeff_X_pow_mul_X_pow {K σ : Type*} [CommRing K] [DecidableEq σ] (m : σ →₀ ℕ)
    (i j : σ) (a b : ℕ) :
    (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ K).coeff m =
      if Finsupp.single i a + Finsupp.single j b = m then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

private lemma coeff_X_mul_X {K σ : Type*} [CommRing K] [DecidableEq σ] (m : σ →₀ ℕ) (i j : σ) :
    (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ K).coeff m =
      if Finsupp.single i 1 + Finsupp.single j 1 = m then 1 else 0 := by
  simpa using coeff_X_pow_mul_X_pow m i j 1 1

/-- Counterexample for Section 3.1 (`identZ.tex`, lines 2205–2207): without `2`-torsion-freeness,
`VanishesPair` is not preserved under a derivation `D` satisfying `D^2 = 0`. In characteristic `2`
(`ZMod 2`), there exists a commutative algebra `A` with derivation `D` satisfying `D^2 = 0`
globally, `(φ, ψ) ∈ I(2)`, and distributed maximal power `2` on `φ`, `ψ`, `D φ`, and `D ψ`, yet
`(D φ) · (D ψ) ≠ 0`, so `¬ VanishesPair (ZMod 2) (D φ) (D ψ)`. -/
theorem exists_counterexample_vanishesPair_deriv_charTwo :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (ZMod 2) A)
      (D : TauCeti.derivationLieAlgebra (ZMod 2) A) (φ ψ : A),
      (∀ x : A, ((D : Module.End (ZMod 2) A) ^ 2) x = 0) ∧
      HasMaxDiffOrder D φ 2 ∧
      HasMaxDiffOrder D ψ 2 ∧
      (D : Module.End (ZMod 2) A) φ ≠ 0 ∧
      (D : Module.End (ZMod 2) A) ψ ≠ 0 ∧
      HasDistributedMaxPower (ZMod 2) φ 2 ∧
      HasDistributedMaxPower (ZMod 2) ψ 2 ∧
      HasDistributedMaxPower (ZMod 2) ((D : Module.End (ZMod 2) A) φ) 2 ∧
      HasDistributedMaxPower (ZMod 2) ((D : Module.End (ZMod 2) A) ψ) 2 ∧
      IsDistributedIdeal (ZMod 2) 2 {φ, ψ} ∧
      VanishesPair (ZMod 2) φ ψ ∧
      multiProd (ZMod 2) 2 ![(D : Module.End (ZMod 2) A) φ, (D : Module.End (ZMod 2) A) ψ] ≠ 0 ∧
      ¬ VanishesPair (ZMod 2) ((D : Module.End (ZMod 2) A) φ) ((D : Module.End (ZMod 2) A) ψ) := by
  let P := MvPolynomial (Fin 4) (ZMod 2)
  let x₀ : P := MvPolynomial.X 0
  let x₁ : P := MvPolynomial.X 1
  let x₂ : P := MvPolynomial.X 2
  let x₃ : P := MvPolynomial.X 3
  let gens : Set P :=
    {x₀ * x₀, x₀ * x₁, x₁ * x₁, x₂ * x₂, x₃ * x₃, x₀ * x₂, x₁ * x₃, x₀ * x₃ + x₁ * x₂}
  let I : Ideal P := Ideal.span gens
  let Da : TauCeti.derivationLieAlgebra (ZMod 2) P :=
    TauCeti.derivationEquivDerivationLieAlgebra
      (x₂ • MvPolynomial.pderiv (0 : Fin 4) + x₃ • MvPolynomial.pderiv (1 : Fin 4))
  have hDa_apply : ∀ f : P,
      (Da : Module.End (ZMod 2) P) f =
        x₂ * MvPolynomial.pderiv 0 f + x₃ * MvPolynomial.pderiv 1 f :=
    fun f ↦ by simp [Da, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  have hDa_x0 : (Da : Module.End (ZMod 2) P) x₀ = x₂ := by
    simp [hDa_apply, x₀, MvPolynomial.pderiv_X]
  have hDa_x1 : (Da : Module.End (ZMod 2) P) x₁ = x₃ := by
    simp [hDa_apply, x₁, MvPolynomial.pderiv_X]
  have hDa_x2 : (Da : Module.End (ZMod 2) P) x₂ = 0 := by
    simp [hDa_apply, x₂, MvPolynomial.pderiv_X]
  have hDa_x3 : (Da : Module.End (ZMod 2) P) x₃ = 0 := by
    simp [hDa_apply, x₃, MvPolynomial.pderiv_X]
  have htwo_P : ∀ p : P, p + p = 0 := fun p ↦ by
    have h2 : (2 : ZMod 2) = 0 := by decide
    calc
      p + p = (2 : ZMod 2) • p := (two_smul (ZMod 2) p).symm
      _ = 0 := by rw [h2, zero_smul]
  have hDa_I : Da ∈ TauCeti.stableDerivations (ZMod 2) (I.restrictScalars (ZMod 2)) := by
    refine mem_stableDerivations_ideal_span Da fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x0, mul_comm x₀ x₂, htwo_P]
      exact I.zero_mem
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x0, hDa_x1, add_comm (x₂ * x₁), mul_comm x₂ x₁]
      exact Ideal.subset_span (by simp [gens])
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, mul_comm x₁ x₃, htwo_P]
      exact I.zero_mem
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x2]
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x3]
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x0, hDa_x2, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, hDa_x3, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · rw [map_add, TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz,
        hDa_x0, hDa_x3, hDa_x1, hDa_x2, mul_zero, add_zero, mul_zero, add_zero, mul_comm x₃ x₂,
        htwo_P]
      exact I.zero_mem
  let D : TauCeti.derivationLieAlgebra (ZMod 2) (P ⧸ I) :=
    TauCeti.derivationQuotientHom (ZMod 2) I ⟨Da, hDa_I⟩
  have hD_mk : ∀ f : P, (D : Module.End (ZMod 2) (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Da : Module.End (ZMod 2) P) f) :=
    TauCeti.derivationQuotientHom_apply_mk (ZMod 2) I ⟨Da, hDa_I⟩
  have hD2 : ∀ z : P ⧸ I, ((D : Module.End (ZMod 2) (P ⧸ I)) ^ 2) z = 0 := by
    intro z; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [pow_two, mul_apply_eq_comp, hD_mk, hD_mk]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    have hstep : (Da : Module.End (ZMod 2) P) ((Da : Module.End (ZMod 2) P) f) =
        (x₂ * x₂) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        (x₃ * x₃) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f) := by
      have hcomm : MvPolynomial.pderiv (1 : Fin 4) (MvPolynomial.pderiv (0 : Fin 4) f) =
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) :=
        MvPolynomial.pderiv_comm 1 0 f
      rw [hDa_apply f, map_add, TauCeti.derivationLieAlgebra.leibniz,
        TauCeti.derivationLieAlgebra.leibniz, hDa_x2, hDa_x3, zero_mul, zero_mul, zero_add,
        zero_add, hDa_apply, hDa_apply, hcomm]
      have hcross :
          x₂ * (x₃ * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)) +
            x₃ * (x₂ * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)) = 0 := by
        rw [← mul_assoc, ← mul_assoc, mul_comm x₃ x₂, htwo_P]
      calc
        x₂ * (x₂ * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
            x₃ * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)) +
          x₃ * (x₂ * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) +
            x₃ * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f))
          = ((x₂ * x₂) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
              (x₃ * x₃) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f)) +
            (x₂ * (x₃ * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)) +
              x₃ * (x₂ * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f))) := by ring
        _ = (x₂ * x₂) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
              (x₃ * x₃) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f) := by
            rw [hcross, add_zero]
    rw [hstep]
    exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (by simp [gens])))
      (I.mul_mem_right _ (Ideal.subset_span (by simp [gens])))
  let Q : (Fin 4 →₀ ℕ) → Prop := fun m ↦ m 0 = 0 ∧ m 1 = 0 ∧ m 2 ≤ 1 ∧ m 3 ≤ 1
  have hQ_down : ∀ m₁ m₂, Q (m₁ + m₂) → Q m₂ := fun m₁ m₂ h ↦
    ⟨Nat.eq_zero_of_add_eq_zero_left h.1, Nat.eq_zero_of_add_eq_zero_left h.2.1,
      le_trans (Nat.le_add_left _ _) h.2.2.1, le_trans (Nat.le_add_left _ _) h.2.2.2⟩
  have hQ_gens : ∀ g ∈ gens, ∀ m, Q m → g.coeff m = 0 := by
    intro g hg m hm
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [coeff_X_mul_X]; split_ifs with h
      · have h0 := congrArg (· 0) h; simp [hm.1] at h0
      · rfl
    · rw [coeff_X_mul_X]; split_ifs with h
      · have h0 := congrArg (· 0) h; simp [hm.1] at h0
      · rfl
    · rw [coeff_X_mul_X]; split_ifs with h
      · have h1 := congrArg (· 1) h; simp [hm.2.1] at h1
      · rfl
    · rw [coeff_X_mul_X]; split_ifs with h
      · have h2 := congrArg (· 2) h; simp at h2; omega
      · rfl
    · rw [coeff_X_mul_X]; split_ifs with h
      · have h3 := congrArg (· 3) h; simp at h3; omega
      · rfl
    · rw [coeff_X_mul_X]; split_ifs with h
      · have h0 := congrArg (· 0) h; simp [hm.1] at h0
      · rfl
    · rw [coeff_X_mul_X]; split_ifs with h
      · have h1 := congrArg (· 1) h; simp [hm.2.1] at h1
      · rfl
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_X, coeff_X_mul_X]
      have h₁ : ¬ (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 = m) := fun h ↦ by
        have h0 := congrArg (· 0) h; simp [hm.1] at h0
      have h₂ : ¬ (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 = m) := fun h ↦ by
        have h1 := congrArg (· 1) h; simp [hm.2.1] at h1
      simp [h₁, h₂]
  let m₂₃ : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 1
  have hmk23_ne : Ideal.Quotient.mk I (x₂ * x₃) ≠ 0 :=
    mk_ne_zero_of_monomial_pred hQ_down hQ_gens (m := m₂₃)
      (by simp [Q, m₂₃]) (by rw [coeff_X_mul_X]; simp [m₂₃])
  have hmk_zero : ∀ g ∈ gens, Ideal.Quotient.mk I g = 0 := fun g hg ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
  have hD0 :
      (D : Module.End (ZMod 2) (P ⧸ I)) (Ideal.Quotient.mk I x₀) = Ideal.Quotient.mk I x₂ := by
    rw [hD_mk, hDa_x0]
  have hD1 :
      (D : Module.End (ZMod 2) (P ⧸ I)) (Ideal.Quotient.mk I x₁) = Ideal.Quotient.mk I x₃ := by
    rw [hD_mk, hDa_x1]
  have hideal : IsDistributedIdeal (ZMod 2) 2 {Ideal.Quotient.mk I x₀, Ideal.Quotient.mk I x₁} :=
    isDistributedIdeal_pair_of_mul_eq_zero_comm
      (by rw [← map_mul]; exact hmk_zero _ (by simp [gens]))
      (by rw [← map_mul]; exact hmk_zero _ (by simp [gens]))
      (by rw [← map_mul]; exact hmk_zero _ (by simp [gens]))
  have hpair : VanishesPair (ZMod 2) (Ideal.Quotient.mk I x₀) (Ideal.Quotient.mk I x₁) :=
    hideal.vanishesPair (by simp) (by simp)
  have hprod_ne :
      multiProd (ZMod 2) 2
        ![(D : Module.End (ZMod 2) (P ⧸ I)) (Ideal.Quotient.mk I x₀),
          (D : Module.End (ZMod 2) (P ⧸ I)) (Ideal.Quotient.mk I x₁)] ≠ 0 := by
    simp only [multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, hD1, ← map_mul]
    exact hmk23_ne
  refine ⟨P ⧸ I, inferInstance, inferInstance, D, Ideal.Quotient.mk I x₀, Ideal.Quotient.mk I x₁,
    hD2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hideal, hpair, hprod_ne, ?_⟩
  · rw [hasMaxDiffOrder_iff]; exact hD2 _
  · rw [hasMaxDiffOrder_iff]; exact hD2 _
  · intro h0; apply hprod_ne; simp [h0]
  · intro h0; apply hprod_ne; simp [h0]
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, hD0, sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, hD1, sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · intro hvan
    apply hprod_ne
    exact hvan.apply 2
      ![(D : Module.End (ZMod 2) (P ⧸ I)) (Ideal.Quotient.mk I x₀),
        (D : Module.End (ZMod 2) (P ⧸ I)) (Ideal.Quotient.mk I x₁)]
      0 1 (by decide) rfl rfl

/-- Counterexample for Section 4.3, Case 1, Condition 2 (`identZ.tex`, lines 2998–3037):
intra-block order-`2` distributed ideal membership for `{D^2 φ, D φ}` does not imply
`D (multiProd ℚ 1 ![D φ]) = 0` when the block multiplicity is `q = 1`, even in a commutative
`ℚ`-algebra where `D^3 = 0` globally, `HasMaxDiffOrder D φ 3`,
`HasDistributedMaxPower ℚ (D φ) 2`, and `{0}` has a closed completion. -/
theorem exists_counterexample_block_self_pair_card_one :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A)
      (D : TauCeti.derivationLieAlgebra ℚ A) (φ : A),
      (∀ x : A, ((D : Module.End ℚ A) ^ 3) x = 0) ∧
      HasMaxDiffOrder D φ 3 ∧
      (D : Module.End ℚ A) φ ≠ 0 ∧
      ((D : Module.End ℚ A) ^ 2) φ ≠ 0 ∧
      HasDistributedMaxPower ℚ ((D : Module.End ℚ A) φ) 2 ∧
      IsDistributedIdeal ℚ 2
        {((D : Module.End ℚ A) ^ 2) φ, (D : Module.End ℚ A) φ} ∧
      VanishesPair ℚ (((D : Module.End ℚ A) ^ 2) φ) ((D : Module.End ℚ A) φ) ∧
      IsClosedCompletion ℚ D ![(D : Module.End ℚ A) φ] {0} ∧
      (D : Module.End ℚ A) (multiProd ℚ 1 ![(D : Module.End ℚ A) φ]) ≠ 0 := by
  let P := MvPolynomial (Fin 3) ℚ
  let x₀ : P := MvPolynomial.X 0
  let x₁ : P := MvPolynomial.X 1
  let x₂ : P := MvPolynomial.X 2
  let gens : Set P := {x₁ * x₁, x₁ * x₂, x₂ * x₂}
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
    refine mem_stableDerivations_ideal_span Da fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, mul_comm x₂ x₁]
      exact I.add_mem (Ideal.subset_span (by simp [gens])) (Ideal.subset_span (by simp [gens]))
    · simp only [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, hDa_x2, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x2]
  let D : TauCeti.derivationLieAlgebra ℚ (P ⧸ I) :=
    TauCeti.derivationQuotientHom ℚ I ⟨Da, hDa_I⟩
  have hD_mk : ∀ f : P, (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Da : Module.End ℚ P) f) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ I ⟨Da, hDa_I⟩
  have hDa2_sub : ∀ f : P,
      (Da : Module.End ℚ P) ((Da : Module.End ℚ P) f) - x₂ * MvPolynomial.pderiv 0 f ∈ I := by
    intro f
    have hEq : (Da : Module.End ℚ P) ((Da : Module.End ℚ P) f) - x₂ * MvPolynomial.pderiv 0 f =
        (x₁ * x₁) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        (x₁ * x₂) * (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) +
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f)) +
        (x₂ * x₂) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f) := by
      rw [hDa_apply f, map_add, TauCeti.derivationLieAlgebra.leibniz,
        TauCeti.derivationLieAlgebra.leibniz, hDa_x1, hDa_x2, zero_mul, zero_add, hDa_apply,
        hDa_apply]; ring
    rw [hEq]
    refine I.add_mem (I.add_mem ?_ ?_) ?_ <;>
      exact I.mul_mem_right _ (Ideal.subset_span (by simp [gens]))
  have hD3 : ∀ z : P ⧸ I, ((D : Module.End ℚ (P ⧸ I)) ^ 3) z = 0 := by
    intro z; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hD2_f : (D : Module.End ℚ (P ⧸ I)) ((D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f)) =
        Ideal.Quotient.mk I (x₂ * MvPolynomial.pderiv 0 f) := by
      rw [hD_mk, hD_mk]; exact Ideal.Quotient.eq.mpr (hDa2_sub f)
    rw [show ((D : Module.End ℚ (P ⧸ I)) ^ 3) (Ideal.Quotient.mk I f) =
        (D : Module.End ℚ (P ⧸ I)) ((D : Module.End ℚ (P ⧸ I))
          ((D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f))) by
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, pow_one], hD2_f, hD_mk]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    have hstep : (Da : Module.End ℚ P) (x₂ * MvPolynomial.pderiv 0 f) =
        (x₁ * x₂) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        (x₂ * x₂) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) := by
      rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x2, zero_mul, zero_add, hDa_apply]; ring
    rw [hstep]
    exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (by simp [gens])))
      (I.mul_mem_right _ (Ideal.subset_span (by simp [gens])))
  have hmk1_ne : Ideal.Quotient.mk I x₁ ≠ 0 :=
    mk_ne_zero_of_dualNumber_eval (v := ![0, DualNumber.eps, 0])
      (fun g hg ↦ by rcases hg with rfl | rfl | rfl <;> simp [x₁, x₂]) (by simp [x₁])
  have hmk2_ne : Ideal.Quotient.mk I x₂ ≠ 0 :=
    mk_ne_zero_of_dualNumber_eval (v := ![0, 0, DualNumber.eps])
      (fun g hg ↦ by rcases hg with rfl | rfl | rfl <;> simp [x₁, x₂]) (by simp [x₂])
  have hD0 : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₀) = Ideal.Quotient.mk I x₁ := by
    rw [hD_mk, hDa_x0]
  have hD1 : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₁) = Ideal.Quotient.mk I x₂ := by
    rw [hD_mk, hDa_x1]
  have hD2_x0 : ((D : Module.End ℚ (P ⧸ I)) ^ 2) (Ideal.Quotient.mk I x₀) =
      Ideal.Quotient.mk I x₂ := by rw [pow_two, mul_apply_eq_comp, hD0, hD1]
  have hmul11 : Ideal.Quotient.mk I x₁ * Ideal.Quotient.mk I x₁ = 0 := by
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [gens]))
  have hmul21 : Ideal.Quotient.mk I x₂ * Ideal.Quotient.mk I x₁ = 0 := by
    rw [mul_comm, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [gens]))
  have hmul22 : Ideal.Quotient.mk I x₂ * Ideal.Quotient.mk I x₂ = 0 := by
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [gens]))
  have hideal : IsDistributedIdeal ℚ 2
      {((D : Module.End ℚ (P ⧸ I)) ^ 2) (Ideal.Quotient.mk I x₀),
        (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₀)} := by
    rw [hD2_x0, hD0]
    exact isDistributedIdeal_pair_of_mul_eq_zero_comm hmul22 hmul21 hmul11
  refine ⟨P ⧸ I, inferInstance, inferInstance, D, Ideal.Quotient.mk I x₀, hD3, ?_, ?_, ?_, ?_,
    hideal, hideal.vanishesPair (by simp) (by simp), isClosedCompletion_singleton_univ _ _, ?_⟩
  · rw [hasMaxDiffOrder_iff]; exact hD3 (Ideal.Quotient.mk I x₀)
  · rwa [hD0]
  · rwa [hD2_x0]
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, hD0, sq]; exact hmul11
  · rw [multiProd_one, Matrix.cons_val_zero, hD0, hD1]; exact hmk2_ne

/-- Counterexample for Section 4.3, Case 2, Condition 2 (`identZ.tex`, lines 3052–3102):
the order inequalities `p_1 + 1 = p(φ)` and `2 p_1 ≥ p(φ)` (here `p_1 = 1, p(φ) = 2`) do not force
`D (multiProd ℚ 2 ![D φ, φ]) = 0` without a distributed maximal-power bound `q_1 + 1 = q(p_1, φ)`,
even in a commutative `ℚ`-algebra with `D^3 = 0` globally and finite distributed maximal powers on
both `φ` and `D φ`. -/
theorem exists_counterexample_paired_block_order_ineq :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A)
      (D : TauCeti.derivationLieAlgebra ℚ A) (φ : A),
      (∀ x : A, ((D : Module.End ℚ A) ^ 3) x = 0) ∧
      HasMaxDiffOrder D φ 2 ∧
      (D : Module.End ℚ A) φ ≠ 0 ∧
      HasDistributedMaxPower ℚ φ 3 ∧
      HasDistributedMaxPower ℚ ((D : Module.End ℚ A) φ) 3 ∧
      multiProd ℚ 2 ![(D : Module.End ℚ A) φ, φ] ≠ 0 ∧
      IsClosedCompletion ℚ D ![(D : Module.End ℚ A) φ, φ] {0, 1} ∧
      (D : Module.End ℚ A) (multiProd ℚ 2 ![(D : Module.End ℚ A) φ, φ]) ≠ 0 := by
  let P := MvPolynomial (Fin 2) ℚ
  let x₀ : P := MvPolynomial.X 0
  let x₁ : P := MvPolynomial.X 1
  let gens : Set P := {x₀ ^ 3, x₀ ^ 2 * x₁, x₀ * x₁ ^ 2, x₁ ^ 3}
  let I : Ideal P := Ideal.span gens
  let Da : TauCeti.derivationLieAlgebra ℚ P :=
    TauCeti.derivationEquivDerivationLieAlgebra (x₁ • MvPolynomial.pderiv (0 : Fin 2))
  have hDa_apply : ∀ f : P, (Da : Module.End ℚ P) f = x₁ * MvPolynomial.pderiv 0 f := fun f ↦ by
    simp [Da, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  have hDa_x0 : (Da : Module.End ℚ P) x₀ = x₁ := by simp [hDa_apply, x₀, MvPolynomial.pderiv_X]
  have hDa_x1 : (Da : Module.End ℚ P) x₁ = 0 := by simp [hDa_apply, x₁, MvPolynomial.pderiv_X]
  have hDa_I : Da ∈ TauCeti.stableDerivations ℚ (I.restrictScalars ℚ) := by
    refine mem_stableDerivations_ideal_span Da fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl | rfl
    · have h : (Da : Module.End ℚ P) (x₀ ^ 3) = (3 : P) * (x₀ ^ 2 * x₁) := by
        rw [hDa_apply, MvPolynomial.pderiv_pow]; simp [x₀, x₁, MvPolynomial.pderiv_X]; ring
      rw [h]; exact I.mul_mem_left 3 (Ideal.subset_span (by simp [gens]))
    · have h : (Da : Module.End ℚ P) (x₀ ^ 2 * x₁) = (2 : P) * (x₀ * x₁ ^ 2) := by
        rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, mul_zero, add_zero, hDa_apply,
          MvPolynomial.pderiv_pow]; simp [x₀, x₁, MvPolynomial.pderiv_X]; ring
      rw [h]; exact I.mul_mem_left 2 (Ideal.subset_span (by simp [gens]))
    · have h : (Da : Module.End ℚ P) (x₀ * x₁ ^ 2) = x₁ ^ 3 := by
        rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x0, show (Da : Module.End ℚ P) (x₁ ^ 2) = 0 by
          rw [pow_two, TauCeti.derivationLieAlgebra.leibniz, hDa_x1, mul_zero, zero_mul, add_zero],
          mul_zero, add_zero]; ring
      rw [h]; exact Ideal.subset_span (by simp [gens])
    · have h : (Da : Module.End ℚ P) (x₁ ^ 3) = 0 := by
        rw [hDa_apply, MvPolynomial.pderiv_pow]; simp [x₁, MvPolynomial.pderiv_X]
      rw [h]; exact I.zero_mem
  let D : TauCeti.derivationLieAlgebra ℚ (P ⧸ I) :=
    TauCeti.derivationQuotientHom ℚ I ⟨Da, hDa_I⟩
  have hD_mk : ∀ f : P, (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Da : Module.End ℚ P) f) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ I ⟨Da, hDa_I⟩
  have hD3 : ∀ z : P ⧸ I, ((D : Module.End ℚ (P ⧸ I)) ^ 3) z = 0 := by
    intro z; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [show ((D : Module.End ℚ (P ⧸ I)) ^ 3) (Ideal.Quotient.mk I f) =
        Ideal.Quotient.mk I ((Da : Module.End ℚ P)
          ((Da : Module.End ℚ P) ((Da : Module.End ℚ P) f))) by
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, pow_one, hD_mk, hD_mk, hD_mk]]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    have hEq : (Da : Module.End ℚ P) ((Da : Module.End ℚ P) ((Da : Module.End ℚ P) f)) =
        x₁ ^ 3 * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f)) := by
      rw [hDa_apply f, TauCeti.derivationLieAlgebra.leibniz, hDa_x1, zero_mul, zero_add,
        TauCeti.derivationLieAlgebra.leibniz, hDa_x1, zero_mul, zero_add,
        hDa_apply (MvPolynomial.pderiv 0 f), TauCeti.derivationLieAlgebra.leibniz, hDa_x1,
        zero_mul, zero_add, hDa_apply]; ring
    rw [hEq]; exact I.mul_mem_right _ (Ideal.subset_span (by simp [gens]))
  have hdeg_pred : ∀ g ∈ gens, ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 ≤ 2 → g.coeff m = 0 := by
    intro g hg m hm
    rcases hg with rfl | rfl | rfl | rfl
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq; · subst heq; simp at hm
      · rfl
    · rw [show x₀ ^ 2 * x₁ = x₀ ^ 2 * x₁ ^ 1 by simp, coeff_X_pow_mul_X_pow]
      split_ifs with heq; · subst heq; simp at hm
      · rfl
    · rw [show x₀ * x₁ ^ 2 = x₀ ^ 1 * x₁ ^ 2 by simp, coeff_X_pow_mul_X_pow]
      split_ifs with heq; · subst heq; simp at hm
      · rfl
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq; · subst heq; simp at hm
      · rfl
  have hdown : ∀ m₁ m₂ : Fin 2 →₀ ℕ, (m₁ + m₂) 0 + (m₁ + m₂) 1 ≤ 2 → m₂ 0 + m₂ 1 ≤ 2 := by
    intro m₁ m₂ h; simp only [Finsupp.add_apply] at h; omega
  have hD0 : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₀) = Ideal.Quotient.mk I x₁ := by
    rw [hD_mk, hDa_x0]
  have hD1 : (D : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₁) = 0 := by
    rw [hD_mk, hDa_x1, map_zero]
  refine ⟨P ⧸ I, inferInstance, inferInstance, D, Ideal.Quotient.mk I x₀, hD3, ?_, ?_, ?_, ?_,
    ?_, isClosedCompletion_pair_univ _ _, ?_⟩
  · rw [hasMaxDiffOrder_iff, pow_two, mul_apply_eq_comp, hD0, hD1]
  · rw [hD0]
    exact mk_ne_zero_of_monomial_pred hdown hdeg_pred (m := Finsupp.single 1 1) (by simp)
      (by simp [x₁, MvPolynomial.coeff_X])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [gens]))
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, hD0, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [gens]))
  · simp only [multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hD0, ← map_mul]
    exact mk_ne_zero_of_monomial_pred hdown hdeg_pred
      (m := Finsupp.single 1 1 + Finsupp.single 0 1) (by simp)
      (by rw [coeff_X_mul_X]; simp)
  · simp only [multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hD0, TauCeti.derivationLieAlgebra.leibniz, hD1, zero_mul, zero_add, hD0, ← map_mul]
    exact mk_ne_zero_of_monomial_pred hdown hdeg_pred
      (m := Finsupp.single 1 1 + Finsupp.single 1 1) (by simp)
      (by rw [coeff_X_mul_X]; simp)

/-- Counterexample for Section 5.1, Case 3 (`identZ.tex`, lines 3264–3286): for a two-element
product `(d_{\bar a} φ, ψ)`, the hypotheses `{d_a φ, ψ} ∈ I(2)` and
`d_a (d_{\bar a} φ) = d_{\bar a} (d_a φ) = 0` do not imply `d_a (d_{\bar a} φ · ψ) = 0` without
the global operator relation `d_a ∘ d_{\bar a} = 0`, even in a commutative differential bicomplex
over `ℚ` where `d_a^2 = d_{\bar a}^2 = 0`, `d_a d_{\bar a} = d_{\bar a} d_a`, all factors have
finite distributed maximal power `2`, and the initial product is nonzero. -/
theorem exists_counterexample_twoElem_case3 :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A)
      (d : DiffDir → TauCeti.derivationLieAlgebra ℚ A) (a : DiffDir) (φ ψ : A),
      (∀ b x, (d b : Module.End ℚ A) ((d b : Module.End ℚ A) x) = 0) ∧
      SatisfiesCommRel d (fun _ _ ↦ 1) ∧
      (d a : Module.End ℚ A) φ ≠ 0 ∧
      (d a.opp : Module.End ℚ A) φ ≠ 0 ∧
      (d a : Module.End ℚ A) ψ ≠ 0 ∧
      HasDistributedMaxPower ℚ ((d a : Module.End ℚ A) φ) 2 ∧
      HasDistributedMaxPower ℚ ((d a.opp : Module.End ℚ A) φ) 2 ∧
      HasDistributedMaxPower ℚ ψ 2 ∧
      multiProd ℚ 2 ![(d a.opp : Module.End ℚ A) φ, ψ] ≠ 0 ∧
      IsDistributedIdeal ℚ 2 {(d a : Module.End ℚ A) φ, ψ} ∧
      VanishesPair ℚ ((d a : Module.End ℚ A) φ) ψ ∧
      (d a : Module.End ℚ A) ((d a.opp : Module.End ℚ A) φ) = 0 ∧
      (d a.opp : Module.End ℚ A) ((d a : Module.End ℚ A) φ) = 0 ∧
      IsClosedCompletion ℚ (d a) ![(d a.opp : Module.End ℚ A) φ, ψ] {0, 1} ∧
      IsClosedCompletion ℚ (d a.opp) ![(d a.opp : Module.End ℚ A) φ, ψ] {0, 1} ∧
      (d a : Module.End ℚ A) (multiProd ℚ 2 ![(d a.opp : Module.End ℚ A) φ, ψ]) ≠ 0 := by
  let P := MvPolynomial (Fin 5) ℚ
  let x₀ : P := MvPolynomial.X 0
  let x₁ : P := MvPolynomial.X 1
  let x₂ : P := MvPolynomial.X 2
  let x₃ : P := MvPolynomial.X 3
  let x₄ : P := MvPolynomial.X 4
  let gens : Set P := {x₁ * x₂, x₄ * x₂, x₂ * x₂, x₄ * x₄, x₃ * x₃, x₁ * x₁, x₁ * x₄}
  let I : Ideal P := Ideal.span gens
  let Da : TauCeti.derivationLieAlgebra ℚ P :=
    TauCeti.derivationEquivDerivationLieAlgebra
      (x₂ • MvPolynomial.pderiv (0 : Fin 5) + x₄ • MvPolynomial.pderiv (1 : Fin 5))
  let Db : TauCeti.derivationLieAlgebra ℚ P :=
    TauCeti.derivationEquivDerivationLieAlgebra (x₃ • MvPolynomial.pderiv (0 : Fin 5))
  have hDa_apply : ∀ f : P,
      (Da : Module.End ℚ P) f = x₂ * MvPolynomial.pderiv 0 f + x₄ * MvPolynomial.pderiv 1 f :=
    fun f ↦ by simp [Da, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  have hDb_apply : ∀ f : P, (Db : Module.End ℚ P) f = x₃ * MvPolynomial.pderiv 0 f := fun f ↦ by
    simp [Db, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  have hDa_x0 : (Da : Module.End ℚ P) x₀ = x₂ := by simp [hDa_apply, x₀, MvPolynomial.pderiv_X]
  have hDa_x1 : (Da : Module.End ℚ P) x₁ = x₄ := by simp [hDa_apply, x₁, MvPolynomial.pderiv_X]
  have hDa_x2 : (Da : Module.End ℚ P) x₂ = 0 := by simp [hDa_apply, x₂, MvPolynomial.pderiv_X]
  have hDa_x3 : (Da : Module.End ℚ P) x₃ = 0 := by simp [hDa_apply, x₃, MvPolynomial.pderiv_X]
  have hDa_x4 : (Da : Module.End ℚ P) x₄ = 0 := by simp [hDa_apply, x₄, MvPolynomial.pderiv_X]
  have hDb_x0 : (Db : Module.End ℚ P) x₀ = x₃ := by simp [hDb_apply, x₀, MvPolynomial.pderiv_X]
  have hDb_x1 : (Db : Module.End ℚ P) x₁ = 0 := by simp [hDb_apply, x₁, MvPolynomial.pderiv_X]
  have hDb_x2 : (Db : Module.End ℚ P) x₂ = 0 := by simp [hDb_apply, x₂, MvPolynomial.pderiv_X]
  have hDb_x3 : (Db : Module.End ℚ P) x₃ = 0 := by simp [hDb_apply, x₃, MvPolynomial.pderiv_X]
  have hDb_x4 : (Db : Module.End ℚ P) x₄ = 0 := by simp [hDb_apply, x₄, MvPolynomial.pderiv_X]
  have hDa_I : Da ∈ TauCeti.stableDerivations ℚ (I.restrictScalars ℚ) := by
    refine mem_stableDerivations_ideal_span Da fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, hDa_x2, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x4, hDa_x2]
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x2]
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x4]
    · simp [TauCeti.derivationLieAlgebra.leibniz, hDa_x3]
    · rw [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, mul_comm x₄ x₁]
      exact I.add_mem (Ideal.subset_span (by simp [gens])) (Ideal.subset_span (by simp [gens]))
    · simp only [TauCeti.derivationLieAlgebra.leibniz, hDa_x1, hDa_x4, mul_zero, add_zero]
      exact Ideal.subset_span (by simp [gens])
  have hDb_I : Db ∈ TauCeti.stableDerivations ℚ (I.restrictScalars ℚ) := by
    refine mem_stableDerivations_ideal_span Db fun g hg ↦ ?_
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [TauCeti.derivationLieAlgebra.leibniz, hDb_x1, hDb_x2, hDb_x3, hDb_x4]
  let da : TauCeti.derivationLieAlgebra ℚ (P ⧸ I) :=
    TauCeti.derivationQuotientHom ℚ I ⟨Da, hDa_I⟩
  let db : TauCeti.derivationLieAlgebra ℚ (P ⧸ I) :=
    TauCeti.derivationQuotientHom ℚ I ⟨Db, hDb_I⟩
  have hda_mk : ∀ f : P, (da : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Da : Module.End ℚ P) f) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ I ⟨Da, hDa_I⟩
  have hdb_mk : ∀ f : P, (db : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I ((Db : Module.End ℚ P) f) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ I ⟨Db, hDb_I⟩
  let d : DiffDir → TauCeti.derivationLieAlgebra ℚ (P ⧸ I) := fun b ↦ match b with
    | .horiz => da
    | .vert => db
  have hDa2 : ∀ f : P, (Da : Module.End ℚ P) ((Da : Module.End ℚ P) f) ∈ I := by
    intro f
    have hEq : (Da : Module.End ℚ P) ((Da : Module.End ℚ P) f) =
        (x₂ * x₂) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) +
        (x₄ * x₂) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) +
        (x₄ * x₂) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) +
        (x₄ * x₄) * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 f) := by
      rw [hDa_apply f, map_add, TauCeti.derivationLieAlgebra.leibniz,
        TauCeti.derivationLieAlgebra.leibniz, hDa_x2, hDa_x4, zero_mul, zero_add, zero_mul,
        zero_add, hDa_apply, hDa_apply]; ring
    rw [hEq]
    refine I.add_mem (I.add_mem (I.add_mem ?_ ?_) ?_) ?_ <;>
      exact I.mul_mem_right _ (Ideal.subset_span (by simp [gens]))
  have hDb2 : ∀ f : P, (Db : Module.End ℚ P) ((Db : Module.End ℚ P) f) ∈ I := by
    intro f
    have hEq : (Db : Module.End ℚ P) ((Db : Module.End ℚ P) f) =
        (x₃ * x₃) * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f) := by
      rw [hDb_apply f, TauCeti.derivationLieAlgebra.leibniz, hDb_x3, zero_mul, zero_add, hDb_apply]
      ring
    rw [hEq]; exact I.mul_mem_right _ (Ideal.subset_span (by simp [gens]))
  have hcomm_P : ∀ f : P, (Da : Module.End ℚ P) ((Db : Module.End ℚ P) f) =
      (Db : Module.End ℚ P) ((Da : Module.End ℚ P) f) := by
    intro f
    rw [hDb_apply f, hDa_apply f, map_add, TauCeti.derivationLieAlgebra.leibniz,
      TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz, hDa_x3, hDb_x2,
      hDb_x4, zero_mul, zero_add, zero_mul, zero_add, zero_add, hDa_apply, hDb_apply,
      hDb_apply, MvPolynomial.pderiv_comm 1 0 f]; ring
  let pred (m : Fin 5 →₀ ℕ) : Prop := m 1 + m 2 + m 4 ≤ 1 ∧ m 3 ≤ 1
  have hdown : ∀ m₁ m₂ : Fin 5 →₀ ℕ, pred (m₁ + m₂) → pred m₂ := by
    intro m₁ m₂ ⟨h1, h2⟩; simp only [Finsupp.add_apply] at h1 h2; exact ⟨by omega, by omega⟩
  have hpred : ∀ g ∈ gens, ∀ m, pred m → g.coeff m = 0 := by
    intro g hg m ⟨h1, h2⟩
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [coeff_X_mul_X]; split_ifs with heq; · subst heq; simp at h1 h2
        · rfl
  have hmk34_ne : Ideal.Quotient.mk I (x₃ * x₄) ≠ 0 :=
    mk_ne_zero_of_monomial_pred hdown hpred (m := Finsupp.single 3 1 + Finsupp.single 4 1)
      ⟨by simp, by simp⟩ (by rw [coeff_X_mul_X]; simp)
  have hmk31_ne : Ideal.Quotient.mk I (x₃ * x₁) ≠ 0 :=
    mk_ne_zero_of_monomial_pred hdown hpred (m := Finsupp.single 3 1 + Finsupp.single 1 1)
      ⟨by simp, by simp⟩ (by rw [coeff_X_mul_X]; simp)
  have hmk2_ne : Ideal.Quotient.mk I x₂ ≠ 0 :=
    mk_ne_zero_of_monomial_pred hdown hpred (m := Finsupp.single 2 1) ⟨by simp, by simp⟩
      (by simp [x₂, MvPolynomial.coeff_X])
  have hmk3_ne : Ideal.Quotient.mk I x₃ ≠ 0 := fun h0 ↦ hmk34_ne (by rw [map_mul, h0, zero_mul])
  have hmk4_ne : Ideal.Quotient.mk I x₄ ≠ 0 := fun h0 ↦ hmk34_ne (by rw [map_mul, h0, mul_zero])
  have hmk_zero : ∀ g ∈ gens, Ideal.Quotient.mk I g = 0 := fun g hg ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)
  have hideal : IsDistributedIdeal ℚ 2
      {(d .horiz : Module.End ℚ (P ⧸ I)) (Ideal.Quotient.mk I x₀), Ideal.Quotient.mk I x₁} := by
    dsimp only [d]; rw [hda_mk, hDa_x0]
    exact isDistributedIdeal_pair_of_mul_eq_zero_comm
      (by rw [← map_mul]; exact hmk_zero _ (by simp [gens]))
      (by rw [mul_comm, ← map_mul]; exact hmk_zero _ (by simp [gens]))
      (by rw [← map_mul]; exact hmk_zero _ (by simp [gens]))
  refine ⟨P ⧸ I, inferInstance, inferInstance, d, .horiz, Ideal.Quotient.mk I x₀,
    Ideal.Quotient.mk I x₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hideal,
    hideal.vanishesPair (by simp) (by simp), ?_, ?_, isClosedCompletion_pair_univ _ _,
    isClosedCompletion_pair_univ _ _, ?_⟩
  · intro b z; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    cases b
    · dsimp only [d]; rw [hda_mk, hda_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hDa2 f)
    · dsimp only [d]; rw [hdb_mk, hdb_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hDb2 f)
  · rw [satisfiesCommRel_iff]; intro b₁ b₂ z; rw [one_smul]
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    cases b₁ <;> cases b₂
    · rfl
    · dsimp only [d]; rw [hdb_mk, hda_mk, hda_mk, hdb_mk, hcomm_P f]
    · dsimp only [d]; rw [hda_mk, hdb_mk, hdb_mk, hda_mk, hcomm_P f]
    · rfl
  · dsimp only [d]; rw [hda_mk, hDa_x0]; exact hmk2_ne
  · simp only [DiffDir.opp_horiz, d]; rw [hdb_mk, hDb_x0]; exact hmk3_ne
  · dsimp only [d]; rw [hda_mk, hDa_x1]; exact hmk4_ne
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm]; dsimp only [d]
    rw [hda_mk, hDa_x0, sq, ← map_mul]; exact hmk_zero _ (by simp [gens])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm]; simp only [DiffDir.opp_horiz, d]
    rw [hdb_mk, hDb_x0, sq, ← map_mul]; exact hmk_zero _ (by simp [gens])
  · rw [hasDistributedMaxPower_iff_pow_eq_zero_comm, sq, ← map_mul]
    exact hmk_zero _ (by simp [gens])
  · simp only [DiffDir.opp_horiz, d, multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hdb_mk, hDb_x0, ← map_mul]; exact hmk31_ne
  · simp only [DiffDir.opp_horiz, d]; rw [hdb_mk, hDb_x0, hda_mk, hDa_x3, map_zero]
  · simp only [DiffDir.opp_horiz, d]; rw [hda_mk, hDa_x0, hdb_mk, hDb_x2, map_zero]
  · simp only [DiffDir.opp_horiz, d, multiProd_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hdb_mk, hDb_x0, TauCeti.derivationLieAlgebra.leibniz, hda_mk, hDa_x3, map_zero, zero_mul,
      zero_add, hda_mk, hDa_x1, ← map_mul]
    exact hmk34_ne

end Counterexamples

end Papers.arxiv_2405_16271
