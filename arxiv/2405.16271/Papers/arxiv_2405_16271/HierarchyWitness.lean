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

public import Papers.arxiv_2405_16271.Hierarchy
public import Papers.arxiv_2405_16271.Witnesses

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Lie.Derivation.Quotient

/-!
# Non-Vacuity Witness for Theorem 1 and Its Closed-Product Corollary

This module constructs a concrete noncommutative, infinite-dimensional `ℚ`-algebra
`M₂(ℚ[u, v, x, y, s, t] / (u v, x v + u y, x y, x²))` equipped with the derivation
`D = x ∂_u + y ∂_v + s ∂_s - t ∂_t` to establish joint intended-domain satisfiability of
Theorem 1 (`hierarchy_identity_of_closedCompletion`, `hierarchy_identity_of_vanishesOnSlots`) and
its Corollary (`isClosedProd_of_deriv_eq_hierarchy`) from Levin and Zuevsky, *The hierarchies of
identities and closed products for multiple complexes* (`arXiv:2405.16271`, Section 2,
`\eqref{papa}`, `\eqref{hier}`).

The witness simultaneously exhibits:
* noncommutativity (`∃ M N, M * N ≠ N * M`) and infinite dimension over `ℚ`,
* a genuine `\eqref{papa}` closed completion on `S = {0, 1}` whose completion slots `Sᶜ = {2, 3}`
  are *not* individually annihilated by `D` (`D (f 2) ≠ 0`, `D (f 3) ≠ 0`),
* nontrivial finite `WithTop ℕ` maximal differential orders (`HasMaxDiffOrder`) and distributed
  maximal powers (`HasDistributedMaxPower`) alongside `⊤` for non-nilpotent elements,
* a **nonzero** surviving admissible summand in the `\eqref{hier}` hierarchy identity, and
* a **nonzero** closed element `Γ ≠ 0` certified via `isClosedProd_of_deriv_eq_hierarchy`.

## Main declarations

* `Papers.arxiv_2405_16271.hierarchy_and_corollary_nontrivial_witness`:
  joint intended-domain inhabitation of Theorem 1 and its closed-product Corollary.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators
open TauCeti (derivationLieAlgebra derivationEquivDerivationLieAlgebra)

section HierarchyWitness

private abbrev BasePoly6 : Type := MvPolynomial (Fin 6) ℚ

private noncomputable def witnessGens : Set BasePoly6 :=
  { MvPolynomial.X 0 * MvPolynomial.X 1,
    MvPolynomial.X 2 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 3,
    MvPolynomial.X 2 * MvPolynomial.X 3,
    MvPolynomial.X 2 * MvPolynomial.X 2 }

private noncomputable def witnessIdeal : Ideal BasePoly6 := Ideal.span witnessGens

private noncomputable def witnessRawDeriv : derivationLieAlgebra ℚ BasePoly6 :=
  derivationEquivDerivationLieAlgebra
    ((MvPolynomial.X 2 : BasePoly6) • MvPolynomial.pderiv (0 : Fin 6) +
      (MvPolynomial.X 3 : BasePoly6) • MvPolynomial.pderiv (1 : Fin 6) +
      (MvPolynomial.X 4 : BasePoly6) • MvPolynomial.pderiv (4 : Fin 6) -
      (MvPolynomial.X 5 : BasePoly6) • MvPolynomial.pderiv (5 : Fin 6))

private lemma witnessRawDeriv_apply (p : BasePoly6) :
    (witnessRawDeriv : Module.End ℚ BasePoly6) p =
      MvPolynomial.X 2 * MvPolynomial.pderiv 0 p +
      MvPolynomial.X 3 * MvPolynomial.pderiv 1 p +
      MvPolynomial.X 4 * MvPolynomial.pderiv 4 p -
      MvPolynomial.X 5 * MvPolynomial.pderiv 5 p := by
  simp [witnessRawDeriv, TauCeti.derivationEquivDerivationLieAlgebra_apply]

private lemma witnessRawDeriv_X0 :
    (witnessRawDeriv : Module.End ℚ BasePoly6) (MvPolynomial.X 0) = MvPolynomial.X 2 := by
  simp [witnessRawDeriv_apply, MvPolynomial.pderiv_X]

private lemma witnessRawDeriv_X1 :
    (witnessRawDeriv : Module.End ℚ BasePoly6) (MvPolynomial.X 1) = MvPolynomial.X 3 := by
  simp [witnessRawDeriv_apply, MvPolynomial.pderiv_X]

private lemma witnessRawDeriv_X2 :
    (witnessRawDeriv : Module.End ℚ BasePoly6) (MvPolynomial.X 2) = 0 := by
  simp [witnessRawDeriv_apply, MvPolynomial.pderiv_X]

private lemma witnessRawDeriv_X3 :
    (witnessRawDeriv : Module.End ℚ BasePoly6) (MvPolynomial.X 3) = 0 := by
  simp [witnessRawDeriv_apply, MvPolynomial.pderiv_X]

private lemma witnessRawDeriv_X4 :
    (witnessRawDeriv : Module.End ℚ BasePoly6) (MvPolynomial.X 4) = MvPolynomial.X 4 := by
  simp [witnessRawDeriv_apply, MvPolynomial.pderiv_X]

private lemma witnessRawDeriv_X5 :
    (witnessRawDeriv : Module.End ℚ BasePoly6) (MvPolynomial.X 5) = -MvPolynomial.X 5 := by
  simp [witnessRawDeriv_apply, MvPolynomial.pderiv_X]

private lemma witnessRawDeriv_stable :
    witnessRawDeriv ∈ TauCeti.stableDerivations ℚ (witnessIdeal.restrictScalars ℚ) := by
  rw [TauCeti.mem_stableDerivations]
  intro p hp
  have hp' : p ∈ witnessIdeal := hp
  change (witnessRawDeriv : Module.End ℚ BasePoly6) p ∈ witnessIdeal
  refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact witnessIdeal.add_mem hu hv)
    (fun r u hu hDu ↦ by
      rw [smul_eq_mul, TauCeti.derivationLieAlgebra.leibniz]
      exact witnessIdeal.add_mem (witnessIdeal.mul_mem_left _ hu)
        (witnessIdeal.mul_mem_left _ hDu)) hp'
  rcases hg with rfl | rfl | rfl | rfl
  · rw [TauCeti.derivationLieAlgebra.leibniz, witnessRawDeriv_X0, witnessRawDeriv_X1]
    exact Ideal.subset_span (by simp [witnessGens])
  · rw [map_add, TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz,
      witnessRawDeriv_X0, witnessRawDeriv_X1, witnessRawDeriv_X2, witnessRawDeriv_X3,
      zero_mul, zero_add, mul_zero, add_zero]
    exact witnessIdeal.add_mem (Ideal.subset_span (by simp [witnessGens]))
      (Ideal.subset_span (by simp [witnessGens]))
  · rw [TauCeti.derivationLieAlgebra.leibniz, witnessRawDeriv_X2, witnessRawDeriv_X3,
      zero_mul, mul_zero, add_zero]
    exact witnessIdeal.zero_mem
  · rw [TauCeti.derivationLieAlgebra.leibniz, witnessRawDeriv_X2, zero_mul, mul_zero, add_zero]
    exact witnessIdeal.zero_mem

private lemma coeff_X_mul_X_6 (m : Fin 6 →₀ ℕ) (i j : Fin 6) :
    (MvPolynomial.X i * MvPolynomial.X j : BasePoly6).coeff m =
      if Finsupp.single i 1 + Finsupp.single j 1 = m then 1 else 0 := by
  rw [show (MvPolynomial.X i : BasePoly6) = MvPolynomial.X i ^ 1 by simp,
    show (MvPolynomial.X j : BasePoly6) = MvPolynomial.X j ^ 1 by simp,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

private lemma witnessIdeal_mem_sub_coeff_eq_zero :
    let m₁ : Fin 6 →₀ ℕ :=
      Finsupp.single 2 1 + Finsupp.single 1 1 + Finsupp.single 4 1 + Finsupp.single 5 1
    let m₂ : Fin 6 →₀ ℕ :=
      Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1
    ∀ f ∈ witnessIdeal, f.coeff m₁ - f.coeff m₂ = 0 := by
  intro m₁ m₂ f hf
  let lowDeg (m : Fin 6 →₀ ℕ) : ℕ := m 0 + m 1 + m 2 + m 3
  have hXmul_eq : ∀ (d : Fin 6 →₀ ℕ) (i j : Fin 6),
      (MvPolynomial.X i * MvPolynomial.X j : BasePoly6).coeff d ≠ 0 →
        d = Finsupp.single i 1 + Finsupp.single j 1 := fun d i j hne ↦ by
    rw [coeff_X_mul_X_6] at hne
    by_contra h
    have hne' : Finsupp.single i 1 + Finsupp.single j 1 ≠ d := Ne.symm h
    simp [hne'] at hne
  have hgen_support : ∀ g ∈ witnessGens, ∀ d, g.coeff d ≠ 0 →
      lowDeg d = 2 ∧ d 4 = 0 ∧ d 5 = 0 := by
    intro g hg d hd
    rcases hg with rfl | rfl | rfl | rfl
    · have h := hXmul_eq d 0 1 hd; subst h; simp [lowDeg]
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
      by_cases h1 : (MvPolynomial.X 2 * MvPolynomial.X 1 : BasePoly6).coeff d ≠ 0
      · have h := hXmul_eq d 2 1 h1; subst h; simp [lowDeg]
      · push Not at h1
        have h2 : (MvPolynomial.X 0 * MvPolynomial.X 3 : BasePoly6).coeff d ≠ 0 := fun h2 ↦
          hd (by rw [h1, h2, add_zero])
        have h := hXmul_eq d 0 3 h2; subst h; simp [lowDeg]
    · have h := hXmul_eq d 2 3 hd; subst h; simp [lowDeg]
    · have h := hXmul_eq d 2 2 hd; subst h; simp [lowDeg]
  have hpair_ne : ∀ (a b c d : Fin 6),
      (a = c ∧ b = d ∨ a = d ∧ b = c → False) →
        Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single c 1 + Finsupp.single d 1 := by
    intro a b c d h hEq
    have hc := congrArg (fun u : Fin 6 →₀ ℕ ↦ u c) hEq
    have hd := congrArg (fun u : Fin 6 →₀ ℕ ↦ u d) hEq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hc hd
    by_cases hca : a = c
    · subst hca
      have hdb : b ≠ d := fun hbd ↦ h (Or.inl ⟨rfl, hbd⟩)
      by_cases hda : a = d <;> simp [hdb, hda] at hd
    · by_cases hcb : b = c
      · subst hcb
        have hda : a ≠ d := fun had ↦ h (Or.inr ⟨had, rfl⟩)
        by_cases hdb : b = d <;> simp [hda, hdb] at hd
      · simp [hca, hcb] at hc; split_ifs at hc
  have hgen_diff : ∀ g ∈ witnessGens,
      g.coeff (Finsupp.single 2 1 + Finsupp.single 1 1) -
        g.coeff (Finsupp.single 0 1 + Finsupp.single 3 1) = 0 := by
    intro g hg
    rcases hg with rfl | rfl | rfl | rfl
    · rw [coeff_X_mul_X_6, coeff_X_mul_X_6]
      simp [hpair_ne 0 1 2 1 (by decide), hpair_ne 0 1 0 3 (by decide)]
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
        coeff_X_mul_X_6, coeff_X_mul_X_6, coeff_X_mul_X_6, coeff_X_mul_X_6]
      simp [hpair_ne 0 3 2 1 (by decide), hpair_ne 2 1 0 3 (by decide)]
    · rw [coeff_X_mul_X_6, coeff_X_mul_X_6]
      simp [hpair_ne 2 3 2 1 (by decide), hpair_ne 2 3 0 3 (by decide)]
    · rw [coeff_X_mul_X_6, coeff_X_mul_X_6]
      simp [hpair_ne 2 2 2 1 (by decide), hpair_ne 2 2 0 3 (by decide)]
  let ms : Fin 6 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 5 1
  have hmul_coeff : ∀ (p g : BasePoly6) (n : Fin 6 →₀ ℕ),
      g ∈ witnessGens → lowDeg n = 2 → n 4 = 0 → n 5 = 0 →
      (p * g).coeff (n + ms) = p.coeff ms * g.coeff n := by
    intro p g n hg hn hn4 hn5
    rw [MvPolynomial.coeff_mul]
    have hmem : (ms, n) ∈ Finset.antidiagonal (n + ms) := by
      rw [Finset.mem_antidiagonal, add_comm]
    rw [Finset.sum_eq_single (ms, n)]
    · intro ab hab hne
      by_cases hgd : g.coeff ab.2 = 0
      · rw [hgd, mul_zero]
      · exfalso
        have hsum : ab.1 + ab.2 = n + ms := Finset.mem_antidiagonal.mp hab
        obtain ⟨hd2, hd4, hd5⟩ := hgen_support g hg ab.2 hgd
        have hsum_low : lowDeg ab.1 + lowDeg ab.2 = 2 := by
          have h0 := congrArg (fun u : Fin 6 →₀ ℕ ↦ u 0) hsum
          have h1 := congrArg (fun u : Fin 6 →₀ ℕ ↦ u 1) hsum
          have h2 := congrArg (fun u : Fin 6 →₀ ℕ ↦ u 2) hsum
          have h3 := congrArg (fun u : Fin 6 →₀ ℕ ↦ u 3) hsum
          simp [ms] at h0 h1 h2 h3
          dsimp only [lowDeg] at hn ⊢; omega
        have hlow1 : lowDeg ab.1 = 0 := by omega
        have hab1_eq : ab.1 = ms := by
          ext k
          have hk := congrArg (fun u : Fin 6 →₀ ℕ ↦ u k) hsum
          fin_cases k
          · dsimp only [lowDeg] at hlow1; simp [ms]; omega
          · dsimp only [lowDeg] at hlow1; simp [ms]; omega
          · dsimp only [lowDeg] at hlow1; simp [ms]; omega
          · dsimp only [lowDeg] at hlow1; simp [ms]; omega
          · simpa [ms, hd4, hn4] using hk
          · simpa [ms, hd5, hn5] using hk
        have hab2_eq : ab.2 = n := by
          rw [hab1_eq, add_comm] at hsum; exact add_right_cancel hsum
        exact hne (Prod.ext hab1_eq hab2_eq)
    · intro hnot; exact absurd hmem hnot
  have hf' : f ∈ Submodule.span BasePoly6 witnessGens := hf
  rw [Submodule.mem_span_set] at hf'
  obtain ⟨c, hsupp, rfl⟩ := hf'
  rw [Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  have hm1_eq : m₁ = (Finsupp.single 2 1 + Finsupp.single 1 1) + ms := by
    simp only [m₁, ms, add_assoc]
  have hm2_eq : m₂ = (Finsupp.single 0 1 + Finsupp.single 3 1) + ms := by
    simp only [m₂, ms, add_assoc]
  have hg' : g ∈ witnessGens := hsupp hg
  rw [smul_eq_mul, hm1_eq, hm2_eq,
    hmul_coeff (c g) g _ hg' (by simp [lowDeg]) (by simp) (by simp),
    hmul_coeff (c g) g _ hg' (by simp [lowDeg]) (by simp) (by simp),
    ← mul_sub, hgen_diff g hg', mul_zero]

private lemma witnessIdeal_eval_st (f : BasePoly6) (hf : f ∈ witnessIdeal) :
    MvPolynomial.aeval
      (![0, 0, 0, 0, MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1] : Fin 6 → MvPolynomial (Fin 2) ℚ)
      f = 0 := by
  let ev : BasePoly6 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![0, 0, 0, 0, MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1]
  change ev f = 0
  refine Submodule.span_induction (fun g hg ↦ ?_) (map_zero ev)
    (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun r u _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hf
  rcases hg with rfl | rfl | rfl | rfl <;> simp [ev]

private lemma mvPolynomial2_not_finite : ¬ Module.Finite ℚ (MvPolynomial (Fin 2) ℚ) := by
  intro _
  have hli : LinearIndependent ℚ
      (fun n : ℕ ↦ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ n) := by
    classical
    rw [linearIndependent_iff']
    intro s g hsum n hn
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 n)) hsum
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single n] at hcoeff
    · simpa [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial] using hcoeff
    · intro m _ hmn
      have hne : Finsupp.single (0 : Fin 2) m ≠ Finsupp.single 0 n :=
        (Finsupp.single_injective 0).ne hmn
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd hn hnot
  have := hli.finite
  exact not_finite ℕ

/-- Joint intended-domain non-vacuity witness for Theorem 1 (`\label{buldo}`, `\eqref{hier}`:
`hierarchy_identity_of_closedCompletion`, `hierarchy_identity_of_vanishesOnSlots`) and its
closed-product Corollary (`isClosedProd_of_deriv_eq_hierarchy`) on the noncommutative,
infinite-dimensional `ℚ`-algebra `M₂(ℚ[u, v, x, y, s, t] / (u v, x v + u y, x y, x²))`:
1. The algebra is noncommutative and infinite-dimensional over `ℚ`.
2. The active-slot set `S = {0, 1}` has a genuine `\eqref{papa}` closed completion whose
   completion slots `Sᶜ = {2, 3}` are *not* individually annihilated by `d .horiz`.
3. `maxOrd : DiffDir → A → WithTop ℕ` and `maxPow : A → WithTop ℕ` take finite values on
   nontrivial elements (and `⊤` elsewhere) and satisfy the Theorem 1 hypotheses.
4. Both `hierarchy_identity_of_closedCompletion` and `hierarchy_identity_of_vanishesOnSlots`
   produce a vanishing sum over admissible assignments containing a **nonzero** surviving
   admissible summand.
5. `isClosedProd_of_deriv_eq_hierarchy` certifies `IsClosedProd (d .horiz) Γ` for a **nonzero**
   element `Γ ≠ 0`. -/
theorem hierarchy_and_corollary_nontrivial_witness :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A)
      (d : DiffDir → derivationLieAlgebra ℚ A)
      (maxOrd : DiffDir → A → WithTop ℕ) (maxPow : A → WithTop ℕ)
      (f : Fin 4 → A) (S : Finset (Fin 4)) (dirs : List DiffDir)
      (F : Finset (Fin dirs.length → S)) (π₀ : Fin dirs.length → S) (Γ : A),
      (∃ M N : A, M * N ≠ N * M) ∧
      ¬ Module.Finite ℚ A ∧
      (∀ (a : DiffDir) (y : A) (p : ℕ), maxOrd a y = p → HasMaxDiffOrder (d a) y p) ∧
      (∀ (y : A) (q : ℕ), maxPow y = q → HasDistributedMaxPower ℚ y q) ∧
      (∀ (a : DiffDir) (g : Fin 4 → A),
        (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion ℚ (d a) g S) ∧
      (∃ j ∈ Sᶜ, (d .horiz : Module.End ℚ A) (f j) ≠ 0) ∧
      (∀ g : Fin 4 → A, (∀ i ∈ S, g i = f i) → multiProd ℚ 4 g = 0) ∧
      multiProd ℚ 4 f = 0 ∧
      (∀ π, IsAdmissibleAssignment d maxOrd maxPow S f dirs π → π ∈ F) ∧
      IsAdmissibleAssignment d maxOrd maxPow S f dirs π₀ ∧
      multiProd ℚ 4 (applyWordTuple d (slotWords dirs π₀) f) ≠ 0 ∧
      ∑ π ∈ F, multiProd ℚ 4 (applyWordTuple d (slotWords dirs π) f) = 0 ∧
      Γ ≠ 0 ∧
      IsClosedProd (d .horiz) Γ := by
  classical
  let dQ : derivationLieAlgebra ℚ (BasePoly6 ⧸ witnessIdeal) :=
    TauCeti.derivationQuotientHom ℚ witnessIdeal ⟨witnessRawDeriv, witnessRawDeriv_stable⟩
  have hdQ_mk : ∀ p : BasePoly6,
      (dQ : Module.End ℚ (BasePoly6 ⧸ witnessIdeal)) (Ideal.Quotient.mk witnessIdeal p) =
        Ideal.Quotient.mk witnessIdeal ((witnessRawDeriv : Module.End ℚ BasePoly6) p) :=
    TauCeti.derivationQuotientHom_apply_mk ℚ witnessIdeal ⟨witnessRawDeriv, witnessRawDeriv_stable⟩
  let D : derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal)) :=
    mapMatrixDeriv (Fin 2) dQ
  let d : DiffDir → derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal)) :=
    fun _ ↦ D
  let sc : (BasePoly6 ⧸ witnessIdeal) →+* Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) :=
    Matrix.scalar (Fin 2)
  have hsc_apply : ∀ (q : BasePoly6 ⧸ witnessIdeal) (i j : Fin 2),
      sc q i j = if i = j then q else 0 := fun q i j ↦ by
    simp [sc, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hD_sc : ∀ q : BasePoly6 ⧸ witnessIdeal,
      (D : Module.End ℚ (Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal))) (sc q) =
        sc ((dQ : Module.End ℚ (BasePoly6 ⧸ witnessIdeal)) q) := by
    intro q; ext i j
    rw [mapMatrixDeriv_apply, hsc_apply, hsc_apply]
    split_ifs <;> simp
  let mkQ : BasePoly6 →+* BasePoly6 ⧸ witnessIdeal := Ideal.Quotient.mk witnessIdeal
  let u : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := sc (mkQ (MvPolynomial.X 0))
  let v : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := sc (mkQ (MvPolynomial.X 1))
  let x : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := sc (mkQ (MvPolynomial.X 2))
  let y : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := sc (mkQ (MvPolynomial.X 3))
  let s : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := sc (mkQ (MvPolynomial.X 4))
  let t : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := sc (mkQ (MvPolynomial.X 5))
  have hDu : (D : Module.End ℚ _) u = x := by rw [hD_sc, hdQ_mk, witnessRawDeriv_X0]
  have hDv : (D : Module.End ℚ _) v = y := by rw [hD_sc, hdQ_mk, witnessRawDeriv_X1]
  have hDx : (D : Module.End ℚ _) x = 0 := by
    change (D : Module.End ℚ _) (sc (mkQ (MvPolynomial.X 2))) = 0
    rw [hD_sc, hdQ_mk, witnessRawDeriv_X2, map_zero, map_zero]
  have hDy : (D : Module.End ℚ _) y = 0 := by
    change (D : Module.End ℚ _) (sc (mkQ (MvPolynomial.X 3))) = 0
    rw [hD_sc, hdQ_mk, witnessRawDeriv_X3, map_zero, map_zero]
  have hDs : (D : Module.End ℚ _) s = s := by rw [hD_sc, hdQ_mk, witnessRawDeriv_X4]
  have hDt : (D : Module.End ℚ _) t = -t := by
    change (D : Module.End ℚ _) (sc (mkQ (MvPolynomial.X 5))) = -sc (mkQ (MvPolynomial.X 5))
    rw [hD_sc, hdQ_mk, witnessRawDeriv_X5, map_neg, map_neg]
  have hsc_comm : ∀ (q : BasePoly6 ⧸ witnessIdeal)
      (M : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal)), sc q * M = M * sc q := fun q M ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, hsc_apply, mul_comm]
  have huv : u * v = 0 := by
    change sc (mkQ (MvPolynomial.X 0)) * sc (mkQ (MvPolynomial.X 1)) = 0
    rw [← map_mul, ← map_mul]
    have h0 : mkQ (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [witnessGens]))
    rw [h0, map_zero]
  have hxx : x * x = 0 := by
    change sc (mkQ (MvPolynomial.X 2)) * sc (mkQ (MvPolynomial.X 2)) = 0
    rw [← map_mul, ← map_mul]
    have h0 : mkQ (MvPolynomial.X 2 * MvPolynomial.X 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [witnessGens]))
    rw [h0, map_zero]
  let evST : BasePoly6 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![0, 0, 0, 0, MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1]
  let liftST : (BasePoly6 ⧸ witnessIdeal) →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    Ideal.Quotient.liftₐ witnessIdeal evST witnessIdeal_eval_st
  have hliftST_mk : ∀ p : BasePoly6, liftST (mkQ p) = evST p := fun _ ↦ rfl
  have h1Q_ne : (1 : BasePoly6 ⧸ witnessIdeal) ≠ 0 := by
    intro h0; have h := congrArg liftST h0; simp [liftST] at h
  have hNoncomm : ∃ M N : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal),
      M * N ≠ N * M := by
    refine ⟨Matrix.single 0 1 (1 : BasePoly6 ⧸ witnessIdeal),
      Matrix.single 1 0 (1 : BasePoly6 ⧸ witnessIdeal), fun hEq ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) ↦ M 0 0) hEq
    exact h1Q_ne (by simpa [Matrix.mul_apply, Matrix.single] using h00)
  have hInfDim : ¬ Module.Finite ℚ (Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal)) := by
    intro _
    let proj : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
      { toFun := fun M ↦ liftST (M 0 0)
        map_add' := fun M N ↦ by simp [Matrix.add_apply]
        map_smul' := fun r M ↦ by simp [Matrix.smul_apply] }
    have hsurj : Function.Surjective proj := fun p ↦ by
      let p' : BasePoly6 := MvPolynomial.rename ![4, 5] p
      refine ⟨sc (mkQ p'), ?_⟩
      change liftST (sc (mkQ p') 0 0) = p
      rw [hsc_apply]
      simp only [↓reduceIte, hliftST_mk]
      have hcomp : evST.comp (MvPolynomial.rename (R := ℚ) (![4, 5] : Fin 2 → Fin 6)) =
          AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
        ext k; fin_cases k <;> simp [evST]
      exact AlgHom.congr_fun hcomp p
    exact mvPolynomial2_not_finite (Module.Finite.of_surjective proj hsurj)
  let f : Fin 4 → Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := ![u, v, s, t]
  let S : Finset (Fin 4) := {0, 1}
  let dirs : List DiffDir := [.horiz]
  let F : Finset (Fin dirs.length → S) := Finset.univ
  let π₀ : Fin dirs.length → S := fun _ ↦ ⟨0, by simp [S]⟩
  let maxOrd : DiffDir → Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) → WithTop ℕ :=
    fun _ z ↦ if z = u ∨ z = v then (2 : ℕ) else if z = x ∨ z = y then (1 : ℕ) else ⊤
  let maxPow : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) → WithTop ℕ :=
    fun z ↦ if z = x then (2 : ℕ) else ⊤
  have hord : ∀ (a : DiffDir) (z : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal)) (p : ℕ),
      maxOrd a z = p → HasMaxDiffOrder (d a) z p := by
    intro a z p hp
    dsimp only [maxOrd] at hp
    split_ifs at hp with h1 h2
    · have hp2 : p = 2 := WithTop.coe_inj.mp hp.symm
      subst hp2
      rw [hasMaxDiffOrder_iff, pow_two, mul_apply_eq_comp]
      rcases h1 with rfl | rfl
      · simp [d, hDu, hDx]
      · simp [d, hDv, hDy]
    · have hp1 : p = 1 := WithTop.coe_inj.mp hp.symm
      subst hp1
      rw [hasMaxDiffOrder_iff, pow_one]
      rcases h2 with rfl | rfl
      · exact hDx
      · exact hDy
    · simp at hp
  have hpow : ∀ (z : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal)) (q : ℕ),
      maxPow z = q → HasDistributedMaxPower ℚ z q := by
    intro z q hq
    dsimp only [maxPow] at hq
    split_ifs at hq with hzx
    · have hq2 : q = 2 := WithTop.coe_inj.mp hq.symm
      subst hq2; subst hzx
      exact hasDistributedMaxPower_of_central_pow_eq_zero (fun M ↦ hsc_comm _ M)
        (by rw [pow_two]; exact hxx)
    · simp at hq
  have hcompl : ∀ (a : DiffDir)
      (g : Fin 4 → Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal)),
      (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion ℚ (d a) g S := by
    intro a g hg
    rw [isClosedCompletion_iff]
    have hSc : Sᶜ = ({2, 3} : Finset (Fin 4)) := by decide
    rw [hSc, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    have hg2 : g 2 = s := hg 2 (by simp [S])
    have hg3 : g 3 = t := hg 3 (by simp [S])
    have ht1 : multiProd ℚ 4 (Function.update g 2 ((d a : Module.End ℚ _) (g 2))) =
        g 0 * g 1 * s * t := by
      simp [multiProd_apply, List.ofFn_succ, hg2, hg3, d, hDs, mul_assoc]
    have ht2 : multiProd ℚ 4 (Function.update g 3 ((d a : Module.End ℚ _) (g 3))) =
        -(g 0 * g 1 * s * t) := by
      simp [multiProd_apply, List.ofFn_succ, hg2, hg3, d, hDt, mul_assoc]
    rw [ht1, ht2, add_neg_cancel]
  have hcompl_ne : ∃ j ∈ Sᶜ, (d .horiz : Module.End ℚ _) (f j) ≠ 0 := by
    refine ⟨2, by simp [S], ?_⟩
    change (D : Module.End ℚ _) s ≠ 0
    rw [hDs]
    intro hs0
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) ↦
      liftST (M 0 0)) hs0
    dsimp only [s] at h
    rw [hsc_apply] at h
    simp [hliftST_mk, evST] at h
  have hvan : ∀ g : Fin 4 → Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal),
      (∀ i ∈ S, g i = f i) → multiProd ℚ 4 g = 0 := by
    intro g hg
    have hg0 : g 0 = u := hg 0 (by simp [S])
    have hg1 : g 1 = v := hg 1 (by simp [S])
    simp [multiProd_apply, List.ofFn_succ, hg0, hg1, ← mul_assoc, huv]
  have hf0 : multiProd ℚ 4 f = 0 := hvan f fun _ _ ↦ rfl
  have hF : ∀ π, IsAdmissibleAssignment d maxOrd maxPow S f dirs π → π ∈ F := fun _ _ ↦
    Finset.mem_univ _
  have hsw0 : slotWords dirs π₀ 0 = [(.horiz, 1)] := by
    dsimp only [dirs]
    rw [slotWords_cons, slotWords_nil]
    simp [π₀]
  have hsw1 : slotWords dirs π₀ 1 = [] := by
    dsimp only [dirs]
    rw [slotWords_cons, slotWords_nil]
    simp [π₀]
  have hsw2 : slotWords dirs π₀ 2 = [] := slotWords_eq_nil_of_notMem dirs π₀ (by simp [S])
  have hsw3 : slotWords dirs π₀ 3 = [] := slotWords_eq_nil_of_notMem dirs π₀ (by simp [S])
  have hπ₀_adm : IsAdmissibleAssignment d maxOrd maxPow S f dirs π₀ := by
    rw [isAdmissibleAssignment_iff]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h01 : i = 0 ∨ i = 1 := by simpa [S] using hi
      rcases h01 with rfl | rfl
      · rw [hsw0, isAdmissibleWord_cons]
        refine ⟨isAdmissibleWord_nil d maxOrd (f 0), ?_⟩
        simp only [evalDiffWord_nil, LinearMap.id_apply, f, Matrix.cons_val_zero]
        dsimp only [maxOrd]
        simp only [true_or, ↓reduceIte]
        exact WithTop.coe_lt_coe.mpr (by decide)
      · rw [hsw1]; exact isAdmissibleWord_nil d maxOrd (f 1)
    · rw [isSubMaxPower_iff]
      intro z T hTS _ hTz
      dsimp only [maxPow]
      split_ifs with hzx
      · subst hzx
        have hTsub : T ⊆ ({0} : Finset (Fin 4)) := by
          intro i hiT
          have hiS : i ∈ S := hTS hiT
          have h01 : i = 0 ∨ i = 1 := by simpa [S] using hiS
          rcases h01 with rfl | rfl
          · simp
          · exfalso
            have hvx : v = x := by
              have h1 := hTz 1 hiT
              simpa [applyWordTuple_apply, hsw1, f] using h1
            have h00 : mkQ (MvPolynomial.X 1) = mkQ (MvPolynomial.X 2) := by
              have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) ↦
                M 0 0) hvx
              simpa [v, x, hsc_apply] using h
            have hmem : (MvPolynomial.X 1 - MvPolynomial.X 2 : BasePoly6) ∈ witnessIdeal :=
              Ideal.Quotient.eq.mp h00
            let ev1 : BasePoly6 →ₐ[ℚ] ℚ := MvPolynomial.aeval ![0, 1, 0, 0, 0, 0]
            have hev1 : ∀ p ∈ witnessIdeal, ev1 p = 0 := fun p hp ↦ by
              refine Submodule.span_induction (fun g hg ↦ ?_) (map_zero ev1)
                (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
                (fun r a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
              rcases hg with rfl | rfl | rfl | rfl <;> simp [ev1]
            have hval := hev1 _ hmem
            simp [ev1] at hval
        have hle : T.card ≤ 1 := by simpa using Finset.card_le_card hTsub
        exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hle)
      · exact WithTop.coe_lt_top T.card
  have hπ₀_ne : multiProd ℚ 4 (applyWordTuple d (slotWords dirs π₀) f) ≠ 0 := by
    have heq : multiProd ℚ 4 (applyWordTuple d (slotWords dirs π₀) f) = x * v * s * t := by
      simp [multiProd_apply, List.ofFn_succ, applyWordTuple_apply, hsw0, hsw1, hsw2, hsw3, f, d,
        hDu, mul_assoc]
    rw [heq]
    intro h0
    have h00 : mkQ (MvPolynomial.X 2 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5) =
        0 := by
      have h :
          sc (mkQ (MvPolynomial.X 2 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5)) =
            0 := by
        simpa [x, v, s, t, map_mul] using h0
      have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) ↦ M 0 0) h
      simpa [hsc_apply] using h'
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h00
    have hsub := witnessIdeal_mem_sub_coeff_eq_zero _ hmem
    have hX : ∀ k : Fin 6,
        (MvPolynomial.X k : BasePoly6) = MvPolynomial.monomial (Finsupp.single k 1) 1 := fun k ↦ by
      rw [← pow_one (MvPolynomial.X k), MvPolynomial.X_pow_eq_monomial]
    have hmon :
        (MvPolynomial.X 2 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5 : BasePoly6) =
          MvPolynomial.monomial
            (Finsupp.single 2 1 + Finsupp.single 1 1 + Finsupp.single 4 1 + Finsupp.single 5 1)
            1 := by
      rw [hX 2, hX 1, hX 4, hX 5, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
        one_mul]
    have hm_ne :
        (Finsupp.single (2 : Fin 6) 1 + Finsupp.single 1 1 + Finsupp.single 4 1 +
            Finsupp.single 5 1) ≠
          (Finsupp.single 0 1 + Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1) := by
      intro hEq
      have h2 := congrArg (fun u : Fin 6 →₀ ℕ ↦ u 2) hEq
      simp at h2
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hsub
    simp [hm_ne] at hsub
  have hHier : ∑ π ∈ F, multiProd ℚ 4 (applyWordTuple d (slotWords dirs π) f) = 0 :=
    hierarchy_identity_of_closedCompletion d hord hpow hcompl hf0 dirs hF
  have hHierVan : ∑ π ∈ F, multiProd ℚ 4 (applyWordTuple d (slotWords dirs π) f) = 0 :=
    hierarchy_identity_of_vanishesOnSlots d hord hpow hvan dirs hF
  let Γ : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) := s * t
  have hΓ_ne : Γ ≠ 0 := by
    intro h0
    have h : sc (mkQ (MvPolynomial.X 4 * MvPolynomial.X 5)) = 0 := by
      simpa [Γ, s, t, map_mul] using h0
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal) ↦
      liftST (M 0 0)) h
    simp [hsc_apply, hliftST_mk, evST] at h'
  have hDΓ : (d .horiz : Module.End ℚ _) Γ =
      ∑ π ∈ F, multiProd ℚ 4 (applyWordTuple d (slotWords dirs π) f) := by
    rw [hHierVan]
    change (D : Module.End ℚ _) (s * t) = 0
    rw [TauCeti.derivationLieAlgebra.leibniz, hDs, hDt, mul_neg, add_neg_cancel]
  have hClosed : IsClosedProd (d .horiz) Γ :=
    isClosedProd_of_deriv_eq_hierarchy (a := .horiz) hord hpow hcompl hf0 dirs hF hDΓ
  exact ⟨Matrix (Fin 2) (Fin 2) (BasePoly6 ⧸ witnessIdeal), inferInstance, inferInstance, d,
    maxOrd, maxPow, f, S, dirs, F, π₀, Γ, hNoncomm, hInfDim, hord, hpow, hcompl, hcompl_ne, hvan,
    hf0, hF, hπ₀_adm, hπ₀_ne, hHier, hΓ_ne, hClosed⟩

end HierarchyWitness

end Papers.arxiv_2405_16271
