module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "Merging N-hyperideals and
   J-hyperideals in one frame", arXiv:2405.01294, https://arxiv.org/abs/2405.01294v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01294.AbsorbingDeltaZero
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weakly `(s, n)`-Absorbing `δ(0)`-Hyperideals and Nakayama's Lemma

This module formalizes weakly and strongly weakly `(s, n)`-absorbing `δ(0)`-hyperideals in a
commutative Krasner `(m, n)`-hyperring `G` (`CommKrasnerMnHyperring G m n`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weakly `(s, n)`-absorbing `δ(0)`-hyperideals (`IsWeaklySAbsorbingDeltaZero`)**: definition,
   unfolding and elimination API, implication from `IsSAbsorbingDeltaZero`, separation example in
   the discrete hyperring of `ℤ/3ℤ[X, Y, Z] / ⟨X^3 Y^3 Z^3⟩`
   (`zmod3_mvPoly_quot_not_isWeaklySAbsorbingDeltaZero`), and equivalence for composite expansions
   `γ.comp δ` (`isWeaklySAbsorbingDeltaZero_comp_iff`).
2. **Strongly weakly `(s, n)`-absorbing `δ(0)`-hyperideals and `(s, n)`-`δ(0)`-zeros**:
   `IsStronglyWeaklySAbsorbingDeltaZero` and `IsDeltaZeroZero`, implication to
   `IsWeaklySAbsorbingDeltaZero`, and existence of an `(s, n)`-`δ(0)`-zero when `A` is weakly
   but not `(s, n)`-absorbing `δ(0)` (`exists_isDeltaZeroZero_of_not_isSAbsorbingDeltaZero`).
3. **Annihilation theorem and Nakayama's lemma**: annihilation of tuples replacing any index subset
   of an `(s, n)`-`δ(0)`-zero with elements of `A`
   (`stronglyWeaklySAbsorbing_zero_of_isDeltaZeroZero_all`), vanishing of all `s`-fold iterated
   `n`-ary products of elements in `A`
   (`stronglyWeaklySAbsorbing_iterNmul_eq_zero_of_not_isSAbsorbingDeltaZero`), hypermodule
   collapse `M = 0` (`nakayama_eq_zero_of_univ_eq_smulBinSet`,
   `nakayama_eq_zero_of_univ_eq_smulSetN`, and `Subsingleton` counterparts), and joint non-vacuity
   witness `exists_stronglyWeaklySAbsorbing_not_isSAbsorbing_nonempty`.
-/

public section

namespace Papers.arxiv_2405_01294

open NaryHyper
open NaryHyperideal HyperidealExpansion CommKrasnerMnHyperring

/-! ### Section 1: Weakly `(s, n)`-Absorbing `δ(0)`-Hyperideals -/

section WeaklyAbsorbing
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- A proper hyperideal `A` is a weakly `(s, n)`-absorbing `δ(0)`-hyperideal (`1 ≤ s`) if
whenever a nonzero iterated `n`-ary product `iterNmul s x ≠ 0` lies in `A`, either the initial
subproduct over `prefixFinset s n` lies in `A` or some other `((s - 1) * (n - 1) + 1)`-fold
subproduct lies in `δ ⊥`. -/
@[expose] def IsWeaklySAbsorbingDeltaZero (δ : HyperidealExpansion G m n) (s : ℕ) (_hs : 1 ≤ s)
    (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧ ∀ x : Fin (s * (n - 1) + 1) → G,
    iterNmul (n := n) s x ≠ 0 → iterNmul (n := n) s x ∈ A →
      nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
        ∃ I : Finset (Fin (s * (n - 1) + 1)),
          I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
            nmulFinset (n := n) I x ∈ δ ⊥

/-- Definitional unfolding of `IsWeaklySAbsorbingDeltaZero`. -/
lemma isWeaklySAbsorbingDeltaZero_def (δ : HyperidealExpansion G m n) (s : ℕ) (hs : 1 ≤ s)
    (A : NaryHyperideal G m n) :
    IsWeaklySAbsorbingDeltaZero δ s hs A =
      (A ≠ ⊤ ∧ ∀ x : Fin (s * (n - 1) + 1) → G,
        iterNmul (n := n) s x ≠ 0 → iterNmul (n := n) s x ∈ A →
          nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
            ∃ I : Finset (Fin (s * (n - 1) + 1)),
              I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
                nmulFinset (n := n) I x ∈ δ ⊥) := rfl

/-- Properness of a weakly `(s, n)`-absorbing `δ(0)`-hyperideal. -/
theorem IsWeaklySAbsorbingDeltaZero.ne_top {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s}
    {A : NaryHyperideal G m n} (hA : IsWeaklySAbsorbingDeltaZero δ s hs A) : A ≠ ⊤ := hA.1

/-- Elimination rule for `IsWeaklySAbsorbingDeltaZero`. -/
theorem IsWeaklySAbsorbingDeltaZero.elim {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s}
    {A : NaryHyperideal G m n} (hA : IsWeaklySAbsorbingDeltaZero δ s hs A)
    {x : Fin (s * (n - 1) + 1) → G} (hx0 : iterNmul (n := n) s x ≠ 0)
    (hx : iterNmul (n := n) s x ∈ A) :
    nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
      ∃ I : Finset (Fin (s * (n - 1) + 1)),
        I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
          nmulFinset (n := n) I x ∈ δ ⊥ :=
  hA.2 x hx0 hx

/-- Every `(s, n)`-absorbing `δ(0)`-hyperideal is a weakly `(s, n)`-absorbing
`δ(0)`-hyperideal. -/
theorem IsSAbsorbingDeltaZero.isWeaklySAbsorbingDeltaZero {δ : HyperidealExpansion G m n}
    {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaZero δ s hs A) :
    IsWeaklySAbsorbingDeltaZero δ s hs A :=
  ⟨hA.ne_top, fun _ _ hx ↦ hA.elim hx⟩

/-- If `A` is an `(s, n)`-absorbing `γ(0)`-hyperideal, then `A` is a weakly `(s, n)`-absorbing
`(γ.comp δ)(0)`-hyperideal if and only if it is an `(s, n)`-absorbing
`(γ.comp δ)(0)`-hyperideal. -/
theorem isWeaklySAbsorbingDeltaZero_comp_iff {δ γ : HyperidealExpansion G m n} {s : ℕ}
    {hs : 1 ≤ s} {A : NaryHyperideal G m n} (hγ : IsSAbsorbingDeltaZero γ s hs A) :
    IsWeaklySAbsorbingDeltaZero (γ.comp δ) s hs A ↔
      IsSAbsorbingDeltaZero (γ.comp δ) s hs A := by
  refine ⟨fun hw ↦ ⟨hw.ne_top, fun x hx ↦ ?_⟩, fun h ↦ h.isWeaklySAbsorbingDeltaZero⟩
  by_cases hx0 : iterNmul (n := n) s x = 0
  · rcases hγ.elim hx with hpre | ⟨I, hcard, hne, hmem⟩
    · exact Or.inl hpre
    · exact Or.inr ⟨I, hcard, hne, γ.le_comp_left δ ⊥ hmem⟩
  · exact hw.elim hx0 hx

end WeaklyAbsorbing

/-! ### Section 2: Polynomial Quotient Separation Example -/

section PolynomialExample

private lemma coeff_eq_zero_of_mem_idealSpan_monomial {e d : Fin 3 →₀ ℕ}
    {p : MvPolynomial (Fin 3) (ZMod 3)}
    (hp : p ∈ Ideal.span {MvPolynomial.monomial e (1 : ZMod 3)}) (hnot : ¬ e ≤ d) :
    p.coeff d = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  rcases hp with ⟨q, rfl⟩
  rw [MvPolynomial.coeff_monomial_mul', ite_eq_right hnot]

private lemma discreteHyper_pow {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (⟨a⟩ : DiscreteHyper R) ^ k = ⟨a ^ k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, ← DiscreteHyper.mk_mul, pow_succ]

private lemma zmod3_two_pow_ne_zero (r : ℕ) : (2 : ZMod 3) ^ r ≠ 0 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    have hmul : ∀ a : ZMod 3, a ≠ 0 → a * 2 ≠ 0 := by decide
    exact hmul _ ih

/-- In `DiscreteHyper (ℤ/3ℤ[X, Y, Z] / ⟨X^3 Y^3 Z^3⟩)`, the nilradical `rad(⊥)` is not a
weakly `(1, 3)`-absorbing `rad(0)`-hyperideal, witnessed by `(2X, Y, Z)`. -/
theorem zmod3_mvPoly_quot_not_isWeaklySAbsorbingDeltaZero (m : ℕ) [m.AtLeastTwo] :
    let R := MvPolynomial (Fin 3) (ZMod 3) ⧸
      Ideal.span {(MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3 :
        MvPolynomial (Fin 3) (ZMod 3))}
    ¬ IsWeaklySAbsorbingDeltaZero (HyperidealExpansion.rad (DiscreteHyper R) m 3) 1 le_rfl
      (⊥ : NaryHyperideal (DiscreteHyper R) m 3).radical := by
  intro R hA
  let J : Ideal (MvPolynomial (Fin 3) (ZMod 3)) :=
    Ideal.span {(MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3 :
      MvPolynomial (Fin 3) (ZMod 3))}
  let e₃ : Fin 3 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 3 + Finsupp.single 2 3
  have he3 : (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3 :
      MvPolynomial (Fin 3) (ZMod 3)) = MvPolynomial.monomial e₃ (1 : ZMod 3) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, e₃]
  have hmem_J : ∀ {p : MvPolynomial (Fin 3) (ZMod 3)} {d : Fin 3 →₀ ℕ},
      ¬ e₃ ≤ d → p ∈ J → p.coeff d = 0 := by
    intro p d hnot hp
    have hp' : p ∈ Ideal.span {MvPolynomial.monomial e₃ (1 : ZMod 3)} := by
      dsimp only [J] at hp
      rwa [he3] at hp
    exact coeff_eq_zero_of_mem_idealSpan_monomial hp' hnot
  let x : Fin (1 * (3 - 1) + 1) → DiscreteHyper R :=
    ![⟨Ideal.Quotient.mk J (2 * MvPolynomial.X 0)⟩,
      ⟨Ideal.Quotient.mk J (MvPolynomial.X 1)⟩,
      ⟨Ideal.Quotient.mk J (MvPolynomial.X 2)⟩]
  have hx_prod_val : (iterNmul (n := 3) 1 x).val =
      Ideal.Quotient.mk J (2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
    rw [DiscreteHyper.iterNmul_eq]
    have hof : List.ofFn (fun i : Fin (1 * (3 - 1) + 1) ↦ (x i).val) =
        [Ideal.Quotient.mk J (2 * MvPolynomial.X 0),
          Ideal.Quotient.mk J (MvPolynomial.X 1),
          Ideal.Quotient.mk J (MvPolynomial.X 2)] := by
      simp [List.ofFn_succ, x]
    rw [hof, List.prod_cons, List.prod_cons, List.prod_singleton, ← map_mul, ← map_mul]
    exact congrArg (Ideal.Quotient.mk J) (by ring)
  have hx0 : iterNmul (n := 3) 1 x ≠ 0 := by
    intro h0
    have hmk : Ideal.Quotient.mk J
        (2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) = 0 := by
      rw [← hx_prod_val, h0, DiscreteHyper.val_zero]
    rw [Ideal.Quotient.eq_zero_iff_mem] at hmk
    let d₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    have hnot : ¬ e₃ ≤ d₁ := fun hle ↦ by
      have h0le := hle 0
      simp [e₃, d₁] at h0le
    have hcoeff0 := hmem_J hnot hmk
    have hmono : (2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) (ZMod 3)) = MvPolynomial.monomial d₁ (2 : ZMod 3) := by
      rw [show (2 : MvPolynomial (Fin 3) (ZMod 3)) = MvPolynomial.C 2 from rfl,
        MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
      simp only [MvPolynomial.monomial_mul_monomial, zero_add, mul_one, d₁]
    rw [hmono, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff0
    exact zmod3_two_pow_ne_zero 1 (by simpa using hcoeff0)
  have hxmem : iterNmul (n := 3) 1 x ∈
      (⊥ : NaryHyperideal (DiscreteHyper R) m 3).radical := by
    rw [mem_radical_iff_exists_nmulPow]
    refine ⟨3, ?_⟩
    rw [DiscreteHyper.nmulPow_eq, mem_bot]
    apply DiscreteHyper.ext
    rw [show iterNmul (n := 3) 1 x = ⟨(iterNmul (n := 3) 1 x).val⟩ from rfl,
      discreteHyper_pow, hx_prod_val, DiscreteHyper.val_zero, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    have hpow : (2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) (ZMod 3)) ^ 3 =
        8 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 3) := by ring
    rw [hpow]
    exact J.mul_mem_left 8 (Ideal.subset_span (Set.mem_singleton _))
  have hnot_xi : ∀ i : Fin (1 * (3 - 1) + 1),
      x i ∉ (⊥ : NaryHyperideal (DiscreteHyper R) m 3).radical := by
    intro i hi
    rw [mem_radical_iff_exists_nmulPow] at hi
    rcases hi with ⟨r, hr⟩
    rw [DiscreteHyper.nmulPow_eq, mem_bot] at hr
    fin_cases i
    · have hmk : (Ideal.Quotient.mk J (2 * MvPolynomial.X 0)) ^ r = 0 := by
        have hval := congrArg DiscreteHyper.val hr
        rw [show x ⟨0, by decide⟩ = ⟨Ideal.Quotient.mk J (2 * MvPolynomial.X 0)⟩ from rfl,
          discreteHyper_pow, DiscreteHyper.val_zero] at hval
        exact hval
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hmk
      let d := Finsupp.single (0 : Fin 3) r
      have hnot : ¬ e₃ ≤ d := fun hle ↦ by
        have h1le := hle 1
        simp [e₃, d] at h1le
      have hcoeff0 := hmem_J hnot hmk
      have hmono : ((2 * MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 3)) ^ r) =
          MvPolynomial.monomial d ((2 : ZMod 3) ^ r) := by
        have hC : (2 : MvPolynomial (Fin 3) (ZMod 3)) ^ r =
            MvPolynomial.C ((2 : ZMod 3) ^ r) := by
          rw [show (2 : MvPolynomial (Fin 3) (ZMod 3)) = MvPolynomial.C 2 from rfl, ← map_pow]
        rw [mul_pow, hC, MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
      rw [hmono, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff0
      exact zmod3_two_pow_ne_zero r hcoeff0
    · have hmk : (Ideal.Quotient.mk J (MvPolynomial.X 1)) ^ r = 0 := by
        have hval := congrArg DiscreteHyper.val hr
        rw [show x ⟨1, by decide⟩ = ⟨Ideal.Quotient.mk J (MvPolynomial.X 1)⟩ from rfl,
          discreteHyper_pow, DiscreteHyper.val_zero] at hval
        exact hval
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hmk
      let d := Finsupp.single (1 : Fin 3) r
      have hnot : ¬ e₃ ≤ d := fun hle ↦ by
        have h0le := hle 0
        simp [e₃, d] at h0le
      have hcoeff0 := hmem_J hnot hmk
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left rfl] at hcoeff0
      exact one_ne_zero hcoeff0
    · have hmk : (Ideal.Quotient.mk J (MvPolynomial.X 2)) ^ r = 0 := by
        have hval := congrArg DiscreteHyper.val hr
        rw [show x ⟨2, by decide⟩ = ⟨Ideal.Quotient.mk J (MvPolynomial.X 2)⟩ from rfl,
          discreteHyper_pow, DiscreteHyper.val_zero] at hval
        exact hval
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hmk
      let d := Finsupp.single (2 : Fin 3) r
      have hnot : ¬ e₃ ≤ d := fun hle ↦ by
        have h0le := hle 0
        simp [e₃, d] at h0le
      have hcoeff0 := hmem_J hnot hmk
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left rfl] at hcoeff0
      exact one_ne_zero hcoeff0
  have hnot_card1 : ∀ I : Finset (Fin (1 * (3 - 1) + 1)),
      I.card = (1 - 1) * (3 - 1) + 1 →
      nmulFinset (n := 3) I x ∉ (⊥ : NaryHyperideal (DiscreteHyper R) m 3).radical := by
    intro I hI hmem
    have hcard1 : I.card = 1 := by simpa using hI
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
    rw [nmulFinset_singleton] at hmem
    exact hnot_xi i hmem
  rcases hA.elim hx0 hxmem with hpre | ⟨I, hI, _, hmem⟩
  · exact hnot_card1 (prefixFinset 1 3) (card_prefixFinset 1 3) hpre
  · rw [rad_apply] at hmem
    exact hnot_card1 I hI hmem

end PolynomialExample

/-! ### Section 3: Strongly Weakly Absorbing `δ(0)`-Hyperideals and Annihilation -/

section StronglyWeaklyAndAnnihilation
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- A proper hyperideal `A` is a strongly weakly `(s, n)`-absorbing `δ(0)`-hyperideal (`1 ≤ s`)
if whenever `B : Fin (s * (n - 1) + 1) → NaryHyperideal G m n` admits a nonzero iterated `n`-ary
product and maps every tuple from `B` into `A`, then either all `prefixFinset s n`-subproducts of
tuples from `B` lie in `A`, or for some other `((s - 1) * (n - 1) + 1)`-element index set `I`, all
`I`-subproducts of tuples from `B` lie in `δ ⊥`. -/
@[expose] def IsStronglyWeaklySAbsorbingDeltaZero (δ : HyperidealExpansion G m n) (s : ℕ)
    (_hs : 1 ≤ s) (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧ ∀ B : Fin (s * (n - 1) + 1) → NaryHyperideal G m n,
    (∃ v : Fin (s * (n - 1) + 1) → G,
      (∀ i, v i ∈ B i) ∧ iterNmul (n := n) s v ≠ 0) →
    (∀ v : Fin (s * (n - 1) + 1) → G,
      (∀ i, v i ∈ B i) → iterNmul (n := n) s v ∈ A) →
    (∀ v : Fin (s * (n - 1) + 1) → G,
      (∀ i, v i ∈ B i) → nmulFinset (n := n) (prefixFinset s n) v ∈ A) ∨
      ∃ I : Finset (Fin (s * (n - 1) + 1)),
        I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
          ∀ v : Fin (s * (n - 1) + 1) → G,
            (∀ i, v i ∈ B i) → nmulFinset (n := n) I v ∈ δ ⊥

/-- Definitional unfolding of `IsStronglyWeaklySAbsorbingDeltaZero`. -/
lemma isStronglyWeaklySAbsorbingDeltaZero_def (δ : HyperidealExpansion G m n) (s : ℕ)
    (hs : 1 ≤ s) (A : NaryHyperideal G m n) :
    IsStronglyWeaklySAbsorbingDeltaZero δ s hs A =
      (A ≠ ⊤ ∧ ∀ B : Fin (s * (n - 1) + 1) → NaryHyperideal G m n,
        (∃ v : Fin (s * (n - 1) + 1) → G,
          (∀ i, v i ∈ B i) ∧ iterNmul (n := n) s v ≠ 0) →
        (∀ v : Fin (s * (n - 1) + 1) → G,
          (∀ i, v i ∈ B i) → iterNmul (n := n) s v ∈ A) →
        (∀ v : Fin (s * (n - 1) + 1) → G,
          (∀ i, v i ∈ B i) → nmulFinset (n := n) (prefixFinset s n) v ∈ A) ∨
          ∃ I : Finset (Fin (s * (n - 1) + 1)),
            I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
              ∀ v : Fin (s * (n - 1) + 1) → G,
                (∀ i, v i ∈ B i) → nmulFinset (n := n) I v ∈ δ ⊥) := rfl

/-- Properness of a strongly weakly `(s, n)`-absorbing `δ(0)`-hyperideal. -/
theorem IsStronglyWeaklySAbsorbingDeltaZero.ne_top {δ : HyperidealExpansion G m n} {s : ℕ}
    {hs : 1 ≤ s} {A : NaryHyperideal G m n} (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A) :
    A ≠ ⊤ := hA.1

/-- Elimination rule for `IsStronglyWeaklySAbsorbingDeltaZero`. -/
theorem IsStronglyWeaklySAbsorbingDeltaZero.elim {δ : HyperidealExpansion G m n} {s : ℕ}
    {hs : 1 ≤ s} {A : NaryHyperideal G m n} (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A)
    (B : Fin (s * (n - 1) + 1) → NaryHyperideal G m n)
    (hBne : ∃ v : Fin (s * (n - 1) + 1) → G, (∀ i, v i ∈ B i) ∧ iterNmul (n := n) s v ≠ 0)
    (hBA : ∀ v : Fin (s * (n - 1) + 1) → G, (∀ i, v i ∈ B i) → iterNmul (n := n) s v ∈ A) :
    (∀ v : Fin (s * (n - 1) + 1) → G,
      (∀ i, v i ∈ B i) → nmulFinset (n := n) (prefixFinset s n) v ∈ A) ∨
      ∃ I : Finset (Fin (s * (n - 1) + 1)),
        I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
          ∀ v : Fin (s * (n - 1) + 1) → G,
            (∀ i, v i ∈ B i) → nmulFinset (n := n) I v ∈ δ ⊥ :=
  hA.2 B hBne hBA

/-- A tuple `x : Fin (s * (n - 1) + 1) → G` is an `(s, n)`-`δ(0)`-zero of `A` (`1 ≤ s`) if
`iterNmul s x = 0`, `nmulFinset (prefixFinset s n) x ∉ A`, and `nmulFinset I x ∉ δ ⊥` for every
`((s - 1) * (n - 1) + 1)`-element index set `I ≠ prefixFinset s n`. -/
@[expose] def IsDeltaZeroZero (δ : HyperidealExpansion G m n) (s : ℕ) (_hs : 1 ≤ s)
    (A : NaryHyperideal G m n) (x : Fin (s * (n - 1) + 1) → G) : Prop :=
  iterNmul (n := n) s x = 0 ∧
    nmulFinset (n := n) (prefixFinset s n) x ∉ A ∧
      ∀ I : Finset (Fin (s * (n - 1) + 1)),
        I.card = (s - 1) * (n - 1) + 1 → I ≠ prefixFinset s n →
          nmulFinset (n := n) I x ∉ δ ⊥

/-- Definitional unfolding of `IsDeltaZeroZero`. -/
lemma isDeltaZeroZero_def (δ : HyperidealExpansion G m n) (s : ℕ) (hs : 1 ≤ s)
    (A : NaryHyperideal G m n) (x : Fin (s * (n - 1) + 1) → G) :
    IsDeltaZeroZero δ s hs A x =
      (iterNmul (n := n) s x = 0 ∧
        nmulFinset (n := n) (prefixFinset s n) x ∉ A ∧
          ∀ I : Finset (Fin (s * (n - 1) + 1)),
            I.card = (s - 1) * (n - 1) + 1 → I ≠ prefixFinset s n →
              nmulFinset (n := n) I x ∉ δ ⊥) := rfl

/-- Every strongly weakly `(s, n)`-absorbing `δ(0)`-hyperideal is a weakly `(s, n)`-absorbing
`δ(0)`-hyperideal. -/
theorem IsStronglyWeaklySAbsorbingDeltaZero.isWeaklySAbsorbingDeltaZero
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A) :
    IsWeaklySAbsorbingDeltaZero δ s hs A := by
  refine ⟨hA.ne_top, fun x hx0 hx ↦ ?_⟩
  let B : Fin (s * (n - 1) + 1) → NaryHyperideal G m n := fun i ↦ spanSingleton (x i)
  have hxB : ∀ i, x i ∈ B i := fun i ↦ mem_spanSingleton_self (x i)
  have hBA : ∀ v : Fin (s * (n - 1) + 1) → G,
      (∀ i, v i ∈ B i) → iterNmul (n := n) s v ∈ A := by
    intro v hv
    choose r hr using fun i ↦ mem_spanSingleton.mp (hv i)
    have hv_eq : v = fun i ↦ nmulBin (n := n) (r i) (x i) := funext fun i ↦ (hr i).symm
    rw [← nmulFinset_univ_eq_iterNmul] at hx ⊢
    rw [hv_eq, ← nmulFinset_nmulBin]
    exact nmulBin_mem_right _ hx
  rcases hA.elim B ⟨x, hxB, hx0⟩ hBA with hpre | ⟨I, hcard, hne, hI⟩
  · exact Or.inl (hpre x hxB)
  · exact Or.inr ⟨I, hcard, hne, hI x hxB⟩

/-- If `A` is a weakly `(s, n)`-absorbing `δ(0)`-hyperideal that is not an `(s, n)`-absorbing
`δ(0)`-hyperideal, then `A` admits an `(s, n)`-`δ(0)`-zero. -/
theorem exists_isDeltaZeroZero_of_not_isSAbsorbingDeltaZero
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hAw : IsWeaklySAbsorbingDeltaZero δ s hs A) (hnot : ¬ IsSAbsorbingDeltaZero δ s hs A) :
    ∃ x : Fin (s * (n - 1) + 1) → G, IsDeltaZeroZero δ s hs A x := by
  by_contra hnone
  push Not at hnone
  apply hnot
  refine ⟨hAw.ne_top, fun x hx ↦ ?_⟩
  by_cases hx0 : iterNmul (n := n) s x = 0
  · by_contra hcon
    push Not at hcon
    exact hnone x ⟨hx0, hcon.1, fun I hcard hne ↦ hcon.2 I hcard hne⟩
  · exact hAw.elim hx0 hx

private lemma nmulFinset_mem_of_haddN_pairPad {ι : Type*} [DecidableEq ι]
    {A : NaryHyperideal G m n} {J : Finset ι} :
    ∀ {T : Finset ι}, T ⊆ J →
      ∀ {v y q : ι → G},
        (∀ j ∈ T, v j ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 (y j) (q j)) ∧
          q j ∈ A) →
        (∀ j ∈ J \ T, v j = y j) →
        nmulFinset (n := n) J y ∈ A →
        nmulFinset (n := n) J v ∈ A := by
  intro T
  induction T using Finset.induction with
  | empty =>
    intro _ v y _ _ hvy hy
    rwa [nmulFinset_congr rfl fun j hj ↦ hvy j (Finset.mem_sdiff.mpr ⟨hj, by simp⟩)]
  | insert i T hiT ih =>
    intro hsub v y q hT hJT hy
    have hiJ : i ∈ J := hsub (Finset.mem_insert_self i T)
    have hTsub : T ⊆ J := Finset.Subset.trans (Finset.subset_insert i T) hsub
    have hi_hadd : v i ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 (y i) (q i)) :=
      (hT i (Finset.mem_insert_self i T)).1
    have hqi : q i ∈ A := (hT i (Finset.mem_insert_self i T)).2
    have hmem_img : nmulFinset (n := n) J v ∈
        (fun z ↦ nmulFinset (n := n) J (Function.update v i z)) ''
          NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 (y i) (q i)) :=
      ⟨v i, hi_hadd, by dsimp only; rw [Function.update_eq_self]⟩
    rw [nmulFinset_haddN hiJ] at hmem_img
    refine A.haddN_mem (fun k ↦ ?_) hmem_img
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · simp only [NaryHyper.pairPad_apply, hk0, ↓reduceIte]
      refine ih hTsub (v := Function.update v i (y i)) (y := y) (q := q) (fun j hj ↦ ?_)
        (fun j hj ↦ ?_) hy
      · have hji : j ≠ i := fun h ↦ hiT (h ▸ hj)
        simpa [Function.update_of_ne hji] using hT j (Finset.mem_insert_of_mem hj)
      · by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact hJT j (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hj).1, by simp [(Finset.mem_sdiff.mp hj).2, hji]⟩)
    · rcases eq_or_ne k.val 1 with hk1 | hk1
      · simp only [NaryHyper.pairPad_apply, hk1, ↓reduceIte]
        exact nmulFinset_mem_of_mem hiJ (by simpa using hqi)
      · simp only [NaryHyper.pairPad_apply, hk0, hk1, ↓reduceIte]
        rw [nmulFinset_eq_zero_of_mem hiJ (Function.update_self i 0 v)]
        exact A.zero_mem

/-- Generalized annihilation theorem: if `x` is an `(s, n)`-`δ(0)`-zero of a strongly weakly
`(s, n)`-absorbing `δ(0)`-hyperideal `A`, then replacing any subset `I` of coordinates of `x` by
elements of `A` yields `0` under `iterNmul s`. -/
theorem stronglyWeaklySAbsorbing_zero_of_isDeltaZeroZero_all
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A)
    {x : Fin (s * (n - 1) + 1) → G} (hx : IsDeltaZeroZero δ s hs A x)
    (I : Finset (Fin (s * (n - 1) + 1))) (a : Fin (s * (n - 1) + 1) → G)
    (ha : ∀ j ∈ I, a j ∈ A) :
    iterNmul (n := n) s (fun j ↦ if j ∈ I then a j else x j) = 0 := by
  classical
  by_contra hne
  let B : Fin (s * (n - 1) + 1) → NaryHyperideal G m n :=
    fun j ↦ if j ∈ I then spanSingleton (x j) ⊔ spanSingleton (a j) else spanSingleton (x j)
  have hxB : ∀ j, x j ∈ B j := fun j ↦ by
    dsimp [B]
    split_ifs
    · exact (le_sup_left : spanSingleton (x j) ≤ _) (mem_spanSingleton_self (x j))
    · exact mem_spanSingleton_self (x j)
  have hv₀B : ∀ j, (if j ∈ I then a j else x j) ∈ B j := fun j ↦ by
    dsimp [B]
    split_ifs
    · exact (le_sup_right : _ ≤ spanSingleton (x j) ⊔ spanSingleton (a j))
        (mem_spanSingleton_self (a j))
    · exact mem_spanSingleton_self (x j)
  have hBA : ∀ v : Fin (s * (n - 1) + 1) → G,
      (∀ j, v j ∈ B j) → iterNmul (n := n) s v ∈ A := by
    intro v hv
    have hspec : ∀ j : Fin (s * (n - 1) + 1),
        ∃ r q : G,
          (j ∈ I →
            v j ∈ NaryHyperAdd.haddN
              (NaryHyper.pairPad (n := m) 0 (nmulBin (n := n) r (x j)) q) ∧ q ∈ A) ∧
          (j ∉ I → v j = nmulBin (n := n) r (x j)) := fun j ↦ by
      by_cases hj : j ∈ I
      · have hvj : v j ∈ spanSingleton (m := m) (n := n) (x j) ⊔
            spanSingleton (m := m) (n := n) (a j) := by
          simpa [B, hj] using hv j
        rcases NaryHyperideal.mem_sup_iff.mp hvj with ⟨p, hp, q, hq, hvpq⟩
        rcases mem_spanSingleton.mp hp with ⟨r, hr⟩
        have hqA : q ∈ A := spanSingleton_le_iff.mpr (ha j hj) hq
        exact ⟨r, q, fun _ ↦ ⟨hr ▸ hvpq, hqA⟩, fun hnot ↦ absurd hj hnot⟩
      · have hvj : v j ∈ spanSingleton (m := m) (n := n) (x j) := by
          simpa [B, hj] using hv j
        rcases mem_spanSingleton.mp hvj with ⟨r, hr⟩
        exact ⟨r, 0, fun hmem ↦ absurd hmem hj, fun _ ↦ hr.symm⟩
    choose r q hT hnotT using hspec
    let y : Fin (s * (n - 1) + 1) → G := fun j ↦ nmulBin (n := n) (r j) (x j)
    have hyA : nmulFinset (n := n) Finset.univ y ∈ A := by
      dsimp only [y]
      rw [← nmulFinset_nmulBin, nmulFinset_univ_eq_iterNmul, nmulFinset_univ_eq_iterNmul,
        hx.1, nmulBin_zero]
      exact A.zero_mem
    rw [← nmulFinset_univ_eq_iterNmul]
    exact nmulFinset_mem_of_haddN_pairPad (Finset.subset_univ I)
      (fun j hj ↦ hT j hj) (fun j hj ↦ hnotT j (Finset.mem_sdiff.mp hj).2) hyA
  rcases hA.elim B ⟨_, hv₀B, hne⟩ hBA with hpre | ⟨K, hcard, hneK, hK⟩
  · exact hx.2.1 (hpre x hxB)
  · exact hx.2.2 K hcard hneK (hK x hxB)

end StronglyWeaklyAndAnnihilation

/-! ### Section 4: Nakayama's Lemma for Strongly Weakly Absorbing `δ(0)`-Hyperideals -/

section Nakayama
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Nakayama's lemma (part (i)): if `A` is a strongly weakly `(s, n)`-absorbing
`δ(0)`-hyperideal that is not an `(s, n)`-absorbing `δ(0)`-hyperideal, then every `s`-fold
iterated `n`-ary product of elements in `A` vanishes. -/
theorem stronglyWeaklySAbsorbing_iterNmul_eq_zero_of_not_isSAbsorbingDeltaZero
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A)
    (hnot : ¬ IsSAbsorbingDeltaZero δ s hs A)
    (v : Fin (s * (n - 1) + 1) → G) (hv : ∀ i, v i ∈ A) :
    iterNmul (n := n) s v = 0 := by
  obtain ⟨x, hx⟩ := exists_isDeltaZeroZero_of_not_isSAbsorbingDeltaZero
    hA.isWeaklySAbsorbingDeltaZero hnot
  simpa using stronglyWeaklySAbsorbing_zero_of_isDeltaZeroZero_all hA hx Finset.univ v
    fun j _ ↦ hv j

/-- Nakayama's lemma (part (ii), binary action form): if `A` is a strongly weakly
`(s, n)`-absorbing `δ(0)`-hyperideal that is not an `(s, n)`-absorbing `δ(0)`-hyperideal and `M`
is an `(m, n)`-hypermodule over `G` satisfying `Set.univ = smulBinSet A Set.univ`, then every
element of `M` is `0`. -/
theorem nakayama_eq_zero_of_univ_eq_smulBinSet
    {M : Type*} [CanonicalNaryHypergroup M m] [NaryHypermodule G M m n]
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A)
    (hnot : ¬ IsSAbsorbingDeltaZero δ s hs A)
    (hM : (Set.univ : Set M) = NaryHypermodule.smulBinSet (m := m) (n := n) (A : Set G) Set.univ)
    (y : M) : y = 0 :=
  NaryHypermodule.eq_zero_of_univ_eq_smulBinSet_of_iterNmul_eq_zero hM s
    (stronglyWeaklySAbsorbing_iterNmul_eq_zero_of_not_isSAbsorbingDeltaZero hA hnot) y

/-- Subsingleton form of `nakayama_eq_zero_of_univ_eq_smulBinSet`. -/
theorem nakayama_subsingleton_of_univ_eq_smulBinSet
    {M : Type*} [CanonicalNaryHypergroup M m] [NaryHypermodule G M m n]
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A)
    (hnot : ¬ IsSAbsorbingDeltaZero δ s hs A)
    (hM : (Set.univ : Set M) = NaryHypermodule.smulBinSet (m := m) (n := n) (A : Set G) Set.univ) :
    Subsingleton M :=
  NaryHypermodule.subsingleton_of_univ_eq_smulBinSet_of_iterNmul_eq_zero hM s
    (stronglyWeaklySAbsorbing_iterNmul_eq_zero_of_not_isSAbsorbingDeltaZero hA hnot)

/-- Nakayama's lemma (part (ii), `(n - 1)`-ary action form `M = k(A, 1_G^{(n-2)}, M)`): if `A`
is a strongly weakly `(s, n)`-absorbing `δ(0)`-hyperideal that is not an `(s, n)`-absorbing
`δ(0)`-hyperideal and `M` is an `(m, n)`-hypermodule over `G` satisfying
`Set.univ = smulSetN (singlePad {1} A) Set.univ`, then every element of `M` is `0`. -/
theorem nakayama_eq_zero_of_univ_eq_smulSetN
    {M : Type*} [CanonicalNaryHypergroup M m] [NaryHypermodule G M m n]
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A)
    (hnot : ¬ IsSAbsorbingDeltaZero δ s hs A)
    (hM : (Set.univ : Set M) =
      NaryHypermodule.smulSetN (m := m) (NaryHyper.singlePad (n := n - 1) {1} (A : Set G))
        Set.univ)
    (y : M) : y = 0 := by
  rw [NaryHypermodule.smulSetN_singlePad] at hM
  exact nakayama_eq_zero_of_univ_eq_smulBinSet hA hnot hM y

/-- Subsingleton form of `nakayama_eq_zero_of_univ_eq_smulSetN`. -/
theorem nakayama_subsingleton_of_univ_eq_smulSetN
    {M : Type*} [CanonicalNaryHypergroup M m] [NaryHypermodule G M m n]
    {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s} {A : NaryHyperideal G m n}
    (hA : IsStronglyWeaklySAbsorbingDeltaZero δ s hs A)
    (hnot : ¬ IsSAbsorbingDeltaZero δ s hs A)
    (hM : (Set.univ : Set M) =
      NaryHypermodule.smulSetN (m := m) (NaryHyper.singlePad (n := n - 1) {1} (A : Set G))
        Set.univ) :
    Subsingleton M := by
  rw [NaryHypermodule.smulSetN_singlePad] at hM
  exact nakayama_subsingleton_of_univ_eq_smulBinSet hA hnot hM

end Nakayama

/-! ### Section 5: Joint Non-Vacuity Witness -/

section NonVacuity

private lemma mvPoly2_eq_C_add_spanX (p : MvPolynomial (Fin 2) (ZMod 2)) :
    ∃ c : ZMod 2, p - MvPolynomial.C c ∈
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1} := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, by rw [sub_self]; exact Ideal.zero_mem _⟩
  | add p q hp hq =>
    rcases hp with ⟨a, ha⟩
    rcases hq with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have heq : p + q - MvPolynomial.C (a + b) =
        (p - MvPolynomial.C a) + (q - MvPolynomial.C b) := by
      rw [map_add]; ring
    rw [heq]
    exact Ideal.add_mem _ ha hb
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    refine Ideal.mul_mem_left _ p (Ideal.subset_span ?_)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma mvPoly2_mul_mem_sqIdeal
    {p q : MvPolynomial (Fin 2) (ZMod 2)}
    (hp : p ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1})
    (hq : q ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1}) :
    p * q ∈ Ideal.span
      {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)),
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} := by
  rw [Ideal.mem_span_pair] at hp hq
  rcases hp with ⟨a₁, b₁, rfl⟩
  rcases hq with ⟨a₂, b₂, rfl⟩
  let J := Ideal.span {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)),
    MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}
  have heq : (a₁ * MvPolynomial.X 0 + b₁ * MvPolynomial.X 1) *
      (a₂ * MvPolynomial.X 0 + b₂ * MvPolynomial.X 1) =
      (a₁ * a₂) * (MvPolynomial.X 0 ^ 2) +
        (a₁ * b₂ + b₁ * a₂) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        (b₁ * b₂) * (MvPolynomial.X 1 ^ 2) := by ring
  rw [heq]
  have h1 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ∈ J :=
    Ideal.subset_span (Or.inl rfl)
  have h2 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∈ J :=
    Ideal.subset_span (Or.inr (Or.inl rfl))
  have h3 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ∈ J :=
    Ideal.subset_span (Or.inr (Or.inr rfl))
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_left _ h2)) (J.mul_mem_left _ h3)

private lemma coeff_eq_zero_of_mem_sqIdeal {p : MvPolynomial (Fin 2) (ZMod 2)}
    (hp : p ∈ Ideal.span
      {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)),
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2})
    {d : Fin 2 →₀ ℕ}
    (h20 : ¬ Finsupp.single 0 2 ≤ d)
    (h11 : ¬ (Finsupp.single 0 1 + Finsupp.single 1 1) ≤ d)
    (h02 : ¬ Finsupp.single 1 2 ≤ d) :
    p.coeff d = 0 := by
  rw [Ideal.mem_span_insert] at hp
  rcases hp with ⟨a, z, hz, rfl⟩
  rw [Ideal.mem_span_pair] at hz
  rcases hz with ⟨b, c, rfl⟩
  have hx20 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single 0 2) (1 : ZMod 2) := by
    simp only [MvPolynomial.X_pow_eq_monomial]
  have hx11 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 2) := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hx02 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single 1 2) (1 : ZMod 2) := by
    simp only [MvPolynomial.X_pow_eq_monomial]
  have hadd : ∀ u v : MvPolynomial (Fin 2) (ZMod 2),
      (u + v).coeff d = u.coeff d + v.coeff d := fun u v ↦
    map_add (MvPolynomial.coeffAddMonoidHom d) u v
  rw [hx20, hx11, hx02, hadd, hadd,
    MvPolynomial.coeff_mul_monomial', MvPolynomial.coeff_mul_monomial',
    MvPolynomial.coeff_mul_monomial', ite_eq_right h20, ite_eq_right h11, ite_eq_right h02,
    add_zero, add_zero]

private lemma zmod2_sq_ideal_eq_one_or_mem_span
    (J : Ideal (MvPolynomial (Fin 2) (ZMod 2)))
    (hJ : J = Ideal.span
      {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)),
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2})
    (x : DiscreteHyper (MvPolynomial (Fin 2) (ZMod 2) ⧸ J)) :
    (∃ p ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)), MvPolynomial.X 1},
      x.val = Ideal.Quotient.mk J p) ∨
      nmulBin (n := 2) x x = 1 := by
  rcases Ideal.Quotient.mk_surjective x.val with ⟨p, hp⟩
  rcases mvPoly2_eq_C_add_spanX p with ⟨c, hc⟩
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
  · left
    rw [map_zero, sub_zero] at hc
    exact ⟨p, hc, hp.symm⟩
  · right
    let q := p - MvPolynomial.C (1 : ZMod 2)
    have hqq : q * q ∈ J := hJ ▸ mvPoly2_mul_mem_sqIdeal hc hc
    have hdiff : p * p - 1 ∈ J := by
      have hchar : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
        rw [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.C 2 from rfl]
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, map_zero]
      have hid : p * p - 1 = q * q + (2 : MvPolynomial (Fin 2) (ZMod 2)) * q := by
        dsimp only [q]; rw [map_one]; ring
      rw [hid, hchar, zero_mul, add_zero]
      exact hqq
    apply DiscreteHyper.ext
    rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul, ← hp, ← map_mul,
      DiscreteHyper.val_one, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    simpa using hdiff

private lemma discreteHyper_zmod1_eq_zero (z : DiscreteHyper (ZMod 1)) : z = 0 :=
  DiscreteHyper.ext (Subsingleton.elim z.val 0)

/-- Joint non-vacuity witness for `IsStronglyWeaklySAbsorbingDeltaZero ∧ ¬ IsSAbsorbingDeltaZero`
(with `A ≠ ⊥`) and Nakayama's lemma (parts (i) and (ii)): in
`DiscreteHyper (ℤ/2ℤ[X₀, X₁] / ⟨X₀^2, X₀X₁, X₁^2⟩)`, `A = ⟨X₀⟩` is nonzero, strongly weakly
`(1, 2)`-absorbing `δ(0)`-hyperideal for `δ(I) = I ⊔ A`, yet not `(1, 2)`-absorbing
`δ(0)`-hyperideal, and the trivial module `DiscreteHyper (ZMod 1)` witnesses `M = k(A, M)`. -/
theorem exists_stronglyWeaklySAbsorbing_not_isSAbsorbing_nonempty (m : ℕ) [m.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m 2) (δ : HyperidealExpansion G m 2)
      (A : NaryHyperideal G m 2) (M : Type) (_ : CanonicalNaryHypergroup M m)
      (_ : NaryHypermodule G M m 2),
      A ≠ ⊥ ∧ IsStronglyWeaklySAbsorbingDeltaZero δ 1 le_rfl A ∧
        ¬ IsSAbsorbingDeltaZero δ 1 le_rfl A ∧
        (Set.univ : Set M) = NaryHypermodule.smulSetN (m := m)
          (NaryHyper.singlePad (n := 2 - 1) {1} (A : Set G)) Set.univ := by
  let J : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
    Ideal.span {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)),
      MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}
  let R := MvPolynomial (Fin 2) (ZMod 2) ⧸ J
  let x₀ : DiscreteHyper R := ⟨Ideal.Quotient.mk J (MvPolynomial.X 0)⟩
  let x₁ : DiscreteHyper R := ⟨Ideal.Quotient.mk J (MvPolynomial.X 1)⟩
  let A : NaryHyperideal (DiscreteHyper R) m 2 := spanSingleton x₀
  let δ : HyperidealExpansion (DiscreteHyper R) m 2 :=
    { toFun := fun I ↦ I ⊔ A
      le_apply' := fun _ ↦ le_sup_left
      mono' := fun h ↦ sup_le_sup_right h _ }
  let _instM : NaryHypermodule (DiscreteHyper R) (DiscreteHyper (ZMod 1)) m 2 :=
    { smulN := fun _ _ ↦ {0}
      smulN_nonempty := fun _ _ ↦ Set.singleton_nonempty _
      smulN_haddN := fun _ _ ↦ by
        ext z
        simp [discreteHyper_zmod1_eq_zero z]
      haddN_smulN := fun _ _ u _ ↦ by
        ext z
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
        have hz0 : z = 0 := discreteHyper_zmod1_eq_zero z
        subst hz0
        constructor
        · rintro _
          obtain ⟨w, hw⟩ := CanonicalNaryHypergroup.haddN_nonempty
            (fun _ : Fin m ↦ (0 : DiscreteHyper (ZMod 1)))
          exact ⟨fun _ ↦ 0, fun _ ↦ rfl, (discreteHyper_zmod1_eq_zero w) ▸ hw⟩
        · rintro _
          obtain ⟨b, hb⟩ := CanonicalNaryHypergroup.haddN_nonempty u
          exact ⟨b, hb, rfl⟩
      nmul_smulN := fun _ _ _ ↦ by
        ext z
        simp [discreteHyper_zmod1_eq_zero z]
      smulN_zero_left := fun _ _ _ ↦ rfl }
  have hAne_bot : A ≠ ⊥ := by
    intro hbot
    have hx₀A : x₀ ∈ (⊥ : NaryHyperideal (DiscreteHyper R) m 2) :=
      hbot ▸ mem_spanSingleton_self x₀
    rw [mem_bot] at hx₀A
    have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg DiscreteHyper.val hx₀A)
    have hcoeff0 := coeff_eq_zero_of_mem_sqIdeal hmem (d := Finsupp.single 0 1)
      (fun h ↦ by have := h 0; simp at this)
      (fun h ↦ by have := h 1; simp at this)
      (fun h ↦ by have := h 1; simp at this)
    have hcoeff1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)).coeff
        (Finsupp.single 0 1) = 1 := by
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    rw [hcoeff0] at hcoeff1
    exact zero_ne_one hcoeff1
  have hAne_top : A ≠ ⊤ := by
    rw [ne_top_iff_one_notMem]
    rintro ⟨⟨r⟩, hr⟩
    rcases Ideal.Quotient.mk_surjective r with ⟨p, rfl⟩
    have hmk : Ideal.Quotient.mk J (1 - p * MvPolynomial.X 0) = 0 := by
      have hv := congrArg DiscreteHyper.val hr
      rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul, DiscreteHyper.val_one] at hv
      rw [map_sub, sub_eq_zero]
      simpa using hv.symm
    rw [Ideal.Quotient.eq_zero_iff_mem] at hmk
    have hcoeff0 := coeff_eq_zero_of_mem_sqIdeal hmk (d := 0)
      (fun h ↦ by have := h 0; simp at this)
      (fun h ↦ by have := h 0; simp at this)
      (fun h ↦ by have := h 1; simp at this)
    have hnot_le : ¬ Finsupp.single (0 : Fin 2) 1 ≤ 0 := fun h ↦ by
      have := h 0; simp at this
    have hsub : ((1 - p * MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))).coeff 0 =
        (1 : MvPolynomial (Fin 2) (ZMod 2)).coeff 0 -
          (p * MvPolynomial.X 0).coeff 0 :=
      map_sub (MvPolynomial.coeffAddMonoidHom 0) 1 (p * MvPolynomial.X 0)
    rw [hsub, MvPolynomial.one_def, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      MvPolynomial.X, MvPolynomial.coeff_mul_monomial', ite_eq_right hnot_le, sub_zero] at hcoeff0
    exact one_ne_zero hcoeff0
  have hSW : IsStronglyWeaklySAbsorbingDeltaZero δ 1 le_rfl A := by
    refine ⟨hAne_top, fun B ⟨v, hvB, hv0⟩ hBA ↦ ?_⟩
    have hunit : (1 : DiscreteHyper R) ∈ B 0 ∨ (1 : DiscreteHyper R) ∈ B 1 := by
      rcases zmod2_sq_ideal_eq_one_or_mem_span J rfl (v 0) with ⟨p₀, hp₀, hv₀⟩ | h10
      · rcases zmod2_sq_ideal_eq_one_or_mem_span J rfl (v 1) with ⟨p₁, hp₁, hv₁⟩ | h11
        · exfalso
          apply hv0
          apply DiscreteHyper.ext
          have hiter : (iterNmul (n := 2) 1 v).val = (v 0).val * (v 1).val := by
            rw [DiscreteHyper.iterNmul_eq]
            simp [List.ofFn_succ]
          rw [hiter, DiscreteHyper.val_zero, hv₀, hv₁, ← map_mul,
            Ideal.Quotient.eq_zero_iff_mem]
          exact mvPoly2_mul_mem_sqIdeal hp₀ hp₁
        · right
          have h := (B 1).nmulBin_mem_left (hvB 1) (v 1)
          rwa [h11] at h
      · left
        have h := (B 0).nmulBin_mem_left (hvB 0) (v 0)
        rwa [h10] at h
    rcases hunit with hB0 | hB1
    · right
      have hneI : ({⟨1, by decide⟩} : Finset (Fin (1 * (2 - 1) + 1))) ≠ prefixFinset 1 2 := by
        decide
      refine ⟨{⟨1, by decide⟩}, rfl, hneI, fun w hw ↦ ?_⟩
      rw [nmulFinset_singleton]
      have hprod : nmulBin (n := 2) (1 : DiscreteHyper R) (w 1) ∈ A := by
        have hmem := hBA (fun i ↦ if i = 0 then 1 else w 1) fun i ↦ by
          fin_cases i
          · exact hB0
          · exact hw 1
        have heq : iterNmul (n := 2) 1 (fun i ↦ if i = 0 then (1 : DiscreteHyper R) else w 1) =
            nmulBin (n := 2) 1 (w 1) := by
          apply DiscreteHyper.ext
          rw [DiscreteHyper.iterNmul_eq, DiscreteHyper.nmulBin_eq]
          simp [List.ofFn_succ]
        rwa [heq] at hmem
      rw [one_nmulBin] at hprod
      have hbot : δ ⊥ = A := bot_sup_eq A
      rw [hbot]
      exact hprod
    · left
      intro w hw
      have hpre : nmulFinset (n := 2) (prefixFinset 1 2) w = w 0 := by
        have hp : prefixFinset 1 2 = {0} := by
          ext i; fin_cases i <;> decide
        rw [hp, nmulFinset_singleton]
      rw [hpre]
      have hprod : nmulBin (n := 2) (w 0) (1 : DiscreteHyper R) ∈ A := by
        have hmem := hBA (fun i ↦ if i = 0 then w 0 else 1) fun i ↦ by
          fin_cases i
          · exact hw 0
          · exact hB1
        have heq : iterNmul (n := 2) 1 (fun i ↦ if i = 0 then w 0 else (1 : DiscreteHyper R)) =
            nmulBin (n := 2) (w 0) 1 := by
          apply DiscreteHyper.ext
          rw [DiscreteHyper.iterNmul_eq, DiscreteHyper.nmulBin_eq]
          simp [List.ofFn_succ]
        rwa [heq] at hmem
      rwa [nmulBin_one] at hprod
  have hnotS : ¬ IsSAbsorbingDeltaZero δ 1 le_rfl A := by
    intro hS
    let x : Fin (1 * (2 - 1) + 1) → DiscreteHyper R := fun _ ↦ x₁
    have hxprod : iterNmul (n := 2) 1 x ∈ A := by
      have h0 : iterNmul (n := 2) 1 x = 0 := by
        apply DiscreteHyper.ext
        rw [DiscreteHyper.iterNmul_eq]
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          DiscreteHyper.val_zero, x, x₁]
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← sq]
        exact Ideal.subset_span (Or.inr (Or.inr rfl))
      rw [h0]
      exact A.zero_mem
    have hx1_notA : x₁ ∉ A := by
      rintro ⟨⟨r⟩, hr⟩
      rcases Ideal.Quotient.mk_surjective r with ⟨p, rfl⟩
      have hmk : Ideal.Quotient.mk J (MvPolynomial.X 1 - p * MvPolynomial.X 0) = 0 := by
        have hv := congrArg DiscreteHyper.val hr
        rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul] at hv
        rw [map_sub, sub_eq_zero]
        simpa [x₁] using hv.symm
      rw [Ideal.Quotient.eq_zero_iff_mem] at hmk
      have hcoeff0 := coeff_eq_zero_of_mem_sqIdeal hmk (d := Finsupp.single 1 1)
        (fun h ↦ by have := h 0; simp at this)
        (fun h ↦ by have := h 0; simp at this)
        (fun h ↦ by have := h 1; simp at this)
      have hnot_le : ¬ Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 1 1 := fun h ↦ by
        have := h 0; simp at this
      have hsub : ((MvPolynomial.X 1 - p * MvPolynomial.X 0 :
          MvPolynomial (Fin 2) (ZMod 2))).coeff (Finsupp.single 1 1) =
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)).coeff (Finsupp.single 1 1) -
            (p * MvPolynomial.X 0).coeff (Finsupp.single 1 1) :=
        map_sub (MvPolynomial.coeffAddMonoidHom (Finsupp.single 1 1)) (MvPolynomial.X 1)
          (p * MvPolynomial.X 0)
      have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)).coeff
          (Finsupp.single 1 1) = 1 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      have hpX0 : (p * MvPolynomial.X 0).coeff (Finsupp.single 1 1) = 0 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial', ite_eq_right hnot_le]
      rw [hsub, hX1, hpX0, sub_zero] at hcoeff0
      exact one_ne_zero hcoeff0
    rcases hS.elim hxprod with hpre | ⟨I, hcard, _, hI⟩
    · have hp : prefixFinset 1 2 = {0} := by
        ext i; fin_cases i <;> decide
      rw [hp, nmulFinset_singleton] at hpre
      exact hx1_notA hpre
    · have hcard1 : I.card = 1 := by simpa using hcard
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hbot : δ ⊥ = A := bot_sup_eq A
      rw [nmulFinset_singleton, hbot] at hI
      exact hx1_notA hI
  have hM : (Set.univ : Set (DiscreteHyper (ZMod 1))) =
      NaryHypermodule.smulSetN (m := m)
        (NaryHyper.singlePad (n := 2 - 1) {1} (A : Set (DiscreteHyper R))) Set.univ := by
    ext z
    simp only [Set.mem_univ, NaryHypermodule.mem_smulSetN_iff, true_iff]
    refine ⟨fun _ ↦ 0, fun j ↦ ?_, 0, trivial, ?_⟩
    · simp [A.zero_mem]
    · exact Set.mem_singleton_iff.mpr (discreteHyper_zmod1_eq_zero z)
  exact ⟨DiscreteHyper R, inferInstance, δ, A, DiscreteHyper (ZMod 1), inferInstance,
    _instM, hAne_bot, hSW, hnotS, hM⟩

end NonVacuity

end Papers.arxiv_2405_01294

end
