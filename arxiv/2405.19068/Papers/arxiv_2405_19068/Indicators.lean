module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikhamoni Nath, Arpan Chandra Mazumder,
   Dhiren Kumar Basnet, "Primitive normal pairs with prescribed traces over finite fields",
   arXiv:2405.19068 (v1), https://arxiv.org/abs/2405.19068. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19068.Defs

import PaperLib.FieldTheory.Finite.PrimitiveNormalBasis
import PaperLib.FieldTheory.Finite.FrobeniusOrder.Counting
import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Characteristic Indicators for Primitive, Normal, and Prescribed-Trace Elements

This module proves the basic equivalences, canonical character representation, and characteristic
indicator formulas from Sections 1–2 of *Primitive normal pairs with prescribed traces over finite
fields* (`arXiv:2405.19068v1`):

1. **Primitive Normal Basis Theorem and basic equivalences**:
   `primitiveNormalBasis`, `InRqm.denom_natDegree_pos`, `InRqm.ne_zero`, `InRqm.num_ne_zero`,
   `isPrimitiveRoot_iff_isMFree`, and `isNormalElement_iff_isGFree`.
2. **Canonical additive character representation**: `canonAddChar_eq_exp` and
   `existsUnique_mulShift_canonAddChar`.
3. **Multiplicative $e$-free indicator $\rho_e$**: `eFreeChar_eq_indicator` for nonzero elements.
4. **Additive $g$-free indicator $\eta_g$ and erratum for the printed formula**: `not_literal_cfg`
   refutes the misprinted formula (`gFreeCharLiteral`) at $\mathbb{F}_4 / \mathbb{F}_2$, and
   `gFreeChar_eq_indicator` establishes the intended indicator identity for all
   $g \mid X^{[E : F]} - 1$ (including non-squarefree $g$).
5. **Prescribed-trace indicator $\tau_a$**: `traceChar_eq_indicator`.

## Main declarations

- `Papers.arxiv_2405_19068.primitiveNormalBasis`: Primitive Normal Basis Theorem.
- `Papers.arxiv_2405_19068.InRqm.denom_natDegree_pos`,
  `Papers.arxiv_2405_19068.InRqm.ne_zero`,
  `Papers.arxiv_2405_19068.InRqm.num_ne_zero`: non-degeneracy of $f \in \mathcal{R}_{q^m}^n$.
- `Papers.arxiv_2405_19068.isPrimitiveRoot_iff_isMFree`,
  `Papers.arxiv_2405_19068.isNormalElement_iff_isGFree`: $(q^m-1)$-free and $(X^m-1)$-free
  characterizations.
- `Papers.arxiv_2405_19068.canonAddChar_eq_exp`,
  `Papers.arxiv_2405_19068.existsUnique_mulShift_canonAddChar`: exponential formula and
  multiplicative-shift parametrization of additive characters.
- `Papers.arxiv_2405_19068.eFreeChar_eq_indicator`: indicator formula for $\rho_e$.
- `Papers.arxiv_2405_19068.not_literal_cfg`: counterexample to the literal printed $\eta_g$.
- `Papers.arxiv_2405_19068.gFreeChar_eq_indicator`: indicator formula for repaired $\eta_g$.
- `Papers.arxiv_2405_19068.traceChar_eq_indicator`: indicator formula for $\tau_a$.

## Axiom usage

All declarations in this module—including `Papers.arxiv_2405_19068.primitiveNormalBasis`
(via the unconditional theorem `FiniteField.exists_isPrimitiveRoot_and_isNormalElement`)—use only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `main.tex` (`arXiv:2405.19068v1`):
  * Section 1 Primitive Normal Basis Theorem (`main.tex:85-86`): `primitiveNormalBasis`.
  * Section 1 denominator degree remark (`main.tex:104`): `InRqm.denom_natDegree_pos`,
    `InRqm.ne_zero`, `InRqm.num_ne_zero`.
  * Section 2 canonical additive character (`main.tex:133`): `canonAddChar_eq_exp`,
    `existsUnique_mulShift_canonAddChar`.
  * Section 2 characterizations and indicators (`main.tex:140-173`):
    `isPrimitiveRoot_iff_isMFree`, `isNormalElement_iff_isGFree`, `eFreeChar_eq_indicator`,
    `not_literal_cfg`, `gFreeChar_eq_indicator`, `traceChar_eq_indicator`.

## Formalization Notes

* Equation `\label{cfg}` (`main.tex:159`) prints $\mu'(g)/\Phi(g)$ inside the sum over $h \mid g$;
  `not_literal_cfg` refutes the literal print at $\mathbb{F}_4 / \mathbb{F}_2$, and
  `gFreeChar_eq_indicator` proves the repaired formula (`gFreeChar`). Documented in
  `Papers/arxiv_2405_19068/README.md` (`## Formalization Notes`).
-/

public section

open Polynomial PaperLib.Polynomial

namespace Papers.arxiv_2405_19068

/-! ### 1. Primitive Normal Basis Theorem and Basic Equivalences -/

section BasicResults

attribute [local instance] ZMod.algebra

/-- **Primitive Normal Basis Theorem**: every finite field extension $E / F$ admits an element
that is simultaneously primitive in $E^\times$ and normal over $F$. -/
theorem primitiveNormalBasis {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] :
    ∃ ε : E, IsPrimitiveRoot ε (Nat.card E - 1) ∧ FiniteField.IsNormalElement F ε :=
  PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement F E

/-- Every rational function $f \in \mathcal{R}_{q^m}^n$ has strictly positive denominator
degree. -/
theorem InRqm.denom_natDegree_pos {E : Type*} [Field E] {n : ℕ} {f : RatFunc E}
    (hf : InRqm n f) : 0 < f.denom.natDegree := by
  rcases (inRqm_iff.mp hf).2.2 with ⟨g, _, hg_irr, r, hr_pos, hdvd, _, _⟩
  have hg_dvd : g ∣ f.denom := (pow_one g ▸ pow_dvd_pow g hr_pos).trans hdvd
  have hg_deg : 0 < g.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg_irr)
  exact lt_of_lt_of_le hg_deg (natDegree_le_of_dvd hg_dvd (RatFunc.denom_ne_zero f))

/-- Every rational function $f \in \mathcal{R}_{q^m}^n$ is nonzero (`f ≠ 0`). -/
theorem InRqm.ne_zero {E : Type*} [Field E] {n : ℕ} {f : RatFunc E} (hf : InRqm n f) :
    f ≠ 0 := by
  intro h0
  have hpos := hf.denom_natDegree_pos
  rw [h0, RatFunc.denom_zero, natDegree_one] at hpos
  omega

/-- Every rational function $f \in \mathcal{R}_{q^m}^n$ has nonzero numerator (`f.num ≠ 0`). -/
theorem InRqm.num_ne_zero {E : Type*} [Field E] {n : ℕ} {f : RatFunc E} (hf : InRqm n f) :
    f.num ≠ 0 :=
  RatFunc.num_ne_zero hf.ne_zero

/-- An element of a finite field $E$ is primitive iff it is multiplicatively $(|E| - 1)$-free. -/
theorem isPrimitiveRoot_iff_isMFree {E : Type*} [Field E] [Finite E] {ε : E} :
    IsPrimitiveRoot ε (Nat.card E - 1) ↔ PaperLib.FiniteField.IsMFree (Nat.card E - 1) ε :=
  PaperLib.FiniteField.isPrimitiveRoot_card_sub_one_iff_isMFree

/-- An element of $E / F$ is normal over $F$ iff it is additively $(X^{[E : F]} - 1)$-free over
$F$. -/
theorem isNormalElement_iff_isGFree (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ε : E} :
    FiniteField.IsNormalElement F ε ↔
      PaperLib.FiniteField.IsGFree F (X ^ Module.finrank F E - 1) ε :=
  (PaperLib.FiniteField.isGFree_X_pow_finrank_sub_one_iff_isNormalElement F).symm

/-- Explicit exponential formula $\bar{\psi}(x) = e^{2\pi i\,\mathrm{Tr}_{F/\mathbb{F}_p}(x)/p}$
for the canonical additive character on a field $F$ of characteristic $p$. -/
theorem canonAddChar_eq_exp (p : ℕ) [NeZero p] {F : Type*} [Field F] [CharP F p] (x : F) :
    canonAddChar p F x =
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F x).val : ℂ) / p) := by
  rw [canonAddChar_def]
  exact FiniteField.traceAddChar_eq_exp p x

/-- Every additive character $\psi \in \widehat{F}$ of a finite field of prime characteristic $p$
has the form $\beta \mapsto \bar{\psi}(\alpha \beta)$ for a unique $\alpha \in F$. -/
theorem existsUnique_mulShift_canonAddChar (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Finite F] [CharP F p] (ψ : AddChar F ℂ) :
    ∃! α : F, ψ = (canonAddChar p F).mulShift α ∧ (α ≠ 0 ↔ ψ ≠ 1) := by
  rw [canonAddChar_def]
  exact ExponentialSum.existsUnique_mulShift_traceAddChar_eq p ψ

end BasicResults

/-! ### 2. Multiplicative $e$-Free Indicator $\rho_e$ -/

section EFreeIndicator

private noncomputable def mulCharOrderSum (E : Type*) [Field E] [Finite E]
    (d : ℕ) (x : E) : ℂ := by
  classical
  let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
  exact ∑ χ : MulChar E ℂ with orderOf χ = d, χ x

private noncomputable def eFreeWeight {E : Type*} [Field E] [Finite E] (x : E) (d : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) * mulCharOrderSum E d x

private lemma sum_mulChar_orderOf_eq_mul_of_coprime {E : Type*} [Field E] [Finite E]
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hcop : Nat.Coprime d₁ d₂) (x : E) :
    mulCharOrderSum E (d₁ * d₂) x = mulCharOrderSum E d₁ x * mulCharOrderSum E d₂ x := by
  classical
  let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
  rw [mulCharOrderSum, mulCharOrderSum, mulCharOrderSum]
  let S₁ := Finset.univ.filter (fun χ : MulChar E ℂ ↦ orderOf χ = d₁)
  let S₂ := Finset.univ.filter (fun χ : MulChar E ℂ ↦ orderOf χ = d₂)
  let S₁₂ := Finset.univ.filter (fun χ : MulChar E ℂ ↦ orderOf χ = d₁ * d₂)
  have hbez : (d₁ : ℤ) * Nat.gcdA d₁ d₂ + (d₂ : ℤ) * Nat.gcdB d₁ d₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab d₁ d₂
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  have hbij : Finset.sum S₁₂ (fun χ ↦ χ x) =
      Finset.sum (S₁ ×ˢ S₂) (fun p ↦ (p.1 * p.2) x) := by
    refine (Finset.sum_nbij' (fun p : MulChar E ℂ × MulChar E ℂ ↦ p.1 * p.2)
      (fun χ : MulChar E ℂ ↦
        (χ ^ (Nat.gcdB d₁ d₂ * (d₂ : ℤ)), χ ^ (Nat.gcdA d₁ d₂ * (d₁ : ℤ))))
      ?_ ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have h1 : orderOf p.1 = d₁ := (Finset.mem_filter.mp hp₁).2
      have h2 : orderOf p.2 = d₂ := (Finset.mem_filter.mp hp₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← h1, ← h2]
      exact (Commute.all p.1 p.2).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [h1, h2])
    · intro χ hχ
      have hord : orderOf χ = d₁ * d₂ := (Finset.mem_filter.mp hχ).2
      set χ₁ := χ ^ (Nat.gcdB d₁ d₂ * (d₂ : ℤ))
      set χ₂ := χ ^ (Nat.gcdA d₁ d₂ * (d₁ : ℤ))
      have hpow₁ : χ₁ ^ d₁ = 1 := by
        rw [← zpow_natCast, ← zpow_mul,
          show Nat.gcdB d₁ d₂ * (d₂ : ℤ) * (d₁ : ℤ) =
            ((d₁ * d₂ : ℕ) : ℤ) * Nat.gcdB d₁ d₂ by push_cast; ring,
          zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
      have hpow₂ : χ₂ ^ d₂ = 1 := by
        rw [← zpow_natCast, ← zpow_mul,
          show Nat.gcdA d₁ d₂ * (d₁ : ℤ) * (d₂ : ℤ) =
            ((d₁ * d₂ : ℕ) : ℤ) * Nat.gcdA d₁ d₂ by push_cast; ring,
          zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
      have hmul_eq : χ₁ * χ₂ = χ := by
        rw [← zpow_add, show Nat.gcdB d₁ d₂ * (d₂ : ℤ) + Nat.gcdA d₁ d₂ * (d₁ : ℤ) = 1 by
          linarith, zpow_one]
      have hord₁ : orderOf χ₁ = d₁ := by
        refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow₁) ?_
        have hdvd := orderOf_dvd_of_pow_eq_one (show χ ^ (orderOf χ₁ * d₂) = 1 by
          rw [← hmul_eq, mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, mul_comm,
            pow_mul, hpow₂, one_pow])
        rw [hord] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_right hd₂ hdvd
      have hord₂ : orderOf χ₂ = d₂ := by
        refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow₂) ?_
        have hdvd := orderOf_dvd_of_pow_eq_one (show χ ^ (d₁ * orderOf χ₂) = 1 by
          rw [← hmul_eq, mul_pow, pow_mul, hpow₁, one_pow, one_mul, mul_comm,
            pow_mul, pow_orderOf_eq_one, one_pow])
        rw [hord] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hd₁ hdvd
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord₂⟩⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have hp1_pow : p.1 ^ (d₁ : ℤ) = 1 := by
        rw [zpow_natCast, ← (Finset.mem_filter.mp hp₁).2, pow_orderOf_eq_one]
      have hp2_pow : p.2 ^ (d₂ : ℤ) = 1 := by
        rw [zpow_natCast, ← (Finset.mem_filter.mp hp₂).2, pow_orderOf_eq_one]
      have hfst : (p.1 * p.2) ^ (Nat.gcdB d₁ d₂ * (d₂ : ℤ)) = p.1 := by
        have hp2' : p.2 ^ (Nat.gcdB d₁ d₂ * (d₂ : ℤ)) = 1 := by
          rw [mul_comm, zpow_mul, hp2_pow, one_zpow]
        have hp1_kill : p.1 ^ (Nat.gcdA d₁ d₂ * (d₁ : ℤ)) = 1 := by
          rw [mul_comm, zpow_mul, hp1_pow, one_zpow]
        have hp1' : p.1 ^ (Nat.gcdB d₁ d₂ * (d₂ : ℤ)) = p.1 := by
          rw [show Nat.gcdB d₁ d₂ * (d₂ : ℤ) = 1 - Nat.gcdA d₁ d₂ * (d₁ : ℤ) by linarith,
            zpow_sub, zpow_one, hp1_kill, inv_one, mul_one]
        rw [mul_zpow, hp1', hp2', mul_one]
      have hsnd : (p.1 * p.2) ^ (Nat.gcdA d₁ d₂ * (d₁ : ℤ)) = p.2 := by
        have hp1' : p.1 ^ (Nat.gcdA d₁ d₂ * (d₁ : ℤ)) = 1 := by
          rw [mul_comm, zpow_mul, hp1_pow, one_zpow]
        have hp2_kill : p.2 ^ (Nat.gcdB d₁ d₂ * (d₂ : ℤ)) = 1 := by
          rw [mul_comm, zpow_mul, hp2_pow, one_zpow]
        have hp2' : p.2 ^ (Nat.gcdA d₁ d₂ * (d₁ : ℤ)) = p.2 := by
          rw [show Nat.gcdA d₁ d₂ * (d₁ : ℤ) = 1 - Nat.gcdB d₁ d₂ * (d₂ : ℤ) by linarith,
            zpow_sub, zpow_one, hp2_kill, inv_one, mul_one]
        rw [mul_zpow, hp1', hp2', one_mul]
      exact Prod.ext hfst hsnd
    · intro χ _
      rw [← zpow_add,
        show Nat.gcdB d₁ d₂ * (d₂ : ℤ) + Nat.gcdA d₁ d₂ * (d₁ : ℤ) = 1 by linarith, zpow_one]
    · intro _ _; rfl
  change Finset.sum S₁₂ (fun χ ↦ χ x) = Finset.sum S₁ (fun χ ↦ χ x) * Finset.sum S₂ (fun χ ↦ χ x)
  rw [hbij, Finset.sum_product]
  simp_rw [MulChar.mul_apply, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma eFreeWeight_prod {E : Type*} [Field E] [Finite E] {x : E} (hx : x ≠ 0)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    eFreeWeight x (∏ p ∈ A, p) = ∏ p ∈ A, eFreeWeight x p := by
  classical
  let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, eFreeWeight]
    have hsum1 : mulCharOrderSum E 1 x = 1 := by
      rw [mulCharOrderSum]
      have hset : Finset.univ.filter (fun χ : MulChar E ℂ ↦ orderOf χ = 1) = {1} := by
        ext χ
        simp [orderOf_eq_one_iff]
      convert (Finset.sum_singleton (f := fun χ : MulChar E ℂ ↦ χ x) 1).trans
        (MulChar.one_apply (isUnit_iff_ne_zero.mpr hx))
    rw [hsum1, ArithmeticFunction.moebius_apply_one, Nat.totient_one]
    norm_num
  | insert p A hpA ih =>
    have hp : p.Prime := hA p (Finset.mem_insert_self p A)
    have hA' : ∀ q ∈ A, q.Prime := fun q hq ↦ hA q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ A, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqA, hq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp hdvd
      exact hpA ((Nat.prime_dvd_prime_iff_eq hp (hA' q hqA)).mp hq ▸ hqA)
    have hprod_pos : 0 < ∏ q ∈ A, q := Finset.prod_pos fun q hq ↦ (hA' q hq).pos
    conv_lhs => rw [Finset.prod_insert hpA]
    conv_rhs => rw [Finset.prod_insert hpA, ← ih hA']
    simp only [eFreeWeight]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Nat.totient_mul hcop, sum_mulChar_orderOf_eq_mul_of_coprime hp.pos hprod_pos hcop x]
    push_cast
    ring

/-- Characteristic indicator identity for $\rho_e$: at every nonzero $x \in E$ and divisor
$e \mid (|E| - 1)$, `eFreeChar E e x` equals $1$ if $x$ is $e$-free and $0$ otherwise. -/
theorem eFreeChar_eq_indicator {E : Type*} [Field E] [Fintype E] {e : ℕ}
    (he : e ∣ Nat.card E - 1) {x : E} (hx : x ≠ 0)
    [Decidable (PaperLib.FiniteField.IsMFree e x)] :
    eFreeChar E e x = if PaperLib.FiniteField.IsMFree e x then 1 else 0 := by
  classical
  have hN_pos : 0 < Nat.card E - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hN_pos
  have he_eq : eFreeChar E e x = (theta e : ℂ) * ∑ d ∈ e.divisors, eFreeWeight x d := by
    let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
    rw [eFreeChar_def]
    refine congrArg ((theta e : ℂ) * ·) (Finset.sum_congr rfl fun d _ ↦ ?_)
    simp only [eFreeWeight, mulCharOrderSum]
    refine congrArg _ ?_
    refine (Finset.sum_congr ?_ fun χ _ ↦ mulCharExt_of_ne_zero χ hx)
    ext χ; simp
  have hsum_sqf :
      ∑ d ∈ e.divisors, eFreeWeight x d = ∑ d ∈ e.divisors.filter Squarefree, eFreeWeight x d := by
    rw [← Finset.sum_filter_add_sum_filter_not e.divisors Squarefree]
    have hzero : ∑ d ∈ e.divisors.filter (fun d ↦ ¬ Squarefree d), eFreeWeight x d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp [eFreeWeight,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree (Finset.mem_filter.mp hd).2]
    rw [hzero, add_zero]
  have hpowerset :
      ∑ d ∈ e.divisors.filter Squarefree, eFreeWeight x d =
        ∑ A ∈ e.primeFactors.powerset, eFreeWeight x (∏ p ∈ A, p) := by
    refine (Finset.sum_nbij (fun A : Finset ℕ ↦ ∏ p ∈ A, p) ?_ ?_ ?_ ?_).symm
    · intro A hA
      have hA_sub : A ⊆ e.primeFactors := Finset.mem_powerset.mp hA
      have hA_prime : ∀ p ∈ A, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hA_sub hp)
      have hdvd_e : ∏ p ∈ A, p ∣ e := by
        clear hA
        induction A using Finset.induction_on with
        | empty => simp
        | insert p A hpA ih =>
          have hp := hA_prime p (Finset.mem_insert_self p A)
          have hA' : ∀ q ∈ A, q.Prime := fun q hq ↦ hA_prime q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ A, q) := by
            rw [hp.coprime_iff_not_dvd]
            intro hdvd
            obtain ⟨q, hqA, hq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp hdvd
            exact hpA ((Nat.prime_dvd_prime_iff_eq hp (hA' q hqA)).mp hq ▸ hqA)
          rw [Finset.prod_insert hpA]
          exact hcop.mul_dvd_of_dvd_of_dvd
            (Nat.dvd_of_mem_primeFactors (hA_sub (Finset.mem_insert_self p A)))
            (ih (fun q hq ↦ hA_sub (Finset.mem_insert_of_mem hq)) hA')
      have hsqf : Squarefree (∏ p ∈ A, p) :=
        (Nat.squarefree_prod_primeFactors e).squarefree_of_dvd
          (Finset.prod_dvd_prod_of_subset A e.primeFactors id hA_sub)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_e, he_pos.ne'⟩, hsqf⟩
    · intro A hA B hB hAB
      dsimp only at hAB
      have hAp : ∀ p ∈ A, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
      have hBp : ∀ p ∈ B, p.Prime := fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hB hp)
      rw [← Nat.primeFactors_prod hAp, ← Nat.primeFactors_prod hBp, hAB]
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sqf⟩
      exact ⟨d.primeFactors, Finset.mem_powerset.mpr
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd_div) he_pos.ne'),
        Nat.prod_primeFactors_of_squarefree hd_sqf⟩
    · intro _ _; rfl
  have hprod_sum :
      ∑ A ∈ e.primeFactors.powerset, eFreeWeight x (∏ p ∈ A, p) =
        ∏ p ∈ e.primeFactors, (1 + eFreeWeight x p) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun A hA ↦ eFreeWeight_prod hx A fun p hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
  have htheta : (theta e : ℂ) = ∏ p ∈ e.primeFactors, ((p - 1 : ℂ) / (p : ℂ)) := by
    have htot := Nat.totient_eq_div_primeFactors_mul e
    have hdvd_prod : ∏ p ∈ e.primeFactors, p ∣ e := Nat.prod_primeFactors_dvd e
    have hpos_prod : 0 < ∏ p ∈ e.primeFactors, p :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
    have hreal : theta e = ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) / (p : ℝ) := by
      have hpr_ne_nat : ((∏ p ∈ e.primeFactors, p : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hpos_prod.ne'
      rw [theta_def, htot, Nat.cast_mul, Nat.cast_div hdvd_prod hpr_ne_nat,
        Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
      have he_ne : (e : ℝ) ≠ 0 := by positivity
      have hpr_ne : (∏ x ∈ e.primeFactors, (x : ℝ)) ≠ 0 := by simpa [Nat.cast_prod] using hpr_ne_nat
      have hsub : ∏ x ∈ e.primeFactors, ((x - 1 : ℕ) : ℝ) =
          ∏ x ∈ e.primeFactors, ((x : ℝ) - 1) :=
        Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      rw [hsub]
      field_simp
    have hcast : (theta e : ℂ) = ↑(∏ p ∈ e.primeFactors, ((p : ℝ) - 1) / (p : ℝ)) :=
      congrArg Complex.ofReal hreal
    rw [hcast, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by push_cast; rfl
  have hfactor : ∀ p ∈ e.primeFactors,
      ((p - 1 : ℂ) / (p : ℂ)) * (1 + eFreeWeight x p) =
        if (∃ β : E, β ^ p = x) then (0 : ℂ) else 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_N : p ∣ Nat.card E - 1 := (Nat.dvd_of_mem_primeFactors hp).trans he
    have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Eˣ) :=
      MulChar.hasEnoughRootsOfUnity_complex (Monoid.exponent Eˣ)
    have hsum_torsion :
        (∑ χ ∈ MulChar.torsionFinset E ℂ p, χ x) = 1 + mulCharOrderSum E p x := by
      let _ : Fintype (MulChar E ℂ) := Fintype.ofFinite _
      have hsub : MulChar.torsionFinset E ℂ p =
          insert 1 (Finset.univ.filter (fun χ : MulChar E ℂ ↦ orderOf χ = p)) := by
        ext χ
        rw [Finset.mem_insert, Finset.mem_filter, MulChar.mem_torsionFinset,
          ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_prime hp_prime, orderOf_eq_one_iff]
        simp
      have h1_not_mem : (1 : MulChar E ℂ) ∉
          Finset.univ.filter (fun χ : MulChar E ℂ ↦ orderOf χ = p) := by
        simp [hp_prime.ne_one.symm]
      rw [hsub, Finset.sum_insert h1_not_mem, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),
        mulCharOrderSum]
    have hsum_eval :
        (∑ χ ∈ MulChar.torsionFinset E ℂ p, χ x) =
          if (∃ β : E, β ^ p = x) then (p : ℂ) else 0 := by
      let u : Eˣ := Units.mk0 x hx
      have htu := MulChar.sum_torsionFinset_unit (M := E) (R := ℂ) p u
      rw [MulChar.card_torsionFinset_complex, ← Nat.card_eq_fintype_card,
        Nat.gcd_eq_left hp_dvd_N] at htu
      have heqv : (∃ v : Eˣ, v ^ p = u) ↔ ∃ β : E, β ^ p = x := by
        constructor
        · rintro ⟨v, hv⟩; exact ⟨(v : E), congrArg Units.val hv⟩
        · rintro ⟨β, hβ⟩
          have hβ0 : β ≠ 0 := fun h0 ↦ hx (by rw [← hβ, h0, zero_pow hp_prime.ne_zero])
          refine ⟨Units.mk0 β hβ0, Units.ext ?_⟩
          simpa [u, Units.val_pow_eq_pow_val] using hβ
      change (∑ χ ∈ MulChar.torsionFinset E ℂ p, χ (u : E)) = _ at htu
      rw [show (u : E) = x from rfl] at htu
      rw [htu]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (heqv.mp h1) h2
      · exact absurd (heqv.mpr h2) h1
      · rfl
    have hT : mulCharOrderSum E p x = (if (∃ β : E, β ^ p = x) then (p : ℂ) else 0) - 1 :=
      eq_sub_of_add_eq' (hsum_torsion.symm.trans hsum_eval)
    have hp_sub_ne : (p - 1 : ℂ) ≠ 0 := by
      intro h0
      have h1 : (p : ℂ) = ((1 : ℕ) : ℂ) := by simpa using sub_eq_zero.mp h0
      exact hp_prime.ne_one (Nat.cast_injective h1)
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hw_p : eFreeWeight x p =
        (-1 / (p - 1 : ℂ)) * ((if (∃ β : E, β ^ p = x) then (p : ℂ) else 0) - 1) := by
      rw [eFreeWeight, ArithmeticFunction.moebius_apply_prime hp_prime,
        Nat.totient_prime hp_prime, hT]
      push_cast [Nat.cast_sub hp_prime.one_le]
      rfl
    rw [hw_p]
    split_ifs with h
    · have hcancel : (-1 / (p - 1 : ℂ)) * ((p : ℂ) - 1) = -1 := by field_simp
      rw [hcancel, add_neg_cancel, mul_zero]
    · field_simp; ring
  have hmfree_iff : PaperLib.FiniteField.IsMFree e x ↔
      ∀ p ∈ e.primeFactors, ¬ ∃ β : E, β ^ p = x := by
    rw [PaperLib.FiniteField.isMFree_iff]
    constructor
    · rintro ⟨_, _, hfree⟩ p hp ⟨β, hβ⟩
      exact (Nat.prime_of_mem_primeFactors hp).ne_one
        (hfree p (Nat.dvd_of_mem_primeFactors hp) β hβ)
    · intro hno
      refine ⟨hx, he, fun d hd β hβ ↦ ?_⟩
      by_contra hd1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      refine hno p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, he_pos.ne'⟩) ⟨β ^ (d / p), ?_⟩
      rw [← pow_mul, Nat.div_mul_cancel hpd, hβ]
  calc eFreeChar E e x
      = (theta e : ℂ) * ∑ d ∈ e.divisors, eFreeWeight x d := he_eq
    _ = (theta e : ℂ) * ∏ p ∈ e.primeFactors, (1 + eFreeWeight x p) := by
        rw [hsum_sqf, hpowerset, hprod_sum]
    _ = ∏ p ∈ e.primeFactors, ((p - 1 : ℂ) / (p : ℂ)) * (1 + eFreeWeight x p) := by
        rw [htheta, ← Finset.prod_mul_distrib]
    _ = ∏ p ∈ e.primeFactors, if (∃ β : E, β ^ p = x) then (0 : ℂ) else 1 :=
        Finset.prod_congr rfl hfactor
    _ = if PaperLib.FiniteField.IsMFree e x then 1 else 0 := by
        by_cases hm : PaperLib.FiniteField.IsMFree e x
        · rw [ite_eq_left hm]
          have hall := hmfree_iff.mp hm
          exact Finset.prod_eq_one fun p hp ↦ ite_eq_right (hall p hp)
        · rw [ite_eq_right hm]
          have hnot : ¬ ∀ p ∈ e.primeFactors, ¬ ∃ β : E, β ^ p = x := mt hmfree_iff.mpr hm
          push Not at hnot
          obtain ⟨p, hp, hex⟩ := hnot
          exact Finset.prod_eq_zero hp (ite_eq_left hex)

end EFreeIndicator

/-! ### 3. Additive $g$-Free Indicator $\eta_g$ and Erratum for the Printed Formula -/

section GFreeIndicator

/-- Refutes the literal printed formula `gFreeCharLiteral` (where $\mu'(g)/\Phi(g)$ appears inside
the sum over $h \mid g$ instead of $\mu'(h)/\Phi(h)$), witnessed at $F = \mathbb{F}_2$,
$E = \mathbb{F}_4$, and $g = X^2 - 1$. -/
theorem not_literal_cfg :
    ¬ ∀ (F : Type) [Field F] [Fintype F] (E : Type) [Field E] [Fintype E] [Algebra F E]
      (g : F[X]), g ∣ X ^ Module.finrank F E - 1 →
        ∀ (x : E) [Decidable (PaperLib.FiniteField.IsGFree F g x)],
          gFreeCharLiteral F g x = if PaperLib.FiniteField.IsGFree F g x then 1 else 0 := by
  classical
  intro hall
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨α, hα⟩ := PaperLib.FiniteField.exists_isGFree_X_sq_sub_one_galoisField_two_two
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  have hdvd : (X ^ 2 - 1 : (ZMod 2)[X]) ∣
      X ^ Module.finrank (ZMod 2) (GaloisField 2 2) - 1 := by rw [hfin]
  have heq := hall (ZMod 2) (GaloisField 2 2) (X ^ 2 - 1 : (ZMod 2)[X]) hdvd α
  rw [ite_eq_left hα] at heq
  have hsq : (X ^ 2 - 1 : (ZMod 2)[X]) = (X + 1) ^ 2 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [show (2 : (ZMod 2)[X]) = C 2 from rfl, show (2 : ZMod 2) = 0 from by decide, map_zero]
    linear_combination -(X + 1) * h2
  have hnsqf : ¬ Squarefree (X ^ 2 - 1 : (ZMod 2)[X]) := by
    intro hsqf
    rw [hsq, sq] at hsqf
    have hunit : IsUnit (X + 1 : (ZMod 2)[X]) := hsqf (X + 1) dvd_rfl
    have hdeg0 := natDegree_eq_zero_of_isUnit hunit
    have hdeg1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := natDegree_X_add_C 1
    omega
  have hmob : polyMoebius (X ^ 2 - 1 : (ZMod 2)[X]) = 0 := by
    rw [polyMoebius_def]
    simp [hnsqf]
  have hzero : gFreeCharLiteral (ZMod 2) (X ^ 2 - 1 : (ZMod 2)[X]) α = 0 := by
    rw [gFreeCharLiteral_def, hmob]
    simp
  rw [hzero] at heq
  exact zero_ne_one heq

private noncomputable def polySmul (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f : F[X]) (ψ : AddChar E ℂ) : AddChar E ℂ :=
  ψ.compAddMonoidHom (Polynomial.aeval (FiniteField.frobeniusLinearMap F E) f).toAddMonoidHom

private lemma polySmul_apply (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f : F[X]) (ψ : AddChar E ℂ) (β : E) :
    polySmul F f ψ β = ψ (Polynomial.aeval (FiniteField.frobeniusLinearMap F E) f β) :=
  rfl

private lemma polySmul_one (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (ψ : AddChar E ℂ) :
    polySmul F 1 ψ = ψ := by
  ext β; simp [polySmul_apply]

private lemma polySmul_one_right (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f : F[X]) :
    polySmul F f (1 : AddChar E ℂ) = 1 := by
  ext β; simp [polySmul_apply]

private lemma polySmul_mul (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f₁ f₂ : F[X]) (ψ : AddChar E ℂ) :
    polySmul F (f₁ * f₂) ψ = polySmul F f₁ (polySmul F f₂ ψ) := by
  ext β; simp [polySmul_apply, mul_comm f₁ f₂, map_mul]

private lemma polySmul_add (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f₁ f₂ : F[X]) (ψ : AddChar E ℂ) :
    polySmul F (f₁ + f₂) ψ = polySmul F f₁ ψ * polySmul F f₂ ψ := by
  ext β; simp [polySmul_apply, map_add, LinearMap.add_apply, AddChar.map_add_eq_mul]

private lemma polySmul_mul_right (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (f : F[X]) (ψ₁ ψ₂ : AddChar E ℂ) :
    polySmul F f (ψ₁ * ψ₂) = polySmul F f ψ₁ * polySmul F f ψ₂ := by
  ext β; simp [polySmul_apply]

private lemma polySmul_eq_one_iff (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {f : F[X]} {ψ : AddChar E ℂ} :
    polySmul F f ψ = 1 ↔ charFqOrder F ψ ∣ f := by
  rw [AddChar.ext_iff, charFqOrder_dvd_iff]; rfl

private noncomputable def addCharOrderSum (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (h : F[X]) (x : E) : ℂ := by
  classical
  let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
  exact ∑ ψ : AddChar E ℂ with charFqOrder F ψ = h, ψ x

private noncomputable def gFreeWeight (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x : E) (h : F[X]) : ℂ :=
  ((polyMoebius h : ℂ) / (eulerTotient h : ℂ)) * addCharOrderSum F h x

private lemma sum_addChar_charFqOrder_eq_mul_of_isCoprime (F : Type*) {E : Type*} [Field F]
    [Fintype F] [Field E] [Finite E] [Algebra F E] {h₁ h₂ : F[X]}
    (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) (hcop : IsCoprime h₁ h₂) (x : E) :
    addCharOrderSum F (h₁ * h₂) x = addCharOrderSum F h₁ x * addCharOrderSum F h₂ x := by
  classical
  let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
  rw [addCharOrderSum, addCharOrderSum, addCharOrderSum]
  have ⟨u, v, huv⟩ := hcop
  let S₁ := Finset.univ.filter (fun ψ : AddChar E ℂ ↦ charFqOrder F ψ = h₁)
  let S₂ := Finset.univ.filter (fun ψ : AddChar E ℂ ↦ charFqOrder F ψ = h₂)
  let S₁₂ := Finset.univ.filter (fun ψ : AddChar E ℂ ↦ charFqOrder F ψ = h₁ * h₂)
  have hbij : Finset.sum S₁₂ (fun ψ ↦ ψ x) =
      Finset.sum (S₁ ×ˢ S₂) (fun p ↦ (p.1 * p.2) x) := by
    refine (Finset.sum_nbij' (fun p : AddChar E ℂ × AddChar E ℂ ↦ p.1 * p.2)
      (fun ψ : AddChar E ℂ ↦ (polySmul F (v * h₂) ψ, polySmul F (u * h₁) ψ))
      ?_ ?_ ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have hord₁ : charFqOrder F p.1 = h₁ := (Finset.mem_filter.mp hp₁).2
      have hord₂ : charFqOrder F p.2 = h₂ := (Finset.mem_filter.mp hp₂).2
      have hk₁ : polySmul F h₁ p.1 = 1 := (polySmul_eq_one_iff F).mpr (hord₁ ▸ dvd_rfl)
      have hk₂ : polySmul F h₂ p.2 = 1 := (polySmul_eq_one_iff F).mpr (hord₂ ▸ dvd_rfl)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply eq_of_monic_of_associated (charFqOrder_monic F (p.1 * p.2)) (hm₁.mul hm₂)
      refine associated_of_dvd_dvd ?_ ?_
      · rw [← polySmul_eq_one_iff F, polySmul_mul_right, mul_comm h₁ h₂, polySmul_mul,
          hk₁, mul_comm h₂ h₁, polySmul_mul, hk₂, polySmul_one_right, polySmul_one_right, one_mul]
      · refine hcop.mul_dvd ?_ ?_
        · have h1 : polySmul F (h₂ * charFqOrder F (p.1 * p.2)) (p.1 * p.2) = 1 :=
            (polySmul_eq_one_iff F).mpr (dvd_mul_left _ _)
          have hp2_z : polySmul F (h₂ * charFqOrder F (p.1 * p.2)) p.2 = 1 := by
            rw [mul_comm, polySmul_mul, hk₂, polySmul_one_right]
          rw [polySmul_mul_right, hp2_z, mul_one, polySmul_eq_one_iff F, hord₁] at h1
          exact hcop.dvd_of_dvd_mul_left h1
        · have h1 : polySmul F (h₁ * charFqOrder F (p.1 * p.2)) (p.1 * p.2) = 1 :=
            (polySmul_eq_one_iff F).mpr (dvd_mul_left _ _)
          have hp1_z : polySmul F (h₁ * charFqOrder F (p.1 * p.2)) p.1 = 1 := by
            rw [mul_comm, polySmul_mul, hk₁, polySmul_one_right]
          rw [polySmul_mul_right, hp1_z, one_mul, polySmul_eq_one_iff F, hord₂] at h1
          exact hcop.symm.dvd_of_dvd_mul_left h1
    · intro ψ hψ
      have hord : charFqOrder F ψ = h₁ * h₂ := (Finset.mem_filter.mp hψ).2
      have hk : polySmul F (h₁ * h₂) ψ = 1 := (polySmul_eq_one_iff F).mpr (hord ▸ dvd_rfl)
      set ψ₁ := polySmul F (v * h₂) ψ
      set ψ₂ := polySmul F (u * h₁) ψ
      have hord₁ : charFqOrder F ψ₁ = h₁ := by
        apply eq_of_monic_of_associated (charFqOrder_monic F ψ₁) hm₁
        refine associated_of_dvd_dvd ?_ ?_
        · rw [← polySmul_eq_one_iff F, show ψ₁ = polySmul F (v * h₂) ψ from rfl, ← polySmul_mul,
            show h₁ * (v * h₂) = v * (h₁ * h₂) by ring, polySmul_mul, hk, polySmul_one_right]
        · have hk₁ : polySmul F (charFqOrder F ψ₁ * (v * h₂)) ψ = 1 := by
            rw [polySmul_mul]; exact (polySmul_eq_one_iff F).mpr dvd_rfl
          rw [polySmul_eq_one_iff F, hord] at hk₁
          obtain ⟨r, hr⟩ := hk₁
          have hdvd1 : h₁ ∣ charFqOrder F ψ₁ * v :=
            (mul_dvd_mul_iff_right hm₂.ne_zero).mp ⟨r, by linear_combination hr⟩
          exact IsCoprime.dvd_of_dvd_mul_right ⟨u, h₂, by linear_combination huv⟩ hdvd1
      have hord₂ : charFqOrder F ψ₂ = h₂ := by
        apply eq_of_monic_of_associated (charFqOrder_monic F ψ₂) hm₂
        refine associated_of_dvd_dvd ?_ ?_
        · rw [← polySmul_eq_one_iff F, show ψ₂ = polySmul F (u * h₁) ψ from rfl, ← polySmul_mul,
            show h₂ * (u * h₁) = u * (h₁ * h₂) by ring, polySmul_mul, hk, polySmul_one_right]
        · have hk₂ : polySmul F (charFqOrder F ψ₂ * (u * h₁)) ψ = 1 := by
            rw [polySmul_mul]; exact (polySmul_eq_one_iff F).mpr dvd_rfl
          rw [polySmul_eq_one_iff F, hord] at hk₂
          obtain ⟨r, hr⟩ := hk₂
          have hdvd2 : h₂ ∣ charFqOrder F ψ₂ * u :=
            (mul_dvd_mul_iff_right hm₁.ne_zero).mp ⟨r, by linear_combination hr⟩
          exact IsCoprime.dvd_of_dvd_mul_right ⟨v, h₁, by linear_combination huv⟩ hdvd2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord₂⟩⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have hk₁ : polySmul F h₁ p.1 = 1 :=
        (polySmul_eq_one_iff F).mpr ((Finset.mem_filter.mp hp₁).2 ▸ dvd_rfl)
      have hk₂ : polySmul F h₂ p.2 = 1 :=
        (polySmul_eq_one_iff F).mpr ((Finset.mem_filter.mp hp₂).2 ▸ dvd_rfl)
      have hfst : polySmul F (v * h₂) (p.1 * p.2) = p.1 := by
        have hp2_k : polySmul F (v * h₂) p.2 = 1 := by
          rw [polySmul_mul, hk₂, polySmul_one_right]
        have hp1_k : polySmul F (v * h₂) p.1 = p.1 := by
          rw [show v * h₂ = 1 + (-u) * h₁ by linear_combination huv, polySmul_add,
            polySmul_one, polySmul_mul, hk₁, polySmul_one_right, mul_one]
        rw [polySmul_mul_right, hp1_k, hp2_k, mul_one]
      have hsnd : polySmul F (u * h₁) (p.1 * p.2) = p.2 := by
        have hp1_k : polySmul F (u * h₁) p.1 = 1 := by
          rw [polySmul_mul, hk₁, polySmul_one_right]
        have hp2_k : polySmul F (u * h₁) p.2 = p.2 := by
          rw [show u * h₁ = 1 + (-v) * h₂ by linear_combination huv, polySmul_add,
            polySmul_one, polySmul_mul, hk₂, polySmul_one_right, mul_one]
        rw [polySmul_mul_right, hp1_k, hp2_k, one_mul]
      exact Prod.ext hfst hsnd
    · intro ψ _
      rw [← polySmul_add, add_comm, huv, polySmul_one]
    · intro _ _; rfl
  change Finset.sum S₁₂ (fun ψ ↦ ψ x) = Finset.sum S₁ (fun ψ ↦ ψ x) * Finset.sum S₂ (fun ψ ↦ ψ x)
  rw [hbij, Finset.sum_product]
  simp_rw [mul_apply, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma squarefree_mul_of_isCoprime {F : Type*} [Field F] {a b : F[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : IsCoprime a b) (hsa : Squarefree a) (hsb : Squarefree b) :
    Squarefree (a * b) := by
  classical
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors (mul_ne_zero ha hb),
    UniqueFactorizationMonoid.normalizedFactors_mul ha hb, Multiset.nodup_add]
  refine ⟨(UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors ha).mp hsa,
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hb).mp hsb,
    Multiset.disjoint_left.mpr fun {r} hra hrb ↦ ?_⟩
  have hr_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor r hra
  have hra_dvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hra
  have hrb_dvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hrb
  exact hr_irr.not_isUnit (hcop.isUnit_of_dvd' hra_dvd hrb_dvd)

private lemma isCoprime_of_monic_irred_ne {F : Type*} [Field F] {p q : F[X]}
    (hpm : p.Monic) (hpi : Irreducible p) (hqm : q.Monic) (hqi : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q :=
  (hpi.isCoprime_or_dvd q).resolve_right fun hdvd ↦
    hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hdvd))

private lemma monicDivisors_filter_irred_mul {F : Type*} [Field F] [DecidableEq F] {π Q : F[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hQm : Q.Monic) (hcop : IsCoprime π Q)
    [DecidablePred (Irreducible : F[X] → Prop)] :
    ((π * Q).monicDivisors.filter Irreducible) = insert π (Q.monicDivisors.filter Irreducible) ∧
      π ∉ Q.monicDivisors.filter Irreducible := by
  have hmem : π ∉ Q.monicDivisors.filter Irreducible := fun h ↦ by
    have hdvd := ((mem_monicDivisors hQm.ne_zero).mp (Finset.mem_filter.mp h).1).2
    exact hπi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdvd)
  refine ⟨?_, hmem⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert,
    mem_monicDivisors (mul_ne_zero hπm.ne_zero hQm.ne_zero), mem_monicDivisors hQm.ne_zero]
  constructor
  · rintro ⟨⟨hrm, hr_dvd⟩, hri⟩
    rcases hri.prime.dvd_mul.mp hr_dvd with hrπ | hrQ
    · left
      exact eq_of_monic_of_associated hrm hπm (hri.associated_of_dvd hπi hrπ)
    · right
      exact ⟨⟨hrm, hrQ⟩, hri⟩
  · rintro (rfl | ⟨⟨hrm, hrQ⟩, hri⟩)
    · exact ⟨⟨hπm, dvd_mul_right _ _⟩, hπi⟩
    · exact ⟨⟨hrm, dvd_mul_of_dvd_right hrQ _⟩, hri⟩

private lemma polyMoebius_irred {F : Type*} [Field F] {π : F[X]}
    (hπm : π.Monic) (hπi : Irreducible π) : polyMoebius π = -1 := by
  classical
  have hset : π.monicDivisors.filter Irreducible = {π} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_monicDivisors hπm.ne_zero]
    constructor
    · rintro ⟨⟨hrm, hrπ⟩, hri⟩
      exact eq_of_monic_of_associated hrm hπm (hri.associated_of_dvd hπi hrπ)
    · rintro rfl
      exact ⟨⟨hπm, dvd_rfl⟩, hπi⟩
  rw [polyMoebius_def, ite_eq_left ⟨hπm, hπi.squarefree⟩, polySmallOmega_def, hset,
    Finset.card_singleton, pow_one]

private lemma gFreeWeight_prod (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x : E)
    (A : Finset F[X]) (hA : ∀ π ∈ A, π.Monic ∧ Irreducible π) :
    gFreeWeight F x (∏ π ∈ A, π) = ∏ π ∈ A, gFreeWeight F x π := by
  classical
  let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, gFreeWeight, addCharOrderSum]
    have hsum1 : (∑ ψ : AddChar E ℂ with charFqOrder F ψ = 1, ψ x) = 1 := by
      have hset : Finset.univ.filter (fun ψ : AddChar E ℂ ↦ charFqOrder F ψ = 1) = {1} := by
        ext ψ; simp [charFqOrder_eq_one_iff]
      convert (Finset.sum_singleton (f := fun ψ : AddChar E ℂ ↦ ψ x) 1).trans (one_apply x)
    have hmob1 : polyMoebius (1 : F[X]) = 1 := by
      have hns : (1 : F[X]).monicDivisors.filter Irreducible = ∅ := by
        ext r
        simp only [Finset.mem_filter, monicDivisors_one, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl
        exact not_irreducible_one
      rw [polyMoebius_def, ite_eq_left ⟨monic_one, squarefree_one⟩, polySmallOmega_def,
        hns, Finset.card_empty, pow_zero]
    rw [hmob1, eulerTotient_one, hsum1]
    norm_num
  | insert π A hπA ih =>
    have hπ := hA π (Finset.mem_insert_self π A)
    have hA' : ∀ q ∈ A, q.Monic ∧ Irreducible q := fun q hq ↦ hA q (Finset.mem_insert_of_mem hq)
    have hsqf_prod : Squarefree (∏ q ∈ A, q) := by
      clear hπ hπA ih hA
      induction A using Finset.induction_on with
      | empty => simp
      | insert q A hqA ih' =>
        have hq := hA' q (Finset.mem_insert_self q A)
        have hA'' : ∀ r ∈ A, r.Monic ∧ Irreducible r :=
          fun r hr ↦ hA' r (Finset.mem_insert_of_mem hr)
        have hq_cop : IsCoprime q (∏ r ∈ A, r) := IsCoprime.prod_right fun r hr ↦
          isCoprime_of_monic_irred_ne hq.1 hq.2 (hA'' r hr).1 (hA'' r hr).2
            (fun heq ↦ hqA (heq ▸ hr))
        rw [Finset.prod_insert hqA]
        exact squarefree_mul_of_isCoprime hq.1.ne_zero
          (monic_prod_of_monic A _ fun r hr ↦ (hA'' r hr).1).ne_zero
          hq_cop hq.2.squarefree (ih' hA'')
    have hprod_mon : (∏ q ∈ A, q).Monic := monic_prod_of_monic A _ fun q hq ↦ (hA' q hq).1
    have hcop : IsCoprime π (∏ q ∈ A, q) := IsCoprime.prod_right fun q hq ↦
      isCoprime_of_monic_irred_ne hπ.1 hπ.2 (hA' q hq).1 (hA' q hq).2 (fun heq ↦ hπA (heq ▸ hq))
    have hmob_mul : polyMoebius (π * ∏ q ∈ A, q) = polyMoebius π * polyMoebius (∏ q ∈ A, q) := by
      have ⟨hins, hnotin⟩ := monicDivisors_filter_irred_mul hπ.1 hπ.2 hprod_mon hcop
      have hsqf_all : Squarefree (π * ∏ q ∈ A, q) :=
        squarefree_mul_of_isCoprime hπ.1.ne_zero hprod_mon.ne_zero hcop hπ.2.squarefree hsqf_prod
      rw [polyMoebius_irred hπ.1 hπ.2]
      conv_lhs => rw [polyMoebius_def]
      conv_rhs => rw [polyMoebius_def]
      rw [ite_eq_left ⟨hπ.1.mul hprod_mon, hsqf_all⟩, ite_eq_left ⟨hprod_mon, hsqf_prod⟩,
        polySmallOmega_def, polySmallOmega_def, hins, Finset.card_insert_of_notMem hnotin,
        pow_succ']
    conv_lhs => rw [Finset.prod_insert hπA]
    conv_rhs => rw [Finset.prod_insert hπA, ← ih hA']
    simp only [gFreeWeight]
    rw [hmob_mul, eulerTotient_mul_of_isCoprime hcop,
      sum_addChar_charFqOrder_eq_mul_of_isCoprime F hπ.1 hprod_mon hcop x]
    push_cast
    ring

private noncomputable def liftQuotientAddChar {E : Type*} [AddCommGroup E]
    (K : AddSubgroup E) (ψ : AddChar E ℂ) (hK : ∀ y ∈ K, ψ y = 1) :
    AddChar (E ⧸ K) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift K ψ.toAddMonoidHom fun y hy ↦ by
      change Additive.ofMul (ψ y) = 0
      rw [hK y hy, ofMul_one])

private lemma sum_addChar_charFqOrder_dvd_irred (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {g π : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1)
    (hπm : π.Monic) (hπi : Irreducible π) (hπg : π ∣ g) (x : E)
    [Decidable (∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x)] :
    1 + addCharOrderSum F π x =
      if ∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x
      then (Nat.card F ^ π.natDegree : ℂ) else 0 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype (AddChar E ℂ) := Fintype.ofFinite _
  have : FiniteDimensional F E := Module.Finite.of_finite
  let φ := (Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π).toAddMonoidHom
  let K : AddSubgroup E := φ.range
  have hxm0 : (X ^ Module.finrank F E - 1 : F[X]) ≠ 0 :=
    X_pow_sub_C_ne_zero Module.finrank_pos 1
  have h1π : (1 : F[X]) ≠ π := fun h ↦ hπi.not_isUnit (h ▸ isUnit_one)
  have hsplit : 1 + addCharOrderSum F π x = ∑ ψ : AddChar E ℂ with charFqOrder F ψ ∣ π, ψ x := by
    have hsum1 : (1 : ℂ) = addCharOrderSum F 1 x := by
      rw [addCharOrderSum]
      have hset : Finset.univ.filter (fun ψ : AddChar E ℂ ↦ charFqOrder F ψ = 1) = {1} := by
        ext ψ; simp [charFqOrder_eq_one_iff]
      exact ((Finset.sum_singleton (f := fun ψ : AddChar E ℂ ↦ ψ x) 1).trans
        (one_apply x)).symm.trans (by rw [hset])
    rw [hsum1, addCharOrderSum, addCharOrderSum, ← Finset.sum_union]
    · congr 1
      ext ψ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmon := charFqOrder_monic F ψ
      constructor
      · rintro (h1 | hπ_eq)
        · rw [h1]; exact one_dvd _
        · rw [hπ_eq]
      · intro hdvd
        rcases hπi.dvd_iff.mp hdvd with hu | hassoc
        · left; exact hmon.eq_one_of_isUnit hu
        · right; exact eq_of_monic_of_associated hmon hπm hassoc.symm
    · rw [Finset.disjoint_left]
      intro ψ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1π (h1.2.symm.trans h2.2)
  have hdvd_iff_mem : ∀ ψ : AddChar E ℂ, charFqOrder F ψ ∣ π ↔ ∀ y ∈ K, ψ y = 1 := by
    intro ψ
    rw [charFqOrder_dvd_iff]
    constructor
    · intro h y hy
      obtain ⟨β, rfl⟩ := hy
      exact h β
    · intro h β
      exact h (φ β) ⟨β, rfl⟩
  have hquot_sum : (∑ ψ : AddChar E ℂ with charFqOrder F ψ ∣ π, ψ x) =
      ∑ ψ' : AddChar (E ⧸ K) ℂ, ψ' (QuotientAddGroup.mk x) := by
    let _ : Fintype (AddChar (E ⧸ K) ℂ) := Fintype.ofFinite _
    refine (Finset.sum_nbij (fun ψ' : AddChar (E ⧸ K) ℂ ↦
        ψ'.compAddMonoidHom (QuotientAddGroup.mk' K)) ?_ ?_ ?_ ?_).symm
    · intro ψ' _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdvd_iff_mem _).mpr fun y hy ↦ ?_⟩
      change ψ' (QuotientAddGroup.mk y) = 1
      rw [(QuotientAddGroup.eq_zero_iff y).mpr hy, AddChar.map_zero_eq_one]
    · intro ψ₁ _ ψ₂ _ heq
      exact AddChar.compAddMonoidHom_injective_left (QuotientAddGroup.mk' K)
        (QuotientAddGroup.mk'_surjective K) heq
    · intro ψ hψ
      have hK := (hdvd_iff_mem ψ).mp (Finset.mem_filter.mp hψ).2
      refine ⟨liftQuotientAddChar K ψ hK, Finset.mem_univ _, ?_⟩
      ext y; rfl
    · intro ψ' _; rfl
  let _ : Fintype (E ⧸ K) := Fintype.ofFinite _
  have hcard_quot : Nat.card (E ⧸ K) = Nat.card F ^ π.natDegree := by
    have hK_card : Nat.card K = Nat.card F ^ (Module.finrank F E - π.natDegree) := by
      have heq :
          K ≃ {a : E // ∃ b : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π b = a} :=
        Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
      rw [Nat.card_congr heq]
      exact PaperLib.FiniteField.natCard_range_frobeniusLinearMap (hπg.trans hg)
    have hprod : Nat.card (E ⧸ K) * Nat.card K = Nat.card E := by
      rw [← K.index_eq_card, K.index_mul_card]
    have hdeg_le : π.natDegree ≤ Module.finrank F E := by
      have hdeg := natDegree_le_of_dvd (hπg.trans hg) hxm0
      rwa [show (X ^ Module.finrank F E - 1 : F[X]) = X ^ Module.finrank F E - C 1 by simp,
        natDegree_X_pow_sub_C] at hdeg
    have hE_card : Nat.card E =
        Nat.card F ^ π.natDegree * Nat.card F ^ (Module.finrank F E - π.natDegree) := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := E), ← pow_add, add_comm,
        Nat.sub_add_cancel hdeg_le]
    rw [hK_card, hE_card] at hprod
    exact Nat.mul_right_cancel (pow_pos Nat.card_pos _) hprod
  rw [hsplit, hquot_sum, AddChar.sum_apply_eq_ite]
  simp only [QuotientAddGroup.eq_zero_iff, ← Nat.card_eq_fintype_card, hcard_quot]
  have hmem_iff : x ∈ K ↔
      ∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x := Iff.rfl
  by_cases hxK : ∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x
  · rw [ite_eq_left (hmem_iff.mpr hxK), ite_eq_left hxK]; push_cast; rfl
  · rw [ite_eq_right (mt hmem_iff.mp hxK), ite_eq_right hxK]

/-- Characteristic indicator identity for repaired $\eta_g$: for every divisor
$g \mid X^{[E : F]} - 1$ and $x \in E$, `gFreeChar F g x` equals $1$ if $x$ is $g$-free over $F$
and $0$ otherwise. -/
theorem gFreeChar_eq_indicator {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {g : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1) (x : E)
    [Decidable (PaperLib.FiniteField.IsGFree F g x)] :
    gFreeChar F g x = if PaperLib.FiniteField.IsGFree F g x then 1 else 0 := by
  classical
  have hxm0 : (X ^ Module.finrank F E - 1 : F[X]) ≠ 0 :=
    X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hg0 : g ≠ 0 := fun h0 ↦ hxm0 (zero_dvd_iff.mp (h0 ▸ hg))
  let P := g.monicDivisors.filter Irreducible
  have hP_mem : ∀ π ∈ P, π.Monic ∧ Irreducible π := fun π hπ ↦
    ⟨((mem_monicDivisors hg0).mp (Finset.mem_filter.mp hπ).1).1, (Finset.mem_filter.mp hπ).2⟩
  have hg_eq : gFreeChar F g x =
      (thetaPoly F g : ℂ) * ∑ h ∈ g.monicDivisors, gFreeWeight F x h := by
    rw [gFreeChar_def]
    congr 1
  have hsum_sqf :
      ∑ h ∈ g.monicDivisors, gFreeWeight F x h =
        ∑ h ∈ g.monicDivisors.filter Squarefree, gFreeWeight F x h := by
    rw [← Finset.sum_filter_add_sum_filter_not g.monicDivisors Squarefree]
    have hzero : ∑ h ∈ g.monicDivisors.filter (fun h ↦ ¬ Squarefree h), gFreeWeight F x h = 0 := by
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      simp [gFreeWeight, polyMoebius_def, (Finset.mem_filter.mp hh).2]
    rw [hzero, add_zero]
  have hpowerset :
      ∑ h ∈ g.monicDivisors.filter Squarefree, gFreeWeight F x h =
        ∑ A ∈ P.powerset, gFreeWeight F x (∏ π ∈ A, π) := by
    refine (Finset.sum_nbij (fun A : Finset F[X] ↦ ∏ π ∈ A, π) ?_ ?_ ?_ ?_).symm
    · intro A hA
      have hA_sub : A ⊆ P := Finset.mem_powerset.mp hA
      have hsqf : Squarefree (∏ π ∈ A, π) := by
        clear hA
        induction A using Finset.induction_on with
        | empty => simp
        | insert π A hπA ih =>
          have hπ := hP_mem π (hA_sub (Finset.mem_insert_self π A))
          have hA_mon : (∏ q ∈ A, q).Monic :=
            monic_prod_of_monic A _ fun q hq ↦ (hP_mem q (hA_sub (Finset.mem_insert_of_mem hq))).1
          have hcop : IsCoprime π (∏ q ∈ A, q) := IsCoprime.prod_right fun q hq ↦
            isCoprime_of_monic_irred_ne hπ.1 hπ.2
              (hP_mem q (hA_sub (Finset.mem_insert_of_mem hq))).1
              (hP_mem q (hA_sub (Finset.mem_insert_of_mem hq))).2
              (fun heq ↦ hπA (heq ▸ hq))
          rw [Finset.prod_insert hπA]
          exact squarefree_mul_of_isCoprime hπ.1.ne_zero hA_mon.ne_zero hcop hπ.2.squarefree
            (ih fun q hq ↦ hA_sub (Finset.mem_insert_of_mem hq))
      have hdvd_g : ∏ π ∈ A, π ∣ g := by
        clear hA hsqf
        induction A using Finset.induction_on with
        | empty => simp
        | insert π A hπA ih =>
          have hπ := hP_mem π (hA_sub (Finset.mem_insert_self π A))
          have hcop : IsCoprime π (∏ q ∈ A, q) := IsCoprime.prod_right fun q hq ↦
            isCoprime_of_monic_irred_ne hπ.1 hπ.2
              (hP_mem q (hA_sub (Finset.mem_insert_of_mem hq))).1
              (hP_mem q (hA_sub (Finset.mem_insert_of_mem hq))).2
              (fun heq ↦ hπA (heq ▸ hq))
          rw [Finset.prod_insert hπA]
          exact hcop.mul_dvd ((mem_monicDivisors hg0).mp
            (Finset.mem_filter.mp (hA_sub (Finset.mem_insert_self π A))).1).2
            (ih fun q hq ↦ hA_sub (Finset.mem_insert_of_mem hq))
      exact Finset.mem_filter.mpr ⟨(mem_monicDivisors hg0).mpr
        ⟨monic_prod_of_monic A _ fun π hπ ↦ (hP_mem π (hA_sub hπ)).1, hdvd_g⟩, hsqf⟩
    · intro A hA B hB hAB
      dsimp only at hAB
      have hA_sub : A ⊆ P := Finset.mem_powerset.mp hA
      have hB_sub : B ⊆ P := Finset.mem_powerset.mp hB
      ext π
      constructor
      · intro hπA
        have hπ := hP_mem π (hA_sub hπA)
        obtain ⟨q, hqB, hqp⟩ := (Prime.dvd_finsetProd_iff hπ.2.prime id).mp
          (hAB ▸ Finset.dvd_prod_of_mem _ hπA)
        have hq := hP_mem q (hB_sub hqB)
        rwa [eq_of_monic_of_associated hπ.1 hq.1 (hπ.2.associated_of_dvd hq.2 hqp)]
      · intro hπB
        have hπ := hP_mem π (hB_sub hπB)
        obtain ⟨q, hqA, hqp⟩ := (Prime.dvd_finsetProd_iff hπ.2.prime id).mp
          (hAB.symm ▸ Finset.dvd_prod_of_mem _ hπB)
        have hq := hP_mem q (hA_sub hqA)
        rwa [eq_of_monic_of_associated hπ.1 hq.1 (hπ.2.associated_of_dvd hq.2 hqp)]
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hh_div, hh_sqf⟩
      obtain ⟨hh_mon, hh_dvd⟩ := (mem_monicDivisors hg0).mp hh_div
      suffices hex : ∀ (n : ℕ) (d : F[X]), d.natDegree = n → d.Monic → Squarefree d → d ∣ g →
          ∃ s ⊆ P, ∏ p ∈ s, p = d by
        obtain ⟨s, hs_sub, hs_prod⟩ := hex h.natDegree h rfl hh_mon hh_sqf hh_dvd
        exact ⟨s, Finset.mem_powerset.mpr hs_sub, hs_prod⟩
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro d hdeg hd_mon hd_sq hd_dvd
        rcases eq_or_ne n 0 with rfl | hn0
        · have hd1 : d = 1 := hd_mon.natDegree_eq_zero.mp hdeg
          exact ⟨∅, Finset.empty_subset _, by simp [hd1]⟩
        · have hd_nunit : ¬ IsUnit d := fun hu ↦ by
            have := natDegree_eq_zero_of_isUnit hu; omega
          obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ :=
            WfDvdMonoid.exists_irreducible_factor hd_nunit hd_mon.ne_zero
          set p := normalize p₀
          have hp_mon : p.Monic := monic_normalize hp₀_irr.ne_zero
          have hp_irr : Irreducible p := (normalize_associated p₀).symm.irreducible hp₀_irr
          have hp_dvd_d : p ∣ d := (normalize_associated p₀).dvd.trans hp₀_dvd
          have hp_mem : p ∈ P := Finset.mem_filter.mpr
            ⟨(mem_monicDivisors hg0).mpr ⟨hp_mon, hp_dvd_d.trans hd_dvd⟩, hp_irr⟩
          obtain ⟨q, hq⟩ := hp_dvd_d
          have hq_mon : q.Monic := hp_mon.of_mul_monic_left (hq ▸ hd_mon)
          have hq_dvd_g : q ∣ g := (dvd_mul_left q p).trans (hq ▸ hd_dvd)
          have hq_sq : Squarefree q := hd_sq.squarefree_of_dvd ⟨p, by rw [hq, mul_comm]⟩
          have hp_deg : 0 < p.natDegree := hp_irr.natDegree_pos
          have hq_deg : q.natDegree < n := by
            rw [← hdeg, hq, natDegree_mul hp_mon.ne_zero hq_mon.ne_zero]; omega
          obtain ⟨s, hs_sub, hs_prod⟩ := ih q.natDegree hq_deg q rfl hq_mon hq_sq hq_dvd_g
          have hp_notin : p ∉ s := fun hmem ↦ by
            obtain ⟨r, hr⟩ := hs_prod ▸ Finset.dvd_prod_of_mem _ hmem
            exact hp_irr.not_isUnit (hd_sq p ⟨r, by rw [hq, hr]; ring⟩)
          refine ⟨insert p s, Finset.insert_subset_iff.mpr ⟨hp_mem, hs_sub⟩, ?_⟩
          rw [Finset.prod_insert hp_notin, hs_prod, ← hq]
    · intro _ _; rfl
  have hprod_sum :
      ∑ A ∈ P.powerset, gFreeWeight F x (∏ π ∈ A, π) =
        ∏ π ∈ P, (1 + gFreeWeight F x π) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun A hA ↦
      gFreeWeight_prod F x A fun π hπ ↦ hP_mem π (Finset.mem_powerset.mp hA hπ)
  have htheta : (thetaPoly F g : ℂ) = ∏ π ∈ P, (thetaPoly F π : ℂ) := by
    let nf := UniqueFactorizationMonoid.normalizedFactors g
    let k : F[X] → ℕ := fun π ↦ nf.count π
    have hP_eq : P = nf.toFinset := by
      ext π
      simp only [P, nf, Finset.mem_filter, Multiset.mem_toFinset, mem_monicDivisors hg0,
        Polynomial.mem_normalizedFactors_iff hg0]
      tauto
    have hk_pos : ∀ π ∈ P, 1 ≤ k π := fun π hπ ↦
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hP_eq ▸ hπ))
    have hprod_nf : ∏ π ∈ P, π ^ k π = nf.prod := by
      rw [hP_eq]
      conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq nf]
      rw [Multiset.prod_sum]
      exact Finset.prod_congr rfl fun π _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
    have hassoc : Associated g (∏ π ∈ P, π ^ k π) := by
      rw [hprod_nf]
      exact (UniqueFactorizationMonoid.prod_normalizedFactors hg0).symm
    have htot_prod : ∀ (S : Finset F[X]), (∀ π ∈ S, π.Monic ∧ Irreducible π) →
        eulerTotient (∏ π ∈ S, π ^ k π) = ∏ π ∈ S, eulerTotient (π ^ k π) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | insert π S hπS ih =>
        have hπ := hS π (Finset.mem_insert_self π S)
        have hS' : ∀ q ∈ S, q.Monic ∧ Irreducible q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
        have hcop : IsCoprime (π ^ k π) (∏ q ∈ S, q ^ k q) :=
          (IsCoprime.prod_right fun q hq ↦ (isCoprime_of_monic_irred_ne hπ.1 hπ.2
            (hS' q hq).1 (hS' q hq).2 (fun heq ↦ hπS (heq ▸ hq))).pow_right).pow_left
        rw [Finset.prod_insert hπS, Finset.prod_insert hπS,
          eulerTotient_mul_of_isCoprime hcop, ih hS']
    have htot_g : eulerTotient g = ∏ π ∈ P, eulerTotient (π ^ k π) :=
      (eulerTotient_of_associated hassoc).trans (htot_prod P hP_mem)
    have hdeg_g : g.natDegree = ∑ π ∈ P, k π * π.natDegree := by
      rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc),
        natDegree_prod_of_monic P _ fun π hπ ↦ (hP_mem π hπ).1.pow _]
      exact Finset.sum_congr rfl fun π hπ ↦ (hP_mem π hπ).1.natDegree_pow (k π)
    have hreal : thetaPoly F g = ∏ π ∈ P, thetaPoly F π := by
      rw [thetaPoly_def, htot_g, hdeg_g, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun π hπ ↦ ?_
      have hπ_irr := (hP_mem π hπ).2
      have hk1 := hk_pos π hπ
      have htot1 : eulerTotient π = Nat.card F ^ π.natDegree - 1 := by
        simpa using eulerTotient_irreducible_pow hπ_irr le_rfl
      rw [eulerTotient_irreducible_pow hπ_irr hk1, thetaPoly_def, htot1]
      have hq_ne : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
      have hsub_le : (k π - 1) * π.natDegree ≤ k π * π.natDegree :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hpow_le : Nat.card F ^ ((k π - 1) * π.natDegree) ≤ Nat.card F ^ (k π * π.natDegree) :=
        Nat.pow_le_pow_right Nat.card_pos hsub_le
      have hpow1_le : 1 ≤ Nat.card F ^ π.natDegree := Nat.one_le_pow _ _ Nat.card_pos
      rw [Nat.cast_sub hpow_le, Nat.cast_sub hpow1_le]
      have hsplit : (k π - 1) * π.natDegree + π.natDegree = k π * π.natDegree := by
        rw [← add_one_mul, Nat.sub_add_cancel hk1]
      rw [← hsplit, pow_add]
      push_cast
      field_simp
      rw [pow_add]
      ring
    simpa [Complex.ofReal_prod] using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  have hfactor : ∀ π ∈ P,
      (thetaPoly F π : ℂ) * (1 + gFreeWeight F x π) =
        if (∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x)
        then (0 : ℂ) else 1 := by
    intro π hπ
    have ⟨hπm, hπi⟩ := hP_mem π hπ
    have hπg : π ∣ g := ((mem_monicDivisors hg0).mp (Finset.mem_filter.mp hπ).1).2
    have hq_gt1 : 1 < Nat.card F := Finite.one_lt_card
    have hdeg_pos : 0 < π.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hπi)
    have hqd_gt1 : 1 < Nat.card F ^ π.natDegree := one_lt_pow₀ hq_gt1 hdeg_pos.ne'
    have htot_eq : eulerTotient π = Nat.card F ^ π.natDegree - 1 := by
      simpa using eulerTotient_irreducible_pow hπi le_rfl
    have hqd_ne : ((Nat.card F : ℂ) ^ π.natDegree) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hqd_sub_ne : ((Nat.card F : ℂ) ^ π.natDegree - 1) ≠ 0 := by
      intro h0
      have h1 : ((Nat.card F ^ π.natDegree : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        push_cast; exact sub_eq_zero.mp h0
      exact hqd_gt1.ne' (Nat.cast_injective h1)
    have hw_eq : gFreeWeight F x π =
        (-1 / ((Nat.card F : ℂ) ^ π.natDegree - 1)) *
          ((if (∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x)
            then ((Nat.card F : ℂ) ^ π.natDegree) else 0) - 1) := by
      rw [gFreeWeight, polyMoebius_irred hπm hπi, htot_eq,
        Nat.cast_sub (Nat.one_le_of_lt hqd_gt1)]
      push_cast
      have hsum_irr := sum_addChar_charFqOrder_dvd_irred F hg hπm hπi hπg x
      rw [← hsum_irr]
      ring
    have hth_eq : (thetaPoly F π : ℂ) =
        ((Nat.card F : ℂ) ^ π.natDegree - 1) / ((Nat.card F : ℂ) ^ π.natDegree) := by
      rw [thetaPoly_def, htot_eq, Nat.cast_sub (Nat.one_le_of_lt hqd_gt1)]
      push_cast
      rfl
    rw [hw_eq, hth_eq]
    split_ifs with h
    · have hcancel : (-1 / ((Nat.card F : ℂ) ^ π.natDegree - 1)) *
          (((Nat.card F : ℂ) ^ π.natDegree) - 1) = -1 := by field_simp
      rw [hcancel, add_neg_cancel, mul_zero]
    · field_simp; ring
  have hgfree_iff : PaperLib.FiniteField.IsGFree F g x ↔
      ∀ π ∈ P, ¬ ∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x := by
    rw [PaperLib.FiniteField.isGFree_iff]
    constructor
    · rintro ⟨_, hfree⟩ π hπ ⟨β, hβ⟩
      have ⟨hπm, hπi⟩ := hP_mem π hπ
      have hπg := ((mem_monicDivisors hg0).mp (Finset.mem_filter.mp hπ).1).2
      exact hπi.not_isUnit ((hfree π hπm hπg β (by convert hβ)) ▸ isUnit_one)
    · intro hno
      refine ⟨hg, fun h hh_mon hh_dvd β hβ ↦ ?_⟩
      by_contra hh1
      have hh_deg : 0 < h.natDegree := by
        by_contra h0
        have hdeg0 : h.natDegree = 0 := Nat.eq_zero_of_not_pos h0
        have h1 : h = 1 := by
          have hc := eq_C_of_natDegree_eq_zero hdeg0
          have hlc : h.coeff 0 = 1 := by simpa [hdeg0] using hh_mon.coeff_natDegree
          rwa [hlc, C_1] at hc
        exact hh1 h1
      obtain ⟨r, hirr, hrd⟩ := exists_irreducible_of_natDegree_pos hh_deg
      set π := normalize r
      have hπm : π.Monic := monic_normalize hirr.ne_zero
      have hπi : Irreducible π := (normalize_associated r).symm.irreducible hirr
      have hπ_dvd_h : π ∣ h := (normalize_associated r).dvd.trans hrd
      have hπ_mem : π ∈ P := Finset.mem_filter.mpr
        ⟨(mem_monicDivisors hg0).mpr ⟨hπm, hπ_dvd_h.trans hh_dvd⟩, hπi⟩
      obtain ⟨q, hq⟩ := hπ_dvd_h
      refine hno π hπ_mem ⟨Polynomial.aeval (FiniteField.frobeniusLinearMap F E) q β, ?_⟩
      rw [← mul_apply_eq_comp, ← map_mul, ← hq]
      convert hβ
  calc gFreeChar F g x
      = (thetaPoly F g : ℂ) * ∑ h ∈ g.monicDivisors, gFreeWeight F x h := hg_eq
    _ = (thetaPoly F g : ℂ) * ∏ π ∈ P, (1 + gFreeWeight F x π) := by
        rw [hsum_sqf, hpowerset, hprod_sum]
    _ = ∏ π ∈ P, (thetaPoly F π : ℂ) * (1 + gFreeWeight F x π) := by
        rw [htheta, ← Finset.prod_mul_distrib]
    _ = ∏ π ∈ P,
          if (∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x)
          then (0 : ℂ) else 1 := Finset.prod_congr rfl hfactor
    _ = if PaperLib.FiniteField.IsGFree F g x then 1 else 0 := by
        by_cases hgf : PaperLib.FiniteField.IsGFree F g x
        · rw [ite_eq_left hgf]
          have hall := hgfree_iff.mp hgf
          exact Finset.prod_eq_one fun π hπ ↦ ite_eq_right (hall π hπ)
        · rw [ite_eq_right hgf]
          have hnot : ¬ ∀ π ∈ P,
              ¬ ∃ β : E, Polynomial.aeval (FiniteField.frobeniusLinearMap F E) π β = x :=
            mt hgfree_iff.mpr hgf
          push Not at hnot
          obtain ⟨π, hπ, hex⟩ := hnot
          exact Finset.prod_eq_zero hπ (ite_eq_left hex)

end GFreeIndicator

/-! ### 4. Prescribed-Trace Indicator $\tau_a$ -/

section TraceIndicator

/-- Characteristic indicator identity for $\tau_a$: for every $a \in F$ and $x \in E$,
`traceChar F a x` equals $1$ if $\mathrm{Tr}_{E/F}(x) = a$ and $0$ otherwise. -/
theorem traceChar_eq_indicator {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (a : F) (x : E) :
    traceChar F a x = if Algebra.trace F E x = a then 1 else 0 := by
  rw [traceChar_def]
  let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
  have hsum' : (∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E x - a)) =
      if Algebra.trace F E x = a then (Fintype.card F : ℂ) else 0 := by
    rw [AddChar.sum_apply_eq_ite]
    by_cases h : Algebra.trace F E x = a
    · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left h]
    · rw [ite_eq_right (sub_ne_zero.mpr h), ite_eq_right h]
  have heq_sum : (by
      classical
      let _ : Fintype (AddChar F ℂ) := Fintype.ofFinite _
      exact (Fintype.card F : ℂ)⁻¹ * ∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E x - a)) =
      (Fintype.card F : ℂ)⁻¹ * ∑ ψ : AddChar F ℂ, ψ (Algebra.trace F E x - a) := by
    congr 1
  rw [heq_sum, hsum']
  by_cases h : Algebra.trace F E x = a
  · rw [ite_eq_left h, ite_eq_left h]
    have hc : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact inv_mul_cancel₀ hc
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end TraceIndicator

end Papers.arxiv_2405_19068
