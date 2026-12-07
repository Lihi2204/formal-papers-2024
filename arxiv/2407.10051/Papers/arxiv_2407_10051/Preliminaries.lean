module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzhen Zhao, Yanxun Chang, "The weight
   distributions of some linear codes derived from Kloosterman sums", arXiv:2407.10051 (v1),
   https://arxiv.org/abs/2407.10051. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import PaperLib.NumberTheory.Kloosterman.WeilBound.ExtensionIdentity
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# Preliminaries: Quadratic Finite-Field Extensions, Kloosterman Sums, and Pless Power Moments

This module formalizes Section 2 ("Preliminaries") of Mengzhen Zhao and Yanxun Chang,
*The weight distributions of some linear codes derived from Kloosterman sums*
(`arXiv:2407.10051v1`):

1. **Quadratic finite-field tower $\mathbb{F}_p \subset \mathbb{F}_{p^t} \subset \mathbb{F}_q$
   ($q = p^m$, $m = 2t$)**:
   - The intermediate subfield `subfieldFt Fq p t` of cardinality $p^t$ fixed by the $p^t$-power
     Frobenius automorphism on a finite field `Fq` of cardinality $q = p^{2t}$;
   - Absolute and relative trace maps `trace1m`, `tracetm`, `trace1t`, the trace tower law
     $\mathrm{Tr}_1^t(\mathrm{Tr}_t^m(x)) = \mathrm{Tr}_1^m(x)$, and the explicit quadratic trace
     formula $\mathrm{Tr}_t^m(x) = x + x^{p^t}$;
   - Canonical additive characters $\chi$ on $\mathbb{F}_q$ and $\chi_l$ on $\mathbb{F}_{p^l}$
     (`AddChar.FiniteField.stdAddChar`);
   - Multiplicative generator $\alpha \in \mathbb{F}_q^\times$, $\beta = \alpha^{p^t - 1}$ of order
     $p^t + 1$, the unit-norm subgroup
     $\Delta = \langle \beta \rangle = \{x \in \mathbb{F}_q^\times : x^{p^t + 1} = 1\}$,
     the coset representative set $\Gamma = \{\alpha^j : 0 \le j \le p^t\}$, the element
     $\alpha^{p^t + 1}$ of order $p^t - 1$ generating $\mathbb{F}_{p^t}^\times$, and the unique
     decomposition $x = u v$ ($u \in \mathbb{F}_{p^t}^\times$, $v \in \Gamma$) for every
     $x \in \mathbb{F}_q^\times$.
2. **Kloosterman sums and Section 2 lemmas**:
   - Canonical Kloosterman sum $K_l(a) = \sum_{x \in \mathbb{F}_{p^l}^\times} \chi_l(a x + x^{-1})$
     (`kloostermanSumCanonical`);
   - **Lemma 2.1**: Weil's bound $|K_l(a)| \le 2\sqrt{p^l}$ for
     $a \in \mathbb{F}_{p^l}^\times$ (`norm_kloostermanSumCanonical_le`);
   - **Lemma 2.2**: the unit-circle character sum identity
     $\sum_{x \in \Delta} \chi(a x) = -K_t(a^2)$ for every $a \in \mathbb{F}_{p^t}^\times$ across
     all prime characteristics $p$ (`sum_deltaSet_stdAddChar_eq_neg_kloostermanSumCanonical`);
   - **Lemma 2.3 (Carlitz--Waring expansion, Lidl--Niederreiter 1997, Theorem 5.46)**:
     $K_t(a) = -\sum_{i = 0}^{\lfloor t / 2 \rfloor} (-1)^{t - i} \frac{t}{t - i} \binom{t - i}{i}
     p^i (K_1(a))^{t - 2i}$ (`kloostermanSumCanonical_eq_carlitz_waring`);
   - **Lemma 2.4**: for every $a \in \mathbb{F}_q^\times$, there is a unique
     $v_a \in \Gamma$ such that $\mathrm{Tr}_t^m(a v_a) = 0$
     (`existsUnique_mem_gammaSet_tracetm_mul_eq_zero`, `gammaTraceZeroRep`);
   - **Lemma 2.5**: the first two Pless power moments
     $\sum_{j = 0}^n A_j = p^k$ and $\sum_{j = 0}^n j A_j = p^{k - 1}(p n - n - A_1^\perp)$
     (`pless_power_moment_zero`, `pless_power_moment_one`);
   - **Lemma 2.6**: additive character orthogonality
     $\sum_{x \in E} \psi(z x) = 0$ for $z \neq 0$ and $|E|$ for $z = 0$
     (`sum_addChar_mul_eq_ite`).

## Main declarations

- `Papers.arxiv_2407_10051.subfieldFt`, `Papers.arxiv_2407_10051.trace1m`,
  `Papers.arxiv_2407_10051.tracetm`, `Papers.arxiv_2407_10051.trace1t`,
  `Papers.arxiv_2407_10051.coe_tracetm_eq_add_pow`.
- `Papers.arxiv_2407_10051.betaOfGen`, `Papers.arxiv_2407_10051.deltaSet`,
  `Papers.arxiv_2407_10051.gammaSet`, `Papers.arxiv_2407_10051.orderOf_betaOfGen`,
  `Papers.arxiv_2407_10051.orderOf_pow_add_one`,
  `Papers.arxiv_2407_10051.deltaSet_eq_image_betaOfGen`,
  `Papers.arxiv_2407_10051.deltaSet_eq_image_gammaSet`,
  `Papers.arxiv_2407_10051.existsUnique_subfieldFt_mul_gammaSet`.
- `Papers.arxiv_2407_10051.kloostermanSumCanonical`,
  `Papers.arxiv_2407_10051.norm_kloostermanSumCanonical_le`,
  `Papers.arxiv_2407_10051.sum_deltaSet_stdAddChar_eq_neg_kloostermanSumCanonical`,
  `Papers.arxiv_2407_10051.waring_pow_add_pow`,
  `Papers.arxiv_2407_10051.kloostermanSumCanonical_eq_carlitz_waring`.
- `Papers.arxiv_2407_10051.existsUnique_mem_gammaSet_tracetm_mul_eq_zero`,
  `Papers.arxiv_2407_10051.gammaTraceZeroRep`,
  `Papers.arxiv_2407_10051.gammaTraceZeroRep_pow_sub_one`.
- `Papers.arxiv_2407_10051.pless_power_moment_zero`,
  `Papers.arxiv_2407_10051.pless_power_moment_one`,
  `Papers.arxiv_2407_10051.sum_addChar_mul_eq_ite`.

## Source correspondence

- `main.tex` (`arXiv:2407.10051v1`, Section 2, lines 90--178):
  - Lines 92--109 (Notations, $\beta$, $\Delta$, $\Gamma$, $\mathbb{F}_{p^t}^\times$, coset
    decomposition, and $K_l(a)$): `subfieldFt`, `trace1m`, `tracetm`, `trace1t`, `betaOfGen`,
    `deltaSet`, `gammaSet`, `orderOf_betaOfGen`, `orderOf_pow_add_one`,
    `deltaSet_eq_image_betaOfGen`, `deltaSet_eq_image_gammaSet`,
    `existsUnique_subfieldFt_mul_gammaSet`, `kloostermanSumCanonical`.
  - Lemma 2.1 (lines 112--114): `norm_kloostermanSumCanonical_le`.
  - Lemma 2.2 (lines 120--140):
    `sum_deltaSet_stdAddChar_eq_neg_kloostermanSumCanonical`.
  - Lemma 2.3 (lines 153--155): `kloostermanSumCanonical_eq_carlitz_waring`,
    `kloostermanSum_comp_trace_eq_carlitz_waring`.
  - Lemma 2.4 (lines 160--162):
    `existsUnique_mem_gammaSet_tracetm_mul_eq_zero`, `gammaTraceZeroRep`.
  - Lemma 2.5 (lines 164--169): `pless_power_moment_zero`,
    `pless_power_moment_one`.
  - Lemma 2.6 (lines 171--177): `sum_addChar_mul_eq_ite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10051

open Finset

/-! ### 1. Quadratic Finite-Field Tower -/

section TowerSetup

variable (Fq : Type*) [Field Fq] (p t : ℕ) [Fact p.Prime] [Algebra (ZMod p) Fq]

/-- The intermediate subfield $\mathbb{F}_{p^t} = \{x \in \mathbb{F}_q : x^{p^t} = x\}$ inside a
finite field $\mathbb{F}_q$ over $\mathbb{F}_p = \mathrm{ZMod}\ p$. -/
noncomputable abbrev subfieldFt : IntermediateField (ZMod p) Fq :=
  IntermediateField.frobeniusPow (ZMod p) Fq t

/-- The absolute trace $\mathrm{Tr}_1^m : \mathbb{F}_q \to \mathbb{F}_p$. -/
noncomputable abbrev trace1m : Fq →ₗ[ZMod p] ZMod p :=
  Algebra.trace (ZMod p) Fq

/-- The relative trace $\mathrm{Tr}_t^m : \mathbb{F}_q \to \mathbb{F}_{p^t}$. -/
noncomputable abbrev tracetm : Fq →ₗ[subfieldFt Fq p t] subfieldFt Fq p t :=
  Algebra.trace (subfieldFt Fq p t) Fq

/-- The intermediate trace $\mathrm{Tr}_1^t : \mathbb{F}_{p^t} \to \mathbb{F}_p$. -/
noncomputable abbrev trace1t : subfieldFt Fq p t →ₗ[ZMod p] ZMod p :=
  Algebra.trace (ZMod p) (subfieldFt Fq p t)

variable {Fq p t}

/-- Membership in `subfieldFt Fq p t` is characterized by $x^{p^t} = x$. -/
@[grind =]
theorem mem_subfieldFt_iff {x : Fq} :
    x ∈ subfieldFt Fq p t ↔ x ^ (p ^ t) = x := by
  rw [subfieldFt, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- Nonzero elements of `subfieldFt Fq p t` are characterized by $x^{p^t - 1} = 1$. -/
theorem mem_subfieldFt_iff_pow_sub_one {x : Fq} (hx : x ≠ 0) :
    x ∈ subfieldFt Fq p t ↔ x ^ (p ^ t - 1) = 1 := by
  have hp_pos : 1 ≤ p ^ t := Nat.one_le_pow t p (Fact.out : p.Prime).pos
  rw [mem_subfieldFt_iff]
  constructor
  · intro h
    apply mul_right_cancel₀ hx
    rw [← pow_succ, Nat.sub_add_cancel hp_pos, one_mul, h]
  · intro h
    calc
      x ^ (p ^ t) = x ^ (p ^ t - 1 + 1) := by rw [Nat.sub_add_cancel hp_pos]
      _ = x ^ (p ^ t - 1) * x := by rw [pow_succ]
      _ = x := by rw [h, one_mul]

/-- For any field extension of $\mathbb{F}_p$, $\mathbb{F}_q$ has characteristic $p$. -/
theorem charP_of_algebra_zmod : CharP Fq p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p

/-- The trace tower law $\mathrm{Tr}_1^t(\mathrm{Tr}_t^m(x)) = \mathrm{Tr}_1^m(x)$. -/
theorem trace1t_tracetm [Finite Fq] (x : Fq) :
    trace1t Fq p t (tracetm Fq p t x) = trace1m Fq p x := by
  have : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
  exact Algebra.trace_trace (R := ZMod p) (S := subfieldFt Fq p t) (T := Fq) x

private lemma stdAddChar_eq_of_charP {E : Type*} [Field E] [Finite E] [CharP E p]
    [Algebra (ZMod p) E] (x : E) :
    AddChar.FiniteField.stdAddChar E x = ZMod.stdAddChar (Algebra.trace (ZMod p) E x) := by
  have hrc : ringChar E = p := ringChar.eq E p
  let _ : CharP E (ringChar E) := ringChar.charP E
  have : NeZero (ringChar E) := ⟨hrc.symm ▸ (Fact.out : p.Prime).ne_zero⟩
  let _ : Algebra (ZMod (ringChar E)) E := ZMod.algebra E (ringChar E)
  rw [AddChar.FiniteField.stdAddChar_apply]
  have hcast : ∀ (n : ℕ) [NeZero n] (instA : Algebra (ZMod n) E), n = p →
      ZMod.stdAddChar (@Algebra.trace (ZMod n) E _ _ instA x) =
        ZMod.stdAddChar (Algebra.trace (ZMod p) E x) := by
    rintro n _ instA rfl
    rw [Subsingleton.elim instA (inferInstance : Algebra (ZMod n) E)]
  exact hcast (ringChar E) _ hrc

/-- On $\mathbb{F}_q$, the canonical additive character `AddChar.FiniteField.stdAddChar Fq`
evaluates to `ZMod.stdAddChar (trace1m Fq p x)`. -/
theorem stdAddChar_eq_comp_trace1m [Finite Fq] (x : Fq) :
    AddChar.FiniteField.stdAddChar Fq x = ZMod.stdAddChar (trace1m Fq p x) := by
  let _ : CharP Fq p := charP_of_algebra_zmod
  exact stdAddChar_eq_of_charP x

/-- On $\mathbb{F}_{p^t}$, the canonical additive character evaluates to
`ZMod.stdAddChar (trace1t Fq p t x)`. -/
theorem stdAddChar_subfieldFt_eq_comp_trace1t [Finite Fq] (x : subfieldFt Fq p t) :
    AddChar.FiniteField.stdAddChar (subfieldFt Fq p t) x = ZMod.stdAddChar (trace1t Fq p t x) := by
  let _ : CharP (subfieldFt Fq p t) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (subfieldFt Fq p t)).injective p
  exact stdAddChar_eq_of_charP x

/-- Compatibility of the canonical additive characters $\chi$ on $\mathbb{F}_q$ and $\chi_t$ on
$\mathbb{F}_{p^t}$ along $\mathrm{Tr}_t^m$: $\chi(x) = \chi_t(\mathrm{Tr}_t^m(x))$. -/
theorem stdAddChar_eq_stdAddChar_subfieldFt_tracetm [Finite Fq] (x : Fq) :
    AddChar.FiniteField.stdAddChar Fq x =
      AddChar.FiniteField.stdAddChar (subfieldFt Fq p t) (tracetm Fq p t x) := by
  rw [stdAddChar_eq_comp_trace1m (p := p), stdAddChar_subfieldFt_eq_comp_trace1t, trace1t_tracetm]

variable [Fintype Fq]

/-- When $|\mathbb{F}_q| = p^{2t}$, the $\mathbb{F}_p$-dimension of $\mathbb{F}_q$ is $2t$. -/
theorem finrank_eq_two_mul (hq : Fintype.card Fq = p ^ (2 * t)) :
    Module.finrank (ZMod p) Fq = 2 * t := by
  have hcard : Nat.card Fq = (Nat.card (ZMod p)) ^ Module.finrank (ZMod p) Fq :=
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Fq)
  rw [Nat.card_eq_fintype_card, hq, Nat.card_zmod] at hcard
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard).symm

/-- When $|\mathbb{F}_q| = p^{2t}$, the $\mathbb{F}_p$-dimension of $\mathbb{F}_{p^t}$ is $t$. -/
theorem finrank_subfieldFt (hq : Fintype.card Fq = p ^ (2 * t)) :
    Module.finrank (ZMod p) (subfieldFt Fq p t) = t := by
  have hfin := finrank_eq_two_mul hq
  have hdvd : t ∣ Module.finrank (ZMod p) Fq := by
    rw [hfin]
    exact dvd_mul_left t 2
  exact IntermediateField.finrank_frobeniusPow_of_dvd hdvd

/-- When $|\mathbb{F}_q| = p^{2t}$, the cardinality of $\mathbb{F}_{p^t}$ is $p^t$. -/
theorem natCard_subfieldFt (hq : Fintype.card Fq = p ^ (2 * t)) :
    Nat.card (subfieldFt Fq p t) = p ^ t := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := subfieldFt Fq p t),
    finrank_subfieldFt hq, Nat.card_zmod]

/-- `Fintype.card` version of `natCard_subfieldFt`. -/
theorem card_subfieldFt (hq : Fintype.card Fq = p ^ (2 * t))
    [Fintype (subfieldFt Fq p t)] :
    Fintype.card (subfieldFt Fq p t) = p ^ t := by
  rw [← Nat.card_eq_fintype_card, natCard_subfieldFt hq]

/-- When $|\mathbb{F}_q| = p^{2t}$ and $t > 0$, $[\mathbb{F}_q : \mathbb{F}_{p^t}] = 2$. -/
theorem finrank_over_subfieldFt (hq : Fintype.card Fq = p ^ (2 * t)) (ht : 0 < t) :
    Module.finrank (subfieldFt Fq p t) Fq = 2 := by
  have hmul := Module.finrank_mul_finrank (ZMod p) (subfieldFt Fq p t) Fq
  rw [finrank_subfieldFt hq, finrank_eq_two_mul hq, mul_comm 2 t] at hmul
  exact Nat.eq_of_mul_eq_mul_left ht hmul

/-- For $|\mathbb{F}_q| = p^{2t}$, the relative trace $\mathrm{Tr}_t^m(x)$ embedded in
$\mathbb{F}_q$ equals $x + x^{p^t}$. -/
theorem coe_tracetm_eq_add_pow (hq : Fintype.card Fq = p ^ (2 * t)) (x : Fq) :
    (tracetm Fq p t x : Fq) = x + x ^ (p ^ t) := by
  let _ : CharP Fq p := charP_of_algebra_zmod
  have hcard_nat : Nat.card Fq = p ^ (t * 2) := by
    rw [Nat.card_eq_fintype_card, hq, mul_comm]
  have hquad : FiniteField.IsQuadraticInvolution (iterateFrobenius Fq p t) :=
    FiniteField.isQuadraticInvolution_iterateFrobenius hcard_nat
  let σ : Fq →+* Fq := iterateFrobenius Fq p t
  have hsub : (subfieldFt Fq p t).toSubfield = σ.eqLocusField (RingHom.id Fq) := by
    ext y
    change y ∈ subfieldFt Fq p t ↔ σ y = y
    rw [mem_subfieldFt_iff, iterateFrobenius_def]
  have hrel := RingHom.relTrace_eq_algebraTrace hquad.involutive hquad.ne_id x
  have hval : (Algebra.trace (σ.eqLocusField (RingHom.id Fq)) Fq x : Fq) = x + x ^ (p ^ t) := by
    rw [← hrel, RingHom.coe_relTrace_apply, iterateFrobenius_def]
  have htr_eq :
      (Algebra.trace (subfieldFt Fq p t) Fq x : Fq) =
        (Algebra.trace (σ.eqLocusField (RingHom.id Fq)) Fq x : Fq) := by
    change (Algebra.trace (subfieldFt Fq p t).toSubfield Fq x : Fq) =
      (Algebra.trace (σ.eqLocusField (RingHom.id Fq)) Fq x : Fq)
    rw [hsub]
  exact htr_eq.trans hval

/-- For $x \in \mathbb{F}_q^\times$, $\mathrm{Tr}_t^m(x) = 0$ if and only if
$x^{p^t - 1} = -1$. -/
theorem tracetm_eq_zero_iff_pow_sub_one_eq_neg_one
    (hq : Fintype.card Fq = p ^ (2 * t)) {x : Fq} (hx : x ≠ 0) :
    tracetm Fq p t x = 0 ↔ x ^ (p ^ t - 1) = -1 := by
  have hp_pos : 1 ≤ p ^ t := Nat.one_le_pow t p (Fact.out : p.Prime).pos
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, coe_tracetm_eq_add_pow hq,
    add_comm, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    apply mul_right_cancel₀ hx
    rw [← pow_succ, Nat.sub_add_cancel hp_pos, h, neg_one_mul]
  · intro h
    calc
      x ^ (p ^ t) = x ^ (p ^ t - 1 + 1) := by rw [Nat.sub_add_cancel hp_pos]
      _ = x ^ (p ^ t - 1) * x := by rw [pow_succ]
      _ = -x := by rw [h, neg_one_mul]

end TowerSetup

/-! ### 2. Multiplicative Subgroups $\Delta$, Coset Representatives $\Gamma$, and Decomposition -/

section MultiplicativeDecomposition

/-- The unit-norm subgroup $\Delta = \{x \in \mathbb{F}_q : x^{p^t + 1} = 1\}$ of order
$p^t + 1$. -/
def deltaSet (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] (p t : ℕ) : Finset Fq :=
  Finset.univ.filter fun x : Fq ↦ x ^ (p ^ t + 1) = 1

variable {Fq : Type*} [Field Fq]

/-- Given $\alpha \in \mathbb{F}_q$, $\beta = \alpha^{p^t - 1}$ is the generator of the subgroup
$\Delta$ of order $p^t + 1$. -/
def betaOfGen (α : Fq) (p t : ℕ) : Fq :=
  α ^ (p ^ t - 1)

/-- The coset representative set $\Gamma = \{\alpha^j : 0 \le j \le p^t\}$ of size $p^t + 1$. -/
def gammaSet [DecidableEq Fq] (α : Fq) (p t : ℕ) : Finset Fq :=
  (Finset.range (p ^ t + 1)).image fun j ↦ α ^ j

/-- Membership in `deltaSet Fq p t`. -/
@[simp, grind =]
theorem mem_deltaSet_iff [Fintype Fq] [DecidableEq Fq] {p t : ℕ} {x : Fq} :
    x ∈ deltaSet Fq p t ↔ x ^ (p ^ t + 1) = 1 := by
  simp [deltaSet]

/-- Every element of `deltaSet Fq p t` is nonzero. -/
theorem ne_zero_of_mem_deltaSet [Fintype Fq] [DecidableEq Fq] {p t : ℕ}
    {x : Fq} (hx : x ∈ deltaSet Fq p t) :
    x ≠ 0 := by
  rintro rfl
  have h1 := mem_deltaSet_iff.mp hx
  rw [zero_pow (Nat.succ_ne_zero _)] at h1
  exact zero_ne_one h1

/-- Membership in `gammaSet α p t`. -/
@[grind =]
theorem mem_gammaSet_iff [DecidableEq Fq] {α : Fq} {p t : ℕ} {v : Fq} :
    v ∈ gammaSet α p t ↔ ∃ j < p ^ t + 1, α ^ j = v := by
  simp [gammaSet]

private lemma two_mul_pow_sub_one_eq {p t : ℕ} :
    p ^ (2 * t) - 1 = (p ^ t - 1) * (p ^ t + 1) := by
  calc
    p ^ (2 * t) - 1 = (p ^ t) ^ 2 - 1 ^ 2 := by rw [mul_comm 2 t, pow_mul, one_pow]
    _ = (p ^ t + 1) * (p ^ t - 1) := Nat.sq_sub_sq (p ^ t) 1
    _ = (p ^ t - 1) * (p ^ t + 1) := mul_comm _ _

/-- If $\alpha$ has multiplicative order $p^{2t} - 1$, then $\beta = \alpha^{p^t - 1}$ has order
$p^t + 1$. -/
theorem orderOf_betaOfGen {α : Fq} {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    (hα : orderOf α = p ^ (2 * t) - 1) :
    orderOf (betaOfGen α p t) = p ^ t + 1 := by
  have hp1 : 1 < p ^ t := Nat.one_lt_pow ht.ne' (Fact.out : p.Prime).one_lt
  have hne : p ^ t - 1 ≠ 0 := by omega
  rw [betaOfGen, orderOf_pow' α hne, hα, two_mul_pow_sub_one_eq,
    Nat.gcd_mul_right_left (p ^ t + 1) (p ^ t - 1),
    Nat.mul_div_cancel_left _ (by omega)]

/-- If $\alpha$ has multiplicative order $p^{2t} - 1$, then $\alpha^{p^t + 1}$ has order
$p^t - 1$. -/
theorem orderOf_pow_add_one {α : Fq} {p t : ℕ}
    (hα : orderOf α = p ^ (2 * t) - 1) :
    orderOf (α ^ (p ^ t + 1)) = p ^ t - 1 := by
  rw [orderOf_pow' α (Nat.succ_ne_zero _), hα, two_mul_pow_sub_one_eq,
    Nat.gcd_mul_left_left (p ^ t - 1) (p ^ t + 1),
    Nat.mul_div_cancel _ (Nat.succ_pos _)]

/-- When `orderOf α = p ^ (2 * t) - 1` and `0 < t`, `α ≠ 0`. -/
theorem gen_ne_zero {α : Fq} {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    (hα : orderOf α = p ^ (2 * t) - 1) :
    α ≠ 0 := by
  rintro rfl
  have hp1 : 1 < p ^ (2 * t) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  rw [orderOf_zero] at hα
  omega

/-- Every element of `gammaSet α p t` is nonzero when `orderOf α = p ^ (2 * t) - 1`. -/
theorem ne_zero_of_mem_gammaSet [DecidableEq Fq] {α : Fq} {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    (hα : orderOf α = p ^ (2 * t) - 1) {v : Fq} (hv : v ∈ gammaSet α p t) :
    v ≠ 0 := by
  obtain ⟨j, _, rfl⟩ := mem_gammaSet_iff.mp hv
  exact pow_ne_zero j (gen_ne_zero ht hα)

/-- The map $j \mapsto \beta^j = \alpha^{j(p^t - 1)}$ is injective on `Finset.range (p ^ t + 1)`
and its image is `deltaSet Fq p t`. -/
theorem deltaSet_eq_image_betaOfGen [Fintype Fq] [DecidableEq Fq] {α : Fq} {p t : ℕ}
    [Fact p.Prime] (ht : 0 < t) (hα : orderOf α = p ^ (2 * t) - 1) :
    deltaSet Fq p t = (Finset.range (p ^ t + 1)).image (fun j ↦ (betaOfGen α p t) ^ j) := by
  have hord := orderOf_betaOfGen ht hα
  have hinj : Set.InjOn (fun j ↦ (betaOfGen α p t) ^ j) (Finset.range (p ^ t + 1)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range, ← hord] at hi hj
    exact pow_injOn_Iio_orderOf hi hj hij
  have hsub : (Finset.range (p ^ t + 1)).image (fun j ↦ (betaOfGen α p t) ^ j) ⊆
      deltaSet Fq p t := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_deltaSet_iff, ← pow_mul, mul_comm j, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  have hle : (deltaSet Fq p t).card ≤ p ^ t + 1 := by
    let P : Polynomial Fq := Polynomial.X ^ (p ^ t + 1) - Polynomial.C 1
    have hP_deg : P.natDegree = p ^ t + 1 := Polynomial.natDegree_X_pow_sub_C (1 : Fq)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hd := congrArg Polynomial.natDegree h0
      rw [hP_deg, Polynomial.natDegree_zero] at hd
      exact Nat.succ_ne_zero _ hd
    have hsub_roots : deltaSet Fq p t ⊆ P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, mem_deltaSet_iff.mp hx]
    calc
      (deltaSet Fq p t).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p ^ t + 1 := hP_deg
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact hle

/-- The cardinality of $\Delta = \{x \in \mathbb{F}_q : x^{p^t + 1} = 1\}$ is $p^t + 1$. -/
theorem card_deltaSet [Fintype Fq] [DecidableEq Fq] {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    (hq : Fintype.card Fq = p ^ (2 * t)) :
    (deltaSet Fq p t).card = p ^ t + 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hord_g : orderOf (g : Fq) = p ^ (2 * t) - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]
  have hord := orderOf_betaOfGen ht hord_g
  have hinj : Set.InjOn (fun j ↦ (betaOfGen (g : Fq) p t) ^ j) (Finset.range (p ^ t + 1)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range, ← hord] at hi hj
    exact pow_injOn_Iio_orderOf hi hj hij
  rw [deltaSet_eq_image_betaOfGen ht hord_g, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The power map $v \mapsto v^{p^t - 1}$ is injective on `gammaSet α p t` and maps `gammaSet α p t`
bijectively onto `deltaSet Fq p t`. -/
theorem deltaSet_eq_image_gammaSet [Fintype Fq] [DecidableEq Fq] {α : Fq} {p t : ℕ}
    [Fact p.Prime] (ht : 0 < t) (hα : orderOf α = p ^ (2 * t) - 1) :
    deltaSet Fq p t = (gammaSet α p t).image (fun v ↦ v ^ (p ^ t - 1)) := by
  rw [deltaSet_eq_image_betaOfGen ht hα, gammaSet, Finset.image_image]
  refine Finset.image_congr fun j _ ↦ ?_
  dsimp [betaOfGen]
  rw [← pow_mul, mul_comm, pow_mul]

/-- The cardinality of $\Gamma = \{\alpha^j : 0 \le j \le p^t\}$ is $p^t + 1$. -/
theorem card_gammaSet [DecidableEq Fq] {α : Fq} {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    (hα : orderOf α = p ^ (2 * t) - 1) :
    (gammaSet α p t).card = p ^ t + 1 := by
  have hp1 : 1 < p ^ t := Nat.one_lt_pow ht.ne' (Fact.out : p.Prime).one_lt
  have hbound : p ^ t + 1 ≤ orderOf α := by
    rw [hα, two_mul_pow_sub_one_eq]
    have h1 : 1 ≤ p ^ t - 1 := by omega
    simpa using Nat.mul_le_mul_right (p ^ t + 1) h1
  have hinj : Set.InjOn (fun j ↦ α ^ j) (Finset.range (p ^ t + 1)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact pow_injOn_Iio_orderOf (hi.trans_le hbound) (hj.trans_le hbound) hij
  rw [gammaSet, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The map $v \mapsto v^{p^t - 1}$ is injective on `gammaSet α p t`. -/
theorem injOn_pow_sub_one_gammaSet [Fintype Fq] [DecidableEq Fq] {α : Fq} {p t : ℕ}
    [Fact p.Prime] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) :
    Set.InjOn (fun v : Fq ↦ v ^ (p ^ t - 1)) (gammaSet α p t) := by
  apply Finset.injOn_of_card_image_eq
  rw [← deltaSet_eq_image_gammaSet ht hα, card_deltaSet ht hq, card_gammaSet ht hα]

/-- Every $y \in \mathbb{F}_q^\times$ satisfies $y^{p^t - 1} \in \Delta$. -/
theorem pow_sub_one_mem_deltaSet [Fintype Fq] [DecidableEq Fq] {p t : ℕ}
    (hq : Fintype.card Fq = p ^ (2 * t)) {y : Fq} (hy : y ≠ 0) :
    y ^ (p ^ t - 1) ∈ deltaSet Fq p t := by
  rw [mem_deltaSet_iff, ← pow_mul, ← two_mul_pow_sub_one_eq, ← hq]
  exact FiniteField.pow_card_sub_one_eq_one y hy

/-- Unique coset decomposition $\mathbb{F}_q^\times = \mathbb{F}_{p^t}^\times \cdot \Gamma$: for
every nonzero $x \in \mathbb{F}_q$, there exist unique $u, v \in \mathbb{F}_q$ such that
$u \in \mathbb{F}_{p^t} \setminus \{0\}$, $v \in \Gamma$, and $x = u v$. -/
theorem existsUnique_subfieldFt_mul_gammaSet [Fintype Fq] [DecidableEq Fq] {α : Fq} {p t : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) Fq] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) {x : Fq} (hx : x ≠ 0) :
    ∃! uv : Fq × Fq,
      (uv.1 ∈ subfieldFt Fq p t ∧ uv.1 ≠ 0) ∧ uv.2 ∈ gammaSet α p t ∧ uv.1 * uv.2 = x := by
  have hx_delta : x ^ (p ^ t - 1) ∈ deltaSet Fq p t := pow_sub_one_mem_deltaSet hq hx
  rw [deltaSet_eq_image_gammaSet ht hα, Finset.mem_image] at hx_delta
  obtain ⟨v, hv_gamma, hv_pow⟩ := hx_delta
  have hv_ne : v ≠ 0 := ne_zero_of_mem_gammaSet ht hα hv_gamma
  let u : Fq := x * v⁻¹
  have hu_ne : u ≠ 0 := mul_ne_zero hx (inv_ne_zero hv_ne)
  have hu_mem : u ∈ subfieldFt Fq p t := by
    rw [mem_subfieldFt_iff_pow_sub_one hu_ne]
    dsimp [u]
    rw [mul_pow, inv_pow, ← hv_pow, mul_inv_cancel₀ (pow_ne_zero _ hv_ne)]
  refine ⟨(u, v), ⟨⟨hu_mem, hu_ne⟩, hv_gamma, inv_mul_cancel_right₀ hv_ne x⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨⟨hu'_mem, hu'_ne⟩, hv'_gamma, huv'⟩
  have hu'_pow : u' ^ (p ^ t - 1) = 1 := (mem_subfieldFt_iff_pow_sub_one hu'_ne).mp hu'_mem
  have hv'_pow : v' ^ (p ^ t - 1) = v ^ (p ^ t - 1) := by
    calc
      v' ^ (p ^ t - 1) = u' ^ (p ^ t - 1) * v' ^ (p ^ t - 1) := by rw [hu'_pow, one_mul]
      _ = (u' * v') ^ (p ^ t - 1) := (mul_pow u' v' _).symm
      _ = x ^ (p ^ t - 1) := by rw [huv']
      _ = v ^ (p ^ t - 1) := hv_pow.symm
  have hv_eq : v' = v :=
    injOn_pow_sub_one_gammaSet ht hq hα hv'_gamma hv_gamma hv'_pow
  have hu_eq : u' = u := by
    dsimp [u]
    rw [← huv', hv_eq, mul_inv_cancel_right₀ hv_ne]
  exact Prod.ext hu_eq hv_eq

/-- For every $x \in \Delta$, the fiber $\{y \in \mathbb{F}_q \setminus \{0\} : y^{p^t - 1} = x\}$
has cardinality $p^t - 1$. -/
theorem card_filter_pow_sub_one_eq_of_mem_deltaSet [Fintype Fq] [DecidableEq Fq] {p t : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) Fq] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    {x : Fq} (hx : x ∈ deltaSet Fq p t) :
    ((Finset.univ.erase (0 : Fq)).filter fun y : Fq ↦ y ^ (p ^ t - 1) = x).card = p ^ t - 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hord_g : orderOf (g : Fq) = p ^ (2 * t) - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]
  have hx' := hx
  rw [deltaSet_eq_image_gammaSet ht hord_g, Finset.mem_image] at hx'
  obtain ⟨v, hv_gamma, rfl⟩ := hx'
  have hv_ne : v ≠ 0 := ne_zero_of_mem_gammaSet ht hord_g hv_gamma
  let U : Finset Fq := Finset.univ.filter fun u : Fq ↦ u ∈ subfieldFt Fq p t ∧ u ≠ 0
  have hU_card : U.card = p ^ t - 1 := by
    have hU_eq : U = (Finset.univ.filter fun u : Fq ↦ u ∈ subfieldFt Fq p t).erase 0 := by
      ext u
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
    have hsub_card : (Finset.univ.filter fun u : Fq ↦ u ∈ subfieldFt Fq p t).card = p ^ t := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact natCard_subfieldFt hq
    have h0_mem : (0 : Fq) ∈ Finset.univ.filter (fun u : Fq ↦ u ∈ subfieldFt Fq p t) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ 0, (subfieldFt Fq p t).zero_mem⟩
    rw [hU_eq, Finset.card_erase_of_mem h0_mem, hsub_card]
  refine Eq.trans ?_ hU_card
  refine (Finset.card_bij (fun u _ ↦ u * v) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ hmul ↦ mul_right_cancel₀ hv_ne hmul) (fun y hy ↦ ?_)).symm
  · have hu' : u ∈ subfieldFt Fq p t ∧ u ≠ 0 := (Finset.mem_filter.mp hu).2
    rw [Finset.mem_filter, Finset.mem_erase]
    refine ⟨⟨mul_ne_zero hu'.2 hv_ne, Finset.mem_univ _⟩, ?_⟩
    rw [mul_pow, (mem_subfieldFt_iff_pow_sub_one hu'.2).mp hu'.1, one_mul]
  · rw [Finset.mem_filter, Finset.mem_erase] at hy
    refine ⟨y * v⁻¹, ?_, inv_mul_cancel_right₀ hv_ne y⟩
    have huv_ne : y * v⁻¹ ≠ 0 := mul_ne_zero hy.1.1 (inv_ne_zero hv_ne)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (mem_subfieldFt_iff_pow_sub_one huv_ne).mpr ?_, huv_ne⟩
    rw [mul_pow, inv_pow, hy.2, mul_inv_cancel₀ (pow_ne_zero _ hv_ne)]

end MultiplicativeDecomposition

/-! ### 3. Kloosterman Sums, Lemma 2.1, Lemma 2.2, and Lemma 2.3 -/

section KloostermanLemmas

/-- The canonical Kloosterman sum
$K_l(a) = \sum_{x \in \mathbb{F}_{p^l}^\times} \chi_l(a x + x^{-1})$ over a finite field $F$ with
respect to its canonical complex additive character `AddChar.FiniteField.stdAddChar F`. -/
noncomputable def kloostermanSumCanonical {F : Type*} [Field F] [Finite F] (a : F) : ℂ :=
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  AddChar.kloostermanSum (AddChar.FiniteField.stdAddChar F) a 1

/-- Definitional expansion of `kloostermanSumCanonical`. -/
theorem kloostermanSumCanonical_def {F : Type*} [Field F] [Finite F] [Fintype Fˣ] (a : F) :
    kloostermanSumCanonical a =
      ∑ x : Fˣ, AddChar.FiniteField.stdAddChar F (a * (x : F) + (↑x⁻¹ : F)) := by
  dsimp [kloostermanSumCanonical]
  rw [Subsingleton.elim (Fintype.ofFinite Fˣ) ‹Fintype Fˣ›, AddChar.kloostermanSum_def]
  simp

/-- **Lemma 2.1**: for any finite field $F$ (e.g. $\mathbb{F}_{p^l}$) and
$a \in F^\times$, $\|K_l(a)\| \le 2\sqrt{|F|}$. -/
theorem norm_kloostermanSumCanonical_le {F : Type*} [Field F] [Fintype F]
    {a : F} (ha : a ≠ 0) :
    ‖kloostermanSumCanonical a‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  dsimp [kloostermanSumCanonical]
  exact AddChar.norm_kloostermanSum_le_two_mul_sqrt_card
    (AddChar.FiniteField.stdAddChar_ne_one F) (Or.inl ha)

/-- **Lemma 2.2**: for any $a \in \mathbb{F}_{p^t}^\times \subseteq
\mathbb{F}_q^\times$ (where $|\mathbb{F}_q| = p^{2t}$ and $t > 0$),
\[
  \sum_{x \in \Delta} \chi(a x) = -K_t(a^2).
\] -/
theorem sum_deltaSet_stdAddChar_eq_neg_kloostermanSumCanonical
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] {p t : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    {a : subfieldFt Fq p t} (ha : a ≠ 0) :
    ∑ x ∈ deltaSet Fq p t, AddChar.FiniteField.stdAddChar Fq ((a : Fq) * x) =
      -kloostermanSumCanonical (a ^ 2) := by
  classical
  let Ft := subfieldFt Fq p t
  let χt := AddChar.FiniteField.stdAddChar Ft
  have hχt_prim : χt.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar Ft
  let F1 (s : Ft) : Finset Ftˣ := Finset.univ.filter fun u : Ftˣ ↦ (u : Ft) + (↑u⁻¹ : Ft) = s
  let F2 (s : Ft) : Finset Fq := (deltaSet Fq p t).filter fun x : Fq ↦ tracetm Fq p t x = s
  have hquad_factor {w w₀ : Fq} (hw : w ≠ 0) (hw₀ : w₀ ≠ 0)
      (hsum_eq : w + w⁻¹ = w₀ + w₀⁻¹) :
      w = w₀ ∨ w = w₀⁻¹ := by
    have h1 : w * w + 1 = w * (w + w⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ hw]
    have h2 : w₀ * w₀ + 1 = w₀ * (w₀ + w₀⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ hw₀]
    have hfac : w₀ * (w - w₀) * (w - w₀⁻¹) = 0 := by
      calc
        w₀ * (w - w₀) * (w - w₀⁻¹)
          = w₀ * (w * w + (w₀ * w₀⁻¹)) - w * (w₀ * w₀ + (w₀ * w₀⁻¹)) := by ring
        _ = w₀ * (w * w + 1) - w * (w₀ * w₀ + 1) := by rw [mul_inv_cancel₀ hw₀]
        _ = w₀ * (w * (w + w⁻¹)) - w * (w₀ * (w₀ + w₀⁻¹)) := by rw [h1, h2]
        _ = 0 := by rw [hsum_eq]; ring
    rcases mul_eq_zero.mp hfac with hleft | hright
    · rcases mul_eq_zero.mp hleft with hw₀0 | hww₀
      · exact (hw₀ hw₀0).elim
      · exact Or.inl (sub_eq_zero.mp hww₀)
    · exact Or.inr (sub_eq_zero.mp hright)
  have hfiber_le (s : Ft) : (F1 s).card + (F2 s).card ≤ 2 := by
    let R : Finset Fq :=
      (Finset.univ.erase 0).filter fun w : Fq ↦ w + w⁻¹ = (s : Fq)
    let f1 : Ftˣ → Fq := fun u ↦ ((u : Ft) : Fq)
    have hf1_inj : Function.Injective f1 :=
      fun u₁ u₂ h ↦ Units.ext (Subtype.ext h)
    have h1_sub : (F1 s).image f1 ⊆ R := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_filter, Finset.mem_erase]
      have hu_ne : ((u : Ft) : Fq) ≠ 0 := by
        exact_mod_cast u.ne_zero
      refine ⟨⟨hu_ne, Finset.mem_univ _⟩, ?_⟩
      have hval := congrArg (fun z : Ft ↦ (z : Fq)) hu.2
      simpa [f1] using hval
    have h2_sub : F2 s ⊆ R := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hw_ne : w ≠ 0 := ne_zero_of_mem_deltaSet hw.1
      rw [Finset.mem_filter, Finset.mem_erase]
      refine ⟨⟨hw_ne, Finset.mem_univ _⟩, ?_⟩
      have hpow : w ^ (p ^ t) = w⁻¹ := by
        apply mul_left_cancel₀ hw_ne
        rw [← pow_succ', mem_deltaSet_iff.mp hw.1, mul_inv_cancel₀ hw_ne]
      have htr := coe_tracetm_eq_add_pow hq w
      rw [hw.2, hpow] at htr
      exact htr.symm
    have hR_le : R.card ≤ 2 := by
      by_cases hR : R.Nonempty
      · obtain ⟨w₀, hw₀⟩ := hR
        rw [Finset.mem_filter, Finset.mem_erase] at hw₀
        have hsub : R ⊆ {w₀, w₀⁻¹} := by
          intro w hw
          rw [Finset.mem_filter, Finset.mem_erase] at hw
          rcases hquad_factor hw.1.1 hw₀.1.1 (hw.2.trans hw₀.2.symm) with hw_eq | hw_eq
          · rw [hw_eq]
            exact Finset.mem_insert_self w₀ {w₀⁻¹}
          · rw [hw_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀⁻¹)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.card_empty]
        omega
    by_cases hdisj : Disjoint ((F1 s).image f1) (F2 s)
    · calc
        (F1 s).card + (F2 s).card
          = ((F1 s).image f1).card + (F2 s).card := by
            rw [Finset.card_image_of_injective _ hf1_inj]
        _ = (((F1 s).image f1) ∪ (F2 s)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ R.card := Finset.card_le_card (Finset.union_subset h1_sub h2_sub)
        _ ≤ 2 := hR_le
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨w₀, hw1, hw2⟩ := hdisj
      have hw₀_R : w₀ ∈ R := h2_sub hw2
      rw [Finset.mem_filter, Finset.mem_erase] at hw₀_R
      obtain ⟨u₀, _, hw1_eq⟩ := Finset.mem_image.mp hw1
      subst hw1_eq
      have hw₀_frob : f1 u₀ ^ (p ^ t) = f1 u₀ := mem_subfieldFt_iff.mp (u₀ : Ft).2
      rw [Finset.mem_filter] at hw2
      have hw₀_inv : f1 u₀ ^ (p ^ t) = (f1 u₀)⁻¹ := by
        apply mul_left_cancel₀ hw₀_R.1.1
        rw [← pow_succ', mem_deltaSet_iff.mp hw2.1, mul_inv_cancel₀ hw₀_R.1.1]
      have hw₀_eq_inv : (f1 u₀)⁻¹ = f1 u₀ := hw₀_inv.symm.trans hw₀_frob
      have hR_singleton : R ⊆ {f1 u₀} := by
        intro w hw
        rw [Finset.mem_filter, Finset.mem_erase] at hw
        rcases hquad_factor hw.1.1 hw₀_R.1.1 (hw.2.trans hw₀_R.2.symm) with rfl | rfl
        · exact Finset.mem_singleton_self _
        · rw [hw₀_eq_inv]
          exact Finset.mem_singleton_self _
      have h1_le : (F1 s).card ≤ 1 := by
        rw [← Finset.card_image_of_injective _ hf1_inj]
        exact (Finset.card_le_card (h1_sub.trans hR_singleton)).trans (by simp)
      have h2_le : (F2 s).card ≤ 1 :=
        (Finset.card_le_card (h2_sub.trans hR_singleton)).trans (by simp)
      omega
  have hsum_cards : ∑ s : Ft, ((F1 s).card + (F2 s).card) = ∑ _s : Ft, 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hsum1 : (∑ s : Ft, (F1 s).card) = Fintype.card Ftˣ := by
      have h := (Finset.card_eq_sum_card_fiberwise
        (f := fun u : Ftˣ ↦ (u : Ft) + (↑u⁻¹ : Ft))
        (s := (Finset.univ : Finset Ftˣ))
        (t := (Finset.univ : Finset Ft)) (fun _ _ ↦ Finset.mem_univ _)).symm
      simpa only [F1, Finset.card_univ] using h
    have hsum2 : (∑ s : Ft, (F2 s).card) = (deltaSet Fq p t).card := by
      simpa [F2] using
        (Finset.card_eq_sum_card_fiberwise
          (f := fun x : Fq ↦ tracetm Fq p t x)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hcard_units : Fintype.card Ftˣ = p ^ t - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, natCard_subfieldFt hq]
    rw [hsum1, hsum2, hcard_units, card_subfieldFt hq, card_deltaSet ht hq]
    have hp_pos : 1 ≤ p ^ t := Nat.one_le_pow t p (Fact.out : p.Prime).pos
    omega
  have hfiber_eq (s : Ft) : (F1 s).card + (F2 s).card = 2 :=
    (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hfiber_le s).mp hsum_cards s (Finset.mem_univ s)
  have hdelta_sum :
      (∑ x ∈ deltaSet Fq p t, AddChar.FiniteField.stdAddChar Fq ((a : Fq) * x)) =
        ∑ s : Ft, ((F2 s).card : ℂ) * χt (a * s) := by
    have hterm (x : Fq) :
        AddChar.FiniteField.stdAddChar Fq ((a : Fq) * x) = χt (a * tracetm Fq p t x) := by
      rw [stdAddChar_eq_stdAddChar_subfieldFt_tracetm (p := p) (t := t)]
      congr 1
      change tracetm Fq p t (a • x) = a * tracetm Fq p t x
      rw [LinearMap.map_smul, smul_eq_mul]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fq ↦ tracetm Fq p t x)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  have hkloos_sum :
      kloostermanSumCanonical (a ^ 2) = ∑ s : Ft, ((F1 s).card : ℂ) * χt (a * s) := by
    let au : Ftˣ := Units.mk0 a ha
    have hbij :
        kloostermanSumCanonical (a ^ 2) =
          ∑ u : Ftˣ, χt (a * ((u : Ft) + (↑u⁻¹ : Ft))) := by
      rw [kloostermanSumCanonical_def (F := Ft) (a ^ 2)]
      refine (Finset.sum_bij (fun u _ ↦ au⁻¹ * u) (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ _ u₂ _ h ↦ mul_left_cancel h)
        (fun u _ ↦ ⟨au * u, Finset.mem_univ _, inv_mul_cancel_left au u⟩)
        (fun u _ ↦ ?_)).symm
      congr 1
      have h1 : ((au⁻¹ * u : Ftˣ) : Ft) = a⁻¹ * (u : Ft) := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val]
        rfl
      have h2 : ((↑(au⁻¹ * u)⁻¹ : Ftˣ) : Ft) = a * (↑u⁻¹ : Ft) := by
        rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
        rfl
      rw [h1, h2]
      calc
        a * ((u : Ft) + (↑u⁻¹ : Ft))
          = a * (a * a⁻¹) * (u : Ft) + a * (↑u⁻¹ : Ft) := by
            rw [mul_inv_cancel₀ ha]
            ring
        _ = a ^ 2 * (a⁻¹ * (u : Ft)) + a * (↑u⁻¹ : Ft) := by ring
    rw [hbij, ← Finset.sum_fiberwise_of_maps_to
      (g := fun u : Ftˣ ↦ (u : Ft) + (↑u⁻¹ : Ft))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  have hsum_zero :
      (∑ x ∈ deltaSet Fq p t, AddChar.FiniteField.stdAddChar Fq ((a : Fq) * x)) +
        kloostermanSumCanonical (a ^ 2) = 0 := by
    rw [hdelta_sum, hkloos_sum, ← Finset.sum_add_distrib]
    have hcomb :
        (∑ s : Ft, (((F2 s).card : ℂ) * χt (a * s) + ((F1 s).card : ℂ) * χt (a * s))) =
          2 * ∑ s : Ft, χt (s * a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hf : ((F2 s).card : ℂ) + ((F1 s).card : ℂ) = 2 := by
        exact_mod_cast (add_comm (F2 s).card (F1 s).card).trans (hfiber_eq s)
      rw [← add_mul, hf, mul_comm a s]
    rw [hcomb, AddChar.sum_mulShift a hχt_prim]
    split_ifs with h0
    · exact (ha h0).elim
    · simp
  exact eq_neg_of_add_eq_zero_left hsum_zero

/-- Binomial-coefficient identity underlying Waring's power-sum formula: for $1 \le i \le t$,
\[
  \frac{t + 1}{t + 1 - i} \binom{t + 1 - i}{i} +
    \frac{t}{t - (i - 1)} \binom{t - (i - 1)}{i - 1} =
    \frac{t + 2}{t + 2 - i} \binom{t + 2 - i}{i}.
\] -/
private lemma waring_coeff_recurrence {t i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) :
    ((t + 1 : ℂ) / ((t + 1 - i : ℕ) : ℂ)) * ((t + 1 - i).choose i : ℂ) +
      ((t : ℂ) / ((t - (i - 1) : ℕ) : ℂ)) * ((t - (i - 1)).choose (i - 1) : ℂ) =
      ((t + 2 : ℂ) / ((t + 2 - i : ℕ) : ℂ)) * ((t + 2 - i).choose i : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi1
  rw [add_comm 1 k]
  have hsub1 : t + 1 - (k + 1) = t - k := Nat.succ_sub_succ t k
  have hsub2 : t - (k + 1 - 1) = t - k := by simp
  have hsub3 : t + 2 - (k + 1) = t - k + 1 := by omega
  rw [hsub1, hsub2, hsub3, Nat.add_sub_cancel]
  set m := t - k
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hchoose1 : (k + 1 : ℂ) * (m.choose (k + 1) : ℂ) = (m : ℂ) * ((m - 1).choose k : ℂ) := by
    have h := Nat.add_one_mul_choose_eq (m - 1) k
    rw [Nat.sub_add_cancel hm_pos, mul_comm (m.choose (k + 1))] at h
    exact_mod_cast h.symm
  have hchoose2 : ((m + 1).choose (k + 1) : ℂ) =
      (m.choose (k + 1) : ℂ) + (m.choose k : ℂ) := by
    rw [Nat.choose_succ_succ m k]
    push_cast
    ring
  have hchoose3 : (k + 1 : ℂ) * ((m + 1).choose (k + 1) : ℂ) =
      (m + 1 : ℂ) * (m.choose k : ℂ) := by
    have h := Nat.add_one_mul_choose_eq m k
    rw [mul_comm ((m + 1).choose (k + 1))] at h
    exact_mod_cast h.symm
  have hsplit1 :
      ((t + 1 : ℂ) / (m : ℂ)) * (m.choose (k + 1) : ℂ) =
        (m.choose (k + 1) : ℂ) + ((m - 1).choose k : ℂ) := by
    have ht1 : (t + 1 : ℂ) = (m : ℂ) + (k + 1 : ℂ) := by
      have : t + 1 = m + (k + 1) := by omega
      exact_mod_cast this
    rw [ht1, add_div, div_self hm_ne, add_mul, one_mul, div_mul_eq_mul_div, hchoose1,
      mul_div_cancel_left₀ _ hm_ne]
  have hsplit3 :
      ((t + 2 : ℂ) / ((m + 1 : ℕ) : ℂ)) * ((m + 1).choose (k + 1) : ℂ) =
        ((m + 1).choose (k + 1) : ℂ) + (m.choose k : ℂ) := by
    have ht2 : (t + 2 : ℂ) = ((m + 1 : ℕ) : ℂ) + (k + 1 : ℂ) := by
      have : t + 2 = (m + 1) + (k + 1) := by omega
      exact_mod_cast this
    rw [ht2, add_div, div_self hm1_ne, add_mul, one_mul, div_mul_eq_mul_div, hchoose3]
    push_cast
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hm1_ne)]
  have hPascal : ((m - 1).choose k : ℂ) +
      ((t : ℂ) / (m : ℂ)) * (m.choose k : ℂ) = 2 * (m.choose k : ℂ) := by
    cases k with
    | zero =>
      have hmt : (t : ℂ) = (m : ℂ) := rfl
      rw [hmt, div_self hm_ne, Nat.choose_zero_right, Nat.choose_zero_right]
      ring
    | succ k' =>
      have hchoose_m : (m.choose (k' + 1) : ℂ) =
          ((m - 1).choose (k' + 1) : ℂ) + ((m - 1).choose k' : ℂ) := by
        have h : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
        conv_lhs => rw [h, Nat.choose_succ_succ]
        push_cast
        ring
      have hchoose_k' : (k' + 1 : ℂ) * (m.choose (k' + 1) : ℂ) =
          (m : ℂ) * ((m - 1).choose k' : ℂ) := by
        have h := Nat.add_one_mul_choose_eq (m - 1) k'
        rw [Nat.sub_add_cancel hm_pos, mul_comm (m.choose (k' + 1))] at h
        exact_mod_cast h.symm
      have ht_eq : (t : ℂ) = (m : ℂ) + (k' + 1 : ℂ) := by
        have : t = m + (k' + 1) := by omega
        exact_mod_cast this
      rw [ht_eq, add_div, div_self hm_ne, add_mul, one_mul, div_mul_eq_mul_div, hchoose_k',
        mul_div_cancel_left₀ _ hm_ne]
      linear_combination -hchoose_m
  rw [hsplit1, hsplit3, hchoose2]
  linear_combination hPascal

/-- **Waring's power-sum formula**: for any $\alpha, \beta \in \mathbb{C}$ and $t \ge 1$,
\[
  \alpha^t + \beta^t = \sum_{i = 0}^{\lfloor t / 2 \rfloor}
    (-1)^i \frac{t}{t - i} \binom{t - i}{i} (\alpha \beta)^i (\alpha + \beta)^{t - 2i}.
\] -/
theorem waring_pow_add_pow (α β : ℂ) {t : ℕ} (ht : 1 ≤ t) :
    α ^ t + β ^ t =
      ∑ i ∈ Finset.range (t / 2 + 1),
        (-1 : ℂ) ^ i * ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
          (α * β) ^ i * (α + β) ^ (t - 2 * i) := by
  let W : ℕ → ℂ := fun n ↦
    ∑ i ∈ Finset.range (n / 2 + 1),
      (-1 : ℂ) ^ i * ((n : ℂ) / ((n - i : ℕ) : ℂ)) * ((n - i).choose i : ℂ) *
        (α * β) ^ i * (α + β) ^ (n - 2 * i)
  have hrec : ∀ n, 1 ≤ n → W (n + 2) = (α + β) * W (n + 1) - (α * β) * W n := by
    intro n hn
    let f1 : ℕ → ℂ := fun i ↦
      (-1 : ℂ) ^ i * (((n + 1 : ℕ) : ℂ) / ((n + 1 - i : ℕ) : ℂ)) *
        ((n + 1 - i).choose i : ℂ) * (α * β) ^ i * (α + β) ^ (n + 2 - 2 * i)
    let f2 : ℕ → ℂ := fun i ↦
      if i = 0 then 0
      else (-1 : ℂ) ^ i * ((n : ℂ) / ((n - (i - 1) : ℕ) : ℂ)) *
        ((n - (i - 1)).choose (i - 1) : ℂ) * (α * β) ^ i * (α + β) ^ (n + 2 - 2 * i)
    have hWn1 : (α + β) * W (n + 1) = ∑ i ∈ Finset.range ((n + 2) / 2 + 1), f1 i := by
      dsimp [W]
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range ((n + 1) / 2 + 1),
          (α + β) * ((-1 : ℂ) ^ i * (((n + 1 : ℕ) : ℂ) / ((n + 1 - i : ℕ) : ℂ)) *
            ((n + 1 - i).choose i : ℂ) * (α * β) ^ i * (α + β) ^ (n + 1 - 2 * i)) = f1 i := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hpow : (α + β) * (α + β) ^ (n + 1 - 2 * i) = (α + β) ^ (n + 2 - 2 * i) := by
          rw [← pow_succ', show n + 1 - 2 * i + 1 = n + 2 - 2 * i by omega]
        dsimp [f1]
        linear_combination ((-1 : ℂ) ^ i * (((n + 1 : ℕ) : ℂ) / ((n + 1 - i : ℕ) : ℂ)) *
          ((n + 1 - i).choose i : ℂ) * (α * β) ^ i) * hpow
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni ↦ ?_
      rw [Finset.mem_range] at hi hni
      have hlt : n + 1 - i < i := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    have hWn : -(α * β) * W n = ∑ i ∈ Finset.range ((n + 2) / 2 + 1), f2 i := by
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      have hf20 : f2 0 = 0 := rfl
      rw [hf20, add_zero]
      dsimp [W]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hf2j : f2 (j + 1) =
          (-1 : ℂ) ^ (j + 1) * ((n : ℂ) / ((n - j : ℕ) : ℂ)) *
            ((n - j).choose j : ℂ) * (α * β) ^ (j + 1) * (α + β) ^ (n + 2 - 2 * (j + 1)) := by
        change (if j + 1 = 0 then 0 else _) = _
        rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero j h).elim), Nat.add_sub_cancel]
      rw [hf2j, show n + 2 - 2 * (j + 1) = n - 2 * j by omega,
        pow_succ (-1 : ℂ), pow_succ (α * β)]
      ring
    have hcomb : (α + β) * W (n + 1) - (α * β) * W n =
        ∑ i ∈ Finset.range ((n + 2) / 2 + 1), (f1 i + f2 i) := by
      rw [sub_eq_add_neg, ← neg_mul, hWn1, hWn, ← Finset.sum_add_distrib]
    rw [hcomb]
    dsimp [W]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hf20 : f2 0 = 0 := rfl
      rw [hf20, add_zero]
      dsimp [f1]
      have hn1_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn2_ne : (((n + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [div_self hn1_ne, div_self hn2_ne, Nat.choose_zero_right]
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hit : i ≤ n := by omega
      dsimp [f1, f2]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hi0 h).elim)]
      have hcoeff := waring_coeff_recurrence hi1 hit
      have hcast1 : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
      have hcast2 : ((n + 2 : ℕ) : ℂ) = (n + 2 : ℂ) := by push_cast; rfl
      rw [hcast1, hcast2]
      linear_combination ((-1 : ℂ) ^ i * (α * β) ^ i * (α + β) ^ (n + 2 - 2 * i)) * hcoeff.symm
  have hmain : ∀ m : ℕ,
      (α ^ (m + 1) + β ^ (m + 1) = W (m + 1)) ∧
        (α ^ (m + 2) + β ^ (m + 2) = W (m + 2)) := by
    intro m
    induction m with
    | zero =>
      constructor
      · dsimp [W]
        simp
      · dsimp [W]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
        ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec (m + 1) (by omega), ← ih.1, ← ih.2]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm 1 m]
  exact (hmain m).1

/-- **Carlitz--Waring explicit polynomial expansion** (Lidl--Niederreiter 1997, Theorem 5.46)
for any finite field extension $E / F$ of degree $t \ge 1$, nontrivial additive character $\psi$ on
$F$, and $a, b \in F^\times$:
\[
  K_E(\psi \circ \mathrm{Tr}_{E/F}; a, b) =
    -\sum_{i = 0}^{\lfloor t / 2 \rfloor}
      (-1)^{t - i} \frac{t}{t - i} \binom{t - i}{i} |F|^i K_F(\psi; a, b)^{t - 2i}.
\] -/
theorem kloostermanSum_comp_trace_eq_carlitz_waring
    {F E : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    [Field E] [Finite E] [Fintype Eˣ] [Algebra F E]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) (hfin : Module.finrank F E = t) :
    AddChar.kloostermanSum (ψ.compAddMonoidHom (Algebra.trace F E).toAddMonoidHom)
        (algebraMap F E a) (algebraMap F E b) =
      -∑ i ∈ Finset.range (t / 2 + 1),
        (-1 : ℂ) ^ (t - i) * ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
          (Fintype.card F : ℂ) ^ i * (AddChar.kloostermanSum ψ a b) ^ (t - 2 * i) := by
  obtain ⟨α, β, hsum, hmul⟩ := AddChar.exists_kloostermanSum_roots ψ a b
  rw [AddChar.kloostermanSum_comp_trace_eq_neg_pow_add_pow hψ ha hb hsum hmul ht hfin,
    waring_pow_add_pow α β ht]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [hmul, hsum]
  have hsign : (-1 : ℂ) ^ i * (-AddChar.kloostermanSum ψ a b) ^ (t - 2 * i) =
      (-1 : ℂ) ^ (t - i) * (AddChar.kloostermanSum ψ a b) ^ (t - 2 * i) := by
    rw [neg_eq_neg_one_mul (AddChar.kloostermanSum ψ a b), mul_pow]
    have h1 : (-1 : ℂ) ^ i * (-1 : ℂ) ^ (t - 2 * i) = (-1 : ℂ) ^ (t - i) := by
      have h3 : (-1 : ℂ) ^ (i + i) = 1 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [← pow_add]
      calc
        (-1 : ℂ) ^ (i + (t - 2 * i))
          = (-1 : ℂ) ^ (i + (t - 2 * i)) * (-1 : ℂ) ^ (i + i) := by rw [h3, mul_one]
        _ = (-1 : ℂ) ^ (i + (t - 2 * i) + (i + i)) := (pow_add (-1 : ℂ) _ _).symm
        _ = (-1 : ℂ) ^ (t - i + (i + i)) := by
            congr 1
            omega
        _ = (-1 : ℂ) ^ (t - i) * (-1 : ℂ) ^ (i + i) := pow_add (-1 : ℂ) _ _
        _ = (-1 : ℂ) ^ (t - i) := by rw [h3, mul_one]
    linear_combination (AddChar.kloostermanSum ψ a b) ^ (t - 2 * i) * h1
  linear_combination (((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
    (Fintype.card F : ℂ) ^ i) * hsign

/-- **Lemma 2.3 (Carlitz--Waring formula for $K_t(a)$ over $\mathbb{F}_{p^t}$,
Lidl--Niederreiter 1997, Theorem 5.46)**: for any $a \in \mathbb{F}_p^\times$ and $t \ge 1$
(note: `main.tex` line 154 prints $a \in F_q^*$ as a typographical slip for $a \in F_p^*$,
the domain of $K_1(a)$ in Lidl--Niederreiter Theorem 5.46),
\[
  K_t(a) = -\sum_{i = 0}^{\lfloor t / 2 \rfloor}
    (-1)^{t - i} \frac{t}{t - i} \binom{t - i}{i} p^i (K_1(a))^{t - 2i}.
\] -/
theorem kloostermanSumCanonical_eq_carlitz_waring
    {Fq : Type*} [Field Fq] [Fintype Fq] {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 1 ≤ t) (hq : Fintype.card Fq = p ^ (2 * t))
    {a : ZMod p} (ha : a ≠ 0) :
    kloostermanSumCanonical (algebraMap (ZMod p) (subfieldFt Fq p t) a) =
      -∑ i ∈ Finset.range (t / 2 + 1),
        (-1 : ℂ) ^ (t - i) * ((t : ℂ) / ((t - i : ℕ) : ℂ)) * ((t - i).choose i : ℂ) *
          (p : ℂ) ^ i * (kloostermanSumCanonical a) ^ (t - 2 * i) := by
  have hchar_eq :
      AddChar.FiniteField.stdAddChar (subfieldFt Fq p t) =
        (AddChar.FiniteField.stdAddChar (ZMod p)).compAddMonoidHom
          (trace1t Fq p t).toAddMonoidHom := by
    ext x
    rw [stdAddChar_subfieldFt_eq_comp_trace1t, AddChar.compAddMonoidHom_apply,
      LinearMap.toAddMonoidHom_coe, AddChar.FiniteField.stdAddChar_zmod_apply]
  let _ : Fintype (subfieldFt Fq p t)ˣ := Fintype.ofFinite _
  have h1 := kloostermanSum_comp_trace_eq_carlitz_waring
    (F := ZMod p) (E := subfieldFt Fq p t)
    (AddChar.FiniteField.stdAddChar_ne_one (ZMod p)) ha one_ne_zero ht (finrank_subfieldFt hq)
  dsimp only [kloostermanSumCanonical]
  rw [Subsingleton.elim (Fintype.ofFinite (ZMod p)ˣ) (inferInstance : Fintype (ZMod p)ˣ)]
  simpa only [hchar_eq, map_one, ZMod.card] using h1

end KloostermanLemmas

/-! ### 4. Lemma 2.4, Lemma 2.5, and Lemma 2.6 -/

section TraceRepAndPless

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- **Lemma 2.4**: for any generator $\alpha$ of $\mathbb{F}_q^\times$ and any
given $a \in \mathbb{F}_q^\times$, there is one and only one $v_a \in \Gamma$ such that
$\mathrm{Tr}_t^m(a v_a) = 0$. -/
theorem existsUnique_mem_gammaSet_tracetm_mul_eq_zero
    {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) {a : Fq} (ha : a ≠ 0) :
    ∃! v : Fq, v ∈ gammaSet α p t ∧ tracetm Fq p t (a * v) = 0 := by
  let _ : CharP Fq p := charP_of_algebra_zmod
  have hneg_one_pow : (-1 : Fq) ^ (p ^ t + 1) = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hp_odd
    · rw [CharTwo.neg_eq, one_pow]
    · exact Even.neg_one_pow (hp_odd.pow.add_odd odd_one)
  have ha_delta : -(a ^ (p ^ t - 1))⁻¹ ∈ deltaSet Fq p t := by
    rw [mem_deltaSet_iff, neg_eq_neg_one_mul, mul_pow, hneg_one_pow, one_mul, inv_pow,
      mem_deltaSet_iff.mp (pow_sub_one_mem_deltaSet hq ha), inv_one]
  rw [deltaSet_eq_image_gammaSet ht hα, Finset.mem_image] at ha_delta
  obtain ⟨v, hv_gamma, hv_pow⟩ := ha_delta
  have hv_ne : v ≠ 0 := ne_zero_of_mem_gammaSet ht hα hv_gamma
  have htr_zero : tracetm Fq p t (a * v) = 0 := by
    rw [tracetm_eq_zero_iff_pow_sub_one_eq_neg_one hq (mul_ne_zero ha hv_ne),
      mul_pow, hv_pow, mul_neg, mul_inv_cancel₀ (pow_ne_zero _ ha)]
  refine ⟨v, ⟨hv_gamma, htr_zero⟩, ?_⟩
  rintro v' ⟨hv'_gamma, htr'⟩
  have hv'_ne : v' ≠ 0 := ne_zero_of_mem_gammaSet ht hα hv'_gamma
  have hv'_pow : v' ^ (p ^ t - 1) = v ^ (p ^ t - 1) := by
    have h1 := (tracetm_eq_zero_iff_pow_sub_one_eq_neg_one hq (mul_ne_zero ha hv'_ne)).mp htr'
    rw [mul_pow] at h1
    rw [hv_pow]
    apply mul_left_cancel₀ (pow_ne_zero (p ^ t - 1) ha)
    rw [h1, mul_neg, mul_inv_cancel₀ (pow_ne_zero _ ha)]
  exact injOn_pow_sub_one_gammaSet ht hq hα hv'_gamma hv_gamma hv'_pow

/-- The unique representative $v_a \in \Gamma$ satisfying $\mathrm{Tr}_t^m(a v_a) = 0$ for
$a \in \mathbb{F}_q^\times$ (and $0$ when $a = 0$). -/
noncomputable def gammaTraceZeroRep
    (α : Fq) (p t : ℕ) [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) (a : Fq) : Fq :=
  if ha : a = 0 then 0
  else (existsUnique_mem_gammaSet_tracetm_mul_eq_zero ht hq hα ha).choose

/-- Specification of `gammaTraceZeroRep`: for $a \neq 0$, $v_a \in \Gamma$ and
$\mathrm{Tr}_t^m(a v_a) = 0$. -/
theorem gammaTraceZeroRep_spec
    {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) {a : Fq} (ha : a ≠ 0) :
    gammaTraceZeroRep α p t ht hq hα a ∈ gammaSet α p t ∧
      tracetm Fq p t (a * gammaTraceZeroRep α p t ht hq hα a) = 0 := by
  rw [gammaTraceZeroRep, dite_eq_right ha]
  exact (existsUnique_mem_gammaSet_tracetm_mul_eq_zero ht hq hα ha).choose_spec.1

/-- Uniqueness of `gammaTraceZeroRep`: any $v \in \Gamma$ with $\mathrm{Tr}_t^m(a v) = 0$ equals
`gammaTraceZeroRep α p t ht hq hα a`. -/
theorem gammaTraceZeroRep_unique
    {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) {a v : Fq} (ha : a ≠ 0)
    (hv : v ∈ gammaSet α p t) (htr : tracetm Fq p t (a * v) = 0) :
    v = gammaTraceZeroRep α p t ht hq hα a := by
  rw [gammaTraceZeroRep, dite_eq_right ha]
  exact (existsUnique_mem_gammaSet_tracetm_mul_eq_zero ht hq hα ha).choose_spec.2 v ⟨hv, htr⟩

/-- Canonical generator-independent formula for $v_a^{p^t - 1} \in \Delta$: for every
$a \in \mathbb{F}_q^\times$, $v_a^{p^t - 1} = -(a^{p^t - 1})^{-1}$, which lies in $\Delta$. -/
theorem gammaTraceZeroRep_pow_sub_one
    {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) {a : Fq} (ha : a ≠ 0) :
    (gammaTraceZeroRep α p t ht hq hα a) ^ (p ^ t - 1) = -(a ^ (p ^ t - 1))⁻¹ := by
  obtain ⟨hv_gamma, htr⟩ := gammaTraceZeroRep_spec ht hq hα ha
  have hv_ne : gammaTraceZeroRep α p t ht hq hα a ≠ 0 :=
    ne_zero_of_mem_gammaSet ht hα hv_gamma
  have h1 := (tracetm_eq_zero_iff_pow_sub_one_eq_neg_one hq (mul_ne_zero ha hv_ne)).mp htr
  rw [mul_pow] at h1
  apply mul_left_cancel₀ (pow_ne_zero (p ^ t - 1) ha)
  rw [h1, mul_neg, mul_inv_cancel₀ (pow_ne_zero _ ha)]

/-- For $a \neq 0$, $(v_a)^{p^t - 1} \in \Delta$. -/
theorem gammaTraceZeroRep_pow_sub_one_mem_deltaSet
    {α : Fq} {p t : ℕ} [Fact p.Prime] [Algebra (ZMod p) Fq]
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hα : orderOf α = p ^ (2 * t) - 1) {a : Fq} (ha : a ≠ 0) :
    (gammaTraceZeroRep α p t ht hq hα a) ^ (p ^ t - 1) ∈ deltaSet Fq p t :=
  pow_sub_one_mem_deltaSet hq
    (ne_zero_of_mem_gammaSet ht hα (gammaTraceZeroRep_spec ht hq hα ha).1)

/-- **Lemma 2.5 (first Pless power moment)**: for any linear code $C$ over
$\mathbb{F}_p$ of length $n = |\iota|$ and dimension $k$,
\[
  \sum_{j = 0}^n A_j(C) = p^k.
\] -/
theorem pless_power_moment_zero {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (C : TauCeti.LinearCode (ZMod p) ι) :
    ∑ j ∈ Finset.range (Fintype.card ι + 1), (C : Set (ι → ZMod p)).weightDistribution j =
      p ^ Module.finrank (ZMod p) C := by
  rw [Set.sum_weightDistribution (Set.toFinite (C : Set (ι → ZMod p)))]
  change Nat.card C = p ^ Module.finrank (ZMod p) C
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := C), Nat.card_zmod]

/-- **Lemma 2.5 (second Pless power moment)**: for any linear code $C$ over
$\mathbb{F}_p$ of length $n = |\iota|$ and dimension $k \ge 1$,
\[
  \sum_{j = 0}^n j A_j(C) = p^{k - 1}(p n - n - A_1^\perp).
\] -/
theorem pless_power_moment_one {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (C : TauCeti.LinearCode (ZMod p) ι) (hk : 1 ≤ Module.finrank (ZMod p) C) :
    (∑ j ∈ Finset.range (Fintype.card ι + 1),
        (j : ℤ) * ((C : Set (ι → ZMod p)).weightDistribution j : ℤ)) =
      (p : ℤ) ^ (Module.finrank (ZMod p) C - 1) *
        ((p : ℤ) * (Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) -
          ((Submodule.euclideanDual C : Set (ι → ZMod p)).weightDistribution 1 : ℤ)) := by
  set n := Fintype.card ι
  set k := Module.finrank (ZMod p) C
  have hmw := TauCeti.natCard_mul_weightDistribution_euclideanDual 1 C
  have hcardC : (Nat.card C : ℤ) = (p : ℤ) ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := C), Nat.card_zmod, Nat.cast_pow]
  rw [hcardC, Nat.card_zmod] at hmw
  have hkraw (j : ℕ) (hj : j ≤ n) :
      TauCeti.krawtchouk p n 1 j = ((p : ℤ) - 1) * (n : ℤ) - (p : ℤ) * (j : ℤ) := by
    rw [TauCeti.krawtchouk_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, Int.ofNat_sub hj]
    ring
  have hsum_kraw :
      (∑ j ∈ Finset.range (n + 1),
          ((C : Set (ι → ZMod p)).weightDistribution j : ℤ) * TauCeti.krawtchouk p n 1 j) =
        ((p : ℤ) - 1) * (n : ℤ) * (p : ℤ) ^ k -
          (p : ℤ) * ∑ j ∈ Finset.range (n + 1),
            (j : ℤ) * ((C : Set (ι → ZMod p)).weightDistribution j : ℤ) := by
    have h0 : (∑ j ∈ Finset.range (n + 1),
        ((C : Set (ι → ZMod p)).weightDistribution j : ℤ)) = (p : ℤ) ^ k := by
      exact_mod_cast pless_power_moment_zero C
    calc
      (∑ j ∈ Finset.range (n + 1),
          ((C : Set (ι → ZMod p)).weightDistribution j : ℤ) * TauCeti.krawtchouk p n 1 j)
        = ∑ j ∈ Finset.range (n + 1),
            (((C : Set (ι → ZMod p)).weightDistribution j : ℤ) * (((p : ℤ) - 1) * (n : ℤ)) -
              (p : ℤ) * ((j : ℤ) * ((C : Set (ι → ZMod p)).weightDistribution j : ℤ))) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hkraw j (Finset.mem_range_succ_iff.mp hj)]
          ring
      _ = ((p : ℤ) - 1) * (n : ℤ) * (p : ℤ) ^ k -
            (p : ℤ) * ∑ j ∈ Finset.range (n + 1),
              (j : ℤ) * ((C : Set (ι → ZMod p)).weightDistribution j : ℤ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h0, mul_comm]
  rw [hsum_kraw] at hmw
  have hpow : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hpow] at hmw
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp_ne
  linear_combination hmw

/-- **Lemma 2.6**: orthogonality of a nontrivial additive character $\psi$
over a finite field $E$:
\[
  \sum_{x \in E} \psi(z x) = \begin{cases} 0, & z \neq 0, \\ |E|, & z = 0. \end{cases}
\] -/
theorem sum_addChar_mul_eq_ite {E R : Type*} [Field E] [Fintype E] [DecidableEq E]
    [CommRing R] [IsDomain R] {ψ : AddChar E R} (hψ : ψ ≠ 1) (z : E) :
    ∑ x : E, ψ (z * x) = if z = 0 then (Fintype.card E : R) else 0 := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  simp_rw [mul_comm z]
  rw [AddChar.sum_mulShift z hprim]
  split_ifs <;> simp

end TraceRepAndPless

end Papers.arxiv_2407_10051
