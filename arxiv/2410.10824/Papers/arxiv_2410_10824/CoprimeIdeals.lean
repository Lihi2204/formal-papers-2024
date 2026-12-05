module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, Kerry
   Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
   arXiv:2410.10824, https://arxiv.org/abs/2410.10824. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, and Kerry
Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
arXiv:2410.10824 (2025-05-04 staged source), https://arxiv.org/abs/2410.10824. Original paper
copyright (c) 2025 Amartya Goswami, Danielle Kleyn, and Kerry Porrill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_10824/README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DirichletRing
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Zero, Maximal, and Coprime-Vanishing Prime Ideals $P_m$ in $\mathcal{A}$

This module formalizes the zero and maximal prime ideals, the family of coprime-vanishing prime
ideals $P_m$, their minimal generating sets, and failure of the Bézout property for
$\mathcal{A} = \mathrm{ArithmeticFunction}\;\mathbb{C}$ from Section 2 (lines 248–370) of Goswami,
Kleyn, and Porrill, *"On structures of the ring of arithmetical functions: prime ideals and beyond"*
(`arXiv:2410.10824`):

* **Zero and maximal prime ideals**: primality of `⊥` and of the unique maximal ideal
  `IsLocalRing.maximalIdeal (ArithmeticFunction ℂ)`.
* **Coprime-vanishing prime ideals $P_m$**: for each $m \in \mathbb{N}$, the ideal
  `coprimeVanishingIdeal m` of arithmetic functions vanishing at all $n$ with $\gcd(m, n) = 1$, its
  realization as the kernel of a completely multiplicative twist endomorphism proving primality, its
  principal generator $\delta_p$ when $m = p$ is prime, its minimal generating set
  $\{\delta_q \mid q \in \mathrm{primeFactors}(m)\}$ of exact minimum cardinality
  $|\mathrm{primeFactors}(m)|$ for $m \ne 0$, and the corollary that $\mathcal{A}$ is not a Bézout
  domain (witnessed by non-principality of $P_6$).

## Main declarations

* `Papers.arxiv_2410_10824.isPrime_bot_complex`,
  `Papers.arxiv_2410_10824.isPrime_maximalIdeal_complex`: primality of `⊥` and
  `IsLocalRing.maximalIdeal (ArithmeticFunction ℂ)`.
* `Papers.arxiv_2410_10824.coprimeVanishingIdeal`,
  `Papers.arxiv_2410_10824.isPrime_coprimeVanishingIdeal`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_eq_span_single_of_prime`,
  `Papers.arxiv_2410_10824.isPrincipal_coprimeVanishingIdeal_of_prime`: definition, primality, and
  prime principality of $P_m$.
* `Papers.arxiv_2410_10824.coprimeVanishingIdeal_eq_span_primeFactors`,
  `Papers.arxiv_2410_10824.fg_coprimeVanishingIdeal`,
  `Papers.arxiv_2410_10824.card_primeFactors_le_card_of_span_eq_coprimeVanishingIdeal`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_prod_prime_pow`,
  `Papers.arxiv_2410_10824.le_card_of_span_eq_coprimeVanishingIdeal_prod_prime_pow`: explicit
  basis generators and sharp lower bound on generator cardinality for $P_m$.
* `Papers.arxiv_2410_10824.not_isPrincipal_coprimeVanishingIdeal_six`,
  `Papers.arxiv_2410_10824.not_isBezout_complex`: non-principality of $P_6$ and failure of the
  Bézout property for `ArithmeticFunction ℂ`.

## Source correspondence

* Source file: `saar.tex` (`arXiv:2410.10824`, lines 248–370):
  * Line 248 (zero and maximal prime ideals): `isPrime_bot_complex`, `isPrime_maximalIdeal_complex`.
  * `\label{P_m}` (lines 259–275): `coprimeVanishingIdeal`, `mem_coprimeVanishingIdeal_iff`,
    `mem_coprimeVanishingIdeal_iff_ne_zero`, `coprimeVanishingIdeal_zero`,
    `coprimeVanishingIdeal_one`, `isPrime_coprimeVanishingIdeal`.
  * `\label{ppid}` (lines 277–295): `single_mem_coprimeVanishingIdeal_iff_of_prime`,
    `coprimeVanishingIdeal_eq_span_single_of_prime`, `isPrincipal_coprimeVanishingIdeal_of_prime`.
  * `\label{P_m generators}` (lines 297–362): `coprimeVanishingIdeal_eq_span_primeFactors`,
    `fg_coprimeVanishingIdeal`, `card_primeFactors_le_card_of_span_eq_coprimeVanishingIdeal`,
    `coprimeVanishingIdeal_prod_prime_pow`,
    `le_card_of_span_eq_coprimeVanishingIdeal_prod_prime_pow`.
  * Lines 364–370 (non-Bézout corollary): `not_isPrincipal_coprimeVanishingIdeal_six`,
    `not_isBezout_complex`.

## Formalization Notes

* **Formalization note on convention at $n = 0$**: In Mathlib, `ArithmeticFunction R` maps `0 ↦ 0`
  by definition, so `{f | ∀ n : ℕ, m.gcd n = 1 → f n = 0}` and
  `{f | ∀ n : ℕ, n ≠ 0 → m.gcd n = 1 → f n = 0}` define the identical subset of
  `ArithmeticFunction ℂ` (`mem_coprimeVanishingIdeal_iff_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2410_10824

open ArithmeticFunction Finset Nat

private lemma finset_sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma prime_dvd_finset_prod_iff {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-! ### Zero and maximal prime ideals of `ArithmeticFunction ℂ` -/

/-- The zero ideal `⊥` in `ArithmeticFunction ℂ` is a prime ideal because `ArithmeticFunction ℂ` is
an integral domain. -/
theorem isPrime_bot_complex : (⊥ : Ideal (ArithmeticFunction ℂ)).IsPrime :=
  ⟨bot_ne_top, fun h ↦ by simpa only [Submodule.mem_bot] using eq_zero_or_eq_zero_of_mul_eq_zero h⟩

/-- The unique maximal ideal `IsLocalRing.maximalIdeal (ArithmeticFunction ℂ)` is a prime ideal. -/
theorem isPrime_maximalIdeal_complex :
    (IsLocalRing.maximalIdeal (ArithmeticFunction ℂ)).IsPrime :=
  (IsLocalRing.maximalIdeal.isMaximal (ArithmeticFunction ℂ)).isPrime

/-! ### Coprime-vanishing prime ideals $P_m$ -/

private def coprimeIndicator (m : ℕ) : ArithmeticFunction ℂ where
  toFun n := if n ≠ 0 ∧ m.gcd n = 1 then 1 else 0
  map_zero' := by simp

private lemma coprimeIndicator_apply (m n : ℕ) :
    coprimeIndicator m n = if n ≠ 0 ∧ m.gcd n = 1 then 1 else 0 := rfl

private lemma isCompletelyMultiplicative_coprimeIndicator (m : ℕ) :
    (coprimeIndicator m).IsCompletelyMultiplicative := by
  refine IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp [coprimeIndicator_apply], ?_⟩
  intro a b ha hb
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [coprimeIndicator_apply, coprimeIndicator_apply, coprimeIndicator_apply]
  by_cases hca : m.Coprime a <;> by_cases hcb : m.Coprime b
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hab, hca.mul_right hcb⟩).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨ha, hca⟩).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hb, hcb⟩).elim, mul_one]
  · have hb0 : (if b ≠ 0 ∧ m.gcd b = 1 then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ (hcb h.2).elim
    rw [ite_eq_right_iff.mpr fun h ↦ (hcb (Nat.Coprime.coprime_mul_left_right h.2)).elim,
      hb0, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hca (Nat.Coprime.coprime_mul_right_right h.2)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hca h.2).elim, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hca (Nat.Coprime.coprime_mul_right_right h.2)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hca h.2).elim, zero_mul]

/-- For `m : ℕ`, the ideal $P_m = \{f \in \mathcal{A} \mid \forall n,\; \gcd(m, n) = 1 \implies
f(n) = 0\}$ in `ArithmeticFunction ℂ`. -/
def coprimeVanishingIdeal (m : ℕ) : Ideal (ArithmeticFunction ℂ) where
  carrier := {f | ∀ n : ℕ, m.gcd n = 1 → f n = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg n hcop := by simp [hf n hcop, hg n hcop]
  smul_mem' h f hf n hcop := by
    rw [smul_eq_mul, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    have huv_eq : u * v = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hcop_uv : m.Coprime (u * v) := huv_eq.symm ▸ hcop
    simp [hf v hcop_uv.coprime_mul_left_right]

theorem coprimeVanishingIdeal_def (m : ℕ) :
    (coprimeVanishingIdeal m : Set (ArithmeticFunction ℂ)) =
      {f | ∀ n : ℕ, m.gcd n = 1 → f n = 0} := rfl

@[simp, grind =]
theorem mem_coprimeVanishingIdeal_iff {m : ℕ} {f : ArithmeticFunction ℂ} :
    f ∈ coprimeVanishingIdeal m ↔ ∀ n : ℕ, m.gcd n = 1 → f n = 0 := Iff.rfl

/-- Membership in `coprimeVanishingIdeal m` is equivalent to vanishing on all positive (nonzero)
integers coprime to `m`, since every `f : ArithmeticFunction ℂ` satisfies `f 0 = 0`. -/
theorem mem_coprimeVanishingIdeal_iff_ne_zero {m : ℕ} {f : ArithmeticFunction ℂ} :
    f ∈ coprimeVanishingIdeal m ↔ ∀ n : ℕ, n ≠ 0 → m.gcd n = 1 → f n = 0 := by
  rw [mem_coprimeVanishingIdeal_iff]
  refine ⟨fun h n _ hcop ↦ h n hcop, fun h n hcop ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact f.map_zero
  · exact h n hn hcop

/-- At `m = 0`, `coprimeVanishingIdeal 0` equals the maximal ideal of `ArithmeticFunction ℂ`. -/
@[simp]
theorem coprimeVanishingIdeal_zero :
    coprimeVanishingIdeal 0 = IsLocalRing.maximalIdeal (ArithmeticFunction ℂ) := by
  ext f
  rw [mem_coprimeVanishingIdeal_iff, mem_maximalIdeal_iff_apply_one_eq_zero]
  simp

/-- At `m = 1`, `coprimeVanishingIdeal 1` is the zero ideal `⊥`. -/
@[simp]
theorem coprimeVanishingIdeal_one : coprimeVanishingIdeal 1 = ⊥ := by
  ext f
  rw [mem_coprimeVanishingIdeal_iff, Submodule.mem_bot, ArithmeticFunction.ext_iff]
  simp

private lemma coprimeVanishingIdeal_eq_ker (m : ℕ) :
    coprimeVanishingIdeal m =
      RingHom.ker (IsCompletelyMultiplicative.pmulRingHom (coprimeIndicator m)
        (isCompletelyMultiplicative_coprimeIndicator m)) := by
  ext f
  rw [mem_coprimeVanishingIdeal_iff_ne_zero, RingHom.mem_ker,
    IsCompletelyMultiplicative.pmulRingHom_apply, ArithmeticFunction.ext_iff]
  refine ⟨fun h n ↦ ?_, fun h n hn hcop ↦ ?_⟩
  · rw [pmul_apply, zero_apply, coprimeIndicator_apply]
    split_ifs with hc
    · rw [one_mul, h n hc.1 hc.2]
    · exact zero_mul (f n)
  · have hn_eq := h n
    rwa [pmul_apply, zero_apply, coprimeIndicator_apply,
      ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hn, hcop⟩).elim, one_mul] at hn_eq

/-- For every `m : ℕ`, `coprimeVanishingIdeal m` is a prime ideal of `ArithmeticFunction ℂ`. -/
theorem isPrime_coprimeVanishingIdeal (m : ℕ) : (coprimeVanishingIdeal m).IsPrime := by
  rw [coprimeVanishingIdeal_eq_ker]
  exact RingHom.ker_isPrime _

/-! ### Principal prime ideals $P_p$ and minimal generating sets of $P_m$ -/

private lemma single_one_mul_apply {d : ℕ} (hd : d ≠ 0) (g : ArithmeticFunction ℂ) (n : ℕ) :
    (single d (1 : ℂ) * g) n = if d ∣ n then g (n / d) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply]
  by_cases hdn : d ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    rw [Finset.sum_eq_single (d, n / d)]
    · simp [hd]
    · rintro ⟨u, v⟩ huv hne
      have huv_eq : u * v = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
      have hud : u ≠ d := by
        rintro rfl
        exact hne (Prod.ext rfl (mul_left_cancel₀ hd (huv_eq.trans hmul.symm)))
      simp [single_apply_of_ne hud]
    · exact fun hmem ↦ (hmem (Nat.mem_divisorsAntidiagonal.mpr ⟨hmul, hn⟩)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hdn h).elim]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    have huv_eq : u * v = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hud : u ≠ d := fun hud ↦ hdn ⟨v, hud ▸ huv_eq.symm⟩
    simp [single_apply_of_ne hud]

/-- For a prime `p` and any `m : ℕ`, the basis indicator `single p (1 : ℂ)` belongs to
`coprimeVanishingIdeal m` if and only if `p ∣ m`. -/
theorem single_mem_coprimeVanishingIdeal_iff_of_prime {m p : ℕ} (hp : p.Prime) :
    single p (1 : ℂ) ∈ coprimeVanishingIdeal m ↔ p ∣ m := by
  rw [mem_coprimeVanishingIdeal_iff]
  refine ⟨fun h ↦ ?_, fun hpm n hcop ↦ ?_⟩
  · by_contra hndvd
    have hcop : m.gcd p = 1 := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hp0 := h p hcop
    rw [single_apply_self hp.ne_zero] at hp0
    exact one_ne_zero hp0
  · have hnp : n ≠ p := fun hnp ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm (hnp ▸ dvd_rfl))
    exact single_apply_of_ne hnp 1

/-- When `p` is a rational prime, `coprimeVanishingIdeal p` is generated by the single Kronecker
basis element `single p (1 : ℂ)`. -/
theorem coprimeVanishingIdeal_eq_span_single_of_prime {p : ℕ} (hp : p.Prime) :
    coprimeVanishingIdeal p = Ideal.span {single p (1 : ℂ)} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <|
    (single_mem_coprimeVanishingIdeal_iff_of_prime hp).mpr dvd_rfl))
  let g : ArithmeticFunction ℂ := { toFun := fun k ↦ f (p * k), map_zero' := by simp }
  rw [Ideal.mem_span_singleton]
  refine ⟨g, ArithmeticFunction.ext fun n ↦ ?_⟩
  rw [single_one_mul_apply hp.ne_zero]
  by_cases hpn : p ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hpn).elim]
    change f n = f (p * (n / p))
    rw [Nat.mul_div_cancel' hpn]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hpn h).elim]
    exact hf n (hp.coprime_iff_not_dvd.mpr hpn)

/-- When `p` is a rational prime, `coprimeVanishingIdeal p` is a principal ideal. -/
theorem isPrincipal_coprimeVanishingIdeal_of_prime {p : ℕ} (hp : p.Prime) :
    (coprimeVanishingIdeal p).IsPrincipal :=
  ⟨⟨single p (1 : ℂ), coprimeVanishingIdeal_eq_span_single_of_prime hp⟩⟩

/-- For every nonzero `m : ℕ`, `coprimeVanishingIdeal m` is generated as an ideal by
`{single q (1 : ℂ) | q ∈ m.primeFactors}`. -/
theorem coprimeVanishingIdeal_eq_span_primeFactors {m : ℕ} (hm : m ≠ 0) :
    coprimeVanishingIdeal m =
      Ideal.span ((fun q ↦ single q (1 : ℂ)) '' (m.primeFactors : Set ℕ)) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · let g : ℕ → ArithmeticFunction ℂ := fun q ↦
      { toFun := fun k ↦ if k ≠ 0 ∧ (m.gcd (q * k)).minFac = q then f (q * k) else 0
        map_zero' := by simp }
    have hsum_eq : f = ∑ q ∈ m.primeFactors, single q (1 : ℂ) * g q := by
      ext n
      rw [finset_sum_apply]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      by_cases hcop : m.gcd n = 1
      · rw [hf n hcop]
        symm
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        obtain ⟨hqp, hqm, _⟩ := Nat.mem_primeFactors.mp hq
        have hqn : ¬ q ∣ n := fun hqn ↦ hqp.not_dvd_one (hcop ▸ Nat.dvd_gcd hqm hqn)
        rw [single_one_mul_apply hqp.ne_zero, ite_eq_right_iff.mpr fun h ↦ (hqn h).elim]
      · let q₀ := (m.gcd n).minFac
        have hq₀p : q₀.Prime := Nat.minFac_prime hcop
        have hq₀_dvd : q₀ ∣ m.gcd n := Nat.minFac_dvd (m.gcd n)
        have hq₀m : q₀ ∣ m := hq₀_dvd.trans (Nat.gcd_dvd_left m n)
        have hq₀n : q₀ ∣ n := hq₀_dvd.trans (Nat.gcd_dvd_right m n)
        have hq₀_mem : q₀ ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₀p, hq₀m, hm⟩
        symm
        rw [Finset.sum_eq_single q₀]
        · rw [single_one_mul_apply hq₀p.ne_zero, ite_eq_left_iff.mpr fun h ↦ (h hq₀n).elim]
          have hmul : q₀ * (n / q₀) = n := Nat.mul_div_cancel' hq₀n
          have hdiv_ne : n / q₀ ≠ 0 := fun h0 ↦ hn (by rw [← hmul, h0, mul_zero])
          change (if n / q₀ ≠ 0 ∧ (m.gcd (q₀ * (n / q₀))).minFac = q₀ then
            f (q₀ * (n / q₀)) else 0) = f n
          rw [hmul, ite_eq_left_iff.mpr fun h ↦ (h ⟨hdiv_ne, rfl⟩).elim]
        · intro q hq hqq₀
          obtain ⟨hqp, _, _⟩ := Nat.mem_primeFactors.mp hq
          rw [single_one_mul_apply hqp.ne_zero]
          split_ifs with hqn
          · have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqn
            change (if n / q ≠ 0 ∧ (m.gcd (q * (n / q))).minFac = q then
              f (q * (n / q)) else 0) = 0
            rw [hmul]
            exact ite_eq_right_iff.mpr fun h ↦ (hqq₀ h.2.symm).elim
          · rfl
        · exact fun hnot ↦ (hnot hq₀_mem).elim
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    exact Ideal.mul_mem_right (g q) _ (Ideal.subset_span ⟨q, hq, rfl⟩)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hqp, hqm, _⟩ := Nat.mem_primeFactors.mp hq
    exact (single_mem_coprimeVanishingIdeal_iff_of_prime hqp).mpr hqm

/-- For every nonzero `m : ℕ`, `coprimeVanishingIdeal m` is a finitely generated ideal. -/
theorem fg_coprimeVanishingIdeal {m : ℕ} (hm : m ≠ 0) : (coprimeVanishingIdeal m).FG := by
  classical
  refine ⟨m.primeFactors.image fun q ↦ single q (1 : ℂ), ?_⟩
  rw [Finset.coe_image, ← coprimeVanishingIdeal_eq_span_primeFactors hm]

private lemma card_le_of_le_maximalIdeal_of_single_mem {I : Ideal (ArithmeticFunction ℂ)}
    (hI1 : ∀ f ∈ I, f 1 = 0) {T : Finset ℕ} (hT_prime : ∀ p ∈ T, p.Prime)
    (hT_mem : ∀ p ∈ T, single p (1 : ℂ) ∈ I)
    {S : Finset (ArithmeticFunction ℂ)}
    (hS : Ideal.span (S : Set (ArithmeticFunction ℂ)) = I) :
    T.card ≤ S.card := by
  classical
  let ev : ArithmeticFunction ℂ → (T → ℂ) := fun g p ↦ g p.1
  let W : Submodule ℂ (T → ℂ) := Submodule.span ℂ ((S.image ev : Finset (T → ℂ)) : Set (T → ℂ))
  have hev_mem : ∀ h ∈ Ideal.span (S : Set (ArithmeticFunction ℂ)), h ∈ I ∧ ev h ∈ W := by
    intro h hh
    refine Submodule.span_induction (p := fun h _ ↦ h ∈ I ∧ ev h ∈ W)
      (fun s hs ↦ ⟨hS ▸ Ideal.subset_span hs,
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem ev hs))⟩)
      ⟨I.zero_mem, W.zero_mem⟩
      (fun x y _ _ hx hy ↦ ⟨I.add_mem hx.1 hy.1, W.add_mem hx.2 hy.2⟩)
      (fun a x _ hx ↦ ⟨I.mul_mem_left a hx.1, ?_⟩) hh
    have hmul_ev : ev (a * x) = (a 1) • ev x := by
      ext ⟨p, hpT⟩
      have hp : p.Prime := hT_prime p hpT
      change (a * x) p = a 1 * x p
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun u v ↦ a u * x v,
        hp.sum_divisors, Nat.div_self hp.pos, Nat.div_one, hI1 x hx.1, mul_zero, zero_add]
    rw [smul_eq_mul, hmul_ev]
    exact W.smul_mem (a 1) hx.2
  have hW_top : W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    let f : ArithmeticFunction ℂ := ∑ p ∈ T.attach, single p.1 (v p)
    have hf_mem : f ∈ I := by
      refine I.sum_mem fun p _ ↦ ?_
      have hsingle : single p.1 (v p) = single 1 (v p) * single p.1 (1 : ℂ) := by
        rw [single_mul, one_mul, mul_one]
      rw [hsingle]
      exact I.mul_mem_left _ (hT_mem p.1 p.2)
    have hev_f : ev f = v := by
      ext ⟨q, hqT⟩
      change (∑ p ∈ T.attach, single p.1 (v p)) q = v ⟨q, hqT⟩
      rw [finset_sum_apply, Finset.sum_eq_single ⟨q, hqT⟩]
      · exact single_apply_self (hT_prime q hqT).ne_zero _
      · intro p _ hpq
        have hval : q ≠ p.1 := fun heq ↦ hpq (Subtype.ext heq.symm)
        exact single_apply_of_ne hval _
      · exact fun hnot ↦ (hnot (Finset.mem_attach T ⟨q, hqT⟩)).elim
    rw [← hev_f]
    exact (hev_mem f (hS.symm ▸ hf_mem)).2
  have hcard_T : T.card = Module.finrank ℂ (⊤ : Submodule ℂ (T → ℂ)) := by
    rw [finrank_top, Module.finrank_pi ℂ, Fintype.card_coe]
  rw [hcard_T, ← hW_top]
  exact (finrank_span_le_card ((S.image ev : Finset (T → ℂ)) : Set (T → ℂ))).trans <| by
    rw [Finset.toFinset_coe]
    exact Finset.card_image_le

/-- For any `m : ℕ`, every finite generating set `S` of `coprimeVanishingIdeal m` has cardinality
at least `m.primeFactors.card`. -/
theorem card_primeFactors_le_card_of_span_eq_coprimeVanishingIdeal {m : ℕ}
    {S : Finset (ArithmeticFunction ℂ)}
    (hS : Ideal.span (S : Set (ArithmeticFunction ℂ)) = coprimeVanishingIdeal m) :
    m.primeFactors.card ≤ S.card :=
  card_le_of_le_maximalIdeal_of_single_mem (I := coprimeVanishingIdeal m)
    (fun _ hf ↦ hf 1 (Nat.gcd_one_right m))
    (fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1)
    (fun _ hp ↦ (single_mem_coprimeVanishingIdeal_iff_of_prime
      (Nat.mem_primeFactors.mp hp).1).mpr (Nat.mem_primeFactors.mp hp).2.1)
    hS

private lemma primeFactors_prod_prime_pow {k : ℕ} {q α : Fin k → ℕ}
    (hq_prime : ∀ i, (q i).Prime) (hα : ∀ i, 1 ≤ α i) :
    (∏ i : Fin k, q i ^ α i).primeFactors = Finset.univ.image q := by
  have hm0 : (∏ i : Fin k, q i ^ α i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (α i) (hq_prime i).ne_zero
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_image]
  refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ?_⟩
  · obtain ⟨i, _, hpi⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
    exact ⟨i, Finset.mem_univ i,
      ((Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp (hp.dvd_of_dvd_pow hpi)).symm⟩
  · subst hi
    refine ⟨hq_prime i, ?_, hm0⟩
    exact (dvd_pow_self (q i) (by have := hα i; omega)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- For a prime-power product $m = \prod_{i : \mathrm{Fin}\;k} q_i^{\alpha_i}$ with primes $q_i$
and exponents $\alpha_i \ge 1$, `coprimeVanishingIdeal m` is spanned by
`{single (q i) (1 : ℂ) | i : Fin k}`. -/
theorem coprimeVanishingIdeal_prod_prime_pow {k : ℕ} {q α : Fin k → ℕ}
    (hq_prime : ∀ i, (q i).Prime) (hα : ∀ i, 1 ≤ α i) :
    coprimeVanishingIdeal (∏ i : Fin k, q i ^ α i) =
      Ideal.span (Set.range fun i ↦ single (q i) (1 : ℂ)) := by
  have hm0 : (∏ i : Fin k, q i ^ α i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (α i) (hq_prime i).ne_zero
  rw [coprimeVanishingIdeal_eq_span_primeFactors hm0, primeFactors_prod_prime_pow hq_prime hα,
    Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  rfl

/-- For $m = \prod_{i : \mathrm{Fin}\;k} q_i^{\alpha_i}$ with pairwise distinct primes $q_i$ and
exponents $\alpha_i \ge 1$, `coprimeVanishingIdeal m` cannot be generated by fewer than `k`
elements. -/
theorem le_card_of_span_eq_coprimeVanishingIdeal_prod_prime_pow {k : ℕ} {q α : Fin k → ℕ}
    (hq_inj : Function.Injective q) (hq_prime : ∀ i, (q i).Prime) (hα : ∀ i, 1 ≤ α i)
    {S : Finset (ArithmeticFunction ℂ)}
    (hS : Ideal.span (S : Set (ArithmeticFunction ℂ)) =
      coprimeVanishingIdeal (∏ i : Fin k, q i ^ α i)) :
    k ≤ S.card := by
  have hle := card_primeFactors_le_card_of_span_eq_coprimeVanishingIdeal hS
  rwa [primeFactors_prod_prime_pow hq_prime hα, Finset.card_image_of_injective _ hq_inj,
    Finset.card_fin] at hle

/-! ### Non-principality of $P_6$ and failure of the Bézout property -/

/-- The finitely generated prime ideal `coprimeVanishingIdeal 6` is not principal. -/
theorem not_isPrincipal_coprimeVanishingIdeal_six :
    ¬ (coprimeVanishingIdeal 6).IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  have hspan : Ideal.span (({g} : Finset (ArithmeticFunction ℂ)) : Set (ArithmeticFunction ℂ)) =
      coprimeVanishingIdeal 6 := by
    simpa using hg.symm
  have hle := card_primeFactors_le_card_of_span_eq_coprimeVanishingIdeal hspan
  have h2 : 2 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have h3 : 3 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩
  have hsub : ({2, 3} : Finset ℕ) ⊆ (6 : ℕ).primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx3
    · exact h2
    · exact Finset.mem_singleton.mp hx3 ▸ h3
  have hcard2 : 2 ≤ (6 : ℕ).primeFactors.card := by
    simpa using Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  omega

/-- The Dirichlet ring `ArithmeticFunction ℂ` is not a Bézout ring. -/
theorem not_isBezout_complex : ¬ IsBezout (ArithmeticFunction ℂ) := fun hB ↦
  not_isPrincipal_coprimeVanishingIdeal_six <|
    IsBezout.isPrincipal_of_FG (coprimeVanishingIdeal 6)
      (fg_coprimeVanishingIdeal (by decide : (6 : ℕ) ≠ 0))

end Papers.arxiv_2410_10824
