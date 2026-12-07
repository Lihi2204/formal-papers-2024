module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Karishan Kumar, "On
   characterization of prime divisors of the index of a quadrinomial", arXiv:2408.14524,
   https://arxiv.org/abs/2408.14524. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2408_14524.DedekindCriterion
public import Papers.arxiv_2408_14524.QuadrinomialBase
import Mathlib.Algebra.Polynomial.RingDivision
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Special Index-Divisibility Criteria and Prime-Power Lifting Lemmas

This module proves the specialized prime-divisibility criteria for the index
$[\mathcal{O}_K : \mathbb{Z}[\theta]]$ and field discriminant $D_K$ attached to a monic
quadrinomial $f(X) = X^n + a X^{n-1} + b X + c$, together with the general prime-power
separable-lift Dedekind criterion used in the main classification:

1. **Repaired Lemma 2.5**: for $n \ge 3$ and a prime $p$ with $p \nmid a$,
   $p \mid b$, and $p \mid c$, we have $p \mid [\mathcal{O}_K : \mathbb{Z}[\theta]] \iff p^2 \mid c$
   (removing the extraneous condition $p^2 \nmid (ab - c)$ arising from the multiplicity-$1$
   factor $X + \bar{a}$).
2. **Lemma 2.6**: for an odd prime $p$ with $n > 4$, $abc \neq 0$, $n^2 = ak$,
   $p \mid a$, and $p \nmid b$, neither $D(f)$ nor $[\mathcal{O}_K : \mathbb{Z}[\theta]]$ is
   divisible by $p$.
3. **Proposition 1.5**: for an odd prime $p$ with $n > 4$, $abc \neq 0$, and
   $n^2 = ak$, if either ($p \nmid a$, $p \nmid c$, $p \mid b$, $p \mid n$) or ($p \nmid a$,
   $p \nmid b$, $p \mid c$, $p \mid n - 2$), then $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$
   and $p \nmid D(f)$.
4. **Repaired Proposition 1.4**: for an odd prime $p$ with $n > 4$, $abc \neq 0$,
   $n^2 = ak$, $p \nmid a$, $p \nmid b$, $p \mid c$, and $p \mid (n - 1)$, $p$ divides neither
   $D(f)$ nor the field discriminant $D_K$ unconditionally.
5. **Prime-power separable-lift criterion**: reduction of Dedekind's criterion when
   $\bar{f}(X) = \bar{L}(X) \bar{g}(X)^e$ ($e \ge 2$) with $\bar{g}$ separable and
   $\bar{L}$ monic of degree $\le 1$.

## Main declarations

* `Papers.arxiv_2408_14524.dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c_iff`,
  `Papers.arxiv_2408_14524.not_dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c`:
  repaired Lemma 2.5.
* `Papers.arxiv_2408_14524.not_dvd_discr_and_index_of_dvd_a_of_not_dvd_b`,
  `Papers.arxiv_2408_14524.not_dvd_index_of_dvd_a_of_not_dvd_b`: Lemma 2.6.
* `Papers.arxiv_2408_14524.not_dvd_discr_and_index_prop_1_5`: Proposition 1.5.
* `Papers.arxiv_2408_14524.not_dvd_field_discr_of_not_dvd_of_dvd_c_of_dvd_sub_one`: repaired
  Proposition 1.4.
* `Papers.arxiv_2408_14524.exists_sub_C_pow_prime_pow`,
  `Papers.arxiv_2408_14524.not_dvd_index_iff_forall_root_of_separable_pow`: prime-power
  Dedekind-criterion helpers.

## Source correspondence

* Proposition 1.4 (`\label{P1}`, lines 217–225):
  `not_dvd_field_discr_of_not_dvd_of_dvd_c_of_dvd_sub_one`.
* Proposition 1.5 (`\label{T2}`, lines 227–233): `not_dvd_discr_and_index_prop_1_5`.
* Lemma 2.5 (`\label{L6}`, lines 268–282):
  `dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c_iff`,
  `not_dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c`.
* Lemma 2.6 (`\label{L7}`, lines 284–306):
  `not_dvd_discr_and_index_of_dvd_a_of_not_dvd_b`, `not_dvd_index_of_dvd_a_of_not_dvd_b`.

## Formalization Notes

* In `arXiv:2408.14524v2`, Lemma 2.5 (`\label{L6}`, lines 268–282) and Theorem 1.2(3) (line 169)
  include an extra condition `p^2 ∤ (a b - c)` because the proof applies Dedekind's criterion to
  `x + \bar{a}`, which has multiplicity `1` (not `≥ 2`) in `\bar{f}(x) = x^{n-1}(x + \bar{a})`.
  The true condition is `p^2 ∣ c` (for `p ∣ index`) / `p^2 ∤ c` (for `p ∤ index`).
* Proposition 1.4 (`\label{P1}`, lines 217–225) relies on the sign error in `\label{E1}`; under
  its hypotheses, `p ∤ D(f)` and `p ∤ D_K` hold unconditionally.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-! ### 1. Repaired Lemma 2.5 -/

/-- **Repaired Lemma 2.5.** Let `θ` be an integral primitive element of `K` with
minimal polynomial `quadrinomial n a b c` (`3 ≤ n`), and let `p` be a prime with `p ∤ a`, `p ∣ b`,
and `p ∣ c`. Then `p ∣ [𝓞 K : ℤ[θ]]` if and only if `p ^ 2 ∣ c`. -/
theorem dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c_iff {K : Type*} [Field K]
    [NumberField K] (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 3 ≤ n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpa : ¬ (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    p ∣ θ.index ↔ (p : ℤ) ^ 2 ∣ c := by
  have hp : p.Prime := Fact.out
  have hp_nz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let φp := Int.castRingHom (ZMod p)
  have ha_nz : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hpa
  have hb0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hpb
  have hc0 : (c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hpc
  let φ : Fin 2 → (ZMod p)[X] := ![X, X + C (a : ZMod p)]
  let e : Fin 2 → ℕ := ![n - 1, 1]
  let Φ : Fin 2 → ℤ[X] := ![X, X + C a]
  let b₁ : ℤ := b / (p : ℤ)
  let c₁ : ℤ := c / (p : ℤ)
  let H : ℤ[X] := C b₁ * X + C c₁
  have hφ : ∀ i : Fin 2, Irreducible (φ i) := fun i ↦ by
    fin_cases i
    · exact Polynomial.irreducible_X
    · dsimp [φ]
      have h : X + C (a : ZMod p) = X - C (-(a : ZMod p)) := by rw [map_neg, sub_neg_eq_add]
      rw [h]
      exact Polynomial.irreducible_X_sub_C _
  have hφm : ∀ i : Fin 2, (φ i).Monic := fun i ↦ by
    fin_cases i
    · exact Polynomial.monic_X
    · exact Polynomial.monic_X_add_C (a : ZMod p)
  have hinj : Function.Injective φ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hc : (0 : ZMod p) = (a : ZMod p) := by
        simpa [φ] using congrArg (fun P : (ZMod p)[X] ↦ P.coeff 0) hij
      exact ha_nz hc.symm
    · exfalso
      have hc : (a : ZMod p) = 0 := by
        simpa [φ] using congrArg (fun P : (ZMod p)[X] ↦ P.coeff 0) hij
      exact ha_nz hc
    · rfl
  have he : ∀ i : Fin 2, 0 < e i := fun i ↦ by
    fin_cases i <;> dsimp [e] <;> omega
  have hΦ : ∀ i : Fin 2, (Φ i).map φp = φ i := fun i ↦ by
    fin_cases i <;> simp [φ, Φ, φp]
  have hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i : Fin 2, Φ i ^ e i := by
    rw [hmin, Fin.prod_univ_two]
    dsimp [Φ, e, H]
    rw [pow_one, quadrinomial_def]
    have hb_eq : (p : ℤ) * b₁ = b := Int.mul_ediv_cancel' hpb
    have hc_eq : (p : ℤ) * c₁ = c := Int.mul_ediv_cancel' hpc
    have hexp : n = (n - 1) + 1 := by omega
    calc
      C (p : ℤ) * (C b₁ * X + C c₁) = C ((p : ℤ) * b₁) * X + C ((p : ℤ) * c₁) := by
        simp only [mul_add, ← mul_assoc, ← C_mul]
      _ = C b * X + C c := by rw [hb_eq, hc_eq]
      _ = X ^ n + C a * X ^ (n - 1) + C b * X + C c - X ^ (n - 1) * (X + C a) := by
        nth_rw 1 [hexp]
        rw [pow_add, pow_one]
        ring
  have hded := dedekind_criterion_iff θ hφ hφm hinj he hΦ hH
  rw [← not_iff_not, hded, Fin.forall_fin_two]
  dsimp [φ, e, H]
  have hn1_ne : n - 1 ≠ 1 := by omega
  simp only [hn1_ne, false_or, true_or, and_true]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
    X_dvd_iff]
  simp only [coeff_add, coeff_C_mul, coeff_X, one_ne_zero, ↓reduceIte, mul_zero, coeff_C,
    zero_add, eq_intCast]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc_eq : c = (p : ℤ) * c₁ := (Int.mul_ediv_cancel' hpc).symm
  rw [hc_eq, sq]
  exact not_congr (mul_dvd_mul_iff_left hp_nz).symm

/-- Contrapositive form of repaired Lemma 2.5: under `3 ≤ n`, `p ∤ a`, `p ∣ b`,
and `p ∣ c`, we have `p ∤ [𝓞 K : ℤ[θ]]` if and only if `p ^ 2 ∤ c`. -/
theorem not_dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c {K : Type*} [Field K]
    [NumberField K] (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 3 ≤ n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpa : ¬ (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔ ¬ (p : ℤ) ^ 2 ∣ c :=
  not_congr (dvd_index_quadrinomial_of_not_dvd_a_of_dvd_b_of_dvd_c_iff θ hn hmin hpa hpb hpc)

/-! ### 2. Lemma 2.6, Proposition 1.5, and Repaired Proposition 1.4 -/

/-- **Lemma 2.6.** If `p` is an odd prime with `n > 4`, `abc ≠ 0`, `n^2 = a k`,
`p ∣ a`, and `p ∤ b`, then `p` divides neither `discr (quadrinomial n a b c)` nor
`[𝓞 K : ℤ[θ]]`. -/
theorem not_dvd_discr_and_index_of_dvd_a_of_not_dvd_b {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n k : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ))
    {p : ℕ} (hp : p.Prime) (hpa : (p : ℤ) ∣ a) (hpb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr ∧ ¬ p ∣ θ.index := by
  have hndvd_discr : ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr :=
    not_dvd_discr_quadrinomial_of_dvd_of_not_dvd (by omega) hp hsq hpa hpb
  refine ⟨hndvd_discr, θ.not_dvd_index_of_not_dvd_discr_minpoly ?_⟩
  rwa [hmin]

/-- Direct index statement of Lemma 2.6: under `n > 4`, `n^2 = a k`, `p` odd prime,
`p ∣ a`, and `p ∤ b`, we have `p ∤ [𝓞 K : ℤ[θ]]`. -/
theorem not_dvd_index_of_dvd_a_of_not_dvd_b {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n k : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ))
    {p : ℕ} (hp : p.Prime) (_hp_odd : Odd p) (hpa : (p : ℤ) ∣ a) (hpb : ¬ (p : ℤ) ∣ b) :
    ¬ p ∣ θ.index :=
  (not_dvd_discr_and_index_of_dvd_a_of_not_dvd_b θ hn hmin hsq hp hpa hpb).2

/-- **Proposition 1.5.** Let `θ` be an algebraic integer with minimal polynomial
`quadrinomial n a b c` (`n > 4`, `abc ≠ 0`, `n^2 = a k`). An odd prime `p` divides neither
`[𝓞 K : ℤ[θ]]` nor `D = discr (quadrinomial n a b c)` if either:
1. `p ∤ a`, `p ∤ c`, `p ∣ b`, and `p ∣ n`, or
2. `p ∤ a`, `p ∤ b`, `p ∣ c`, and `p ∣ (n - 2)`. -/
theorem not_dvd_discr_and_index_prop_1_5 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} (hp : p.Prime)
    (hcase : (¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ b ∧ p ∣ n) ∨
      (¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ ((n : ℤ) - 2))) :
    ¬ p ∣ θ.index ∧ ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr := by
  have hndvd_discr : ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr := by
    rcases hcase with ⟨hpa, hpc, hpb, hpn⟩ | ⟨_, hpb, hpc, hpn⟩
    · exact not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_b_of_dvd_n (by omega) hp hpa hpc hpb hpn
    · exact not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_two (by omega) hp hpb hpc hpn
  refine ⟨θ.not_dvd_index_of_not_dvd_discr_minpoly ?_, hndvd_discr⟩
  rwa [hmin]

/-- **Repaired Proposition 1.4.** Let `θ` be an algebraic integer with minimal
polynomial `quadrinomial n a b c` (`n > 4`, `abc ≠ 0`, `n^2 = a k`). For any prime `p` with
`p ∤ a`, `p ∤ b`, `p ∣ c`, and `p ∣ (n - 1)`, `p` divides neither `discr (quadrinomial n a b c)`
nor the field discriminant `NumberField.discr K`. -/
theorem not_dvd_field_discr_of_not_dvd_of_dvd_c_of_dvd_sub_one {K : Type*} [Field K]
    [NumberField K] (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} (hp : p.Prime)
    (hpa : ¬ (p : ℤ) ∣ a) (hpb : ¬ (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c)
    (hpn : (p : ℤ) ∣ ((n : ℤ) - 1)) :
    ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr ∧ ¬ (p : ℤ) ∣ NumberField.discr K := by
  have hndvd_discr : ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr :=
    not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_one (by omega) hp hpa hpb hpc hpn
  refine ⟨hndvd_discr, fun hdvdK ↦ hndvd_discr ?_⟩
  rw [← hmin, θ.discr_minpoly_eq_index_sq_mul_discr]
  exact dvd_mul_of_dvd_right hdvdK _

/-! ### 3. Prime-power expansion and separable-lift Dedekind criterion -/

/-- For any polynomial `G : ℤ[X]`, integer `b : ℤ`, prime `p`, and exponent `r : ℕ`, there exists
`W : ℤ[X]` such that `(G - C b) ^ (p ^ r) = G ^ (p ^ r) + C p * G * W + C ((-b) ^ (p ^ r))`. -/
theorem exists_sub_C_pow_prime_pow (G : ℤ[X]) (b : ℤ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ W : ℤ[X],
      (G - C b) ^ (p ^ r) = G ^ (p ^ r) + C (p : ℤ) * G * W + C ((-b) ^ (p ^ r)) := by
  let m : ℕ := p ^ r
  have hm_pos : 1 ≤ m := Nat.one_le_pow r p hp.pos
  have hsub : G - C b = G + C (-b) := by simp [sub_eq_add_neg]
  refine ⟨∑ j ∈ Finset.Ico 1 m,
      C (((m.choose j : ℕ) : ℤ) / (p : ℤ) * (-b) ^ (m - j)) * G ^ (j - 1), ?_⟩
  change (G - C b) ^ m = G ^ m + C (p : ℤ) * G * _ + C ((-b) ^ m)
  rw [hsub, add_pow G (C (-b)) m]
  have hsplit : Finset.range (m + 1) = insert 0 (insert m (Finset.Ico 1 m)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_notMem : 0 ∉ insert m (Finset.Ico 1 m) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hm_notMem : m ∉ Finset.Ico 1 m := by simp
  rw [hsplit, Finset.sum_insert h0_notMem, Finset.sum_insert hm_notMem]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_self, one_mul, Nat.choose_self, ← C_pow]
  have hmid :
      ∑ j ∈ Finset.Ico 1 m, G ^ j * C ((-b) ^ (m - j)) * (m.choose j : ℤ[X]) =
        C (p : ℤ) * G *
          ∑ j ∈ Finset.Ico 1 m,
            C (((m.choose j : ℕ) : ℤ) / (p : ℤ) * (-b) ^ (m - j)) * G ^ (j - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hdvd : (p : ℤ) ∣ ((m.choose j : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (hp.dvd_choose_pow (by omega : j ≠ 0) hj.2.ne)
    have hchoose : (m.choose j : ℤ[X]) = C (p : ℤ) * C (((m.choose j : ℕ) : ℤ) / (p : ℤ)) := by
      rw [← C_mul, Int.mul_ediv_cancel' hdvd, C_eq_natCast]
    have hpow : G ^ j = G * G ^ (j - 1) := by
      have hexp : j = 1 + (j - 1) := by omega
      nth_rw 1 [hexp]
      rw [pow_add, pow_one]
    rw [hchoose, hpow, C_mul]
    ring
  rw [hmid]
  ring

private theorem exists_pow_sub_pow_eq_C_mul (G U : ℤ[X]) (p : ℕ) :
    ∀ e : ℕ, 2 ≤ e →
      ∃ W₁ W₂ : ℤ[X],
        (G + C (p : ℤ) * U) ^ e - G ^ e = C (p : ℤ) * (G * W₁ + C (p : ℤ) * W₂)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => ⟨2 * U, U ^ 2, by ring⟩
  | m + 3, _ => by
    obtain ⟨W₁, W₂, ih⟩ := exists_pow_sub_pow_eq_C_mul G U p (m + 2) (by omega)
    refine ⟨(G + C (p : ℤ) * U) * W₁ + C (p : ℤ) * W₂ + U * G ^ (m + 1), C (p : ℤ) * U * W₂, ?_⟩
    have hstep :
        (G + C (p : ℤ) * U) ^ (m + 3) - G ^ (m + 3) =
          (G + C (p : ℤ) * U) * ((G + C (p : ℤ) * U) ^ (m + 2) - G ^ (m + 2)) +
            C (p : ℤ) * U * G ^ (m + 2) := by
      ring
    rw [hstep, ih]
    have hexp : m + 2 = (m + 1) + 1 := by omega
    nth_rw 1 [hexp]
    rw [pow_add, pow_one]
    ring

private theorem multiset_prod_eq_finset_prod_count_aux {M : Type*} [CommMonoid M] [DecidableEq M] :
    ∀ s : Multiset M, s.prod = ∏ x ∈ s.toFinset, x ^ s.count x := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha,
        ← Finset.mul_prod_erase s.toFinset (fun x ↦ x ^ (a ::ₘ s).count x) ha,
        ← Finset.mul_prod_erase s.toFinset (fun x ↦ x ^ s.count x) ha,
        Multiset.count_cons_self, pow_succ', ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
    · have hanot : a ∉ s := mt Multiset.mem_toFinset.mpr ha
      rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero_of_notMem hanot, zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [Multiset.count_cons_of_ne hxa]

private theorem separable_monic_eq_prod_normalizedFactors {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hg_mon : g.Monic) (hg_sep : g.Separable) :
    let nf := UniqueFactorizationMonoid.normalizedFactors g
    (∀ q ∈ nf.toFinset, Irreducible q ∧ q.Monic) ∧
      g = ∏ q ∈ nf.toFinset, q := by
  classical
  intro nf
  have hg_nz : g ≠ 0 := hg_mon.ne_zero
  have hsq : Squarefree g := hg_sep.squarefree
  have hq_props : ∀ q ∈ nf.toFinset, Irreducible q ∧ q.Monic := fun q hq ↦ by
    have hmem := (Polynomial.mem_normalizedFactors_iff hg_nz).mp (Multiset.mem_toFinset.mp hq)
    exact ⟨hmem.1, hmem.2.1⟩
  have hmult_mon : ∀ s : Multiset (ZMod p)[X], (∀ q ∈ s, q.Monic) → s.prod.Monic := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => exact monic_one
    | cons q s ih =>
      rw [Multiset.prod_cons]
      exact (hs q (Multiset.mem_cons_self q s)).mul
        (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
  have hnf_mon : nf.prod.Monic := hmult_mon nf fun q hq ↦
    ((Polynomial.mem_normalizedFactors_iff hg_nz).mp hq).2.1
  have hprod_eq : nf.prod = g := eq_of_monic_of_associated hnf_mon hg_mon
    (UniqueFactorizationMonoid.prod_normalizedFactors hg_nz)
  have hprod_count : g = ∏ q ∈ nf.toFinset, q ^ nf.count q :=
    hprod_eq.symm.trans (multiset_prod_eq_finset_prod_count_aux nf)
  have hcount : ∀ q ∈ nf.toFinset, nf.count q = 1 := fun q hq ↦ by
    have hpos : 0 < nf.count q := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)
    by_contra hne
    have hge2 : 2 ≤ nf.count q := by omega
    have hdvd : q * q ∣ g := by
      rw [← sq, hprod_count]
      exact (pow_dvd_pow q hge2).trans (Finset.dvd_prod_of_mem _ hq)
    exact (hq_props q hq).1.not_isUnit (hsq q hdvd)
  refine ⟨hq_props, hprod_count.trans ?_⟩
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [hcount q hq, pow_one]

private theorem irreducible_monic_zmod_of_natDegree_eq_one {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]}
    (hq_mon : q.Monic) (hq_deg : q.natDegree = 1) : Irreducible q := by
  have hq_eq : q = X - C (-q.coeff 0) := by
    ext i
    rw [coeff_sub, coeff_X, coeff_C]
    rcases i with _ | _ | i
    · simp
    · have h1 : q.coeff 1 = 1 := by rw [← hq_deg, coeff_natDegree, hq_mon.leadingCoeff]
      simp [h1]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 2),
        ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  rw [hq_eq]
  exact Polynomial.irreducible_X_sub_C _

/-- **Separable-lift prime-power Dedekind criterion.** Suppose `e ≥ 2`, `L_int` and `G_int` are
monic integer polynomials such that `L_int` has degree `≤ 1`, `G_int mod p` is separable, and
`C p * H = minpoly ℤ θ - L_int * G_int ^ e`. Then `p ∤ [𝓞 K : ℤ[θ]]` if and only if no root
`ζ : AlgebraicClosure (ZMod p)` of `G_int mod p` is a root of `H mod p`. -/
theorem not_dvd_index_iff_forall_root_of_separable_pow {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime] {e : ℕ} (he : 2 ≤ e)
    (L_int G_int H : ℤ[X]) (hL_mon : L_int.Monic) (hG_mon : G_int.Monic)
    (hL_deg : L_int.natDegree ≤ 1)
    (hG_sep : (G_int.map (Int.castRingHom (ZMod p))).Separable)
    (hH : C (p : ℤ) * H = minpoly ℤ θ.1 - L_int * G_int ^ e) :
    let φp := Int.castRingHom (ZMod p)
    ¬ p ∣ θ.index ↔
      ∀ ζ : AlgebraicClosure (ZMod p),
        aeval ζ (G_int.map φp) = 0 → aeval ζ (H.map φp) ≠ 0 := by
  classical
  intro φp
  have hp : p.Prime := Fact.out
  have hp_nz : (C (p : ℤ) : ℤ[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact_mod_cast hp.ne_zero
  set G_bar := G_int.map φp
  set L_bar := L_int.map φp
  have hG_bar_mon : G_bar.Monic := hG_mon.map φp
  have hL_bar_mon : L_bar.Monic := hL_mon.map φp
  obtain ⟨hq_props, hG_fact⟩ := separable_monic_eq_prod_normalizedFactors hG_bar_mon hG_sep
  let nf := UniqueFactorizationMonoid.normalizedFactors G_bar
  let S := nf.toFinset
  let G_lift : ℤ[X] := ∏ q ∈ S, zmodMonicLift q
  have hG_lift_map : G_lift.map φp = G_bar := by
    dsimp [G_lift]
    rw [Polynomial.map_prod, hG_fact]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    exact map_zmodMonicLift (hq_props q hq).2
  obtain ⟨U_g, hU_g⟩ : ∃ U_g : ℤ[X], C (p : ℤ) * U_g = G_lift - G_int :=
    Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) hG_lift_map
  have hG_lift_eq : G_lift = G_int + C (p : ℤ) * U_g := eq_add_of_sub_eq' hU_g.symm
  obtain ⟨W₁, W₂, hW⟩ := exists_pow_sub_pow_eq_C_mul G_int U_g p e he
  have hdiff_imp_eq : ∀ q ∈ S,
      (∃ D E : ℤ[X], C (p : ℤ) * (H - dedekindCofactor (minpoly ℤ θ.1) p) =
        C (p : ℤ) * (G_int * D + C (p : ℤ) * E)) →
      (q ∣ (dedekindCofactor (minpoly ℤ θ.1) p).map φp ↔ q ∣ H.map φp) := by
    intro q hq ⟨D, E, hD⟩
    have hsub_eq : H - dedekindCofactor (minpoly ℤ θ.1) p = G_int * D + C (p : ℤ) * E :=
      mul_left_cancel₀ hp_nz hD
    have hCp_map : (C (p : ℤ) : ℤ[X]).map φp = 0 := by
      rw [Polynomial.map_C, eq_intCast, Int.cast_natCast, CharP.cast_eq_zero, C_0]
    have hdvd_diff : q ∣ (H - dedekindCofactor (minpoly ℤ θ.1) p).map φp := by
      rw [hsub_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hCp_map, zero_mul,
        add_zero]
      have hqG : q ∣ G_bar := by
        rw [hG_fact]
        exact Finset.dvd_prod_of_mem _ hq
      exact hqG.trans (dvd_mul_right G_bar _)
    rw [Polynomial.map_sub] at hdvd_diff
    exact ⟨fun h1 ↦ by simpa using dvd_add h1 hdvd_diff,
      fun h2 ↦ by simpa using dvd_sub h2 hdvd_diff⟩
  have hroot_equiv : (∀ q ∈ S, ¬ q ∣ H.map φp) ↔
      ∀ ζ : AlgebraicClosure (ZMod p), aeval ζ G_bar = 0 → aeval ζ (H.map φp) ≠ 0 := by
    constructor
    · intro hall ζ hG0 hH0
      have hprod0 : ∏ q ∈ S, aeval ζ q = 0 := by
        rw [← map_prod, ← hG_fact]
        exact hG0
      obtain ⟨q, hq, hζq⟩ := Finset.prod_eq_zero_iff.mp hprod0
      apply hall q hq
      have hint : IsIntegral (ZMod p) ζ := ⟨q, (hq_props q hq).2, hζq⟩
      have hmin_dvd : minpoly (ZMod p) ζ ∣ q := minpoly.dvd (ZMod p) ζ hζq
      have hmin_eq : minpoly (ZMod p) ζ = q :=
        eq_of_monic_of_associated (minpoly.monic hint) (hq_props q hq).2
          ((minpoly.irreducible hint).associated_of_dvd (hq_props q hq).1 hmin_dvd)
      exact hmin_eq ▸ minpoly.dvd (ZMod p) ζ hH0
    · intro hall q hq hdvd
      have hdeg_ne : q.degree ≠ 0 := (degree_pos_of_irreducible (hq_props q hq).1).ne'
      obtain ⟨ζ, hζq⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) q hdeg_ne
      have hG0 : aeval ζ G_bar = 0 := by
        rw [hG_fact, map_prod]
        exact Finset.prod_eq_zero hq hζq
      obtain ⟨Q, hQ⟩ := hdvd
      exact hall ζ hG0 (by rw [hQ, map_mul, hζq, zero_mul])
  have hf_map : (minpoly ℤ θ.1).map φp = L_bar * G_bar ^ e := by
    have h0 : (C (p : ℤ) * H).map φp = 0 :=
      (Polynomial.map_intCastRingHom_zmod_eq_zero_iff _).mpr
        (by rw [← C_eq_natCast]; exact dvd_mul_right _ _)
    rw [hH, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow] at h0
    exact sub_eq_zero.mp h0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hL_deg with hdeg0 | hdeg1
  · have hL1 : L_int = 1 := eq_one_of_monic_natDegree_zero hL_mon hdeg0
    have hL_bar1 : L_bar = 1 := by simp [L_bar, hL1]
    have hfact_S : (minpoly ℤ θ.1).map φp = ∏ q : S, (q : (ZMod p)[X]) ^ e := by
      rw [hf_map, hL_bar1, one_mul, hG_fact, Finset.prod_coe_sort S (fun q ↦ q ^ e),
        Finset.prod_pow]
    rw [not_dvd_index_iff_dedekindCofactor_of_prod θ (fun q : S ↦ (hq_props q.1 q.2).1)
      (fun q : S ↦ (hq_props q.1 q.2).2) Subtype.val_injective (fun _ ↦ by omega) hfact_S]
    have hM := C_mul_dedekindCofactor_eq_sub_prod (fun q : S ↦ (hq_props q.1 q.2).1)
      (fun q : S ↦ (hq_props q.1 q.2).2) hfact_S
    have hprod_lift : ∏ q : S, zmodMonicLift (q : (ZMod p)[X]) ^ e = G_lift ^ e := by
      dsimp [G_lift]
      rw [Finset.prod_attach S (fun q ↦ zmodMonicLift q ^ e), Finset.prod_pow]
    have hD_exists : ∀ q ∈ S,
        q ∣ (dedekindCofactor (minpoly ℤ θ.1) p).map φp ↔ q ∣ H.map φp := by
      intro q hq
      refine hdiff_imp_eq q hq ⟨W₁, W₂, ?_⟩
      rw [mul_sub, hH, hM, hprod_lift, hG_lift_eq, hL1, one_mul, sub_sub_sub_cancel_left]
      exact hW
    have hiff_S : (∀ q : S, e = 1 ∨ ¬ (q : (ZMod p)[X]) ∣
        (dedekindCofactor (minpoly ℤ θ.1) p).map φp) ↔ ∀ q ∈ S, ¬ q ∣ H.map φp := by
      have he_ne1 : e ≠ 1 := by omega
      constructor
      · intro hall q hq
        exact mt (hD_exists q hq).mpr ((hall ⟨q, hq⟩).resolve_left he_ne1)
      · intro hall ⟨q, hq⟩
        exact Or.inr (mt (hD_exists q hq).mp (hall q hq))
    exact hiff_S.trans hroot_equiv
  · have hL_bar_deg : L_bar.natDegree = 1 := by rw [← hdeg1]; exact hL_mon.natDegree_map φp
    have hL_irr : Irreducible L_bar :=
      irreducible_monic_zmod_of_natDegree_eq_one hL_bar_mon hL_bar_deg
    let L_lift : ℤ[X] := zmodMonicLift L_bar
    obtain ⟨U_L, hU_L⟩ : ∃ U_L : ℤ[X], C (p : ℤ) * U_L = L_lift - L_int :=
      Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (map_zmodMonicLift hL_bar_mon)
    have hL_lift_eq : L_lift = L_int + C (p : ℤ) * U_L := eq_add_of_sub_eq' hU_L.symm
    have hdiff_alg :
        L_lift * G_lift ^ e - L_int * G_int ^ e =
          C (p : ℤ) * (G_int * (U_L * G_int ^ (e - 1) + L_int * W₁) +
            C (p : ℤ) * (L_int * W₂ + U_L * (G_int * W₁ + C (p : ℤ) * W₂))) := by
      have hexp : e = 1 + (e - 1) := by omega
      have hGpow : G_int ^ e = G_int * G_int ^ (e - 1) := by
        nth_rw 1 [hexp]; rw [pow_add, pow_one]
      have hpow_eq : (G_int + C (p : ℤ) * U_g) ^ e =
          G_int ^ e + C (p : ℤ) * (G_int * W₁ + C (p : ℤ) * W₂) := eq_add_of_sub_eq' hW
      rw [hL_lift_eq, hG_lift_eq, hpow_eq]
      calc
        (L_int + C (p : ℤ) * U_L) * (G_int ^ e + C (p : ℤ) * (G_int * W₁ + C (p : ℤ) * W₂)) -
            L_int * G_int ^ e =
            C (p : ℤ) * (U_L * G_int ^ e + L_int * G_int * W₁ +
              C (p : ℤ) * (L_int * W₂ + U_L * (G_int * W₁ + C (p : ℤ) * W₂))) := by ring
        _ = C (p : ℤ) * (G_int * (U_L * G_int ^ (e - 1) + L_int * W₁) +
              C (p : ℤ) * (L_int * W₂ + U_L * (G_int * W₁ + C (p : ℤ) * W₂))) := by
          nth_rw 1 [hGpow]; ring
    by_cases hL_mem : L_bar ∈ S
    · let exp : S → ℕ := fun q ↦ if q.1 = L_bar then e + 1 else e
      have hfact_S : (minpoly ℤ θ.1).map φp = ∏ q : S, (q : (ZMod p)[X]) ^ exp q := by
        rw [hf_map, hG_fact]
        let q₀ : S := ⟨L_bar, hL_mem⟩
        have hsplit1 : ∏ q ∈ S, q = L_bar * ∏ q ∈ S.erase q₀.1, q :=
          (Finset.mul_prod_erase S id hL_mem).symm
        have hsplit2 : ∏ q : S, (q : (ZMod p)[X]) ^ exp q =
            L_bar ^ (e + 1) * ∏ q ∈ Finset.univ.erase q₀, (q : (ZMod p)[X]) ^ exp q := by
          rw [← Finset.mul_prod_erase Finset.univ (fun q : S ↦ (q : (ZMod p)[X]) ^ exp q)
            (Finset.mem_univ q₀)]
          dsimp [q₀, exp]
          rw [ite_eq_left rfl]
        have herase_eq : (∏ q ∈ Finset.univ.erase q₀, (q : (ZMod p)[X]) ^ exp q) =
            ∏ q ∈ S.erase q₀.1, q ^ e := by
          refine Finset.prod_bij (fun (q : S) _ ↦ q.1)
            (fun q hq ↦
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h), q.2⟩)
            (fun q₁ _ q₂ _ h ↦ Subtype.ext h)
            (fun q hq ↦ ⟨⟨q, (Finset.mem_erase.mp hq).2⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hq).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, rfl⟩)
            (fun q hq ↦ ?_)
          have hne : q.1 ≠ L_bar := fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h)
          dsimp [exp]
          rw [ite_eq_right hne]
        rw [hsplit1, hsplit2, herase_eq, mul_pow, Finset.prod_pow]
        ring
      have hprod_lift : ∏ q : S, zmodMonicLift (q : (ZMod p)[X]) ^ exp q = L_lift * G_lift ^ e := by
        let q₀ : S := ⟨L_bar, hL_mem⟩
        have hsplit1 : G_lift = L_lift * ∏ q ∈ S.erase q₀.1, zmodMonicLift q := by
          dsimp [G_lift, L_lift, q₀]
          exact (Finset.mul_prod_erase S zmodMonicLift hL_mem).symm
        have hsplit2 : ∏ q : S, zmodMonicLift (q : (ZMod p)[X]) ^ exp q =
            L_lift ^ (e + 1) *
              ∏ q ∈ Finset.univ.erase q₀, zmodMonicLift (q : (ZMod p)[X]) ^ exp q := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun q : S ↦ zmodMonicLift (q : (ZMod p)[X]) ^ exp q) (Finset.mem_univ q₀)]
          dsimp [q₀, exp, L_lift]
          rw [ite_eq_left rfl]
        have herase_eq : (∏ q ∈ Finset.univ.erase q₀, zmodMonicLift (q : (ZMod p)[X]) ^ exp q) =
            ∏ q ∈ S.erase q₀.1, zmodMonicLift q ^ e := by
          refine Finset.prod_bij (fun (q : S) _ ↦ q.1)
            (fun q hq ↦
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h), q.2⟩)
            (fun q₁ _ q₂ _ h ↦ Subtype.ext h)
            (fun q hq ↦ ⟨⟨q, (Finset.mem_erase.mp hq).2⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hq).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, rfl⟩)
            (fun q hq ↦ ?_)
          have hne : q.1 ≠ L_bar := fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h)
          dsimp [exp]
          rw [ite_eq_right hne]
        rw [hsplit1, hsplit2, herase_eq, mul_pow, Finset.prod_pow]
        ring
      rw [not_dvd_index_iff_dedekindCofactor_of_prod θ (fun q : S ↦ (hq_props q.1 q.2).1)
        (fun q : S ↦ (hq_props q.1 q.2).2) Subtype.val_injective
        (fun q : S ↦ by dsimp [exp]; split_ifs <;> omega) hfact_S]
      have hM := C_mul_dedekindCofactor_eq_sub_prod (fun q : S ↦ (hq_props q.1 q.2).1)
        (fun q : S ↦ (hq_props q.1 q.2).2) hfact_S
      have hD_exists : ∀ q ∈ S,
          q ∣ (dedekindCofactor (minpoly ℤ θ.1) p).map φp ↔ q ∣ H.map φp := by
        intro q hq
        refine hdiff_imp_eq q hq ⟨U_L * G_int ^ (e - 1) + L_int * W₁,
          L_int * W₂ + U_L * (G_int * W₁ + C (p : ℤ) * W₂), ?_⟩
        rw [mul_sub, hH, hM, hprod_lift, sub_sub_sub_cancel_left]
        exact hdiff_alg
      have hiff_S : (∀ q : S, exp q = 1 ∨ ¬ (q : (ZMod p)[X]) ∣
          (dedekindCofactor (minpoly ℤ θ.1) p).map φp) ↔ ∀ q ∈ S, ¬ q ∣ H.map φp := by
        have hexp_ne : ∀ q : S, exp q ≠ 1 := fun q ↦ by dsimp [exp]; split_ifs <;> omega
        constructor
        · intro hall q hq
          exact mt (hD_exists q hq).mpr ((hall ⟨q, hq⟩).resolve_left (hexp_ne ⟨q, hq⟩))
        · intro hall ⟨q, hq⟩
          exact Or.inr (mt (hD_exists q hq).mp (hall q hq))
      exact hiff_S.trans hroot_equiv
    · let φ_opt : Option S → (ZMod p)[X] := fun o ↦ match o with
        | none => L_bar
        | some q => q.1
      let exp_opt : Option S → ℕ := fun o ↦ match o with
        | none => 1
        | some _ => e
      have hφ_opt : ∀ o, Irreducible (φ_opt o) := fun o ↦ by
        cases o with
        | none => exact hL_irr
        | some q => exact (hq_props q.1 q.2).1
      have hφm_opt : ∀ o, (φ_opt o).Monic := fun o ↦ by
        cases o with
        | none => exact hL_bar_mon
        | some q => exact (hq_props q.1 q.2).2
      have hinj_opt : Function.Injective φ_opt := by
        intro o₁ o₂ h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some q =>
            dsimp [φ_opt] at h
            exact False.elim (hL_mem (h ▸ q.2))
        | some q₁ =>
          cases o₂ with
          | none =>
            dsimp [φ_opt] at h
            exact False.elim (hL_mem (h.symm ▸ q₁.2))
          | some q₂ => exact congrArg some (Subtype.ext h)
      have hfact_opt : (minpoly ℤ θ.1).map φp = ∏ o : Option S, φ_opt o ^ exp_opt o := by
        rw [Fintype.prod_option, hf_map, hG_fact]
        dsimp [φ_opt, exp_opt]
        rw [pow_one, Finset.prod_attach S (fun q ↦ q ^ e), Finset.prod_pow]
      have hprod_lift : ∏ o : Option S, zmodMonicLift (φ_opt o) ^ exp_opt o =
          L_lift * G_lift ^ e := by
        rw [Fintype.prod_option]
        dsimp [φ_opt, exp_opt, L_lift, G_lift]
        rw [pow_one, Finset.prod_attach S (fun q ↦ zmodMonicLift q ^ e), Finset.prod_pow]
      rw [not_dvd_index_iff_dedekindCofactor_of_prod θ hφ_opt hφm_opt hinj_opt
        (fun o ↦ by cases o <;> dsimp [exp_opt] <;> omega) hfact_opt]
      have hM := C_mul_dedekindCofactor_eq_sub_prod hφ_opt hφm_opt hfact_opt
      have hD_exists : ∀ q ∈ S,
          q ∣ (dedekindCofactor (minpoly ℤ θ.1) p).map φp ↔ q ∣ H.map φp := by
        intro q hq
        refine hdiff_imp_eq q hq ⟨U_L * G_int ^ (e - 1) + L_int * W₁,
          L_int * W₂ + U_L * (G_int * W₁ + C (p : ℤ) * W₂), ?_⟩
        rw [mul_sub, hH, hM, hprod_lift, sub_sub_sub_cancel_left]
        exact hdiff_alg
      have hiff_opt : (∀ o : Option S, exp_opt o = 1 ∨ ¬ φ_opt o ∣
          (dedekindCofactor (minpoly ℤ θ.1) p).map φp) ↔ ∀ q ∈ S, ¬ q ∣ H.map φp := by
        rw [Option.forall]
        dsimp [φ_opt, exp_opt]
        have he_ne1 : e ≠ 1 := by omega
        constructor
        · intro ⟨_, hall⟩ q hq
          exact mt (hD_exists q hq).mpr ((hall ⟨q, hq⟩).resolve_left he_ne1)
        · intro hall
          exact ⟨Or.inl rfl, fun ⟨q, hq⟩ ↦ Or.inr (mt (hD_exists q hq).mp (hall q hq))⟩
      exact hiff_opt.trans hroot_equiv

end Papers.arxiv_2408_14524
