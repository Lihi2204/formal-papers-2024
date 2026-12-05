module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Behzadipour, Henk Koppelaar, Peyman
   Nasehpour, "Algebraic properties of Indigenous semirings", arXiv:2412.02118,
   https://arxiv.org/abs/2412.02118, DOI: https://doi.org/10.1142/S2811007225500051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2412_02118.AdjoinZero
public import Papers.arxiv_2412_02118.EntireSemirings
public import Papers.arxiv_2412_02118.IndigenousPresemirings
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Nat.GCD.Basic

/-!
# Distinguished Elements of Polynomials and Formal Power Series over Indigenous Semirings

Formalization of Section 4 of Behzadipour, Koppelaar, and Nasehpour,
*Algebraic properties of Indigenous semirings* (`arXiv:2412.02118`), characterizing zero-divisors,
nilpotent elements, units, idempotent elements, and irreducible quadratic polynomials of the form
$\alpha X^2 + \beta$ over the Indigenous semiring $S_k$.

## Main declarations

* `Papers.arxiv_2412_02118.noZeroDivisors_powerSeries_of_noZeroDivisors`,
  `Papers.arxiv_2412_02118.indigenousSemiring_polynomial_noZeroDivisors`, and
  `Papers.arxiv_2412_02118.indigenousSemiring_powerSeries_noZeroDivisors`: entireness of formal
  power series over any entire commutative semiring, and in particular of $S_k[X]$ and $S_k[[X]]$.
* `Papers.arxiv_2412_02118.isNilpotent_indigenousSemiring_iff`,
  `Papers.arxiv_2412_02118.isNilpotent_polynomial_indigenousSemiring_iff`, and
  `Papers.arxiv_2412_02118.isNilpotent_powerSeries_indigenousSemiring_iff`: $0$ is the only
  nilpotent element in $S_k$, $S_k[X]$, and $S_k[[X]]$.
* `Papers.arxiv_2412_02118.isUnit_indigenousSemiring_iff`,
  `Papers.arxiv_2412_02118.isUnit_polynomial_indigenousSemiring_iff`, and
  `Papers.arxiv_2412_02118.isUnit_powerSeries_indigenousSemiring_iff`: $1$ is the unique unit
  of $S_k$, $S_k[X]$, and $S_k[[X]]$.
* `Papers.arxiv_2412_02118.isIdempotentElem_indigenousSemiring_iff` and
  `Papers.arxiv_2412_02118.isIdempotentElem_polynomial_indigenousSemiring_iff`: the idempotent
  elements of $S_k$ and $S_k[X]$ are precisely $0$, $1$, and $m$.
* `Papers.arxiv_2412_02118.isIdempotentElem_powerSeries_coeff_iff` and
  `Papers.arxiv_2412_02118.isIdempotentElem_powerSeries_indigenousSemiring_iff`: complete
  characterization of idempotent elements of $S_k[[X]]$ via subsemigroups of $(\mathbb{N}_+, +)$.
* `Papers.arxiv_2412_02118.irreducible_quadratic_indigenousSemiring_iff`: complete
  characterization of irreducible quadratic polynomials $\alpha X^2 + \beta \in S_k[X]$ with
  $\alpha \neq 0$.

## Source correspondence

* Section 4 (entireness and nilpotents of $S_k[X]$ and $S_k[[X]]$):
  `noZeroDivisors_powerSeries_of_noZeroDivisors`,
  `indigenousSemiring_polynomial_noZeroDivisors`,
  `indigenousSemiring_powerSeries_noZeroDivisors`,
  `isNilpotent_indigenousSemiring_iff`,
  `isNilpotent_polynomial_indigenousSemiring_iff`,
  `isNilpotent_powerSeries_indigenousSemiring_iff`.
* Section 4:
  `isUnit_indigenousSemiring_iff`, `isUnit_polynomial_indigenousSemiring_iff`,
  `isUnit_powerSeries_indigenousSemiring_iff`.
* Section 4:
  `isIdempotentElem_indigenousSemiring_iff`,
  `isIdempotentElem_polynomial_indigenousSemiring_iff`.
* Section 4:
  `isIdempotentElem_powerSeries_coeff_iff`,
  `isIdempotentElem_powerSeries_indigenousSemiring_iff`.
* Section 4 (unlabelled quadratic irreducibility theorem):
  `irreducible_quadratic_indigenousSemiring_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02118

/-! ### Entireness and nilpotent elements of $S_k[X]$ and $S_k[[X]]$ -/

/-- The formal power series semiring $S[[X]]$ over an entire commutative semiring $S$ is entire. -/
theorem noZeroDivisors_powerSeries_of_noZeroDivisors {S : Type*} [CommSemiring S]
    [NoZeroDivisors S] : NoZeroDivisors (PowerSeries S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    classical
    by_contra h
    push Not at h
    obtain ⟨hf, hg⟩ := h
    have hex_f : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
      by_contra h0; push Not at h0; exact hf (PowerSeries.ext fun n ↦ by simpa using h0 n)
    have hex_g : ∃ n : ℕ, PowerSeries.coeff n g ≠ 0 := by
      by_contra h0; push Not at h0; exact hg (PowerSeries.ext fun n ↦ by simpa using h0 n)
    let i := Nat.find hex_f
    let j := Nat.find hex_g
    have hi : PowerSeries.coeff i f ≠ 0 := Nat.find_spec hex_f
    have hj : PowerSeries.coeff j g ≠ 0 := Nat.find_spec hex_g
    have hi_min : ∀ m < i, PowerSeries.coeff m f = 0 :=
      fun m hm ↦ of_not_not (Nat.find_min hex_f hm)
    have hj_min : ∀ m < j, PowerSeries.coeff m g = 0 :=
      fun m hm ↦ of_not_not (Nat.find_min hex_g hm)
    have hcoeff :
        PowerSeries.coeff (i + j) (f * g) = PowerSeries.coeff i f * PowerSeries.coeff j g := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (i, j)]
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        by_cases h1 : p.1 < i
        · rw [hi_min p.1 h1, zero_mul]
        · have h2 : p.2 < j := by
            have hne : p.1 ≠ i ∨ p.2 ≠ j := by
              by_contra h'; push Not at h'; exact hpne (Prod.ext h'.1 h'.2)
            omega
          rw [hj_min p.2 h2, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim
    rw [hfg, map_zero] at hcoeff
    exact mul_ne_zero hi hj hcoeff.symm

/-- The polynomial semiring $S_k[X]$ over an Indigenous semiring $S_k$ is entire. -/
theorem indigenousSemiring_polynomial_noZeroDivisors (k : ℕ+) :
    NoZeroDivisors (Polynomial (IndigenousSemiring k)) :=
  inferInstance

/-- The formal power series semiring $S_k[[X]]$ over an Indigenous semiring $S_k$ is entire. -/
theorem indigenousSemiring_powerSeries_noZeroDivisors (k : ℕ+) :
    NoZeroDivisors (PowerSeries (IndigenousSemiring k)) :=
  noZeroDivisors_powerSeries_of_noZeroDivisors

private lemma eq_zero_of_isNilpotent_of_noZeroDivisors {S : Type*} [Semiring S]
    [NoZeroDivisors S] {x : S} (hx : IsNilpotent x) : x = 0 := by
  obtain ⟨n, hn⟩ := hx
  induction n with
  | zero =>
    simp only [pow_zero] at hn
    calc x = x * 1 := (mul_one x).symm
      _ = x * 0 := by rw [hn]
      _ = 0 := mul_zero x
  | succ m ih =>
    rw [pow_succ] at hn
    exact (mul_eq_zero.mp hn).elim ih id

/-- The only nilpotent element of the Indigenous semiring $S_k$ is $0$. -/
theorem isNilpotent_indigenousSemiring_iff {k : ℕ+} {a : IndigenousSemiring k} :
    IsNilpotent a ↔ a = 0 :=
  ⟨eq_zero_of_isNilpotent_of_noZeroDivisors, fun h ↦ h ▸ IsNilpotent.zero⟩

/-- The only nilpotent element of the polynomial semiring $S_k[X]$ is $0$. -/
theorem isNilpotent_polynomial_indigenousSemiring_iff {k : ℕ+}
    {f : Polynomial (IndigenousSemiring k)} :
    IsNilpotent f ↔ f = 0 :=
  ⟨eq_zero_of_isNilpotent_of_noZeroDivisors, fun h ↦ h ▸ IsNilpotent.zero⟩

/-- The only nilpotent element of the formal power series semiring $S_k[[X]]$ is $0$. -/
theorem isNilpotent_powerSeries_indigenousSemiring_iff {k : ℕ+}
    {f : PowerSeries (IndigenousSemiring k)} :
    IsNilpotent f ↔ f = 0 := by
  have _ : NoZeroDivisors (PowerSeries (IndigenousSemiring k)) :=
    indigenousSemiring_powerSeries_noZeroDivisors k
  exact ⟨eq_zero_of_isNilpotent_of_noZeroDivisors, fun h ↦ h ▸ IsNilpotent.zero⟩

/-! ### Units of $S_k$, $S_k[X]$, and $S_k[[X]]$ -/

/-- The only unit element of the Indigenous semiring $S_k$ is $1$. -/
theorem isUnit_indigenousSemiring_iff {k : ℕ+} {a : IndigenousSemiring k} :
    IsUnit a ↔ a = 1 := by
  constructor
  · intro ha
    obtain ⟨b, hab⟩ := ha.exists_right_inv
    exact (IndigenousSemiring.mul_eq_one_iff.mp hab).1
  · rintro rfl; exact isUnit_one

/-- The only unit element of the polynomial semiring $S_k[X]$ is $1$. -/
theorem isUnit_polynomial_indigenousSemiring_iff {k : ℕ+}
    {f : Polynomial (IndigenousSemiring k)} :
    IsUnit f ↔ f = 1 := by
  constructor
  · intro hf
    obtain ⟨g, hfg⟩ := hf.exists_right_inv
    have hf0 : f ≠ 0 := by rintro rfl; rw [zero_mul] at hfg; exact zero_ne_one hfg
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hfg; exact zero_ne_one hfg
    have hdeg : f.natDegree + g.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, hfg, Polynomial.natDegree_one]
    have hfC : f = Polynomial.C (f.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_add_eq_zero_right hdeg)
    have hc0 : f.coeff 0 * g.coeff 0 = 1 := by
      have h := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 0) hfg
      simpa [Polynomial.mul_coeff_zero] using h
    rw [hfC, (IndigenousSemiring.mul_eq_one_iff.mp hc0).1, map_one]
  · rintro rfl; exact isUnit_one

/-- The only unit element of the formal power series semiring $S_k[[X]]$ is $1$. -/
theorem isUnit_powerSeries_indigenousSemiring_iff {k : ℕ+}
    {f : PowerSeries (IndigenousSemiring k)} :
    IsUnit f ↔ f = 1 := by
  constructor
  · intro hf
    obtain ⟨g, hfg⟩ := hf.exists_right_inv
    have hc0 : PowerSeries.coeff 0 f * PowerSeries.coeff 0 g = 1 := by
      have h := congrArg (PowerSeries.coeff 0) hfg
      simpa [PowerSeries.coeff_mul] using h
    obtain ⟨ha0, hb0⟩ := IndigenousSemiring.mul_eq_one_iff.mp hc0
    ext n
    cases n with
    | zero => simp [ha0]
    | succ m =>
      have hsum :
          ∑ p ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g = 0 := by
        have h := congrArg (PowerSeries.coeff (m + 1)) hfg
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
        simpa using h
      have hterm :=
        (Finset.sum_eq_zero_iff_of_isZeroSumFree _ _).mp hsum (m + 1, 0)
          (Finset.mem_antidiagonal.mpr (add_zero (m + 1)))
      simp only [hb0, mul_one] at hterm
      simp [hterm]
  · rintro rfl; exact isUnit_one

/-! ### Idempotent elements of $S_k$ and $S_k[X]$ -/

/-- The only idempotent elements of the Indigenous semiring $S_k$ are $0$, $1$, and $m$. -/
theorem isIdempotentElem_indigenousSemiring_iff {k : ℕ+} {a : IndigenousSemiring k} :
    IsIdempotentElem a ↔ a = 0 ∨ a = 1 ∨ a = IndigenousSemiring.many := by
  constructor
  · intro ha
    rcases IndigenousSemiring.eq_zero_or_ofFin_or_many a with rfl | ⟨i, rfl⟩ | rfl
    · exact Or.inl rfl
    · by_cases hi : i.val = 0
      · right; left
        rw [IndigenousSemiring.one_eq_ofFin, IndigenousSemiring.ofFin_inj]
        exact Fin.ext hi
      · exfalso
        have hmul :
            (IndigenousSemiring.ofFin i : IndigenousSemiring k) * IndigenousSemiring.ofFin i =
              IndigenousSemiring.ofFin i := ha
        rw [IndigenousSemiring.ofFin_mul_ofFin] at hmul
        split_ifs at hmul with hle
        · have hval := congrArg Fin.val (IndigenousSemiring.ofFin_inj.mp hmul)
          dsimp at hval
          have hsq : 2 * (i.val + 1) ≤ (i.val + 1) * (i.val + 1) :=
            Nat.mul_le_mul_right (i.val + 1) (by omega)
          omega
        · exact IndigenousSemiring.many_ne_ofFin i hmul
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · exact IndigenousSemiring.many_mul_many

/-- The only idempotent elements of the polynomial semiring $S_k[X]$ are $0$, $1$, and $m$. -/
theorem isIdempotentElem_polynomial_indigenousSemiring_iff {k : ℕ+}
    {f : Polynomial (IndigenousSemiring k)} :
    IsIdempotentElem f ↔ f = 0 ∨ f = 1 ∨ f = Polynomial.C IndigenousSemiring.many := by
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · have hmul : f * f = f := hf
      have hdeg : f.natDegree + f.natDegree = f.natDegree := by
        rw [← Polynomial.natDegree_mul hf0 hf0, hmul]
      have hfC : f = Polynomial.C (f.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : IsIdempotentElem (f.coeff 0) := by
        have h := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 0) hmul
        simpa [IsIdempotentElem, Polynomial.mul_coeff_zero] using h
      rcases isIdempotentElem_indigenousSemiring_iff.mp hc0 with h0 | h1 | hm
      · left; rw [hfC, h0, map_zero]
      · right; left; rw [hfC, h1, map_one]
      · right; right; rw [hfC, hm]
  · rintro (rfl | rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · change Polynomial.C IndigenousSemiring.many * Polynomial.C IndigenousSemiring.many =
        Polynomial.C IndigenousSemiring.many
      rw [← map_mul, IndigenousSemiring.many_mul_many]

/-! ### Idempotent elements of $S_k[[X]]$ -/

private lemma finset_sum_eq_many_of_mem {k : ℕ+} {ι : Type*}
    {s : Finset ι} {g : ι → IndigenousSemiring k} (x : ι) (hx : x ∈ s)
    (hg : g x = IndigenousSemiring.many) :
    ∑ i ∈ s, g i = IndigenousSemiring.many := by
  classical
  rw [← Finset.add_sum_erase s g hx, hg, IndigenousSemiring.many_add]

private lemma ofFin_lt_ofFin_add_self {k : ℕ+} (i : Fin (k : ℕ)) :
    (IndigenousSemiring.ofFin i : IndigenousSemiring k) <
      IndigenousSemiring.ofFin i + IndigenousSemiring.ofFin i := by
  rw [IndigenousSemiring.ofFin_add_ofFin]
  split_ifs with hle
  · rw [IndigenousSemiring.ofFin_def, IndigenousSemiring.ofFin_def, AdjoinZero.of_lt_of,
      IndigenousPresemiring.lt_iff_rank_lt, IndigenousPresemiring.rank_nat,
      IndigenousPresemiring.rank_nat]
    dsimp; omega
  · rw [IndigenousSemiring.ofFin_def, IndigenousSemiring.many_def, AdjoinZero.of_lt_of,
      IndigenousPresemiring.lt_iff_rank_lt, IndigenousPresemiring.rank_nat,
      IndigenousPresemiring.rank_many]
    exact Nat.succ_lt_succ i.isLt

private lemma eq_zero_or_many_of_add_self_add_eq {k : ℕ+} {a r : IndigenousSemiring k}
    (h : a + a + r = a) : a = 0 ∨ a = IndigenousSemiring.many := by
  rcases IndigenousSemiring.eq_zero_or_ofFin_or_many a with rfl | ⟨i, rfl⟩ | rfl
  · exact Or.inl rfl
  · exfalso
    have hlt := ofFin_lt_ofFin_add_self i
    have hle : (IndigenousSemiring.ofFin i : IndigenousSemiring k) + IndigenousSemiring.ofFin i ≤
        IndigenousSemiring.ofFin i + IndigenousSemiring.ofFin i + r :=
      calc
        (IndigenousSemiring.ofFin i : IndigenousSemiring k) + IndigenousSemiring.ofFin i
            = 0 + (IndigenousSemiring.ofFin i + IndigenousSemiring.ofFin i) := (zero_add _).symm
        _ ≤ r + (IndigenousSemiring.ofFin i + IndigenousSemiring.ofFin i) :=
              add_le_add_left (AdjoinZero.zero_le r) _
        _ = IndigenousSemiring.ofFin i + IndigenousSemiring.ofFin i + r := add_comm _ _
    rw [h] at hle
    exact (lt_of_lt_of_le hlt hle).false
  · exact Or.inr rfl

private lemma powerSeries_eq_zero_of_isIdempotent_of_coeff_zero_eq_zero {k : ℕ+}
    {f : PowerSeries (IndigenousSemiring k)} (hf : IsIdempotentElem f)
    (h0 : PowerSeries.coeff 0 f = 0) : f = 0 := by
  have hall : ∀ n : ℕ, PowerSeries.coeff n f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact h0
      | succ m =>
        have hmul := congrArg (PowerSeries.coeff (m + 1)) hf
        rw [← hmul, PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, h0, zero_mul]
        · rw [ih p.2 (by omega), mul_zero]
  exact PowerSeries.ext fun n ↦ by simpa using hall n

private lemma powerSeries_coeff_eq_zero_or_many_of_isIdempotent {k : ℕ+}
    {f : PowerSeries (IndigenousSemiring k)} (hf : IsIdempotentElem f)
    (h0 : PowerSeries.coeff 0 f = 1 ∨ PowerSeries.coeff 0 f = IndigenousSemiring.many)
    {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n f = 0 ∨ PowerSeries.coeff n f = IndigenousSemiring.many := by
  have hmul : PowerSeries.coeff n (f * f) = PowerSeries.coeff n f :=
    congrArg (PowerSeries.coeff n) hf
  rw [PowerSeries.coeff_mul] at hmul
  rcases h0 with h1 | hm
  · have hmem1 : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
    have hne : (n, 0) ≠ (0, n) := fun heq ↦ by have := congrArg Prod.fst heq; omega
    have hmem2 : (n, 0) ∈ (Finset.antidiagonal n).erase (0, n) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_antidiagonal.mpr (add_zero n)⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2] at hmul
    simp only [h1, one_mul, mul_one, ← add_assoc] at hmul
    exact eq_zero_or_many_of_add_self_add_eq hmul
  · by_cases hcn : PowerSeries.coeff n f = 0
    · exact Or.inl hcn
    · right
      rw [← hmul]
      exact finset_sum_eq_many_of_mem (0, n) (Finset.mem_antidiagonal.mpr (zero_add n))
        (by rw [hm, IndigenousSemiring.many_mul_of_ne_zero hcn])

/-- Coefficient-level characterization of idempotent elements of $S_k[[X]]$: a formal power series
$f \in S_k[[X]]$ is idempotent if and only if either $f = 0$, or its constant coefficient lies in
$\{1, m\}$, all positive-degree coefficients lie in $\{0, m\}$, and the positive exponents with
coefficient $m$ are closed under addition. -/
theorem isIdempotentElem_powerSeries_coeff_iff {k : ℕ+}
    {f : PowerSeries (IndigenousSemiring k)} :
    IsIdempotentElem f ↔
      f = 0 ∨
        ((PowerSeries.coeff 0 f = 1 ∨ PowerSeries.coeff 0 f = IndigenousSemiring.many) ∧
          (∀ n : ℕ, 0 < n →
            PowerSeries.coeff n f = 0 ∨ PowerSeries.coeff n f = IndigenousSemiring.many) ∧
          (∀ i j : ℕ, 0 < i → 0 < j →
            PowerSeries.coeff i f = IndigenousSemiring.many →
            PowerSeries.coeff j f = IndigenousSemiring.many →
            PowerSeries.coeff (i + j) f = IndigenousSemiring.many)) := by
  constructor
  · intro hf
    have hc0 : IsIdempotentElem (PowerSeries.coeff 0 f) := by
      have h := congrArg (PowerSeries.coeff 0) hf
      simpa [IsIdempotentElem, PowerSeries.coeff_mul] using h
    rcases isIdempotentElem_indigenousSemiring_iff.mp hc0 with h0 | h0
    · exact Or.inl (powerSeries_eq_zero_of_isIdempotent_of_coeff_zero_eq_zero hf h0)
    · right
      refine ⟨h0, fun n hn ↦ powerSeries_coeff_eq_zero_or_many_of_isIdempotent hf h0 hn,
        fun i j _ _ hi hj ↦ ?_⟩
      have hmul := congrArg (PowerSeries.coeff (i + j)) hf
      rw [← hmul, PowerSeries.coeff_mul]
      exact finset_sum_eq_many_of_mem (i, j) (Finset.mem_antidiagonal.mpr rfl)
        (by rw [hi, hj, IndigenousSemiring.many_mul_many])
  · rintro (rfl | ⟨h0, hpos, hadd⟩)
    · exact IsIdempotentElem.zero
    · ext n
      cases n with
      | zero =>
        have hanti : Finset.antidiagonal 0 = {(0, 0)} := by decide
        rw [PowerSeries.coeff_mul, hanti, Finset.sum_singleton]
        rcases h0 with h1 | hm
        · rw [h1, one_mul]
        · rw [hm, IndigenousSemiring.many_mul_many]
      | succ m =>
        rw [PowerSeries.coeff_mul]
        rcases hpos (m + 1) (Nat.succ_pos m) with hcz | hcm
        · rw [hcz]
          apply Finset.sum_eq_zero
          intro p hp
          rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = 0
          · have hp2 : p.2 = m + 1 := by omega
            rw [hp2, hcz, mul_zero]
          · by_cases hp2 : p.2 = 0
            · have hp1' : p.1 = m + 1 := by omega
              rw [hp1', hcz, zero_mul]
            · rcases hpos p.1 (Nat.pos_of_ne_zero hp1) with h1z | h1m
              · rw [h1z, zero_mul]
              · rcases hpos p.2 (Nat.pos_of_ne_zero hp2) with h2z | h2m
                · rw [h2z, mul_zero]
                · exfalso
                  have hsum_m :=
                    hadd p.1 p.2 (Nat.pos_of_ne_zero hp1) (Nat.pos_of_ne_zero hp2) h1m h2m
                  rw [hp, hcz] at hsum_m
                  exact IndigenousSemiring.zero_ne_many hsum_m
        · rw [hcm]
          have h0ne : PowerSeries.coeff 0 f ≠ 0 := by
            rcases h0 with h1 | hm
            · rw [h1]; exact one_ne_zero
            · rw [hm]; exact IndigenousSemiring.many_ne_zero
          exact finset_sum_eq_many_of_mem (0, m + 1)
            (Finset.mem_antidiagonal.mpr (zero_add (m + 1)))
            (by rw [hcm, IndigenousSemiring.mul_many_of_ne_zero h0ne])

/-- A formal power series $f \in S_k[[X]]$ is idempotent if and only if $f = 0$, $f = 1$,
$f = m$, or $f = a_0 + \sum_{s \in E} m X^s$ for $a_0 \in \{1, m\}$ and a nonempty additive
subsemigroup $E$ of $(\mathbb{N}_+, +)$. -/
theorem isIdempotentElem_powerSeries_indigenousSemiring_iff {k : ℕ+}
    {f : PowerSeries (IndigenousSemiring k)} :
    IsIdempotentElem f ↔
      f = 0 ∨ f = 1 ∨ f = PowerSeries.C IndigenousSemiring.many ∨
        ∃ (a₀ : IndigenousSemiring k) (E : AddSubsemigroup ℕ+),
          (a₀ = 1 ∨ a₀ = IndigenousSemiring.many) ∧ (E : Set ℕ+).Nonempty ∧
          f = PowerSeries.C a₀ + PowerSeries.mk (fun n ↦
            if h : 0 < n then
              @ite _ ((⟨n, h⟩ : ℕ+) ∈ E) (Classical.propDecidable _) IndigenousSemiring.many 0
            else 0) := by
  classical
  constructor
  · intro hf
    rcases isIdempotentElem_powerSeries_coeff_iff.mp hf with rfl | ⟨h0, hpos, hadd⟩
    · exact Or.inl rfl
    · by_cases hex : ∃ n : ℕ, 0 < n ∧ PowerSeries.coeff n f = IndigenousSemiring.many
      · right; right; right
        let E : AddSubsemigroup ℕ+ :=
          { carrier := {p : ℕ+ | PowerSeries.coeff (p : ℕ) f = IndigenousSemiring.many}
            add_mem' := fun {a b} ha hb ↦ by
              simp only [Set.mem_ofPred_eq, PNat.add_coe] at ha hb ⊢
              exact hadd a b a.pos b.pos ha hb }
        obtain ⟨n₀, hn₀, hmn₀⟩ := hex
        refine ⟨PowerSeries.coeff 0 f, E, h0, ⟨⟨n₀, hn₀⟩, hmn₀⟩, ?_⟩
        ext n
        cases n with
        | zero => simp
        | succ m =>
          have hposm : 0 < m + 1 := Nat.succ_pos m
          simp only [map_add, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero m), zero_add,
            PowerSeries.coeff_mk, hposm, ↓reduceDIte]
          rcases hpos (m + 1) hposm with hcz | hcm
          · have hnot : (⟨m + 1, hposm⟩ : ℕ+) ∉ E := by
              change PowerSeries.coeff (m + 1) f ≠ IndigenousSemiring.many
              rw [hcz]; exact IndigenousSemiring.zero_ne_many
            simp [hcz, hnot]
          · have hmem : (⟨m + 1, hposm⟩ : ℕ+) ∈ E := hcm
            simp [hcm, hmem]
      · push Not at hex
        have hzero_pos : ∀ n : ℕ, 0 < n → PowerSeries.coeff n f = 0 := fun n hn ↦
          (hpos n hn).resolve_right (hex n hn)
        rcases h0 with h1 | hm
        · right; left
          ext n; cases n with
          | zero => simp [h1]
          | succ m => simp [hzero_pos (m + 1) (Nat.succ_pos m)]
        · right; right; left
          ext n; cases n with
          | zero => simp [hm]
          | succ m => simp [PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero m),
              hzero_pos (m + 1) (Nat.succ_pos m)]
  · rintro (rfl | rfl | rfl | ⟨a₀, E, ha₀, _, rfl⟩)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · change PowerSeries.C IndigenousSemiring.many * PowerSeries.C IndigenousSemiring.many =
        PowerSeries.C IndigenousSemiring.many
      rw [← map_mul, IndigenousSemiring.many_mul_many]
    · apply isIdempotentElem_powerSeries_coeff_iff.mpr
      right
      refine ⟨by simpa using ha₀, ?_, ?_⟩
      · intro n hn
        simp only [map_add, PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hn), zero_add,
          PowerSeries.coeff_mk, hn, ↓reduceDIte]
        split_ifs <;> simp
      · intro i j hi hj hmi hmj
        simp only [map_add, PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hi), zero_add,
          PowerSeries.coeff_mk, hi, ↓reduceDIte] at hmi
        simp only [map_add, PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hj), zero_add,
          PowerSeries.coeff_mk, hj, ↓reduceDIte] at hmj
        have hiE : (⟨i, hi⟩ : ℕ+) ∈ E := by
          by_contra hnot; simp only [hnot, ↓reduceIte] at hmi
          exact IndigenousSemiring.zero_ne_many hmi
        have hjE : (⟨j, hj⟩ : ℕ+) ∈ E := by
          by_contra hnot; simp only [hnot, ↓reduceIte] at hmj
          exact IndigenousSemiring.zero_ne_many hmj
        have hij : 0 < i + j := Nat.add_pos_left hi j
        have hijE : (⟨i + j, hij⟩ : ℕ+) ∈ E := by
          have heq : (⟨i, hi⟩ : ℕ+) + ⟨j, hj⟩ = ⟨i + j, hij⟩ :=
            Subtype.ext (PNat.add_coe _ _)
          rw [← heq]; exact E.add_mem hiE hjE
        simp [PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hij), hij, hijE]

/-! ### Irreducible quadratic polynomials $\alpha X^2 + \beta \in S_k[X]$ -/

private lemma coeff_quadratic_zero {S : Type*} [Semiring S] (α β : S) :
    (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β).coeff 0 = β := by
  simp [Polynomial.coeff_X_pow]

private lemma coeff_quadratic_one {S : Type*} [Semiring S] (α β : S) :
    (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β).coeff 1 = 0 := by
  simp [Polynomial.coeff_X_pow]

private lemma coeff_quadratic_two {S : Type*} [Semiring S] (α β : S) :
    (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β).coeff 2 = α := by
  simp [Polynomial.coeff_X_pow]

private lemma natDegree_quadratic {k : ℕ+} {α β : IndigenousSemiring k} (hα : α ≠ 0) :
    (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β).natDegree = 2 := by
  apply le_antisymm
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      simp [Polynomial.natDegree_C]
    · simp [Polynomial.natDegree_C]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simpa [coeff_quadratic_two] using hα

private lemma quadratic_eq_mul_imp_natDegree_eq_zero {k : ℕ+}
    {α β : IndigenousSemiring k} (hα : α ≠ 0) (hβ : β ≠ 0)
    {g h : Polynomial (IndigenousSemiring k)}
    (hf : Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β = g * h) :
    g.natDegree = 0 ∨ h.natDegree = 0 := by
  have hf_ne : Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β ≠ 0 := by
    intro h0
    have hc2 := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 2) h0
    rw [coeff_quadratic_two, Polynomial.coeff_zero] at hc2
    exact hα hc2
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hf; exact hf_ne hf
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hf_ne hf
  have hdeg : g.natDegree + h.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hf, natDegree_quadratic hα]
  by_contra hne
  push Not at hne
  have hh1 : h.natDegree = 1 := by omega
  have hc0 : g.coeff 0 * h.coeff 0 = β := by
    have h0 := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 0) hf
    rw [coeff_quadratic_zero, Polynomial.mul_coeff_zero] at h0
    exact h0.symm
  have hgc0 : g.coeff 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hc0; exact hβ hc0.symm
  have hhc1 : h.coeff 1 ≠ 0 := by rw [← hh1]; exact Polynomial.leadingCoeff_ne_zero.mpr hh0
  have hc1 : g.coeff 0 * h.coeff 1 + g.coeff 1 * h.coeff 0 = 0 := by
    have h1 := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 1) hf
    rw [coeff_quadratic_one, Polynomial.coeff_mul] at h1
    have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hanti, Finset.sum_pair (by decide)] at h1
    exact h1.symm
  exact mul_ne_zero hgc0 hhc1 (IsZeroSumFree.eq_zero_of_add_eq_zero_left hc1)

private lemma irreducible_quadratic_iff_no_common_divisor {k : ℕ+}
    {α β : IndigenousSemiring k} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Irreducible (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β) ↔
      ∀ γ α' β' : IndigenousSemiring k, α = γ * α' → β = γ * β' → γ = 1 := by
  constructor
  · intro hirr γ α' β' hα' hβ'
    have hfac :
        Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β =
          Polynomial.C γ * (Polynomial.C α' * Polynomial.X ^ 2 + Polynomial.C β') := by
      rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, ← hα', ← hβ']
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have hC1 := isUnit_polynomial_indigenousSemiring_iff.mp hu
      simpa using congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 0) hC1
    · exfalso
      have hq1 := isUnit_polynomial_indigenousSemiring_iff.mp hu
      have hc2 := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 2) hq1
      simp only [coeff_quadratic_two, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at hc2
      rw [hc2, mul_zero] at hα'
      exact hα hα'
  · intro hno
    have hunit_of_deg0 :
        ∀ p q : Polynomial (IndigenousSemiring k),
          Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β = p * q →
          p.natDegree = 0 → IsUnit p := by
      intro p q hpq hp0
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
      rw [hpC] at hpq
      have hα' : α = p.coeff 0 * q.coeff 2 := by
        simpa [coeff_quadratic_two, Polynomial.coeff_C_mul] using
          congrArg (fun r : Polynomial (IndigenousSemiring k) ↦ r.coeff 2) hpq
      have hβ' : β = p.coeff 0 * q.coeff 0 := by
        simpa [coeff_quadratic_zero, Polynomial.coeff_C_mul] using
          congrArg (fun r : Polynomial (IndigenousSemiring k) ↦ r.coeff 0) hpq
      rw [hpC, hno (p.coeff 0) (q.coeff 2) (q.coeff 0) hα' hβ', map_one]
      exact isUnit_one
    refine ⟨?_, fun g h hf ↦ ?_⟩
    · intro hu
      have hf1 := isUnit_polynomial_indigenousSemiring_iff.mp hu
      have hc2 := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 2) hf1
      simp only [coeff_quadratic_two, Polynomial.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at hc2
      exact hα hc2
    · rcases quadratic_eq_mul_imp_natDegree_eq_zero hα hβ hf with hg0 | hh0
      · exact Or.inl (hunit_of_deg0 g h hf hg0)
      · exact Or.inr (hunit_of_deg0 h g (by rw [mul_comm g h] at hf; exact hf) hh0)

private lemma ofFin_eq_mul_imp_dvd {k : ℕ+} {a : Fin (k : ℕ)} {γ α' : IndigenousSemiring k}
    (h : IndigenousSemiring.ofFin a = γ * α') :
    ∃ c a' : Fin (k : ℕ),
      γ = IndigenousSemiring.ofFin c ∧ α' = IndigenousSemiring.ofFin a' ∧
      (c.val + 1) * (a'.val + 1) = a.val + 1 := by
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact IndigenousSemiring.ofFin_ne_zero a h
  have hα0 : α' ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact IndigenousSemiring.ofFin_ne_zero a h
  rcases IndigenousSemiring.eq_zero_or_ofFin_or_many γ with rfl | ⟨c, rfl⟩ | rfl
  · exact (hγ0 rfl).elim
  · rcases IndigenousSemiring.eq_zero_or_ofFin_or_many α' with rfl | ⟨a', rfl⟩ | rfl
    · exact (hα0 rfl).elim
    · refine ⟨c, a', rfl, rfl, ?_⟩
      rw [IndigenousSemiring.ofFin_mul_ofFin] at h
      split_ifs at h with hle
      · have hval := congrArg Fin.val (IndigenousSemiring.ofFin_inj.mp h)
        dsimp at hval
        have hpos : 0 < (c.val + 1) * (a'.val + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      · exact (IndigenousSemiring.ofFin_ne_many a h).elim
    · rw [IndigenousSemiring.mul_many_of_ne_zero hγ0] at h
      exact (IndigenousSemiring.ofFin_ne_many a h).elim
  · rw [IndigenousSemiring.many_mul_of_ne_zero hα0] at h
    exact (IndigenousSemiring.ofFin_ne_many a h).elim

private lemma ofFin_mul_ofFin_of_eq {k : ℕ+} (c a' a : Fin (k : ℕ))
    (heq : (c.val + 1) * (a'.val + 1) = a.val + 1) :
    (IndigenousSemiring.ofFin c : IndigenousSemiring k) * IndigenousSemiring.ofFin a' =
      IndigenousSemiring.ofFin a := by
  rw [IndigenousSemiring.ofFin_mul_ofFin]
  have hle : (c.val + 1) * (a'.val + 1) ≤ (k : ℕ) := by rw [heq]; exact a.isLt
  simp only [hle, ↓reduceDIte, IndigenousSemiring.ofFin_inj]
  exact Fin.ext (by dsimp; omega)

/-- For $\alpha \neq 0$ and $\beta$ in the Indigenous semiring $S_k$, the quadratic polynomial
$\alpha X^2 + \beta \in S_k[X]$ is irreducible if and only if either $\alpha, \beta \in
\mathbb{N}_k$ are coprime, or $(\alpha, \beta) = (m, 1)$, or $(\alpha, \beta) = (1, m)$. -/
theorem irreducible_quadratic_indigenousSemiring_iff (k : ℕ+)
    {α β : IndigenousSemiring k} (hα : α ≠ 0) :
    Irreducible (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β) ↔
      (∃ a b : Fin (k : ℕ), α = IndigenousSemiring.ofFin a ∧
        β = IndigenousSemiring.ofFin b ∧ Nat.Coprime (a.val + 1) (b.val + 1)) ∨
      (α = IndigenousSemiring.many ∧ β = 1) ∨
      (α = 1 ∧ β = IndigenousSemiring.many) := by
  by_cases hβ : β = 0
  · subst hβ
    constructor
    · intro hirr
      exfalso
      have hfac :
          Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C (0 : IndigenousSemiring k) =
            (Polynomial.C α * Polynomial.X) * Polynomial.X := by
        simp [sq, mul_assoc]
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
      · have hc0 := congrArg (fun p : Polynomial (IndigenousSemiring k) ↦ p.coeff 0)
          (isUnit_polynomial_indigenousSemiring_iff.mp hu)
        simp at hc0
    · rintro (⟨_, b, _, hb, _⟩ | ⟨_, h1⟩ | ⟨_, hm⟩)
      · exact (IndigenousSemiring.ofFin_ne_zero b hb.symm).elim
      · exact (zero_ne_one h1).elim
      · exact (IndigenousSemiring.zero_ne_many hm).elim
  · rw [irreducible_quadratic_iff_no_common_divisor hα hβ]
    rcases IndigenousSemiring.eq_zero_or_ofFin_or_many α with rfl | ⟨a, rfl⟩ | rfl
    · exact (hα rfl).elim
    · rcases IndigenousSemiring.eq_zero_or_ofFin_or_many β with rfl | ⟨b, rfl⟩ | rfl
      · exact (hβ rfl).elim
      · constructor
        · intro hno
          left
          refine ⟨a, b, rfl, rfl, ?_⟩
          by_contra hnot
          let d := Nat.gcd (a.val + 1) (b.val + 1)
          have hd_ne : d ≠ 1 := hnot
          have hd_dvd_a : d ∣ a.val + 1 := Nat.gcd_dvd_left _ _
          have hd_dvd_b : d ∣ b.val + 1 := Nat.gcd_dvd_right _ _
          have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
          have hd_le_a : d ≤ a.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd_dvd_a
          have hd_le_b : d ≤ b.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd_dvd_b
          have hda : d * ((a.val + 1) / d) = a.val + 1 := Nat.mul_div_cancel' hd_dvd_a
          have hdb : d * ((b.val + 1) / d) = b.val + 1 := Nat.mul_div_cancel' hd_dvd_b
          have hqa_pos : 0 < (a.val + 1) / d := Nat.div_pos hd_le_a hd_pos
          have hqb_pos : 0 < (b.val + 1) / d := Nat.div_pos hd_le_b hd_pos
          have hqa_le : (a.val + 1) / d ≤ a.val + 1 := Nat.div_le_self _ _
          have hqb_le : (b.val + 1) / d ≤ b.val + 1 := Nat.div_le_self _ _
          let c : Fin (k : ℕ) := ⟨d - 1, by have := a.isLt; omega⟩
          let a' : Fin (k : ℕ) := ⟨(a.val + 1) / d - 1, by have := a.isLt; omega⟩
          let b' : Fin (k : ℕ) := ⟨(b.val + 1) / d - 1, by have := b.isLt; omega⟩
          have hc_a :
              (IndigenousSemiring.ofFin a : IndigenousSemiring k) =
                IndigenousSemiring.ofFin c * IndigenousSemiring.ofFin a' :=
            (ofFin_mul_ofFin_of_eq c a' a (by
              dsimp [c, a']; rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hqa_pos]; exact hda
            )).symm
          have hc_b :
              (IndigenousSemiring.ofFin b : IndigenousSemiring k) =
                IndigenousSemiring.ofFin c * IndigenousSemiring.ofFin b' :=
            (ofFin_mul_ofFin_of_eq c b' b (by
              dsimp [c, b']; rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hqb_pos]; exact hdb
            )).symm
          have hc1 : (IndigenousSemiring.ofFin c : IndigenousSemiring k) = 1 :=
            hno (IndigenousSemiring.ofFin c) (IndigenousSemiring.ofFin a')
              (IndigenousSemiring.ofFin b') hc_a hc_b
          rw [IndigenousSemiring.one_eq_ofFin, IndigenousSemiring.ofFin_inj] at hc1
          have hval := congrArg Fin.val hc1
          dsimp [c] at hval
          omega
        · rintro (⟨a₁, b₁, ha₁, hb₁, hcop⟩ | ⟨hm, _⟩ | ⟨_, hm⟩)
          · have ha_eq : a = a₁ := IndigenousSemiring.ofFin_inj.mp ha₁
            have hb_eq : b = b₁ := IndigenousSemiring.ofFin_inj.mp hb₁
            subst ha_eq; subst hb_eq
            intro γ α' β' hα' hβ'
            obtain ⟨c, a', rfl, rfl, hca⟩ := ofFin_eq_mul_imp_dvd hα'
            obtain ⟨c', b', hc', rfl, hcb⟩ := ofFin_eq_mul_imp_dvd hβ'
            have hcc' : c = c' := IndigenousSemiring.ofFin_inj.mp hc'
            subst hcc'
            have hdvd_gcd : c.val + 1 ∣ Nat.gcd (a.val + 1) (b.val + 1) :=
              Nat.dvd_gcd ⟨a'.val + 1, hca.symm⟩ ⟨b'.val + 1, hcb.symm⟩
            rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
            rw [IndigenousSemiring.one_eq_ofFin, IndigenousSemiring.ofFin_inj]
            exact Fin.ext (by dsimp; omega)
          · exact (IndigenousSemiring.ofFin_ne_many a hm).elim
          · exact (IndigenousSemiring.ofFin_ne_many b hm).elim
      · constructor
        · intro hno
          right; right
          exact ⟨hno (IndigenousSemiring.ofFin a) 1 IndigenousSemiring.many (mul_one _).symm
            (IndigenousSemiring.mul_many_of_ne_zero (IndigenousSemiring.ofFin_ne_zero a)).symm, rfl⟩
        · rintro (⟨_, b₁, _, hb₁, _⟩ | ⟨hm, _⟩ | ⟨h1, _⟩)
          · exact (IndigenousSemiring.many_ne_ofFin b₁ hb₁).elim
          · exact (IndigenousSemiring.ofFin_ne_many a hm).elim
          · intro γ α' _ hα' _
            rw [h1] at hα'
            exact (IndigenousSemiring.mul_eq_one_iff.mp hα'.symm).1
    · rcases IndigenousSemiring.eq_zero_or_ofFin_or_many β with rfl | ⟨b, rfl⟩ | rfl
      · exact (hβ rfl).elim
      · constructor
        · intro hno
          right; left
          exact ⟨rfl, hno (IndigenousSemiring.ofFin b) IndigenousSemiring.many 1
            (IndigenousSemiring.mul_many_of_ne_zero (IndigenousSemiring.ofFin_ne_zero b)).symm
            (mul_one _).symm⟩
        · rintro (⟨a₁, _, ha₁, _, _⟩ | ⟨_, h1⟩ | ⟨hm, _⟩)
          · exact (IndigenousSemiring.many_ne_ofFin a₁ ha₁).elim
          · intro γ _ β' _ hβ'
            rw [h1] at hβ'
            exact (IndigenousSemiring.mul_eq_one_iff.mp hβ'.symm).1
          · exact (IndigenousSemiring.many_ne_one hm).elim
      · constructor
        · intro hno
          exfalso
          exact IndigenousSemiring.many_ne_one
            (hno IndigenousSemiring.many IndigenousSemiring.many IndigenousSemiring.many
              IndigenousSemiring.many_mul_many.symm IndigenousSemiring.many_mul_many.symm)
        · rintro (⟨a₁, _, ha₁, _, _⟩ | ⟨_, hm1⟩ | ⟨hm1, _⟩)
          · exact (IndigenousSemiring.many_ne_ofFin a₁ ha₁).elim
          · exact (IndigenousSemiring.many_ne_one hm1).elim
          · exact (IndigenousSemiring.many_ne_one hm1).elim

end Papers.arxiv_2412_02118
