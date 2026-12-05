module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, Seewoo Lee, "Formalizing
   Mason-Stothers Theorem and its Corollaries in Lean 4", arXiv:2408.15180 (v1),
   https://arxiv.org/abs/2408.15180v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.MasonStothers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2408_15180.MasonStothers
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Section 8: Mason's Theorem for Algebraic Function Fields and $\mathbb{P}^1$ Reduction

This module formalizes Section 8 (`8futureworks.tex`) of Jineon Baek and
Seewoo Lee, *Formalizing Mason--Stothers Theorem and its Corollaries in Lean 4*
(`arXiv:2408.15180v1`) on canonical `TauCeti` algebraic function field carriers
(`TauCeti.IsFunctionField`, `TauCeti.Place`, `TauCeti.genus`, `TauCeti.Divisor.globalHeight`):

1. **Characteristic-Zero and Algebraically Closed Mason's Theorem**:
   - `mason_function_field_charZero`: over any exact constant field $k$ of characteristic zero,
     for $a, b \in F^\times$ with $a + b = 1$ and finite place support $S$, either $a, b \in k$ or
     $\max(h(a), h(b)) \le 2g - 2 + \sum_{P \in S} \deg(P)$.
   - `mason_function_field_algClosed_charZero`: specialization to an algebraically closed field $k$
     of characteristic zero, where $\deg(P) = 1$ for every place $P$ and the bound becomes
     $\max(h(a), h(b)) \le 2g - 2 + |S|$.
2. **Arbitrary-Characteristic Repair and Positive-Characteristic Counterexample** (see
   `README.md#formalization-notes`, Item 2):
   - `mason_function_field_perfectField` and `mason_function_field_algClosed`: over any perfect
     (in particular algebraically closed) field $k$ of arbitrary characteristic, either
     $da = 0$ in $\Omega^1_{F/k}$ or $\max(h(a), h(b)) \le 2g - 2 + \sum_{P \in S} \deg(P)$
     (equivalently $2g - 2 + |S|$ when $k$ is algebraically closed).
   - `mason_function_field_char_p_counterexample`: over $k = \overline{\mathbb{F}_p}$
     (`AlgebraicClosure (ZMod p)`) and $F = k(t)$ (`RatFunc k`, genus $g = 0$), the units
     $a = -t^p$ and $b = 1 + t^p = (1 + t)^p$ satisfy $a + b = 1$, $a, b \notin k$, and have
     place support $S = \{P_0, P_{-1}, P_\infty\}$ of cardinality $|S| = 3$, yet
     $\max(h(a), h(b)) = p > 1 = 2g - 2 + |S|$.
3. **Reduction to $C = \mathbb{P}^1$** (`8futureworks.tex`, lines 23--33):
   - `mason_function_field_p1_reduction`: for coprime nonzero polynomials $a, b, c \in k[X]$ with
     $a + b + c = 0$, the units $u = -a/c$ and $v = -b/c$ in `RatFunc k` satisfy $u + v = 1$,
     $\max(h(u), h(v)) = \max(\deg a, \deg b, \deg c)$, and the support $S$ of places dividing
     $a b c$ together with $\infty$ satisfies
     $\sum_{P \in S} \deg(P) = \deg(\mathrm{rad}(abc)) + 1$ and
     $2 \cdot \mathrm{genus}(k(t)/k) - 2 + \sum_{P \in S} \deg(P) = \deg(\mathrm{rad}(abc)) - 1$.
4. **Intended-Domain Non-Vacuity**:
   - `mason_function_field_algClosed_charZero_nonvacuous`: concrete witness over
     $k = \overline{\mathbb{Q}}$ and $F = k(t)$ with $a = -t$, $b = 1 + t$, and
     $S = \{P_0, P_{-1}, P_\infty\}$, attaining equality $1 = 2 \cdot 0 - 2 + 3$.

## Main declarations

* `Papers.arxiv_2408_15180.mason_function_field_charZero`
* `Papers.arxiv_2408_15180.mason_function_field_algClosed_charZero`
* `Papers.arxiv_2408_15180.mason_function_field_perfectField`
* `Papers.arxiv_2408_15180.mason_function_field_algClosed`
* `Papers.arxiv_2408_15180.mason_function_field_char_p_counterexample`
* `Papers.arxiv_2408_15180.mason_function_field_p1_reduction`
* `Papers.arxiv_2408_15180.mason_function_field_algClosed_charZero_nonvacuous`

## Source correspondence

* `8futureworks.tex`:
  * Theorem (Mason) (lines 15--22) —
    `Papers.arxiv_2408_15180.mason_function_field_algClosed_charZero`,
    `Papers.arxiv_2408_15180.mason_function_field_charZero`,
    `Papers.arxiv_2408_15180.mason_function_field_perfectField`,
    `Papers.arxiv_2408_15180.mason_function_field_algClosed`,
    `Papers.arxiv_2408_15180.mason_function_field_char_p_counterexample`.
  * Reduction to $C = \mathbb{P}^1$ (lines 23--33) —
    `Papers.arxiv_2408_15180.mason_function_field_p1_reduction`.

## Formalization Notes

See `README.md#formalization-notes`, Item 2, regarding the omitted characteristic-zero (or
separability $da \neq 0$) hypothesis in the statement of Mason's theorem in `8futureworks.tex`
(lines 15--22).
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace Papers.arxiv_2408_15180

section FunctionFieldMason

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma isIntegrallyClosedIn_of_isAlgClosed [IsAlgClosed k] :
    IsIntegrallyClosedIn k F := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap k F).injective, fun {x} hx ↦ ?_⟩
  have hdeg : (minpoly k x).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))
  have hmon : (minpoly k x).Monic := minpoly.monic hx
  have hlin : minpoly k x = X + C ((minpoly k x).coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 =>
      rw [coeff_add, coeff_X_one, coeff_C_succ, add_zero, ← hdeg, hmon.coeff_natDegree]
    | n + 2 =>
      rw [coeff_add, coeff_X_of_ne_one (by omega), coeff_C_succ, add_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hroot : x + algebraMap k F ((minpoly k x).coeff 0) = 0 := by
    have h0 := minpoly.aeval k x
    rw [hlin, map_add, aeval_X, aeval_C] at h0
    exact h0
  exact ⟨-(minpoly k x).coeff 0, by rw [map_neg]; linear_combination -hroot⟩

private lemma sum_place_degree_eq_card [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    (S : Finset (TauCeti.Place k F)) :
    (∑ P ∈ S, (P.degree : ℤ)) = (S.card : ℤ) := by
  have hdeg : ∀ P : TauCeti.Place k F, P.degree = 1 := fun P ↦ by
    have : Module.Finite k P.ResidueField := P.finiteDimensional_residueField hF
    exact P.degree_eq_one_of_isAlgClosed_of_isIntegral
  simp [hdeg]

/-- **Mason's Theorem for Algebraic Function Fields in Characteristic Zero**: over an exact
constant field $k$ of characteristic zero, let $F / k$ be an algebraic function field of genus
$g = \mathrm{genus}(F / k)$, let $a, b \in F^\times$ satisfy $a + b = 1$, and let $S$ be a finite
set of places of $F / k$ containing all zeros and poles of $a$ and $b$. Then either $a, b \in k$
or $\max(h(a), h(b)) \le 2g - 2 + \sum_{P \in S} \deg(P)$. -/
theorem mason_function_field_charZero [CharZero k]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (TauCeti.Place k F)) {a b : Fˣ}
    (hS : ∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0)
    (hab : (a : F) + b = 1) :
    ((a : F) ∈ Set.range (algebraMap k F) ∧ (b : F) ∈ Set.range (algebraMap k F)) ∨
      (max (TauCeti.Divisor.globalHeight hF a) (TauCeti.Divisor.globalHeight hF b) : ℤ) ≤
        2 * (TauCeti.genus k F : ℤ) - 2 + ∑ P ∈ S, (P.degree : ℤ) := by
  by_cases ha_const : (a : F) ∈ Set.range (algebraMap k F)
  · left
    refine ⟨ha_const, ?_⟩
    obtain ⟨c, hc⟩ := ha_const
    refine ⟨1 - c, ?_⟩
    rw [map_sub, map_one, hc]
    linear_combination -hab
  · right
    have : ∀ P : TauCeti.Place k F, Algebra.IsSeparable k P.ResidueField :=
      fun P ↦ P.isSeparable_residueField_of_perfectField hF
    have hsep := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    have hDa : KaehlerDifferential.D k F (a : F) ≠ 0 :=
      (TauCeti.D_ne_zero_iff_notMem_range_algebraMap hF hex (a : F)).mpr ha_const
    obtain ⟨heq, hbound⟩ := TauCeti.Divisor.mason_stothers_s_unit hF hex hsep S hS hab hDa
    rw [← heq, max_self]
    exact hbound

/-- **Mason's Theorem over an Algebraically Closed Field of Characteristic Zero**: when $k$ is
algebraically closed of characteristic zero, $k$ is automatically integrally closed in $F$ and
every place has degree $1$, so either $a, b \in k$ or
$\max(h(a), h(b)) \le 2g - 2 + |S|$. -/
theorem mason_function_field_algClosed_charZero [IsAlgClosed k] [CharZero k]
    (hF : TauCeti.IsFunctionField k F)
    (S : Finset (TauCeti.Place k F)) {a b : Fˣ}
    (hS : ∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0)
    (hab : (a : F) + b = 1) :
    ((a : F) ∈ Set.range (algebraMap k F) ∧ (b : F) ∈ Set.range (algebraMap k F)) ∨
      (max (TauCeti.Divisor.globalHeight hF a) (TauCeti.Divisor.globalHeight hF b) : ℤ) ≤
        2 * (TauCeti.genus k F : ℤ) - 2 + (S.card : ℤ) := by
  rw [← sum_place_degree_eq_card hF S]
  exact mason_function_field_charZero hF isIntegrallyClosedIn_of_isAlgClosed S hS hab

/-- **Arbitrary-Characteristic Mason's Theorem over a Perfect Constant Field**:
over any exact perfect constant field $k$ of arbitrary characteristic, if $a, b \in F^\times$
satisfy $a + b = 1$ with support in $S$, then either $da = 0$ in $\Omega^1_{F/k}$ or
$\max(h(a), h(b)) \le 2g - 2 + \sum_{P \in S} \deg(P)$. -/
theorem mason_function_field_perfectField [PerfectField k]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (TauCeti.Place k F)) {a b : Fˣ}
    (hS : ∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0)
    (hab : (a : F) + b = 1) :
    KaehlerDifferential.D k F (a : F) = 0 ∨
      (max (TauCeti.Divisor.globalHeight hF a) (TauCeti.Divisor.globalHeight hF b) : ℤ) ≤
        2 * (TauCeti.genus k F : ℤ) - 2 + ∑ P ∈ S, (P.degree : ℤ) := by
  by_cases hDa : KaehlerDifferential.D k F (a : F) = 0
  · exact Or.inl hDa
  · right
    have : ∀ P : TauCeti.Place k F, Algebra.IsSeparable k P.ResidueField :=
      fun P ↦ P.isSeparable_residueField_of_perfectField hF
    have hsep := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    obtain ⟨heq, hbound⟩ := TauCeti.Divisor.mason_stothers_s_unit hF hex hsep S hS hab hDa
    rw [← heq, max_self]
    exact hbound

/-- **Arbitrary-Characteristic Mason's Theorem over an Algebraically Closed Field**:
over any algebraically closed field $k$ of arbitrary characteristic, $k$ is automatically
integrally closed in $F$ and every place has degree $1$, so if $a, b \in F^\times$ satisfy
$a + b = 1$ with support in $S$, then either $da = 0$ or
$\max(h(a), h(b)) \le 2g - 2 + |S|$. -/
theorem mason_function_field_algClosed [IsAlgClosed k]
    (hF : TauCeti.IsFunctionField k F)
    (S : Finset (TauCeti.Place k F)) {a b : Fˣ}
    (hS : ∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0)
    (hab : (a : F) + b = 1) :
    KaehlerDifferential.D k F (a : F) = 0 ∨
      (max (TauCeti.Divisor.globalHeight hF a) (TauCeti.Divisor.globalHeight hF b) : ℤ) ≤
        2 * (TauCeti.genus k F : ℤ) - 2 + (S.card : ℤ) := by
  rw [← sum_place_degree_eq_card hF S]
  exact mason_function_field_perfectField hF isIntegrallyClosedIn_of_isAlgClosed S hS hab

end FunctionFieldMason

/-! ### Positive-Characteristic Counterexample to Mason's Function-Field Bound -/

section FunctionFieldCounterexample

private lemma ratFunc_globalHeight_eq_max_natDegree {k : Type*} [Field k] (z : (RatFunc k)ˣ) :
    TauCeti.Divisor.globalHeight (TauCeti.IsFunctionField.ratFunc k) z =
      max (z : RatFunc k).num.natDegree (z : RatFunc k).denom.natDegree := by
  have h := TauCeti.Divisor.natCast_globalHeight_eq_degree_poles
    (TauCeti.IsFunctionField.ratFunc k) z
  rw [TauCeti.Divisor.degree_poles_eq_max_natDegree] at h
  exact_mod_cast h

private lemma ratFunc_globalHeight_algebraMap {k : Type*} [Field k] {f : k[X]} (hf : f ≠ 0) :
    TauCeti.Divisor.globalHeight (TauCeti.IsFunctionField.ratFunc k)
      (Units.mk0 (algebraMap k[X] (RatFunc k) f) (RatFunc.algebraMap_ne_zero hf)) =
        f.natDegree := by
  rw [ratFunc_globalHeight_eq_max_natDegree]
  change max (algebraMap k[X] (RatFunc k) f).num.natDegree
    (algebraMap k[X] (RatFunc k) f).denom.natDegree = f.natDegree
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one]
  exact Nat.max_zero _

/-- **Positive-Characteristic Counterexample to Unconditional Function-Field Mason Bound**:
over the algebraically closed field $k = \overline{\mathbb{F}_p}$ (`AlgebraicClosure (ZMod p)`)
of prime characteristic $p > 0$ and the genus-$0$ rational function field $F = k(t)$ (`RatFunc k`),
the units $a = -t^p$ and $b = 1 + t^p = (1 + t)^p$ satisfy $a + b = 1$ and have all zeros and
poles in $S = \{P_0, P_{-1}, P_\infty\}$ with $|S| = 3$, yet $a, b \notin k$ and
$\max(h(a), h(b)) = p > 1 = 2g - 2 + |S|$. -/
theorem mason_function_field_char_p_counterexample (p : ℕ) [hp : Fact p.Prime] :
    let k := AlgebraicClosure (ZMod p)
    let F := RatFunc k
    let hF : TauCeti.IsFunctionField k F := TauCeti.IsFunctionField.ratFunc k
    ∃ (S : Finset (TauCeti.Place k F)) (a b : Fˣ),
      IsAlgClosed k ∧
      IsIntegrallyClosedIn k F ∧
      (∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0) ∧
      (a : F) + (b : F) = 1 ∧
      (a : F) ∉ Set.range (algebraMap k F) ∧
      (b : F) ∉ Set.range (algebraMap k F) ∧
      TauCeti.genus k F = 0 ∧
      S.card = 3 ∧
      TauCeti.Divisor.globalHeight hF a = p ∧
      TauCeti.Divisor.globalHeight hF b = p ∧
      ¬ ((max (TauCeti.Divisor.globalHeight hF a) (TauCeti.Divisor.globalHeight hF b) : ℤ) ≤
          2 * (TauCeti.genus k F : ℤ) - 2 + (S.card : ℤ)) := by
  classical
  dsimp only
  let k := AlgebraicClosure (ZMod p)
  let F := RatFunc k
  let hF : TauCeti.IsFunctionField k F := TauCeti.IsFunctionField.ratFunc k
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have hp2 : 2 ≤ p := hp.out.two_le
  have h1X_monic : (X + 1 : k[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : k)
  have h1X_ne : (1 + X : k[X]) ≠ 0 := by
    rw [add_comm]
    exact h1X_monic.ne_zero
  have ha_poly_ne : (-X ^ p : k[X]) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero p X_ne_zero)
  have hb_pow : (1 + X ^ p : k[X]) = (1 + X) ^ p := by
    rw [add_pow_char, one_pow]
  have hb_poly_ne : (1 + X ^ p : k[X]) ≠ 0 := by
    rw [hb_pow]
    exact pow_ne_zero p h1X_ne
  let a : Fˣ := Units.mk0 (algebraMap k[X] F (-X ^ p)) (RatFunc.algebraMap_ne_zero ha_poly_ne)
  let b : Fˣ := Units.mk0 (algebraMap k[X] F (1 + X ^ p)) (RatFunc.algebraMap_ne_zero hb_poly_ne)
  let P0 : TauCeti.Place k F := TauCeti.Place.adicOfIrreducible (irreducible_X (R := k))
  let Pm1 : TauCeti.Place k F :=
    TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k))
  let Pinf : TauCeti.Place k F := TauCeti.Place.infty k
  let S : Finset (TauCeti.Place k F) := {P0, Pm1, Pinf}
  have hP0_eq : P0 = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) := by
    simp only [P0, map_zero, sub_zero]
  have hP0_ne_Pm1 : P0 ≠ Pm1 := by
    rw [hP0_eq]
    intro heq
    have h01 : (0 : k) = -1 := TauCeti.Place.adicOfIrreducible_X_sub_C_injective heq
    exact one_ne_zero (by linear_combination h01)
  have hP0_ne_Pinf : P0 ≠ Pinf := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hPm1_ne_Pinf : Pm1 ≠ Pinf := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hS_card : S.card = 3 := by
    simp [S, hP0_ne_Pm1, hP0_ne_Pinf, hPm1_ne_Pinf]
  have hab : (a : F) + (b : F) = 1 := by
    change algebraMap k[X] F (-X ^ p) + algebraMap k[X] F (1 + X ^ p) = 1
    rw [← map_add]
    have h1 : (-X ^ p : k[X]) + (1 + X ^ p) = 1 := by ring
    rw [h1, map_one]
  have hS_ord : ∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0 := by
    intro P hP
    have hP_ne_inf : P ≠ Pinf := fun h ↦ hP (by simp [S, h])
    have hP_ne_0 : P ≠ P0 := fun h ↦ hP (by simp [S, h])
    have hP_ne_m1 : P ≠ Pm1 := fun h ↦ hP (by simp [S, h])
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl hP_ne_inf
    · have hnot_X : ¬ Associated q (X : k[X]) := fun hass ↦
        hP_ne_0 ((TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
          irreducible_X).mpr hass)
      have hnot_X1 : ¬ Associated q (X - C (-1 : k)) := fun hass ↦
        hP_ne_m1 ((TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
          (irreducible_X_sub_C (-1 : k))).mpr hass)
      have hord_a : (TauCeti.Place.adicOfIrreducible hq).ord (a : F) = 0 := by
        change (TauCeti.Place.adicOfIrreducible hq).ord (algebraMap k[X] F (-X ^ p)) = 0
        rw [map_neg, TauCeti.Place.ord_neg, map_pow, TauCeti.Place.ord_pow,
          show algebraMap k[X] F X = (RatFunc.X : F) from rfl,
          TauCeti.Place.ord_adicOfIrreducible_X_of_not_associated hq hnot_X, mul_zero]
      have hord_b : (TauCeti.Place.adicOfIrreducible hq).ord (b : F) = 0 := by
        change (TauCeti.Place.adicOfIrreducible hq).ord (algebraMap k[X] F (1 + X ^ p)) = 0
        rw [hb_pow, map_pow, TauCeti.Place.ord_pow]
        have h1X_eq : algebraMap k[X] F (1 + X) = (RatFunc.X : F) - RatFunc.C (-1 : k) := by
          rw [map_add, map_one, show algebraMap k[X] F X = (RatFunc.X : F) from rfl,
            map_neg, map_one, sub_neg_eq_add, add_comm]
        rw [h1X_eq, TauCeti.Place.ord_adicOfIrreducible_X_sub_C_of_not_associated hq hnot_X1,
          mul_zero]
      exact ⟨hord_a, hord_b⟩
  have hheight_a : TauCeti.Divisor.globalHeight hF a = p := by
    rw [ratFunc_globalHeight_algebraMap ha_poly_ne, natDegree_neg, natDegree_X_pow]
  have hheight_b : TauCeti.Divisor.globalHeight hF b = p := by
    rw [ratFunc_globalHeight_algebraMap hb_poly_ne, add_comm, ← C_1, natDegree_X_pow_add_C]
  have ha_not_const : (a : F) ∉ Set.range (algebraMap k F) := by
    rw [← TauCeti.Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
      TauCeti.isIntegrallyClosedIn_ratFunc a, hheight_a]
    omega
  have hb_not_const : (b : F) ∉ Set.range (algebraMap k F) := by
    rw [← TauCeti.Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
      TauCeti.isIntegrallyClosedIn_ratFunc b, hheight_b]
    omega
  have hgenus : TauCeti.genus k F = 0 := TauCeti.genus_ratFunc k
  refine ⟨S, a, b, inferInstance, TauCeti.isIntegrallyClosedIn_ratFunc, hS_ord, hab,
    ha_not_const, hb_not_const, hgenus, hS_card, hheight_a, hheight_b, ?_⟩
  rw [hheight_a, hheight_b, hgenus, hS_card, max_self]
  omega

end FunctionFieldCounterexample

/-! ### Section 8: Reduction from Mason's Theorem on $C = \mathbb{P}^1$ to Mason--Stothers -/

section P1Reduction

variable {k : Type*} [Field k]

private lemma ratFunc_globalHeight_neg_div_eq_max {a c : k[X]}
    (ha : a ≠ 0) (hc : c ≠ 0) (hac : IsCoprime a c) :
    TauCeti.Divisor.globalHeight (TauCeti.IsFunctionField.ratFunc k)
      (Units.mk0 (algebraMap k[X] (RatFunc k) (-a) / algebraMap k[X] (RatFunc k) c)
        (div_ne_zero (RatFunc.algebraMap_ne_zero (neg_ne_zero.mpr ha))
          (RatFunc.algebraMap_ne_zero hc))) = max a.natDegree c.natDegree := by
  classical
  set z : (RatFunc k)ˣ :=
    Units.mk0 (algebraMap k[X] (RatFunc k) (-a) / algebraMap k[X] (RatFunc k) c)
      (div_ne_zero (RatFunc.algebraMap_ne_zero (neg_ne_zero.mpr ha))
        (RatFunc.algebraMap_ne_zero hc))
  rw [ratFunc_globalHeight_eq_max_natDegree z]
  have hnum_denom :
      algebraMap k[X] (RatFunc k) (z : RatFunc k).num /
        algebraMap k[X] (RatFunc k) (z : RatFunc k).denom =
      algebraMap k[X] (RatFunc k) (-a) / algebraMap k[X] (RatFunc k) c :=
    (z : RatFunc k).num_div_denom
  have hcross : (z : RatFunc k).num * c = -a * (z : RatFunc k).denom := by
    apply RatFunc.algebraMap_injective k
    rw [map_mul, map_mul]
    have hzd : algebraMap k[X] (RatFunc k) (z : RatFunc k).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (z : RatFunc k).denom_ne_zero
    have hcd : algebraMap k[X] (RatFunc k) c ≠ 0 := RatFunc.algebraMap_ne_zero hc
    have h1 := congrArg (· * (algebraMap k[X] (RatFunc k) (z : RatFunc k).denom *
      algebraMap k[X] (RatFunc k) c)) hnum_denom
    field_simp [hzd, hcd] at h1
    linear_combination h1
  have hcop_z : IsCoprime (z : RatFunc k).num (z : RatFunc k).denom :=
    (z : RatFunc k).isCoprime_num_denom
  have hcop_ac : IsCoprime (-a) c := hac.neg_left
  have hnum_dvd : (z : RatFunc k).num ∣ -a :=
    hcop_z.dvd_of_dvd_mul_right ⟨c, by linear_combination hcross.symm⟩
  have ha_dvd : -a ∣ (z : RatFunc k).num :=
    hcop_ac.dvd_of_dvd_mul_right ⟨(z : RatFunc k).denom, by linear_combination hcross⟩
  have hden_dvd : (z : RatFunc k).denom ∣ c :=
    hcop_z.symm.dvd_of_dvd_mul_left ⟨-a, by linear_combination hcross⟩
  have hc_dvd : c ∣ (z : RatFunc k).denom :=
    hcop_ac.symm.dvd_of_dvd_mul_left ⟨(z : RatFunc k).num, by linear_combination hcross.symm⟩
  have hnum_ne : (z : RatFunc k).num ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcross
    exact mul_ne_zero (neg_ne_zero.mpr ha) (z : RatFunc k).denom_ne_zero hcross.symm
  have hdeg_num : (z : RatFunc k).num.natDegree = a.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hnum_dvd (neg_ne_zero.mpr ha)
    have h2 := Polynomial.natDegree_le_of_dvd ha_dvd hnum_ne
    rw [natDegree_neg] at h1 h2
    omega
  have hdeg_den : (z : RatFunc k).denom.natDegree = c.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hden_dvd hc
    have h2 := Polynomial.natDegree_le_of_dvd hc_dvd (z : RatFunc k).denom_ne_zero
    omega
  rw [hdeg_num, hdeg_den]

/-- **$C = \mathbb{P}^1$ Reduction of Mason's Function-Field Bound to Mason--Stothers**:
for nonzero coprime polynomials $a, b, c \in k[X]$ satisfying $a + b + c = 0$, setting
$u = -a/c$ and $v = -b/c$ in $F = k(t)$ (`RatFunc k`) gives $u + v = 1$,
$\max(h(u), h(v)) = \max(\deg a, \deg b, \deg c)$, and a finite place support $S$ (the finite
places dividing $a b c$ together with $\infty$) such that
$\sum_{P \in S} \deg(P) = \deg(\mathrm{rad}(a b c)) + 1$ and
$2 \cdot \mathrm{genus}(k(t)/k) - 2 + \sum_{P \in S} \deg(P) = \deg(\mathrm{rad}(a b c)) - 1$. -/
theorem mason_function_field_p1_reduction [DecidableEq k] {a b c : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0) :
    let F := RatFunc k
    let hF : TauCeti.IsFunctionField k F := TauCeti.IsFunctionField.ratFunc k
    ∃ (S : Finset (TauCeti.Place k F)) (u v : Fˣ),
      (u : F) = algebraMap k[X] F (-a) / algebraMap k[X] F c ∧
      (v : F) = algebraMap k[X] F (-b) / algebraMap k[X] F c ∧
      (u : F) + (v : F) = 1 ∧
      (∀ P ∉ S, P.ord (u : F) = 0 ∧ P.ord (v : F) = 0) ∧
      max (TauCeti.Divisor.globalHeight hF u) (TauCeti.Divisor.globalHeight hF v) =
        max (max a.natDegree b.natDegree) c.natDegree ∧
      (∑ P ∈ S, (P.degree : ℤ)) =
        ((UniqueFactorizationMonoid.radical (a * b * c)).natDegree : ℤ) + 1 ∧
      2 * (TauCeti.genus k F : ℤ) - 2 + (∑ P ∈ S, (P.degree : ℤ)) =
        ((UniqueFactorizationMonoid.radical (a * b * c)).natDegree : ℤ) - 1 := by
  classical
  dsimp only
  have ⟨_, hbc, hca⟩ := (isCoprime_pair_iff_of_add_add_eq_zero hsum).mp hab
  have habc : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  let u : (RatFunc k)ˣ :=
    Units.mk0 (algebraMap k[X] (RatFunc k) (-a) / algebraMap k[X] (RatFunc k) c)
      (div_ne_zero (RatFunc.algebraMap_ne_zero (neg_ne_zero.mpr ha))
        (RatFunc.algebraMap_ne_zero hc))
  let v : (RatFunc k)ˣ :=
    Units.mk0 (algebraMap k[X] (RatFunc k) (-b) / algebraMap k[X] (RatFunc k) c)
      (div_ne_zero (RatFunc.algebraMap_ne_zero (neg_ne_zero.mpr hb))
        (RatFunc.algebraMap_ne_zero hc))
  let pf := UniqueFactorizationMonoid.primeFactors (a * b * c)
  let mkP : ∀ q ∈ pf, TauCeti.Place k (RatFunc k) := fun q hq ↦
    TauCeti.Place.adicOfIrreducible ((mem_primeFactors_iff_monic_irreducible_dvd habc).mp hq).2.1
  let Sfin : Finset (TauCeti.Place k (RatFunc k)) := pf.attach.image (fun q ↦ mkP q.1 q.2)
  let S : Finset (TauCeti.Place k (RatFunc k)) := insert (TauCeti.Place.infty k) Sfin
  have hinf_notMem : TauCeti.Place.infty k ∉ Sfin := by
    simp only [Sfin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    rintro ⟨q, hq, heq⟩
    exact TauCeti.Place.adicOfIrreducible_ne_infty _ heq
  have hinj : ∀ q₁ ∈ pf.attach, ∀ q₂ ∈ pf.attach,
      mkP q₁.1 q₁.2 = mkP q₂.1 q₂.2 → q₁ = q₂ := by
    intro ⟨q₁, hq₁⟩ _ ⟨q₂, hq₂⟩ _ heq
    have h1 := (mem_primeFactors_iff_monic_irreducible_dvd habc).mp hq₁
    have h2 := (mem_primeFactors_iff_monic_irreducible_dvd habc).mp hq₂
    have hass : Associated q₁ q₂ :=
      (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff h1.2.1 h2.2.1).mp heq
    exact Subtype.ext (hass.eq_of_normalized h1.1.normalize_eq_self h2.1.normalize_eq_self)
  have hsum_fin : (∑ P ∈ Sfin, P.degree) =
      (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by
    rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj x hx y hy hxy)]
    have hdeg_each : ∀ q : {x // x ∈ pf}, (mkP q.1 q.2).degree = q.1.natDegree := fun q ↦
      TauCeti.Place.degree_adicOfIrreducible _
    simp_rw [hdeg_each]
    rw [Finset.sum_attach pf (fun q ↦ q.natDegree), radical_def]
    symm
    refine Polynomial.natDegree_prod_of_monic pf id ?_
    intro q hq
    exact ((mem_primeFactors_iff_monic_irreducible_dvd habc).mp hq).1
  have hsum_S : (∑ P ∈ S, (P.degree : ℤ)) =
      ((UniqueFactorizationMonoid.radical (a * b * c)).natDegree : ℤ) + 1 := by
    rw [Finset.sum_insert hinf_notMem, TauCeti.Place.degree_infty, Nat.cast_one, ← Nat.cast_sum,
      hsum_fin, add_comm]
  have huv : (u : RatFunc k) + (v : RatFunc k) = 1 := by
    change algebraMap k[X] (RatFunc k) (-a) / algebraMap k[X] (RatFunc k) c +
      algebraMap k[X] (RatFunc k) (-b) / algebraMap k[X] (RatFunc k) c = 1
    rw [← add_div, ← map_add]
    have hneg : -a + -b = c := by linear_combination -hsum
    rw [hneg, div_self (RatFunc.algebraMap_ne_zero hc)]
  have hS_ord : ∀ P ∉ S, P.ord (u : RatFunc k) = 0 ∧ P.ord (v : RatFunc k) = 0 := by
    intro P hP
    have hP_ne_inf : P ≠ TauCeti.Place.infty k := fun h ↦
      hP (by simp [S, h])
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl hP_ne_inf
    · have hq_not_dvd : ¬ q ∣ a * b * c := by
        intro hdvd
        have hnorm_irred : Irreducible (normalize q) :=
          (associated_normalize q).irreducible hq
        have hnorm_mem : normalize q ∈ pf := by
          rw [mem_primeFactors_iff_monic_irreducible_dvd habc]
          exact ⟨Polynomial.monic_normalize hq.ne_zero, hnorm_irred,
            (associated_normalize q).dvd_iff_dvd_left.mp hdvd⟩
        have hmem_Sfin : TauCeti.Place.adicOfIrreducible hq ∈ Sfin := by
          rw [Finset.mem_image]
          refine ⟨⟨normalize q, hnorm_mem⟩, Finset.mem_attach _ _, ?_⟩
          exact (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ hq).mpr
            (associated_normalize q).symm
        exact hP (Finset.mem_insert_of_mem hmem_Sfin)
      have hqa : ¬ q ∣ a := fun h ↦ hq_not_dvd (h.trans ⟨b * c, by ring⟩)
      have hqb : ¬ q ∣ b := fun h ↦ hq_not_dvd (h.trans ⟨a * c, by ring⟩)
      have hqc : ¬ q ∣ c := fun h ↦ hq_not_dvd (h.trans ⟨a * b, by ring⟩)
      have hord_poly : ∀ r : k[X], r ≠ 0 → ¬ q ∣ r →
          (TauCeti.Place.adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) r) = 0 := by
        intro r hr0 hr
        rw [TauCeti.Place.ord_adicOfIrreducible_eq_zero_iff hq (RatFunc.algebraMap_ne_zero hr0),
          RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
        exact ⟨hr, fun hd1 ↦ hq.not_isUnit (isUnit_of_dvd_one hd1)⟩
      constructor
      · change (TauCeti.Place.adicOfIrreducible hq).ord
            (algebraMap k[X] (RatFunc k) (-a) / algebraMap k[X] (RatFunc k) c) = 0
        rw [TauCeti.Place.ord_div _ (RatFunc.algebraMap_ne_zero (neg_ne_zero.mpr ha))
          (RatFunc.algebraMap_ne_zero hc), map_neg, TauCeti.Place.ord_neg,
          hord_poly a ha hqa, hord_poly c hc hqc, sub_zero]
      · change (TauCeti.Place.adicOfIrreducible hq).ord
            (algebraMap k[X] (RatFunc k) (-b) / algebraMap k[X] (RatFunc k) c) = 0
        rw [TauCeti.Place.ord_div _ (RatFunc.algebraMap_ne_zero (neg_ne_zero.mpr hb))
          (RatFunc.algebraMap_ne_zero hc), map_neg, TauCeti.Place.ord_neg,
          hord_poly b hb hqb, hord_poly c hc hqc, sub_zero]
  have hmax_height :
      max (TauCeti.Divisor.globalHeight (TauCeti.IsFunctionField.ratFunc k) u)
        (TauCeti.Divisor.globalHeight (TauCeti.IsFunctionField.ratFunc k) v) =
      max (max a.natDegree b.natDegree) c.natDegree := by
    rw [ratFunc_globalHeight_neg_div_eq_max ha hc hca.symm,
      ratFunc_globalHeight_neg_div_eq_max hb hc hbc]
    omega
  refine ⟨S, u, v, rfl, rfl, huv, hS_ord, hmax_height, hsum_S, ?_⟩
  rw [TauCeti.genus_ratFunc k, hsum_S]
  omega

/-- Intended-domain non-vacuity and sharpness witness for `mason_function_field_algClosed_charZero`
over $k = \overline{\mathbb{Q}}$ and $F = k(t)$: taking $a = -t$, $b = 1 + t$, and
$S = \{P_0, P_{-1}, P_\infty\}$ yields $a + b = 1$, $a, b \notin k$, $|S| = 3$, and exact equality
$\max(h(a), h(b)) = 1 = 2 \cdot 0 - 2 + 3$. -/
theorem mason_function_field_algClosed_charZero_nonvacuous :
    let k := AlgebraicClosure ℚ
    let F := RatFunc k
    let hF : TauCeti.IsFunctionField k F := TauCeti.IsFunctionField.ratFunc k
    ∃ (S : Finset (TauCeti.Place k F)) (a b : Fˣ),
      IsAlgClosed k ∧
      CharZero k ∧
      IsIntegrallyClosedIn k F ∧
      (∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0) ∧
      (a : F) + (b : F) = 1 ∧
      (a : F) ∉ Set.range (algebraMap k F) ∧
      (b : F) ∉ Set.range (algebraMap k F) ∧
      (max (TauCeti.Divisor.globalHeight hF a) (TauCeti.Divisor.globalHeight hF b) : ℤ) =
        2 * (TauCeti.genus k F : ℤ) - 2 + (S.card : ℤ) := by
  classical
  dsimp only
  let k := AlgebraicClosure ℚ
  let F := RatFunc k
  let hF : TauCeti.IsFunctionField k F := TauCeti.IsFunctionField.ratFunc k
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  have ha_ne : (-X : k[X]) ≠ 0 := neg_ne_zero.mpr X_ne_zero
  have h1X_monic : (X + 1 : k[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : k)
  have hb_ne : (1 + X : k[X]) ≠ 0 := by
    rw [add_comm]
    exact h1X_monic.ne_zero
  let a : Fˣ := Units.mk0 (algebraMap k[X] F (-X)) (RatFunc.algebraMap_ne_zero ha_ne)
  let b : Fˣ := Units.mk0 (algebraMap k[X] F (1 + X)) (RatFunc.algebraMap_ne_zero hb_ne)
  let P0 : TauCeti.Place k F := TauCeti.Place.adicOfIrreducible (irreducible_X (R := k))
  let Pm1 : TauCeti.Place k F := TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k))
  let Pinf : TauCeti.Place k F := TauCeti.Place.infty k
  let S : Finset (TauCeti.Place k F) := {P0, Pm1, Pinf}
  have hP0_eq : P0 = TauCeti.Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) := by
    simp only [P0, map_zero, sub_zero]
  have hP0_ne_Pm1 : P0 ≠ Pm1 := by
    rw [hP0_eq]
    intro heq
    have h01 : (0 : k) = -1 := TauCeti.Place.adicOfIrreducible_X_sub_C_injective heq
    exact one_ne_zero (by linear_combination h01)
  have hP0_ne_Pinf : P0 ≠ Pinf := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hPm1_ne_Pinf : Pm1 ≠ Pinf := TauCeti.Place.adicOfIrreducible_ne_infty _
  have hS_card : S.card = 3 := by
    simp [S, hP0_ne_Pm1, hP0_ne_Pinf, hPm1_ne_Pinf]
  have hab : (a : F) + (b : F) = 1 := by
    change algebraMap k[X] F (-X) + algebraMap k[X] F (1 + X) = 1
    rw [← map_add]
    have h1 : (-X : k[X]) + (1 + X) = 1 := by ring
    rw [h1, map_one]
  have hS_ord : ∀ P ∉ S, P.ord (a : F) = 0 ∧ P.ord (b : F) = 0 := by
    intro P hP
    have hP_ne_inf : P ≠ Pinf := fun h ↦ hP (by simp [S, h])
    have hP_ne_0 : P ≠ P0 := fun h ↦ hP (by simp [S, h])
    have hP_ne_m1 : P ≠ Pm1 := fun h ↦ hP (by simp [S, h])
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl hP_ne_inf
    · have hnot_X : ¬ Associated q (X : k[X]) := fun hass ↦
        hP_ne_0 ((TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
          irreducible_X).mpr hass)
      have hnot_X1 : ¬ Associated q (X - C (-1 : k)) := fun hass ↦
        hP_ne_m1 ((TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
          (irreducible_X_sub_C (-1 : k))).mpr hass)
      constructor
      · change (TauCeti.Place.adicOfIrreducible hq).ord (algebraMap k[X] F (-X)) = 0
        rw [map_neg, TauCeti.Place.ord_neg, show algebraMap k[X] F X = (RatFunc.X : F) from rfl,
          TauCeti.Place.ord_adicOfIrreducible_X_of_not_associated hq hnot_X]
      · change (TauCeti.Place.adicOfIrreducible hq).ord (algebraMap k[X] F (1 + X)) = 0
        have h1X_eq : algebraMap k[X] F (1 + X) = (RatFunc.X : F) - RatFunc.C (-1 : k) := by
          rw [map_add, map_one, show algebraMap k[X] F X = (RatFunc.X : F) from rfl,
            map_neg, map_one, sub_neg_eq_add, add_comm]
        rw [h1X_eq, TauCeti.Place.ord_adicOfIrreducible_X_sub_C_of_not_associated hq hnot_X1]
  have hheight_a : TauCeti.Divisor.globalHeight hF a = 1 := by
    rw [ratFunc_globalHeight_algebraMap ha_ne, natDegree_neg, natDegree_X]
  have hheight_b : TauCeti.Divisor.globalHeight hF b = 1 := by
    rw [ratFunc_globalHeight_algebraMap hb_ne, add_comm, ← C_1, natDegree_X_add_C]
  have ha_not_const : (a : F) ∉ Set.range (algebraMap k F) := by
    rw [← TauCeti.Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
      TauCeti.isIntegrallyClosedIn_ratFunc a, hheight_a]
    decide
  have hb_not_const : (b : F) ∉ Set.range (algebraMap k F) := by
    rw [← TauCeti.Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
      TauCeti.isIntegrallyClosedIn_ratFunc b, hheight_b]
    decide
  refine ⟨S, a, b, inferInstance, inferInstance, TauCeti.isIntegrallyClosedIn_ratFunc, hS_ord,
    hab, ha_not_const, hb_not_const, ?_⟩
  rw [hheight_a, hheight_b, TauCeti.genus_ratFunc k, hS_card, max_self]
  norm_num

end P1Reduction

end Papers.arxiv_2408_15180
