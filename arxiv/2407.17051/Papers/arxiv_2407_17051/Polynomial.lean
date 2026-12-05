module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Hui Lei,
   Anders Yeo, Yacong Zhou, "Number of Subgraphs and Their Converses in Tournaments and New
   Digraph Polynomials", arXiv:2407.17051, https://arxiv.org/abs/2407.17051v1, DOI:
   https://doi.org/10.1002/jgt.23257. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Papers.arxiv_2407_17051.BridgeMirror

/-!
# Degree Sequence Polynomials of Oriented Graphs (Section 3, Part 1)

This module formalizes the first half of Section 3 of
Ai–Gutin–Lei–Yeo–Zhou (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`), introducing the degree
sequence polynomial `P_D(x) = ∑_{u ∈ V(D)} (1 + x)^{d^+(u)} (1 - x)^{d^-(u)}` (`degSeqPoly`),
proving Theorem `\ref{lem: polyn}` via the random tournament model `T_p`, and deriving the parity
and coefficient criteria for converse invariance.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17051`:

- `degSeqPoly`, `degSeqPoly_def`, `degSeqPoly_bot`, `iso_degSeqPoly_eq`,
  `degSeqPoly_reverse_eq_comp_neg_X`, `degSeqPoly_coeff_reverse`, `degSeqPoly_eval`,
  `degSeqPoly_aeval`, `degSeqPoly_natDegree_le_maxTotalDegree`,
  `degSeqPoly_coeff_eq_zero_of_maxTotalDegree_lt`, `degSeqPoly_coeff_eq_sum`
- `maxOddTotalDegree`, `maxOddTotalDegree_def`, `maxOddTotalDegree_le`,
  `odd_maxOddTotalDegree_of_pos`, `maxOddTotalDegree_eq_maxTotalDegree_of_odd`,
  `maxOddTotalDegree_eq_sub_one_of_even`, `iso_maxOddTotalDegree_eq`, `maxOddTotalDegree_reverse`,
  `maxOddTotalDegree_bot`
- `randomTournamentWeight`, `randomTournamentWeight_def`,
  `randomTournamentWeight_of_isTournament`, `randomTournamentWeight_of_not_isTournament`,
  `randomTournamentWeight_eq_prod_upper`, `randomTournamentWeight_nonneg`,
  `sum_randomTournamentWeight_eq_one`, `sum_pinnedIsmCount_left`,
  `expected_pinnedIsmCount_randomTournament`, `expected_ismCount_randomTournament`,
  `expected_ismCount_randomTournament_aeval`, `isConverseInvariant_sum_one_add_two_mul_pow_eq`,
  `isConverseInvariant_degSeqPoly_reverse_eq`, `isConverseInvariant_degSeqPoly_comp_neg_X_eq`
- `isConverseInvariant_sum_two_pow_outDegree_eq_inDegree`,
  `isConverseInvariant_sum_two_pow_source_eq_sink`, `degSeqPoly_reverse_eq_iff_eval_neg`,
  `degSeqPoly_reverse_eq_iff_function_even`,
  `degSeqPoly_reverse_eq_iff_forall_odd_coeff_eq_zero`,
  `isConverseInvariant_degSeqPoly_coeff_eq_zero_of_odd`, `degSeqPoly_coeff_one`,
  `degSeqPoly_coeff_three_eq`, `degSeqPoly_coeff_three_eq_zero_iff`
- `degSeqPoly_coeff_maxOddTotalDegree_of_even`,
  `coeff_maxOddTotalDegree_even_summand_eq`,
  `isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_even`,
  `degSeqPoly_coeff_maxOddTotalDegree_of_odd`,
  `isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_odd`,
  `isOrientationOf_not_isConverseInvariant_of_odd_maxDegree_odd_card`,
  `isOrientationOf_exists_tourn_subdigraphCount_ne_of_odd_maxDeg_odd_card`,
  `exists_isOrientationOf_odd_maxDegree_odd_card_witness`

## Source correspondence

- `main.tex` (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`):
  - Section 1 & Section 3: `degSeqPoly`, `randomTournamentWeight`, Eq. `\ref{Ism}`
    (`expected_pinnedIsmCount_randomTournament`, `expected_ismCount_randomTournament`,
    `expected_ismCount_randomTournament_aeval`), Eq. `\ref{infi}`
    (`isConverseInvariant_sum_one_add_two_mul_pow_eq`), and Theorem `\ref{lem: polyn}`
    (`isConverseInvariant_degSeqPoly_reverse_eq`, `isConverseInvariant_degSeqPoly_comp_neg_X_eq`).
  - Corollary `\ref{cor:sources and sinks}`:
    `isConverseInvariant_sum_two_pow_outDegree_eq_inDegree`,
    `isConverseInvariant_sum_two_pow_source_eq_sink`.
  - Binomial coefficient formula & `Δ_o(D)`: `degSeqPoly_coeff_eq_sum`, `maxOddTotalDegree`.
  - Theorem `\ref{thm:1}`: `degSeqPoly_reverse_eq_iff_eval_neg`,
    `degSeqPoly_reverse_eq_iff_function_even`,
    `degSeqPoly_reverse_eq_iff_forall_odd_coeff_eq_zero`.
  - `c_1(D) = 0` and Eq. `\ref{cod:c3}`: `degSeqPoly_coeff_one`, `degSeqPoly_coeff_three_eq`,
    `degSeqPoly_coeff_three_eq_zero_iff`.
  - Eq. `\ref{cod:cd}`, Eq. `\ref{cod:cd2}`:
    `degSeqPoly_coeff_maxOddTotalDegree_of_even`,
    `isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_even`,
    `degSeqPoly_coeff_maxOddTotalDegree_of_odd`,
    `isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_odd`.
  - Corollary `\ref{cor3.6}`:
    `isOrientationOf_not_isConverseInvariant_of_odd_maxDegree_odd_card`,
    `isOrientationOf_exists_tourn_subdigraphCount_ne_of_odd_maxDeg_odd_card`,
    `exists_isOrientationOf_odd_maxDegree_odd_card_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17051

open Finset Function Digraph

/-! ### Section 1: Degree Sequence Polynomial and Maximum Odd Total Degree -/

section DegSeqPoly

variable {U V W : Type*}

/-- The degree sequence polynomial
`P_D(x) = ∑ u, (1 + x) ^ D.outDegree u * (1 - x) ^ D.inDegree u` over `ℤ` for a finite
digraph `D`. -/
noncomputable def degSeqPoly [Fintype V] (D : Digraph V) : Polynomial ℤ :=
  ∑ u : V, (1 + Polynomial.X) ^ D.outDegree u * (1 - Polynomial.X) ^ D.inDegree u

/-- Definitional unfolding of `degSeqPoly`. -/
lemma degSeqPoly_def [Fintype V] (D : Digraph V) :
    degSeqPoly D =
      ∑ u : V, (1 + Polynomial.X) ^ D.outDegree u * (1 - Polynomial.X) ^ D.inDegree u := rfl

/-- The empty digraph `⊥` on `V` has constant degree sequence polynomial `Fintype.card V`. -/
@[simp] theorem degSeqPoly_bot [Fintype V] :
    degSeqPoly (⊥ : Digraph V) = (Fintype.card V : Polynomial ℤ) := by
  rw [degSeqPoly_def]; simp

/-- Digraph isomorphisms preserve `degSeqPoly`. -/
theorem iso_degSeqPoly_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : degSeqPoly E = degSeqPoly D := by
  rw [degSeqPoly_def, degSeqPoly_def, ← φ.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (1 + Polynomial.X) ^ E.outDegree (φ v) * (1 - Polynomial.X) ^ E.inDegree (φ v) = _
  rw [φ.outDegree_eq v, φ.inDegree_eq v]

/-- Reversing all arcs negates the variable in `degSeqPoly`:
`degSeqPoly D.reverse = (degSeqPoly D).comp (-Polynomial.X)`. -/
theorem degSeqPoly_reverse_eq_comp_neg_X [Fintype V] (D : Digraph V) :
    degSeqPoly D.reverse = (degSeqPoly D).comp (-Polynomial.X) := by
  rw [degSeqPoly_def, degSeqPoly_def, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [outDegree_reverse, inDegree_reverse, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : Polynomial R) (t : ℕ) :
    (p.comp (-Polynomial.X)).coeff t = (-1 : R) ^ t * p.coeff t := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial n a =>
    have hneg : (-1 : Polynomial R) ^ n = Polynomial.C ((-1 : R) ^ n) := by simp
    rw [Polynomial.monomial_comp, neg_pow, hneg, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : t = n
    · simp [h, mul_comm]
    · simp [h]

/-- The `t`-th coefficient of `degSeqPoly D.reverse` is `(-1)^t` times that of `degSeqPoly D`. -/
@[simp] theorem degSeqPoly_coeff_reverse [Fintype V] (D : Digraph V) (t : ℕ) :
    (degSeqPoly D.reverse).coeff t = (-1 : ℤ) ^ t * (degSeqPoly D).coeff t := by
  rw [degSeqPoly_reverse_eq_comp_neg_X, coeff_comp_neg_X]

/-- Evaluation of `degSeqPoly D` at an integer `x`. -/
@[simp] theorem degSeqPoly_eval [Fintype V] (D : Digraph V) (x : ℤ) :
    (degSeqPoly D).eval x = ∑ u : V, (1 + x) ^ D.outDegree u * (1 - x) ^ D.inDegree u := by
  rw [degSeqPoly_def, Polynomial.eval_finsetSum]; simp

/-- Evaluation of `degSeqPoly D` via `Polynomial.aeval` in any commutative ring `R`. -/
theorem degSeqPoly_aeval [Fintype V] {R : Type*} [CommRing R] (D : Digraph V) (x : R) :
    Polynomial.aeval x (degSeqPoly D) =
      ∑ u : V, (1 + x) ^ D.outDegree u * (1 - x) ^ D.inDegree u := by
  rw [degSeqPoly_def, map_sum]; simp

private lemma natDegree_one_add_X_pow_le (a : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ a).natDegree ≤ a := by
  have h1 : (1 + Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  exact (Polynomial.natDegree_pow_le).trans
    ((Nat.mul_le_mul_left a h1).trans (Nat.le_of_eq (mul_one a)))

private lemma natDegree_one_sub_X_pow_le (b : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ b).natDegree ≤ b := by
  have h2 : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Polynomial.natDegree_pow_le).trans
    ((Nat.mul_le_mul_left b h2).trans (Nat.le_of_eq (mul_one b)))

private lemma natDegree_term_le (a b : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ a * (1 - Polynomial.X) ^ b).natDegree ≤ a + b :=
  Polynomial.natDegree_mul_le.trans
    (add_le_add (natDegree_one_add_X_pow_le a) (natDegree_one_sub_X_pow_le b))

/-- The degree of `degSeqPoly D` is bounded above by `maxTotalDegree D`. -/
theorem degSeqPoly_natDegree_le_maxTotalDegree [Fintype V] (D : Digraph V) :
    (degSeqPoly D).natDegree ≤ maxTotalDegree D := by
  rw [degSeqPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun u _ ↦ ?_
  refine (natDegree_term_le _ _).trans ?_
  rw [← totalDegree_def]; exact totalDegree_le_maxTotalDegree D u

/-- Every coefficient of `degSeqPoly D` of index strictly above `maxTotalDegree D` vanishes. -/
theorem degSeqPoly_coeff_eq_zero_of_maxTotalDegree_lt [Fintype V] (D : Digraph V) {t : ℕ}
    (ht : maxTotalDegree D < t) : (degSeqPoly D).coeff t = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    ((degSeqPoly_natDegree_le_maxTotalDegree D).trans_lt ht)

private lemma coeff_one_sub_X_pow (b k : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ b).coeff k = (-1 : ℤ) ^ k * (b.choose k : ℤ) := by
  have hcomp : (1 - Polynomial.X : Polynomial ℤ) ^ b =
      ((1 + Polynomial.X : Polynomial ℤ) ^ b).comp (-Polynomial.X) := by
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      sub_eq_add_neg]
  rw [hcomp, coeff_comp_neg_X, Polynomial.coeff_one_add_X_pow]

/-- Explicit binomial sum formula for the `t`-th coefficient of `degSeqPoly D`. -/
theorem degSeqPoly_coeff_eq_sum [Fintype V] (D : Digraph V) (t : ℕ) :
    (degSeqPoly D).coeff t =
      ∑ v : V, ∑ i ∈ Finset.range (t + 1),
        ((D.outDegree v).choose i : ℤ) * ((D.inDegree v).choose (t - i) : ℤ) *
          (-1 : ℤ) ^ (t - i) := by
  rw [degSeqPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    ((1 + Polynomial.X : Polynomial ℤ) ^ D.outDegree v).coeff i *
      ((1 - Polynomial.X : Polynomial ℤ) ^ D.inDegree v).coeff j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_one_add_X_pow, coeff_one_sub_X_pow]; ring

/-- The target odd total degree `Δ_o(D)`: `maxTotalDegree D - 1` when `maxTotalDegree D` is
even, and `maxTotalDegree D` when it is odd. Note that when `maxTotalDegree D = 0`, truncated
natural subtraction returns `0` (not an odd number). -/
noncomputable def maxOddTotalDegree [Fintype V] (D : Digraph V) : ℕ :=
  if Even (maxTotalDegree D) then maxTotalDegree D - 1 else maxTotalDegree D

/-- Definitional unfolding of `maxOddTotalDegree`. -/
lemma maxOddTotalDegree_def [Fintype V] (D : Digraph V) :
    maxOddTotalDegree D =
      if Even (maxTotalDegree D) then maxTotalDegree D - 1 else maxTotalDegree D := rfl

/-- `maxOddTotalDegree D` is at most `maxTotalDegree D`. -/
theorem maxOddTotalDegree_le [Fintype V] (D : Digraph V) :
    maxOddTotalDegree D ≤ maxTotalDegree D := by
  rw [maxOddTotalDegree_def]; split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]

/-- Whenever `0 < maxTotalDegree D`, `maxOddTotalDegree D` is odd. -/
theorem odd_maxOddTotalDegree_of_pos [Fintype V] {D : Digraph V} (h : 0 < maxTotalDegree D) :
    Odd (maxOddTotalDegree D) := by
  rw [maxOddTotalDegree_def]
  split_ifs with heven
  · obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
  · exact Nat.not_even_iff_odd.mp heven

/-- When `maxTotalDegree D` is odd, `maxOddTotalDegree D = maxTotalDegree D`. -/
theorem maxOddTotalDegree_eq_maxTotalDegree_of_odd [Fintype V] {D : Digraph V}
    (h : Odd (maxTotalDegree D)) : maxOddTotalDegree D = maxTotalDegree D := by
  simp [maxOddTotalDegree_def, Nat.not_even_iff_odd.mpr h]

/-- When `maxTotalDegree D` is even, `maxOddTotalDegree D = maxTotalDegree D - 1`. -/
theorem maxOddTotalDegree_eq_sub_one_of_even [Fintype V] {D : Digraph V}
    (h : Even (maxTotalDegree D)) : maxOddTotalDegree D = maxTotalDegree D - 1 := by
  simp [maxOddTotalDegree_def, h]

/-- Digraph isomorphisms preserve `maxOddTotalDegree`. -/
theorem iso_maxOddTotalDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : maxOddTotalDegree E = maxOddTotalDegree D := by
  rw [maxOddTotalDegree_def, maxOddTotalDegree_def, iso_maxTotalDegree_eq φ]

/-- Arc reversal preserves `maxOddTotalDegree`. -/
@[simp] theorem maxOddTotalDegree_reverse [Fintype V] (D : Digraph V) :
    maxOddTotalDegree D.reverse = maxOddTotalDegree D := by
  rw [maxOddTotalDegree_def, maxOddTotalDegree_def, maxTotalDegree_reverse]

/-- The empty digraph `⊥` has `maxOddTotalDegree = 0`. -/
@[simp] theorem maxOddTotalDegree_bot [Fintype V] : maxOddTotalDegree (⊥ : Digraph V) = 0 := by
  rw [maxOddTotalDegree_def, maxTotalDegree_bot]; simp

end DegSeqPoly

/-! ### Section 2: Random Tournament `T_p`, Expectations, and Theorem `\ref{lem: polyn}` -/

section RandomTournament

/-- Finite-type instance for the subtype of tournaments on a finite vertex type. -/
noncomputable local instance instFintypeSubtypeIsTournament {V : Type*} [Finite V] :
    Fintype {T : Digraph V // T.IsTournament} := by
  have : Finite (Digraph V) := Finite.of_injective Digraph.Adj Digraph.adj_injective
  exact Fintype.ofFinite _

private abbrev UpperPair (n : ℕ) : Type := {q : Fin n × Fin n // q.1 < q.2}

private def tournamentOfUpper {n : ℕ} (c : UpperPair n → Bool) : Digraph (Fin n) where
  Adj i j :=
    if h : i < j then c ⟨(i, j), h⟩ = true
    else if h' : j < i then c ⟨(j, i), h'⟩ = false
    else False

private lemma tournamentOfUpper_adj_of_lt {n : ℕ} (c : UpperPair n → Bool) {i j : Fin n}
    (h : i < j) : (tournamentOfUpper c).Adj i j ↔ c ⟨(i, j), h⟩ = true := by
  change (if h : i < j then c ⟨(i, j), h⟩ = true else _) ↔ _; simp [h]

private lemma tournamentOfUpper_adj_of_gt {n : ℕ} (c : UpperPair n → Bool) {i j : Fin n}
    (h : j < i) : (tournamentOfUpper c).Adj i j ↔ c ⟨(j, i), h⟩ = false := by
  have hnot : ¬ i < j := not_lt_of_gt h
  change (if h : i < j then c ⟨(i, j), h⟩ = true
    else if h' : j < i then c ⟨(j, i), h'⟩ = false else False) ↔ _
  simp [hnot, h]

private lemma tournamentOfUpper_not_adj_self {n : ℕ} (c : UpperPair n → Bool) (i : Fin n) :
    ¬ (tournamentOfUpper c).Adj i i := by
  change ¬ (if h : i < i then _ else if h' : i < i then _ else False); simp

private lemma isTournament_tournamentOfUpper {n : ℕ} (c : UpperPair n → Bool) :
    (tournamentOfUpper c).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i ↦ tournamentOfUpper_not_adj_self c i, fun i j hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [tournamentOfUpper_adj_of_lt c hij, tournamentOfUpper_adj_of_gt c hij]
    cases c ⟨(i, j), hij⟩ <;> simp
  · rw [tournamentOfUpper_adj_of_gt c hji, tournamentOfUpper_adj_of_lt c hji]
    cases c ⟨(j, i), hji⟩ <;> simp

private noncomputable def tournamentEquivUpperBool (n : ℕ) :
    {T : Digraph (Fin n) // T.IsTournament} ≃ (UpperPair n → Bool) := by
  classical
  refine
    { toFun := fun T q ↦ decide (T.1.Adj q.1.1 q.1.2)
      invFun := fun c ↦ ⟨tournamentOfUpper c, isTournament_tournamentOfUpper c⟩
      left_inv := fun T ↦ Subtype.ext <| by
        ext i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [tournamentOfUpper_adj_of_lt _ hij]; simp
        · dsimp only; change (tournamentOfUpper _).Adj i i ↔ T.1.Adj i i
          exact iff_of_false (tournamentOfUpper_not_adj_self _ i) (T.2.isLoopless.not_adj_self i)
        · rw [tournamentOfUpper_adj_of_gt _ hji]; simp [T.2.adj_iff_not_adj hji.ne.symm]
      right_inv := fun c ↦ by ext q; simp [tournamentOfUpper_adj_of_lt c q.2] }

private def upperPairSuccEquiv (m : ℕ) : UpperPair (m + 1) ≃ Fin m ⊕ UpperPair m where
  toFun q :=
    if h0 : q.1.1 = 0 then
      .inl (q.1.2.pred (ne_of_gt (h0 ▸ q.2)))
    else
      .inr ⟨(q.1.1.pred h0, q.1.2.pred (ne_of_gt (lt_trans (Fin.pos_of_ne_zero h0) q.2))),
        by simpa using q.2⟩
  invFun
    | .inl j => ⟨(0, j.succ), Fin.succ_pos j⟩
    | .inr q => ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_lt_succ_iff.mpr q.2⟩
  left_inv q := by
    by_cases h0 : q.1.1 = 0 <;>
      exact Subtype.ext (Prod.ext (by simp [h0, Fin.succ_pred]) (by simp [h0, Fin.succ_pred]))
  right_inv s := by
    rcases s with j | q
    · simp
    · simp [Fin.succ_ne_zero]

private lemma card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fintype.card_congr (upperPairSuccEquiv n), Fintype.card_sum, Fintype.card_fin, ih,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- The probability weight `w_p(T)` of the random tournament `T_p` on `Fin (m + 1)` with
distinguished vertex `v* = 0`: pairs not involving `0` have weight `1 / 2`, while pairs `{0, j}`
have weight `1 / 2 + p` for `0 → j` and `1 / 2 - p` for `j → 0`. Non-tournaments receive `0`. -/
noncomputable def randomTournamentWeight (p : ℝ) {m : ℕ} (T : Digraph (Fin (m + 1))) : ℝ :=
  Set.indicator {T : Digraph (Fin (m + 1)) | T.IsTournament}
    (fun T ↦ (1 / 2 : ℝ) ^ (m.choose 2) *
      (1 / 2 + p) ^ T.outDegree 0 * (1 / 2 - p) ^ T.inDegree 0) T

/-- Definitional unfolding of `Digraph.randomTournamentWeight`. -/
lemma randomTournamentWeight_def (p : ℝ) {m : ℕ} (T : Digraph (Fin (m + 1))) :
    randomTournamentWeight p T =
      Set.indicator {T : Digraph (Fin (m + 1)) | T.IsTournament}
        (fun T ↦ (1 / 2 : ℝ) ^ (m.choose 2) *
          (1 / 2 + p) ^ T.outDegree 0 * (1 / 2 - p) ^ T.inDegree 0) T := rfl

/-- On any tournament `T` on `Fin (m + 1)`, `randomTournamentWeight p T` evaluates to
`(1 / 2) ^ (m.choose 2) * (1 / 2 + p) ^ T.outDegree 0 * (1 / 2 - p) ^ T.inDegree 0`. -/
@[simp] theorem randomTournamentWeight_of_isTournament (p : ℝ) {m : ℕ}
    {T : Digraph (Fin (m + 1))} (hT : T.IsTournament) :
    randomTournamentWeight p T =
      (1 / 2 : ℝ) ^ (m.choose 2) *
        (1 / 2 + p) ^ T.outDegree 0 * (1 / 2 - p) ^ T.inDegree 0 :=
  Set.indicator_of_mem hT _

/-- On any non-tournament `T`, `randomTournamentWeight p T` is `0`. -/
@[simp] theorem randomTournamentWeight_of_not_isTournament (p : ℝ) {m : ℕ}
    {T : Digraph (Fin (m + 1))} (hT : ¬ T.IsTournament) :
    randomTournamentWeight p T = 0 :=
  Set.indicator_of_notMem hT _

private lemma card_filter_succ_eq {m : ℕ} (Q : Fin (m + 1) → Prop) [DecidablePred Q]
    (h0 : ¬ Q 0) : #{j : Fin m | Q j.succ} = #{x : Fin (m + 1) | Q x} :=
  Finset.card_bij (fun j _ ↦ j.succ)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    (fun x hx ↦
      let hx' := (Finset.mem_filter.mp hx).2
      ⟨x.pred fun heq ↦ h0 (heq ▸ hx'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.succ_pred] using hx'⟩,
        Fin.succ_pred _ _⟩)

private lemma card_filter_adj_zero_succ {m : ℕ} {D' : Digraph (Fin (m + 1))}
    (hloop : D'.IsLoopless) [DecidableRel D'.Adj] :
    #{j : Fin m | D'.Adj 0 j.succ} = D'.outDegree 0 := by
  rw [outDegree_eq_card_filter]
  exact card_filter_succ_eq (D'.Adj 0) (hloop.not_adj_self 0)

private lemma card_filter_adj_succ_zero {m : ℕ} {D' : Digraph (Fin (m + 1))}
    (hloop : D'.IsLoopless) [DecidableRel D'.Adj] :
    #{j : Fin m | D'.Adj j.succ 0} = D'.inDegree 0 := by
  rw [inDegree_eq_card_filter]
  exact card_filter_succ_eq (fun x ↦ D'.Adj x 0) (hloop.not_adj_self 0)

private noncomputable def upperEdgeWeight (p : ℝ) {m : ℕ} (q : UpperPair (m + 1))
    (b : Bool) : ℝ :=
  if q.1.1 = 0 then (if b then (1 / 2 + p) else (1 / 2 - p)) else (1 / 2 : ℝ)

private lemma randomTournamentWeight_eq_prod_upper_aux (p : ℝ) {m : ℕ}
    {T : Digraph (Fin (m + 1))} (hT : T.IsTournament) [DecidableRel T.Adj] :
    randomTournamentWeight p T =
      ∏ q : UpperPair (m + 1), upperEdgeWeight p q (decide (T.Adj q.1.1 q.1.2)) := by
  rw [randomTournamentWeight_of_isTournament p hT, ← (upperPairSuccEquiv m).symm.prod_comp,
    Fintype.prod_sum_type]
  have hright :
      (∏ q : UpperPair m,
        upperEdgeWeight p ((upperPairSuccEquiv m).symm (.inr q))
          (decide (T.Adj ((upperPairSuccEquiv m).symm (.inr q)).1.1
            ((upperPairSuccEquiv m).symm (.inr q)).1.2))) =
        (1 / 2 : ℝ) ^ (m.choose 2) := by
    have hconst : ∀ q : UpperPair m,
        upperEdgeWeight p ((upperPairSuccEquiv m).symm (.inr q))
          (decide (T.Adj ((upperPairSuccEquiv m).symm (.inr q)).1.1
            ((upperPairSuccEquiv m).symm (.inr q)).1.2)) = (1 / 2 : ℝ) := fun q ↦ by
      simp [upperEdgeWeight, upperPairSuccEquiv, Fin.succ_ne_zero]
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, card_upperPair]
  have hleft :
      (∏ j : Fin m,
        upperEdgeWeight p ((upperPairSuccEquiv m).symm (.inl j))
          (decide (T.Adj ((upperPairSuccEquiv m).symm (.inl j)).1.1
            ((upperPairSuccEquiv m).symm (.inl j)).1.2))) =
        (1 / 2 + p) ^ T.outDegree 0 * (1 / 2 - p) ^ T.inDegree 0 := by
    have hterm : ∀ j : Fin m,
        upperEdgeWeight p ((upperPairSuccEquiv m).symm (.inl j))
          (decide (T.Adj ((upperPairSuccEquiv m).symm (.inl j)).1.1
            ((upperPairSuccEquiv m).symm (.inl j)).1.2)) =
          if T.Adj 0 j.succ then (1 / 2 + p) else (1 / 2 - p) := fun j ↦ by
      by_cases h : T.Adj 0 j.succ <;> simp [upperEdgeWeight, upperPairSuccEquiv, h]
    have hflip : Finset.univ.filter (fun j : Fin m ↦ ¬ T.Adj 0 j.succ) =
        Finset.univ.filter (fun j : Fin m ↦ T.Adj j.succ 0) := by
      ext j; simp [hT.adj_iff_not_adj (Fin.succ_ne_zero j)]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const, hflip,
      card_filter_adj_zero_succ hT.isLoopless, card_filter_adj_succ_zero hT.isLoopless]
  rw [hleft, hright]; ring

/-- Product decomposition of `randomTournamentWeight` over all ordered vertex pairs `i < j`:
`(1 / 2 + p)` if `0 → j`, `(1 / 2 - p)` if `j → 0`, and `(1 / 2)` for pairs not involving `0`. -/
theorem randomTournamentWeight_eq_prod_upper (p : ℝ) {m : ℕ} {T : Digraph (Fin (m + 1))}
    (hT : T.IsTournament) [DecidableRel T.Adj] :
    randomTournamentWeight p T =
      ∏ q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2},
        if q.1.1 = 0 then (if T.Adj 0 q.1.2 then (1 / 2 + p) else (1 / 2 - p))
        else (1 / 2 : ℝ) := by
  rw [randomTournamentWeight_eq_prod_upper_aux p hT]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  by_cases h0 : q.1.1 = 0 <;> simp [upperEdgeWeight, h0]

/-- When `p ∈ [-1/2, 1/2]`, `randomTournamentWeight p T` is nonnegative for every digraph `T`. -/
theorem randomTournamentWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {m : ℕ} (T : Digraph (Fin (m + 1))) :
    0 ≤ randomTournamentWeight p T := by
  classical
  rw [randomTournamentWeight_def, Set.indicator_apply]
  split_ifs
  · rcases hp with ⟨hp1, hp2⟩
    have hadd : 0 ≤ 1 / 2 + p := by linarith
    have hsub : 0 ≤ 1 / 2 - p := by linarith
    positivity
  · exact le_rfl

/-- The random tournament weights sum to `1` over all tournaments on `Fin (m + 1)`. -/
theorem sum_randomTournamentWeight_eq_one (p : ℝ) (m : ℕ) :
    ∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
      randomTournamentWeight p T.1 = 1 := by
  classical
  rw [← (tournamentEquivUpperBool (m + 1)).symm.sum_comp]
  have hprod : ∀ c : UpperPair (m + 1) → Bool,
      randomTournamentWeight p ((tournamentEquivUpperBool (m + 1)).symm c).1 =
        ∏ q : UpperPair (m + 1), upperEdgeWeight p q (c q) := fun c ↦ by
    have hT := ((tournamentEquivUpperBool (m + 1)).symm c).2
    rw [randomTournamentWeight_eq_prod_upper_aux p hT]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hc : decide (((tournamentEquivUpperBool (m + 1)).symm c).1.Adj q.1.1 q.1.2) = c q := by
      change (tournamentEquivUpperBool (m + 1) ((tournamentEquivUpperBool (m + 1)).symm c)) q = c q
      rw [Equiv.apply_symm_apply]
    rw [hc]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun q b ↦ upperEdgeWeight p q b)]
  refine Finset.prod_eq_one fun q _ ↦ ?_
  rw [Fintype.sum_bool]
  by_cases h0 : q.1.1 = 0
  · simp [upperEdgeWeight, h0]; ring
  · simp [upperEdgeWeight, h0]; norm_num

private noncomputable def edgeFactor (p : ℝ) {m : ℕ} (D' : Digraph (Fin (m + 1)))
    (q : UpperPair (m + 1)) (b : Bool) : ℝ := by
  classical
  exact if (if b then D'.Adj q.1.2 q.1.1 else D'.Adj q.1.1 q.1.2) then 0
    else upperEdgeWeight p q b

private lemma prod_edgeFactor_eq (p : ℝ) {m : ℕ} {D' : Digraph (Fin (m + 1))} (hD' : D'.IsOriented)
    (c : UpperPair (m + 1) → Bool) :
    Set.indicator {c : UpperPair (m + 1) → Bool |
        D' ≤ ((tournamentEquivUpperBool (m + 1)).symm c).1}
      (fun c ↦ randomTournamentWeight p ((tournamentEquivUpperBool (m + 1)).symm c).1) c =
      ∏ q : UpperPair (m + 1), edgeFactor p D' q (c q) := by
  classical
  let T := (tournamentEquivUpperBool (m + 1)).symm c
  have hTc : ∀ q : UpperPair (m + 1), T.1.Adj q.1.1 q.1.2 ↔ c q = true := fun q ↦ by
    change (tournamentOfUpper c).Adj q.1.1 q.1.2 ↔ c q = true
    exact tournamentOfUpper_adj_of_lt c q.2
  rw [Set.indicator_apply]
  split_ifs with hle
  · change D' ≤ T.1 at hle
    rw [randomTournamentWeight_eq_prod_upper_aux p T.2]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hc : decide (T.1.Adj q.1.1 q.1.2) = c q := by
      cases hcq : c q
      · exact decide_eq_false fun h ↦ by have h' := (hTc q).mp h; simp [hcq] at h'
      · exact decide_eq_true ((hTc q).mpr hcq)
    rw [hc, edgeFactor]
    cases hcq : c q
    · have hadj : T.1.Adj q.1.2 q.1.1 :=
        (T.2.adj_iff_not_adj q.2.ne.symm).mpr (by rw [hTc q, hcq]; simp)
      have hnot : ¬ D'.Adj q.1.1 q.1.2 := fun h ↦ T.2.isOriented (hle h) hadj
      simp [hnot]
    · have hadj : T.1.Adj q.1.1 q.1.2 := (hTc q).mpr hcq
      have hnot : ¬ D'.Adj q.1.2 q.1.1 := fun h ↦ T.2.isOriented hadj (hle h)
      simp [hnot]
  · change ¬ (∀ x y, D'.Adj x y → T.1.Adj x y) at hle
    push Not at hle
    obtain ⟨x, y, hDxy, hTxy⟩ := hle
    have hne : x ≠ y := hD'.isLoopless.ne_of_adj hDxy
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · let q : UpperPair (m + 1) := ⟨(x, y), hxy⟩
      have hcf : c q = false := by
        cases hcq : c q
        · rfl
        · exact absurd ((hTc q).mpr hcq) hTxy
      refine (Finset.prod_eq_zero (Finset.mem_univ q) ?_).symm
      simp [edgeFactor, hcf, q, hDxy]
    · let q : UpperPair (m + 1) := ⟨(y, x), hyx⟩
      have hct : c q = true := by
        cases hcq : c q
        · have hadj : T.1.Adj x y := (T.2.adj_iff_not_adj hne).mpr fun h ↦ by
            have h' := (hTc q).mp h; rw [hcq] at h'; cases h'
          exact absurd hadj hTxy
        · rfl
      refine (Finset.prod_eq_zero (Finset.mem_univ q) ?_).symm
      simp [edgeFactor, hct, q, hDxy]

private noncomputable def adjFinSuccEquiv {m : ℕ} {D' : Digraph (Fin (m + 1))}
    (hD' : D'.IsOriented) :
    {p : Fin (m + 1) × Fin (m + 1) // D'.Adj p.1 p.2} ≃
      {j : Fin m // D'.Adj 0 j.succ} ⊕ {j : Fin m // D'.Adj j.succ 0} ⊕
        {q : UpperPair m // D'.Adj q.1.1.succ q.1.2.succ ∨ D'.Adj q.1.2.succ q.1.1.succ} := by
  classical
  refine
    { toFun := fun p ↦
        if hx : p.1.1 = 0 then
          .inl ⟨p.1.2.pred (hD'.isLoopless.ne_of_adj (hx ▸ p.2)).symm,
            by simpa [Fin.succ_pred, hx] using p.2⟩
        else if hy : p.1.2 = 0 then
          .inr (.inl ⟨p.1.1.pred hx, by simpa [Fin.succ_pred, hy] using p.2⟩)
        else
          let a := p.1.1.pred hx
          let b := p.1.2.pred hy
          if hab : a < b then
            .inr (.inr ⟨⟨(a, b), hab⟩, .inl (by simpa [a, b, Fin.succ_pred] using p.2)⟩)
          else
            .inr (.inr ⟨⟨(b, a), lt_of_le_of_ne (not_lt.mp hab) fun heq ↦
              hD'.isLoopless.not_adj_self p.1.1 (by
                have hpeq : p.1.1 = p.1.2 := by
                  rw [← Fin.succ_pred p.1.1 hx, ← Fin.succ_pred p.1.2 hy]
                  exact congrArg Fin.succ heq.symm
                exact hpeq ▸ p.2)⟩,
              .inr (by simpa [a, b, Fin.succ_pred] using p.2)⟩)
      invFun := fun
        | .inl ⟨j, hj⟩ => ⟨(0, j.succ), hj⟩
        | .inr (.inl ⟨a, ha⟩) => ⟨(a.succ, 0), ha⟩
        | .inr (.inr ⟨q, hq⟩) =>
          if h : D'.Adj q.1.1.succ q.1.2.succ then ⟨(q.1.1.succ, q.1.2.succ), h⟩
          else ⟨(q.1.2.succ, q.1.1.succ), hq.resolve_left h⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        by_cases hx : x = 0
        · subst hx; simp [Fin.succ_pred]
        · by_cases hy : y = 0
          · subst hy; simp [hx, Fin.succ_pred]
          · simp only [hx, ↓reduceDIte, hy]
            split_ifs with hab
            · simp [Fin.succ_pred, h]
            · have hnot : ¬ D'.Adj y x := hD'.not_adj_symm h
              simp [Fin.succ_pred, hnot]
      right_inv := fun s ↦ by
        rcases s with ⟨j, hj⟩ | ⟨a, ha⟩ | ⟨⟨⟨a, b⟩, hab⟩, h1 | h2⟩
        · simp
        · simp [Fin.succ_ne_zero]
        · simp [h1, Fin.succ_ne_zero, hab]
        · simp [hD'.not_adj_symm h2, Fin.succ_ne_zero, not_lt_of_gt hab] }

private lemma arcCount_eq_out_add_in_add_upper {m : ℕ} {D' : Digraph (Fin (m + 1))}
    (hD' : D'.IsOriented) [DecidableRel D'.Adj] :
    D'.arcCount =
      D'.outDegree 0 + D'.inDegree 0 +
        #{q : UpperPair m | D'.Adj q.1.1.succ q.1.2.succ ∨ D'.Adj q.1.2.succ q.1.1.succ} := by
  classical
  have h1 : D'.arcCount = Fintype.card {p : Fin (m + 1) × Fin (m + 1) // D'.Adj p.1 p.2} := by
    rw [arcCount_eq_card_filter, Fintype.card_subtype]
  have h2 : D'.outDegree 0 = Fintype.card {j : Fin m // D'.Adj 0 j.succ} := by
    rw [← card_filter_adj_zero_succ hD'.isLoopless, Fintype.card_subtype]
  have h3 : D'.inDegree 0 = Fintype.card {j : Fin m // D'.Adj j.succ 0} := by
    rw [← card_filter_adj_succ_zero hD'.isLoopless, Fintype.card_subtype]
  rw [h1, Fintype.card_congr (adjFinSuccEquiv hD'), Fintype.card_sum, Fintype.card_sum, ← h2,
    ← h3, Fintype.card_subtype, add_assoc]

private lemma sum_randomTournamentWeight_of_le (p : ℝ) {m : ℕ}
    {D' : Digraph (Fin (m + 1))} (hD' : D'.IsOriented) :
    ∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
      Set.indicator {T : {T : Digraph (Fin (m + 1)) // T.IsTournament} | D' ≤ T.1}
        (fun T ↦ randomTournamentWeight p T.1) T =
      (2 : ℝ) ^ (-(D'.arcCount : ℤ)) *
        (1 + 2 * p) ^ D'.outDegree 0 * (1 - 2 * p) ^ D'.inDegree 0 := by
  classical
  rw [← (tournamentEquivUpperBool (m + 1)).symm.sum_comp]
  have hind : ∀ c : UpperPair (m + 1) → Bool,
      Set.indicator {T : {T : Digraph (Fin (m + 1)) // T.IsTournament} | D' ≤ T.1}
        (fun T ↦ randomTournamentWeight p T.1) ((tournamentEquivUpperBool (m + 1)).symm c) =
        Set.indicator {c : UpperPair (m + 1) → Bool |
          D' ≤ ((tournamentEquivUpperBool (m + 1)).symm c).1}
          (fun c ↦ randomTournamentWeight p ((tournamentEquivUpperBool (m + 1)).symm c).1) c :=
    fun _ ↦ rfl
  simp_rw [hind, prod_edgeFactor_eq p hD']
  rw [← Fintype.prod_sum (fun q b ↦ edgeFactor p D' q b)]
  rw [← (upperPairSuccEquiv m).symm.prod_comp, Fintype.prod_sum_type]
  have hleft :
      (∏ j : Fin m, ∑ b : Bool,
        edgeFactor p D' ((upperPairSuccEquiv m).symm (.inl j)) b) =
        (1 / 2 : ℝ) ^ (D'.outDegree 0 + D'.inDegree 0) *
          (1 + 2 * p) ^ D'.outDegree 0 * (1 - 2 * p) ^ D'.inDegree 0 := by
    have hsum : ∀ j : Fin m,
        (∑ b : Bool, edgeFactor p D' ((upperPairSuccEquiv m).symm (.inl j)) b) =
          (if D'.Adj 0 j.succ then (1 / 2 : ℝ) * (1 + 2 * p) else 1) *
            (if D'.Adj j.succ 0 then (1 / 2 : ℝ) * (1 - 2 * p) else 1) := fun j ↦ by
      rw [Fintype.sum_bool]
      simp only [edgeFactor, upperEdgeWeight, upperPairSuccEquiv]
      by_cases h1 : D'.Adj 0 j.succ
      · simp [h1, hD'.not_adj_symm h1]; ring
      · by_cases h2 : D'.Adj j.succ 0
        · simp [h1, h2]; ring
        · simp [h1, h2]; ring
    simp_rw [hsum, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, card_filter_adj_zero_succ hD'.isLoopless,
      card_filter_adj_succ_zero hD'.isLoopless, mul_pow, pow_add]
    ring
  have hright :
      (∏ q : UpperPair m, ∑ b : Bool,
        edgeFactor p D' ((upperPairSuccEquiv m).symm (.inr q)) b) =
        (1 / 2 : ℝ) ^
          #{q : UpperPair m | D'.Adj q.1.1.succ q.1.2.succ ∨ D'.Adj q.1.2.succ q.1.1.succ} := by
    have hsum : ∀ q : UpperPair m,
        (∑ b : Bool, edgeFactor p D' ((upperPairSuccEquiv m).symm (.inr q)) b) =
          if D'.Adj q.1.1.succ q.1.2.succ ∨ D'.Adj q.1.2.succ q.1.1.succ then (1 / 2 : ℝ)
          else 1 := fun q ↦ by
      rw [Fintype.sum_bool]
      simp only [edgeFactor, upperEdgeWeight, upperPairSuccEquiv, ↓reduceIte]
      by_cases h1 : D'.Adj q.1.1.succ q.1.2.succ
      · simp [h1, hD'.not_adj_symm h1]
      · by_cases h2 : D'.Adj q.1.2.succ q.1.1.succ
        · simp [h1, h2]
        · simp [h1, h2]; norm_num
    simp_rw [hsum, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hleft, hright]
  have hpow : (1 / 2 : ℝ) ^ (D'.outDegree 0 + D'.inDegree 0) *
      (1 / 2 : ℝ) ^
        #{q : UpperPair m | D'.Adj q.1.1.succ q.1.2.succ ∨ D'.Adj q.1.2.succ q.1.1.succ} =
      (2 : ℝ) ^ (-(D'.arcCount : ℤ)) := by
    rw [← pow_add, ← arcCount_eq_out_add_in_add_upper hD', zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [← hpow]; ring

private lemma card_pinnedBij {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}
    (hcard : Fintype.card U = m + 1) (u : U) :
    Fintype.card {σ : U ≃ Fin (m + 1) // σ u = 0} = m.factorial := by
  let e₀ : U ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hcard
  let e : U ≃ Fin (m + 1) := e₀.trans (Equiv.swap (e₀ u) 0)
  have he : e u = 0 := by simp [e]
  let φ₁ : {σ : U ≃ Fin (m + 1) // σ u = 0} ≃ {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0} :=
    { toFun := fun σ ↦ ⟨e.symm.trans σ.1, by
        change σ.1 (e.symm 0) = 0
        have h0 : e.symm 0 = u := e.symm_apply_eq.mpr he.symm
        rw [h0, σ.2]⟩
      invFun := fun π ↦ ⟨e.trans π.1, by simp [he, π.2]⟩
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun π ↦ by ext x; simp }
  let φ₂ : {π : Equiv.Perm (Fin (m + 1)) // π 0 = 0} ≃ Equiv.Perm (Fin m) :=
    { toFun := fun π ↦ (Equiv.Perm.decomposeFin π.1).2
      invFun := fun τ ↦ ⟨Equiv.Perm.decomposeFin.symm (0, τ),
        Equiv.Perm.decomposeFin_symm_apply_zero 0 τ⟩
      left_inv := fun π ↦ by
        apply Subtype.ext
        have h1 : (Equiv.Perm.decomposeFin π.1).1 = 0 := by
          have h := Equiv.Perm.decomposeFin_symm_apply_zero
            (Equiv.Perm.decomposeFin π.1).1 (Equiv.Perm.decomposeFin π.1).2
          rw [Equiv.symm_apply_apply] at h
          exact h.symm.trans π.2
        have hdecomp : Equiv.Perm.decomposeFin π.1 = (0, (Equiv.Perm.decomposeFin π.1).2) :=
          Prod.ext h1 rfl
        change Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin π.1).2) = π.1
        rw [← hdecomp, Equiv.Perm.decomposeFin.symm_apply_apply]
      right_inv := fun τ ↦ by simp }
  rw [Fintype.card_congr (φ₁.trans φ₂), Fintype.card_perm, Fintype.card_fin]

private lemma pinnedIsmCount_eq_sum_le {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}
    (hcard : Fintype.card U = m + 1) (D : Digraph U) (T : Digraph (Fin (m + 1))) (u : U) :
    D.pinnedIsmCount T u 0 =
      ∑ σ : {σ : U ≃ Fin (m + 1) // σ u = 0},
        Set.indicator {σ : {σ : U ≃ Fin (m + 1) // σ u = 0} | D.mapEquiv σ.1 ≤ T}
          (fun _ ↦ (1 : ℕ)) σ := by
  classical
  rw [pinnedIsmCount_def]
  have hbij : {f : D.Copy T // f u = 0} ≃
      {σ : {σ : U ≃ Fin (m + 1) // σ u = 0} // D.mapEquiv σ.1 ≤ T} :=
    { toFun := fun ⟨f, hf⟩ ↦
        let σ : U ≃ Fin (m + 1) := Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simpa using hcard⟩)
        ⟨⟨σ, hf⟩, fun a b hab ↦ by
          rw [mapEquiv_adj] at hab
          have ha : f (σ.symm a) = a := σ.apply_symm_apply a
          have hb : f (σ.symm b) = b := σ.apply_symm_apply b
          simpa [ha, hb] using f.map_adj hab⟩
      invFun := fun ⟨σ, hle⟩ ↦
        ⟨{ toHom := ⟨σ.1, fun {x y} hxy ↦ hle (by rw [mapEquiv_adj]; simpa using hxy)⟩
           injective' := σ.1.injective }, σ.2⟩
      left_inv := fun ⟨f, _⟩ ↦ by ext x; rfl
      right_inv := fun ⟨⟨σ, _⟩, _⟩ ↦ by ext x; rfl }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : D.mapEquiv σ.1 ≤ T <;> simp [h]

private lemma sigma_pinned_ext {U W : Type*} {D : Digraph U} {T : Digraph W} {v : W}
    {u₁ u₂ : U} {f₁ f₂ : D.Copy T} {h₁ : f₁ u₁ = v} {h₂ : f₂ u₂ = v}
    (hu : u₁ = u₂) (hf : f₁ = f₂) :
    (⟨u₁, f₁, h₁⟩ : Σ u : U, {f : D.Copy T // f u = v}) = ⟨u₂, f₂, h₂⟩ := by
  subst hu; subst hf; rfl

/-- Partitioning labeled copies of `D` in `T` by which vertex of `D` maps to a fixed target
vertex `v` when `Fintype.card U = Fintype.card W`. -/
theorem sum_pinnedIsmCount_left {U W : Type*} [Fintype U] [Fintype W]
    (hcard : Fintype.card U = Fintype.card W) (D : Digraph U) (T : Digraph W) (v : W) :
    ∑ u : U, D.pinnedIsmCount T u v = D.ismCount T := by
  simp_rw [pinnedIsmCount_def, ismCount_def]
  have heq : (Σ u : U, {f : D.Copy T // f u = v}) ≃ D.Copy T :=
    { toFun := fun p ↦ p.2.1
      invFun := fun f ↦
        let e := Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩)
        ⟨e.symm v, f, e.apply_symm_apply v⟩
      left_inv := fun ⟨u, f, hu⟩ ↦ by
        let e := Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩)
        have hu' : e.symm v = u := f.injective (by
          change e (e.symm v) = f u; rw [e.apply_symm_apply, hu])
        exact sigma_pinned_ext hu' rfl
      right_inv := fun _ ↦ rfl }
  have : Finite (D.Copy T) := finite_copy D T
  rw [← Nat.card_sigma, Nat.card_congr heq]

/-- Pinned copy expectation: for any finite oriented digraph `D` on `m + 1` vertices, any
vertex `u`, and any real `p` (forming the random tournament expectation when `p ∈ [-1/2, 1/2]`),
the `randomTournamentWeight p`-weighted sum of `D.pinnedIsmCount T u 0` equals
`m! * 2 ^ (-D.arcCount) * (1 + 2 * p) ^ D.outDegree u * (1 - 2 * p) ^ D.inDegree u`. -/
theorem expected_pinnedIsmCount_randomTournament {U : Type*} [Fintype U] {D : Digraph U}
    (hD : D.IsOriented) {m : ℕ} (hcard : Fintype.card U = m + 1) (p : ℝ) (u : U) :
    ∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
        randomTournamentWeight p T.1 * (D.pinnedIsmCount T.1 u 0 : ℝ) =
      (m.factorial : ℝ) * (2 : ℝ) ^ (-(D.arcCount : ℤ)) *
        (1 + 2 * p) ^ D.outDegree u * (1 - 2 * p) ^ D.inDegree u := by
  classical
  have hcast : ∀ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
      randomTournamentWeight p T.1 * (D.pinnedIsmCount T.1 u 0 : ℝ) =
        ∑ σ : {σ : U ≃ Fin (m + 1) // σ u = 0},
          Set.indicator {T : {T : Digraph (Fin (m + 1)) // T.IsTournament} |
              D.mapEquiv σ.1 ≤ T.1}
            (fun T ↦ randomTournamentWeight p T.1) T := fun T ↦ by
    rw [pinnedIsmCount_eq_sum_le hcard D T.1 u, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : D.mapEquiv σ.1 ≤ T.1 <;> simp [h]
  simp_rw [hcast]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : {σ : U ≃ Fin (m + 1) // σ u = 0},
      (∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
        Set.indicator {T : {T : Digraph (Fin (m + 1)) // T.IsTournament} |
            D.mapEquiv σ.1 ≤ T.1}
          (fun T ↦ randomTournamentWeight p T.1) T) =
      (2 : ℝ) ^ (-(D.arcCount : ℤ)) *
        (1 + 2 * p) ^ D.outDegree u * (1 - 2 * p) ^ D.inDegree u := fun σ ↦ by
    let φ : D.Iso (D.mapEquiv σ.1) := D.isoMapEquiv σ.1
    have hD' : (D.mapEquiv σ.1).IsOriented := φ.isOriented_iff.mp hD
    rw [sum_randomTournamentWeight_of_le p hD', φ.arcCount_eq, ← φ.outDegree_eq u,
      ← φ.inDegree_eq u, show φ u = 0 from σ.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_pinnedBij hcard u, nsmul_eq_mul]
  ring

/-- Total labeled-copy expectation: for any finite oriented digraph `D` on `m + 1` vertices and
any real `p` (forming the random tournament expectation when `p ∈ [-1/2, 1/2]`),
the `randomTournamentWeight p`-weighted sum of `D.ismCount T` equals
`m! * 2 ^ (-D.arcCount) * ∑ u, (1 + 2 * p) ^ D.outDegree u * (1 - 2 * p) ^ D.inDegree u`. -/
theorem expected_ismCount_randomTournament {U : Type*} [Fintype U] {D : Digraph U}
    (hD : D.IsOriented) {m : ℕ} (hcard : Fintype.card U = m + 1) (p : ℝ) :
    ∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
        randomTournamentWeight p T.1 * (D.ismCount T.1 : ℝ) =
      (m.factorial : ℝ) * (2 : ℝ) ^ (-(D.arcCount : ℤ)) *
        ∑ u : U, (1 + 2 * p) ^ D.outDegree u * (1 - 2 * p) ^ D.inDegree u := by
  have hpin : ∀ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
      randomTournamentWeight p T.1 * (D.ismCount T.1 : ℝ) =
        ∑ u : U, randomTournamentWeight p T.1 * (D.pinnedIsmCount T.1 u 0 : ℝ) := fun T ↦ by
    rw [← sum_pinnedIsmCount_left (by simpa using hcard) D T.1 0, Nat.cast_sum, Finset.mul_sum]
  simp_rw [hpin]
  rw [Finset.sum_comm]
  simp_rw [expected_pinnedIsmCount_randomTournament hD hcard p, mul_assoc, ← Finset.mul_sum]

/-- Polynomial evaluation form of `expected_ismCount_randomTournament`, expressing the weighted
copy sum in terms of `Polynomial.aeval (2 * p) (degSeqPoly D)`. -/
theorem expected_ismCount_randomTournament_aeval {U : Type*} [Fintype U] {D : Digraph U}
    (hD : D.IsOriented) {m : ℕ} (hcard : Fintype.card U = m + 1) (p : ℝ) :
    ∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
        randomTournamentWeight p T.1 * (D.ismCount T.1 : ℝ) =
      (m.factorial : ℝ) * (2 : ℝ) ^ (-(D.arcCount : ℤ)) *
        Polynomial.aeval (2 * p) (degSeqPoly D) := by
  rw [expected_ismCount_randomTournament hD hcard p, degSeqPoly_aeval]

/-- Evaluation symmetry on `ℝ`: for any finite converse-invariant digraph `D` and any real `p`,
`∑ u, (1 + 2p)^{d^+(u)} (1 - 2p)^{d^-(u)} = ∑ u, (1 + 2p)^{d^-(u)} (1 - 2p)^{d^+(u)}`. -/
theorem isConverseInvariant_sum_one_add_two_mul_pow_eq {U : Type*} [Fintype U] {D : Digraph U}
    (hD : D.IsConverseInvariant) (p : ℝ) :
    ∑ u : U, (1 + 2 * p) ^ D.outDegree u * (1 - 2 * p) ^ D.inDegree u =
      ∑ u : U, (1 + 2 * p) ^ D.inDegree u * (1 - 2 * p) ^ D.outDegree u := by
  rcases isEmpty_or_nonempty U with hE | hNE
  · simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card U = m + 1 :=
      ⟨Fintype.card U - 1, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
    have h1 := expected_ismCount_randomTournament hD.isOriented hm p
    have h2 := expected_ismCount_randomTournament hD.reverse.isOriented hm p
    have hsum_eq :
        ∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
          randomTournamentWeight p T.1 * (D.ismCount T.1 : ℝ) =
        ∑ T : {T : Digraph (Fin (m + 1)) // T.IsTournament},
          randomTournamentWeight p T.1 * (D.reverse.ismCount T.1 : ℝ) :=
      Finset.sum_congr rfl fun T _ ↦ by rw [hD.ismCount_eq T.2]
    rw [h1, h2, arcCount_reverse] at hsum_eq
    have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have htwo : (0 : ℝ) < (2 : ℝ) ^ (-(D.arcCount : ℤ)) := zpow_pos (by norm_num) _
    have hne : (m.factorial : ℝ) * (2 : ℝ) ^ (-(D.arcCount : ℤ)) ≠ 0 :=
      ne_of_gt (mul_pos hfac htwo)
    have heq := mul_left_cancel₀ hne hsum_eq
    simpa [outDegree_reverse, inDegree_reverse] using heq

/-- Every finite converse-invariant digraph `D` satisfies `degSeqPoly D = degSeqPoly D.reverse`.
-/
theorem isConverseInvariant_degSeqPoly_reverse_eq {U : Type*} [Fintype U] {D : Digraph U}
    (hD : D.IsConverseInvariant) : degSeqPoly D = degSeqPoly D.reverse := by
  rcases isEmpty_or_nonempty U with hE | hNE
  · rw [degSeqPoly_def, degSeqPoly_def]; simp
  · refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x _ ↦ ?_
    change ((degSeqPoly D).map (Int.castRingHom ℝ)).eval x =
      ((degSeqPoly D.reverse).map (Int.castRingHom ℝ)).eval x
    rw [Polynomial.eval_map, Polynomial.eval_map,
      show Int.castRingHom ℝ = algebraMap ℤ ℝ from rfl, ← Polynomial.aeval_def,
      ← Polynomial.aeval_def, degSeqPoly_aeval, degSeqPoly_aeval]
    have hinfi := isConverseInvariant_sum_one_add_two_mul_pow_eq hD (x / 2)
    have h2x : 2 * (x / 2) = x := by ring
    simpa [h2x, outDegree_reverse, inDegree_reverse] using hinfi

/-- Every finite converse-invariant digraph `D` satisfies
`(degSeqPoly D).comp (-Polynomial.X) = degSeqPoly D`. -/
theorem isConverseInvariant_degSeqPoly_comp_neg_X_eq {U : Type*} [Fintype U] {D : Digraph U}
    (hD : D.IsConverseInvariant) : (degSeqPoly D).comp (-Polynomial.X) = degSeqPoly D := by
  rw [← degSeqPoly_reverse_eq_comp_neg_X, isConverseInvariant_degSeqPoly_reverse_eq hD]

end RandomTournament

/-! ### Section 3: Sources and Sinks, Parity Theorem, `c_1 = 0`, and `c_3` -/

section ParityAndLowDegreeCoeffs

variable {V : Type*}

/-- If `D` is finite and converse invariant, then
`∑_{d^-(v)=0} 2^{d^+(v)} = ∑_{d^+(v)=0} 2^{d^-(v)}`. -/
theorem isConverseInvariant_sum_two_pow_outDegree_eq_inDegree [Fintype V] {D : Digraph V}
    (hD : D.IsConverseInvariant) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ D.inDegree v = 0), 2 ^ D.outDegree v =
      ∑ v ∈ Finset.univ.filter (fun v ↦ D.outDegree v = 0), 2 ^ D.inDegree v := by
  have heval := congrArg (fun P : Polynomial ℤ ↦ P.eval 1)
    (isConverseInvariant_degSeqPoly_reverse_eq hD)
  rw [degSeqPoly_eval, degSeqPoly_eval] at heval
  have hterm₁ : ∀ v : V,
      (1 + (1 : ℤ)) ^ D.outDegree v * (1 - 1) ^ D.inDegree v =
        if D.inDegree v = 0 then (2 : ℤ) ^ D.outDegree v else 0 := fun v ↦ by
    by_cases h : D.inDegree v = 0 <;> simp [h]
  have hterm₂ : ∀ v : V,
      (1 + (1 : ℤ)) ^ D.reverse.outDegree v * (1 - 1) ^ D.reverse.inDegree v =
        if D.outDegree v = 0 then (2 : ℤ) ^ D.inDegree v else 0 := fun v ↦ by
    rw [outDegree_reverse, inDegree_reverse]
    by_cases h : D.outDegree v = 0 <;> simp [h]
  simp_rw [hterm₁, hterm₂, ← Finset.sum_filter] at heval
  exact_mod_cast heval

/-- If `D` is finite and converse invariant, then
`∑_{v source} 2^{d^+(v)} = ∑_{v sink} 2^{d^-(v)}`. -/
theorem isConverseInvariant_sum_two_pow_source_eq_sink [Fintype V] {D : Digraph V}
    (hD : D.IsConverseInvariant) :
    ∑ᶠ v ∈ {v : V | D.IsSource v}, 2 ^ D.outDegree v =
      ∑ᶠ v ∈ {v : V | D.IsSink v}, 2 ^ D.inDegree v := by
  classical
  have hsrc : {v : V | D.IsSource v} =
      (Finset.univ.filter (fun v ↦ D.inDegree v = 0) : Set V) := by
    ext v; simp [isSource_iff_inDegree_eq_zero]
  have hsnk : {v : V | D.IsSink v} =
      (Finset.univ.filter (fun v ↦ D.outDegree v = 0) : Set V) := by
    ext v; simp [isSink_iff_outDegree_eq_zero]
  rw [hsrc, hsnk, finsum_mem_coe_finset, finsum_mem_coe_finset]
  exact isConverseInvariant_sum_two_pow_outDegree_eq_inDegree hD

/-- `degSeqPoly D = degSeqPoly D.reverse` if and only if `(degSeqPoly D).eval` is an even
function on `ℤ`. -/
theorem degSeqPoly_reverse_eq_iff_eval_neg [Fintype V] (D : Digraph V) :
    degSeqPoly D = degSeqPoly D.reverse ↔
      ∀ x : ℤ, (degSeqPoly D).eval x = (degSeqPoly D).eval (-x) := by
  rw [degSeqPoly_reverse_eq_comp_neg_X]
  constructor
  · intro h x; conv_lhs => rw [h]
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  · intro h
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have huniv : {x : ℤ | (degSeqPoly D).eval x = ((degSeqPoly D).comp (-Polynomial.X)).eval x} =
        Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, Polynomial.eval_comp, Polynomial.eval_neg,
        Polynomial.eval_X]
      exact h x
    rw [huniv]; exact Set.infinite_univ

/-- `degSeqPoly D = degSeqPoly D.reverse` if and only if `fun x : ℤ ↦ (degSeqPoly D).eval x`
satisfies `Function.Even`. -/
theorem degSeqPoly_reverse_eq_iff_function_even [Fintype V] (D : Digraph V) :
    degSeqPoly D = degSeqPoly D.reverse ↔
      Function.Even (fun x : ℤ ↦ (degSeqPoly D).eval x) := by
  rw [degSeqPoly_reverse_eq_iff_eval_neg]
  exact ⟨fun h x ↦ (h x).symm, fun h x ↦ (h x).symm⟩

private lemma maxTotalDegree_lt_of_odd_of_maxOddTotalDegree_lt [Fintype V] (D : Digraph V)
    {t : ℕ} (ht : Odd t) (hle : ¬ t ≤ maxOddTotalDegree D) : maxTotalDegree D < t := by
  rw [maxOddTotalDegree_def] at hle
  split_ifs at hle with hev
  · have hne : t ≠ maxTotalDegree D := fun heq ↦ (Nat.not_even_iff_odd.mpr ht) (heq ▸ hev)
    omega
  · omega

/-- For any finite digraph `D`, `degSeqPoly D = degSeqPoly D.reverse` if and only if every odd
coefficient `(degSeqPoly D).coeff t` with `t ≤ maxOddTotalDegree D` vanishes. -/
theorem degSeqPoly_reverse_eq_iff_forall_odd_coeff_eq_zero [Fintype V] (D : Digraph V) :
    degSeqPoly D = degSeqPoly D.reverse ↔
      ∀ t : ℕ, Odd t → t ≤ maxOddTotalDegree D → (degSeqPoly D).coeff t = 0 := by
  constructor
  · intro h t ht _
    have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff t) h
    rw [degSeqPoly_coeff_reverse, ht.neg_one_pow] at hcoeff; omega
  · intro h
    ext t
    rw [degSeqPoly_coeff_reverse]
    rcases Nat.even_or_odd t with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [ho.neg_one_pow, neg_one_mul]
      by_cases hle : t ≤ maxOddTotalDegree D
      · rw [h t ho hle, neg_zero]
      · rw [degSeqPoly_coeff_eq_zero_of_maxTotalDegree_lt D
          (maxTotalDegree_lt_of_odd_of_maxOddTotalDegree_lt D ho hle), neg_zero]

/-- For every finite converse-invariant digraph `D`, every odd-index coefficient of
`degSeqPoly D` vanishes. -/
theorem isConverseInvariant_degSeqPoly_coeff_eq_zero_of_odd [Fintype V] {D : Digraph V}
    (hD : D.IsConverseInvariant) {t : ℕ} (ht : Odd t) : (degSeqPoly D).coeff t = 0 := by
  by_cases hle : t ≤ maxOddTotalDegree D
  · exact ((degSeqPoly_reverse_eq_iff_forall_odd_coeff_eq_zero D).mp
      (isConverseInvariant_degSeqPoly_reverse_eq hD)) t ht hle
  · exact degSeqPoly_coeff_eq_zero_of_maxTotalDegree_lt D
      (maxTotalDegree_lt_of_odd_of_maxOddTotalDegree_lt D ht hle)

/-- For every finite digraph `D`, the linear coefficient `c_1(D)` vanishes. -/
@[simp] theorem degSeqPoly_coeff_one [Fintype V] (D : Digraph V) :
    (degSeqPoly D).coeff 1 = 0 := by
  rw [degSeqPoly_coeff_eq_sum]
  have hterm : ∀ v : V,
      (∑ i ∈ Finset.range 2,
        ((D.outDegree v).choose i : ℤ) * ((D.inDegree v).choose (1 - i) : ℤ) *
          (-1 : ℤ) ^ (1 - i)) = (D.outDegree v : ℤ) - (D.inDegree v : ℤ) := fun v ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hbal : (∑ v : V, (D.outDegree v : ℤ)) = ∑ v : V, (D.inDegree v : ℤ) := by
    exact_mod_cast D.sum_outDegree_eq_sum_inDegree
  linarith

private lemma two_mul_choose_two (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
    push_cast; ring

private lemma six_mul_choose_three (n : ℕ) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, ih]
    have h2 := two_mul_choose_two n
    push_cast
    rw [show (6 : ℤ) * (n.choose 2 : ℤ) = 3 * (2 * (n.choose 2 : ℤ)) by ring, h2]; ring

/-- Explicit formula for `6 * c_3(D)`. -/
theorem degSeqPoly_coeff_three_eq [Fintype V] (D : Digraph V) :
    6 * (degSeqPoly D).coeff 3 =
      ∑ v : V, ((D.outDegree v : ℤ) - D.inDegree v) ^ 3 -
        3 * ∑ v : V, ((D.outDegree v : ℤ) ^ 2 - (D.inDegree v : ℤ) ^ 2) := by
  rw [degSeqPoly_coeff_eq_sum, Finset.mul_sum]
  have hterm : ∀ v : V,
      6 * (∑ i ∈ Finset.range (3 + 1),
        ((D.outDegree v).choose i : ℤ) * ((D.inDegree v).choose (3 - i) : ℤ) *
          (-1 : ℤ) ^ (3 - i)) =
        ((D.outDegree v : ℤ) - D.inDegree v) ^ 3 -
          3 * ((D.outDegree v : ℤ) ^ 2 - (D.inDegree v : ℤ) ^ 2) +
          2 * ((D.outDegree v : ℤ) - D.inDegree v) := fun v ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have ha2 := two_mul_choose_two (D.outDegree v)
    have hb2 := two_mul_choose_two (D.inDegree v)
    have ha3 := six_mul_choose_three (D.outDegree v)
    have hb3 := six_mul_choose_three (D.inDegree v)
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.sub_self]
    have hsplit : (6 : ℤ) * ((1 : ℤ) * ((D.inDegree v).choose (3 - 0) : ℤ) * (-1 : ℤ) ^ (3 - 0) +
        (D.outDegree v : ℤ) * ((D.inDegree v).choose (3 - 1) : ℤ) * (-1 : ℤ) ^ (3 - 1) +
        ((D.outDegree v).choose 2 : ℤ) * ((D.inDegree v).choose (3 - 2) : ℤ) *
          (-1 : ℤ) ^ (3 - 2) +
        ((D.outDegree v).choose 3 : ℤ) * (1 : ℤ) * (-1 : ℤ) ^ 0) =
        -(6 * ((D.inDegree v).choose 3 : ℤ)) +
          3 * (D.outDegree v : ℤ) * (2 * ((D.inDegree v).choose 2 : ℤ)) -
          3 * (D.inDegree v : ℤ) * (2 * ((D.outDegree v).choose 2 : ℤ)) +
          6 * ((D.outDegree v).choose 3 : ℤ) := by
      norm_num; ring
    rw [hsplit, ha2, hb2, ha3, hb3]; ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hbal : (∑ v : V, (D.outDegree v : ℤ)) = ∑ v : V, (D.inDegree v : ℤ) := by
    exact_mod_cast D.sum_outDegree_eq_sum_inDegree
  linarith

/-- `c_3(D) = 0` if and only if
`∑ v, (d^+(v) - d^-(v))^3 = 3 * ∑ v, (d^+(v)^2 - d^-(v)^2)`. -/
theorem degSeqPoly_coeff_three_eq_zero_iff [Fintype V] (D : Digraph V) :
    (degSeqPoly D).coeff 3 = 0 ↔
      ∑ v : V, ((D.outDegree v : ℤ) - D.inDegree v) ^ 3 =
        3 * ∑ v : V, ((D.outDegree v : ℤ) ^ 2 - (D.inDegree v : ℤ) ^ 2) := by
  have h := degSeqPoly_coeff_three_eq D; omega

end ParityAndLowDegreeCoeffs

/-! ### Section 4: Top-Odd Coefficient Formulas (`\ref{cod:cd}`, `\ref{cod:cd2}`) and
Corollary `\ref{cor3.6}` -/

section TopOddCoeffAndCor36

variable {V : Type*}

private lemma coeff_term_top (a b : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ a * (1 - Polynomial.X) ^ b).coeff (a + b) =
      (-1 : ℤ) ^ b := by
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (natDegree_one_add_X_pow_le a)
      (natDegree_one_sub_X_pow_le b),
    Polynomial.coeff_one_add_X_pow, Nat.choose_self, coeff_one_sub_X_pow, Nat.choose_self]
  simp

private lemma coeff_term_sub_one {a b : ℕ} (h : 1 ≤ a + b) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ a * (1 - Polynomial.X) ^ b).coeff (a + b - 1) =
      (-1 : ℤ) ^ b * ((a : ℤ) - b) := by
  induction a generalizing b with
  | zero =>
    have hb : 1 ≤ b := by omega
    simp only [pow_zero, one_mul, zero_add, Nat.cast_zero, zero_sub, mul_neg]
    rw [coeff_one_sub_X_pow, Nat.choose_symm hb, Nat.choose_one_right]
    conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    rw [show b - 1 + 1 = b by omega]; ring
  | succ a ih =>
    have hadd : a + 1 + b - 1 = a + b := by omega
    rw [hadd, pow_succ', mul_assoc, add_mul, one_mul, Polynomial.coeff_add, coeff_term_top a b]
    rcases Nat.eq_zero_or_pos (a + b) with hab | hab
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp
    · have hsucc : a + b = (a + b - 1) + 1 := by omega
      conv_lhs => arg 2; rw [hsucc, Polynomial.coeff_X_mul]
      rw [ih hab]; push_cast; ring

private lemma negOnePow_sub_one_mul_eq (b : ℕ) :
    (Int.negOnePow ((b : ℤ) - 1) : ℤ) * (b : ℤ) = (-1 : ℤ) ^ (b - 1) * (b : ℤ) := by
  cases b with | zero => simp | succ b => simp [Int.coe_negOnePow_natCast]

private lemma neg_one_pow_mul_add_negOnePow (a b : ℕ) :
    (-1 : ℤ) ^ b * (a : ℤ) + (Int.negOnePow ((b : ℤ) - 1) : ℤ) * (b : ℤ) =
      (-1 : ℤ) ^ b * ((a : ℤ) - (b : ℤ)) := by
  cases b with
  | zero => simp
  | succ b =>
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.coe_negOnePow_natCast,
      pow_succ]
    ring

/-- Coefficient formula for `(degSeqPoly D).coeff (maxOddTotalDegree D)` when
`0 < maxTotalDegree D` and `Even (maxTotalDegree D)`. -/
theorem degSeqPoly_coeff_maxOddTotalDegree_of_even [Fintype V] (D : Digraph V)
    (hpos : 0 < maxTotalDegree D) (heven : Even (maxTotalDegree D)) :
    (degSeqPoly D).coeff (maxOddTotalDegree D) =
      (∑ v ∈ Finset.univ.filter (fun v ↦ D.totalDegree v = maxTotalDegree D),
        ((-1 : ℤ) ^ D.inDegree v * D.outDegree v +
          (Int.negOnePow ((D.inDegree v : ℤ) - 1) : ℤ) * D.inDegree v)) +
        ∑ v ∈ Finset.univ.filter (fun v ↦ D.totalDegree v = maxOddTotalDegree D),
          (-1 : ℤ) ^ D.inDegree v := by
  classical
  have hΔo : maxOddTotalDegree D = maxTotalDegree D - 1 :=
    maxOddTotalDegree_eq_sub_one_of_even heven
  rw [degSeqPoly_def, Polynomial.finsetSum_coeff]
  let S₁ := Finset.univ.filter (fun v : V ↦ D.totalDegree v = maxTotalDegree D)
  let S₂ := Finset.univ.filter (fun v : V ↦ D.totalDegree v = maxOddTotalDegree D)
  let S₃ := Finset.univ.filter (fun v : V ↦ D.totalDegree v < maxOddTotalDegree D)
  have hpart : (Finset.univ : Finset V) = (S₁ ∪ S₂) ∪ S₃ := by
    rw [Finset.ext_iff]
    intro v
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hΔo]
    have hle := totalDegree_le_maxTotalDegree D v
    exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by
    rw [hΔo] at h2; omega
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun v hv12 hv3 ↦ by
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      hΔo] at hv12 hv3
    omega
  have hS₃ :
      (∑ v ∈ S₃, ((1 + Polynomial.X : Polynomial ℤ) ^ D.outDegree v *
        (1 - Polynomial.X) ^ D.inDegree v).coeff (maxOddTotalDegree D)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hlt : D.totalDegree v < maxOddTotalDegree D := (Finset.mem_filter.mp hv).2
    rw [totalDegree_def] at hlt
    exact (natDegree_term_le _ _).trans_lt hlt
  have hS₂ :
      (∑ v ∈ S₂, ((1 + Polynomial.X : Polynomial ℤ) ^ D.outDegree v *
        (1 - Polynomial.X) ^ D.inDegree v).coeff (maxOddTotalDegree D)) =
      ∑ v ∈ S₂, (-1 : ℤ) ^ D.inDegree v :=
    Finset.sum_congr rfl fun v hv ↦ by
      have heq : D.totalDegree v = maxOddTotalDegree D := (Finset.mem_filter.mp hv).2
      rw [← heq, totalDegree_def]; exact coeff_term_top (D.outDegree v) (D.inDegree v)
  have hS₁ :
      (∑ v ∈ S₁, ((1 + Polynomial.X : Polynomial ℤ) ^ D.outDegree v *
        (1 - Polynomial.X) ^ D.inDegree v).coeff (maxOddTotalDegree D)) =
      ∑ v ∈ S₁, ((-1 : ℤ) ^ D.inDegree v * D.outDegree v +
        (Int.negOnePow ((D.inDegree v : ℤ) - 1) : ℤ) * D.inDegree v) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have heq : D.totalDegree v = maxTotalDegree D := (Finset.mem_filter.mp hv).2
      have hpos_v : 1 ≤ D.outDegree v + D.inDegree v := by rw [← totalDegree_def, heq]; omega
      rw [hΔo, ← heq, totalDegree_def, coeff_term_sub_one hpos_v, neg_one_pow_mul_add_negOnePow]
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hd123, Finset.sum_union hd12, hS₁, hS₂, hS₃, add_zero]

/-- Equivalence between `Int.negOnePow ((b : ℤ) - 1) * b`, `(-1)^(b - 1) * b`, and
`(-1)^b * (a - b)` in the even-maximum-degree top-odd coefficient summand. -/
theorem coeff_maxOddTotalDegree_even_summand_eq (a b : ℕ) :
    ((-1 : ℤ) ^ b * (a : ℤ) + (Int.negOnePow ((b : ℤ) - 1) : ℤ) * (b : ℤ) =
        (-1 : ℤ) ^ b * (a : ℤ) + (-1 : ℤ) ^ (b - 1) * (b : ℤ)) ∧
      ((-1 : ℤ) ^ b * (a : ℤ) + (Int.negOnePow ((b : ℤ) - 1) : ℤ) * (b : ℤ) =
        (-1 : ℤ) ^ b * ((a : ℤ) - (b : ℤ))) :=
  ⟨by rw [negOnePow_sub_one_mul_eq], neg_one_pow_mul_add_negOnePow a b⟩

/-- Vanishing of the repaired even-maximum-degree top-odd coefficient sum for any finite
converse-invariant digraph `D` with `0 < maxTotalDegree D` and `Even (maxTotalDegree D)`. -/
theorem isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_even [Fintype V]
    {D : Digraph V} (hD : D.IsConverseInvariant) (hpos : 0 < maxTotalDegree D)
    (heven : Even (maxTotalDegree D)) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ D.totalDegree v = maxTotalDegree D),
      ((-1 : ℤ) ^ D.inDegree v * D.outDegree v +
        (Int.negOnePow ((D.inDegree v : ℤ) - 1) : ℤ) * D.inDegree v)) +
      ∑ v ∈ Finset.univ.filter (fun v ↦ D.totalDegree v = maxOddTotalDegree D),
        (-1 : ℤ) ^ D.inDegree v = 0 := by
  rw [← degSeqPoly_coeff_maxOddTotalDegree_of_even D hpos heven]
  exact isConverseInvariant_degSeqPoly_coeff_eq_zero_of_odd hD (odd_maxOddTotalDegree_of_pos hpos)

/-- Coefficient formula for `(degSeqPoly D).coeff (maxOddTotalDegree D)` when
`Odd (maxTotalDegree D)`: it equals `∑_{d(v) = Δ_o(D)} (-1)^{d^-(v)}`. -/
theorem degSeqPoly_coeff_maxOddTotalDegree_of_odd [Fintype V] (D : Digraph V)
    (hodd : Odd (maxTotalDegree D)) :
    (degSeqPoly D).coeff (maxOddTotalDegree D) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ D.totalDegree v = maxOddTotalDegree D),
        (-1 : ℤ) ^ D.inDegree v := by
  classical
  have hΔo : maxOddTotalDegree D = maxTotalDegree D :=
    maxOddTotalDegree_eq_maxTotalDegree_of_odd hodd
  rw [degSeqPoly_def, Polynomial.finsetSum_coeff]
  let S₁ := Finset.univ.filter (fun v : V ↦ D.totalDegree v = maxOddTotalDegree D)
  let S₂ := Finset.univ.filter (fun v : V ↦ D.totalDegree v < maxOddTotalDegree D)
  have hpart : (Finset.univ : Finset V) = S₁ ∪ S₂ := by
    rw [Finset.ext_iff]
    intro v
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hΔo]
    have hle := totalDegree_le_maxTotalDegree D v
    exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega
  have hS₂ :
      (∑ v ∈ S₂, ((1 + Polynomial.X : Polynomial ℤ) ^ D.outDegree v *
        (1 - Polynomial.X) ^ D.inDegree v).coeff (maxOddTotalDegree D)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hlt : D.totalDegree v < maxOddTotalDegree D := (Finset.mem_filter.mp hv).2
    rw [totalDegree_def] at hlt
    exact (natDegree_term_le _ _).trans_lt hlt
  have hS₁ :
      (∑ v ∈ S₁, ((1 + Polynomial.X : Polynomial ℤ) ^ D.outDegree v *
        (1 - Polynomial.X) ^ D.inDegree v).coeff (maxOddTotalDegree D)) =
      ∑ v ∈ S₁, (-1 : ℤ) ^ D.inDegree v :=
    Finset.sum_congr rfl fun v hv ↦ by
      have heq : D.totalDegree v = maxOddTotalDegree D := (Finset.mem_filter.mp hv).2
      rw [← heq, totalDegree_def]; exact coeff_term_top (D.outDegree v) (D.inDegree v)
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, hS₁, hS₂, add_zero]

/-- Vanishing of the odd-maximum-degree top coefficient sum for any finite converse-invariant
digraph `D` with `Odd (maxTotalDegree D)`. -/
theorem isConverseInvariant_sum_coeff_maxOddTotalDegree_eq_zero_of_odd [Fintype V]
    {D : Digraph V} (hD : D.IsConverseInvariant) (hodd : Odd (maxTotalDegree D)) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ D.totalDegree v = maxOddTotalDegree D),
      (-1 : ℤ) ^ D.inDegree v = 0 := by
  rw [← degSeqPoly_coeff_maxOddTotalDegree_of_odd D hodd]
  exact isConverseInvariant_degSeqPoly_coeff_eq_zero_of_odd hD
    (odd_maxOddTotalDegree_of_pos hodd.pos)

private lemma even_card_of_sum_neg_one_pow_eq_zero {α : Type*} (s : Finset α) (f : α → ℕ)
    (hsum : ∑ x ∈ s, (-1 : ℤ) ^ f x = 0) : Even s.card := by
  have hdiff : Even (∑ x ∈ s, ((-1 : ℤ) ^ f x - 1)) := by
    refine Finset.sum_induction _ (fun z ↦ Even z) (fun a b ha hb ↦ ha.add hb) Even.zero ?_
    intro x _
    rcases Nat.even_or_odd (f x) with he | ho
    · rw [he.neg_one_pow, sub_self]; exact Even.zero
    · rw [ho.neg_one_pow]; exact ⟨-1, by ring⟩
  rw [Finset.sum_sub_distrib, hsum, zero_sub, Finset.sum_const, nsmul_eq_mul, mul_one,
    even_neg] at hdiff
  exact (Int.even_natCast s.card).mp hdiff

/-- If `G` is a finite simple graph with `3 ≤ G.maxDegree`, `Odd G.maxDegree`, and an odd number
of vertices of degree `G.maxDegree`, then no orientation `D` of `G` is converse invariant. -/
theorem isOrientationOf_not_isConverseInvariant_of_odd_maxDegree_odd_card [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    (hΔ3 : 3 ≤ G.maxDegree) (hodd : Odd G.maxDegree)
    (hcard : Odd #{v : V | G.degree v = G.maxDegree}) (hD : D.IsOrientationOf G) :
    ¬ D.IsConverseInvariant := by
  intro hci
  have hmax : maxTotalDegree D = G.maxDegree := isOrientationOf_maxTotalDegree_eq_maxDegree hD
  have hpos : 0 < maxTotalDegree D := hmax ▸ Nat.lt_of_lt_of_le (by decide : 0 < 3) hΔ3
  have hodd_Δo : Odd (maxOddTotalDegree D) := odd_maxOddTotalDegree_of_pos hpos
  have hΔo_eq : maxOddTotalDegree D = G.maxDegree := by
    rw [maxOddTotalDegree_eq_maxTotalDegree_of_odd (hmax ▸ hodd), hmax]
  have hcoeff_zero : (degSeqPoly D).coeff (maxOddTotalDegree D) = 0 :=
    ((degSeqPoly_reverse_eq_iff_forall_odd_coeff_eq_zero D).mp
      (isConverseInvariant_degSeqPoly_reverse_eq hci)) (maxOddTotalDegree D) hodd_Δo le_rfl
  rw [degSeqPoly_coeff_maxOddTotalDegree_of_odd D (hmax ▸ hodd)] at hcoeff_zero
  have hfilter : Finset.univ.filter (fun v : V ↦ D.totalDegree v = maxOddTotalDegree D) =
      Finset.univ.filter (fun v : V ↦ G.degree v = G.maxDegree) := by
    ext v; simp [totalDegree_def, hD.outDegree_add_inDegree v, hΔo_eq]
  rw [hfilter] at hcoeff_zero
  exact (Nat.not_even_iff_odd.mpr hcard) (even_card_of_sum_neg_one_pow_eq_zero _ _ hcoeff_zero)

/-- Under the odd-maximum-degree and odd-maximum-count hypotheses (`3 ≤ G.maxDegree`,
`Odd G.maxDegree`, `Odd #{v | G.degree v = G.maxDegree}`), every orientation `D` of `G` admits
a finite tournament `T` on `Fin n` with `D.subdigraphCount T ≠ D.reverse.subdigraphCount T`. -/
theorem isOrientationOf_exists_tourn_subdigraphCount_ne_of_odd_maxDeg_odd_card [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Digraph V}
    (hΔ3 : 3 ≤ G.maxDegree) (hodd : Odd G.maxDegree)
    (hcard : Odd #{v : V | G.degree v = G.maxDegree}) (hD : D.IsOrientationOf G) :
    ∃ (n : ℕ) (T : Digraph (Fin n)),
      T.IsTournament ∧ D.subdigraphCount T ≠ D.reverse.subdigraphCount T := by
  have hnot := isOrientationOf_not_isConverseInvariant_of_odd_maxDegree_odd_card hΔ3 hodd hcard hD
  rw [isConverseInvariant_iff] at hnot
  push Not at hnot
  exact hnot inferInstance hD.isOriented

/-- Non-vacuity witness on `Option (Fin 3)`: `SimpleGraph.starGraph none` and its orientation
`orientedStar 3 3` jointly satisfy `3 ≤ G.maxDegree`, `Odd G.maxDegree`,
`Odd #{v | G.degree v = G.maxDegree}`, and `D.IsOrientationOf G`, producing a separating
tournament with `D.subdigraphCount T ≠ D.reverse.subdigraphCount T`. -/
theorem exists_isOrientationOf_odd_maxDegree_odd_card_witness :
    let G : SimpleGraph (Option (Fin 3)) := SimpleGraph.starGraph none
    let D := orientedStar 3 3
    3 ≤ G.maxDegree ∧ Odd G.maxDegree ∧ Odd #{v : Option (Fin 3) | G.degree v = G.maxDegree} ∧
      D.IsOrientationOf G ∧ ¬ D.IsConverseInvariant ∧
      ∃ (n : ℕ) (T : Digraph (Fin n)),
        T.IsTournament ∧ D.subdigraphCount T ≠ D.reverse.subdigraphCount T := by
  intro G D
  have hdeg_none : G.degree none = 3 := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_option, Fintype.card_fin]
  have hdeg_some : ∀ j : Fin 3, G.degree (some j) = 1 := fun j ↦
    SimpleGraph.degree_starGraph_of_ne_center (Option.some_ne_none j)
  have hmax : G.maxDegree = 3 := by
    refine le_antisymm ?_ ?_
    · refine G.maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
      cases v with
      | none => rw [hdeg_none]
      | some j => rw [hdeg_some j]; decide
    · exact (le_of_eq hdeg_none.symm).trans (G.degree_le_maxDegree none)
  have hΔ3 : 3 ≤ G.maxDegree := by omega
  have hodd : Odd G.maxDegree := by rw [hmax]; exact ⟨1, rfl⟩
  have hfilter : Finset.univ.filter (fun v : Option (Fin 3) ↦ G.degree v = G.maxDegree) =
      {none} := by
    ext v
    cases v with
    | none => simp [hdeg_none, hmax]
    | some j => simp [hdeg_some j, hmax]
  have hcard : Odd #{v : Option (Fin 3) | G.degree v = G.maxDegree} := by
    rw [hfilter, Finset.card_singleton]; exact odd_one
  have hD : D.IsOrientationOf G := orientedStar_isOrientationOf_starGraph 3 3
  exact ⟨hΔ3, hodd, hcard, hD,
    isOrientationOf_not_isConverseInvariant_of_odd_maxDegree_odd_card hΔ3 hodd hcard hD,
    isOrientationOf_exists_tourn_subdigraphCount_ne_of_odd_maxDeg_odd_card hΔ3 hodd hcard hD⟩

end TopOddCoeffAndCor36

end Papers.arxiv_2407_17051
