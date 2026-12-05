module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2402_05657.SubwordWeights

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PaperLib.Computability.RegularSequence.GrowthExt

/-!
# Convergence of $q$-Binomial Prefixes, $k$-Regularity, and Polynomial Growth (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms Section 3.1 and the periodic left-infinite word
setup of Renard, Rigo, and Whiteland (*$q$-Parikh matrices and $q$-deformed binomial coefficients
of words*, `arXiv:2402.05657`), studying the formal power series limit of
$q$-binomial coefficients along prefixes of a left-infinite word $\mathbf{x} = \cdots x_2 x_1 x_0$
and its regularity and growth properties when $\mathbf{x}$ is $k$-automatic:

1. **Left-infinite prefixes (`leftPrefix`)**: the length-$n$ prefix $x_{n-1} \cdots x_0$ of
   $\mathbf{x}$, together with cons-recursion, length, indexing, and reversal formulas.
2. **Coefficient stabilization (`pro_defser`) and formal power series (`qBinSeries`)**: for every
   degree $r$, $[q^r] \binom{x_{n-1}\cdots x_0}{z}_q$ stabilizes for $n \ge r + |z|$, yielding a
   formal power series $\mathfrak{s}_{\mathbf{x}, z} \in \mathbb{N}\llbracket q \rrbracket$ (and
   its integer lift `qBinSeriesInt`) to which $\binom{x_{n-1}\cdots x_0}{z}_q$ converges
   coefficientwise in `PowerSeries.WithPiTopology`.
3. **Subword-sum formula and Thue–Morse / OEIS A133009 example**: for every $\mathbf{x}$, $z$,
   and $n$, $[q^n]\mathfrak{s}_{\mathbf{x}, z}$ equals
   `Computability.orderedSumCount x z.reverse (n + z.length.choose 2)`. Specializing to
   `TauCeti.thueMorse` and `[false, false]` / `[true, true]` recovers the pair-sum interpretation
   and the first ten coefficients `0, 0, 1, 0, 1, 1, 0, 1, 2, 1`
   ($q^2 + q^4 + q^5 + q^7 + 2q^8 + q^9 + \cdots$).
4. **$k$-regularity and polynomial growth**: whenever $\mathbf{x}$ is
   $k$-automatic (`[NeZero k]`), the coefficient sequence
   $n \mapsto ([q^n]\mathfrak{s}_{\mathbf{x},z} : \mathbb{Z})$ is $k$-regular over $\mathbb{Z}$
   and satisfies $[q^n]\mathfrak{s}_{\mathbf{x},z} = O(n^\alpha)$ for some $\alpha > 0$.

## Main declarations

- `Papers.arxiv_2402_05657.leftPrefix`, `leftPrefix_def`, `leftPrefix_zero`, `leftPrefix_succ`,
  `length_leftPrefix`, `getElem_leftPrefix`, `leftPrefix_reverse`:
  left-infinite word prefixes and their API.
- `Papers.arxiv_2402_05657.coeff_qBinomial_leftPrefix_eq`, `Papers.arxiv_2402_05657.pro_defser`:
  stabilization of $q$-binomial coefficients along left-infinite prefixes.
- `Papers.arxiv_2402_05657.qBinSeries`, `qBinSeries_def`, `coeff_qBinSeries`,
  `coeff_qBinSeries_eq_of_le`, `qBinSeries_nil_right`, `qBinSeriesInt`, `qBinSeriesInt_def`,
  `coeff_qBinSeriesInt`, `qBinSeriesInt_nil_right`, `tendsto_qBinomial_leftPrefix`,
  `tendsto_qBinomialInt_leftPrefix`:
  limit formal power series and coefficientwise convergence in `PowerSeries.WithPiTopology`.
- `Papers.arxiv_2402_05657.coeff_qBinSeries_eq_orderedSumCount`, `coeff_qBinSeries_pair`,
  `coeff_qBinSeries_thueMorse_false_false`, `coeff_qBinSeries_thueMorse_true_true`,
  `coeff_qBinSeries_thueMorse_false_false_first_ten`,
  `coeff_qBinSeries_thueMorse_true_true_two`:
  subword-sum correspondence and Thue–Morse / OEIS A133009 computations.
- `Papers.arxiv_2402_05657.isRegularSequence_coeff_qBinSeries`,
  `isRegularSequence_coeff_qBinSeries_thueMorse`, `coeff_qBinSeries_le`,
  `isBigO_coeff_qBinSeries_of_isAutomatic`:
  $k$-regularity of the limit series coefficients and polynomial growth bound.

## Source correspondence

- `parikh.tex`:
  - Section 3.1 (line 710): `leftPrefix`, `leftPrefix_def`, `leftPrefix_zero`, `leftPrefix_succ`,
    `length_leftPrefix`, `getElem_leftPrefix`, `leftPrefix_reverse`.
  - Section 3.1 (`\label{pro:defser}`, lines 712–724):
    `coeff_qBinomial_leftPrefix_eq`, `pro_defser`.
  - Section 3.1 (lines 728–730): `qBinSeries`, `qBinSeries_def`, `coeff_qBinSeries`,
    `coeff_qBinSeries_eq_of_le`, `qBinSeries_nil_right`, `qBinSeriesInt`,
    `tendsto_qBinomial_leftPrefix`, `tendsto_qBinomialInt_leftPrefix`.
  - Section 3.1 (lines 736–742, Thue–Morse / OEIS A133009):
    `coeff_qBinSeries_eq_orderedSumCount`, `coeff_qBinSeries_pair`,
    `coeff_qBinSeries_thueMorse_false_false`, `coeff_qBinSeries_thueMorse_true_true`,
    `coeff_qBinSeries_thueMorse_false_false_first_ten`,
    `coeff_qBinSeries_thueMorse_true_true_two`.
  - Section 3.1 (lines 746–758, $k$-regularity Proposition):
    `isRegularSequence_coeff_qBinSeries`, `isRegularSequence_coeff_qBinSeries_thueMorse`.
  - Section 3.1 (`\label{cor:reg-growth}`, lines 760–762):
    `coeff_qBinSeries_le`, `isBigO_coeff_qBinSeries_of_isAutomatic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05657

open scoped PowerSeries.WithPiTopology

/-! ### Left-infinite words and prefixes -/

section LeftPrefix

/-- The length-$n$ prefix $x_{n-1} \cdots x_0$ of a left-infinite word
$\cdots x_2 x_1 x_0$ (`x : ℕ → α`). -/
def leftPrefix {α : Type*} (x : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n ↦ x (n - 1 - (i : ℕ))

/-- Definitional unfolding of `leftPrefix`. -/
lemma leftPrefix_def {α : Type*} (x : ℕ → α) (n : ℕ) :
    leftPrefix x n = List.ofFn fun i : Fin n ↦ x (n - 1 - (i : ℕ)) :=
  rfl

@[simp, grind =]
lemma leftPrefix_zero {α : Type*} (x : ℕ → α) : leftPrefix x 0 = [] := by simp [leftPrefix]

@[simp, grind =]
lemma leftPrefix_succ {α : Type*} (x : ℕ → α) (n : ℕ) :
    leftPrefix x (n + 1) = x n :: leftPrefix x n := by
  rw [leftPrefix_def, leftPrefix_def, List.ofFn_succ]
  exact congrArg (x n :: ·)
    (congrArg List.ofFn (funext fun i ↦ congrArg x (by simp only [Fin.val_succ]; omega)))

@[simp, grind =]
lemma length_leftPrefix {α : Type*} (x : ℕ → α) (n : ℕ) : (leftPrefix x n).length = n := by
  simp [leftPrefix]

@[simp]
lemma getElem_leftPrefix {α : Type*} (x : ℕ → α) (n i : ℕ) (hi : i < (leftPrefix x n).length) :
    (leftPrefix x n)[i] = x (n - 1 - i) := by simp [leftPrefix]

/-- Reversing the length-$n$ left prefix $x_{n-1} \cdots x_0$ yields $x_0 \cdots x_{n-1}$. -/
@[simp, grind =]
lemma leftPrefix_reverse {α : Type*} (x : ℕ → α) (n : ℕ) :
    (leftPrefix x n).reverse = List.ofFn fun i : Fin n ↦ x (i : ℕ) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  have hi : i < n := by simpa using h1
  rw [List.getElem_reverse, getElem_leftPrefix]
  simp only [length_leftPrefix, List.getElem_ofFn]; congr 1; omega

end LeftPrefix

/-! ### Stabilization and formal power series limit -/

section Convergence

/-- Stabilization of the $q^r$-coefficient of $\binom{x_{n-1} \cdots x_0}{z}_q$ once the prefix
length $n$ reaches $r + |z|$. -/
theorem coeff_qBinomial_leftPrefix_eq {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α)
    {r n : ℕ} (hn : r + z.length ≤ n) :
    (qBinomial (leftPrefix x n) z).coeff r =
      (qBinomial (leftPrefix x (r + z.length)) z).coeff r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, leftPrefix_succ]
    cases z with
    | nil => simp
    | cons b v =>
      rw [qBinomial_cons_cons, Polynomial.coeff_add, length_leftPrefix]
      have hterm :
          (if x (r + (b :: v).length + k) = b then
              Polynomial.X ^ (r + (b :: v).length + k - v.length) *
                qBinomial (leftPrefix x (r + (b :: v).length + k)) v
            else 0).coeff r = 0 := by
        split_ifs with hxb
        · rw [Polynomial.coeff_X_pow_mul']
          have hlt : ¬ r + (b :: v).length + k - v.length ≤ r := by
            simp only [List.length_cons]
            omega
          simp only [hlt, ↓reduceIte]
        · simp
      rw [hterm, add_zero, ih (Nat.le_add_right _ _)]

/-- Coefficientwise stabilization along prefixes of a left-infinite word: for
every $r \ge 0$, $[q^r]\binom{x_n \cdots x_0}{z}_q$ is constant for all $n \ge r + |z| - 1$. -/
theorem pro_defser {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) :
    ∀ r : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (qBinomial (leftPrefix x (n + 1)) z).coeff r =
        (qBinomial (leftPrefix x (N + 1)) z).coeff r := by
  intro r
  refine ⟨r + z.length - 1, fun n hn ↦ ?_⟩
  cases z with
  | nil => simp
  | cons b v =>
    have h1 : r + (b :: v).length ≤ n + 1 := by
      simp only [List.length_cons] at hn ⊢
      omega
    have h2 : r + (b :: v).length ≤ (r + (b :: v).length - 1) + 1 := by
      simp only [List.length_cons]
      omega
    rw [coeff_qBinomial_leftPrefix_eq x (b :: v) h1, coeff_qBinomial_leftPrefix_eq x (b :: v) h2]

/-- The limit formal power series $\mathfrak{s}_{\mathbf{x}, z} \in \mathbb{N}\llbracket q
\rrbracket$ associated to a left-infinite word $\mathbf{x} = \cdots x_2 x_1 x_0$ and word $z$. -/
noncomputable def qBinSeries {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) :
    PowerSeries ℕ :=
  PowerSeries.mk fun r ↦ (qBinomial (leftPrefix x (r + z.length)) z).coeff r

/-- Definitional unfolding of `qBinSeries`. -/
lemma qBinSeries_def {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) :
    qBinSeries x z =
      PowerSeries.mk fun r ↦ (qBinomial (leftPrefix x (r + z.length)) z).coeff r := rfl

@[simp, grind =]
lemma coeff_qBinSeries {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) (r : ℕ) :
    PowerSeries.coeff r (qBinSeries x z) =
      (qBinomial (leftPrefix x (r + z.length)) z).coeff r := by simp [qBinSeries_def]

/-- For every prefix length $n \ge r + |z|$, the $r$-th coefficient of `qBinSeries x z` agrees
with $[q^r]\binom{x_{n-1} \cdots x_0}{z}_q$. -/
theorem coeff_qBinSeries_eq_of_le {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α)
    {r n : ℕ} (hn : r + z.length ≤ n) :
    PowerSeries.coeff r (qBinSeries x z) = (qBinomial (leftPrefix x n) z).coeff r := by
  rw [coeff_qBinSeries, coeff_qBinomial_leftPrefix_eq x z hn]

@[simp, grind =]
lemma qBinSeries_nil_right {α : Type*} [DecidableEq α] (x : ℕ → α) : qBinSeries x [] = 1 := by
  ext r
  simp only [coeff_qBinSeries, List.length_nil, add_zero, qBinomial_nil_right,
    Polynomial.coeff_one, PowerSeries.coeff_one]

/-- Integer-coefficient version $\mathfrak{s}_{\mathbf{x}, z} \in \mathbb{Z}\llbracket q \rrbracket$
of the limit $q$-binomial power series. -/
noncomputable def qBinSeriesInt {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) :
    PowerSeries ℤ := PowerSeries.map (Nat.castRingHom ℤ) (qBinSeries x z)

/-- Definitional unfolding of `qBinSeriesInt`. -/
lemma qBinSeriesInt_def {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) :
    qBinSeriesInt x z = PowerSeries.map (Nat.castRingHom ℤ) (qBinSeries x z) := rfl

@[simp, grind =]
lemma coeff_qBinSeriesInt {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) (r : ℕ) :
    PowerSeries.coeff r (qBinSeriesInt x z) = ((qBinSeries x z).coeff r : ℤ) := by
  simp [qBinSeriesInt_def]

@[simp, grind =]
lemma qBinSeriesInt_nil_right {α : Type*} [DecidableEq α] (x : ℕ → α) :
    qBinSeriesInt x [] = 1 := by simp [qBinSeriesInt_def]

/-- Convergence of the $q$-binomial polynomial sequence $\binom{x_{n-1}\cdots x_0}{z}_q$ to the
formal power series `qBinSeries x z` in `PowerSeries.WithPiTopology`. -/
theorem tendsto_qBinomial_leftPrefix {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) :
    Filter.Tendsto (fun n ↦ (qBinomial (leftPrefix x n) z : PowerSeries ℕ))
      Filter.atTop (nhds (qBinSeries x z)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro r
  refine tendsto_atTop_of_eventually_const (i₀ := r + z.length) fun n hn ↦ ?_
  rw [Polynomial.coeff_coe, coeff_qBinSeries_eq_of_le x z hn]

/-- Convergence of the integer-lifted $q$-binomial polynomials to `qBinSeriesInt x z` in
`PowerSeries.WithPiTopology`. -/
theorem tendsto_qBinomialInt_leftPrefix {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) :
    Filter.Tendsto (fun n ↦ (qBinomialInt (leftPrefix x n) z : PowerSeries ℤ))
      Filter.atTop (nhds (qBinSeriesInt x z)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro r
  refine tendsto_atTop_of_eventually_const (i₀ := r + z.length) fun n hn ↦ ?_
  rw [Polynomial.coeff_coe, coeff_qBinomialInt, coeff_qBinSeriesInt,
    coeff_qBinSeries_eq_of_le x z hn]

end Convergence

/-! ### Subword-sum correspondence and Thue–Morse / OEIS A133009 example -/

section SubwordSumAndThueMorse

private lemma sum_fin_sub_eq_choose_two (ℓ : ℕ) :
    (∑ k : Fin ℓ, (ℓ - 1 - (k : ℕ))) = ℓ.choose 2 := by
  let σ : Fin ℓ ≃ Fin ℓ :=
    { toFun := fun k ↦ ⟨ℓ - 1 - (k : ℕ), by have := k.isLt; omega⟩
      invFun := fun k ↦ ⟨ℓ - 1 - (k : ℕ), by have := k.isLt; omega⟩
      left_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega)
      right_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega) }
  rw [Fintype.sum_equiv σ (fun k ↦ ℓ - 1 - (k : ℕ)) (fun k ↦ (k : ℕ)) fun _ ↦ rfl,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) ℓ, Finset.sum_range_id, Nat.choose_two_right]

private lemma orderEmbedding_add_sub_le {ℓ N : ℕ} (f : Fin ℓ ↪o Fin N) (i j : Fin ℓ)
    (hij : i ≤ j) : (f i : ℕ) + ((j : ℕ) - (i : ℕ)) ≤ (f j : ℕ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero => have hji : j = i := Fin.ext (by omega); subst hji; simp
  | succ d ih =>
    have hj_lt : (j : ℕ) < ℓ := j.isLt
    have hij_le : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
    let j' : Fin ℓ := ⟨(j : ℕ) - 1, by omega⟩
    have hj' : (j' : ℕ) = (j : ℕ) - 1 := rfl
    have h1 := ih j' (Fin.le_def.mpr (by omega)) (by omega)
    have h2 : (f j' : ℕ) < (f j : ℕ) := f.strictMono (Fin.lt_def.mpr (by omega))
    omega

private lemma orderEmbedding_sub_le_sub {ℓ N : ℕ} (f : Fin ℓ ↪o Fin N) (k : Fin ℓ) :
    ℓ - 1 - (k : ℕ) ≤ N - 1 - (f k : ℕ) := by
  have hk : (k : ℕ) < ℓ := k.isLt
  let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hlast : (last : ℕ) = ℓ - 1 := rfl
  have h1 := orderEmbedding_add_sub_le f k last (Fin.le_def.mpr (by omega))
  have h2 : (f last : ℕ) < N := (f last).isLt
  omega

private lemma orderEmbedding_val_lt_of_sum_eq {m n : ℕ}
    (t : Fin (m + 1) ↪o Fin (n + (m + 1).choose 2 + 1))
    (hsum : (∑ j : Fin (m + 1), (t j : ℕ)) = n + (m + 1).choose 2) (j : Fin (m + 1)) :
    (t j : ℕ) < n + (m + 1) := by
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hj_le : (t j : ℕ) ≤ (t last : ℕ) :=
    t.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt))
  rw [Fin.sum_univ_castSucc] at hsum
  have hlow : m.choose 2 ≤ ∑ i : Fin m, (t i.castSucc : ℕ) := by
    calc m.choose 2 = ∑ i : Fin m, (i : ℕ) := by
          rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) m, Finset.sum_range_id,
            Nat.choose_two_right]
      _ ≤ ∑ i : Fin m, (t i.castSucc : ℕ) := Finset.sum_le_sum fun i _ ↦ by
          have h0 := orderEmbedding_add_sub_le t 0 i.castSucc (Fin.zero_le _)
          simp only [Fin.val_castSucc, Fin.val_zero, tsub_zero] at h0
          exact le_trans (Nat.le_add_left _ _) h0
  have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have hsum_nat : (∑ i : Fin m, (t i.castSucc : ℕ)) + (t last : ℕ) = n + (m.choose 2 + m) := by
    have hlast_eq : t (Fin.last m) = t last := rfl
    rw [hlast_eq] at hsum
    exact hsum.trans (congrArg (n + ·) hchoose)
  omega

private lemma coeff_qBinomial_eq_card_embeddingWeight {α : Type*} [DecidableEq α]
    (u z : List α) (n : ℕ) :
    (qBinomial u z).coeff n =
      Fintype.card { e : SubwordEmbedding (toSubword z) (toSubword u) //
        embeddingWeight e = n } := by
  classical
  rw [qBinomial_eq_sum_subwordEmbedding, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : embeddingWeight e = n
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma embeddingWeight_add_choose_two {α : Type*} {x : ℕ → α} {z : List α} {N : ℕ}
    (e : SubwordEmbedding (toSubword z) (toSubword (leftPrefix x N))) :
    embeddingWeight e + z.length.choose 2 = ∑ k : Fin z.length, (N - 1 - (e k : ℕ)) := by
  rw [embeddingWeight_def, length_leftPrefix, ← sum_fin_sub_eq_choose_two z.length,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub := orderEmbedding_sub_le_sub e.toOrderEmbedding k
  have hcoe : (e.toOrderEmbedding k : ℕ) = (e k : ℕ) := rfl
  rw [hcoe] at hsub
  simp only [Subword.length_toSubword, length_leftPrefix] at hsub
  have hek : (e k : ℕ) < N := by simpa [length_leftPrefix] using (e k).isLt
  have hk : (k : ℕ) < z.length := k.isLt
  omega

private def revFin (m : ℕ) (k : Fin (m + 1)) : Fin (m + 1) := ⟨m - (k : ℕ), by omega⟩
private lemma val_revFin (m : ℕ) (k : Fin (m + 1)) : (revFin m k : ℕ) = m - (k : ℕ) := rfl
private lemma revFin_revFin (m : ℕ) (k : Fin (m + 1)) : revFin m (revFin m k) = k :=
  Fin.ext (by rw [val_revFin, val_revFin]; omega)

private lemma revFin_lt_revFin {m : ℕ} {i j : Fin (m + 1)} (hij : i < j) :
    revFin m j < revFin m i := by
  refine Fin.lt_def.mpr ?_
  rw [val_revFin, val_revFin]
  have := j.isLt
  simp only [Fin.lt_def] at hij
  omega

private lemma sum_revFin {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Fin (m + 1) → M) :
    (∑ k : Fin (m + 1), g (revFin m k)) = ∑ k : Fin (m + 1), g k :=
  Fintype.sum_equiv ⟨revFin m, revFin m, revFin_revFin m, revFin_revFin m⟩ _ _ fun _ ↦ rfl

private lemma card_subwordEmbedding_cons_eq_orderedSumCount {α : Type*} [DecidableEq α]
    (x : ℕ → α) (b : α) (v : List α) (n : ℕ) :
    Fintype.card { e : SubwordEmbedding (toSubword (b :: v))
        (toSubword (leftPrefix x (n + (b :: v).length))) // embeddingWeight e = n } =
      Computability.orderedSumCount x (b :: v).reverse (n + (b :: v).length.choose 2) := by
  rw [Computability.orderedSumCount_def]
  set m := v.length
  let N := n + (m + 1)
  let isoZ : Fin (m + 1) ≃o Fin (toSubword (b :: v)).length := Fin.castOrderIso rfl
  let isoR : Fin (m + 1) ≃o Fin (b :: v).reverse.length := Fin.castOrderIso (by simp [m])
  let E₁ := { e : SubwordEmbedding (toSubword (b :: v)) (toSubword (leftPrefix x N)) //
    embeddingWeight e = n }
  let E₂ := { t : Fin (m + 1) ↪o Fin (n + (m + 1).choose 2 + 1) //
    (∀ j : Fin (m + 1), x (t j) = (b :: v).reverse[(j : ℕ)]'(by
      have := j.isLt; simp [m]; omega)) ∧
      (∑ j : Fin (m + 1), (t j : ℕ)) = n + (m + 1).choose 2 }
  let E₃ := { t : Fin (b :: v).reverse.length ↪o Fin (n + (b :: v).length.choose 2 + 1) //
    (∀ j, x (t j) = (b :: v).reverse[j]) ∧ (∑ j, (t j : ℕ)) = n + (b :: v).length.choose 2 }
  have h12 : Fintype.card E₁ = Fintype.card E₂ := by
    let to12 : E₁ → E₂ := fun ⟨e, hew⟩ ↦ by
      have he_lt : ∀ k : Fin (m + 1), (e (isoZ k) : ℕ) < N := fun k ↦ by
        simpa [N, length_leftPrefix] using (e (isoZ k)).isLt
      have hsum :
          ∑ j : Fin (m + 1), (N - 1 - (e (isoZ (revFin m j)) : ℕ)) = n + (m + 1).choose 2 := by
        rw [sum_revFin m (fun k ↦ N - 1 - (e (isoZ k) : ℕ))]
        have hchoose := embeddingWeight_add_choose_two e
        rw [hew] at hchoose
        exact hchoose.symm
      let f : Fin (m + 1) → Fin (n + (m + 1).choose 2 + 1) := fun j ↦
        ⟨N - 1 - (e (isoZ (revFin m j)) : ℕ), by
          have hle : N - 1 - (e (isoZ (revFin m j)) : ℕ) ≤ n + (m + 1).choose 2 := by
            rw [← hsum]
            exact Finset.single_le_sum (f := fun j' ↦ N - 1 - (e (isoZ (revFin m j')) : ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega⟩
      have hf_mono : StrictMono f := fun j₁ j₂ hj ↦ Fin.lt_def.mpr (by
        change N - 1 - (e (isoZ (revFin m j₁)) : ℕ) < N - 1 - (e (isoZ (revFin m j₂)) : ℕ)
        have hlt : (e (isoZ (revFin m j₂)) : ℕ) < (e (isoZ (revFin m j₁)) : ℕ) :=
          e.strictMono (isoZ.strictMono (revFin_lt_revFin hj))
        have h1 := he_lt (revFin m j₁)
        omega)
      have hmatch :
          ∀ j : Fin (m + 1),
            x (f j) = (b :: v).reverse[(j : ℕ)]'(by have := j.isLt; simp [m]; omega) :=
        fun j ↦ by
          change x (N - 1 - (e (isoZ (revFin m j)) : ℕ)) = _
          have hek := e.getElem_val_apply (isoZ (revFin m j))
          simp only [Subword.ofSubword_toSubword] at hek
          rw [getElem_leftPrefix x N _ (by simpa [length_leftPrefix] using he_lt (revFin m j))]
            at hek
          rw [hek, List.getElem_reverse]
          congr 1
      exact ⟨OrderEmbedding.ofStrictMono f hf_mono, hmatch, by simpa [f] using hsum⟩
    let to21 : E₂ → E₁ := fun ⟨t, hmatch, hsum⟩ ↦ by
      have ht_lt : ∀ j : Fin (m + 1), (t j : ℕ) < N := orderEmbedding_val_lt_of_sum_eq t hsum
      let g : Fin (toSubword (b :: v)).length → Fin (toSubword (leftPrefix x N)).length :=
        fun k ↦ ⟨N - 1 - (t (revFin m (isoZ.symm k)) : ℕ), by
          have hk := ht_lt (revFin m (isoZ.symm k))
          simp only [Subword.length_toSubword, length_leftPrefix]
          dsimp [N] at hk ⊢; omega⟩
      have hg_mono : StrictMono g := fun k₁ k₂ hk ↦ Fin.lt_def.mpr (by
        change N - 1 - (t (revFin m (isoZ.symm k₁)) : ℕ) <
          N - 1 - (t (revFin m (isoZ.symm k₂)) : ℕ)
        have hlt : (t (revFin m (isoZ.symm k₂)) : ℕ) < (t (revFin m (isoZ.symm k₁)) : ℕ) :=
          t.strictMono (revFin_lt_revFin (isoZ.symm.strictMono hk))
        have h1 := ht_lt (revFin m (isoZ.symm k₁))
        omega)
      have hget : ∀ k : Fin (toSubword (b :: v)).length,
          (toSubword (leftPrefix x N)).ofSubword[OrderEmbedding.ofStrictMono g hg_mono k] =
            (toSubword (b :: v)).ofSubword[k] := fun k ↦ by
        have hk_lt : (k : ℕ) < (b :: v).length := k.isLt
        change (leftPrefix x N)[(g k : ℕ)]'(by simpa [length_leftPrefix] using (g k).isLt) =
          (b :: v)[(k : ℕ)]'hk_lt
        rw [getElem_leftPrefix x N _ (by simpa [length_leftPrefix] using (g k).isLt)]
        have hval : (g k : ℕ) = N - 1 - (t (revFin m (isoZ.symm k)) : ℕ) := rfl
        have ht1 := ht_lt (revFin m (isoZ.symm k))
        rw [hval, show N - 1 - (N - 1 - (t (revFin m (isoZ.symm k)) : ℕ)) =
            (t (revFin m (isoZ.symm k)) : ℕ) by omega,
          hmatch (revFin m (isoZ.symm k)), List.getElem_reverse]
        have hidx : (b :: v).length - 1 - (revFin m (isoZ.symm k) : ℕ) = (k : ℕ) := by
          rw [val_revFin]
          have hk' : (isoZ.symm k : ℕ) = (k : ℕ) := rfl
          rw [hk']; simp only [List.length_cons, m]; omega
        congr 1
      let e : SubwordEmbedding (toSubword (b :: v)) (toSubword (leftPrefix x N)) :=
        ⟨OrderEmbedding.ofStrictMono g hg_mono, hget⟩
      have hew : embeddingWeight e = n := by
        have h1 := embeddingWeight_add_choose_two e
        have hcast : (∑ k : Fin (b :: v).length, (N - 1 - (e k : ℕ))) =
            ∑ k : Fin (m + 1), (N - 1 - (e (isoZ k) : ℕ)) :=
          (Fintype.sum_equiv isoZ.toEquiv _ _ fun _ ↦ rfl).symm
        have h2 : ∑ k : Fin (b :: v).length, (N - 1 - (e k : ℕ)) =
            ∑ j : Fin (m + 1), (t j : ℕ) := by
          rw [hcast, ← sum_revFin m (fun k ↦ N - 1 - (e (isoZ k) : ℕ))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have heval : (e (isoZ (revFin m j)) : ℕ) = N - 1 - (t j : ℕ) := by
            change (g (isoZ (revFin m j)) : ℕ) = N - 1 - (t j : ℕ)
            dsimp only [g]
            rw [isoZ.symm_apply_apply, revFin_revFin]
          have htj := ht_lt j
          rw [heval]; omega
        rw [h2, hsum] at h1
        have hc : (b :: v).length.choose 2 = (m + 1).choose 2 := rfl
        omega
      exact ⟨e, hew⟩
    refine Fintype.card_congr ⟨to12, to21, ?_, ?_⟩
    · rintro ⟨e, hew⟩; ext1; ext k
      have hk : (e k : ℕ) < N := by simpa [N, length_leftPrefix] using (e k).isLt
      change N - 1 - (N - 1 - (e (isoZ (revFin m (revFin m (isoZ.symm k)))) : ℕ)) = (e k : ℕ)
      rw [revFin_revFin, isoZ.apply_symm_apply]; omega
    · rintro ⟨t, hmatch, hsum⟩; ext1; ext j
      have hj : (t j : ℕ) < N := orderEmbedding_val_lt_of_sum_eq t hsum j
      change N - 1 - (N - 1 - (t (revFin m (isoZ.symm (isoZ (revFin m j)))) : ℕ)) = (t j : ℕ)
      rw [isoZ.symm_apply_apply, revFin_revFin]; omega
  have h23 : Fintype.card E₂ = Fintype.card E₃ := by
    let to23 : E₂ → E₃ := fun x₂ ↦
      ⟨isoR.symm.toOrderEmbedding.trans x₂.1, fun j ↦ by simpa using x₂.2.1 (isoR.symm j), by
        simpa [m] using (Fintype.sum_equiv isoR.toEquiv (fun i ↦ (x₂.1 i : ℕ))
          (fun j ↦ (x₂.1 (isoR.symm j) : ℕ)) fun i ↦ by simp).symm.trans x₂.2.2⟩
    let to32 : E₃ → E₂ := fun x₃ ↦
      ⟨isoR.toOrderEmbedding.trans x₃.1, fun j ↦ by simpa using x₃.2.1 (isoR j), by
        simpa [m] using (Fintype.sum_equiv isoR.toEquiv (fun i ↦ (x₃.1 (isoR i) : ℕ))
          (fun j ↦ (x₃.1 j : ℕ)) fun _ ↦ rfl).trans x₃.2.2⟩
    refine Fintype.card_congr ⟨to23, to32, ?_, ?_⟩
    · intro x₂; ext1; ext j; simp [to23, to32]
    · intro x₃; ext1; ext j; simp [to23, to32]
  exact h12.trans h23

/-- Exact combinatorial identity expressing $[q^n]\mathfrak{s}_{\mathbf{x}, z}$ as the number of
strictly increasing subword occurrences of $\widetilde{z}$ in $\mathbf{x}$ whose $0$-indexed
positions sum to $n + \binom{|z|}{2}$. -/
theorem coeff_qBinSeries_eq_orderedSumCount {α : Type*} [DecidableEq α] (x : ℕ → α)
    (z : List α) (n : ℕ) :
    PowerSeries.coeff n (qBinSeries x z) =
      Computability.orderedSumCount x z.reverse (n + z.length.choose 2) := by
  cases z with
  | nil =>
    simp [Computability.orderedSumCount_nil, PowerSeries.coeff_one]
  | cons b v =>
    rw [coeff_qBinSeries, coeff_qBinomial_eq_card_embeddingWeight]
    exact card_subwordEmbedding_cons_eq_orderedSumCount x b v n

/-- Explicit two-letter specialization of `coeff_qBinSeries_eq_orderedSumCount`:
$[q^n]\mathfrak{s}_{\mathbf{x}, ab}$ counts pairs $(i, j)$ with $i < j$, $x_i = b$, $x_j = a$,
and $i + j = n + 1$. -/
theorem coeff_qBinSeries_pair {α : Type*} [DecidableEq α] (x : ℕ → α) (a b : α) (n : ℕ) :
    PowerSeries.coeff n (qBinSeries x [a, b]) =
      Fintype.card { p : Fin (n + 2) × Fin (n + 2) //
        (p.1 : ℕ) < p.2 ∧ x p.1 = b ∧ x p.2 = a ∧ (p.1 : ℕ) + p.2 = n + 1 } := by
  rw [coeff_qBinSeries_eq_orderedSumCount, Computability.orderedSumCount_def,
    List.reverse_cons, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
  simp only [List.length_cons, List.length_nil]
  refine Fintype.card_congr
    { toFun := fun ⟨e, hmatch, hsum⟩ ↦
        ⟨(e 0, e 1), e.strictMono (by decide), hmatch 0, hmatch 1,
          by simpa [Fin.sum_univ_two] using hsum⟩
      invFun := fun ⟨p, hlt, hp1, hp2, hsum⟩ ↦
        let f : Fin 2 → Fin (n + 2) := fun j ↦ if j = 0 then p.1 else p.2
        have hf : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hlt
        ⟨OrderEmbedding.ofStrictMono f hf,
          fun j ↦ by
            fin_cases j
            · exact show x (f 0 : ℕ) = b by simpa [f] using hp1
            · exact show x (f 1 : ℕ) = a by simpa [f] using hp2,
          by change (f 0 : ℕ) + (f 1 : ℕ) = n + 1; simpa [f] using hsum⟩
      left_inv := fun ⟨e, _⟩ ↦ by ext1; exact RelEmbedding.ext fun j ↦ by fin_cases j <;> rfl
      right_inv := fun ⟨p, _⟩ ↦ by ext <;> rfl }

/-- For the Thue–Morse sequence $\mathbf{t}$ and $z = 00$ (`[false, false]`),
$[q^n]\mathfrak{s}_{\mathbf{t}, 00}$ counts evil pairs $(i, j)$ with $i < j$,
$t_i = t_j = 0$, and $i + j = n + 1$. -/
theorem coeff_qBinSeries_thueMorse_false_false (n : ℕ) :
    PowerSeries.coeff n (qBinSeries TauCeti.thueMorse [false, false]) =
      Fintype.card { p : Fin (n + 2) × Fin (n + 2) //
        (p.1 : ℕ) < p.2 ∧ TauCeti.thueMorse p.1 = false ∧ TauCeti.thueMorse p.2 = false ∧
          (p.1 : ℕ) + p.2 = n + 1 } :=
  coeff_qBinSeries_pair TauCeti.thueMorse false false n

/-- For the Thue–Morse sequence $\mathbf{t}$ and $z = 11$ (`[true, true]`),
$[q^n]\mathfrak{s}_{\mathbf{t}, 11}$ counts odious pairs $(i, j)$ with $i < j$,
$t_i = t_j = 1$, and $i + j = n + 1$ (OEIS A133009 shifted by $1$). -/
theorem coeff_qBinSeries_thueMorse_true_true (n : ℕ) :
    PowerSeries.coeff n (qBinSeries TauCeti.thueMorse [true, true]) =
      Fintype.card { p : Fin (n + 2) × Fin (n + 2) //
        (p.1 : ℕ) < p.2 ∧ TauCeti.thueMorse p.1 = true ∧ TauCeti.thueMorse p.2 = true ∧
          (p.1 : ℕ) + p.2 = n + 1 } :=
  coeff_qBinSeries_pair TauCeti.thueMorse true true n

private lemma coeff_qBinSeries_pair_eq_card_filter {α : Type*} [DecidableEq α] (x : ℕ → α)
    (a b : α) (n : ℕ) :
    PowerSeries.coeff n (qBinSeries x [a, b]) =
      ((Finset.range (n + 2)).filter fun i ↦
        i < n + 1 - i ∧ x i = b ∧ x (n + 1 - i) = a).card := by
  rw [coeff_qBinSeries_pair, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨p, hlt, hp1, hp2, hsum⟩ ↦
        ⟨(p.1 : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.1.isLt, by omega,
          by simpa using hp1, by rw [show n + 1 - (p.1 : ℕ) = p.2 by omega]; exact hp2⟩⟩
      invFun := fun ⟨i, hi⟩ ↦
        let h := Finset.mem_filter.mp hi
        ⟨(⟨i, Finset.mem_range.mp h.1⟩, ⟨n + 1 - i, by omega⟩),
          by simp [h.2.1], h.2.2.1, h.2.2.2, by dsimp; omega⟩
      left_inv := fun ⟨p, _, _, _, hsum⟩ ↦ by ext <;> dsimp; omega
      right_inv := fun ⟨i, _⟩ ↦ rfl }

private def thueMorsePrefix11 (i : ℕ) : Bool :=
  ([false, true, true, false, true, false, false, true, true, false, false] : List Bool).getD
    i false

private lemma thueMorse_eq_prefix11_fin (i : Fin 11) :
    TauCeti.thueMorse (i : ℕ) = thueMorsePrefix11 (i : ℕ) := by
  have h2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_mul 1
  have h3 : TauCeti.thueMorse 3 = false := by simpa [h2] using TauCeti.thueMorse_two_mul_add_one 1
  have h4 : TauCeti.thueMorse 4 = true := by simpa [h2] using TauCeti.thueMorse_two_mul 2
  have h5 : TauCeti.thueMorse 5 = false := by simpa [h2] using TauCeti.thueMorse_two_mul_add_one 2
  have h6 : TauCeti.thueMorse 6 = false := by simpa [h3] using TauCeti.thueMorse_two_mul 3
  have h7 : TauCeti.thueMorse 7 = true := by simpa [h3] using TauCeti.thueMorse_two_mul_add_one 3
  have h8 : TauCeti.thueMorse 8 = true := by simpa [h4] using TauCeti.thueMorse_two_mul 4
  have h9 : TauCeti.thueMorse 9 = false := by simpa [h4] using TauCeti.thueMorse_two_mul_add_one 4
  have h10 : TauCeti.thueMorse 10 = false := by simpa [h5] using TauCeti.thueMorse_two_mul 5
  fin_cases i <;> simp [thueMorsePrefix11, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private lemma thueMorse_eq_prefix11 {i : ℕ} (hi : i < 11) :
    TauCeti.thueMorse i = thueMorsePrefix11 i :=
  thueMorse_eq_prefix11_fin ⟨i, hi⟩

private lemma card_filter_thueMorse_eq {a b : Bool} {n : ℕ} (hn : n < 10) :
    ((Finset.range (n + 2)).filter fun i ↦
        i < n + 1 - i ∧ TauCeti.thueMorse i = b ∧ TauCeti.thueMorse (n + 1 - i) = a).card =
      ((Finset.range (n + 2)).filter fun i ↦
        i < n + 1 - i ∧ thueMorsePrefix11 i = b ∧ thueMorsePrefix11 (n + 1 - i) = a).card := by
  refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)
  have hi' : i < n + 2 := Finset.mem_range.mp hi
  rw [thueMorse_eq_prefix11 (by omega), thueMorse_eq_prefix11 (by omega)]

/-- Verification of the first ten coefficients `0, 0, 1, 0, 1, 1, 0, 1, 2, 1`
($q^2 + q^4 + q^5 + q^7 + 2q^8 + q^9 + \cdots$) of $\mathfrak{s}_{\mathbf{t}, 00}$. -/
theorem coeff_qBinSeries_thueMorse_false_false_first_ten :
    List.ofFn (fun n : Fin 10 ↦
        PowerSeries.coeff (n : ℕ) (qBinSeries TauCeti.thueMorse [false, false])) =
      [0, 0, 1, 0, 1, 1, 0, 1, 2, 1] := by
  have hfn :
      (fun n : Fin 10 ↦
          PowerSeries.coeff (n : ℕ) (qBinSeries TauCeti.thueMorse [false, false])) =
        fun n : Fin 10 ↦ ((Finset.range ((n : ℕ) + 2)).filter fun i ↦ i < (n : ℕ) + 1 - i ∧
          thueMorsePrefix11 i = false ∧ thueMorsePrefix11 ((n : ℕ) + 1 - i) = false).card := by
    ext n; rw [coeff_qBinSeries_pair_eq_card_filter, card_filter_thueMorse_eq n.isLt]
  rw [hfn]; decide

/-- Witness value from OEIS A133009: $c(3) = 1$, corresponding to the unique odious pair $(1, 2)$
with $1 + 2 = 3$, gives $[q^2]\mathfrak{s}_{\mathbf{t}, 11} = 1$. -/
theorem coeff_qBinSeries_thueMorse_true_true_two :
    PowerSeries.coeff 2 (qBinSeries TauCeti.thueMorse [true, true]) = 1 := by
  rw [coeff_qBinSeries_pair_eq_card_filter, card_filter_thueMorse_eq (by decide)]; decide

end SubwordSumAndThueMorse

/-! ### $k$-Regularity and polynomial growth -/

section RegularityAndGrowth

/-- If $\mathbf{x}$ is $k$-automatic (`[NeZero k]`), then for every finite word $z$, the
coefficient sequence $n \mapsto ([q^n]\mathfrak{s}_{\mathbf{x}, z} : \mathbb{Z})$ is
$k$-regular over $\mathbb{Z}$. -/
theorem isRegularSequence_coeff_qBinSeries {k : ℕ} [NeZero k] {α : Type*} [DecidableEq α]
    {x : ℕ → α} (hx : TauCeti.IsAutomatic k x) (z : List α) :
    Computability.IsRegularSequence k ℤ fun n ↦ ((qBinSeries x z).coeff n : ℤ) := by
  have hfn : (fun n ↦ ((qBinSeries x z).coeff n : ℤ)) =
      fun n ↦ (Computability.orderedSumCount x z.reverse (n + z.length.choose 2) : ℤ) := by
    ext n; rw [coeff_qBinSeries_eq_orderedSumCount]
  rw [hfn]
  exact (Computability.isRegularSequence_orderedSumCount hx z.reverse).comp_add_right
    (z.length.choose 2)

/-- Instantiation of `isRegularSequence_coeff_qBinSeries` for the $2$-automatic Thue–Morse
sequence `TauCeti.thueMorse` and any word $z$. -/
theorem isRegularSequence_coeff_qBinSeries_thueMorse (z : List Bool) :
    Computability.IsRegularSequence 2 ℤ fun n ↦ ((qBinSeries TauCeti.thueMorse z).coeff n : ℤ) :=
  isRegularSequence_coeff_qBinSeries TauCeti.isAutomatic_thueMorse z

/-- Elementary polynomial upper bound $[q^n]\mathfrak{s}_{\mathbf{x}, z} \le (n + |z|)^{|z|}$
holding unconditionally for every left-infinite word $\mathbf{x}$ and word $z$. -/
theorem coeff_qBinSeries_le {α : Type*} [DecidableEq α] (x : ℕ → α) (z : List α) (n : ℕ) :
    PowerSeries.coeff n (qBinSeries x z) ≤ (n + z.length) ^ z.length := by
  classical
  rw [coeff_qBinSeries, coeff_qBinomial_eq_card_embeddingWeight]
  let ι : SubwordEmbedding (toSubword z) (toSubword (leftPrefix x (n + z.length))) →
      (Fin z.length → Fin (n + z.length)) :=
    fun e j ↦ Fin.cast (length_leftPrefix x (n + z.length)) (e j)
  have hι : Function.Injective ι := fun e₁ e₂ h ↦ by
    ext j; simpa [ι] using congrArg Fin.val (congrFun h j)
  have h1 :
      Fintype.card { e : SubwordEmbedding (toSubword z) (toSubword (leftPrefix x (n + z.length))) //
          embeddingWeight e = n } ≤
        Fintype.card (Fin z.length → Fin (n + z.length)) :=
    (Fintype.card_subtype_le _).trans (Fintype.card_le_of_injective ι hι)
  simpa [Fintype.card_fun] using h1

/-- Polynomial growth of the coefficients of $\mathfrak{s}_{\mathbf{x}, z}$ when $\mathbf{x}$ is
$k$-automatic: there exists $\alpha > 0$ such that
$[q^n]\mathfrak{s}_{\mathbf{x}, z} = O(n^\alpha)$. -/
theorem isBigO_coeff_qBinSeries_of_isAutomatic {k : ℕ} [NeZero k] {α : Type*} [DecidableEq α]
    {x : ℕ → α} (hx : TauCeti.IsAutomatic k x) (z : List α) :
    ∃ α_exp : ℝ, 0 < α_exp ∧
      (fun n : ℕ ↦ ((qBinSeries x z).coeff n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ α_exp := by
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by have := NeZero.ne k; omega
  · let α_exp : ℝ := max (z.length : ℝ) 1
    refine ⟨α_exp, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ z.length) ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max 1 z.length)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnz : z.length ≤ n := le_trans (le_max_right _ _) hn
    have hnat : PowerSeries.coeff n (qBinSeries x z) ≤ (2 * n) ^ z.length :=
      (coeff_qBinSeries_le x z n).trans (Nat.pow_le_pow_left (by omega) z.length)
    have hreal : ((qBinSeries x z).coeff n : ℝ) ≤
        ((2 : ℝ) ^ z.length) * (n : ℝ) ^ (z.length : ℝ) := by
      have hcast : ((PowerSeries.coeff n (qBinSeries x z) : ℕ) : ℝ) ≤
          (((2 * n) ^ z.length : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [mul_pow, Real.rpow_natCast] using hcast
    have hrpow : (n : ℝ) ^ (z.length : ℝ) ≤ (n : ℝ) ^ α_exp :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_max_left _ _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α_exp)]
    exact hreal.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  · simpa using (isRegularSequence_coeff_qBinSeries hx z).isBigO_rpow_int hk

end RegularityAndGrowth

/-! ### Left-infinite periodic words $\mathbf{u} = \cdots uuu$ -/

section PeriodicLeftWord

/-- Left-infinite periodic word $\mathbf{u} = \cdots uuu$ generated by a non-empty finite word
`u`, reading `u` repeatedly from right to left so that `leftPrefix (periodicLeftWord u hu) |u| = u`.
-/
def periodicLeftWord {α : Type*} (u : List α) (hu : u ≠ []) (n : ℕ) : α :=
  u[u.length - 1 - n % u.length]'(by
    have hlt : n % u.length < u.length := Nat.mod_lt n (List.length_pos_iff.mpr hu)
    omega)

lemma periodicLeftWord_def {α : Type*} (u : List α) (hu : u ≠ []) (n : ℕ) :
    periodicLeftWord u hu n =
      u[u.length - 1 - n % u.length]'(by
        have hlt : n % u.length < u.length := Nat.mod_lt n (List.length_pos_iff.mpr hu)
        omega) := rfl

@[simp, grind =]
lemma periodicLeftWord_add_length {α : Type*} (u : List α) (hu : u ≠ []) (n : ℕ) :
    periodicLeftWord u hu (n + u.length) = periodicLeftWord u hu n := by
  simp [periodicLeftWord_def, Nat.add_mod_right]

/-- The left-infinite periodic word $\mathbf{u} = \cdots uuu$ is $k$-automatic in every nonzero
base $k$. -/
theorem isAutomatic_periodicLeftWord {k : ℕ} [NeZero k] {α : Type*} (u : List α) (hu : u ≠ []) :
    TauCeti.IsAutomatic k (periodicLeftWord u hu) :=
  TauCeti.isAutomatic_of_eventually_periodic (N := 0) (p := u.length)
    (List.length_pos_iff.mpr hu) fun n _ ↦ periodicLeftWord_add_length u hu n

/-- For every non-empty word $u$, finite word $z$, and nonzero base $k$, the coefficient sequence
of $\mathfrak{s}_{\mathbf{u}, z}$ is $k$-regular over $\mathbb{Z}$. -/
theorem isRegularSequence_coeff_qBinSeries_periodicLeftWord {k : ℕ} [NeZero k]
    {α : Type*} [DecidableEq α] (u : List α) (hu : u ≠ []) (z : List α) :
    Computability.IsRegularSequence k ℤ
      fun n ↦ ((qBinSeries (periodicLeftWord u hu) z).coeff n : ℤ) :=
  isRegularSequence_coeff_qBinSeries (isAutomatic_periodicLeftWord u hu) z

/-- The length-$(m |u|)$ prefix of $\mathbf{u} = \cdots uuu$ equals $u^m$
(`(List.replicate m u).flatten`). -/
@[simp, grind =]
theorem leftPrefix_periodicLeftWord_mul {α : Type*} (u : List α) (hu : u ≠ []) (m : ℕ) :
    leftPrefix (periodicLeftWord u hu) (m * u.length) = (List.replicate m u).flatten := by
  have hlen_pos : 0 < u.length := List.length_pos_iff.mpr hu
  apply List.ext_getElem
  · simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  · intro i hi₁ hi₂
    rw [getElem_leftPrefix, periodicLeftWord_def]
    have hi : i < m * u.length := by simpa using hi₁
    have hrem_lt : i % u.length < u.length := Nat.mod_lt i hlen_pos
    have hq_lt : i / u.length < m := (Nat.div_lt_iff_lt_mul hlen_pos).mpr hi
    have hmod_eq : (m * u.length - 1 - i) % u.length = u.length - 1 - i % u.length := by
      have hdecomp : m * u.length - 1 - i =
          u.length * (m - 1 - i / u.length) + (u.length - 1 - i % u.length) := by
        have hdiv : u.length * (i / u.length) + i % u.length = i := Nat.div_add_mod i u.length
        have hsub : (m - 1 - i / u.length) + (i / u.length + 1) = m := by omega
        have hmul : u.length * ((m - 1 - i / u.length) + (i / u.length + 1)) = m * u.length := by
          rw [hsub, mul_comm]
        rw [Nat.mul_add, Nat.mul_add, mul_one] at hmul
        omega
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hidx : u.length - 1 - (m * u.length - 1 - i) % u.length = i % u.length := by
      rw [hmod_eq]; omega
    simp only [hidx]
    have hflat : ∀ (k : ℕ) (j : ℕ) (hj : j < k * u.length),
        ((List.replicate k u).flatten)[j]'(by
          simp [List.length_flatten, List.map_replicate, List.sum_replicate, hj]) =
          u[j % u.length]'(Nat.mod_lt j hlen_pos) := by
      intro k
      induction k with
      | zero => intro j hj; simp at hj
      | succ k ih =>
        intro j hj
        simp only [List.replicate_succ, List.flatten_cons]
        by_cases hju : j < u.length
        · rw [List.getElem_append_left hju]
          congr 1
          exact (Nat.mod_eq_of_lt hju).symm
        · have hge : u.length ≤ j := Nat.not_lt.mp hju
          rw [List.getElem_append_right hge]
          have hj' : j - u.length < k * u.length := by
            have : (k + 1) * u.length = k * u.length + u.length := by ring
            omega
          rw [ih (j - u.length) hj']
          congr 1
          have hjeq : j = (j - u.length) + u.length := by omega
          conv_rhs => rw [hjeq, Nat.add_mod_right]
    exact (hflat m i hi).symm

/-- At $m = 1$, the length-$|u|$ prefix of $\mathbf{u} = \cdots uuu$ is $u$. -/
@[simp, grind =]
lemma leftPrefix_periodicLeftWord_length {α : Type*} (u : List α) (hu : u ≠ []) :
    leftPrefix (periodicLeftWord u hu) u.length = u := by
  simpa using leftPrefix_periodicLeftWord_mul u hu 1

end PeriodicLeftWord

end Papers.arxiv_2402_05657
