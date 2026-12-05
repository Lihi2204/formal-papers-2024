module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven W. Su, "Special Stable Matrices and
   Their Non-square Counterpart", arXiv:2401.00367, https://arxiv.org/abs/2401.00367. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00367.Defs
public import Papers.arxiv_2401_00367.SquareTheory

import Mathlib.Algebra.BigOperators.Pi

/-!
# Non-Square Stability Theory for Block-Partitioned Matrices

Formalization of the non-square matrix stability results from Steven W. Su's preprint
*Special Stable Matrices and Their Non-square Counterpart* (`arXiv:2401.00367`):

1. **Card-betting payoff combinatorics and product-weight marginalization**: explicit product
   formula (`cardBettingPayoff`) and uniqueness (`eq_cardBettingPayoff_of_conditions`) for the
   coordinate-ratio payoff system, recorded marginal payoffs (`cardRecordedPayoff`,
   `cardRecordedPayoff_ratio`, `cardRecordedPayoff_div_eq`), and the product-weight marginal
   identity for squared matrices (`sum_prod_smul_squaredMatrix_apply`).
2. **Simultaneous Volterra–Lyapunov stability implies non-square D-stability**: convexity of
   Volterra–Lyapunov stability under common diagonal scaling (`isVolterraLyapunovStable_sum_smul`),
   the implication from simultaneous Volterra–Lyapunov stability to the non-square D-stability
   condition (`IsSimultaneousVolterraLyapunovStable.isNonSquareDStable`,
   `IsSimultaneousVolterraLyapunovStable.exists_isNonSquareDStable`), and the corresponding result
   for simultaneous positive diagonally balanced dominant matrices
   (`IsSimultaneousPosDiagBalancedDominant.isNonSquareDStable`). Our proof constructs normalized
   convex product weights `w i r` with `0 ≤ w i r` and `∑ r, w i r = 1` (using a fallback weight on
   inactive channels and dividing by the block sum `S i > 0` on active channels), avoiding the
   zero-entry division ambiguity on inactive or zero-first-channel inputs.
3. **Normal squared-matrix families**: every non-square matrix whose `m`-order squared matrices
   are normal and positive stable (or D-stable) satisfies the non-square D-stability condition
   (`theorem2_normal_isPosStable`, `theorem2_normal_isDStable`). Because normality together with
   positive stability already yields simultaneous Volterra–Lyapunov stability with identity scaling,
   no off-diagonal sign condition is needed, strictly generalizing the intersection statement in the
   source preprint.
4. **Single redundant input channel**: if at most one output group has `p i₀ > 1` inputs while
   all remaining groups satisfy `p i = 1`, individual Volterra–Lyapunov stability implies the
   non-square D-stability condition (`singleRedundantChannel_isNonSquareDStable`,
   `singleRedundantChannel_conjecture_holds`), settling Conjecture 1 in the single-redundant-channel
   regime as well as for `m = 1` (`conjecture1_of_m_eq_one`) and square partitions `∀ i, p i = 1`
   (`conjecture1_of_all_p_eq_one`).

## Main declarations

* `Papers.«arxiv-2401.00367».cardBettingPayoff`,
  `Papers.«arxiv-2401.00367».cardBettingPayoff_pos`,
  `Papers.«arxiv-2401.00367».cardBettingPayoff_zero`,
  `Papers.«arxiv-2401.00367».cardBettingPayoff_update`,
  `Papers.«arxiv-2401.00367».eq_cardBettingPayoff_of_conditions`.
* `Papers.«arxiv-2401.00367».cardRecordedPayoff`,
  `Papers.«arxiv-2401.00367».cardRecordedPayoff_ratio`,
  `Papers.«arxiv-2401.00367».cardRecordedPayoff_div_eq`,
  `Papers.«arxiv-2401.00367».sum_prod_smul_squaredMatrix_apply`.
* `Papers.«arxiv-2401.00367».isVolterraLyapunovStable_sum_smul`,
  `Papers.«arxiv-2401.00367».IsSimultaneousVolterraLyapunovStable.isNonSquareDStable`,
  `Papers.«arxiv-2401.00367».IsSimultaneousVolterraLyapunovStable.exists_isNonSquareDStable`,
  `Papers.«arxiv-2401.00367».IsSimultaneousPosDiagBalancedDominant.isNonSquareDStable`.
* `Papers.«arxiv-2401.00367».theorem2_normal_isPosStable`,
  `Papers.«arxiv-2401.00367».theorem2_normal_isPosStable_exists`,
  `Papers.«arxiv-2401.00367».theorem2_normal_isDStable`,
  `Papers.«arxiv-2401.00367».theorem2_normal_isDStable_exists`.
* `Papers.«arxiv-2401.00367».singleRedundantChannel_isNonSquareDStable`,
  `Papers.«arxiv-2401.00367».singleRedundantChannel_conjecture_holds`,
  `Papers.«arxiv-2401.00367».conjecture1_of_m_eq_one`,
  `Papers.«arxiv-2401.00367».conjecture1_of_all_p_eq_one`.

## Source correspondence

* `VO2.tex`:
  - Lemma 2 (`\label{pailiezuhe_Lemma}`, lines 280–318): `cardBettingPayoff` through
    `sum_prod_smul_squaredMatrix_apply`.
  - Note 1 and Lemma 3 (`\label{simul_lemma22a}`, lines 273–275 and 323–404):
    `isVolterraLyapunovStable_sum_smul` through
    `IsSimultaneousPosDiagBalancedDominant.isNonSquareDStable`.
  - Theorem 2 (`\label{mainreslt}`, lines 446–457): generalized (without off-diagonal sign
    hypotheses) in `theorem2_normal_isPosStable` through `theorem2_normal_isDStable_exists`.
  - Note after Conjecture 1 (lines 470–472): `singleRedundantChannel_isNonSquareDStable` through
    `conjecture1_of_all_p_eq_one`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2401_00367

/-! ### 1. Card-Betting Payoff Combinatorics and Marginalization -/

section CardBetting

/-- Product payoff for a choice `ζ : ∀ i : Fin m, Fin (p i)` of one card per group with
per-group card ratios `κ i : Fin (p i) → ℝ`. -/
def cardBettingPayoff {m : ℕ} (p : Fin m → ℕ) (κ : ∀ i : Fin m, Fin (p i) → ℝ)
    (ζ : ∀ i : Fin m, Fin (p i)) : ℝ :=
  ∏ i : Fin m, κ i (ζ i)

/-- Definitional unfolding of `cardBettingPayoff`. -/
theorem cardBettingPayoff_def {m : ℕ} (p : Fin m → ℕ) (κ : ∀ i : Fin m, Fin (p i) → ℝ) :
    cardBettingPayoff p κ = fun ζ ↦ ∏ i : Fin m, κ i (ζ i) := rfl

/-- Evaluation of `cardBettingPayoff`. -/
@[simp, grind =]
theorem cardBettingPayoff_apply {m : ℕ} (p : Fin m → ℕ) (κ : ∀ i : Fin m, Fin (p i) → ℝ)
    (ζ : ∀ i : Fin m, Fin (p i)) :
    cardBettingPayoff p κ ζ = ∏ i : Fin m, κ i (ζ i) := rfl

/-- Positivity of `cardBettingPayoff` when all ratios `κ i r` are strictly positive. -/
theorem cardBettingPayoff_pos {m : ℕ} {p : Fin m → ℕ} {κ : ∀ i : Fin m, Fin (p i) → ℝ}
    (hκ : ∀ i r, 0 < κ i r) (ζ : ∀ i : Fin m, Fin (p i)) :
    0 < cardBettingPayoff p κ ζ :=
  Finset.prod_pos fun i _ ↦ hκ i (ζ i)

/-- Normalization of `cardBettingPayoff` at the baseline tuple `(0, ..., 0)` when
`κ i 0 = 1` for every `i`. -/
theorem cardBettingPayoff_zero {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    {κ : ∀ i : Fin m, Fin (p i) → ℝ} (hκ₀ : ∀ i, κ i ⟨0, hp i⟩ = 1) :
    cardBettingPayoff p κ (fun i ↦ ⟨0, hp i⟩) = 1 := by
  simp [hκ₀]

/-- Single-coordinate ratio recurrence satisfied by `cardBettingPayoff` when `κ i 0 = 1` for
every `i`. -/
theorem cardBettingPayoff_update {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    {κ : ∀ i : Fin m, Fin (p i) → ℝ} (hκ₀ : ∀ i, κ i ⟨0, hp i⟩ = 1)
    (ζ : ∀ i : Fin m, Fin (p i)) (i : Fin m) (j : Fin (p i)) :
    cardBettingPayoff p κ (Function.update ζ i j) =
      cardBettingPayoff p κ (Function.update ζ i ⟨0, hp i⟩) * κ i j := by
  simp only [cardBettingPayoff_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ κ l (Function.update ζ i j l))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ κ l (Function.update ζ i ⟨0, hp i⟩ l))
      (Finset.mem_univ i)]
  have hprod :
      ∏ l ∈ Finset.univ.erase i, κ l (Function.update ζ i j l) =
        ∏ l ∈ Finset.univ.erase i, κ l (Function.update ζ i ⟨0, hp i⟩ l) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hne : l ≠ i := (Finset.mem_erase.mp hl).1
    simp [Function.update_of_ne hne]
  rw [Function.update_self, Function.update_self, hκ₀ i, one_mul, hprod, mul_comm]

/-- Uniqueness of any payoff assignment `γ` satisfying the baseline normalization and the
single-coordinate ratio recurrence: it coincides identically with `cardBettingPayoff`. -/
theorem eq_cardBettingPayoff_of_conditions {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    {κ : ∀ i : Fin m, Fin (p i) → ℝ} {γ : (∀ i : Fin m, Fin (p i)) → ℝ}
    (hγ₀ : γ (fun i ↦ ⟨0, hp i⟩) = 1)
    (hγ_upd : ∀ (ζ : ∀ i : Fin m, Fin (p i)) (i : Fin m) (j : Fin (p i)),
      γ (Function.update ζ i j) = γ (Function.update ζ i ⟨0, hp i⟩) * κ i j)
    (ζ : ∀ i : Fin m, Fin (p i)) :
    γ ζ = cardBettingPayoff p κ ζ := by
  classical
  have hind : ∀ s : Finset (Fin m),
      γ (fun i ↦ if i ∈ s then ζ i else ⟨0, hp i⟩) = ∏ i ∈ s, κ i (ζ i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using hγ₀
    · intro a s ha ih
      let ζs : ∀ i : Fin m, Fin (p i) := fun i ↦ if i ∈ s then ζ i else ⟨0, hp i⟩
      have hupd_ins : Function.update ζs a (ζ a) =
          fun i ↦ if i ∈ insert a s then ζ i else ⟨0, hp i⟩ := by
        ext i
        by_cases hi : i = a
        · subst hi
          simp [ζs]
        · simp [ζs, hi]
      have hupd_zero : Function.update ζs a ⟨0, hp a⟩ = ζs := by
        ext i
        by_cases hi : i = a
        · subst hi
          simp [ζs, ha]
        · simp [ζs, Function.update_of_ne hi]
      rw [← hupd_ins, hγ_upd ζs a (ζ a), hupd_zero, ih, Finset.prod_insert ha, mul_comm]
  simpa [cardBettingPayoff_apply] using hind Finset.univ

/-- Average recorded payoff allocated to card `j` of group `k` across all combinations `ζ`
containing card `j` at coordinate `k`. -/
noncomputable def cardRecordedPayoff (m : ℕ) (p : Fin m → ℕ)
    (γ : (∀ i : Fin m, Fin (p i)) → ℝ) (k : Fin m) (j : Fin (p k)) : ℝ :=
  (1 / (m : ℝ)) * ∑ ζ : (∀ i : Fin m, Fin (p i)), if ζ k = j then γ ζ else 0

/-- Definitional unfolding of `cardRecordedPayoff`. -/
theorem cardRecordedPayoff_def (m : ℕ) (p : Fin m → ℕ) (γ : (∀ i : Fin m, Fin (p i)) → ℝ)
    (k : Fin m) (j : Fin (p k)) :
    cardRecordedPayoff m p γ k j =
      (1 / (m : ℝ)) * ∑ ζ : (∀ i : Fin m, Fin (p i)), if ζ k = j then γ ζ else 0 := rfl

/-- Positivity of the recorded marginal payoff whenever all group sizes and combination
payoffs are strictly positive. -/
theorem cardRecordedPayoff_pos {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    {γ : (∀ i : Fin m, Fin (p i)) → ℝ} (hγ : ∀ ζ, 0 < γ ζ)
    (k : Fin m) (j : Fin (p k)) :
    0 < cardRecordedPayoff m p γ k j := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hm0 ↦ by
    subst hm0
    exact k.elim0)
  let ζ₀ : ∀ i : Fin m, Fin (p i) := fun i ↦ if h : i = k then h ▸ j else ⟨0, hp i⟩
  have hζ₀k : ζ₀ k = j := by simp [ζ₀]
  have hsum_pos : 0 < ∑ ζ : (∀ i : Fin m, Fin (p i)), if ζ k = j then γ ζ else 0 := by
    refine Finset.sum_pos' (fun ζ _ ↦ ?_) ⟨ζ₀, Finset.mem_univ ζ₀, ?_⟩
    · split_ifs
      · exact (hγ ζ).le
      · exact le_rfl
    · simp [hζ₀k, hγ ζ₀]
  exact mul_pos (one_div_pos.mpr hm_pos) hsum_pos

/-- Marginal ratio preservation: under the coordinate ratio condition, the recorded payoff of
card `j` in group `k` equals `κ k j` times the recorded payoff of card `0` in group `k`. -/
theorem cardRecordedPayoff_ratio {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    {κ : ∀ i : Fin m, Fin (p i) → ℝ} {γ : (∀ i : Fin m, Fin (p i)) → ℝ}
    (hγ_upd : ∀ (ζ : ∀ i : Fin m, Fin (p i)) (i : Fin m) (r : Fin (p i)),
      γ (Function.update ζ i r) = γ (Function.update ζ i ⟨0, hp i⟩) * κ i r)
    (k : Fin m) (j : Fin (p k)) :
    κ k j * cardRecordedPayoff m p γ k ⟨0, hp k⟩ = cardRecordedPayoff m p γ k j := by
  classical
  simp only [cardRecordedPayoff_def, ← Finset.sum_filter]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij (fun ζ ↦ Function.update ζ k j) ?_ ?_ ?_ ?_
  · intro ζ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
  · intro ζ₁ hζ₁ ζ₂ hζ₂ hEq
    dsimp only at hEq
    have h₁ : Function.update ζ₁ k ⟨0, hp k⟩ = ζ₁ := by
      rw [← (Finset.mem_filter.mp hζ₁).2, Function.update_eq_self]
    have h₂ : Function.update ζ₂ k ⟨0, hp k⟩ = ζ₂ := by
      rw [← (Finset.mem_filter.mp hζ₂).2, Function.update_eq_self]
    calc
      ζ₁ = Function.update ζ₁ k ⟨0, hp k⟩ := h₁.symm
      _ = Function.update (Function.update ζ₁ k j) k ⟨0, hp k⟩ := by rw [Function.update_idem]
      _ = Function.update (Function.update ζ₂ k j) k ⟨0, hp k⟩ := by rw [hEq]
      _ = Function.update ζ₂ k ⟨0, hp k⟩ := by rw [Function.update_idem]
      _ = ζ₂ := h₂
  · intro ζ hζ
    have hζk : ζ k = j := (Finset.mem_filter.mp hζ).2
    refine ⟨Function.update ζ k ⟨0, hp k⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
    · dsimp only
      rw [Function.update_idem, ← hζk, Function.update_eq_self]
  · intro ζ hζ
    have hζk : ζ k = ⟨0, hp k⟩ := (Finset.mem_filter.mp hζ).2
    rw [hγ_upd ζ k j, show Function.update ζ k ⟨0, hp k⟩ = ζ by
      rw [← hζk, Function.update_eq_self], mul_comm]

/-- Quotient form of marginal ratio preservation when all combination payoffs are strictly
positive. -/
theorem cardRecordedPayoff_div_eq {m : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    {κ : ∀ i : Fin m, Fin (p i) → ℝ} {γ : (∀ i : Fin m, Fin (p i)) → ℝ}
    (hγ_pos : ∀ ζ, 0 < γ ζ)
    (hγ_upd : ∀ (ζ : ∀ i : Fin m, Fin (p i)) (i : Fin m) (r : Fin (p i)),
      γ (Function.update ζ i r) = γ (Function.update ζ i ⟨0, hp i⟩) * κ i r)
    (k : Fin m) (j : Fin (p k)) :
    cardRecordedPayoff m p γ k j / cardRecordedPayoff m p γ k ⟨0, hp k⟩ = κ k j := by
  have hden : cardRecordedPayoff m p γ k ⟨0, hp k⟩ ≠ 0 :=
    (cardRecordedPayoff_pos hp hγ_pos k ⟨0, hp k⟩).ne'
  exact (div_eq_iff hden).mpr (cardRecordedPayoff_ratio hp hγ_upd k j).symm

/-- Product-weight marginal identity for `squaredMatrix`: when per-group weights `w i` sum to `1`,
the `(row, col)` entry of the `∏ i, w i (ζ i)`-weighted sum of squared matrices collapses to the
`w col`-weighted combination of columns of `A` in block `col`. -/
theorem sum_prod_smul_squaredMatrix_apply {m n : ℕ} {p : Fin m → ℕ} {hsum : ∑ i, p i = n}
    (A : Matrix (Fin m) (Fin n) ℝ) (w : ∀ i : Fin m, Fin (p i) → ℝ)
    (hw : ∀ i, ∑ r : Fin (p i), w i r = 1) (row col : Fin m) :
    (∑ ζ : (∀ i : Fin m, Fin (p i)), (∏ i : Fin m, w i (ζ i)) • squaredMatrix p hsum A ζ)
        row col =
      ∑ r : Fin (p col), w col r * A row (blockEquiv p hsum ⟨col, r⟩) := by
  classical
  let f : ∀ i : Fin m, Fin (p i) → ℝ := fun i r ↦
    if i = col then w i r * A row (blockEquiv p hsum ⟨i, r⟩) else w i r
  have hprod_sum : ∏ i : Fin m, ∑ r : Fin (p i), f i r =
      ∑ r : Fin (p col), w col r * A row (blockEquiv p hsum ⟨col, r⟩) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ r : Fin (p i), f i r)
      (Finset.mem_univ col)]
    have hrest : ∏ i ∈ Finset.univ.erase col, ∑ r : Fin (p i), f i r = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i ≠ col := (Finset.mem_erase.mp hi).1
      simp [f, hne, hw i]
    have hcol_term : ∑ r : Fin (p col), f col r =
        ∑ r : Fin (p col), w col r * A row (blockEquiv p hsum ⟨col, r⟩) := by
      simp [f]
    rw [hcol_term, hrest, mul_one]
  have hterm (ζ : ∀ i : Fin m, Fin (p i)) :
      ∏ i : Fin m, f i (ζ i) =
        (∏ i : Fin m, w i (ζ i)) * A row (blockEquiv p hsum ⟨col, ζ col⟩) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (ζ i)) (Finset.mem_univ col),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ w i (ζ i)) (Finset.mem_univ col)]
    have hrest :
        ∏ i ∈ Finset.univ.erase col, f i (ζ i) =
          ∏ i ∈ Finset.univ.erase col, w i (ζ i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ col := (Finset.mem_erase.mp hi).1
      simp [f, hne]
    simp only [f, ↓reduceIte, hrest]
    ring
  calc
    (∑ ζ : (∀ i : Fin m, Fin (p i)), (∏ i : Fin m, w i (ζ i)) • squaredMatrix p hsum A ζ)
        row col
        = ∑ ζ : (∀ i : Fin m, Fin (p i)),
            (∏ i : Fin m, w i (ζ i)) * A row (blockEquiv p hsum ⟨col, ζ col⟩) := by
          simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, squaredMatrix_apply]
    _ = ∑ ζ : (∀ i : Fin m, Fin (p i)), ∏ i : Fin m, f i (ζ i) := by
          refine Finset.sum_congr rfl fun ζ _ ↦ (hterm ζ).symm
    _ = ∏ i : Fin m, ∑ r : Fin (p i), f i r := (Fintype.prod_sum f).symm
    _ = ∑ r : Fin (p col), w col r * A row (blockEquiv p hsum ⟨col, r⟩) := hprod_sum

end CardBetting

/-! ### 2. Simultaneous Volterra–Lyapunov Stability Implies Non-Square D-Stability -/

section SimultaneousVolterraLyapunov

private lemma posDef_sum_smul {ι κ : Type*} [Finite ι] [Fintype κ]
    {S : κ → Matrix ι ι ℝ} (hS : ∀ ζ, (S ζ).PosDef)
    {γ : κ → ℝ} (hγ_nonneg : ∀ ζ, 0 ≤ γ ζ) (hγ_pos : 0 < ∑ ζ : κ, γ ζ) :
    (∑ ζ : κ, γ ζ • S ζ).PosDef := by
  have := Fintype.ofFinite ι
  classical
  have hH : (∑ ζ : κ, γ ζ • S ζ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      star_trivial]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    have hij : (S ζ)ᴴ i j = S ζ i j := congrArg (fun M ↦ M i j) (hS ζ).isHermitian.eq
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrArg (γ ζ * ·) hij
  obtain ⟨ζ₀, -, hζ₀⟩ : ∃ ζ ∈ Finset.univ, 0 < γ ζ := by
    by_contra h
    push Not at h
    have hle : ∑ ζ : κ, γ ζ ≤ 0 := Finset.sum_nonpos fun ζ hζ ↦ h ζ hζ
    linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hmulVec : (∑ ζ : κ, γ ζ • S ζ) *ᵥ x = fun i ↦ ∑ ζ : κ, γ ζ * (S ζ *ᵥ x) i := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad : star x ⬝ᵥ (∑ ζ : κ, γ ζ • S ζ) *ᵥ x =
      ∑ ζ : κ, γ ζ * (star x ⬝ᵥ S ζ *ᵥ x) := by
    rw [hmulVec]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad]
  refine Finset.sum_pos' (fun ζ _ ↦ ?_) ⟨ζ₀, Finset.mem_univ ζ₀, ?_⟩
  · exact mul_nonneg (hγ_nonneg ζ) ((hS ζ).dotProduct_mulVec_pos hx).le
  · exact mul_pos hζ₀ ((hS ζ₀).dotProduct_mulVec_pos hx)

/-- Nonnegative linear combinations with positive weight sum preserve Volterra–Lyapunov stability
when witnessed by a common positive diagonal scaling `d`. -/
theorem isVolterraLyapunovStable_sum_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : κ → Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hF : ∀ ζ, (F ζ * Matrix.diagonal d + Matrix.diagonal d * (F ζ)ᵀ).PosDef)
    {γ : κ → ℝ} (hγ_nonneg : ∀ ζ, 0 ≤ γ ζ) (hγ_pos : 0 < ∑ ζ : κ, γ ζ) :
    IsVolterraLyapunovStable (∑ ζ : κ, γ ζ • F ζ) := by
  refine ⟨d, hd, ?_⟩
  let M : Matrix ι ι ℝ := ∑ ζ : κ, γ ζ • F ζ
  have hsum : M * Matrix.diagonal d + Matrix.diagonal d * Mᵀ =
      ∑ ζ : κ, γ ζ • (F ζ * Matrix.diagonal d + Matrix.diagonal d * (F ζ)ᵀ) := by
    ext i j
    simp only [M, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    ring
  rw [hsum]
  exact posDef_sum_smul hF hγ_nonneg hγ_pos

private lemma principalSubmatrix_mul_diagonal_mul_blockDiagOnes_eq
    {m n : ℕ} {p : Fin m → ℕ} {hsum : ∑ i, p i = n}
    (A : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (J : Finset (Fin m))
    (M : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ)
    (hcol : ∀ row col : Fin m, col ∈ J →
      M row col * c col =
        ∑ r : Fin (p col), E (blockEquiv p hsum ⟨col, r⟩) * A row (blockEquiv p hsum ⟨col, r⟩)) :
    principalSubmatrix (A * Matrix.diagonal E * blockDiagOnes p hsum) J =
      principalSubmatrix M J * Matrix.diagonal (c ∘ Subtype.val) := by
  ext row col
  simp only [principalSubmatrix_apply, Matrix.mul_diagonal, Function.comp_apply]
  rw [mul_diagonal_mul_blockDiagOnes_apply]
  exact (hcol row.1 col.1 col.2).symm

/-- Every simultaneous Volterra–Lyapunov stable non-square matrix with positive block sizes
satisfies the non-square D-stability condition with uniform block-diagonal gain `blockDiagOnes`. -/
theorem IsSimultaneousVolterraLyapunovStable.isNonSquareDStable
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i) {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSimultaneousVolterraLyapunovStable p hsum A) :
    IsNonSquareDStable p hsum A (blockDiagOnes p hsum) := by
  obtain ⟨d, hd, hpos⟩ := hA
  refine ⟨isBlockDiag_blockDiagOnes p hsum, isEntrywiseNonneg_blockDiagOnes p hsum, ?_⟩
  intro E hE J hJ
  let S : Fin m → ℝ := fun i ↦ ∑ r : Fin (p i), E (blockEquiv p hsum ⟨i, r⟩)
  have hS_pos : ∀ i ∈ J, 0 < S i := by
    intro i hi
    obtain ⟨r₀, hr₀⟩ := hJ.2 i hi
    exact Finset.sum_pos' (fun r _ ↦ hE _) ⟨r₀, Finset.mem_univ r₀, hr₀⟩
  let c : Fin m → ℝ := fun i ↦ if i ∈ J then S i else 1
  have hc_pos : ∀ i, 0 < c i := by
    intro i
    by_cases hi : i ∈ J
    · simpa [c, hi] using hS_pos i hi
    · simp [c, hi]
  let w : ∀ i : Fin m, Fin (p i) → ℝ := fun i r ↦
    if i ∈ J then E (blockEquiv p hsum ⟨i, r⟩) / S i else if r = ⟨0, hp i⟩ then 1 else 0
  have hw_nonneg : ∀ i r, 0 ≤ w i r := by
    intro i r
    by_cases hi : i ∈ J
    · simp only [w, hi, ↓reduceIte]
      exact div_nonneg (hE _) (hS_pos i hi).le
    · simp only [w, hi, ↓reduceIte]
      split_ifs <;> norm_num
  have hw_sum : ∀ i, ∑ r : Fin (p i), w i r = 1 := by
    intro i
    by_cases hi : i ∈ J
    · simp only [w, hi, ↓reduceIte, ← Finset.sum_div]
      exact div_self (hS_pos i hi).ne'
    · simp [w, hi]
  let M : Matrix (Fin m) (Fin m) ℝ :=
    ∑ ζ : (∀ i : Fin m, Fin (p i)), (∏ i : Fin m, w i (ζ i)) • squaredMatrix p hsum A ζ
  have hM : IsVolterraLyapunovStable M := by
    refine isVolterraLyapunovStable_sum_smul hd hpos ?_ ?_
    · intro ζ
      exact Finset.prod_nonneg fun i _ ↦ hw_nonneg i (ζ i)
    · have htot : ∑ ζ : (∀ i : Fin m, Fin (p i)), ∏ i : Fin m, w i (ζ i) = 1 := by
        rw [← Fintype.prod_sum w]
        exact Finset.prod_eq_one fun i _ ↦ hw_sum i
      rw [htot]
      exact one_pos
  have hsub : principalSubmatrix (A * Matrix.diagonal E * blockDiagOnes p hsum) J =
      principalSubmatrix M J * Matrix.diagonal (c ∘ Subtype.val) := by
    refine principalSubmatrix_mul_diagonal_mul_blockDiagOnes_eq A E J M c fun row col hcol ↦ ?_
    dsimp only [M]
    rw [sum_prod_smul_squaredMatrix_apply A w hw_sum row col, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [w, c, hcol, ↓reduceIte]
    have hne : S col ≠ 0 := (hS_pos col hcol).ne'
    calc
      E (blockEquiv p hsum ⟨col, r⟩) / S col * A row (blockEquiv p hsum ⟨col, r⟩) * S col
          = (E (blockEquiv p hsum ⟨col, r⟩) / S col * S col) *
              A row (blockEquiv p hsum ⟨col, r⟩) := by ring
      _ = E (blockEquiv p hsum ⟨col, r⟩) * A row (blockEquiv p hsum ⟨col, r⟩) := by
          rw [div_mul_cancel₀ _ hne]
  rw [hsub]
  exact hM.principalSubmatrix_mul_diagonal_isPosStable J (fun j ↦ hc_pos j.1)

/-- Existence form of non-square D-stability for simultaneous Volterra–Lyapunov stable
non-square matrices. -/
theorem IsSimultaneousVolterraLyapunovStable.exists_isNonSquareDStable
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i) {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSimultaneousVolterraLyapunovStable p hsum A) :
    ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K :=
  ⟨blockDiagOnes p hsum, hA.isNonSquareDStable hp⟩

/-- Every simultaneous positive diagonally balanced dominant non-square matrix with positive block
sizes satisfies the non-square D-stability condition with `blockDiagOnes`. -/
theorem IsSimultaneousPosDiagBalancedDominant.isNonSquareDStable
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i) {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSimultaneousPosDiagBalancedDominant p hsum A) :
    IsNonSquareDStable p hsum A (blockDiagOnes p hsum) :=
  hA.isSimultaneousVolterraLyapunovStable.isNonSquareDStable hp

end SimultaneousVolterraLyapunov

/-! ### 3. Normal Squared-Matrix Families -/

section NormalNonSquare

/-- If every `m`-order squared matrix of `A` is normal and positive stable, then `A` satisfies
the non-square D-stability condition with uniform block-diagonal gain `blockDiagOnes`. -/
theorem theorem2_normal_isPosStable
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i) {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ ζ, IsStarNormal (squaredMatrix p hsum A ζ))
    (hpos : ∀ ζ, IsPosStable (squaredMatrix p hsum A ζ)) :
    IsNonSquareDStable p hsum A (blockDiagOnes p hsum) :=
  IsSimultaneousVolterraLyapunovStable.isNonSquareDStable hp
    (normal_family_isSimultaneousVolterraLyapunovStable hnorm hpos)

/-- Existence of a block-diagonal stabilizing gain `K` when every `m`-order squared matrix of `A`
is normal and positive stable. -/
theorem theorem2_normal_isPosStable_exists
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i) {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ ζ, IsStarNormal (squaredMatrix p hsum A ζ))
    (hpos : ∀ ζ, IsPosStable (squaredMatrix p hsum A ζ)) :
    ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K :=
  ⟨blockDiagOnes p hsum, theorem2_normal_isPosStable hp hnorm hpos⟩

/-- If every `m`-order squared matrix of `A` is normal and D-stable, then `A` satisfies the
non-square D-stability condition with uniform block-diagonal gain `blockDiagOnes`. -/
theorem theorem2_normal_isDStable
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i) {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ ζ, IsStarNormal (squaredMatrix p hsum A ζ))
    (hD : ∀ ζ, IsDStable (squaredMatrix p hsum A ζ)) :
    IsNonSquareDStable p hsum A (blockDiagOnes p hsum) :=
  theorem2_normal_isPosStable hp hnorm (fun ζ ↦ (hD ζ).isPosStable)

/-- Existence of a block-diagonal stabilizing gain `K` when every `m`-order squared matrix of `A`
is normal and D-stable. -/
theorem theorem2_normal_isDStable_exists
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i) {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ ζ, IsStarNormal (squaredMatrix p hsum A ζ))
    (hD : ∀ ζ, IsDStable (squaredMatrix p hsum A ζ)) :
    ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K :=
  ⟨blockDiagOnes p hsum, theorem2_normal_isDStable hp hnorm hD⟩

end NormalNonSquare

/-! ### 4. Single Redundant Input Channel -/

section SingleRedundantChannel

/-- When at most one output group `i₀` has redundant channels (`∀ i ≠ i₀, p i = 1`), individual
Volterra–Lyapunov stability suffices for the non-square D-stability condition with
`blockDiagOnes`. -/
theorem singleRedundantChannel_isNonSquareDStable
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    (hsingle : ∃ i₀ : Fin m, ∀ i ≠ i₀, p i = 1)
    {hsum : ∑ i, p i = n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsIndividualVolterraLyapunovStable p hsum A) :
    IsNonSquareDStable p hsum A (blockDiagOnes p hsum) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hsingle
  let ζ_of (r : Fin (p i₀)) : ∀ i : Fin m, Fin (p i) :=
    fun i ↦ if h : i = i₀ then h ▸ r else ⟨0, hp i⟩
  let M (r : Fin (p i₀)) : Matrix (Fin m) (Fin m) ℝ := squaredMatrix p hsum A (ζ_of r)
  have hζ_i₀ (r : Fin (p i₀)) : ζ_of r i₀ = r := by simp [ζ_of]
  have hζ_ne (r : Fin (p i₀)) {col : Fin m} (hcol : col ≠ i₀) :
      ζ_of r col = ⟨0, hp col⟩ := by
    simp [ζ_of, hcol]
  have hM_ne (r : Fin (p i₀)) (row : Fin m) {col : Fin m} (hcol : col ≠ i₀) :
      M r row col = A row (blockEquiv p hsum ⟨col, ⟨0, hp col⟩⟩) := by
    simp [M, squaredMatrix_apply, hζ_ne r hcol]
  have hM_i₀ (r : Fin (p i₀)) (row : Fin m) :
      M r row i₀ = A row (blockEquiv p hsum ⟨i₀, r⟩) := by
    simp [M, squaredMatrix_apply, hζ_i₀ r]
  choose d hd_pos hM_pos using fun r : Fin (p i₀) ↦ hA (ζ_of r)
  let d' : Fin (p i₀) → Fin m → ℝ := fun r i ↦ d r i / d r i₀
  have hd'_pos : ∀ r i, 0 < d' r i := fun r i ↦ div_pos (hd_pos r i) (hd_pos r i₀)
  have hd'_i₀ : ∀ r, d' r i₀ = 1 := fun r ↦ div_self (hd_pos r i₀).ne'
  have hM_pos' : ∀ r : Fin (p i₀),
      (M r * Matrix.diagonal (d' r) + Matrix.diagonal (d' r) * (M r)ᵀ).PosDef := by
    intro r
    have hdiag_smul : Matrix.diagonal (d' r) = (d r i₀)⁻¹ • Matrix.diagonal (d r) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [d', div_eq_inv_mul]
      · simp [hij]
    have hmat_smul :
        M r * Matrix.diagonal (d' r) + Matrix.diagonal (d' r) * (M r)ᵀ =
          (d r i₀)⁻¹ • (M r * Matrix.diagonal (d r) + Matrix.diagonal (d r) * (M r)ᵀ) := by
      rw [hdiag_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [hmat_smul]
    have hinv : 0 < (d r i₀)⁻¹ := inv_pos.mpr (hd_pos r i₀)
    simpa using posDef_sum_smul (κ := Unit) (fun _ ↦ hM_pos r) (fun _ ↦ hinv.le)
      (by simpa using hinv)
  refine ⟨isBlockDiag_blockDiagOnes p hsum, isEntrywiseNonneg_blockDiagOnes p hsum, ?_⟩
  intro E hE J hJ
  let S : Fin m → ℝ := fun i ↦ ∑ r : Fin (p i), E (blockEquiv p hsum ⟨i, r⟩)
  have hS_pos : ∀ i ∈ J, 0 < S i := by
    intro i hi
    obtain ⟨r₀, hr₀⟩ := hJ.2 i hi
    exact Finset.sum_pos' (fun r _ ↦ hE _) ⟨r₀, Finset.mem_univ r₀, hr₀⟩
  let c : Fin m → ℝ := fun i ↦ if i ∈ J then S i else 1
  have hc_pos : ∀ i, 0 < c i := by
    intro i
    by_cases hi : i ∈ J
    · simpa [c, hi] using hS_pos i hi
    · simp [c, hi]
  let γ : Fin (p i₀) → ℝ := fun r ↦
    if i₀ ∈ J then E (blockEquiv p hsum ⟨i₀, r⟩) / S i₀
    else if r = ⟨0, hp i₀⟩ then 1 else 0
  have hγ_nonneg : ∀ r, 0 ≤ γ r := by
    intro r
    by_cases hi : i₀ ∈ J
    · simp only [γ, hi, ↓reduceIte]
      exact div_nonneg (hE _) (hS_pos i₀ hi).le
    · simp only [γ, hi, ↓reduceIte]
      split_ifs <;> norm_num
  have hγ_sum : ∑ r : Fin (p i₀), γ r = 1 := by
    by_cases hi : i₀ ∈ J
    · simp only [γ, hi, ↓reduceIte, ← Finset.sum_div]
      exact div_self (hS_pos i₀ hi).ne'
    · simp [γ, hi]
  let M_avg : Matrix (Fin m) (Fin m) ℝ := ∑ r : Fin (p i₀), γ r • M r
  let d_bar : Fin m → ℝ := fun i ↦ ∑ r : Fin (p i₀), γ r * d' r i
  have hd_bar_pos : ∀ i, 0 < d_bar i := by
    intro i
    obtain ⟨r₀, -, hr₀⟩ : ∃ r ∈ Finset.univ, 0 < γ r := by
      by_contra h
      push Not at h
      have hle : ∑ r : Fin (p i₀), γ r ≤ 0 := Finset.sum_nonpos fun r hr ↦ h r hr
      linarith [hγ_sum]
    refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (hγ_nonneg r) (hd'_pos r i).le)
      ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀ (hd'_pos r₀ i)⟩
  have hd_bar_i₀ : d_bar i₀ = 1 := by
    simp [d_bar, hd'_i₀, hγ_sum]
  have hM_avg_mul : M_avg * Matrix.diagonal d_bar =
      ∑ r : Fin (p i₀), γ r • (M r * Matrix.diagonal (d' r)) := by
    ext row col
    simp only [M_avg, Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hcol : col = i₀
    · rw [hcol]
      simp only [hd_bar_i₀, hd'_i₀, mul_one]
    · simp only [hM_ne _ row hcol]
      have hleft : (∑ r : Fin (p i₀), γ r * A row (blockEquiv p hsum ⟨col, ⟨0, hp col⟩⟩)) *
          d_bar col =
          A row (blockEquiv p hsum ⟨col, ⟨0, hp col⟩⟩) * d_bar col := by
        rw [← Finset.sum_mul, hγ_sum, one_mul]
      rw [hleft]
      simp only [d_bar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
  have hM_avg_sum : M_avg * Matrix.diagonal d_bar + Matrix.diagonal d_bar * M_avgᵀ =
      ∑ r : Fin (p i₀), γ r • (M r * Matrix.diagonal (d' r) + Matrix.diagonal (d' r) * (M r)ᵀ) := by
    have htrans : Matrix.diagonal d_bar * M_avgᵀ =
        ∑ r : Fin (p i₀), γ r • (Matrix.diagonal (d' r) * (M r)ᵀ) := by
      have hsymm := congrArg Matrix.transpose hM_avg_mul
      simpa [Matrix.transpose_mul, Matrix.transpose_sum, Matrix.transpose_smul] using hsymm
    rw [hM_avg_mul, htrans, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_add]
  have hM_avg_vl : IsVolterraLyapunovStable M_avg := by
    refine ⟨d_bar, hd_bar_pos, ?_⟩
    rw [hM_avg_sum]
    exact posDef_sum_smul hM_pos' hγ_nonneg (by rw [hγ_sum]; exact one_pos)
  have hsub : principalSubmatrix (A * Matrix.diagonal E * blockDiagOnes p hsum) J =
      principalSubmatrix M_avg J * Matrix.diagonal (c ∘ Subtype.val) := by
    refine principalSubmatrix_mul_diagonal_mul_blockDiagOnes_eq A E J M_avg c
      fun row col hcol ↦ ?_
    simp only [M_avg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hci₀ : col = i₀
    · rw [hci₀]
      have hi₀_mem : i₀ ∈ J := hci₀ ▸ hcol
      simp only [hM_i₀, γ, c, hi₀_mem, ↓reduceIte]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hne : S i₀ ≠ 0 := (hS_pos i₀ hi₀_mem).ne'
      calc
        E (blockEquiv p hsum ⟨i₀, r⟩) / S i₀ * A row (blockEquiv p hsum ⟨i₀, r⟩) * S i₀
            = (E (blockEquiv p hsum ⟨i₀, r⟩) / S i₀ * S i₀) *
                A row (blockEquiv p hsum ⟨i₀, r⟩) := by ring
        _ = E (blockEquiv p hsum ⟨i₀, r⟩) * A row (blockEquiv p hsum ⟨i₀, r⟩) := by
            rw [div_mul_cancel₀ _ hne]
    · have hpcol : p col = 1 := hi₀ col hci₀
      have huniq : ∀ r' : Fin (p col), r' = ⟨0, hp col⟩ := fun r' ↦ by
        ext
        omega
      have hsum_single :
          ∑ r' : Fin (p col), E (blockEquiv p hsum ⟨col, r'⟩) *
              A row (blockEquiv p hsum ⟨col, r'⟩) =
            E (blockEquiv p hsum ⟨col, ⟨0, hp col⟩⟩) *
              A row (blockEquiv p hsum ⟨col, ⟨0, hp col⟩⟩) := by
        rw [Finset.sum_eq_single ⟨0, hp col⟩]
        · intro r' _ hr'
          exact False.elim (hr' (huniq r'))
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hS_single : S col = E (blockEquiv p hsum ⟨col, ⟨0, hp col⟩⟩) := by
        simp only [S]
        rw [Finset.sum_eq_single ⟨0, hp col⟩]
        · intro r' _ hr'
          exact False.elim (hr' (huniq r'))
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      simp only [hM_ne _ row hci₀, c, hcol, ↓reduceIte, hS_single, hsum_single]
      rw [← Finset.sum_mul, hγ_sum, one_mul, mul_comm]
  rw [hsub]
  exact hM_avg_vl.principalSubmatrix_mul_diagonal_isPosStable J (fun j ↦ hc_pos j.1)

/-- Existence of a stabilizing block-diagonal gain `K` under individual Volterra–Lyapunov
stability when at most one output group has redundant channels. -/
theorem singleRedundantChannel_conjecture_holds
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    (hsingle : ∃ i₀ : Fin m, ∀ i ≠ i₀, p i = 1)
    {hsum : ∑ i, p i = n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsIndividualVolterraLyapunovStable p hsum A) :
    ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K :=
  ⟨blockDiagOnes p hsum, singleRedundantChannel_isNonSquareDStable hp hsingle hA⟩

/-- Single-output case (`m = 1`): individual Volterra–Lyapunov stability yields a stabilizing
block-diagonal gain `K`. -/
theorem conjecture1_of_m_eq_one
    {m n : ℕ} (hm : m = 1) {p : Fin m → ℕ} (hp : ∀ i, 0 < p i)
    {hsum : ∑ i, p i = n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsIndividualVolterraLyapunovStable p hsum A) :
    ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K := by
  subst hm
  exact singleRedundantChannel_conjecture_holds hp ⟨0, fun i hi ↦ False.elim (hi (Fin.eq_zero i))⟩
    hA

/-- Square-partition case (`∀ i, p i = 1`): individual Volterra–Lyapunov stability yields a
stabilizing block-diagonal gain `K`. -/
theorem conjecture1_of_all_p_eq_one
    {m n : ℕ} {p : Fin m → ℕ} (hp : ∀ i, p i = 1)
    {hsum : ∑ i, p i = n} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsIndividualVolterraLyapunovStable p hsum A) :
    ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨blockDiagOnes p hsum, isBlockDiag_blockDiagOnes p hsum,
      isEntrywiseNonneg_blockDiagOnes p hsum, fun E _ J hJ ↦ ?_⟩
    obtain ⟨j, _⟩ := hJ.1
    exact j.elim0
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    exact singleRedundantChannel_conjecture_holds (fun i ↦ hp i ▸ Nat.one_pos)
      ⟨⟨0, hm_pos⟩, fun i _ ↦ hp i⟩ hA

end SingleRedundantChannel

end Papers.arxiv_2401_00367
