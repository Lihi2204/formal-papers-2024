module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Remoteness of graphs with given size and connectivity constraints",
   arXiv:2405.15058, https://arxiv.org/abs/2405.15058, DOI:
   https://doi.org/10.1016/j.disc.2025.114451. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2405_15058.EdgeConnExtremal
public import Papers.arxiv_2405_15058.LambdaApprox

/-!
# Piecewise Linear Remoteness Bounds for `2`- and `3`-Edge-Connected Graphs

Formalizes Corollary 4.5(a)–(b) (`main.tex`, lines 848–865,
`arXiv:2405.15058v1`) of Dankelmann, Mafunda, and Mallu under standard Lean axioms, establishing
explicit piecewise linear upper bounds on the remoteness of `2`-edge-connected and
`3`-edge-connected graphs of given order `n` and size `m`, together with additive-constant
sharpness theorems and concrete intended-domain witnesses.

## Main declarations

- **Corollary 4.5(a) (`2`-edge-connected piecewise bound and additive-constant sharpness)**:
  `remoteness_le_piecewise_of_isEdgeConnected_two`,
  `remoteness_le_piecewise_of_isEdgeConnected_two_of_le`,
  `exists_isEdgeConnected_two_piecewise_sharp`.
- **Corollary 4.5(b) (`3`-edge-connected piecewise bound and additive-constant sharpness)**:
  `remoteness_le_piecewise_of_isEdgeConnected_three`,
  `remoteness_le_piecewise_of_isEdgeConnected_three_of_le`,
  `exists_isEdgeConnected_three_piecewise_sharp`.
- **Concrete non-vacuity witness**: `cor_4_6_fin_eight_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.15058v1`):
- Corollary 4.5(a) (lines 848–856): `remoteness_le_piecewise_of_isEdgeConnected_two`,
  `remoteness_le_piecewise_of_isEdgeConnected_two_of_le`,
  `exists_isEdgeConnected_two_piecewise_sharp`.
- Corollary 4.5(b) (lines 857–865): `remoteness_le_piecewise_of_isEdgeConnected_three`,
  `remoteness_le_piecewise_of_isEdgeConnected_three_of_le`,
  `exists_isEdgeConnected_three_piecewise_sharp`.
-/

public section

namespace Papers.arxiv_2405_15058

open SimpleGraph

/-! ### 1. Arithmetic Ceiling Helpers -/

private lemma two_mul_choose_two_le (n : ℕ) :
    2 * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [choose_two_add k 1, show (1 : ℕ).choose 2 = 0 by decide]
    push_cast; linarith

private lemma ceil_five_thirds (n : ℕ) :
    ⌈(5 : ℝ) / 3 * (n : ℝ)⌉ =
      if n % 3 = 0 then 5 * ((n / 3 : ℕ) : ℤ)
      else if n % 3 = 1 then 5 * ((n / 3 : ℕ) : ℤ) + 2
      else 5 * ((n / 3 : ℕ) : ℤ) + 4 := by
  have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp only [h0, ↓reduceIte]
    have hn : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 3 * (n / 3))
    have hc : ((5 * ((n / 3 : ℕ) : ℤ) : ℤ) : ℝ) = 5 * ((n / 3 : ℕ) : ℝ) := by push_cast; rfl
    rw [Int.ceil_eq_iff, hn, hc]; constructor <;> linarith
  · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hn : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n = 3 * (n / 3) + 1)
    have hc : ((5 * ((n / 3 : ℕ) : ℤ) + 2 : ℤ) : ℝ) = 5 * ((n / 3 : ℕ) : ℝ) + 2 := by
      push_cast; rfl
    rw [Int.ceil_eq_iff, hn, hc]; constructor <;> linarith
  · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hn : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : n = 3 * (n / 3) + 2)
    have hc : ((5 * ((n / 3 : ℕ) : ℤ) + 4 : ℤ) : ℝ) = 5 * ((n / 3 : ℕ) : ℝ) + 4 := by
      push_cast; rfl
    rw [Int.ceil_eq_iff, hn, hc]; constructor <;> linarith

private lemma ceil_nine_fourths (n : ℕ) :
    ⌈(9 : ℝ) / 4 * (n : ℝ)⌉ =
      if n % 4 = 0 then 9 * ((n / 4 : ℕ) : ℤ)
      else if n % 4 = 1 then 9 * ((n / 4 : ℕ) : ℤ) + 3
      else if n % 4 = 2 then 9 * ((n / 4 : ℕ) : ℤ) + 5
      else 9 * ((n / 4 : ℕ) : ℤ) + 7 := by
  have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · simp only [h0, ↓reduceIte]
    have hn : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 4 * (n / 4))
    have hc : ((9 * ((n / 4 : ℕ) : ℤ) : ℤ) : ℝ) = 9 * ((n / 4 : ℕ) : ℝ) := by push_cast; rfl
    rw [Int.ceil_eq_iff, hn, hc]; constructor <;> linarith
  · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hn : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n = 4 * (n / 4) + 1)
    have hc : ((9 * ((n / 4 : ℕ) : ℤ) + 3 : ℤ) : ℝ) = 9 * ((n / 4 : ℕ) : ℝ) + 3 := by
      push_cast; rfl
    rw [Int.ceil_eq_iff, hn, hc]; constructor <;> linarith
  · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hn : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : n = 4 * (n / 4) + 2)
    have hc : ((9 * ((n / 4 : ℕ) : ℤ) + 5 : ℤ) : ℝ) = 9 * ((n / 4 : ℕ) : ℝ) + 5 := by
      push_cast; rfl
    rw [Int.ceil_eq_iff, hn, hc]; constructor <;> linarith
  · simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hn : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : n = 4 * (n / 4) + 3)
    have hc : ((9 * ((n / 4 : ℕ) : ℤ) + 7 : ℤ) : ℝ) = 9 * ((n / 4 : ℕ) : ℝ) + 7 := by
      push_cast; rfl
    rw [Int.ceil_eq_iff, hn, hc]; constructor <;> linarith

/-! ### 2. Corollary 4.5(a): `2`-Edge-Connected Piecewise Linear Bound -/

/-- **Corollary 4.5(a)** (`(n, m)`-graph version, `main.tex` lines 848–856, `arXiv:2405.15058v1`):
for any `2`-edge-connected graph `G` of order `n` (`Nontrivial V`) and size at least `m`,
`G.remoteness ≤ n / 3` if `m < ⌈(5 / 3) * n⌉ - 2`, and
`G.remoteness ≤ n / 3 - 2 * m / (3 * (n - 1)) + 5 / 3` otherwise. -/
theorem remoteness_le_piecewise_of_isEdgeConnected_two_of_le {n m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected 2) (hm : m ≤ G.edgeFinset.card) :
    G.remoteness ≤
      if (m : ℤ) < ⌈(5 : ℝ) / 3 * (n : ℝ)⌉ - 2 then (n : ℝ) / 3
      else (n : ℝ) / 3 - 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)) + 5 / 3 := by
  have hn2 : 2 ≤ n := hcard ▸ Fintype.one_lt_card
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  split_ifs with hlt
  · have hcor := remoteness_le_of_isEdgeConnected_two hcard hconn
    split_ifs at hcor with hmod
    · exact hcor
    · have hpos : (0 : ℝ) ≤ 2 / (3 * ((n : ℝ) - 1)) := by positivity
      linarith
  · push Not at hlt
    by_cases htop : G = ⊤
    · subst htop; rw [remoteness_top]
      have hm_top : m ≤ n.choose 2 := by
        classical
        have htop_eq : (⊤ : SimpleGraph V).edgeFinset.card = n.choose 2 := by
          convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
          exact hcard.symm
        exact hm.trans htop_eq.le
      have h2m : 2 * (m : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
        (by exact_mod_cast Nat.mul_le_mul_left 2 hm_top :
          2 * (m : ℝ) ≤ 2 * ((n.choose 2 : ℕ) : ℝ)).trans (two_mul_choose_two_le n)
      have hdiv_le : 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)) ≤ (n : ℝ) / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · have hm_lt : m < n.choose 2 := by
        have hsub := hcard ▸ card_edgeFinset_le_choose_two_sub_one_of_ne_top htop
        have hn4 : 4 ≤ n := hcard ▸ order_ge_of_isEdgeConnected_of_ne_top (lam := 2) hconn htop
        have hch_pos : 1 ≤ n.choose 2 := by
          have : 2 ≤ n := by omega
          exact Nat.choose_pos this
        omega
      by_cases hmin : (5 : ℝ) / 3 * (n : ℝ) - eps2 n ≤ (m : ℝ)
      · obtain ⟨ε, _, hε_ub, hpk⟩ := exists_eps_remoteness_pkLambda_two hmin hm_lt
        have hle := remoteness_le_pkLambda_of_isEdgeConnected (by simp) hcard hconn hm htop
        linarith
      · push Not at hmin
        have hn4 : 4 ≤ n := hcard ▸ order_ge_of_isEdgeConnected_of_ne_top (lam := 2) hconn htop
        rw [ceil_five_thirds] at hlt
        have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
        have hmod2 : n % 3 = 2 := by
          by_contra hne2
          have hmod01 : n % 3 = 0 ∨ n % 3 = 1 := by omega
          rcases hmod01 with h0 | h1
          · simp only [h0, ↓reduceIte] at hlt
            rw [eps2_def] at hmin; simp only [h0, ↓reduceIte] at hmin
            have hnR : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n = 3 * (n / 3))
            have hmR : 5 * ((n / 3 : ℕ) : ℝ) - 2 ≤ (m : ℝ) := by exact_mod_cast hlt
            linarith
          · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlt
            rw [eps2_def] at hmin; simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hmin
            have hnR : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : n = 3 * (n / 3) + 1)
            have hmR : 5 * ((n / 3 : ℕ) : ℝ) ≤ (m : ℝ) := by
              have : 5 * ((n / 3 : ℕ) : ℤ) ≤ (m : ℤ) := by omega
              exact_mod_cast this
            linarith
        simp only [hmod2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          at hlt
        rw [eps2_def] at hmin
        simp only [hmod2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          at hmin
        have hnR : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + 2 := by
          exact_mod_cast (by omega : n = 3 * (n / 3) + 2)
        have hm_eq : m = 5 * (n / 3) + 2 := by
          have hm_ub_nat : (m : ℝ) < 5 * ((n / 3 : ℕ) : ℝ) + 3 := by linarith
          have hm_ub_z : m < 5 * (n / 3) + 3 := by exact_mod_cast hm_ub_nat
          have hm_lb_z : 5 * (n / 3) + 2 ≤ m := by zify; omega
          omega
        have hcor := remoteness_le_of_isEdgeConnected_two hcard hconn
        simp only [hmod2, show ¬ (2 = 0 ∨ 2 = 1) by decide, ↓reduceIte] at hcor
        have hcmp : (n : ℝ) / 3 - 2 / (3 * ((n : ℝ) - 1)) ≤
            (n : ℝ) / 3 - 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)) + 5 / 3 := by
          have h3d : (0 : ℝ) < 3 * ((n : ℝ) - 1) := by positivity
          have hmR : (m : ℝ) = 5 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hm_eq
          suffices 0 ≤ (5 * ((n : ℝ) - 1) - 2 * (m : ℝ) + 2) / (3 * ((n : ℝ) - 1)) by
            have heq : ((n : ℝ) / 3 - 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)) + 5 / 3) -
                ((n : ℝ) / 3 - 2 / (3 * ((n : ℝ) - 1))) =
                (5 * ((n : ℝ) - 1) - 2 * (m : ℝ) + 2) / (3 * ((n : ℝ) - 1)) := by
              field_simp; ring
            linarith
          apply div_nonneg _ h3d.le
          have hq : (1 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n / 3 by omega)
          linarith
        exact hcor.trans hcmp

/-- **Corollary 4.5(a)** (`main.tex` lines 848–856, `arXiv:2405.15058v1`): for any
`2`-edge-connected graph `G` of order `n` (`Nontrivial V`) and exact size `m`,
`G.remoteness ≤ n / 3` if `m < ⌈(5 / 3) * n⌉ - 2`, and
`G.remoteness ≤ n / 3 - 2 * m / (3 * (n - 1)) + 5 / 3` otherwise. -/
theorem remoteness_le_piecewise_of_isEdgeConnected_two {n m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected 2) (hm : G.edgeFinset.card = m) :
    G.remoteness ≤
      if (m : ℤ) < ⌈(5 : ℝ) / 3 * (n : ℝ)⌉ - 2 then (n : ℝ) / 3
      else (n : ℝ) / 3 - 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)) + 5 / 3 :=
  remoteness_le_piecewise_of_isEdgeConnected_two_of_le hcard hconn hm.ge

/-- Additive-constant sharpness of Corollary 4.5(a): for every `(n, m)` in the dense regime
`(5 / 3) * n - eps2 n ≤ m < n.choose 2`, `pkLambda 2 n m` is a `2`-edge-connected `(n, m)`-graph
whose remoteness comes within strictly less than `1` of the Corollary 4.5(a) bound. -/
theorem exists_isEdgeConnected_two_piecewise_sharp {n m : ℕ}
    (hmin : (5 : ℝ) / 3 * (n : ℝ) - eps2 n ≤ (m : ℝ)) (hmax : m < n.choose 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsEdgeConnected 2 ∧ m ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ m + 1 ∧
      ((n : ℝ) / 3 - 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)) + 5 / 3) - G.remoteness < 1 := by
  have hn4 : 4 ≤ n := by
    by_contra! hlt; interval_cases n
    · simp at hmax
    · simp at hmax
    · have : m = 0 := by rw [show (2 : ℕ).choose 2 = 1 by decide] at hmax; omega
      rw [this, eps2_def] at hmin; norm_num at hmin
    · have : m ≤ 2 := by rw [show (3 : ℕ).choose 2 = 3 by decide] at hmax; omega
      rw [eps2_def] at hmin; norm_num at hmin; omega
  obtain ⟨_, hec, _, hm_le, _, hgap_fn, _⟩ :=
    pkLambda_spec.{0, 0} (lam := 2) (n := n) (m := m) (by simp) hn4 (by omega)
  have hgap : (pkLambda 2 n m).edgeFinset.card ≤ m + 1 := by
    simpa using hgap_fn (by simpa using hmin)
  obtain ⟨ε, hε_lb, _, hrem⟩ := exists_eps_remoteness_pkLambda_two hmin hmax
  exact ⟨pkLambda 2 n m, inferInstance, hec, hm_le, hgap, by linarith⟩

/-! ### 3. Corollary 4.5(b): `3`-Edge-Connected Piecewise Linear Bound -/

/-- **Corollary 4.5(b)** (`(n, m)`-graph version, `main.tex` lines 857–865, `arXiv:2405.15058v1`):
for any `3`-edge-connected graph `G` of order `n` (`Nontrivial V`) and size at least `m`,
`G.remoteness ≤ n / 4` if `m < ⌈(9 / 4) * n⌉ - 2`, and
`G.remoteness ≤ n / 4 - m / (2 * (n - 1)) + 3 / 2` otherwise. -/
theorem remoteness_le_piecewise_of_isEdgeConnected_three_of_le {n m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected 3) (hm : m ≤ G.edgeFinset.card) :
    G.remoteness ≤
      if (m : ℤ) < ⌈(9 : ℝ) / 4 * (n : ℝ)⌉ - 2 then (n : ℝ) / 4
      else (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + 3 / 2 := by
  have hn2 : 2 ≤ n := hcard ▸ Fintype.one_lt_card
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  split_ifs with hlt
  · have hcor := remoteness_le_of_isEdgeConnected_three hcard hconn
    split_ifs at hcor with hmod1 hmod2
    · exact hcor
    · have hpos : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) - 1)) := by positivity
      linarith
    · have hpos : (0 : ℝ) ≤ 3 / (2 * ((n : ℝ) - 1)) := by positivity
      linarith
  · push Not at hlt
    by_cases htop : G = ⊤
    · subst htop; rw [remoteness_top]
      have hm_top : m ≤ n.choose 2 := by
        classical
        have htop_eq : (⊤ : SimpleGraph V).edgeFinset.card = n.choose 2 := by
          convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
          exact hcard.symm
        exact hm.trans htop_eq.le
      have h2m : 2 * (m : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) :=
        (by exact_mod_cast Nat.mul_le_mul_left 2 hm_top :
          2 * (m : ℝ) ≤ 2 * ((n.choose 2 : ℕ) : ℝ)).trans (two_mul_choose_two_le n)
      have hdiv_le : (m : ℝ) / (2 * ((n : ℝ) - 1)) ≤ (n : ℝ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · have hm_lt : m < n.choose 2 := by
        have hsub := hcard ▸ card_edgeFinset_le_choose_two_sub_one_of_ne_top htop
        have hn5 : 5 ≤ n := hcard ▸ order_ge_of_isEdgeConnected_of_ne_top (lam := 3) hconn htop
        have hch_pos : 1 ≤ n.choose 2 := Nat.choose_pos (by omega)
        omega
      by_cases hmin : (9 : ℝ) / 4 * (n : ℝ) - eps3 n ≤ (m : ℝ)
      · obtain ⟨ε, _, hε_ub, hpk⟩ := exists_eps_remoteness_pkLambda_three hmin hm_lt
        have hle := remoteness_le_pkLambda_of_isEdgeConnected (by simp) hcard hconn hm htop
        linarith
      · push Not at hmin
        have hn5 : 5 ≤ n := hcard ▸ order_ge_of_isEdgeConnected_of_ne_top (lam := 3) hconn htop
        rw [ceil_nine_fourths] at hlt
        have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod with h0 | h1 | h2 | h3
        · exfalso
          simp only [h0, ↓reduceIte] at hlt
          rw [eps3_def] at hmin; simp only [h0, ↓reduceIte] at hmin
          have hnR : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n = 4 * (n / 4))
          have hmR : 9 * ((n / 4 : ℕ) : ℝ) - 2 ≤ (m : ℝ) := by exact_mod_cast hlt
          linarith
        · exfalso
          simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlt
          rw [eps3_def] at hmin; simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hmin
          have hnR : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : n = 4 * (n / 4) + 1)
          have hmR : 9 * ((n / 4 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
            have : 9 * ((n / 4 : ℕ) : ℤ) + 1 ≤ (m : ℤ) := by omega
            exact_mod_cast this
          linarith
        · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hlt
          rw [eps3_def] at hmin
          simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            at hmin
          have hnR : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 2 := by
            exact_mod_cast (by omega : n = 4 * (n / 4) + 2)
          have hm_ub : (m : ℝ) ≤ 9 * ((n / 4 : ℕ) : ℝ) + 3 := by
            have hm_lt_r : (m : ℝ) < 9 * ((n / 4 : ℕ) : ℝ) + 4 := by linarith
            have hm_lt_n : m < 9 * (n / 4) + 4 := by exact_mod_cast hm_lt_r
            exact_mod_cast (show m ≤ 9 * (n / 4) + 3 by omega)
          have hcor := remoteness_le_of_isEdgeConnected_three hcard hconn
          simp only [h2, show ¬ (2 = 0 ∨ 2 = 1) by decide, ↓reduceIte] at hcor
          have h2d : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by positivity
          have hq : (1 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n / 4 by omega)
          suffices (n : ℝ) / 4 - 1 / (2 * ((n : ℝ) - 1)) ≤
              (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + 3 / 2 from hcor.trans this
          have hpos : 0 ≤ (3 * ((n : ℝ) - 1) - (m : ℝ) + 1) / (2 * ((n : ℝ) - 1)) :=
            div_nonneg (by linarith) h2d.le
          have heq : ((n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + 3 / 2) -
              ((n : ℝ) / 4 - 1 / (2 * ((n : ℝ) - 1))) =
              (3 * ((n : ℝ) - 1) - (m : ℝ) + 1) / (2 * ((n : ℝ) - 1)) := by field_simp; ring
          linarith
        · simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hlt
          rw [eps3_def] at hmin
          simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hmin
          have hnR : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
            exact_mod_cast (by omega : n = 4 * (n / 4) + 3)
          have hm_ub : (m : ℝ) ≤ 9 * ((n / 4 : ℕ) : ℝ) + 8 := by
            have hm_lt_r : (m : ℝ) < 9 * ((n / 4 : ℕ) : ℝ) + 9 := by linarith
            have hm_lt_n : m < 9 * (n / 4) + 9 := by exact_mod_cast hm_lt_r
            exact_mod_cast (show m ≤ 9 * (n / 4) + 8 by omega)
          have hcor := remoteness_le_of_isEdgeConnected_three hcard hconn
          simp only [h3, show ¬ (3 = 0 ∨ 3 = 1) by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
            at hcor
          have h2d : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by positivity
          have hq : (1 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n / 4 by omega)
          suffices (n : ℝ) / 4 - 3 / (2 * ((n : ℝ) - 1)) ≤
              (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + 3 / 2 from hcor.trans this
          have hpos : 0 ≤ (3 * ((n : ℝ) - 1) - (m : ℝ) + 3) / (2 * ((n : ℝ) - 1)) :=
            div_nonneg (by linarith) h2d.le
          have heq : ((n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + 3 / 2) -
              ((n : ℝ) / 4 - 3 / (2 * ((n : ℝ) - 1))) =
              (3 * ((n : ℝ) - 1) - (m : ℝ) + 3) / (2 * ((n : ℝ) - 1)) := by field_simp; ring
          linarith

/-- **Corollary 4.5(b)** (`main.tex` lines 857–865, `arXiv:2405.15058v1`): for any
`3`-edge-connected graph `G` of order `n` (`Nontrivial V`) and exact size `m`,
`G.remoteness ≤ n / 4` if `m < ⌈(9 / 4) * n⌉ - 2`, and
`G.remoteness ≤ n / 4 - m / (2 * (n - 1)) + 3 / 2` otherwise. -/
theorem remoteness_le_piecewise_of_isEdgeConnected_three {n m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hconn : G.IsEdgeConnected 3) (hm : G.edgeFinset.card = m) :
    G.remoteness ≤
      if (m : ℤ) < ⌈(9 : ℝ) / 4 * (n : ℝ)⌉ - 2 then (n : ℝ) / 4
      else (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + 3 / 2 :=
  remoteness_le_piecewise_of_isEdgeConnected_three_of_le hcard hconn hm.ge

/-- Additive-constant sharpness of Corollary 4.5(b): for every `(n, m)` in the dense regime
`(9 / 4) * n - eps3 n ≤ m < n.choose 2`, `pkLambda 3 n m` is a `3`-edge-connected `(n, m)`-graph
whose remoteness comes within at most `1 / 2` of the Corollary 4.5(b) bound. -/
theorem exists_isEdgeConnected_three_piecewise_sharp {n m : ℕ}
    (hmin : (9 : ℝ) / 4 * (n : ℝ) - eps3 n ≤ (m : ℝ)) (hmax : m < n.choose 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsEdgeConnected 3 ∧ m ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ m + 2 ∧
      ((n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + 3 / 2) - G.remoteness ≤ 1 / 2 := by
  have hn5 : 5 ≤ n := by
    by_contra! hlt; interval_cases n
    · simp at hmax
    · simp at hmax
    · have : m = 0 := by rw [show (2 : ℕ).choose 2 = 1 by decide] at hmax; omega
      rw [this, eps3_def] at hmin; norm_num at hmin
    · have : m ≤ 2 := by rw [show (3 : ℕ).choose 2 = 3 by decide] at hmax; omega
      rw [eps3_def] at hmin; norm_num at hmin; omega
    · have : m ≤ 5 := by rw [show (4 : ℕ).choose 2 = 6 by decide] at hmax; omega
      rw [eps3_def] at hmin; norm_num at hmin; omega
  obtain ⟨_, hec, _, hm_le, _, hgap_fn, _⟩ :=
    pkLambda_spec.{0, 0} (lam := 3) (n := n) (m := m) (by simp) hn5 (by omega)
  have hgap : (pkLambda 3 n m).edgeFinset.card ≤ m + 2 := by
    simpa [show m + 3 - 1 = m + 2 by omega] using
      hgap_fn (by simpa [show (3 : ℕ) ≠ 2 by decide] using hmin)
  obtain ⟨ε, hε_lb, _, hrem⟩ := exists_eps_remoteness_pkLambda_three hmin hmax
  exact ⟨pkLambda 3 n m, inferInstance, hec, hm_le, hgap, by linarith⟩

/-! ### 4. Concrete Intended-Domain Witness -/

/-- Concrete intended-domain witness on `mobiusChordGraph` (`Fin 8`, exact size `16`,
`3`-edge-connected), verifying Corollary 4.5(b) in its dense linear branch `16 ≥ ⌈(9/4)*8⌉ - 2`. -/
theorem cor_4_6_fin_eight_witness :
    Fintype.card (Fin 8) = 8 ∧
    mobiusChordGraph.IsEdgeConnected 3 ∧
    mobiusChordGraph.edgeFinset.card = 16 ∧
    ¬ ((16 : ℤ) < ⌈(9 : ℝ) / 4 * (8 : ℝ)⌉ - 2) ∧
    mobiusChordGraph.remoteness ≤ (8 : ℝ) / 4 - (16 : ℝ) / (2 * ((8 : ℝ) - 1)) + 3 / 2 := by
  have hcard : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
  have hec : mobiusChordGraph.IsEdgeConnected 3 := isEdgeConnected_mobiusChordGraph
  have hm : mobiusChordGraph.edgeFinset.card = 16 := card_edgeFinset_mobiusChordGraph
  have hceil : ⌈(9 : ℝ) / 4 * (8 : ℝ)⌉ = 18 := by
    rw [Int.ceil_eq_iff]; norm_num
  have hnot_lt : ¬ ((16 : ℤ) < ⌈(9 : ℝ) / 4 * (8 : ℝ)⌉ - 2) := by rw [hceil]; decide
  have hcor := remoteness_le_piecewise_of_isEdgeConnected_three hcard hec hm
  simp only [Nat.cast_ofNat, hnot_lt, ↓reduceIte] at hcor
  exact ⟨hcard, hec, hm, hnot_lt, hcor⟩

end Papers.arxiv_2405_15058
