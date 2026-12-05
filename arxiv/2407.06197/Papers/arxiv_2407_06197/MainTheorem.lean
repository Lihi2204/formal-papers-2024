module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathyanarayanan Rengaswami, Theodora
   Bourni, Vasileios Maroulas, "On the Relation between Graph Ricci Curvature and Community
   Structure", arXiv:2407.06197 (v1), https://arxiv.org/abs/2407.06197. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06197.PartitionPotential

/-!
# Main Theorem 1.1 and Corollaries 1.2 & 1.3

This module completes Sections 1 and 4 of `arXiv:2407.06197v1` under standard Lean axioms:
- **Section 1 & Section 4 (`thm_main_thm`, `thm_main_thm_quadratic`, `thm_main_thm_min_card`)**:
  Main Theorem 1.1 proving $\kappa^\alpha(x, y) \le 0$ for every intercommunity edge $e = xy$
  between communities $C_1, C_2$ of sizes $n = |C_1| \le |C_2| = m$ whenever the number $k$ of
  incident intercommunity edges satisfies
  $k \le \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$ (or $k \le \min_l |C_l| - 1$), together
  with the strict negativity refinement $\kappa^\alpha(x, y) < 0$ when the bound is strict and
  $\alpha \in [0, 1)$.
- **Corollaries 1.2 & 1.3 (`cor_equal_community_sizes`, `cor_two_communities`)**:
  Specializations to equal-size communities ($m = n$, $k \le n - 1$) and two-community graphs.
- **Community-partition formulations (`mem_incidentIntercommunityEdges_iff_partition`,
  `thm_main_thm_partition`, `thm_main_thm_min_card_partition`,
  `cor_equal_community_sizes_partition`)**:
  Direct formulations on `CommunityPartition G ι` matching `main.tex` verbatim.

Section 5 Proposition 5.1, counterexamples, and non-vacuity witnesses live in
`Papers.«arxiv-2407.06197».Sharpness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06197

open SimpleGraph MeasureTheory
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Curvature Bound from the 15-Subset Wasserstein Estimate -/

/-- **Curvature consequence of Equation (7) (`lazyOllivierRicci_threeComm_le`, Section 4, p. 8–9)**:
For any intercommunity edge $e = xy$ ($x \in C_1, y \in C_2$) and $\alpha \in [0, 1]$,
$$\kappa^\alpha(x, y) \le (1 - \alpha)\left[2 -
  \frac{|C_1| - 1 + |A| + |J| + |G| + |H|}{d_x} - \frac{|C_2| - 1 + |F|}{d_y}\right].$$ -/
theorem lazyOllivierRicci_threeComm_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤
      (1 - α) * (2 -
        (((C₁.card : ℝ) - 1 + (setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
            (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card) / (G.degree x : ℝ) +
         ((C₂.card : ℝ) - 1 + (setF G C₁ C₂ x y).card) / (G.degree y : ℝ))) := by
  rw [lazyOllivierRicci_eq_one_sub_graphWasserstein G hα₁ hadj]
  linarith [graphWasserstein_threeComm_ge G hC₁ hC₂ hdisj hx hy hadj hα₀ hα₁]

/-! ### 2. Algebraic Reduction of Section 4 and Proof of Theorem 1.1 -/

/-- Equivalence between the quadratic inequality $k^2 + m k - (m - 1)(2n - 1) \le 0$ and the
explicit root bound $k \le \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$ of Theorem 1.1. -/
theorem quadratic_le_zero_iff_le_root {m n k : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    k ^ 2 + m * k - (m - 1) * (2 * n - 1) ≤ 0 ↔
      -(m + Real.sqrt (m ^ 2 + 4 * (m - 1) * (2 * n - 1))) / 2 ≤ k ∧
      k ≤ (-m + Real.sqrt (m ^ 2 + 4 * (m - 1) * (2 * n - 1))) / 2 := by
  have hdisc : 0 ≤ m ^ 2 + 4 * (m - 1) * (2 * n - 1) := by
    have : 0 ≤ (m - 1) * (2 * n - 1) := mul_nonneg (by linarith) (by linarith); nlinarith
  have hsq := Real.sq_sqrt hdisc
  have hid : k ^ 2 + m * k - (m - 1) * (2 * n - 1) =
      (k + m / 2) ^ 2 - (Real.sqrt (m ^ 2 + 4 * (m - 1) * (2 * n - 1)) / 2) ^ 2 := by
    nlinarith [hsq]
  rw [hid, sub_le_iff_le_add, zero_add,
    sq_le_sq, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)), abs_le]
  constructor <;> intro h <;> constructor <;> linarith

/-- For $k \ge 0$ and $m, n \ge 1$,
$k \le \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2} \iff k^2 + m k - (m - 1)(2n - 1) \le 0$. -/
theorem le_root_iff_quadratic_le_zero {m n k : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 0 ≤ k) :
    k ≤ (-m + Real.sqrt (m ^ 2 + 4 * (m - 1) * (2 * n - 1))) / 2 ↔
      k ^ 2 + m * k - (m - 1) * (2 * n - 1) ≤ 0 := by
  rw [quadratic_le_zero_iff_le_root hm hn]
  have hsqrt : 0 ≤ Real.sqrt (m ^ 2 + 4 * (m - 1) * (2 * n - 1)) := Real.sqrt_nonneg _
  exact ⟨fun h ↦ ⟨by linarith, h⟩, And.right⟩

/-- Strict root inequality $k < \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$ implies
$k^2 + m k - (m - 1)(2n - 1) < 0$ for $k \ge 0$ and $m, n \ge 1$. -/
theorem quadratic_lt_zero_of_lt_root {m n k : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 0 ≤ k)
    (h : k < (-m + Real.sqrt (m ^ 2 + 4 * (m - 1) * (2 * n - 1))) / 2) :
    k ^ 2 + m * k - (m - 1) * (2 * n - 1) < 0 := by
  have hdisc : 0 ≤ m ^ 2 + 4 * (m - 1) * (2 * n - 1) := by
    have : 0 ≤ (m - 1) * (2 * n - 1) := mul_nonneg (by linarith) (by linarith); nlinarith
  have hsq := Real.sq_sqrt hdisc
  have hpos : 0 ≤ k + m / 2 := by linarith
  have hlt : k + m / 2 < Real.sqrt (m ^ 2 + 4 * (m - 1) * (2 * n - 1)) / 2 := by linarith
  nlinarith [hsq]

/-- Core algebraic inequality of Section 4 (p. 9, lines 426–442). -/
theorem section4_fraction_bound {m n k dx dy a f : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hdx_ge : n ≤ dx) (hdy_ge : m ≤ dy)
    (hsum_le : dx + dy ≤ n + m + k - 1) (hdx_le : dx ≤ k + a) (hdy_le : dy ≤ k + f)
    (hquad : k ^ 2 + m * k - (m - 1) * (2 * n - 1) ≤ 0) :
    2 ≤ (n - 1 + a) / dx + (m - 1 + f) / dy := by
  have hdx_pos : 0 < dx := by linarith
  have hdy_pos : 0 < dy := by linarith
  rcases le_or_gt k (n - 1) with hkn | hkn
  · linarith [(one_le_div hdx_pos).2 (by linarith : dx ≤ n - 1 + a),
      (one_le_div hdy_pos).2 (by linarith : dy ≤ m - 1 + f)]
  · have hid : (m - n) * n - (k - n + 1) * (n + m + k - 1) =
        -((k ^ 2 + m * k - (m - 1) * (2 * n - 1))) := by ring
    have hstep1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ k - n + 1)
    have hstep3 := mul_le_mul_of_nonneg_left hdx_ge (by linarith : 0 ≤ m - n)
    rw [div_add_div _ _ (ne_of_gt hdx_pos) (ne_of_gt hdy_pos),
      le_div_iff₀ (mul_pos hdx_pos hdy_pos)]
    nlinarith

/-- Strict version of `section4_fraction_bound`: if $k^2 + m k - (m - 1)(2n - 1) < 0$, then
$2 < \frac{n - 1 + a}{d_x} + \frac{m - 1 + f}{d_y}$. -/
theorem section4_fraction_bound_strict {m n k dx dy a f : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hdx_ge : n ≤ dx) (hdy_ge : m ≤ dy)
    (hsum_le : dx + dy ≤ n + m + k - 1) (hdx_le : dx ≤ k + a) (hdy_le : dy ≤ k + f)
    (hquad : k ^ 2 + m * k - (m - 1) * (2 * n - 1) < 0) :
    2 < (n - 1 + a) / dx + (m - 1 + f) / dy := by
  have hdx_pos : 0 < dx := by linarith
  have hdy_pos : 0 < dy := by linarith
  rcases lt_or_ge k (n - 1) with hkn | hkn
  · linarith [(one_lt_div hdx_pos).2 (by linarith : dx < n - 1 + a),
      (one_le_div hdy_pos).2 (by linarith : dy ≤ m - 1 + f)]
  · have hid : (m - n) * n - (k - n + 1) * (n + m + k - 1) =
        -((k ^ 2 + m * k - (m - 1) * (2 * n - 1))) := by ring
    have hstep1 := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ k - n + 1)
    have hstep3 := mul_le_mul_of_nonneg_left hdx_ge (by linarith : 0 ≤ m - n)
    rw [div_add_div _ _ (ne_of_gt hdx_pos) (ne_of_gt hdy_pos),
      lt_div_iff₀ (mul_pos hdx_pos hdy_pos)]
    nlinarith

private lemma threeComm_real_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    (1 : ℝ) ≤ C₁.card ∧ (C₁.card : ℝ) ≤ G.degree x ∧ (C₂.card : ℝ) ≤ G.degree y ∧
    (G.degree x : ℝ) + G.degree y ≤
      (C₁.card : ℝ) + C₂.card + (incidentIntercommunityEdges G C₁ C₂).card - 1 ∧
    (G.degree x : ℝ) ≤ (incidentIntercommunityEdges G C₁ C₂).card +
      ((setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
        (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card) ∧
    (G.degree y : ℝ) ≤
      (incidentIntercommunityEdges G C₁ C₂).card + (setF G C₁ C₂ x y).card := by
  refine ⟨by exact_mod_cast Finset.one_le_card.2 ⟨x, hx⟩,
    by exact_mod_cast degree_x_ge_card G hC₁ hdisj hx hy hadj,
    by exact_mod_cast degree_y_ge_card G hC₂ hdisj hx hy hadj, ?_, ?_,
    by exact_mod_cast degree_y_le_card_add_F G hC₂ hdisj hx hy hadj⟩
  · have hnat := degree_x_add_degree_y_le G hC₁ hC₂ hdisj hx hy hadj
    have hpos : 1 ≤ C₁.card + C₂.card + (incidentIntercommunityEdges G C₁ C₂).card := by
      have : 1 ≤ C₁.card := Finset.one_le_card.2 ⟨x, hx⟩; omega
    have hcast : ((C₁.card + C₂.card + (incidentIntercommunityEdges G C₁ C₂).card - 1 : ℕ) : ℝ) =
        (C₁.card : ℝ) + C₂.card + (incidentIntercommunityEdges G C₁ C₂).card - 1 := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    linarith [show (G.degree x : ℝ) + G.degree y ≤
      ((C₁.card + C₂.card + (incidentIntercommunityEdges G C₁ C₂).card - 1 : ℕ) : ℝ) by
        exact_mod_cast hnat]
  · have h1 : (G.degree x : ℝ) ≤
        (incidentIntercommunityEdges G C₁ C₂).card + (setA G C₁ C₂ x y).card := by
      exact_mod_cast degree_x_le_card_add_A G hC₁ hdisj hx hy hadj
    have : (0 : ℝ) ≤ (setJ G C₁ C₂ x y).card +
        (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card := by positivity
    linarith

/-- **Main Theorem 1.1 in quadratic form (`thm_main_thm_quadratic`, Section 1 & Section 4,
p. 2 & p. 9)**:
Let $C_1, C_2$ be disjoint communities in $G$ of sizes $n = |C_1| \le |C_2| = m$, and let
$k = |\text{incidentIntercommunityEdges } G\ C_1\ C_2|$. If
$k^2 + m k - (m - 1)(2n - 1) \le 0$, then $\kappa^\alpha(x, y) \le 0$ for every intercommunity
edge $xy$ between $C_1$ and $C_2$ and every $\alpha \in [0, 1]$. -/
theorem thm_main_thm_quadratic (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) (hnm : C₁.card ≤ C₂.card)
    (hk : ((incidentIntercommunityEdges G C₁ C₂).card : ℝ) ^ 2 +
      (C₂.card : ℝ) * (incidentIntercommunityEdges G C₁ C₂).card -
      ((C₂.card : ℝ) - 1) * (2 * (C₁.card : ℝ) - 1) ≤ 0)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 := by
  have hcurv := lazyOllivierRicci_threeComm_le G hC₁ hC₂ hdisj hx hy hadj hα₀ hα₁
  rcases threeComm_real_bounds G hC₁ hC₂ hdisj hx hy hadj with
    ⟨hn1, hdx_ge, hdy_ge, hsum_le, hdx_le, hdy_le⟩
  have hfrac := section4_fraction_bound hn1 (by exact_mod_cast hnm)
    hdx_ge hdy_ge hsum_le hdx_le hdy_le hk
  have hnum : (C₁.card : ℝ) - 1 + ((setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
      (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card) =
      (C₁.card : ℝ) - 1 + (setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
      (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card := by ring
  rw [hnum] at hfrac
  exact hcurv.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

/-- **Main Theorem 1.1 (`thm_main_thm`, `thm:main_thm`, Section 1, p. 2)**:
Let $C_1, C_2$ be distinguished disjoint communities in $G$ of sizes $n = |C_1| \le |C_2| = m$,
and let $k = |\text{incidentIntercommunityEdges } G\ C_1\ C_2|$. If
$k \le \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$, then $\kappa^\alpha(x, y) \le 0$ for every
intercommunity edge $xy$ between $C_1$ and $C_2$ and every $\alpha \in [0, 1]$. -/
theorem thm_main_thm (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) (hnm : C₁.card ≤ C₂.card)
    (hk : ((incidentIntercommunityEdges G C₁ C₂).card : ℝ) ≤
      (-(C₂.card : ℝ) +
        Real.sqrt ((C₂.card : ℝ) ^ 2 + 4 * ((C₂.card : ℝ) - 1) * (2 * (C₁.card : ℝ) - 1))) / 2)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 := by
  have hn1 : (1 : ℝ) ≤ C₁.card := by exact_mod_cast Finset.one_le_card.2 ⟨x, hx⟩
  have hm1 : (1 : ℝ) ≤ C₂.card := by exact_mod_cast Finset.one_le_card.2 ⟨y, hy⟩
  exact thm_main_thm_quadratic G hC₁ hC₂ hdisj hnm
    ((le_root_iff_quadratic_le_zero hm1 hn1 (Nat.cast_nonneg _)).1 hk) hx hy hadj hα₀ hα₁

/-- Standard ($\alpha = 0$) Ollivier–Ricci curvature specialization of Theorem 1.1:
`G.ollivierRicci x y ≤ 0`. -/
theorem thm_main_thm_ollivierRicci (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) (hnm : C₁.card ≤ C₂.card)
    (hk : ((incidentIntercommunityEdges G C₁ C₂).card : ℝ) ≤
      (-(C₂.card : ℝ) +
        Real.sqrt ((C₂.card : ℝ) ^ 2 + 4 * ((C₂.card : ℝ) - 1) * (2 * (C₁.card : ℝ) - 1))) / 2)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y) :
    G.ollivierRicci x y ≤ 0 := by
  rw [← lazyOllivierRicci_zero G x y]
  exact thm_main_thm G hC₁ hC₂ hdisj hnm hk hx hy hadj le_rfl zero_le_one

/-- Strict negativity refinement of Theorem 1.1: when
$k < \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$ and $\alpha \in [0, 1)$, every intercommunity
edge $xy$ between $C_1$ and $C_2$ is strictly negatively curved ($\kappa^\alpha(x, y) < 0$). -/
theorem thm_main_thm_strict (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) (hnm : C₁.card ≤ C₂.card)
    (hk : ((incidentIntercommunityEdges G C₁ C₂).card : ℝ) <
      (-(C₂.card : ℝ) +
        Real.sqrt ((C₂.card : ℝ) ^ 2 + 4 * ((C₂.card : ℝ) - 1) * (2 * (C₁.card : ℝ) - 1))) / 2)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    lazyOllivierRicci G α x y < 0 := by
  have hcurv := lazyOllivierRicci_threeComm_le G hC₁ hC₂ hdisj hx hy hadj hα₀ (le_of_lt hα₁)
  rcases threeComm_real_bounds G hC₁ hC₂ hdisj hx hy hadj with
    ⟨hn1, hdx_ge, hdy_ge, hsum_le, hdx_le, hdy_le⟩
  have hm1 : (1 : ℝ) ≤ C₂.card := by exact_mod_cast Finset.one_le_card.2 ⟨y, hy⟩
  have hfrac := section4_fraction_bound_strict hn1 (by exact_mod_cast hnm) hdx_ge hdy_ge hsum_le
    hdx_le hdy_le (quadratic_lt_zero_of_lt_root hm1 hn1 (Nat.cast_nonneg _) hk)
  have hnum : (C₁.card : ℝ) - 1 + ((setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
      (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card) =
      (C₁.card : ℝ) - 1 + (setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
      (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card := by ring
  rw [hnum] at hfrac
  exact lt_of_le_of_lt hcurv (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- **Second part of Theorem 1.1 (`thm_main_thm_min_card`, Section 1, p. 2)**:
If $k \le \min(|C_1|, |C_2|) - 1$, then $\kappa^\alpha(x, y) \le 0$ for every intercommunity edge
$xy$ between $C_1$ and $C_2$ (with no size ordering required between $C_1$ and $C_2$). -/
theorem thm_main_thm_min_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂)
    (hk : (incidentIntercommunityEdges G C₁ C₂).card ≤ min C₁.card C₂.card - 1)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 := by
  have hcurv := lazyOllivierRicci_threeComm_le G hC₁ hC₂ hdisj hx hy hadj hα₀ hα₁
  have hdx_pos : (0 : ℝ) < G.degree x := by exact_mod_cast G.degree_pos_of_adj hadj
  have hdy_pos : (0 : ℝ) < G.degree y := by exact_mod_cast G.degree_pos_of_adj hadj.symm
  have hC1_pos : 1 ≤ C₁.card := Finset.one_le_card.2 ⟨x, hx⟩
  have hC2_pos : 1 ≤ C₂.card := Finset.one_le_card.2 ⟨y, hy⟩
  have hdx_le := degree_x_le_card_add_A G hC₁ hdisj hx hy hadj
  have hdy_le := degree_y_le_card_add_F G hC₂ hdisj hx hy hadj
  have h1 : 1 ≤ ((C₁.card : ℝ) - 1 + (setA G C₁ C₂ x y).card + (setJ G C₁ C₂ x y).card +
      (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card) / (G.degree x : ℝ) := by
    rw [one_le_div hdx_pos]
    have hcast : (G.degree x : ℝ) + 1 ≤ (C₁.card : ℝ) + (setA G C₁ C₂ x y).card := by
      exact_mod_cast (by omega : G.degree x + 1 ≤ C₁.card + (setA G C₁ C₂ x y).card)
    have : (0 : ℝ) ≤ (setJ G C₁ C₂ x y).card +
        (setG G C₁ C₂ x y).card + (setH G C₁ C₂ x y).card := by positivity
    linarith
  have h2 : 1 ≤ ((C₂.card : ℝ) - 1 + (setF G C₁ C₂ x y).card) / (G.degree y : ℝ) := by
    rw [one_le_div hdy_pos]
    have hcast : (G.degree y : ℝ) + 1 ≤ (C₂.card : ℝ) + (setF G C₁ C₂ x y).card := by
      exact_mod_cast (by omega : G.degree y + 1 ≤ C₂.card + (setF G C₁ C₂ x y).card)
    linarith
  exact hcurv.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

/-! ### 3. Corollaries 1.2 and 1.3 -/

/-- The paper's algebraic simplification in the proof of Corollary 1.2 (Section 4, p. 9):
when $m = n \ge 1$, $\frac{-n + \sqrt{n^2 + 4(n - 1)(2n - 1)}}{2} = n - 1$. -/
theorem root_eq_sub_one_of_eq {n : ℝ} (hn : 1 ≤ n) :
    (-n + Real.sqrt (n ^ 2 + 4 * (n - 1) * (2 * n - 1))) / 2 = n - 1 := by
  have hsq : n ^ 2 + 4 * (n - 1) * (2 * n - 1) = (3 * n - 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]; ring

/-- **Corollary 1.2 (`cor_equal_community_sizes`, `cor:1`, Section 1 & Section 4, p. 2 & p. 9)**:
If $C_1, C_2$ are disjoint communities of equal size $n$ and $k \le n - 1$, then
$\kappa^\alpha(x, y) \le 0$ for every intercommunity edge $xy$ between $C_1$ and $C_2$ and every
$\alpha \in [0, 1]$. -/
theorem cor_equal_community_sizes (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) {n : ℕ} (hn₁ : C₁.card = n) (hn₂ : C₂.card = n)
    (hk : (incidentIntercommunityEdges G C₁ C₂).card ≤ n - 1)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 :=
  thm_main_thm_min_card G hC₁ hC₂ hdisj (by simpa [hn₁, hn₂] using hk) hx hy hadj hα₀ hα₁

/-- Strict negativity for equal-size communities: when $|C_1| = |C_2| = n$, $k < n - 1$, and
$\alpha \in [0, 1)$, every intercommunity edge has $\kappa^\alpha(x, y) < 0$. -/
theorem cor_equal_community_sizes_strict (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) {n : ℕ} (hn₁ : C₁.card = n) (hn₂ : C₂.card = n)
    (hk : (incidentIntercommunityEdges G C₁ C₂).card < n - 1)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    lazyOllivierRicci G α x y < 0 := by
  have hn_pos : 1 ≤ n := by rw [← hn₁]; exact Finset.one_le_card.2 ⟨x, hx⟩
  refine thm_main_thm_strict G hC₁ hC₂ hdisj (by omega) ?_ hx hy hadj hα₀ hα₁
  rw [hn₁, hn₂, root_eq_sub_one_of_eq (by exact_mod_cast hn_pos)]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_pos, Nat.cast_one]
  rw [← hcast]; exact_mod_cast hk

/-- **Corollary 1.3 (`cor_two_communities`, `cor:2`, Section 1 & Section 4, p. 2 & p. 9)**:
Suppose $G$ is partitioned into two communities $C_1, C_2$ ($C_1 \cup C_2 = V$) of sizes
$n = |C_1| \le |C_2| = m$, and let $k = |\text{intercommunityEdgesBetween } G\ C_1\ C_2|$ be the
number of intercommunity edges between $C_1$ and $C_2$. If
$k \le \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$, then $\kappa^\alpha(x, y) \le 0$ for every
intercommunity edge $xy$ between $C_1$ and $C_2$. -/
theorem cor_two_communities (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) (hunion : C₁ ∪ C₂ = Finset.univ) (hnm : C₁.card ≤ C₂.card)
    (hk : ((intercommunityEdgesBetween G C₁ C₂).card : ℝ) ≤
      (-(C₂.card : ℝ) +
        Real.sqrt ((C₂.card : ℝ) ^ 2 + 4 * ((C₂.card : ℝ) - 1) * (2 * (C₁.card : ℝ) - 1))) / 2)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 := by
  rw [← incidentIntercommunityEdges_eq_between_of_union_eq_univ G hunion] at hk
  exact thm_main_thm G hC₁ hC₂ hdisj hnm hk hx hy hadj hα₀ hα₁

/-- Equal-size ($m = n$, $k \le n - 1$) clause of Corollary 1.3 (`cor:2`). -/
theorem cor_two_communities_equal (G : SimpleGraph V) [DecidableRel G.Adj]
    {C₁ C₂ : Finset V} (hC₁ : IsCommunity G C₁) (hC₂ : IsCommunity G C₂)
    (hdisj : Disjoint C₁ C₂) (hunion : C₁ ∪ C₂ = Finset.univ)
    {n : ℕ} (hn₁ : C₁.card = n) (hn₂ : C₂.card = n)
    (hk : (intercommunityEdgesBetween G C₁ C₂).card ≤ n - 1)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 := by
  rw [← incidentIntercommunityEdges_eq_between_of_union_eq_univ G hunion] at hk
  exact cor_equal_community_sizes G hC₁ hC₂ hdisj hn₁ hn₂ hk hx hy hadj hα₀ hα₁

/-! ### 4. Community-Partition Formulations of Theorem 1.1 and Corollary 1.2 -/

/-- For a community partition `P` of `G` and communities `i, j : ι`, an edge belongs to
`incidentIntercommunityEdges G (P.community i) (P.community j)` iff it joins `P.community i` to
`P.community j`, or joins `P.community i ∪ P.community j` to some community `P.community l` with
`l ≠ i` and `l ≠ j`. -/
theorem mem_incidentIntercommunityEdges_iff_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} (P : CommunityPartition G ι) (i j : ι) (e : Sym2 V) :
    e ∈ incidentIntercommunityEdges G (P.community i) (P.community j) ↔
      e ∈ G.edgeFinset ∧
        ((∃ u ∈ P.community i, ∃ v ∈ P.community j, e = s(u, v)) ∨
          (∃ l : ι, l ≠ i ∧ l ≠ j ∧
            ∃ u ∈ P.community i ∪ P.community j, ∃ v ∈ P.community l, e = s(u, v))) := by
  rw [mem_incidentIntercommunityEdges, mem_intercommunityEdgesBetween,
    mem_intercommunityEdgesOutside]
  constructor
  · rintro (⟨he, h1⟩ | ⟨he, u, hu, v, hv, rfl⟩)
    · exact ⟨he, Or.inl h1⟩
    · obtain ⟨l, hvl⟩ := P.cover v
      have hv_not : v ∉ P.community i ∪ P.community j := (Finset.mem_sdiff.1 hv).2
      have hli : l ≠ i := fun h ↦ hv_not (Finset.mem_union_left _ (h ▸ hvl))
      have hlj : l ≠ j := fun h ↦ hv_not (Finset.mem_union_right _ (h ▸ hvl))
      exact ⟨he, Or.inr ⟨l, hli, hlj, u, hu, v, hvl, rfl⟩⟩
  · rintro ⟨he, h1 | ⟨l, hli, hlj, u, hu, v, hvl, rfl⟩⟩
    · exact Or.inl ⟨he, h1⟩
    · refine Or.inr ⟨he, u, hu, v, Finset.mem_sdiff.2 ⟨Finset.mem_univ v, fun hmem ↦ ?_⟩, rfl⟩
      rcases Finset.mem_union.1 hmem with hvi | hvj
      · exact hli (P.eq_of_mem_of_mem hvl hvi)
      · exact hlj (P.eq_of_mem_of_mem hvl hvj)

/-- For distinct communities `i ≠ j` in a partition `P`, every edge in
`incidentIntercommunityEdges G (P.community i) (P.community j)` is an intercommunity edge in the
sense of `IsIntercommunityEdge G P`. -/
theorem isIntercommunityEdge_of_mem_incidentIntercommunityEdges (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type*} (P : CommunityPartition G ι) {i j : ι} (hij : i ≠ j)
    {e : Sym2 V} (he : e ∈ incidentIntercommunityEdges G (P.community i) (P.community j)) :
    IsIntercommunityEdge G P e := by
  rcases (mem_incidentIntercommunityEdges_iff_partition G P i j e).1 he with
    ⟨hedge, ⟨u, hu, v, hv, rfl⟩ | ⟨l, hli, hlj, u, hu, v, hv, rfl⟩⟩
  · exact ⟨SimpleGraph.mem_edgeFinset.1 hedge, i, j, hij, u, hu, v, hv, rfl⟩
  · rcases Finset.mem_union.1 hu with hui | huj
    · exact ⟨SimpleGraph.mem_edgeFinset.1 hedge, i, l, hli.symm, u, hui, v, hv, rfl⟩
    · exact ⟨SimpleGraph.mem_edgeFinset.1 hedge, j, l, hlj.symm, u, huj, v, hv, rfl⟩

/-- **Main Theorem 1.1 on a `CommunityPartition` (`thm_main_thm_partition`)**:
Given a community partition `P` of `G` and distinct communities `i ≠ j` with
$|C_i| \le |C_j|$ and incident intercommunity edge count
$k \le \frac{-|C_j| + \sqrt{|C_j|^2 + 4(|C_j| - 1)(2|C_i| - 1)}}{2}$, every intercommunity edge
$xy$ between $C_i$ and $C_j$ satisfies $\kappa^\alpha(x, y) \le 0$ for all $\alpha \in [0, 1]$. -/
theorem thm_main_thm_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} (P : CommunityPartition G ι) {i j : ι} (hij : i ≠ j)
    (hnm : (P.community i).card ≤ (P.community j).card)
    (hk : ((incidentIntercommunityEdges G (P.community i) (P.community j)).card : ℝ) ≤
      (-((P.community j).card : ℝ) +
        Real.sqrt (((P.community j).card : ℝ) ^ 2 +
          4 * (((P.community j).card : ℝ) - 1) * (2 * ((P.community i).card : ℝ) - 1))) / 2)
    {x y : V} (hx : x ∈ P.community i) (hy : y ∈ P.community j) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 :=
  thm_main_thm G (P.isCommunity i) (P.isCommunity j) (P.pairwise_disjoint hij)
    hnm hk hx hy hadj hα₀ hα₁

/-- **Second clause of Theorem 1.1 on a `CommunityPartition` (`thm_main_thm_min_card_partition`)**:
If $k \le |C_l| - 1$ for every community $C_l$ in the partition `P` (i.e.,
$k \le \min_l |C_l| - 1$), then $\kappa^\alpha(x, y) \le 0$ for every intercommunity edge $xy$
between $C_i$ and $C_j$ ($i \ne j$) and every $\alpha \in [0, 1]$. -/
theorem thm_main_thm_min_card_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} (P : CommunityPartition G ι) {i j : ι} (hij : i ≠ j)
    (hk : ∀ l : ι, (incidentIntercommunityEdges G (P.community i) (P.community j)).card ≤
      (P.community l).card - 1)
    {x y : V} (hx : x ∈ P.community i) (hy : y ∈ P.community j) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 :=
  thm_main_thm_min_card G (P.isCommunity i) (P.isCommunity j) (P.pairwise_disjoint hij)
    (by have hi := hk i; have hj := hk j; omega) hx hy hadj hα₀ hα₁

/-- **Corollary 1.2 on a `CommunityPartition` (`cor_equal_community_sizes_partition`)**:
If every community $C_l$ of the partition `P` has size $n$ and the number of intercommunity edges
incident to $C_i \cup C_j$ ($i \ne j$) satisfies $k \le n - 1$, then $\kappa^\alpha(x, y) \le 0$
for every intercommunity edge $xy$ between $C_i$ and $C_j$ and every $\alpha \in [0, 1]$. -/
theorem cor_equal_community_sizes_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type*} (P : CommunityPartition G ι) {n : ℕ} (hcard : ∀ l : ι, (P.community l).card = n)
    {i j : ι} (hij : i ≠ j)
    (hk : (incidentIntercommunityEdges G (P.community i) (P.community j)).card ≤ n - 1)
    {x y : V} (hx : x ∈ P.community i) (hy : y ∈ P.community j) (hadj : G.Adj x y)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci G α x y ≤ 0 :=
  cor_equal_community_sizes G (P.isCommunity i) (P.isCommunity j) (P.pairwise_disjoint hij)
    (hcard i) (hcard j) hk hx hy hadj hα₀ hα₁

end Papers.arxiv_2407_06197

end
