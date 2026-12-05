module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.DiscretePaths
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embedding the Poincaré Half-Space into the Discrete Models (`arXiv:2402.14604`, Section 4)

This module formalizes Section 4 (`sec:embedding`) of Park and Vigneron (`arXiv:2402.14604`):
the cell-center embedding $b : \mathbb{H}^D \to \mathbb{B}^D$ and its $O(\log D)$ additive
distortion with respect to both $(\mathbb{B}^D, \ln 2 \cdot d_1)$ and
$(\mathbb{B}^D, \ln 2 \cdot d_2)$.

## Main definitions

* `embedToDisc`: the canonical embedding $b : \mathbb{H}^D \to \mathbb{B}^D$ sending $p \in
  \mathbb{H}^D$ to the maximum-level cell containing $p$.
* `geodesicHighest`, `verticalLiftLeft`, `verticalLiftRight`: the highest point $h$ on the
  hyperbolic geodesic segment between $p, q \in \mathbb{H}^D$, together with the vertical lifts
  $p', q'$ onto the horizontal hyperplane through $h$.
* `geodesicHasInteriorPeak`: predicate expressing that $h$ lies strictly between $p$ and $q$
  along the geodesic arc.

## Main results

* `arsinh_lt_log_add_one` (Equation `eq:UBarsin`): $\mathrm{arsinh}(x) < \ln x + 1$ for
  $x \ge 1$.
* `hypDist_embed_lt_log` (`lem:embedding1`): $d_H(p, b(p)) < \ln D$ for all $p \in \mathbb{H}^D$
  and $D \ge 2$.
* `hypDist_sub_vertical_bounds` (`lem:semicircle`): $0 \le d_H(p, q) - d_H(p, p') - d_H(q, q') < 2$.
* `d1_embed_vertical_le_five` (`lem:embedding0`): $d_1(b(p'), b(q')) \le 5$.
* `bridgeLevel_ge_log_height` (`lem:bridge_circle`): $\mathrm{lev}(p, q) \ge \log_2 z(h) -
  \frac{1}{2} \log_2 D - 1$ whenever $h$ lies strictly between $p$ and $q$ along the geodesic arc.
* `hypDist_of_isAncestor` (`lem:ancestor_circle`): $\ln 2 \cdot d_1(p, q) \le d_H(p, q) \le
  \ln 2 \cdot d_1(p, q) + \ln D + 2 + \ln 4$ when $q$ is an ancestor-or-equal of $p$.
* `hypDist_sub_log2_d1_bounds` (`lem:circle`): $-7 \ln 2 < d_H(p, q) - \ln 2 \cdot d_1(p, q) \le
  \ln D + 2 + 6 \ln 2$ for all $p, q \in \mathbb{B}^D$.
* `embed_additive_distortion` and `embed_additive_distortion_explicit` (`th:embedmain`):
  $|d_H(p, q) - \ln 2 \cdot d_1(b(p), b(q))| \le 3 \ln D + O(1)$ and
  $|d_H(p, q) - \ln 2 \cdot d_2(b(p), b(q))| \le 3 \ln D + O(1)$.
-/

public section

namespace Papers.arxiv_2402_14604

/-! ### Elementary analytic inequalities -/

private theorem two_five_le_exp_one : (5 : ℝ) / 2 ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [two_five_le_exp_one]

private theorem two_mul_arsinh_half_lt_one : 2 * Real.arsinh (1 / 2 : ℝ) < 1 := by
  have hexp_half : (79 : ℝ) / 48 ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he_pos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsinh : (1 / 2 : ℝ) < Real.sinh (1 / 2 : ℝ) := by
    rw [Real.sinh_eq, Real.exp_neg]
    have h1 : (1 : ℝ) < Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have hsq : Real.exp (1 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) ^ 2 - 1 := by nlinarith
      have hmul : 1 * Real.exp (1 / 2 : ℝ) <
          (Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) * Real.exp (1 / 2 : ℝ) := by
        rw [sub_mul, inv_mul_cancel₀ he_pos.ne']
        nlinarith
      exact lt_of_mul_lt_mul_right hmul he_pos.le
    linarith
  have hars : Real.arsinh (1 / 2 : ℝ) < 1 / 2 :=
    calc Real.arsinh (1 / 2 : ℝ)
        < Real.arsinh (Real.sinh (1 / 2 : ℝ)) := Real.arsinh_strictMono hsinh
      _ = 1 / 2 := Real.arsinh_sinh _
  linarith

/-- **Inequality `eq:UBarsin`** (`main.tex:559-560`): for all `x ≥ 1`,
`arsinh x < ln x + 1`. -/
theorem arsinh_lt_log_add_one {x : ℝ} (hx : 1 ≤ x) : Real.arsinh x < Real.log x + 1 := by
  have hxpos : 0 < x := by linarith
  have he : (5 : ℝ) / 2 ≤ Real.exp 1 := two_five_le_exp_one
  have hex_ge : (5 : ℝ) / 2 * x ≤ Real.exp 1 * x := by nlinarith
  have hex_pos : 0 < Real.exp 1 * x := by positivity
  have hinv_le : (Real.exp 1 * x)⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ hex_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    nlinarith
  have hsinh_gt : x < Real.sinh (Real.log x + 1) := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_add, Real.exp_log hxpos, mul_comm x (Real.exp 1)]
    nlinarith
  calc Real.arsinh x
      < Real.arsinh (Real.sinh (Real.log x + 1)) := Real.arsinh_strictMono hsinh_gt
    _ = Real.log x + 1 := Real.arsinh_sinh _

private theorem hypDist_eq_two_arsinh {D : ℕ} (p q : PoincareHalfSpace D) :
    hypDist p q =
      2 * Real.arsinh (PoincareHalfSpace.euclidDist p q / (2 * Real.sqrt (p.vert * q.vert))) := by
  have h := Real.arsinh_sinh (hypDist p q / 2)
  rw [sinh_half_hypDist] at h
  linarith

private theorem logb_two_zpow' (k : ℤ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb, Real.log_zpow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

private theorem int_floor_div_eq_ediv (x : ℝ) {k : ℤ} (hk : 0 < k) :
    ⌊x⌋ / k = ⌊x / (k : ℝ)⌋ := by
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  symm
  rw [Int.floor_eq_iff]
  have h1 : (⌊x⌋ / k) * k ≤ ⌊x⌋ := Int.ediv_mul_le ⌊x⌋ hk.ne'
  have h2 : ⌊x⌋ < (⌊x⌋ / k + 1) * k := by
    have hlt := Int.lt_ediv_add_one_mul_self ⌊x⌋ hk
    linarith
  have h1' : (((⌊x⌋ / k : ℤ) : ℝ) * (k : ℝ)) ≤ x := by
    have : (((⌊x⌋ / k) * k : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
    push_cast at this
    exact this.trans (Int.floor_le x)
  have h2' : x < ((((⌊x⌋ / k : ℤ) : ℝ) + 1) * (k : ℝ)) := by
    have : (⌊x⌋ : ℝ) + 1 ≤ (((⌊x⌋ / k + 1) * k : ℤ) : ℝ) := by
      have : ⌊x⌋ + 1 ≤ (⌊x⌋ / k + 1) * k := by omega
      exact_mod_cast this
    push_cast at this
    exact (Int.lt_floor_add_one x).trans_le this
  constructor
  · exact (le_div_iff₀ hk_r).mpr h1'
  · exact (div_lt_iff₀ hk_r).mpr h2'

/-! ### The embedding `b : ℍ^D → 𝔹^D` -/

/-- The canonical embedding `b : ℍ^D → 𝔹^D` (`main.tex:554-556`) mapping `p ∈ ℍ^D` to the
maximum-level cell containing `p`. -/
noncomputable def embedToDisc {D : ℕ} (p : PoincareHalfSpace D) : DiscPoint D where
  level := ⌊Real.logb 2 p.vert⌋
  coord r := ⌊p.horiz r / (2 : ℝ) ^ (⌊Real.logb 2 p.vert⌋ : ℤ)⌋

@[simp]
theorem embedToDisc_level {D : ℕ} (p : PoincareHalfSpace D) :
    (embedToDisc p).level = ⌊Real.logb 2 p.vert⌋ := by
  rfl

theorem embedToDisc_coord {D : ℕ} (p : PoincareHalfSpace D) (r : Fin (D - 1)) :
    (embedToDisc p).coord r = ⌊p.horiz r / (2 : ℝ) ^ (embedToDisc p).level⌋ := by
  rfl

theorem two_zpow_embedToDisc_level_le {D : ℕ} (p : PoincareHalfSpace D) :
    (2 : ℝ) ^ (embedToDisc p).level ≤ p.vert := by
  rw [embedToDisc_level, ← Real.rpow_intCast]
  calc (2 : ℝ) ^ (⌊Real.logb 2 p.vert⌋ : ℝ)
      ≤ (2 : ℝ) ^ Real.logb 2 p.vert :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
    _ = p.vert := Real.rpow_logb two_pos (by norm_num) p.vert_pos

theorem vert_lt_two_zpow_embedToDisc_level_succ {D : ℕ} (p : PoincareHalfSpace D) :
    p.vert < (2 : ℝ) ^ ((embedToDisc p).level + 1) := by
  rw [embedToDisc_level, ← Real.rpow_intCast]
  push_cast
  calc p.vert = (2 : ℝ) ^ Real.logb 2 p.vert :=
        (Real.rpow_logb two_pos (by norm_num) p.vert_pos).symm
    _ < (2 : ℝ) ^ ((⌊Real.logb 2 p.vert⌋ : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)

/-- Every point `p ∈ ℍ^D` lies inside the cell `𝒞(b(p))`. -/
theorem mem_cell_embedToDisc {D : ℕ} (p : PoincareHalfSpace D) :
    p ∈ (embedToDisc p).cell := by
  rw [DiscPoint.mem_cell_iff]
  refine ⟨two_zpow_embedToDisc_level_le p, (vert_lt_two_zpow_embedToDisc_level_succ p).le,
    fun r => ?_⟩
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (embedToDisc p).level := by positivity
  rw [embedToDisc_coord]
  constructor
  · exact (le_div_iff₀ h2).mp (Int.floor_le _)
  · push_cast
    exact ((div_lt_iff₀ h2).mp (Int.lt_floor_add_one _)).le

/-- `embedToDisc p` has the maximum level among all cells containing `p` (`main.tex:556`). -/
theorem level_le_embedToDisc_level_of_mem_cell {D : ℕ} {p : PoincareHalfSpace D}
    {c : DiscPoint D} (hc : p ∈ c.cell) : c.level ≤ (embedToDisc p).level := by
  have hlo : (2 : ℝ) ^ c.level ≤ p.vert := (DiscPoint.mem_cell_iff.mp hc).1
  have hhi : p.vert < (2 : ℝ) ^ ((embedToDisc p).level + 1) :=
    vert_lt_two_zpow_embedToDisc_level_succ p
  have hlt : (2 : ℝ) ^ c.level < (2 : ℝ) ^ ((embedToDisc p).level + 1) := lt_of_le_of_lt hlo hhi
  have hlt_i : c.level < (embedToDisc p).level + 1 :=
    (zpow_right_strictMono₀ one_lt_two).lt_iff_lt.mp hlt
  omega

/-- On discrete cell centers `q ∈ 𝔹^D`, `embedToDisc (q.toPoincare) = q`. -/
@[simp]
theorem embedToDisc_toPoincare {D : ℕ} (q : DiscPoint D) :
    embedToDisc q.toPoincare = q := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ q.level := by positivity
  have hhalf : (2 : ℝ) ^ (q.level - 1) = (2 : ℝ) ^ q.level / 2 := by
    rw [zpow_sub_one₀ two_ne_zero]; ring
  have hnext : (2 : ℝ) ^ (q.level + 1) = 2 * (2 : ℝ) ^ q.level := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  have hlev : (embedToDisc q.toPoincare).level = q.level := by
    rw [embedToDisc_level, Int.floor_eq_iff]
    have hlo : (2 : ℝ) ^ q.level ≤ q.toPoincare.vert := by
      rw [DiscPoint.vert_toPoincare, hhalf]; linarith
    have hhi : q.toPoincare.vert < (2 : ℝ) ^ (q.level + 1) := by
      rw [DiscPoint.vert_toPoincare, hhalf, hnext]; linarith
    constructor
    · have := Real.logb_le_logb_of_le one_lt_two h2 hlo
      rwa [logb_two_zpow'] at this
    · have := Real.logb_lt_logb one_lt_two q.toPoincare.vert_pos hhi
      rw [logb_two_zpow'] at this
      exact_mod_cast this
  ext r
  · rw [embedToDisc_coord, hlev, DiscPoint.horiz_toPoincare, mul_div_cancel_right₀ _ h2.ne']
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  · exact hlev

/-- Raising a point vertically sends its embedded cell to an ancestor-or-equal cell. -/
theorem embedToDisc_isAncestorOrEq_of_horiz_eq {D : ℕ} {p p' : PoincareHalfSpace D}
    (hx : p.horiz = p'.horiz) (hz : p.vert ≤ p'.vert) :
    DiscPoint.IsAncestorOrEq (embedToDisc p') (embedToDisc p) := by
  have hlev : (embedToDisc p).level ≤ (embedToDisc p').level := by
    rw [embedToDisc_level, embedToDisc_level]
    exact Int.floor_mono (Real.logb_le_logb_of_le one_lt_two p.vert_pos hz)
  set m := ((embedToDisc p').level - (embedToDisc p).level).toNat
  have hm : (embedToDisc p').level = (embedToDisc p).level + (m : ℤ) := by omega
  have heq : (embedToDisc p).ancestor m = embedToDisc p' := by
    ext r
    · rw [DiscPoint.ancestor_coord, embedToDisc_coord, embedToDisc_coord, ← hx, hm,
        zpow_add₀ two_ne_zero, zpow_natCast, ← div_div]
      have hk : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
      have hcast : ((2 ^ m : ℤ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
      rw [← hcast]
      exact int_floor_div_eq_ediv _ hk
    · rw [DiscPoint.ancestor_level, hm]
  rw [← heq]
  exact DiscPoint.isAncestorOrEq_of_ancestor (embedToDisc p) m

/-! ### Lemma `lem:embedding1`: `d_H(p, b(p)) < ln D` -/

/-- **Lemma `lem:embedding1`** (`main.tex:564-565`):
For any `D ≥ 2` and `p ∈ ℍ^D`, `d_H(p, b(p)) < ln D`. -/
theorem hypDist_embed_lt_log {D : ℕ} (hD : 2 ≤ D) (p : PoincareHalfSpace D) :
    hypDist p (embedToDisc p).toPoincare < Real.log D := by
  set b := embedToDisc p
  set i := b.level
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hhalf : (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ i / 2 := by
    rw [zpow_sub_one₀ two_ne_zero]; ring
  have hnext : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by
    rw [zpow_add_one₀ two_ne_zero]; ring
  have hmem := DiscPoint.mem_cell_iff.mp (mem_cell_embedToDisc p)
  have hvert_diff : (p.vert - b.toPoincare.vert) ^ 2 ≤ ((2 : ℝ) ^ i / 2) ^ 2 := by
    rw [DiscPoint.vert_toPoincare, hhalf]
    have h1 : (2 : ℝ) ^ i ≤ p.vert := hmem.1
    have h2 : p.vert ≤ 2 * (2 : ℝ) ^ i := by linarith [hmem.2.1, hnext]
    nlinarith
  have hhoriz_sq : ‖p.horiz - b.toPoincare.horiz‖ ^ 2 ≤
      ((D - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i / 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ r : Fin (D - 1), ‖(p.horiz - b.toPoincare.horiz).ofLp r‖ ^ 2
        ≤ ∑ _r : Fin (D - 1), ((2 : ℝ) ^ i / 2) ^ 2 := by
          apply Finset.sum_le_sum
          intro r _
          have hr := hmem.2.2 r
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, DiscPoint.horiz_toPoincare]
          push_cast at hr
          nlinarith
      _ = ((D - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i / 2) ^ 2 := by
          simp [Finset.sum_const]
  have hDcast : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
    have : (D - 1) + 1 = D := by omega
    exact_mod_cast this
  have heucl_sq : PoincareHalfSpace.euclidDist p b.toPoincare ^ 2 ≤
      (D : ℝ) * ((2 : ℝ) ^ i) ^ 2 / 4 := by
    rw [PoincareHalfSpace.euclidDist_sq]
    nlinarith [hhoriz_sq, hvert_diff, hDcast]
  have hprod : (3 : ℝ) / 2 * ((2 : ℝ) ^ i) ^ 2 ≤ p.vert * b.toPoincare.vert := by
    rw [DiscPoint.vert_toPoincare, hhalf]
    have h1 : (2 : ℝ) ^ i ≤ p.vert := hmem.1
    nlinarith
  set t := PoincareHalfSpace.euclidDist p b.toPoincare /
    (2 * Real.sqrt (p.vert * b.toPoincare.vert))
  have ht_nn : 0 ≤ t := div_nonneg (PoincareHalfSpace.euclidDist_nonneg _ _) (by positivity)
  have ht_sq : t ^ 2 ≤ (D : ℝ) / 24 := by
    have hp := p.vert_pos
    have hb := b.toPoincare.vert_pos
    have hden_pos : 0 < 4 * (p.vert * b.toPoincare.vert) := by positivity
    have hsq_den : (2 * Real.sqrt (p.vert * b.toPoincare.vert)) ^ 2 =
        4 * (p.vert * b.toPoincare.vert) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [show t ^ 2 = PoincareHalfSpace.euclidDist p b.toPoincare ^ 2 /
        (4 * (p.vert * b.toPoincare.vert)) by rw [div_pow, hsq_den]]
    rw [div_le_iff₀ hden_pos]
    have h2i_sq : 0 < ((2 : ℝ) ^ i) ^ 2 := sq_pos_of_pos h2i
    nlinarith
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hDge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsinh_half : Real.sinh (Real.log D / 2) = ((D : ℝ) - 1) / (2 * Real.sqrt D) := by
    rw [Real.sinh_eq, Real.exp_neg]
    have hexp : Real.exp (Real.log D / 2) = Real.sqrt D := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hDpos]
      ring_nf
    rw [hexp]
    have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt hDpos.le
    have hsr : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
    field_simp [hsr]
    linarith
  have hsinh_nn : 0 ≤ Real.sinh (Real.log D / 2) := by
    rw [hsinh_half]; exact div_nonneg (by linarith) (by positivity)
  have ht_lt_sinh : t < Real.sinh (Real.log D / 2) := by
    have hsq_lt : t ^ 2 < Real.sinh (Real.log D / 2) ^ 2 := by
      refine lt_of_le_of_lt ht_sq ?_
      rw [hsinh_half, div_pow, mul_pow, Real.sq_sqrt hDpos.le]
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    nlinarith
  have hars : Real.arsinh t < Real.log D / 2 :=
    calc Real.arsinh t
        < Real.arsinh (Real.sinh (Real.log D / 2)) := Real.arsinh_strictMono ht_lt_sinh
      _ = Real.log D / 2 := Real.arsinh_sinh _
  rw [hypDist_eq_two_arsinh]
  linarith

/-! ### Geodesic apex, vertical lifts, and Lemmas `lem:semicircle` / `lem:embedding0` -/

/-- Predicate asserting that the highest point `h` of the geodesic segment between `p` and `q`
lies strictly in its interior (`0 < t < d`, i.e., `|z(p)² - z(q)²| < ‖x(p) - x(q)‖²`). -/
def geodesicHasInteriorPeak {D : ℕ} (p q : PoincareHalfSpace D) : Prop :=
  let d := ‖p.horiz - q.horiz‖
  0 < d ^ 2 + q.vert ^ 2 - p.vert ^ 2 ∧ 0 < d ^ 2 + p.vert ^ 2 - q.vert ^ 2

/-- The highest point `h` on the hyperbolic geodesic segment between `p` and `q`
(`main.tex:581`). -/
noncomputable def geodesicHighest {D : ℕ} (p q : PoincareHalfSpace D) : PoincareHalfSpace D :=
  let d := ‖p.horiz - q.horiz‖
  if h : 0 < d ^ 2 + q.vert ^ 2 - p.vert ^ 2 ∧ 0 < d ^ 2 + p.vert ^ 2 - q.vert ^ 2 then
    let t := (d ^ 2 + q.vert ^ 2 - p.vert ^ 2) / (2 * d)
    let R := Real.sqrt (t ^ 2 + p.vert ^ 2)
    PoincareHalfSpace.mk' ((1 - t / d) • p.horiz + (t / d) • q.horiz) R
      (Real.sqrt_pos.mpr (by have := p.vert_pos; positivity))
  else if p.vert ≤ q.vert then q else p

/-- The point `p'` vertically above `p` at the height of `geodesicHighest p q` (`main.tex:582`). -/
noncomputable def verticalLiftLeft {D : ℕ} (p q : PoincareHalfSpace D) : PoincareHalfSpace D :=
  PoincareHalfSpace.mk' p.horiz (geodesicHighest p q).vert (geodesicHighest p q).vert_pos

/-- The point `q'` vertically above `q` at the height of `geodesicHighest p q` (`main.tex:582`). -/
noncomputable def verticalLiftRight {D : ℕ} (p q : PoincareHalfSpace D) : PoincareHalfSpace D :=
  PoincareHalfSpace.mk' q.horiz (geodesicHighest p q).vert (geodesicHighest p q).vert_pos

@[simp]
theorem verticalLiftLeft_horiz {D : ℕ} (p q : PoincareHalfSpace D) :
    (verticalLiftLeft p q).horiz = p.horiz := by
  rfl

@[simp]
theorem verticalLiftRight_horiz {D : ℕ} (p q : PoincareHalfSpace D) :
    (verticalLiftRight p q).horiz = q.horiz := by
  rfl

@[simp]
theorem verticalLiftLeft_vert {D : ℕ} (p q : PoincareHalfSpace D) :
    (verticalLiftLeft p q).vert = (geodesicHighest p q).vert := by
  rfl

@[simp]
theorem verticalLiftRight_vert {D : ℕ} (p q : PoincareHalfSpace D) :
    (verticalLiftRight p q).vert = (geodesicHighest p q).vert := by
  rfl

theorem vert_le_geodesicHighest_left {D : ℕ} (p q : PoincareHalfSpace D) :
    p.vert ≤ (geodesicHighest p q).vert := by
  unfold geodesicHighest
  dsimp only
  split_ifs with h hpq
  · exact le_trans (by rw [Real.sqrt_sq p.vert_pos.le])
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((‖p.horiz - q.horiz‖ ^ 2 + q.vert ^ 2 -
        p.vert ^ 2) / (2 * ‖p.horiz - q.horiz‖))]))
  · exact hpq
  · exact le_rfl

theorem vert_le_geodesicHighest_right {D : ℕ} (p q : PoincareHalfSpace D) :
    q.vert ≤ (geodesicHighest p q).vert := by
  unfold geodesicHighest
  dsimp only
  split_ifs with h hpq
  · have hd_pos : 0 < ‖p.horiz - q.horiz‖ := by
      have hd_sq : 0 < ‖p.horiz - q.horiz‖ ^ 2 := by linarith [h.1, h.2]
      by_contra hle
      push Not at hle
      have h0 : ‖p.horiz - q.horiz‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0] at hd_sq; norm_num at hd_sq
    set d := ‖p.horiz - q.horiz‖
    set t := (d ^ 2 + q.vert ^ 2 - p.vert ^ 2) / (2 * d)
    have hdt : t ^ 2 + p.vert ^ 2 = (d - t) ^ 2 + q.vert ^ 2 := by
      simp only [t]
      field_simp [hd_pos.ne']
      ring
    change q.vert ≤ Real.sqrt (t ^ 2 + p.vert ^ 2)
    rw [hdt]
    exact le_trans (by rw [Real.sqrt_sq q.vert_pos.le])
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d - t)]))
  · exact le_rfl
  · linarith

/-- If `z(h) > max(z(p), z(q))`, then `h` lies strictly in the interior of the geodesic arc. -/
theorem geodesicHasInteriorPeak_of_vert_lt {D : ℕ} {p q : PoincareHalfSpace D}
    (hp : p.vert < (geodesicHighest p q).vert) (hq : q.vert < (geodesicHighest p q).vert) :
    geodesicHasInteriorPeak p q := by
  by_contra hnot
  unfold geodesicHighest at hp hq
  dsimp only at hp hq
  have hnot' : ¬ (0 < ‖p.horiz - q.horiz‖ ^ 2 + q.vert ^ 2 - p.vert ^ 2 ∧
      0 < ‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 - q.vert ^ 2) := hnot
  simp only [hnot', ↓reduceDIte] at hp hq
  split_ifs at hp hq
  · exact lt_irrefl _ hq
  · exact lt_irrefl _ hp

/-- When `h` is an interior peak of the geodesic from `p` to `q`, we have the exact radius
equations and geodesic additivity `d_H(p, q) = d_H(p, h) + d_H(h, q)`. -/
private theorem geodesicHighest_interior_props {D : ℕ} {p q : PoincareHalfSpace D}
    (hpeak : geodesicHasInteriorPeak p q) :
    let d := ‖p.horiz - q.horiz‖
    let t := (d ^ 2 + q.vert ^ 2 - p.vert ^ 2) / (2 * d)
    let h := geodesicHighest p q
    0 < d ∧ 0 < t ∧ t < d ∧
    h.vert ^ 2 = t ^ 2 + p.vert ^ 2 ∧
    h.vert ^ 2 = (d - t) ^ 2 + q.vert ^ 2 ∧
    ‖p.horiz - h.horiz‖ = t ∧
    ‖h.horiz - q.horiz‖ = d - t ∧
    hypDist p q = hypDist p h + hypDist h q := by
  set d := ‖p.horiz - q.horiz‖
  have hd_sq : 0 < d ^ 2 := by linarith [hpeak.1, hpeak.2]
  have hd_pos : 0 < d := by
    by_contra hle; push Not at hle
    have h0 : d = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hd_sq; norm_num at hd_sq
  set t := (d ^ 2 + q.vert ^ 2 - p.vert ^ 2) / (2 * d)
  have ht_pos : 0 < t := div_pos hpeak.1 (by positivity)
  have hdt_eq : d - t = (d ^ 2 + p.vert ^ 2 - q.vert ^ 2) / (2 * d) := by
    simp only [t]; field_simp [hd_pos.ne']; ring
  have hdt_pos : 0 < d - t := by rw [hdt_eq]; exact div_pos hpeak.2 (by positivity)
  have ht_lt : t < d := by linarith
  set h := geodesicHighest p q
  have hh_def : h = PoincareHalfSpace.mk' ((1 - t / d) • p.horiz + (t / d) • q.horiz)
      (Real.sqrt (t ^ 2 + p.vert ^ 2))
      (Real.sqrt_pos.mpr (by have := p.vert_pos; positivity)) := by
    have hpeak' : 0 < ‖p.horiz - q.horiz‖ ^ 2 + q.vert ^ 2 - p.vert ^ 2 ∧
        0 < ‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 - q.vert ^ 2 := hpeak
    simp only [h, geodesicHighest, d, t, hpeak', and_self, ↓reduceDIte]
  have hR_sq1 : h.vert ^ 2 = t ^ 2 + p.vert ^ 2 := by
    rw [hh_def]; exact Real.sq_sqrt (by positivity)
  have hR_sq2 : h.vert ^ 2 = (d - t) ^ 2 + q.vert ^ 2 := by
    rw [hR_sq1]; simp only [t]; field_simp [hd_pos.ne']; ring
  have hph_horiz : ‖p.horiz - h.horiz‖ = t := by
    have hvec : p.horiz - h.horiz = (t / d) • (p.horiz - q.horiz) := by
      rw [hh_def]; simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht_pos hd_pos)]
    change (t / d) * d = t
    exact div_mul_cancel₀ t hd_pos.ne'
  have hhq_horiz : ‖h.horiz - q.horiz‖ = d - t := by
    have hvec : h.horiz - q.horiz = (1 - t / d) • (p.horiz - q.horiz) := by
      rw [hh_def]; simp only [sub_smul, one_smul, smul_sub]
      abel
    have hpos1 : 0 < 1 - t / d := by
      rw [sub_pos, div_lt_one hd_pos]; exact ht_lt
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos1]
    change (1 - t / d) * d = d - t
    field_simp [hd_pos.ne']
  -- Exact geodesic additivity via `cosh`
  have hcosh_ph : Real.cosh (hypDist p h) = h.vert / p.vert := by
    rw [cosh_hypDist, hph_horiz]
    have hp := p.vert_pos
    have hR := h.vert_pos
    field_simp [hp.ne', hR.ne']
    linarith [hR_sq1]
  have hcosh_hq : Real.cosh (hypDist h q) = h.vert / q.vert := by
    rw [cosh_hypDist, hhq_horiz]
    have hq := q.vert_pos
    have hR := h.vert_pos
    field_simp [hq.ne', hR.ne']
    linarith [hR_sq2]
  have hsinh_ph : Real.sinh (hypDist p h) = t / p.vert := by
    have hp := p.vert_pos
    have hnn : 0 ≤ Real.sinh (hypDist p h) := Real.sinh_nonneg_iff.mpr (hypDist_nonneg p h)
    have hsq : Real.sinh (hypDist p h) ^ 2 = (t / p.vert) ^ 2 := by
      have h1 := Real.cosh_sq_sub_sinh_sq (hypDist p h)
      rw [hcosh_ph] at h1
      have h2 : (h.vert / p.vert) ^ 2 - 1 = (t / p.vert) ^ 2 := by
        field_simp [hp.ne']; linarith [hR_sq1]
      linarith
    nlinarith [div_pos ht_pos hp]
  have hsinh_hq : Real.sinh (hypDist h q) = (d - t) / q.vert := by
    have hq := q.vert_pos
    have hnn : 0 ≤ Real.sinh (hypDist h q) := Real.sinh_nonneg_iff.mpr (hypDist_nonneg h q)
    have hsq : Real.sinh (hypDist h q) ^ 2 = ((d - t) / q.vert) ^ 2 := by
      have h1 := Real.cosh_sq_sub_sinh_sq (hypDist h q)
      rw [hcosh_hq] at h1
      have h2 : (h.vert / q.vert) ^ 2 - 1 = ((d - t) / q.vert) ^ 2 := by
        field_simp [hq.ne']; linarith [hR_sq2]
      linarith
    nlinarith [div_pos hdt_pos hq]
  have hadd : hypDist p q = hypDist p h + hypDist h q := by
    have hcosh_eq : Real.cosh (hypDist p q) = Real.cosh (hypDist p h + hypDist h q) := by
      rw [Real.cosh_add, hcosh_ph, hcosh_hq, hsinh_ph, hsinh_hq, cosh_hypDist]
      have hp := p.vert_pos
      have hq := q.vert_pos
      change (d ^ 2 + p.vert ^ 2 + q.vert ^ 2) / (2 * p.vert * q.vert) = _
      field_simp [hp.ne', hq.ne']
      nlinarith [hR_sq1, hR_sq2]
    exact Real.cosh_strictMonoOn.injOn (hypDist_nonneg p q)
      (add_nonneg (hypDist_nonneg p h) (hypDist_nonneg h q)) hcosh_eq
  exact ⟨hd_pos, ht_pos, ht_lt, hR_sq1, hR_sq2, hph_horiz, hhq_horiz, hadd⟩

private theorem hypDist_same_height_lt_one {D : ℕ} {u v : PoincareHalfSpace D}
    (hz : u.vert = v.vert) (hd : ‖u.horiz - v.horiz‖ < u.vert) :
    hypDist u v < 1 := by
  have hu : 0 < u.vert := u.vert_pos
  have heucl : PoincareHalfSpace.euclidDist u v = ‖u.horiz - v.horiz‖ := by
    have hsq : PoincareHalfSpace.euclidDist u v ^ 2 = ‖u.horiz - v.horiz‖ ^ 2 := by
      rw [PoincareHalfSpace.euclidDist_sq, hz, sub_self, zero_pow two_ne_zero, add_zero]
    rw [← Real.sqrt_sq (PoincareHalfSpace.euclidDist_nonneg u v), hsq,
      Real.sqrt_sq (norm_nonneg _)]
  have harg : PoincareHalfSpace.euclidDist u v / (2 * Real.sqrt (u.vert * v.vert)) < 1 / 2 := by
    rw [heucl, ← hz, Real.sqrt_mul_self hu.le]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hars : Real.arsinh
      (PoincareHalfSpace.euclidDist u v / (2 * Real.sqrt (u.vert * v.vert))) <
      Real.arsinh (1 / 2 : ℝ) :=
    Real.arsinh_strictMono harg
  rw [hypDist_eq_two_arsinh]
  linarith [two_mul_arsinh_half_lt_one]

/-- **Lemma `lem:semicircle`** (`main.tex:592-595`):
For any `p, q ∈ ℍ^D`, `0 ≤ d_H(p, q) - d_H(p, p') - d_H(q, q') < 2`. -/
theorem hypDist_sub_vertical_bounds {D : ℕ} (p q : PoincareHalfSpace D) :
    0 ≤ hypDist p q - hypDist p (verticalLiftLeft p q) - hypDist q (verticalLiftRight p q) ∧
    hypDist p q - hypDist p (verticalLiftLeft p q) - hypDist q (verticalLiftRight p q) < 2 := by
  set p' := verticalLiftLeft p q
  set q' := verticalLiftRight p q
  set h := geodesicHighest p q
  by_cases hpeak : geodesicHasInteriorPeak p q
  · obtain ⟨_, ht_pos, ht_lt, hR_sq1, hR_sq2, hph_horiz, hhq_horiz, hadd⟩ :=
      geodesicHighest_interior_props hpeak
    have hp_le : hypDist p p' ≤ hypDist p h := by
      rw [hypDist_vertical_abs (p := p) (q := p') rfl]
      exact abs_log_height_le_hypDist p h
    have hq_le : hypDist q q' ≤ hypDist h q := by
      rw [hypDist_comm h q, hypDist_vertical_abs (p := q) (q := q') rfl]
      exact abs_log_height_le_hypDist q h
    have ht_lt_R : ‖p'.horiz - h.horiz‖ < p'.vert := by
      rw [verticalLiftLeft_horiz, verticalLiftLeft_vert, hph_horiz]
      have hp := p.vert_pos
      have hR := h.vert_pos
      nlinarith
    have hdt_lt_R : ‖h.horiz - q'.horiz‖ < h.vert := by
      rw [verticalLiftRight_horiz, hhq_horiz]
      have hq := q.vert_pos
      have hR := h.vert_pos
      nlinarith
    have hp'_lt : hypDist p' h < 1 := hypDist_same_height_lt_one rfl ht_lt_R
    have hq'_lt : hypDist h q' < 1 := hypDist_same_height_lt_one rfl hdt_lt_R
    have htri1 : hypDist p h ≤ hypDist p p' + hypDist p' h := hypDist_triangle p p' h
    have htri2 : hypDist h q ≤ hypDist h q' + hypDist q' q := hypDist_triangle h q' q
    rw [hypDist_comm q' q] at htri2
    constructor <;> linarith
  · have hnot' : ¬ (0 < ‖p.horiz - q.horiz‖ ^ 2 + q.vert ^ 2 - p.vert ^ 2 ∧
        0 < ‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 - q.vert ^ 2) := hpeak
    by_cases hpq : p.vert ≤ q.vert
    · -- `h = q`, so `q' = q` and `‖p.horiz - q.horiz‖ < q.vert`
      have hh_eq : geodesicHighest p q = q := by
        simp only [geodesicHighest, hnot', ↓reduceDIte, hpq, ↓reduceIte]
      have hq'_eq : q' = q := by ext <;> simp [q', hh_eq]
      have hp_le : hypDist p p' ≤ hypDist p q := by
        rw [hypDist_vertical_abs (p := p) (q := p') rfl, verticalLiftLeft_vert, hh_eq]
        exact abs_log_height_le_hypDist p q
      have hd_lt : ‖p'.horiz - q.horiz‖ < p'.vert := by
        rw [verticalLiftLeft_horiz, verticalLiftLeft_vert, hh_eq]
        have hle_sq : ‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 ≤ q.vert ^ 2 := by
          by_contra hgt; push Not at hgt
          apply hnot'
          exact ⟨by nlinarith [p.vert_pos, q.vert_pos], by linarith⟩
        have hp := p.vert_pos
        have hq := q.vert_pos
        nlinarith [norm_nonneg (p.horiz - q.horiz)]
      have hp'q_lt : hypDist p' q < 1 :=
        hypDist_same_height_lt_one (by rw [verticalLiftLeft_vert, hh_eq]) hd_lt
      have htri : hypDist p q ≤ hypDist p p' + hypDist p' q := hypDist_triangle p p' q
      rw [hq'_eq, hypDist_self]
      constructor <;> linarith
    · -- `q.vert < p.vert`, so `h = p`, `p' = p`, and `‖p.horiz - q.horiz‖ < p.vert`
      have hh_eq : geodesicHighest p q = p := by
        simp only [geodesicHighest, hnot', ↓reduceDIte, hpq, ↓reduceIte]
      have hp'_eq : p' = p := by ext <;> simp [p', hh_eq]
      have hq_le : hypDist q q' ≤ hypDist p q := by
        rw [hypDist_comm p q, hypDist_vertical_abs (p := q) (q := q') rfl,
          verticalLiftRight_vert, hh_eq]
        exact abs_log_height_le_hypDist q p
      have hd_lt : ‖p.horiz - q'.horiz‖ < p.vert := by
        rw [verticalLiftRight_horiz]
        have hle_sq : ‖p.horiz - q.horiz‖ ^ 2 + q.vert ^ 2 ≤ p.vert ^ 2 := by
          by_contra hgt; push Not at hgt
          apply hnot'
          exact ⟨by linarith, by nlinarith [p.vert_pos, q.vert_pos]⟩
        have hp := p.vert_pos
        have hq := q.vert_pos
        nlinarith [norm_nonneg (p.horiz - q.horiz)]
      have hpq'_lt : hypDist p q' < 1 :=
        hypDist_same_height_lt_one (by rw [verticalLiftRight_vert, hh_eq]) hd_lt
      have htri : hypDist p q ≤ hypDist p q' + hypDist q' q := hypDist_triangle p q' q
      rw [hypDist_comm q' q] at htri
      rw [hp'_eq, hypDist_self]
      constructor <;> linarith

/-- **Lemma `lem:embedding0`** (`main.tex:627-629`):
With `p̂ = b(p')` and `q̂ = b(q')`, we have `d_1(p̂, q̂) ≤ 5`. -/
theorem d1_embed_vertical_le_five {D : ℕ} (p q : PoincareHalfSpace D) :
    d1 (embedToDisc (verticalLiftLeft p q)) (embedToDisc (verticalLiftRight p q)) ≤ 5 := by
  set p' := verticalLiftLeft p q
  set q' := verticalLiftRight p q
  set h := geodesicHighest p q
  have hlev : (embedToDisc p').level = (embedToDisc q').level := by
    simp [p', q']
  -- In every case, `‖p.horiz - q.horiz‖ < 2 * h.vert`
  have hd_lt : ‖p.horiz - q.horiz‖ < 2 * h.vert := by
    by_cases hpeak : geodesicHasInteriorPeak p q
    · obtain ⟨_, _, _, hR_sq1, hR_sq2, _, _, _⟩ := geodesicHighest_interior_props hpeak
      have hp := p.vert_pos
      have hq := q.vert_pos
      have hR := h.vert_pos
      set d := ‖p.horiz - q.horiz‖
      set t := (d ^ 2 + q.vert ^ 2 - p.vert ^ 2) / (2 * d)
      have ht_lt_R : t < h.vert := by nlinarith
      have hdt_lt_R : d - t < h.vert := by nlinarith
      linarith
    · have hnot' : ¬ (0 < ‖p.horiz - q.horiz‖ ^ 2 + q.vert ^ 2 - p.vert ^ 2 ∧
          0 < ‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 - q.vert ^ 2) := hpeak
      by_cases hpq : p.vert ≤ q.vert
      · have hh_eq : h = q := by
          simp only [h, geodesicHighest, hnot', ↓reduceDIte, hpq, ↓reduceIte]
        have hle_sq : ‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 ≤ q.vert ^ 2 := by
          by_contra hgt; push Not at hgt
          exact hnot' ⟨by nlinarith [p.vert_pos, q.vert_pos], by linarith⟩
        rw [hh_eq]
        nlinarith [p.vert_pos, q.vert_pos, norm_nonneg (p.horiz - q.horiz)]
      · have hh_eq : h = p := by
          simp only [h, geodesicHighest, hnot', ↓reduceDIte, hpq, ↓reduceIte]
        have hle_sq : ‖p.horiz - q.horiz‖ ^ 2 + q.vert ^ 2 ≤ p.vert ^ 2 := by
          by_contra hgt; push Not at hgt
          exact hnot' ⟨by linarith, by nlinarith [p.vert_pos, q.vert_pos]⟩
        rw [hh_eq]
        nlinarith [p.vert_pos, q.vert_pos, norm_nonneg (p.horiz - q.horiz)]
  -- Since `h.vert < 2^{i + 1} = 2 * 2^i`, we have `‖p.horiz - q.horiz‖ < 4 * 2^i`
  set i := (embedToDisc p').level
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hvert_lt : h.vert < 2 * (2 : ℝ) ^ i := by
    have hlt := vert_lt_two_zpow_embedToDisc_level_succ p'
    rw [zpow_add_one₀ two_ne_zero] at hlt
    change h.vert < (2 : ℝ) ^ i * 2 at hlt
    linarith
  have hhd_le : DiscPoint.horizDist (embedToDisc p') (embedToDisc q') ≤ 4 := by
    rw [DiscPoint.horizDist_le_iff]
    intro r
    rw [embedToDisc_coord, embedToDisc_coord, ← hlev]
    have hcoord_le : |p.horiz r - q.horiz r| ≤ ‖p.horiz - q.horiz‖ := by
      have h := PiLp.norm_apply_le (p.horiz - q.horiz) r
      simpa [Real.norm_eq_abs] using h
    have habs : |p.horiz r / (2 : ℝ) ^ i - q.horiz r / (2 : ℝ) ^ i| < 4 := by
      rw [← sub_div, abs_div, abs_of_pos h2i, div_lt_iff₀ h2i]
      linarith
    have h1 := Int.floor_le (p.horiz r / (2 : ℝ) ^ i)
    have h2 := Int.lt_floor_add_one (p.horiz r / (2 : ℝ) ^ i)
    have h3 := Int.floor_le (q.horiz r / (2 : ℝ) ^ i)
    have h4 := Int.lt_floor_add_one (q.horiz r / (2 : ℝ) ^ i)
    have hdiff_lt : ((⌊p.horiz r / (2 : ℝ) ^ i⌋ - ⌊q.horiz r / (2 : ℝ) ^ i⌋ : ℤ) : ℝ) < 5 := by
      push_cast; linarith [(abs_lt.mp habs).2]
    have hdiff_gt :
        (-5 : ℝ) < ((⌊p.horiz r / (2 : ℝ) ^ i⌋ - ⌊q.horiz r / (2 : ℝ) ^ i⌋ : ℤ) : ℝ) := by
      push_cast; linarith [(abs_lt.mp habs).1]
    have hi1 : ⌊p.horiz r / (2 : ℝ) ^ i⌋ - ⌊q.horiz r / (2 : ℝ) ^ i⌋ < 5 := by
      exact_mod_cast hdiff_lt
    have hi2 : -5 < ⌊p.horiz r / (2 : ℝ) ^ i⌋ - ⌊q.horiz r / (2 : ℝ) ^ i⌋ := by
      exact_mod_cast hdiff_gt
    change (⌊p.horiz r / (2 : ℝ) ^ i⌋ - ⌊q.horiz r / (2 : ℝ) ^ i⌋).natAbs ≤ 4
    omega
  exact (d1_le_horizDist hlev).trans (hhd_le.trans (by omega))

/-! ### Lemma `lem:bridge_circle` -/

/-- **Lemma `lem:bridge_circle`** (`main.tex:654-659`, strengthened to all `p, q ∈ 𝔹^D` whenever
`h` lies strictly between `p` and `q` along the geodesic arc):
`lev(p, q) ≥ log₂(z(h)) - (1 / 2) log₂(D) - 1`. -/
theorem bridgeLevel_ge_log_height {D : ℕ} (hD : 2 ≤ D) {p q : DiscPoint D}
    (hpeak : geodesicHasInteriorPeak p.toPoincare q.toPoincare) :
    Real.logb 2 (geodesicHighest p.toPoincare q.toPoincare).vert -
        Real.logb 2 (D : ℝ) / 2 - 1 ≤ (bridgeLevel p q : ℝ) := by
  obtain ⟨_, _, _, hR_sq1, hR_sq2, _, _, _⟩ := geodesicHighest_interior_props hpeak
  set h := geodesicHighest p.toPoincare q.toPoincare
  set i := bridgeLevel p q
  set d := ‖p.toPoincare.horiz - q.toPoincare.horiz‖
  set t := (d ^ 2 + q.toPoincare.vert ^ 2 - p.toPoincare.vert ^ 2) / (2 * d)
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  -- `R² ≤ d² / 4 + max(z(p), z(q))²` since `min(t, d - t) ≤ d / 2`
  have hR_le : h.vert ^ 2 ≤ d ^ 2 / 4 + max p.toPoincare.vert q.toPoincare.vert ^ 2 := by
    rcases le_total t (d - t) with hle | hle
    · have ht_half : t ≤ d / 2 := by linarith
      have ht_nn : 0 ≤ t := by
        have := (geodesicHighest_interior_props hpeak).2.1; exact this.le
      have htsq : t ^ 2 ≤ (d / 2) ^ 2 := pow_le_pow_left₀ ht_nn ht_half 2
      have hv : p.toPoincare.vert ^ 2 ≤ max p.toPoincare.vert q.toPoincare.vert ^ 2 :=
        pow_le_pow_left₀ p.toPoincare.vert_pos.le (le_max_left _ _) 2
      linarith [hR_sq1]
    · have hdt_half : d - t ≤ d / 2 := by linarith
      have hdt_nn : 0 ≤ d - t := by
        have := (geodesicHighest_interior_props hpeak).2.2.1; linarith
      have hdtsq : (d - t) ^ 2 ≤ (d / 2) ^ 2 := pow_le_pow_left₀ hdt_nn hdt_half 2
      have hv : q.toPoincare.vert ^ 2 ≤ max p.toPoincare.vert q.toPoincare.vert ^ 2 :=
        pow_le_pow_left₀ q.toPoincare.vert_pos.le (le_max_right _ _) 2
      linarith [hR_sq2]
  -- Bound `d² / 4 ≤ (D - 1) * (2^i)²` from `‖x(p) - x(q)‖_∞ < 2^{i+1}`
  have hd_sq_le : d ^ 2 / 4 ≤ ((D - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 := by
    have hinf := linfHorizDist_lt_two_pow_bridgeLevel_succ p q
    have hnext : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by
      rw [zpow_add_one₀ two_ne_zero]; ring
    have hsq_sum : d ^ 2 ≤ ((D - 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ i) ^ 2 := by
      rw [show d = ‖p.toPoincare.horiz - q.toPoincare.horiz‖ from rfl, PiLp.norm_sq_eq_of_L2]
      calc ∑ r : Fin (D - 1), ‖(p.toPoincare.horiz - q.toPoincare.horiz).ofLp r‖ ^ 2
          ≤ ∑ _r : Fin (D - 1), (2 * (2 : ℝ) ^ i) ^ 2 := by
            apply Finset.sum_le_sum
            intro r _
            have hr : |p.toPoincare.horiz r - q.toPoincare.horiz r| ≤ 2 * (2 : ℝ) ^ i := by
              have h1 := abs_horiz_sub_le_linfHorizDist p q r
              linarith [hinf, hnext]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            rw [← sq_abs (p.toPoincare.horiz r - q.toPoincare.horiz r)]
            exact pow_le_pow_left₀ (abs_nonneg _) hr 2
        _ = ((D - 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ i) ^ 2 := by simp [Finset.sum_const]
    linarith
  -- Bound `max(z(p), z(q))² ≤ (9 / 4) * (2^i)²`
  have hmax_le : max p.toPoincare.vert q.toPoincare.vert ≤ 3 / 2 * (2 : ℝ) ^ i := by
    have hhalf : (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ i / 2 := by
      rw [zpow_sub_one₀ two_ne_zero]; ring
    have hp_le : p.toPoincare.vert ≤ 3 / 2 * (2 : ℝ) ^ i := by
      rw [DiscPoint.vert_toPoincare]
      have h1 : (2 : ℝ) ^ (p.level - 1) ≤ (2 : ℝ) ^ (i - 1) :=
        zpow_le_zpow_right₀ one_le_two (by linarith [le_bridgeLevel_left p q])
      linarith [hhalf]
    have hq_le : q.toPoincare.vert ≤ 3 / 2 * (2 : ℝ) ^ i := by
      rw [DiscPoint.vert_toPoincare]
      have h1 : (2 : ℝ) ^ (q.level - 1) ≤ (2 : ℝ) ^ (i - 1) :=
        zpow_le_zpow_right₀ one_le_two (by linarith [le_bridgeLevel_right p q])
      linarith [hhalf]
    exact max_le hp_le hq_le
  have hmax_sq : max p.toPoincare.vert q.toPoincare.vert ^ 2 ≤ 9 / 4 * ((2 : ℝ) ^ i) ^ 2 := by
    have hnn : 0 ≤ max p.toPoincare.vert q.toPoincare.vert :=
      le_trans p.toPoincare.vert_pos.le (le_max_left _ _)
    calc max p.toPoincare.vert q.toPoincare.vert ^ 2
        ≤ (3 / 2 * (2 : ℝ) ^ i) ^ 2 := pow_le_pow_left₀ hnn hmax_le 2
      _ = 9 / 4 * ((2 : ℝ) ^ i) ^ 2 := by ring
  -- Combine: `h.vert² ≤ (D + 5/4) * (2^i)² ≤ 4 * D * (2^i)² = 2^{2i + 2} * D`
  have hDcast : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
    have : (D - 1) + 1 = D := by omega
    exact_mod_cast this
  have hDge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hR_bound : h.vert ^ 2 ≤ (2 : ℝ) ^ (2 * i + 2) * (D : ℝ) := by
    have hpow : (2 : ℝ) ^ (2 * i + 2) = 4 * ((2 : ℝ) ^ i) ^ 2 := by
      rw [zpow_add₀ two_ne_zero, show (2 : ℤ) * i = i + i by ring, zpow_add₀ two_ne_zero]
      norm_num; ring
    rw [hpow]
    have h2i_sq : 0 ≤ ((2 : ℝ) ^ i) ^ 2 := sq_nonneg _
    nlinarith [hR_le, hd_sq_le, hmax_sq, hDcast]
  -- Take `logb 2`
  have hlog := Real.logb_le_logb_of_le one_lt_two (sq_pos_of_pos h.vert_pos) hR_bound
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), logb_two_zpow'] at hlog
  push_cast at hlog
  linarith

/-! ### Lemmas `lem:ancestor_circle` and `lem:circle` -/

/-- **Lemma `lem:ancestor_circle`** (`main.tex:678-681`, generalized to `IsAncestorOrEq`):
If `D ≥ 2` and `q` is an ancestor-or-equal of `p` in `𝔹^D`, then
`ln 2 * d_1(p, q) ≤ d_H(p, q) ≤ ln 2 * d_1(p, q) + ln D + 2 + ln 4`. -/
theorem hypDist_of_isAncestorOrEq {D : ℕ} (hD : 2 ≤ D) {p q : DiscPoint D}
    (hanc : DiscPoint.IsAncestorOrEq q p) :
    Real.log 2 * (d1 p q : ℝ) ≤ hypDist p.toPoincare q.toPoincare ∧
    hypDist p.toPoincare q.toPoincare ≤
      Real.log 2 * (d1 p q : ℝ) + Real.log D + 2 + Real.log 4 := by
  have hlev : p.level ≤ q.level := (DiscPoint.isAncestorOrEq_iff.mp hanc).1
  have hd1 : d1 p q = (q.level - p.level).toNat := d1_of_isAncestorOrEq hanc
  have hdiff_r : ((d1 p q : ℕ) : ℝ) = ((q.level - p.level : ℤ) : ℝ) := by
    rw [hd1]
    have : ((q.level - p.level).toNat : ℤ) = q.level - p.level := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · -- Lower bound: `ln 2 * (j - i) = |ln(z(q) / z(p))| ≤ d_H(p, q)`
    have hratio : q.toPoincare.vert / p.toPoincare.vert = (2 : ℝ) ^ (q.level - p.level) := by
      rw [DiscPoint.vert_toPoincare, DiscPoint.vert_toPoincare]
      rw [mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_sub₀ two_ne_zero]
      congr 1; omega
    have hlog : Real.log (q.toPoincare.vert / p.toPoincare.vert) =
        Real.log 2 * (d1 p q : ℝ) := by
      rw [hratio, Real.log_zpow, hdiff_r]; ring
    calc Real.log 2 * (d1 p q : ℝ)
        ≤ |Real.log (q.toPoincare.vert / p.toPoincare.vert)| := by
          rw [hlog]; exact le_abs_self _
      _ ≤ hypDist p.toPoincare q.toPoincare := abs_log_height_le_hypDist _ _
  · -- Upper bound via `‖p - q‖ ≤ 2^{j + 1} √D` and `arsinh_lt_log_add_one`
    set i := p.level
    set j := q.level
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2i : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hhoriz_sq : ‖p.toPoincare.horiz - q.toPoincare.horiz‖ ^ 2 ≤
        ((D - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ r : Fin (D - 1), ‖(p.toPoincare.horiz - q.toPoincare.horiz).ofLp r‖ ^ 2
          ≤ ∑ _r : Fin (D - 1), ((2 : ℝ) ^ j / 2) ^ 2 := by
            apply Finset.sum_le_sum
            intro r _
            have hp_in := horiz_toPoincare_strict_mem_ancestor hanc r
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            rw [DiscPoint.horiz_toPoincare q r]
            change (q.coord r : ℝ) * (2 : ℝ) ^ j < p.toPoincare.horiz.ofLp r ∧
              p.toPoincare.horiz.ofLp r < ((q.coord r + 1 : ℤ) : ℝ) * (2 : ℝ) ^ j at hp_in
            push_cast at hp_in
            nlinarith
        _ = ((D - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j / 2) ^ 2 := by simp [Finset.sum_const]
    have hvert_diff : (p.toPoincare.vert - q.toPoincare.vert) ^ 2 ≤ (3 / 2 * (2 : ℝ) ^ j) ^ 2 := by
      have hhalf_j : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j / 2 := by
        rw [zpow_sub_one₀ two_ne_zero]; ring
      have hq_v : q.toPoincare.vert = 3 / 2 * (2 : ℝ) ^ j := by
        rw [DiscPoint.vert_toPoincare, hhalf_j]; ring
      have hp_pos : 0 < p.toPoincare.vert := p.toPoincare.vert_pos
      have hp_le_q : p.toPoincare.vert ≤ q.toPoincare.vert := by
        rw [DiscPoint.vert_toPoincare, DiscPoint.vert_toPoincare]
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i - 1 ≤ j - 1 by omega)
        linarith
      nlinarith
    have hDcast : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
      have : (D - 1) + 1 = D := by omega
      exact_mod_cast this
    have hDge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have heucl_sq : PoincareHalfSpace.euclidDist p.toPoincare q.toPoincare ^ 2 ≤
        4 * (D : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
      rw [PoincareHalfSpace.euclidDist_sq]
      have h2j_sq : 0 ≤ ((2 : ℝ) ^ j) ^ 2 := sq_nonneg _
      nlinarith [hhoriz_sq, hvert_diff, hDcast]
    set X := (2 : ℝ) ^ (((j - i + 2 : ℤ) : ℝ) / 2) * Real.sqrt D
    have hX_ge_one : 1 ≤ X := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((j - i + 2 : ℤ) : ℝ) / 2) := by
        apply Real.one_le_rpow one_le_two
        have : (0 : ℝ) ≤ ((j - i + 2 : ℤ) : ℝ) := by
          exact_mod_cast (show (0 : ℤ) ≤ j - i + 2 by omega)
        linarith
      have h2 : (1 : ℝ) ≤ Real.sqrt D := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      nlinarith
    have harg_le : PoincareHalfSpace.euclidDist p.toPoincare q.toPoincare /
        (2 * Real.sqrt (p.toPoincare.vert * q.toPoincare.vert)) ≤ X := by
      have hden_pos : 0 < 2 * Real.sqrt (p.toPoincare.vert * q.toPoincare.vert) := by
        have hp := p.toPoincare.vert_pos; have hq := q.toPoincare.vert_pos; positivity
      rw [div_le_iff₀ hden_pos]
      have hsq_lhs : PoincareHalfSpace.euclidDist p.toPoincare q.toPoincare ^ 2 ≤
          (X * (2 * Real.sqrt (p.toPoincare.vert * q.toPoincare.vert))) ^ 2 := by
        have hX_sq : X ^ 2 = (2 : ℝ) ^ (j - i + 2) * (D : ℝ) := by
          simp only [X, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ D)]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
          rw [show ((j - i + 2 : ℤ) : ℝ) / 2 * (2 : ℕ) = ((j - i + 2 : ℤ) : ℝ) by push_cast; ring]
          rw [Real.rpow_intCast]
        have hhalf_i : (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ i / 2 := by
          rw [zpow_sub_one₀ two_ne_zero]; ring
        have hhalf_j : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j / 2 := by
          rw [zpow_sub_one₀ two_ne_zero]; ring
        have hprod_eq : p.toPoincare.vert * q.toPoincare.vert =
            9 / 4 * ((2 : ℝ) ^ i * (2 : ℝ) ^ j) := by
          rw [DiscPoint.vert_toPoincare, DiscPoint.vert_toPoincare, hhalf_i, hhalf_j]; ring
        have hrhs : (X * (2 * Real.sqrt (p.toPoincare.vert * q.toPoincare.vert))) ^ 2 =
            36 * (D : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
          rw [mul_pow, hX_sq, mul_pow, Real.sq_sqrt (by
            have := p.toPoincare.vert_pos; have := q.toPoincare.vert_pos; positivity), hprod_eq]
          have hpow : (2 : ℝ) ^ (j - i + 2) * ((2 : ℝ) ^ i * (2 : ℝ) ^ j) =
              4 * ((2 : ℝ) ^ j) ^ 2 := by
            rw [show (2 : ℝ) ^ (j - i + 2) * ((2 : ℝ) ^ i * (2 : ℝ) ^ j) =
                ((2 : ℝ) ^ (j - i + 2) * (2 : ℝ) ^ i) * (2 : ℝ) ^ j by ring]
            rw [← zpow_add₀ two_ne_zero, show j - i + 2 + i = j + 2 by omega,
              zpow_add₀ two_ne_zero]
            norm_num; ring
          calc (2 : ℝ) ^ (j - i + 2) * (D : ℝ) * (2 ^ 2 * (9 / 4 * ((2 : ℝ) ^ i * (2 : ℝ) ^ j)))
              = 9 * (D : ℝ) * ((2 : ℝ) ^ (j - i + 2) * ((2 : ℝ) ^ i * (2 : ℝ) ^ j)) := by ring
            _ = 9 * (D : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) := by rw [hpow]
            _ = 36 * (D : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by ring
        rw [hrhs]
        have : 0 ≤ (D : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by positivity
        linarith
      have hrhs_nn : 0 ≤ X * (2 * Real.sqrt (p.toPoincare.vert * q.toPoincare.vert)) :=
        mul_nonneg (by linarith) hden_pos.le
      nlinarith [PoincareHalfSpace.euclidDist_nonneg p.toPoincare q.toPoincare, hrhs_nn]
    have hars : hypDist p.toPoincare q.toPoincare < 2 * (Real.log X + 1) := by
      rw [hypDist_eq_two_arsinh]
      have h1 := Real.arsinh_strictMono.monotone harg_le
      have h2 := arsinh_lt_log_add_one hX_ge_one
      linarith
    have hlogX : 2 * Real.log X = Real.log 2 * (d1 p q : ℝ) + Real.log D + Real.log 4 := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      simp only [X]
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_rpow two_pos, Real.log_sqrt (by positivity)]
      rw [hdiff_r, hlog4]
      push_cast
      ring
    linarith

/-- Strict-ancestor specialization of `lem:ancestor_circle` (`main.tex:678-681`). -/
theorem hypDist_of_isAncestor {D : ℕ} (hD : 2 ≤ D) {p q : DiscPoint D}
    (hanc : DiscPoint.IsAncestor q p) :
    Real.log 2 * (d1 p q : ℝ) ≤ hypDist p.toPoincare q.toPoincare ∧
    hypDist p.toPoincare q.toPoincare ≤
      Real.log 2 * (d1 p q : ℝ) + Real.log D + 2 + Real.log 4 :=
  hypDist_of_isAncestorOrEq hD (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc))

/-- **Lemma `lem:circle`** (`main.tex:717-722`):
For all `D ≥ 2` and `p, q ∈ 𝔹^D`,
`-7 * ln 2 < d_H(p, q) - ln 2 * d_1(p, q) ≤ ln D + 2 + 6 * ln 2`. -/
theorem hypDist_sub_log2_d1_bounds {D : ℕ} (hD : 2 ≤ D) (p q : DiscPoint D) :
    -7 * Real.log 2 < hypDist p.toPoincare q.toPoincare - Real.log 2 * (d1 p q : ℝ) ∧
    hypDist p.toPoincare q.toPoincare - Real.log 2 * (d1 p q : ℝ) ≤
      Real.log D + 2 + 6 * Real.log 2 := by
  -- WLOG `p.level ≤ q.level`
  suffices haux : ∀ a b : DiscPoint D, a.level ≤ b.level →
      -7 * Real.log 2 < hypDist a.toPoincare b.toPoincare - Real.log 2 * (d1 a b : ℝ) ∧
      hypDist a.toPoincare b.toPoincare - Real.log 2 * (d1 a b : ℝ) ≤
        Real.log D + 2 + 6 * Real.log 2 by
    rcases le_total p.level q.level with hle | hle
    · exact haux p q hle
    · rw [hypDist_comm, d1_comm]
      exact haux q p hle
  intro a b hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hanc : DiscPoint.IsAncestorOrEq b a
  · obtain ⟨hlo, hhi⟩ := hypDist_of_isAncestorOrEq hD hanc
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    constructor <;> linarith
  · have hanc_rev : ¬ DiscPoint.IsAncestorOrEq a b := by
      intro h
      have hba : b.level ≤ a.level := (DiscPoint.isAncestorOrEq_iff.mp h).1
      have heq_lev : a.level = b.level := le_antisymm hab hba
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp h with rfl | hstrict
      · exact hanc (DiscPoint.isAncestorOrEq_of_ancestor a 0)
      · have := (DiscPoint.isAncestor_iff_level_lt.mp hstrict).1
        omega
    set a' := verticalLiftLeft a.toPoincare b.toPoincare
    set b' := verticalLiftRight a.toPoincare b.toPoincare
    set h := geodesicHighest a.toPoincare b.toPoincare
    set aHat := embedToDisc a'
    set bHat := embedToDisc b'
    have hanc_a : DiscPoint.IsAncestorOrEq aHat a := by
      have := embedToDisc_isAncestorOrEq_of_horiz_eq (p := a.toPoincare) (p' := a')
        rfl (vert_le_geodesicHighest_left _ _)
      rwa [embedToDisc_toPoincare] at this
    have hanc_b : DiscPoint.IsAncestorOrEq bHat b := by
      have := embedToDisc_isAncestorOrEq_of_horiz_eq (p := b.toPoincare) (p' := b')
        rfl (vert_le_geodesicHighest_right _ _)
      rwa [embedToDisc_toPoincare] at this
    have hj_eq : aHat.level = bHat.level := by simp [aHat, bHat, a', b']
    set j := aHat.level
    have hia : a.level ≤ j := (DiscPoint.isAncestorOrEq_iff.mp hanc_a).1
    have hib : b.level ≤ j := by
      have := (DiscPoint.isAncestorOrEq_iff.mp hanc_b).1
      omega
    have hd1_a : d1 a aHat = (j - a.level).toNat := d1_of_isAncestorOrEq hanc_a
    have hd1_b : d1 b bHat = (j - b.level).toNat := by
      rw [d1_of_isAncestorOrEq hanc_b, ← hj_eq]
    have hd1_a_r : (d1 a aHat : ℝ) = ((j - a.level : ℤ) : ℝ) := by
      rw [hd1_a]
      have : ((j - a.level).toNat : ℤ) = j - a.level := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hd1_b_r : (d1 b bHat : ℝ) = ((j - b.level : ℤ) : ℝ) := by
      rw [hd1_b]
      have : ((j - b.level).toNat : ℤ) = j - b.level := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    -- Step 1: `d_1(a, b) ≤ d_1(a, aHat) + d_1(b, bHat) + 5`
    have hd1_upper : (d1 a b : ℝ) ≤ (d1 a aHat : ℝ) + (d1 b bHat : ℝ) + 5 := by
      have h5 : d1 aHat bHat ≤ 5 := d1_embed_vertical_le_five a.toPoincare b.toPoincare
      have htri1 := d1_triangle a aHat b
      have htri2 := d1_triangle aHat bHat b
      rw [d1_comm bHat b] at htri2
      exact_mod_cast (by omega : d1 a b ≤ d1 a aHat + d1 b bHat + 5)
    -- Step 2: `d_1(a, aHat) + d_1(b, bHat) - d_1(a, b) ≤ 4 + log₂ D`
    have hd1_lower :
        (d1 a aHat : ℝ) + (d1 b bHat : ℝ) - (d1 a b : ℝ) ≤ 4 + Real.logb 2 (D : ℝ) := by
      by_cases hbj : b.level = j
      · have h0 : d1 b bHat = 0 := by rw [hd1_b, hbj]; simp
        have hlev_le : (j - a.level : ℤ) ≤ (d1 a b : ℤ) := by
          have := abs_level_sub_le_d1 a b
          have h1 := (abs_le.mp this).1
          omega
        have hlev_r : (d1 a aHat : ℝ) ≤ (d1 a b : ℝ) := by
          rw [hd1_a_r]; exact_mod_cast hlev_le
        have hlogD_nn : 0 ≤ Real.logb 2 (D : ℝ) :=
          Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ D by omega))
        rw [h0]; push_cast; linarith
      · have hblt : b.level < j := lt_of_le_of_ne hib hbj
        -- Both `z(a)` and `z(b)` are strictly below `2^j ≤ h.vert`, so `h` is an interior peak!
        have h2j_le : (2 : ℝ) ^ j ≤ h.vert := two_zpow_embedToDisc_level_le a'
        have hz_lt : ∀ c : DiscPoint D, c.level < j → c.toPoincare.vert < h.vert := by
          intro c hc
          rw [DiscPoint.vert_toPoincare]
          have h1 : (2 : ℝ) ^ (c.level + 1) ≤ (2 : ℝ) ^ j :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          have h2 : (2 : ℝ) ^ (c.level + 1) = 4 * (2 : ℝ) ^ (c.level - 1) := by
            have : c.level + 1 = (c.level - 1) + 2 := by omega
            rw [this, zpow_add₀ two_ne_zero]; norm_num; ring
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (c.level - 1) := by positivity
          linarith
        have hpeak : geodesicHasInteriorPeak a.toPoincare b.toPoincare :=
          geodesicHasInteriorPeak_of_vert_lt (hz_lt a (by omega)) (hz_lt b hblt)
        have hbl_ge := bridgeLevel_ge_log_height hD hpeak
        have hlogh_ge : (j : ℝ) ≤ Real.logb 2 h.vert := by
          have := Real.logb_le_logb_of_le one_lt_two (by positivity) h2j_le
          rwa [logb_two_zpow'] at this
        have hd2_eq := d2_eq_of_incomparable hanc hanc_rev
        have hd2_ge : ((bridgeLevel a b - a.level : ℤ) : ℝ) + 1 +
            ((bridgeLevel a b - b.level : ℤ) : ℝ) = (d2 a b : ℝ) := by
          rw [hd2_eq]
          have h1 : ((bridgeLevel a b - a.level).toNat : ℤ) = bridgeLevel a b - a.level :=
            Int.toNat_of_nonneg (by linarith [le_bridgeLevel_left a b])
          have h2 : ((bridgeLevel a b - b.level).toNat : ℤ) = bridgeLevel a b - b.level :=
            Int.toNat_of_nonneg (by linarith [le_bridgeLevel_right a b])
          have h3 : ((bridgeLevel a b - a.level).toNat + 1 +
              (bridgeLevel a b - b.level).toNat : ℤ) =
              (bridgeLevel a b - a.level) + 1 + (bridgeLevel a b - b.level) := by omega
          exact_mod_cast h3.symm
        have hd12 : (d2 a b : ℝ) ≤ (d1 a b : ℝ) + 2 := by
          exact_mod_cast (d1_le_d2_le_d1_add_two a b).2
        rw [hd1_a_r, hd1_b_r]
        push_cast at hd2_ge ⊢
        linarith
    -- Step 3: vertical distance comparison `|d_H(c, c') - (j - lev(c)) ln 2| < ln 2`
    have h2j_lo : (2 : ℝ) ^ j ≤ h.vert := two_zpow_embedToDisc_level_le a'
    have h2j_hi : h.vert < (2 : ℝ) ^ (j + 1) := vert_lt_two_zpow_embedToDisc_level_succ a'
    have hvert_approx : ∀ (c : DiscPoint D) (c' : PoincareHalfSpace D),
        c'.horiz = c.toPoincare.horiz → c'.vert = h.vert →
        c.toPoincare.vert ≤ c'.vert →
        -Real.log 2 < hypDist c.toPoincare c' - ((j - c.level : ℤ) : ℝ) * Real.log 2 ∧
        hypDist c.toPoincare c' - ((j - c.level : ℤ) : ℝ) * Real.log 2 < Real.log 2 := by
      intro c c' hcx hcz hcle
      rw [hypDist_vertical hcx.symm hcle, hcz]
      have hhalf_c : (2 : ℝ) ^ (c.level - 1) = (2 : ℝ) ^ c.level / 2 := by
        rw [zpow_sub_one₀ two_ne_zero]; ring
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c.level := by positivity
      have hcv : c.toPoincare.vert = 3 / 2 * (2 : ℝ) ^ c.level := by
        rw [DiscPoint.vert_toPoincare, hhalf_c]; ring
      have hratio_lo : (2 : ℝ) ^ (j - c.level - 1) < h.vert / c.toPoincare.vert := by
        rw [lt_div_iff₀ c.toPoincare.vert_pos, hcv]
        have hpow : (2 : ℝ) ^ (j - c.level - 1) * (2 : ℝ) ^ c.level = (2 : ℝ) ^ j / 2 := by
          rw [← zpow_add₀ two_ne_zero, show j - c.level - 1 + c.level = j - 1 by omega,
            zpow_sub_one₀ two_ne_zero]
          ring
        have hmul : (2 : ℝ) ^ (j - c.level - 1) * (3 / 2 * (2 : ℝ) ^ c.level) =
            3 / 4 * (2 : ℝ) ^ j := by
          calc (2 : ℝ) ^ (j - c.level - 1) * (3 / 2 * (2 : ℝ) ^ c.level)
              = 3 / 2 * ((2 : ℝ) ^ (j - c.level - 1) * (2 : ℝ) ^ c.level) := by ring
            _ = 3 / 2 * ((2 : ℝ) ^ j / 2) := by rw [hpow]
            _ = 3 / 4 * (2 : ℝ) ^ j := by ring
        linarith
      have hratio_hi : h.vert / c.toPoincare.vert < (2 : ℝ) ^ (j - c.level + 1) := by
        rw [div_lt_iff₀ c.toPoincare.vert_pos, hcv]
        have hnext : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
          rw [zpow_add_one₀ two_ne_zero]; ring
        have hpow : (2 : ℝ) ^ (j - c.level + 1) * (2 : ℝ) ^ c.level = 2 * (2 : ℝ) ^ j := by
          rw [← zpow_add₀ two_ne_zero, show j - c.level + 1 + c.level = j + 1 by omega, hnext]
        have hmul : (2 : ℝ) ^ (j - c.level + 1) * (3 / 2 * (2 : ℝ) ^ c.level) =
            3 * (2 : ℝ) ^ j := by
          calc (2 : ℝ) ^ (j - c.level + 1) * (3 / 2 * (2 : ℝ) ^ c.level)
              = 3 / 2 * ((2 : ℝ) ^ (j - c.level + 1) * (2 : ℝ) ^ c.level) := by ring
            _ = 3 / 2 * (2 * (2 : ℝ) ^ j) := by rw [hpow]
            _ = 3 * (2 : ℝ) ^ j := by ring
        linarith
      have hlog_lo := Real.log_lt_log (by positivity) hratio_lo
      have hlog_hi := Real.log_lt_log (div_pos h.vert_pos c.toPoincare.vert_pos) hratio_hi
      rw [Real.log_zpow] at hlog_lo hlog_hi
      push_cast at hlog_lo hlog_hi ⊢
      constructor <;> linarith
    have ha_app := hvert_approx a a' rfl rfl (vert_le_geodesicHighest_left _ _)
    have hb_app := hvert_approx b b' rfl rfl (vert_le_geodesicHighest_right _ _)
    have hsemi := hypDist_sub_vertical_bounds a.toPoincare b.toPoincare
    have hlogD : Real.log 2 * Real.logb 2 (D : ℝ) = Real.log D := by
      rw [Real.logb, mul_div_cancel₀ _ hlog2.ne']
    have hsum_lo : -5 * Real.log 2 ≤
        Real.log 2 * ((d1 a aHat : ℝ) + (d1 b bHat : ℝ) - (d1 a b : ℝ)) := by
      nlinarith [hd1_upper, hlog2]
    have hsum_hi : Real.log 2 * ((d1 a aHat : ℝ) + (d1 b bHat : ℝ) - (d1 a b : ℝ)) ≤
        Real.log D + 4 * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hd1_lower hlog2.le
      linarith [hlogD]
    rw [hd1_a_r, hd1_b_r] at hsum_lo hsum_hi
    constructor <;>
      linarith [ha_app.1, ha_app.2, hb_app.1, hb_app.2, hsemi.1, hsemi.2, hsum_lo, hsum_hi]

/-! ### Theorem `th:embedmain`: `O(log D)` additive distortion on `ℍ^D` -/

/-- **Theorem `th:embedmain` (explicit constants)** (`main.tex:783-787`):
For all `D ≥ 2` and `p, q ∈ ℍ^D`,
`|d_H(p, q) - ln 2 * d_1(b(p), b(q))| ≤ 3 ln D + (2 + 6 ln 2)` and
`|d_H(p, q) - ln 2 * d_2(b(p), b(q))| ≤ 3 ln D + (2 + 8 ln 2)`. -/
theorem embed_additive_distortion_explicit {D : ℕ} (hD : 2 ≤ D) (p q : PoincareHalfSpace D) :
    |hypDist p q - Real.log 2 * (d1 (embedToDisc p) (embedToDisc q) : ℝ)| ≤
      3 * Real.log D + (2 + 6 * Real.log 2) ∧
    |hypDist p q - Real.log 2 * (d2 (embedToDisc p) (embedToDisc q) : ℝ)| ≤
      3 * Real.log D + (2 + 8 * Real.log 2) := by
  have hp := hypDist_embed_lt_log hD p
  have hq := hypDist_embed_lt_log hD q
  have hcirc := hypDist_sub_log2_d1_bounds hD (embedToDisc p) (embedToDisc q)
  have htri1 : hypDist p q ≤ hypDist p (embedToDisc p).toPoincare +
      hypDist (embedToDisc p).toPoincare (embedToDisc q).toPoincare +
      hypDist (embedToDisc q).toPoincare q := by
    have h1 := hypDist_triangle p (embedToDisc p).toPoincare q
    have h2 := hypDist_triangle (embedToDisc p).toPoincare (embedToDisc q).toPoincare q
    linarith
  have htri2 : hypDist (embedToDisc p).toPoincare (embedToDisc q).toPoincare ≤
      hypDist (embedToDisc p).toPoincare p + hypDist p q +
      hypDist q (embedToDisc q).toPoincare := by
    have h1 := hypDist_triangle (embedToDisc p).toPoincare p (embedToDisc q).toPoincare
    have h2 := hypDist_triangle p q (embedToDisc q).toPoincare
    linarith
  rw [hypDist_comm (embedToDisc q).toPoincare q] at htri1
  rw [hypDist_comm (embedToDisc p).toPoincare p] at htri2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hd1_bound : |hypDist p q - Real.log 2 * (d1 (embedToDisc p) (embedToDisc q) : ℝ)| ≤
      3 * Real.log D + (2 + 6 * Real.log 2) := by
    rw [abs_le]
    constructor <;> linarith [hp, hq, hcirc.1, hcirc.2, htri1, htri2, hlog2, hlog2_lt, hlogD_nn]
  have hd12 := d1_le_d2_le_d1_add_two (embedToDisc p) (embedToDisc q)
  have hd12_lo : (d1 (embedToDisc p) (embedToDisc q) : ℝ) ≤
      (d2 (embedToDisc p) (embedToDisc q) : ℝ) := by exact_mod_cast hd12.1
  have hd12_hi : (d2 (embedToDisc p) (embedToDisc q) : ℝ) ≤
      (d1 (embedToDisc p) (embedToDisc q) : ℝ) + 2 := by exact_mod_cast hd12.2
  have hd2_bound : |hypDist p q - Real.log 2 * (d2 (embedToDisc p) (embedToDisc q) : ℝ)| ≤
      3 * Real.log D + (2 + 8 * Real.log 2) := by
    rw [abs_le] at hd1_bound ⊢
    constructor <;> nlinarith [hd1_bound.1, hd1_bound.2, hd12_lo, hd12_hi, hlog2]
  exact ⟨hd1_bound, hd2_bound⟩

/-- **Theorem `th:embedmain`** (`main.tex:783-787`):
There exists an absolute constant `C` (independent of `D`) such that for all `D ≥ 2` and all
`p, q ∈ ℍ^D`, `|d_H(p, q) - ln 2 * d_1(b(p), b(q))| ≤ 3 ln D + C` and
`|d_H(p, q) - ln 2 * d_2(b(p), b(q))| ≤ 3 ln D + C`. -/
theorem embed_additive_distortion :
    ∃ C : ℝ, ∀ (D : ℕ), 2 ≤ D → ∀ (p q : PoincareHalfSpace D),
      |hypDist p q - Real.log 2 * (d1 (embedToDisc p) (embedToDisc q) : ℝ)| ≤
        3 * Real.log D + C ∧
      |hypDist p q - Real.log 2 * (d2 (embedToDisc p) (embedToDisc q) : ℝ)| ≤
        3 * Real.log D + C := by
  refine ⟨2 + 8 * Real.log 2, fun D hD p q => ?_⟩
  have h := embed_additive_distortion_explicit hD p q
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨by linarith [h.1], h.2⟩

end Papers.arxiv_2402_14604
