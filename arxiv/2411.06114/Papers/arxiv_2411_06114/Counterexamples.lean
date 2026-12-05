module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.Properties
public import Papers.arxiv_2411_06114.MedianIntersections
public import Papers.arxiv_2411_06114.ConvexHullRefutation

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane Distance Depth: Non-Robustness, Instability, and Affine Non-Equivariance

Formal proofs of the negative property theorems from Section 3.2 of *Hyperplane Distance Depth*
(Amirhossein Mashghdoust and Stephane Durocher, `arXiv:2411.06114`):

## Main results

- `hdd_not_robust_2D`: Theorem `\label{robustness}` (`main.tex:211-243`), for every `n ≥ 4`,
  moving 2 points in a strict general-position `n`-point set moves every HDD median arbitrarily far.
- `hdd_not_kStable` and `hdd_not_kStableProse`: Theorem `\label{thm:stability}`
  (`main.tex:256-262`), HDD is not `k`-stable for any `d ≥ 1` and `k > 0` (under both the
  displayed inequality (Equation (11)) and the prose reading on `main.tex:253`).
- `hdd_not_affine_equivariant_2D` and `hdd_affine_equivariant_1D`: Theorem `\label{transformation}`
  (`main.tex:265-276`), HDD is not affine-equivariant in `ℝ^2` (via the paper's exact 3-point
  counterexample `{(0,0), (4,0), (2,1)}` and `diag(1, 5)`), while it is affine-equivariant in `ℝ^1`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Theorem `\label{robustness}` (`main.tex:211-243`) -/

/-- **Theorem `\label{robustness}` (`main.tex:211-243`)**: HDD is not robust in `ℝ^2`. For every
`n ≥ 4`, there exists a fixed `(n - 2)`-point configuration `P_base` such that for every bound
`M > 0`, adding just two movable points `p₁, p₂` yields a strict general-position `n`-point set
`P = insert p₁ (insert p₂ P_base)` admitting an HDD median, yet **every** HDD median `q` of `P`
satisfies `M < ‖q‖`. -/
public theorem hdd_not_robust_2D {n : ℕ} (hn : 4 ≤ n) :
    ∃ P_base : Finset (Point 2), P_base.card = n - 2 ∧
      ∀ M : ℝ, ∃ p₁ p₂ : Point 2,
        let P : Finset (Point 2) := insert p₁ (insert p₂ P_base)
        P.card = n ∧ InGeneralPosition P ∧
        (∃ q, IsHddMedian P q) ∧
        ∀ q, IsHddMedian P q → M < ‖q‖ := by
  classical
  let ε : ℝ := 1 / (10 * (n : ℝ) ^ 4)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let basePt : Fin (n - 2) → Point 2 :=
    fun i => pt2 ((i.1 + 1 : ℕ) : ℝ) (ε * ((i.1 + 1 : ℕ) : ℝ) ^ 2)
  have hbase_inj : Function.Injective basePt := by
    intro i j h
    have h0 := congrArg (fun p : Point 2 => p 0) h
    simp only [basePt, pt2_zero] at h0
    have : i.1 + 1 = j.1 + 1 := by exact_mod_cast h0
    exact Fin.ext (by omega)
  let P_base : Finset (Point 2) := Finset.univ.image basePt
  have hPbase_card : P_base.card = n - 2 := by
    rw [Finset.card_image_of_injective _ hbase_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨P_base, hPbase_card, ?_⟩
  intro M
  let T : ℝ := max (2 * M + 2) (5 * (n : ℝ))
  have hT_M : 2 * M + 2 ≤ T := le_max_left _ _
  have hT_n : 5 * (n : ℝ) ≤ T := le_max_right _ _
  have hT_pos : 0 < T := by linarith
  let p₁ : Point 2 := pt2 T 0
  let p₂ : Point 2 := pt2 T (-1)
  let P : Finset (Point 2) := insert p₁ (insert p₂ P_base)
  have hp₁₂ : p₁ ≠ p₂ := by
    intro h
    have h1 := congrArg (fun p : Point 2 => p 1) h
    simp only [p₁, p₂, pt2_one] at h1
    norm_num at h1
  have hp₁_notMem : p₁ ∉ P_base := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨i, _, hi⟩ := hm
    have h0 := congrArg (fun p : Point 2 => p 0) hi
    simp only [basePt, p₁, pt2_zero] at h0
    have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
    linarith
  have hp₂_notMem : p₂ ∉ P_base := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨i, _, hi⟩ := hm
    have h0 := congrArg (fun p : Point 2 => p 0) hi
    simp only [basePt, p₂, pt2_zero] at h0
    have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
    linarith
  have hP_card : P.card = n := by
    have hp₁_not : p₁ ∉ insert p₂ P_base := by simp [hp₁₂, hp₁_notMem]
    rw [Finset.card_insert_of_notMem hp₁_not, Finset.card_insert_of_notMem hp₂_notMem, hPbase_card]
    omega
  have hcross_three : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 := by
    have hbase_pair_pt : ∀ (i j : Fin (n - 2)) (r : Point 2), i ≠ j →
        (r = p₁ ∨ r = p₂) →
        (basePt j 0 - basePt i 0) * (r 1 - basePt i 1) -
          (basePt j 1 - basePt i 1) * (r 0 - basePt i 0) ≠ 0 := by
      intro i j r hij hr
      have hxi_pos : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1 + 1)
      have hxj_pos : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1 + 1)
      have hxi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
      have hxj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : j.1 + 1 ≤ n)
      have hne : ((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := by
        intro h0
        apply hij
        have heq_nat : j.1 + 1 = i.1 + 1 := by
          exact_mod_cast (sub_eq_zero.mp h0)
        exact Fin.ext (by omega)
      set xi : ℝ := ((i.1 + 1 : ℕ) : ℝ)
      set xj : ℝ := ((j.1 + 1 : ℕ) : ℝ)
      rcases hr with rfl | rfl
      · simp only [basePt, p₁, pt2_zero, pt2_one]
        have hfac : (xj - xi) * (0 - ε * xi ^ 2) - (ε * xj ^ 2 - ε * xi ^ 2) * (T - xi) =
            -(ε * (xj - xi) * ((xi + xj) * T - xi * xj)) := by ring
        rw [hfac]
        have hpos : 0 < (xi + xj) * T - xi * xj := by nlinarith
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ne_of_gt hε_pos) hne) (ne_of_gt hpos))
      · simp only [basePt, p₂, pt2_zero, pt2_one]
        have hfac : (xj - xi) * (-1 - ε * xi ^ 2) - (ε * xj ^ 2 - ε * xi ^ 2) * (T - xi) =
            -((xj - xi) * (1 + ε * ((xi + xj) * T - xi * xj))) := by ring
        rw [hfac]
        have hinner : 0 < (xi + xj) * T - xi * xj := by nlinarith
        have hpos : 0 < 1 + ε * ((xi + xj) * T - xi * xj) := by nlinarith
        exact neg_ne_zero.mpr (mul_ne_zero hne (ne_of_gt hpos))
    have hbase_triple : ∀ i j k : Fin (n - 2), i ≠ j → i ≠ k → j ≠ k →
        (basePt j 0 - basePt i 0) * (basePt k 1 - basePt i 1) -
          (basePt j 1 - basePt i 1) * (basePt k 0 - basePt i 0) ≠ 0 := by
      intro i j k hij hik hjk
      have hne1 : ((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := fun h => hij (Fin.ext (by
        have : j.1 + 1 = i.1 + 1 := by exact_mod_cast (sub_eq_zero.mp h)
        omega))
      have hne2 : ((k.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := fun h => hik (Fin.ext (by
        have : k.1 + 1 = i.1 + 1 := by exact_mod_cast (sub_eq_zero.mp h)
        omega))
      have hne3 : ((k.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := fun h => hjk (Fin.ext (by
        have : k.1 + 1 = j.1 + 1 := by exact_mod_cast (sub_eq_zero.mp h)
        omega))
      set xi : ℝ := ((i.1 + 1 : ℕ) : ℝ)
      set xj : ℝ := ((j.1 + 1 : ℕ) : ℝ)
      set xk : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      simp only [basePt, pt2_zero, pt2_one]
      have hfac : (xj - xi) * (ε * xk ^ 2 - ε * xi ^ 2) - (ε * xj ^ 2 - ε * xi ^ 2) * (xk - xi) =
          ε * (xj - xi) * (xk - xi) * (xk - xj) := by ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hε_pos) hne1) hne2) hne3
    have hp12_base : ∀ i : Fin (n - 2),
        (p₂ 0 - p₁ 0) * (basePt i 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (basePt i 0 - p₁ 0) ≠ 0 := by
      intro i
      simp only [p₁, p₂, basePt, pt2_zero, pt2_one]
      have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
      linarith
    have hperm_swap12 : ∀ a b c : Point 2,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 →
        (c 0 - a 0) * (b 1 - a 1) - (c 1 - a 1) * (b 0 - a 0) ≠ 0 := by
      intro a b c h h0; apply h; linarith
    have hperm_cyc : ∀ a b c : Point 2,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 →
        (c 0 - b 0) * (a 1 - b 1) - (c 1 - b 1) * (a 0 - b 0) ≠ 0 := by
      intro a b c h h0; apply h; linarith
    have hperm_cyc2 : ∀ a b c : Point 2,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 →
        (a 0 - c 0) * (b 1 - c 1) - (a 1 - c 1) * (b 0 - c 0) ≠ 0 := by
      intro a b c h h0; apply h; linarith
    intro a ha b hb c hc hab hac hbc
    simp only [P, Finset.mem_insert] at ha hb hc
    rcases ha with rfl | rfl | ha <;>
    rcases hb with rfl | rfl | hb <;>
    rcases hc with rfl | rfl | hc
    all_goals try exact (hab rfl).elim
    all_goals try exact (hac rfl).elim
    all_goals try exact (hbc rfl).elim
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; exact hp12_base i
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb; exact hperm_swap12 _ _ _ (hp12_base i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      exact hperm_cyc2 _ _ _ (hbase_pair_pt i j p₁ (fun h => hbc (by rw [h])) (Or.inl rfl))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact hperm_swap12 _ _ _ (hperm_cyc _ _ _ (hp12_base i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact hperm_cyc _ _ _ (hp12_base i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      exact hperm_cyc2 _ _ _ (hbase_pair_pt i j p₂ (fun h => hbc (by rw [h])) (Or.inr rfl))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hperm_cyc2 _ _ _ (hp12_base i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      exact hperm_swap12 _ _ _ (hbase_pair_pt i j p₁ (fun h => hac (by rw [h])) (Or.inl rfl))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hperm_swap12 _ _ _ (hperm_cyc2 _ _ _ (hp12_base i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      exact hperm_swap12 _ _ _ (hbase_pair_pt i j p₂ (fun h => hac (by rw [h])) (Or.inr rfl))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact hbase_pair_pt i j p₁ (fun h => hab (by rw [h])) (Or.inl rfl)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact hbase_pair_pt i j p₂ (fun h => hab (by rw [h])) (Or.inr rfl)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
      exact hbase_triple i j k (fun h => hab (by rw [h])) (fun h => hac (by rw [h]))
        (fun h => hbc (by rw [h]))
  have hgp : InGeneralPosition P := inGeneralPosition_2D_of_cross hcross_three
  have hmed_ex : ∃ q, IsHddMedian P q :=
    exists_isHddMedian (by norm_num) (hyperplanesSpanning_of_affineSpan_eq_top (by norm_num)
      (affineSpan_eq_top_of_generalPosition hgp (by rw [hP_card]; omega)))
  refine ⟨p₁, p₂, hP_card, hgp, hmed_ex, ?_⟩
  intro q hq
  have hdd_p₁_le : hdd P p₁ ≤ (n : ℝ) + T / 20 := by
    rw [hdd_eq_sum_powersetCard_of_generalPosition hgp p₁]
    have hbound_each : ∀ S ∈ P.powersetCard 2,
        Metric.infDist p₁ (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) ≤
        if p₁ ∈ S then 0
        else if p₂ ∈ S then 1
        else 2 * ε * (n : ℝ) * T := by
      intro S hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      by_cases hp1S : p₁ ∈ S
      · simp only [hp1S, ↓reduceIte]
        rw [Metric.infDist_zero_of_mem (subset_affineSpan ℝ _ hp1S)]
      · simp only [hp1S, ↓reduceIte]
        by_cases hp2S : p₂ ∈ S
        · simp only [hp2S, ↓reduceIte]
          calc
            Metric.infDist p₁ (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))
                ≤ dist p₁ p₂ := Metric.infDist_le_dist_of_mem (subset_affineSpan ℝ _ hp2S)
            _ = 1 := by
                  rw [dist_pt2_eq_sqrt]
                  simp only [p₁, p₂, pt2_zero, pt2_one]
                  norm_num
        · simp only [hp2S, ↓reduceIte]
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hScard
          have haP : a ∈ P := hSsub (Finset.mem_insert_self a {b})
          have hbP : b ∈ P := hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have ha_base : a ∈ P_base := by
            simp only [P, Finset.mem_insert] at haP
            rcases haP with rfl | rfl | ha
            · exact (hp1S (by simp)).elim
            · exact (hp2S (by simp)).elim
            · exact ha
          have hb_base : b ∈ P_base := by
            simp only [P, Finset.mem_insert] at hbP
            rcases hbP with rfl | rfl | hb
            · exact (hp1S (by simp)).elim
            · exact (hp2S (by simp)).elim
            · exact hb
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha_base
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_base
          have hxi_pos : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1 + 1)
          have hxj_pos : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1 + 1)
          have hxi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
          have hxj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : j.1 + 1 ≤ n)
          have hne : ((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := fun h => hab (by
            have heq : j.1 + 1 = i.1 + 1 := by exact_mod_cast (sub_eq_zero.mp h)
            have : i = j := Fin.ext (by omega)
            rw [this])
          set xi : ℝ := ((i.1 + 1 : ℕ) : ℝ)
          set xj : ℝ := ((j.1 + 1 : ℕ) : ℝ)
          let t : ℝ := (T - xi) / (xj - xi)
          let yT : ℝ := ε * ((xi + xj) * T - xi * xj)
          let w : Point 2 := pt2 T yT
          have hw_eq : (1 - t) • basePt i + t • basePt j = w := by
            apply pt2_ext
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basePt, w, pt2_zero, t]
              field_simp [hne]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basePt, w, pt2_one, t, yT]
              field_simp [hne]; ring
          have hw_mem : w ∈ affineSpan ℝ (({basePt i, basePt j} : Finset (Point 2)) :
              Set (Point 2)) := by
            rw [← hw_eq]
            have hbi : basePt i ∈ affineSpan ℝ (({basePt i, basePt j} : Finset (Point 2)) :
                Set (Point 2)) :=
              subset_affineSpan ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
            have hbj : basePt j ∈ affineSpan ℝ (({basePt i, basePt j} : Finset (Point 2)) :
                Set (Point 2)) :=
              subset_affineSpan ℝ _
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            have := AffineMap.lineMap_mem t hbi hbj
            simpa [AffineMap.lineMap_apply_module, add_comm] using this
          have hinner_pos : 0 ≤ (xi + xj) * T - xi * xj := by nlinarith
          have hyT_nn : 0 ≤ yT := mul_nonneg (le_of_lt hε_pos) hinner_pos
          have hinner_le : (xi + xj) * T - xi * xj ≤ 2 * (n : ℝ) * T := by nlinarith
          have hyT_le : yT ≤ 2 * ε * (n : ℝ) * T := by
            have := mul_le_mul_of_nonneg_left hinner_le (le_of_lt hε_pos)
            dsimp [yT]; linarith
          calc
            Metric.infDist p₁ (affineSpan ℝ (({basePt i, basePt j} : Finset (Point 2)) :
                Set (Point 2)) : Set (Point 2))
                ≤ dist p₁ w := Metric.infDist_le_dist_of_mem hw_mem
            _ = |yT| := by
                  rw [dist_pt2_eq_sqrt]
                  simp only [p₁, w, pt2_zero, pt2_one, sub_self, zero_pow (by norm_num : 2 ≠ 0),
                    zero_add, zero_sub, neg_sq, Real.sqrt_sq_eq_abs]
            _ = yT := abs_of_nonneg hyT_nn
            _ ≤ 2 * ε * (n : ℝ) * T := hyT_le
    calc
      ∑ S ∈ P.powersetCard 2,
          Metric.infDist p₁ (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))
          ≤ ∑ S ∈ P.powersetCard 2,
              (if p₁ ∈ S then (0 : ℝ) else if p₂ ∈ S then 1 else 2 * ε * (n : ℝ) * T) :=
            Finset.sum_le_sum hbound_each
      _ ≤ ∑ S ∈ P.powersetCard 2,
            ((if p₂ ∈ S then (1 : ℝ) else 0) + 2 * ε * (n : ℝ) * T) := by
            apply Finset.sum_le_sum
            intro S _
            have hterm_nn : 0 ≤ 2 * ε * (n : ℝ) * T := by positivity
            by_cases h1 : p₁ ∈ S <;> by_cases h2 : p₂ ∈ S <;> simp [h1, h2] <;> linarith
      _ = ((P.powersetCard 2).filter (fun S => p₂ ∈ S)).card +
            ((P.powersetCard 2).card : ℝ) * (2 * ε * (n : ℝ) * T) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              mul_one, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) + T / 20 := by
            have hcard1 : ((P.powersetCard 2).filter (fun S => p₂ ∈ S)).card ≤ n := by
              have hsub : (P.powersetCard 2).filter (fun S => p₂ ∈ S) ⊆
                  P.image (fun x => ({p₂, x} : Finset (Point 2))) := by
                intro S hS
                simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
                obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hS.1.2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hS
                rcases hS.2 with rfl | rfl
                · exact Finset.mem_image.mpr ⟨b, hS.1.1 (by simp), rfl⟩
                · exact Finset.mem_image.mpr ⟨a, hS.1.1 (by simp), Finset.pair_comm _ _⟩
              exact le_trans (Finset.card_le_card hsub)
                (le_trans Finset.card_image_le (by rw [hP_card]))
            have hcard2 : ((P.powersetCard 2).card : ℝ) ≤ (n : ℝ) ^ 2 := by
              rw [Finset.card_powersetCard, hP_card]
              have hch : n.choose 2 ≤ n ^ 2 := by
                rw [Nat.choose_two_right]
                have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
                have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
                nlinarith
              exact_mod_cast hch
            have hcard1' : (((P.powersetCard 2).filter (fun S => p₂ ∈ S)).card : ℝ) ≤ n := by
              exact_mod_cast hcard1
            have hterm2 : ((P.powersetCard 2).card : ℝ) * (2 * ε * (n : ℝ) * T) ≤ T / 20 := by
              have hstep : ((P.powersetCard 2).card : ℝ) * (2 * ε * (n : ℝ) * T) ≤
                  (n : ℝ) ^ 2 * (2 * ε * (n : ℝ) * T) :=
                mul_le_mul_of_nonneg_right hcard2 (by positivity)
              have hsimp : (n : ℝ) ^ 2 * (2 * ε * (n : ℝ) * T) = T / (5 * (n : ℝ)) := by
                dsimp [ε]; field_simp [ne_of_gt hn_pos]; ring
              have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
              have hdiv : T / (5 * (n : ℝ)) ≤ T / 20 :=
                div_le_div_of_nonneg_left (le_of_lt hT_pos) (by norm_num) (by linarith)
              linarith
            linarith
  have h12_mem : ({p₁, p₂} : Finset (Point 2)) ∈ P.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨by intro x hx; simp [P] at hx ⊢; tauto, Finset.card_pair hp₁₂⟩
  have hdd_q_ge : |q 0 - T| ≤ hdd P q := by
    rw [hdd_eq_sum_powersetCard_of_generalPosition hgp q]
    have hsingle := Finset.single_le_sum
      (f := fun S : Finset (Point 2) =>
        Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)))
      (fun _ _ => Metric.infDist_nonneg) h12_mem
    have hdist12 :
        Metric.infDist q (affineSpan ℝ (({p₁, p₂} : Finset (Point 2)) : Set (Point 2)) :
          Set (Point 2)) = |q 0 - T| := by
      rw [Finset.coe_pair, infDist_affineSpan_pair_2D hp₁₂]
      simp only [p₁, p₂, pt2_zero, pt2_one]
      norm_num
      rw [← abs_neg]
      congr 1; ring
    linarith
  have hmed_le : hdd P q ≤ hdd P p₁ := (isHddMedian_iff.mp hq) p₁
  have hq0_gt : T / 2 < q 0 := by
    have habs : |q 0 - T| < T / 2 := by linarith
    have h1 := (abs_lt.mp habs).1
    linarith
  have hnorm_ge : q 0 ≤ ‖q‖ := by
    calc
      q 0 ≤ |q 0| := le_abs_self _
      _ = ‖q 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q‖ := PiLp.norm_apply_le q 0
  linarith

/-! ### Theorem `\label{thm:stability}` (`main.tex:256-262`) -/

private lemma eSingle_apply {d : ℕ} (i j : Fin d) (r : ℝ) :
    (EuclideanSpace.single i r : Point d) j = if j = i then r else 0 := by
  simp [EuclideanSpace.single]

private lemma exists_large_hdd_shift {d : ℕ} (hd : 1 ≤ d) (M : ℝ) :
    ∃ (P : Finset (Point d)) (q : Point d) (f : Point d → Point d),
      (∀ x, dist x (f x) ≤ 1) ∧
      M < |hdd P q - hdd (P.image f) (f q)| := by
  classical
  let e0 : Fin d := ⟨0, hd⟩
  let u0 : Point d := EuclideanSpace.single e0 1
  have hu0_norm : ‖u0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 e0
  let N : ℕ := max 1 (Nat.ceil (2 * max M 0) + 1)
  have hN_pos : 0 < N := by omega
  have hN_gt : 2 * M < (N : ℝ) := by
    have h1 : 2 * max M 0 ≤ (Nat.ceil (2 * max M 0) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2 * max M 0) + 1 ≤ N := le_max_right _ _
    have h2' : (Nat.ceil (2 * max M 0) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h2
    linarith [le_max_left M 0]
  let scale : ℝ := 2 * (d : ℝ) * (N : ℝ)
  have hscale_pos : 0 < scale := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hN_pos' : (0 : ℝ) < N := by exact_mod_cast hN_pos
    dsimp [scale]; positivity
  let framePt : {j : Fin d // j ≠ e0} → Point d :=
    fun j => scale • EuclideanSpace.single j.1 1
  let axisPt : Fin N → Point d :=
    fun r => ((r.1 + 1 : ℕ) : ℝ) • u0
  let P_frame : Finset (Point d) := Finset.univ.image framePt
  let P_axis : Finset (Point d) := Finset.univ.image axisPt
  let P : Finset (Point d) := P_frame ∪ P_axis
  let rawOf : Fin N → Point d := fun r =>
    WithLp.toLp 2 (fun j : Fin d =>
      if j = e0 then (1 : ℝ) else ((r.1 + 1 : ℕ) : ℝ) / scale)
  have hraw_ne : ∀ r : Fin N, rawOf r ≠ 0 := by
    intro r h0
    have := congrArg (fun x : Point d => x e0) h0
    simp [rawOf] at this
  let hrRep : Fin N → HyperplaneRep d := fun r =>
    let raw := rawOf r
    let L : ℝ := ‖raw‖
    { normal := L⁻¹ • raw
      norm_eq_one := by
        have hL_pos : 0 < L := norm_pos_iff.mpr (hraw_ne r)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos),
          inv_mul_cancel₀ (ne_of_gt hL_pos)]
      offset := ((r.1 + 1 : ℕ) : ℝ) / L }
  have hhr_norm_lt : ∀ r : Fin N, ‖rawOf r‖ < 2 := by
    intro r
    have hsq : ‖rawOf r‖ ^ 2 < 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin d, ‖rawOf r j‖ ^ 2 ≤ if j = e0 then 1 else 1 / (4 * (d : ℝ) ^ 2) := by
        intro j
        rw [Real.norm_eq_abs, sq_abs]
        by_cases hj : j = e0
        · simp [rawOf, hj]
        · simp only [rawOf, hj, ↓reduceIte]
          have hr_le : ((r.1 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt r.2)
          have hfrac : ((r.1 + 1 : ℕ) : ℝ) / scale ≤ 1 / (2 * (d : ℝ)) := by
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
            rw [div_le_div_iff₀ hscale_pos (by positivity)]
            dsimp [scale]; nlinarith
          have hnn : 0 ≤ ((r.1 + 1 : ℕ) : ℝ) / scale := by positivity
          calc
            (((r.1 + 1 : ℕ) : ℝ) / scale) ^ 2 ≤ (1 / (2 * (d : ℝ))) ^ 2 := by nlinarith
            _ = 1 / (4 * (d : ℝ) ^ 2) := by ring
      calc
        ∑ j : Fin d, ‖rawOf r j‖ ^ 2
            ≤ ∑ j : Fin d, (if j = e0 then (1 : ℝ) else 1 / (4 * (d : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun j _ => hterm j
        _ ≤ ∑ j : Fin d, ((if j = e0 then (1 : ℝ) else 0) + 1 / (4 * (d : ℝ) ^ 2)) := by
              apply Finset.sum_le_sum; intro j _
              by_cases hj : j = e0 <;> simp [hj]
        _ = 1 + (d : ℝ) * (1 / (4 * (d : ℝ) ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              simp only [Finset.mem_univ, ↓reduceIte]
        _ < 4 := by
              have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have hinv : (d : ℝ) * (1 / (4 * (d : ℝ) ^ 2)) = 1 / (4 * (d : ℝ)) := by
                field_simp [ne_of_gt (by linarith : (0 : ℝ) < d)]
              rw [hinv]
              have : 1 / (4 * (d : ℝ)) ≤ 1 := by
                rw [div_le_one (by linarith)]; linarith
              linarith
    nlinarith [norm_nonneg (rawOf r)]
  have hhr_u0_gt : ∀ r : Fin N, (1 / 2 : ℝ) < inner ℝ (hrRep r).normal u0 := by
    intro r
    dsimp only [hrRep]
    have hL_pos : 0 < ‖rawOf r‖ := norm_pos_iff.mpr (hraw_ne r)
    have hL_lt : ‖rawOf r‖ < 2 := hhr_norm_lt r
    have hinner : inner ℝ (rawOf r) u0 = 1 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single e0]
      · simp [u0, rawOf]
      · intro j _ hj; simp [u0, hj]
      · intro h; exact (h (Finset.mem_univ e0)).elim
    rw [inner_smul_left, RCLike.conj_to_real, hinner, mul_one]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := mul_lt_mul_of_pos_left hL_lt (inv_pos.mpr hL_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hL_pos)] at this
    linarith
  have hframe_inj : Function.Injective framePt := by
    intro a b hab
    have ha := congrArg (fun x : Point d => x a.1) hab
    simp only [framePt, PiLp.smul_apply, eSingle_apply, smul_eq_mul,
      ↓reduceIte, mul_one] at ha
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    simp only [hne', ↓reduceIte, mul_zero] at ha
    linarith
  have hhr_mem : ∀ r : Fin N, (hrRep r).toAffineSubspace ∈ hyperplanesOf P := by
    intro r
    let S : Finset (Point d) := insert (axisPt r) P_frame
    have hax_not : axisPt r ∉ P_frame := by
      intro hm
      rw [Finset.mem_image] at hm
      obtain ⟨j, _, hj⟩ := hm
      have h0 := congrArg (fun x : Point d => x e0) hj
      simp only [framePt, axisPt, u0, PiLp.smul_apply, eSingle_apply,
        smul_eq_mul, ↓reduceIte, mul_one, j.2.symm, mul_zero] at h0
      have hpos : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r.1
      linarith
    have hScard : S.card = d := by
      rw [Finset.card_insert_of_notMem hax_not, Finset.card_image_of_injective _ hframe_inj,
        Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
    have hSsub : S ⊆ P := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      · exact Finset.mem_union_left _ hx
    have hSind : AffineIndependent ℝ (Subtype.val : S → Point d) := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨axisPt r, Finset.mem_insert_self _ _⟩]
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨x, hx⟩
      have hx_frame : x.1 ∈ P_frame := by
        have hmem := x.2
        rw [Finset.mem_insert] at hmem
        exact hmem.resolve_left (fun h => hx (Subtype.ext h))
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hx_frame
      have hj_coord := congrArg (fun v : Point d => v j.1) hg
      rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at hj_coord
      have hterm : ∀ y : {y : S // y ≠ ⟨axisPt r, Finset.mem_insert_self _ _⟩},
          (g y • (y.1.1 -ᵥ axisPt r)) j.1 =
          if y = ⟨x, hx⟩ then g ⟨x, hx⟩ * scale else 0 := by
        intro y
        have hy_frame : y.1.1 ∈ P_frame := by
          have hm := y.1.2
          rw [Finset.mem_insert] at hm
          exact hm.resolve_left (fun h => y.2 (Subtype.ext h))
        obtain ⟨k, _, hkeq⟩ := Finset.mem_image.mp hy_frame
        by_cases hyx : y = ⟨x, hx⟩
        · subst hyx
          rw [← hj_eq]
          simp [vsub_eq_sub, framePt, axisPt, u0, j.2.symm]
        · have hkj : k ≠ j := fun h => hyx (Subtype.ext (Subtype.ext (by rw [← hkeq, h, hj_eq])))
          have hkj' : k.1 ≠ j.1 := fun h => hkj (Subtype.ext h)
          rw [← hkeq]
          simp [vsub_eq_sub, framePt, axisPt, u0, j.2.symm, hkj', hyx]
      have hsum_eq : ∑ y : {y : S // y ≠ ⟨axisPt r, Finset.mem_insert_self _ _⟩},
          (g y • (y.1.1 -ᵥ axisPt r)) j.1 = g ⟨x, hx⟩ * scale := by
        simp_rw [hterm]
        simp
      rw [hsum_eq] at hj_coord
      exact (mul_eq_zero.mp hj_coord).resolve_right (ne_of_gt hscale_pos)
    have hS_in_hr : ∀ x ∈ S, x ∈ (hrRep r).toAffineSubspace := by
      intro x hx
      rw [HyperplaneRep.mem_toAffineSubspace_iff]
      dsimp only [hrRep]
      rw [inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div]
      congr 1
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [PiLp.inner_apply, Finset.sum_eq_single e0]
        · simp [axisPt, u0, rawOf]
        · intro j _ hj; simp [axisPt, u0, hj]
        · intro h; exact (h (Finset.mem_univ e0)).elim
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        rw [PiLp.inner_apply, Finset.sum_eq_single k.1]
        · simp only [framePt, rawOf, PiLp.smul_apply, eSingle_apply, smul_eq_mul,
            ↓reduceIte, mul_one, k.2, RCLike.inner_apply, conj_trivial]
          field_simp [ne_of_gt hscale_pos]
        · intro j _ hj
          simp [framePt, Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ k.1)).elim
    have hspan_eq : affineSpan ℝ (S : Set (Point d)) = (hrRep r).toAffineSubspace := by
      have hle : affineSpan ℝ (S : Set (Point d)) ≤ (hrRep r).toAffineSubspace :=
        affineSpan_le.mpr (fun x hx => hS_in_hr x hx)
      have hdim1 : Module.finrank ℝ (affineSpan ℝ (S : Set (Point d))).direction = d - 1 := by
        rw [direction_affineSpan]
        have hrange : Set.range (Subtype.val : S → Point d) = (S : Set (Point d)) :=
          Subtype.range_coe
        rw [← hrange]
        exact hSind.finrank_vectorSpan (by rw [Fintype.card_coe, hScard]; omega)
      have hdim2 : Module.finrank ℝ (hrRep r).toAffineSubspace.direction = d - 1 :=
        (hrRep r).finrank_direction
      have hdir_eq : (affineSpan ℝ (S : Set (Point d))).direction =
          (hrRep r).toAffineSubspace.direction :=
        Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hdim1, hdim2])
      exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
        ⟨axisPt r, subset_affineSpan ℝ _ (Finset.mem_insert_self _ _)⟩ hle
    rw [← hspan_eq, mem_hyperplanesOf_iff]
    exact ⟨S, hSsub, hScard, hSind, rfl⟩
  have hhr_inj : Function.Injective (fun r : Fin N => (hrRep r).toAffineSubspace) := by
    intro r₁ r₂ hEq
    have hmem : axisPt r₁ ∈ (hrRep r₂).toAffineSubspace := by
      dsimp only at hEq
      rw [← hEq, HyperplaneRep.mem_toAffineSubspace_iff]
      dsimp only [hrRep]
      rw [inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div]
      congr 1
      rw [PiLp.inner_apply, Finset.sum_eq_single e0]
      · simp [axisPt, u0, rawOf]
      · intro j _ hj; simp [axisPt, u0, hj]
      · intro h; exact (h (Finset.mem_univ e0)).elim
    rw [HyperplaneRep.mem_toAffineSubspace_iff] at hmem
    dsimp only [hrRep] at hmem
    have hL_ne : ‖rawOf r₂‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr (hraw_ne r₂))
    rw [inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div] at hmem
    have hnum : inner ℝ (rawOf r₂) (axisPt r₁) = ((r₂.1 + 1 : ℕ) : ℝ) :=
      (div_left_inj₀ hL_ne).mp hmem
    have hlhs : inner ℝ (rawOf r₂) (axisPt r₁) = ((r₁.1 + 1 : ℕ) : ℝ) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single e0]
      · simp [axisPt, u0, rawOf]
      · intro j _ hj; simp [axisPt, u0, hj]
      · intro h; exact (h (Finset.mem_univ e0)).elim
    have hnat : r₁.1 + 1 = r₂.1 + 1 := by exact_mod_cast (hlhs.symm.trans hnum)
    exact Fin.ext (by omega)
  have horient : ∀ H ∈ hyperplanesOf P,
      ∃ rep : HyperplaneRep d, rep.toAffineSubspace = H ∧ 0 ≤ inner ℝ rep.normal u0 := by
    intro H hH
    obtain ⟨rep, rfl⟩ := exists_hyperplaneRep_of_mem_hyperplanesOf hd hH
    by_cases hnn : 0 ≤ inner ℝ rep.normal u0
    · exact ⟨rep, rfl, hnn⟩
    · refine ⟨⟨-rep.normal, by rw [norm_neg, rep.norm_eq_one], -rep.offset⟩, ?_, ?_⟩
      · ext x
        simp only [HyperplaneRep.mem_toAffineSubspace_iff, inner_neg_left, neg_inj]
      · rw [inner_neg_left]; linarith
  let repOf : ∀ H : AffineSubspace ℝ (Point d), H ∈ hyperplanesOf P → HyperplaneRep d :=
    fun H hH => (horient H hH).choose
  have hrepOf_eq : ∀ H (hH : H ∈ hyperplanesOf P), (repOf H hH).toAffineSubspace = H :=
    fun H hH => (horient H hH).choose_spec.1
  have hrepOf_nn : ∀ H (hH : H ∈ hyperplanesOf P), 0 ≤ inner ℝ (repOf H hH).normal u0 :=
    fun H hH => (horient H hH).choose_spec.2
  let reqT : AffineSubspace ℝ (Point d) → ℝ := fun H =>
    if hH : H ∈ hyperplanesOf P then
      if 0 < inner ℝ (repOf H hH).normal u0 then
        |(repOf H hH).offset| / inner ℝ (repOf H hH).normal u0 + 1
      else 0
    else 0
  let T : ℝ := 1 + (hyperplanesOf P).sum reqT
  have hT_pos : 0 < T := by
    have hnn : 0 ≤ (hyperplanesOf P).sum reqT := by
      apply Finset.sum_nonneg
      intro H hH
      simp only [hH, ↓reduceDIte]
      split_ifs with hpos
      · positivity
      · exact le_rfl
    linarith
  let q : Point d := (-T) • u0
  have hq_notMem : q ∉ P := by
    intro hqP
    have hq0 : q e0 < 0 := by
      simp only [q, u0, PiLp.smul_apply, eSingle_apply, ↓reduceIte, smul_eq_mul,
        mul_one]
      linarith
    have hp0 : 0 ≤ q e0 := by
      rw [Finset.mem_union] at hqP
      rcases hqP with hf | ha
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hf
        rw [← hj]
        simp [framePt, j.2.symm]
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
        rw [← hr]
        simp only [axisPt, u0, PiLp.smul_apply, eSingle_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
        positivity
    linarith
  let f : Point d → Point d := fun x => if x = q then q - u0 else x
  have hf_dist : ∀ x, dist x (f x) ≤ 1 := by
    intro x
    by_cases hx : x = q
    · subst hx
      simp only [f, ↓reduceIte, dist_eq_norm, sub_sub_cancel, hu0_norm, le_refl]
    · simp only [f, hx, ↓reduceIte, dist_self, zero_le_one]
  have hf_img : P.image f = P := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hne : y ≠ q := fun h => hq_notMem (h ▸ hy)
      simp only [f, hne, ↓reduceIte]
      exact hy
    · intro hx
      have hne : x ≠ q := fun h => hq_notMem (h ▸ hx)
      exact ⟨x, hx, by simp [f, hne]⟩
  have hstep_H : ∀ H (hH : H ∈ hyperplanesOf P),
      Metric.infDist (q - u0) (H : Set (Point d)) - Metric.infDist q (H : Set (Point d)) =
        inner ℝ (repOf H hH).normal u0 := by
    intro H hH
    set rep := repOf H hH
    have heq := hrepOf_eq H hH
    have hnn := hrepOf_nn H hH
    rw [← heq, HyperplaneRep.infDist_eq_abs_signedDist, HyperplaneRep.infDist_eq_abs_signedDist,
      HyperplaneRep.signedDist_eq, HyperplaneRep.signedDist_eq, inner_sub_right]
    by_cases h0 : inner ℝ rep.normal u0 = 0
    · rw [h0, sub_zero, sub_self]
    · have hpos : 0 < inner ℝ rep.normal u0 := lt_of_le_of_ne hnn (Ne.symm h0)
      have hreq_le : reqT H ≤ (hyperplanesOf P).sum reqT :=
        Finset.single_le_sum (fun K _ => by
          simp only [reqT]
          split_ifs <;> positivity) hH
      have hT_ge : |rep.offset| / inner ℝ rep.normal u0 < T := by
        have hreq : reqT H = |rep.offset| / inner ℝ rep.normal u0 + 1 := by
          simp [reqT, hH, hpos, rep]
        linarith
      have hq_sd_neg : inner ℝ rep.normal q - rep.offset ≤ 0 := by
        have h1 : |rep.offset| < T * inner ℝ rep.normal u0 := (div_lt_iff₀ hpos).mp hT_ge
        have h2 : inner ℝ rep.normal q = -T * inner ℝ rep.normal u0 := by
          simp only [q, inner_smul_right]
        have h3 := neg_abs_le rep.offset
        linarith
      have hqu_sd_neg : inner ℝ rep.normal q - inner ℝ rep.normal u0 - rep.offset ≤ 0 := by
        linarith
      rw [abs_of_nonpos hqu_sd_neg, abs_of_nonpos hq_sd_neg]
      ring
  have hrep_gt : ∀ r : Fin N,
      (1 / 2 : ℝ) < inner ℝ (repOf (hrRep r).toAffineSubspace (hhr_mem r)).normal u0 := by
    intro r
    set rep := repOf (hrRep r).toAffineSubspace (hhr_mem r)
    have heq : rep.toAffineSubspace = (hrRep r).toAffineSubspace := hrepOf_eq _ (hhr_mem r)
    have hnn := hrepOf_nn _ (hhr_mem r)
    have hdir : (ℝ ∙ rep.normal)ᗮ = (ℝ ∙ (hrRep r).normal)ᗮ := by
      have h1 : rep.toAffineSubspace.direction = (ℝ ∙ rep.normal)ᗮ := by
        ext v; rw [rep.mem_direction_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
      have h2 : (hrRep r).toAffineSubspace.direction = (ℝ ∙ (hrRep r).normal)ᗮ := by
        ext v; rw [(hrRep r).mem_direction_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [← h1, ← h2, heq]
    have hspan : ℝ ∙ rep.normal = ℝ ∙ (hrRep r).normal := by
      rw [← Submodule.orthogonal_orthogonal (ℝ ∙ rep.normal), hdir,
        Submodule.orthogonal_orthogonal]
    have hmem_span : rep.normal ∈ ℝ ∙ (hrRep r).normal := by
      rw [← hspan]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hc_abs : |c| = 1 := by
      have hnorm : ‖c • (hrRep r).normal‖ = 1 := by rw [hc, rep.norm_eq_one]
      rw [norm_smul, Real.norm_eq_abs, (hrRep r).norm_eq_one, mul_one] at hnorm
      exact hnorm
    have hgt := hhr_u0_gt r
    rw [← hc, inner_smul_left, RCLike.conj_to_real] at hnn ⊢
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc_abs with rfl | rfl
    · simpa using hgt
    · linarith
  have hdiff : hdd P (q - u0) - hdd P q ≥ (N : ℝ) / 2 := by
    rw [hdd_eq_sum, hdd_eq_sum, ← Finset.sum_sub_distrib]
    have hsub : (Finset.univ.image (fun r : Fin N => (hrRep r).toAffineSubspace)) ⊆
        hyperplanesOf P := by
      intro H hH
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hH
      exact hhr_mem r
    calc
      ∑ H ∈ hyperplanesOf P,
          (Metric.infDist (q - u0) (H : Set (Point d)) - Metric.infDist q (H : Set (Point d)))
          ≥ ∑ H ∈ Finset.univ.image (fun r : Fin N => (hrRep r).toAffineSubspace),
              (Metric.infDist (q - u0) (H : Set (Point d)) -
                Metric.infDist q (H : Set (Point d))) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro H hH _
            rw [hstep_H H hH]
            exact hrepOf_nn H hH
      _ = ∑ r : Fin N,
            (Metric.infDist (q - u0) ((hrRep r).toAffineSubspace : Set (Point d)) -
              Metric.infDist q ((hrRep r).toAffineSubspace : Set (Point d))) := by
            rw [Finset.sum_image (fun a _ b _ h => hhr_inj h)]
      _ ≥ ∑ _r : Fin N, (1 / 2 : ℝ) := by
            apply Finset.sum_le_sum
            intro r _
            rw [hstep_H _ (hhr_mem r)]
            exact le_of_lt (hrep_gt r)
      _ = (N : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  refine ⟨P, q, f, hf_dist, ?_⟩
  rw [hf_img]
  have hfq : f q = q - u0 := by simp [f]
  rw [hfq, abs_sub_comm, abs_of_nonneg (by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith)]
  linarith

/-- **Theorem `\label{thm:stability}` (`main.tex:256-262`)** under the displayed inequality
(Equation (11)): for every
dimension `d ≥ 1` and every `k > 0`, HDD is not `k`-stable. -/
public theorem hdd_not_kStable {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : 0 < k) :
    ¬ IsKStable (hdd (d := d)) k := by
  intro hstab
  obtain ⟨P, q, f, hf_dist, hgt⟩ := exists_large_hdd_shift hd (1 / k)
  have hle := (isKStable_iff.mp hstab) q P 1 zero_lt_one f hf_dist
  have h1 : 1 < k * |hdd P q - hdd (by classical exact P.image f) (f q)| := by
    have := mul_lt_mul_of_pos_left hgt hk
    rwa [mul_one_div_cancel (ne_of_gt hk)] at this
  linarith

/-- **Theorem `\label{thm:stability}` (`main.tex:256-262`)** under the prose stability definition
(`main.tex:253`): for every dimension `d ≥ 1` and every `k : ℝ`, HDD is not `k`-stable. -/
public theorem hdd_not_kStableProse {d : ℕ} (hd : 1 ≤ d) (k : ℝ) :
    ¬ IsKStableProse (hdd (d := d)) k := by
  intro hstab
  obtain ⟨P, q, f, hf_dist, hgt⟩ := exists_large_hdd_shift hd k
  have hle := (isKStableProse_iff.mp hstab) q P 1 zero_lt_one f hf_dist
  linarith

/-! ### Theorem `\label{transformation}` (`main.tex:265-276`) -/

private lemma hdd_three_pt2 {a b c : Point 2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcross : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) (q : Point 2) :
    hdd ({a, b, c} : Finset (Point 2)) q =
      Metric.infDist q (affineSpan ℝ ({a, b} : Set (Point 2)) : Set (Point 2)) +
      Metric.infDist q (affineSpan ℝ ({a, c} : Set (Point 2)) : Set (Point 2)) +
      Metric.infDist q (affineSpan ℝ ({b, c} : Set (Point 2)) : Set (Point 2)) := by
  classical
  have hgp : InGeneralPosition ({a, b, c} : Finset (Point 2)) := by
    apply inGeneralPosition_2D_of_cross
    intro x hx y hy z hz hxy hxz hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
    all_goals try exact (hxy rfl).elim
    all_goals try exact (hxz rfl).elim
    all_goals try exact (hyz rfl).elim
    all_goals intro h0; apply hcross; linarith
  rw [hdd_eq_sum_powersetCard_of_generalPosition hgp q]
  have hpow : ({a, b, c} : Finset (Point 2)).powersetCard 2 =
      {{a, b}, {a, c}, {b, c}} := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hSsub, hScard⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hScard
      have hu : u ∈ ({a, b, c} : Finset (Point 2)) := hSsub (Finset.mem_insert_self u {v})
      have hv : v ∈ ({a, b, c} : Finset (Point 2)) :=
        hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · left; rfl
      · right; left; rfl
      · left; exact Finset.pair_comm _ _
      · exact (huv rfl).elim
      · right; right; rfl
      · right; left; exact Finset.pair_comm _ _
      · right; right; exact Finset.pair_comm _ _
      · exact (huv rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hab⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hac⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hbc⟩
  have hne1 : ({a, b} : Finset (Point 2)) ≠ {a, c} := by
    intro h; have : b ∈ ({a, c} : Finset (Point 2)) := h ▸ by simp
    simp [Ne.symm hab, hbc] at this
  have hne2 : ({a, b} : Finset (Point 2)) ≠ {b, c} := by
    intro h; have : a ∈ ({b, c} : Finset (Point 2)) := h ▸ by simp
    simp [hab, hac] at this
  have hne3 : ({a, c} : Finset (Point 2)) ≠ {b, c} := by
    intro h; have : a ∈ ({b, c} : Finset (Point 2)) := h ▸ by simp
    simp [hab, hac] at this
  rw [hpow, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton]
  simp only [Finset.coe_pair]
  ring

/-- **Theorem `\label{transformation}` (`main.tex:265-276`)**: HDD medians are not equivariant
under general invertible affine transformations in `ℝ^2`. Using the paper's exact counterexample
`P = {(0, 0), (4, 0), (2, 1)}` and `T = diag(1, 5)`, `p₂ = (2, 1)` is an HDD median of `P`, yet
`T(p₂) = (2, 5)` is not an HDD median of `T(P) = {(0, 0), (4, 0), (2, 5)}`. -/
public theorem hdd_not_affine_equivariant_2D :
    ∃ (P : Finset (Point 2)) (T : Point 2 ≃ᵃ[ℝ] Point 2) (m : Point 2),
      InGeneralPosition P ∧ P.card = 3 ∧
      IsHddMedian P m ∧ ¬ IsHddMedian (P.image T) (T m) := by
  classical
  let p₀ : Point 2 := pt2 0 0
  let p₁ : Point 2 := pt2 4 0
  let p₂ : Point 2 := pt2 2 1
  let P : Finset (Point 2) := {p₀, p₁, p₂}
  let L : Point 2 ≃ₗ[ℝ] Point 2 :=
    { toFun := fun v => pt2 (v 0) (5 * v 1)
      map_add' := fun x y => pt2_ext (by simp [pt2_zero]) (by simp [pt2_one]; ring)
      map_smul' := fun r x => pt2_ext (by simp [pt2_zero]) (by simp [pt2_one]; ring)
      invFun := fun v => pt2 (v 0) (v 1 / 5)
      left_inv := fun v => pt2_ext (by simp [pt2_zero]) (by simp [pt2_one])
      right_inv := fun v => pt2_ext (by simp [pt2_zero]) (by simp [pt2_one]; ring) }
  let T : Point 2 ≃ᵃ[ℝ] Point 2 := L.toAffineEquiv
  have h01 : p₀ ≠ p₁ := by
    intro h; have := congrArg (fun p : Point 2 => p 0) h; norm_num [p₀, p₁, pt2_zero] at this
  have h02 : p₀ ≠ p₂ := by
    intro h; have := congrArg (fun p : Point 2 => p 0) h; norm_num [p₀, p₂, pt2_zero] at this
  have h12 : p₁ ≠ p₂ := by
    intro h; have := congrArg (fun p : Point 2 => p 0) h; norm_num [p₁, p₂, pt2_zero] at this
  have hcrossP : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0 := by
    norm_num [p₀, p₁, p₂, pt2_zero, pt2_one]
  have hgpP : InGeneralPosition P := by
    apply inGeneralPosition_2D_of_cross
    intro a ha b hb c hc hab hac hbc
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    all_goals try exact (hac rfl).elim
    all_goals try exact (hbc rfl).elim
    all_goals norm_num [p₀, p₁, p₂, pt2_zero, pt2_one]
  have hcardP : P.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hhddP : ∀ q : Point 2,
      hdd P q = |q 1| + |q 0 - 2 * q 1| / Real.sqrt 5 + |q 0 + 2 * q 1 - 4| / Real.sqrt 5 := by
    intro q
    rw [hdd_three_pt2 h01 h02 h12 hcrossP q,
      infDist_affineSpan_pair_2D h01, infDist_affineSpan_pair_2D h02,
      infDist_affineSpan_pair_2D h12]
    simp only [p₀, p₁, p₂, pt2_zero, pt2_one]
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h1' : |((0 - 0) * q 0 - (4 - 0) * q 1 - ((0 - 0) * 0 - (4 - 0) * 0)) /
        Real.sqrt ((4 - 0) ^ 2 + (0 - 0) ^ 2)| = |q 1| := by
      have hsq : Real.sqrt ((4 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 4 := by
        rw [show (4 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hnum : (0 - 0) * q 0 - (4 - 0) * q 1 - ((0 - 0) * 0 - (4 - 0) * 0) = -(4 * q 1) := by
        ring
      rw [hnum, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      field_simp
    have h2 : |((1 - 0) * q 0 - (2 - 0) * q 1 - ((1 - 0) * 0 - (2 - 0) * 0)) /
        Real.sqrt ((2 - 0) ^ 2 + (1 - 0) ^ 2)| = |q 0 - 2 * q 1| / Real.sqrt 5 := by
      rw [show (2 - 0 : ℝ) ^ 2 + (1 - 0) ^ 2 = 5 by norm_num, abs_div, abs_of_pos hsqrt5_pos]
      congr 2; ring
    have h3 : |((1 - 0) * q 0 - (2 - 4) * q 1 - ((1 - 0) * 4 - (2 - 4) * 0)) /
        Real.sqrt ((2 - 4) ^ 2 + (1 - 0) ^ 2)| = |q 0 + 2 * q 1 - 4| / Real.sqrt 5 := by
      rw [show (2 - 4 : ℝ) ^ 2 + (1 - 0) ^ 2 = 5 by norm_num, abs_div, abs_of_pos hsqrt5_pos]
      congr 2; ring
    rw [h1', h2, h3]
  have hmedP : IsHddMedian P p₂ := by
    rw [isHddMedian_iff]
    intro q
    rw [hhddP p₂, hhddP q]
    simp only [p₂, pt2_zero, pt2_one]
    have hp2_val : |(1 : ℝ)| + |2 - 2 * 1| / Real.sqrt 5 + |2 + 2 * 1 - 4| / Real.sqrt 5 = 1 := by
      norm_num
    rw [hp2_val]
    have htri : 4 * |q 1 - 1| ≤ |q 0 - 2 * q 1| + |q 0 + 2 * q 1 - 4| := by
      have h1 : 4 * (q 1 - 1) = (q 0 + 2 * q 1 - 4) - (q 0 - 2 * q 1) := by ring
      calc
        4 * |q 1 - 1| = |4 * (q 1 - 1)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |(q 0 + 2 * q 1 - 4) - (q 0 - 2 * q 1)| := by rw [h1]
        _ ≤ |q 0 + 2 * q 1 - 4| + |q 0 - 2 * q 1| := abs_sub _ _
        _ = |q 0 - 2 * q 1| + |q 0 + 2 * q 1 - 4| := add_comm _ _
    have hsqrt5_le : Real.sqrt 5 ≤ 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hratio : |q 1 - 1| ≤ (|q 0 - 2 * q 1| + |q 0 + 2 * q 1 - 4|) / Real.sqrt 5 := by
      rw [le_div_iff₀ hsqrt5_pos]
      nlinarith [abs_nonneg (q 1 - 1)]
    have h1y : 1 ≤ |q 1| + |q 1 - 1| := by
      calc
        (1 : ℝ) = |1| := by norm_num
        _ = |q 1 - (q 1 - 1)| := by congr 1; ring
        _ ≤ |q 1| + |q 1 - 1| := abs_sub _ _
    rw [add_div] at hratio
    linarith
  let p₂' : Point 2 := pt2 2 5
  have hTp0 : T p₀ = p₀ := pt2_ext (by norm_num [T, L, p₀, pt2_zero])
    (by norm_num [T, L, p₀, pt2_one])
  have hTp1 : T p₁ = p₁ := pt2_ext (by norm_num [T, L, p₁, pt2_zero])
    (by norm_num [T, L, p₁, pt2_one])
  have hTp2 : T p₂ = p₂' := pt2_ext (by norm_num [T, L, p₂, p₂', pt2_zero])
    (by norm_num [T, L, p₂, p₂', pt2_one])
  have hP'_eq : P.image T = {p₀, p₁, p₂'} := by
    simp [P, hTp0, hTp1, hTp2]
  have h02' : p₀ ≠ p₂' := by
    intro h; have := congrArg (fun p : Point 2 => p 0) h; norm_num [p₀, p₂', pt2_zero] at this
  have h12' : p₁ ≠ p₂' := by
    intro h; have := congrArg (fun p : Point 2 => p 0) h; norm_num [p₁, p₂', pt2_zero] at this
  have hcrossP' : (p₁ 0 - p₀ 0) * (p₂' 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂' 0 - p₀ 0) ≠ 0 := by
    norm_num [p₀, p₁, p₂', pt2_zero, pt2_one]
  have hnotmed : ¬ IsHddMedian (P.image T) (T p₂) := by
    rw [hP'_eq, hTp2, isHddMedian_iff]
    push Not
    refine ⟨pt2 2 0, ?_⟩
    rw [hdd_three_pt2 h01 h02' h12' hcrossP' (pt2 2 0),
      hdd_three_pt2 h01 h02' h12' hcrossP' p₂',
      infDist_affineSpan_pair_2D h01, infDist_affineSpan_pair_2D h02',
      infDist_affineSpan_pair_2D h12', infDist_affineSpan_pair_2D h01,
      infDist_affineSpan_pair_2D h02', infDist_affineSpan_pair_2D h12']
    simp only [p₀, p₁, p₂', pt2_zero, pt2_one]
    have hsq16 : Real.sqrt ((4 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 4 := by
      rw [show (4 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq29a : Real.sqrt ((2 - 0 : ℝ) ^ 2 + (5 - 0) ^ 2) = Real.sqrt 29 := by
      congr 1; norm_num
    have hsq29b : Real.sqrt ((2 - 4 : ℝ) ^ 2 + (5 - 0) ^ 2) = Real.sqrt 29 := by
      congr 1; norm_num
    rw [hsq16, hsq29a, hsq29b]
    norm_num
    have hpos29 : 0 < Real.sqrt 29 := Real.sqrt_pos.mpr (by norm_num)
    rw [abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos hpos29]
    have hlt : 10 / Real.sqrt 29 + 10 / Real.sqrt 29 < 5 := by
      rw [← add_div, div_lt_iff₀ hpos29]
      have h4 : (4 : ℝ) < Real.sqrt 29 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      linarith
    exact hlt
  exact ⟨P, T, p₂, hgpP, hcardP, hmedP, hnotmed⟩

/-- In `ℝ^1`, every invertible affine transformation is a similarity, so HDD medians are
affine-equivariant in dimension 1 (contrasting with Theorem `\label{transformation}` for
`d ≥ 2`). -/
public theorem hdd_affine_equivariant_1D (T : Point 1 ≃ᵃ[ℝ] Point 1)
    (P : Finset (Point 1)) (q : Point 1) :
    IsHddMedian (by classical exact P.image T) (T q) ↔ IsHddMedian P q := by
  classical
  let e0 : Point 1 := EuclideanSpace.single 0 1
  let a : ℝ := (T.linear e0) 0
  have ha_ne : a ≠ 0 := by
    intro h0
    have hzero : T.linear e0 = 0 := pt1_ext h0
    have he0_zero : e0 = 0 := T.linear.injective (by rw [hzero, map_zero])
    have := congrArg (fun x : Point 1 => x 0) he0_zero
    simp [e0] at this
  have hT_lin : ∀ v : Point 1, T.linear v = a • v := by
    intro v
    have hv : v = (v 0) • e0 := pt1_ext (by simp [e0])
    conv_lhs => rw [hv, map_smul]
    exact pt1_ext (by simp [a, e0, mul_comm])
  let S : Similarity 1 :=
    { toAffineEquiv := T
      scale := |a|
      scale_pos := abs_pos.mpr ha_ne
      dist_map := fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : T x - T y = T.linear (x - y) := by
          have hv := T.map_vadd y (x - y)
          simp only [vadd_eq_add, sub_add_cancel] at hv
          exact sub_eq_of_eq_add hv
        rw [hsub, hT_lin (x - y), norm_smul, Real.norm_eq_abs] }
  exact (isHddMedian_iff_of_similarity P S q).symm

end Papers.arxiv_2411_06114
