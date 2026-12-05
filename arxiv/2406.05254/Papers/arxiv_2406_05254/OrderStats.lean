module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatrice Bertolotti, Matteo Russo, Chris
   Schwiegelshohn, Sudarshan Shyam, "Simple and Optimal Sublinear Algorithms for Mean
   Estimation", arXiv:2406.05254, https://arxiv.org/abs/2406.05254. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_05254.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean Estimation via Order Statistics (`MinSumSelect` and `ComputeWinner`)

Section 4 of Beatrice Bertolotti, Matteo Russo, Chris Schwiegelshohn, and Sudarshan Shyam,
*Simple and Optimal Sublinear Algorithms for Mean Estimation* (`arXiv:2406.05254`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2406_05254.kClosestSum`, `Papers.arxiv_2406_05254.winnerThreshold`,
  `Papers.arxiv_2406_05254.computeWinner`: Algorithm 4 (`\label{alg:winners}`,
  `ComputeWinner`, `main.tex:604-615`).
* `Papers.arxiv_2406_05254.minSumSelect`, `Papers.arxiv_2406_05254.balancedDims`:
  Algorithm 3 (`\label{alg:minsum}`, `MinSumSelect`, `main.tex:586-602`).
* `Papers.arxiv_2406_05254.computeWinnerTime`, `Papers.arxiv_2406_05254.minSumSelectTime`,
  `Papers.arxiv_2406_05254.alg1TotalTime`: arithmetic operation counts
  (`main.tex:628-635,724-728`).

## Main results

* `Papers.arxiv_2406_05254.lem_timeCW`: `ComputeWinner` runs in `O(|P|^2 · d)` time
  (`\label{lem:timeCW}`, `main.tex:628-635`).
* `Papers.arxiv_2406_05254.lem_select1`: if at least `7/10` of `P` are `γ`-good,
  `ComputeWinner` returns a `(9/2) γ`-good (hence `5 γ`-good) estimate
  (`\label{lem:select1}`, `main.tex:649-670`).
* `Papers.arxiv_2406_05254.lem_induction`: recursive accuracy guarantee for `MinSumSelect`
  (`\label{lem:induction}`, `main.tex:643-684`).
* `Papers.arxiv_2406_05254.lem_chernoff_counterexample`: counterexample showing the literal
  `b = 3` parameter in `\label{lem:chernoff}` (`main.tex:699-702`) does not suffice when
  `a = 2 · 25^(i+1) · (10/3)^(i+1)`.
* `Papers.arxiv_2406_05254.lem_chernoff_repaired`,
  `Papers.arxiv_2406_05254.lem_chernoff_repaired_fixed_b`: sharp repairs of `\label{lem:chernoff}`
  via `b ≥ 6 · (10/3)^(i+1)` (retaining the `25^(i+1)/a` factor in the Chernoff exponent) or via
  `b = 3` with larger `a(i)`.
* `Papers.arxiv_2406_05254.thm_alg1_repaired`, `Papers.arxiv_2406_05254.thm_alg1_fixed_depth`:
  correctness, sample complexity, and running-time bounds for Algorithm 1 + Algorithm 3
  (`\label{thm:alg1}`, `main.tex:617-624,716-729`).
-/

public section

namespace Papers.arxiv_2406_05254

open scoped BigOperators ENNReal
open Finset

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The order-statistic rank `k = ⌈(7 / 10) * m⌉` used in `ComputeWinner` (`main.tex:608`). -/
@[expose] def winnerThreshold (m : ℕ) : ℕ :=
  (7 * m + 9) / 10

/-- The sum `D_j` of the `k` smallest Euclidean distances from `P j` to points in `P`
(`main.tex:608-610`). -/
noncomputable def kClosestSum {m : ℕ} (P : Fin m → E) (k : ℕ) (j : Fin m) : ℝ := by
  classical
  exact
    if h : (Finset.powersetCard k (Finset.univ : Finset (Fin m))).Nonempty then
      (Finset.powersetCard k (Finset.univ : Finset (Fin m))).inf' h fun T =>
        ∑ l ∈ T, ‖P l - P j‖
    else 0

/-- Index of a minimizer of `kClosestSum P (winnerThreshold m)` (`main.tex:612`). -/
noncomputable def computeWinnerIdx {m : ℕ} (P : Fin m → E) (hm : 0 < m) : Fin m :=
  (Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (kClosestSum P (winnerThreshold m)) ⟨⟨0, hm⟩, mem_univ _⟩).choose

/-- Algorithm 4 (`\label{alg:winners}`, `ComputeWinner(P)`): output the point `P j` minimizing
the sum of distances to its `⌈(7/10)|P|⌉` closest points in `P` (`main.tex:604-615`). -/
@[expose] noncomputable def computeWinner {m : ℕ} (P : Fin m → E) (hm : 0 < m) : E :=
  P (computeWinnerIdx P hm)

/-- Number of `γ`-good estimates in a finite family `P` (using classical decidability). -/
noncomputable def gammaGoodCount {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → E) (ε γ : ℝ) (P : κ → E) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : κ => IsGammaGood A ε γ (P j)).card

/-- Algorithm 3 (`\label{alg:minsum}`, `MinSumSelect(P, i)`): recursively partition `P` along
the cluster dimensions `dims : Fin (i + 1) → ℕ` and consolidate at each level using
`ComputeWinner` (`main.tex:586-602`). -/
@[expose] noncomputable def minSumSelect :
    (i : ℕ) → (dims : Fin (i + 1) → ℕ) → (∀ k, 0 < dims k) →
    (((k : Fin (i + 1)) → Fin (dims k)) → E) → E
  | 0, dims, hpos, P =>
      computeWinner
        (fun j : Fin (dims 0) => P (fun k => Fin.cast (congrArg dims (Fin.eq_zero k).symm) j))
        (hpos 0)
  | i + 1, dims, hpos, P =>
      computeWinner
        (fun j : Fin (dims (Fin.last (i + 1))) =>
          minSumSelect i (fun k => dims k.castSucc) (fun k => hpos k.castSucc)
            (fun x => P (Fin.snoc x j)))
        (hpos (Fin.last (i + 1)))

/-- Arithmetic operation count for `ComputeWinner` on `m` points in `ℝ^d` (`main.tex:633-635`):
`m^2 * d` for all pairwise distances plus `2 * m^2` for linear-time rank selection and summing. -/
@[expose] def computeWinnerTime (m d : ℕ) : ℕ :=
  m * m * d + 2 * m * m

/-- Arithmetic operation count for recursive `MinSumSelect` (`main.tex:725-727`). -/
@[expose] def minSumSelectTime : (i : ℕ) → (Fin (i + 1) → ℕ) → ℕ → ℕ
  | 0, dims, d => computeWinnerTime (dims 0) d
  | i + 1, dims, d =>
      dims (Fin.last (i + 1)) * minSumSelectTime i (fun k => dims k.castSucc) d +
        computeWinnerTime (dims (Fin.last (i + 1))) d

/-- Total operation count of Algorithm 1 + Algorithm 3: computing `∏ k, dims k` empirical means of
size `s` in `ℝ^d`, followed by `MinSumSelect` (`main.tex:728`). -/
@[expose] def alg1TotalTime (i : ℕ) (dims : Fin (i + 1) → ℕ) (s d : ℕ) : ℕ :=
  (∏ k, dims k) * s * d + minSumSelectTime i dims d

/-- Upper branch dimensions `max 1 ⌊M^(2^(-r))⌋` paired with leaf cluster size
`⌈M / ∏_{r=1}^i dims_r⌉` so that `M ≤ ∏ k, balancedDims i M k ≤ 2 M`. -/
@[expose] noncomputable def balancedUpperDim (M r : ℕ) : ℕ :=
  max 1 ⌊(M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r)⌋₊

/-- Balanced recursive cluster dimensions for depth `i` and target block count `M`. -/
@[expose] noncomputable def balancedDims (i M : ℕ) : Fin (i + 1) → ℕ :=
  fun k =>
    if k.val = 0 then
      let prodUpper := ∏ r ∈ Finset.Icc 1 i, balancedUpperDim M r
      (M + prodUpper - 1) / prodUpper
    else
      balancedUpperDim M (i + 1 - k.val)

end Algorithms

section DeterministicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma `lem:timeCW`** (`main.tex:628-635`): `ComputeWinner` on `m` points in `ℝ^d` (`d ≥ 1`)
takes at most `3 * m^2 * d` operations (`O(m^2 · d)`). -/
theorem lem_timeCW {m d : ℕ} (hd : 1 ≤ d) :
    (computeWinnerTime m d : ℝ) ≤ 3 * (m : ℝ) ^ 2 * d := by
  unfold computeWinnerTime
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast
  nlinarith [sq_nonneg (m : ℝ)]

private theorem winnerThreshold_pos {m : ℕ} (hm : 0 < m) : 0 < winnerThreshold m := by
  unfold winnerThreshold; omega

private theorem winnerThreshold_le {m : ℕ} (hm : 0 < m) : winnerThreshold m ≤ m := by
  unfold winnerThreshold; omega

private theorem seven_mul_le_ten_mul_winnerThreshold (m : ℕ) :
    7 * m ≤ 10 * winnerThreshold m := by
  unfold winnerThreshold; omega

private theorem winnerThreshold_le_of_seven_tenths {m g : ℕ}
    (h : (7 / 10 : ℝ) * m ≤ g) : winnerThreshold m ≤ g := by
  have h1 : 7 * m ≤ 10 * g := by
    have : (7 : ℝ) * m ≤ 10 * g := by linarith
    exact_mod_cast this
  unfold winnerThreshold
  omega

omit [InnerProductSpace ℝ E] in
private theorem kClosestSum_le {m k : ℕ} (P : Fin m → E) (T : Finset (Fin m)) (hT : T.card = k)
    (j : Fin m) : kClosestSum P k j ≤ ∑ l ∈ T, ‖P l - P j‖ := by
  classical
  have hmem : T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin m))).Nonempty := ⟨T, hmem⟩
  unfold kClosestSum
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ hmem

omit [InnerProductSpace ℝ E] in
private theorem exists_kClosestSum_subset {m k : ℕ} (P : Fin m → E) (hk : k ≤ m) (j : Fin m) :
    ∃ T : Finset (Fin m), T.card = k ∧ ∑ l ∈ T, ‖P l - P j‖ = kClosestSum P k j := by
  classical
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin m))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨T, hT_mem, hT_eq⟩ := Finset.exists_mem_eq_inf' hne (fun T => ∑ l ∈ T, ‖P l - P j‖)
  refine ⟨T, (Finset.mem_powersetCard.mp hT_mem).2, ?_⟩
  unfold kClosestSum
  simp only [hne, ↓reduceDIte, ← hT_eq]

omit [InnerProductSpace ℝ E] in
private theorem computeWinnerIdx_le {m : ℕ} (P : Fin m → E) (hm : 0 < m) (j : Fin m) :
    kClosestSum P (winnerThreshold m) (computeWinnerIdx P hm) ≤
      kClosestSum P (winnerThreshold m) j := by
  classical
  have hspec := (Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (kClosestSum P (winnerThreshold m)) ⟨⟨0, hm⟩, mem_univ _⟩).choose_spec
  exact hspec.2 j (mem_univ j)

omit [InnerProductSpace ℝ E] in
/-- **Lemma `lem:select1`** (metric form, `main.tex:649-670`): if at least `(7 / 10) * m` points
in `P` lie within `R` of `μ`, then `ComputeWinner(P)` lies within `(9 / 2) * R` (hence `5 * R`)
of `μ`. -/
theorem lem_select1_metric {m : ℕ} (hm : 0 < m) {μ : E} {R : ℝ} (hR : 0 ≤ R) {P : Fin m → E}
    (hgood : (7 / 10 : ℝ) * m ≤ (Finset.univ.filter fun j : Fin m => ‖P j - μ‖ ≤ R).card) :
    ‖computeWinner P hm - μ‖ ≤ 5 * R := by
  classical
  set G : Finset (Fin m) := Finset.univ.filter fun j : Fin m => ‖P j - μ‖ ≤ R
  set k : ℕ := winnerThreshold m
  have hk_pos : 0 < k := winnerThreshold_pos hm
  have hk_le_m : k ≤ m := winnerThreshold_le hm
  have hk_le_G : k ≤ G.card := winnerThreshold_le_of_seven_tenths hgood
  have h7m : 7 * m ≤ 10 * k := seven_mul_le_ten_mul_winnerThreshold m
  -- Step 1: pick a good point j' and a k-element subset T' ⊆ G; then D(j') ≤ 2 k R
  obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq hk_le_G
  have hG_ne : G.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk_pos hk_le_G)
  obtain ⟨j', hj'⟩ := hG_ne
  have hj'_good : ‖P j' - μ‖ ≤ R := (mem_filter.mp hj').2
  have hD_j' : kClosestSum P k j' ≤ 2 * (k : ℝ) * R := by
    calc kClosestSum P k j'
        ≤ ∑ l ∈ T', ‖P l - P j'‖ := kClosestSum_le P T' hT'_card j'
      _ ≤ ∑ _l ∈ T', (2 * R) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl_good : ‖P l - μ‖ ≤ R := (mem_filter.mp (hT'_sub hl)).2
          have htri : ‖P l - P j'‖ ≤ ‖P l - μ‖ + ‖μ - P j'‖ := by
            have := norm_add_le (P l - μ) (μ - P j')
            simpa [sub_add_sub_cancel] using this
          rw [norm_sub_rev μ (P j')] at htri
          linarith
      _ = 2 * (k : ℝ) * R := by rw [Finset.sum_const, hT'_card, nsmul_eq_mul]; ring
  -- Step 2: let j₀ be the winner and T₀ its k closest points; bound |T₀ ∩ G| ≥ 2 k - m > 0
  set j₀ := computeWinnerIdx P hm
  have hD_j₀ : kClosestSum P k j₀ ≤ 2 * (k : ℝ) * R :=
    (computeWinnerIdx_le P hm j').trans hD_j'
  obtain ⟨T₀, hT₀_card, hT₀_sum⟩ := exists_kClosestSum_subset P hk_le_m j₀
  have hinter_card : 2 * k - m ≤ (T₀ ∩ G).card := by
    have hunion : (T₀ ∪ G).card ≤ m := by
      have := Finset.card_le_univ (T₀ ∪ G)
      simpa using this
    have hie := Finset.card_union_add_card_inter T₀ G
    omega
  have h2km_pos : 0 < 2 * k - m := by omega
  have hinter_ne : (T₀ ∩ G).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le h2km_pos hinter_card)
  -- Step 3: average distance over T₀ ∩ G gives some l ∈ T₀ ∩ G with ‖P l - P j₀‖ ≤ (7 / 2) R
  obtain ⟨l₀, hl₀_mem, hl₀_min⟩ :=
    Finset.exists_min_image (T₀ ∩ G) (fun l => ‖P l - P j₀‖) hinter_ne
  have hsum_inter : ((T₀ ∩ G).card : ℝ) * ‖P l₀ - P j₀‖ ≤ 2 * (k : ℝ) * R := by
    calc ((T₀ ∩ G).card : ℝ) * ‖P l₀ - P j₀‖
        = ∑ _l ∈ T₀ ∩ G, ‖P l₀ - P j₀‖ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ T₀ ∩ G, ‖P l - P j₀‖ := Finset.sum_le_sum fun l hl => hl₀_min l hl
      _ ≤ ∑ l ∈ T₀, ‖P l - P j₀‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => norm_nonneg _
      _ = kClosestSum P k j₀ := hT₀_sum
      _ ≤ 2 * (k : ℝ) * R := hD_j₀
  have hratio : (4 : ℝ) * k ≤ 7 * (T₀ ∩ G).card := by
    have hnat : 4 * k ≤ 7 * (2 * k - m) := by omega
    have hnat2 : 4 * k ≤ 7 * (T₀ ∩ G).card := hnat.trans (Nat.mul_le_mul_left 7 hinter_card)
    exact_mod_cast hnat2
  have hl₀_dist : ‖P l₀ - P j₀‖ ≤ (7 / 2 : ℝ) * R := by
    have hcard_pos : (0 : ℝ) < (T₀ ∩ G).card :=
      Nat.cast_pos.mpr (lt_of_lt_of_le h2km_pos hinter_card)
    nlinarith
  have hl₀_good : ‖P l₀ - μ‖ ≤ R := (mem_filter.mp (Finset.mem_inter.mp hl₀_mem).2).2
  have htri : ‖P j₀ - μ‖ ≤ ‖P j₀ - P l₀‖ + ‖P l₀ - μ‖ := by
    have := norm_add_le (P j₀ - P l₀) (P l₀ - μ)
    simpa [sub_add_sub_cancel] using this
  rw [norm_sub_rev (P j₀) (P l₀)] at htri
  unfold computeWinner
  linarith

/-- **Lemma `lem:select1`** (`main.tex:649-652`): if at least `(7 / 10) * m` means in `P` are
`γ`-good, then `ComputeWinner(P)` is `5 γ`-good. -/
theorem lem_select1 {ι : Type*} [Fintype ι] (A : ι → E)
    {ε γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (hm : 0 < m) {P : Fin m → E}
    (hgood : (7 / 10 : ℝ) * m ≤ gammaGoodCount A ε γ P) :
    IsGammaGood A ε (5 * γ) (computeWinner P hm) := by
  classical
  rw [isGammaGood_iff_norm_sub_le, mul_assoc]
  unfold gammaGoodCount at hgood
  have hgood' : (7 / 10 : ℝ) * m ≤
      (Finset.univ.filter fun j : Fin m =>
        ‖P j - pointMean A‖ ≤ γ * √(ε * optCost A / Fintype.card ι)).card := by
    refine hgood.trans_eq ?_
    congr 2
  exact lem_select1_metric hm (by positivity) hgood'

omit [InnerProductSpace ℝ E] in
/-- **Lemma `lem:induction`** (metric form, `main.tex:643-684`): by induction on recursion depth
`i`, if at least `1 - (3 / 10)^(i + 1)` of the leaves of `P` lie within `R` of `μ`, then
`minSumSelect i dims hpos P` lies within `5^(i + 1) * R` of `μ`. -/
theorem lem_induction_metric :
    ∀ (i : ℕ) (dims : Fin (i + 1) → ℕ) (hpos : ∀ k, 0 < dims k)
      {μ : E} {R : ℝ} (_hR : 0 ≤ R)
      (P : ((k : Fin (i + 1)) → Fin (dims k)) → E),
      (1 - (3 / 10 : ℝ) ^ (i + 1)) * (∏ k, dims k : ℝ) ≤
        (Finset.univ.filter fun x => ‖P x - μ‖ ≤ R).card →
      ‖minSumSelect i dims hpos P - μ‖ ≤ (5 : ℝ) ^ (i + 1) * R
  | 0, dims, hpos, μ, R, hR, P, hgood => by
    classical
    simp only [minSumSelect, zero_add, pow_one] at hgood ⊢
    have hprod1 : (∏ k : Fin 1, (dims k : ℝ)) = (dims 0 : ℝ) := Fin.prod_univ_one _
    rw [hprod1] at hgood
    -- Transfer cardinality across Fin (dims 0) ≃ ((k : Fin 1) → Fin (dims k))
    let e : Fin (dims 0) ≃ ((k : Fin 1) → Fin (dims k)) :=
      { toFun := fun j k => Fin.cast (congrArg dims (Fin.eq_zero k).symm) j
        invFun := fun x => x 0
        left_inv := fun j => by simp
        right_inv := fun x => funext fun k => by
          fin_cases k
          simp }
    have hcard_eq :
        (Finset.univ.filter fun j : Fin (dims 0) => ‖P (e j) - μ‖ ≤ R).card =
        (Finset.univ.filter fun x : (k : Fin 1) → Fin (dims k) => ‖P x - μ‖ ≤ R).card := by
      refine Finset.card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h)
        (fun x hx => ⟨e.symm x, ?_, e.apply_symm_apply x⟩)
      · simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact hj
      · simp only [mem_filter, mem_univ, true_and, e.apply_symm_apply] at hx ⊢
        exact hx
    have h7 : (7 / 10 : ℝ) * dims 0 ≤
        (Finset.univ.filter fun j : Fin (dims 0) => ‖P (e j) - μ‖ ≤ R).card := by
      rw [hcard_eq]
      linarith
    exact lem_select1_metric (hpos 0) hR h7
  | i + 1, dims, hpos, μ, R, hR, P, hgood => by
    classical
    let dims' : Fin (i + 1) → ℕ := fun k => dims k.castSucc
    let q : ℕ := dims (Fin.last (i + 1))
    let S : ℕ := ∏ k : Fin (i + 1), dims' k
    have hq_pos : 0 < q := hpos (Fin.last (i + 1))
    have hS_pos : 0 < S := Finset.prod_pos fun k _ => hpos k.castSucc
    have hprod_eq : ∏ k : Fin (i + 2), dims k = S * q := by
      rw [Fin.prod_univ_castSucc]
    -- Count total bad leaves across all clusters
    let badLeaves (j : Fin q) : ℕ :=
      (Finset.univ.filter fun x : (k : Fin (i + 1)) → Fin (dims' k) =>
        ¬(‖P (Fin.snoc x j) - μ‖ ≤ R)).card
    let totalBad : ℕ :=
      (Finset.univ.filter fun y : (k : Fin (i + 2)) → Fin (dims k) => ¬(‖P y - μ‖ ≤ R)).card
    have htotal_eq : totalBad = ∑ j : Fin q, badLeaves j := by
      -- Bijection between ((k : Fin (i+2)) → Fin (dims k)) and
      -- Fin q × ((k : Fin (i+1)) → Fin (dims' k))
      let e : (Σ _j : Fin q, ((k : Fin (i + 1)) → Fin (dims' k))) ≃
          ((k : Fin (i + 2)) → Fin (dims k)) :=
        { toFun := fun p => Fin.snoc p.2 p.1
          invFun := fun y => ⟨y (Fin.last (i + 1)), fun k => y k.castSucc⟩
          left_inv := fun ⟨j, x⟩ => by
            ext
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun y => by
            funext k
            refine Fin.lastCases ?_ (fun r => ?_) k
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc] }
      have hcard_sigma : totalBad =
          (Finset.univ.filter fun p : Σ _j : Fin q, ((k : Fin (i + 1)) → Fin (dims' k)) =>
            ¬(‖P (e p) - μ‖ ≤ R)).card := by
        refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_)
          (fun _ _ _ _ h => e.symm.injective h)
          (fun p hp => ⟨e p, ?_, e.symm_apply_apply p⟩)
        · simp only [mem_filter, mem_univ, true_and, e.apply_symm_apply] at hy ⊢
          exact hy
        · simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact hp
      rw [hcard_sigma]
      have hfilt : (Finset.univ.filter fun p : Σ _j : Fin q, ((k : Fin (i + 1)) → Fin (dims' k)) =>
          ¬(‖P (e p) - μ‖ ≤ R)) =
          Finset.univ.sigma fun j : Fin q =>
            Finset.univ.filter fun x : (k : Fin (i + 1)) → Fin (dims' k) =>
              ¬(‖P (Fin.snoc x j) - μ‖ ≤ R) := by
        ext ⟨j, x⟩
        simp [e]
      rw [hfilt, Finset.card_sigma]
    have htotal_le : (totalBad : ℝ) ≤ (3 / 10 : ℝ) ^ (i + 2) * (S * q : ℝ) := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ((k : Fin (i + 2)) → Fin (dims k))))
        (p := fun y => ‖P y - μ‖ ≤ R)
      rw [Finset.card_univ, Fintype.card_pi] at hsum
      have hcard_prod : (∏ k : Fin (i + 2), Fintype.card (Fin (dims k))) = ∏ k, dims k := by
        simp [Fintype.card_fin]
      rw [hcard_prod] at hsum
      have hsumR : ((Finset.univ.filter fun y => ‖P y - μ‖ ≤ R).card : ℝ) + (totalBad : ℝ) =
          (∏ k : Fin (i + 2), dims k : ℝ) := by exact_mod_cast hsum
      have hprodR : ((∏ k : Fin (i + 2), dims k : ℕ) : ℝ) = (S : ℝ) * (q : ℝ) := by
        rw [hprod_eq, Nat.cast_mul]
      have hprodR' : (∏ k : Fin (i + 2), (dims k : ℝ)) = (S : ℝ) * (q : ℝ) := by
        rw [← Nat.cast_prod, hprodR]
      rw [hprodR'] at hgood
      rw [← Nat.cast_prod, hprodR] at hsumR
      linarith
    -- Define bad clusters: strictly more than (3/10)^(i+1) * S bad leaves
    let badClusters : Finset (Fin q) :=
      Finset.univ.filter fun j : Fin q => (3 / 10 : ℝ) ^ (i + 1) * S < (badLeaves j : ℝ)
    have hbad_card : (badClusters.card : ℝ) ≤ (3 / 10 : ℝ) * q := by
      have hsum_bad : (badClusters.card : ℝ) * ((3 / 10 : ℝ) ^ (i + 1) * S) ≤ (totalBad : ℝ) := by
        calc (badClusters.card : ℝ) * ((3 / 10 : ℝ) ^ (i + 1) * S)
            = ∑ _j ∈ badClusters, ((3 / 10 : ℝ) ^ (i + 1) * S) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ badClusters, (badLeaves j : ℝ) :=
              Finset.sum_le_sum fun j hj => (mem_filter.mp hj).2.le
          _ ≤ ∑ j : Fin q, (badLeaves j : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                Nat.cast_nonneg _
          _ = (totalBad : ℝ) := by rw [htotal_eq, Nat.cast_sum]
      have hfactor_pos : (0 : ℝ) < (3 / 10 : ℝ) ^ (i + 1) * S := by positivity
      have hpow : (3 / 10 : ℝ) ^ (i + 2) * ((S : ℝ) * q) =
          ((3 / 10 : ℝ) * q) * ((3 / 10 : ℝ) ^ (i + 1) * S) := by ring
      have hcomb : (badClusters.card : ℝ) * ((3 / 10 : ℝ) ^ (i + 1) * S) ≤
          ((3 / 10 : ℝ) * q) * ((3 / 10 : ℝ) ^ (i + 1) * S) :=
        hsum_bad.trans (htotal_le.trans_eq hpow)
      exact le_of_mul_le_mul_right hcomb hfactor_pos
    -- Every non-bad cluster satisfies the IH and outputs a 5^(i+1) * R-good point
    let winners : Fin q → E := fun j =>
      minSumSelect i dims' (fun k => hpos k.castSucc) (fun x => P (Fin.snoc x j))
    have hgood_sub : (Finset.univ.filter fun j : Fin q =>
        ¬((3 / 10 : ℝ) ^ (i + 1) * S < (badLeaves j : ℝ))) ⊆
        (Finset.univ.filter fun j : Fin q => ‖winners j - μ‖ ≤ (5 : ℝ) ^ (i + 1) * R) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and, not_lt] at hj ⊢
      apply lem_induction_metric i dims' (fun k => hpos k.castSucc) hR
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ((k : Fin (i + 1)) → Fin (dims' k))))
        (p := fun x => ‖P (Fin.snoc x j) - μ‖ ≤ R)
      rw [Finset.card_univ, Fintype.card_pi] at hsum
      have hcardS : (∏ k : Fin (i + 1), Fintype.card (Fin (dims' k))) = S := by
        simp [S, Fintype.card_fin]
      rw [hcardS] at hsum
      have hsumR :
          ((Finset.univ.filter fun x => ‖P (Fin.snoc x j) - μ‖ ≤ R).card : ℝ) +
            (badLeaves j : ℝ) = (S : ℝ) := by exact_mod_cast hsum
      have hprodS : (∏ k : Fin (i + 1), (dims' k : ℝ)) = (S : ℝ) := by
        rw [← Nat.cast_prod]
      rw [hprodS]
      linarith
    have hwinners_good : (7 / 10 : ℝ) * q ≤
        (Finset.univ.filter fun j : Fin q => ‖winners j - μ‖ ≤ (5 : ℝ) ^ (i + 1) * R).card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
        (p := fun j => (3 / 10 : ℝ) ^ (i + 1) * S < (badLeaves j : ℝ))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      have hsumR : (badClusters.card : ℝ) +
          ((Finset.univ.filter fun j : Fin q =>
            ¬((3 / 10 : ℝ) ^ (i + 1) * S < (badLeaves j : ℝ))).card : ℝ) = (q : ℝ) := by
        exact_mod_cast hsum
      have hle : ((Finset.univ.filter fun j : Fin q =>
            ¬((3 / 10 : ℝ) ^ (i + 1) * S < (badLeaves j : ℝ))).card : ℝ) ≤
          ((Finset.univ.filter fun j : Fin q =>
            ‖winners j - μ‖ ≤ (5 : ℝ) ^ (i + 1) * R).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hgood_sub)
      linarith
    have hres := lem_select1_metric hq_pos (by positivity : 0 ≤ (5 : ℝ) ^ (i + 1) * R) hwinners_good
    have hpow5 : (5 : ℝ) * ((5 : ℝ) ^ (i + 1) * R) = (5 : ℝ) ^ (i + 2) * R := by ring
    rw [hpow5] at hres
    exact hres

/-- **Lemma `lem:induction`** (`main.tex:643-646`): if at least `1 - (3 / 10)^(i + 1)` of the
empirical means in `P` are `γ`-good, then `MinSumSelect(P, i)` returns a `5^(i + 1) * γ`-good
estimate. -/
theorem lem_induction {ι : Type*} [Fintype ι] (A : ι → E)
    (i : ℕ) (dims : Fin (i + 1) → ℕ) (hpos : ∀ k, 0 < dims k)
    {ε γ : ℝ} (hγ : 0 ≤ γ) (P : ((k : Fin (i + 1)) → Fin (dims k)) → E)
    (hgood : (1 - (3 / 10 : ℝ) ^ (i + 1)) * (∏ k, dims k : ℝ) ≤ gammaGoodCount A ε γ P) :
    IsGammaGood A ε ((5 : ℝ) ^ (i + 1) * γ) (minSumSelect i dims hpos P) := by
  classical
  rw [isGammaGood_iff_norm_sub_le, mul_assoc]
  unfold gammaGoodCount at hgood
  have hgood' : (1 - (3 / 10 : ℝ) ^ (i + 1)) * (∏ k, dims k : ℝ) ≤
      (Finset.univ.filter fun x =>
        ‖P x - pointMean A‖ ≤ γ * √(ε * optCost A / Fintype.card ι)).card := by
    refine hgood.trans_eq ?_
    congr 2
  exact lem_induction_metric i dims hpos (by positivity) P hgood'

end DeterministicAnalysis

section BalancedTreeBounds

/-- Every dimension in `balancedDims i M` is positive when `M ≥ 1`. -/
theorem balancedDims_pos (i : ℕ) {M : ℕ} (hM : 1 ≤ M) (k : Fin (i + 1)) :
    0 < balancedDims i M k := by
  unfold balancedDims
  split_ifs with hk
  · set P := ∏ r ∈ Finset.Icc 1 i, balancedUpperDim M r
    have hP_pos : 0 < P :=
      Finset.prod_pos fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    exact Nat.div_pos (by omega) hP_pos
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Helper: geometric sum `∑_{r=1}^i (1/2)^r = 1 - (1/2)^i`. -/
private theorem sum_inv_two_pow_Icc (i : ℕ) :
    ∑ r ∈ Finset.Icc 1 i, ((2 : ℝ)⁻¹ ^ r) = 1 - (2 : ℝ)⁻¹ ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsplit : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    ring

/-- The upper product `∏_{r=1}^i balancedUpperDim M r` lies in
`[2^(-i) * M^(1 - 2^-i), M^(1 - 2^-i)]`. -/
private theorem prod_balancedUpperDim_bounds (i : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ((2 : ℝ)⁻¹ ^ i) * (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i) ≤
      (∏ r ∈ Finset.Icc 1 i, balancedUpperDim M r : ℝ) ∧
    (∏ r ∈ Finset.Icc 1 i, balancedUpperDim M r : ℝ) ≤ (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hterm_ge : ∀ r ∈ Finset.Icc 1 i,
      (2 : ℝ)⁻¹ * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r) ≤ (balancedUpperDim M r : ℝ) := by
    intro r _
    set x := (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r)
    have hx_eq : (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r) = x := rfl
    have hx1 : 1 ≤ x := Real.one_le_rpow hM1 (by positivity)
    unfold balancedUpperDim
    rw [hx_eq]
    have hfl : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    rcases le_or_gt x 2 with hx2 | hx2
    · have h1 : (1 : ℝ) ≤ (max 1 ⌊x⌋₊ : ℕ) := by exact_mod_cast le_max_left 1 ⌊x⌋₊
      linarith
    · have h1 : (⌊x⌋₊ : ℝ) ≤ (max 1 ⌊x⌋₊ : ℕ) := by exact_mod_cast le_max_right 1 ⌊x⌋₊
      linarith
  have hterm_le : ∀ r ∈ Finset.Icc 1 i,
      (balancedUpperDim M r : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r) := by
    intro r _
    set x := (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r)
    have hx1 : 1 ≤ x := Real.one_le_rpow hM1 (by positivity)
    unfold balancedUpperDim
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hx1 (Nat.floor_le (by positivity))
  have hprod_rpow : ∏ r ∈ Finset.Icc 1 i, (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r) =
      (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i) := by
    rw [← Real.rpow_sum_of_pos hMpos, sum_inv_two_pow_Icc]
  constructor
  · calc ((2 : ℝ)⁻¹ ^ i) * (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i)
        = (∏ _r ∈ Finset.Icc 1 i, (2 : ℝ)⁻¹) *
            ∏ r ∈ Finset.Icc 1 i, (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r) := by
          rw [Finset.prod_const, Nat.card_Icc, show i + 1 - 1 = i by omega, hprod_rpow]
      _ = ∏ r ∈ Finset.Icc 1 i, ((2 : ℝ)⁻¹ * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r)) := by
          rw [Finset.prod_mul_distrib]
      _ ≤ ∏ r ∈ Finset.Icc 1 i, (balancedUpperDim M r : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm_ge
  · calc (∏ r ∈ Finset.Icc 1 i, (balancedUpperDim M r : ℝ))
        ≤ ∏ r ∈ Finset.Icc 1 i, (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ r) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hterm_le
      _ = (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i) := hprod_rpow

/-- Total leaves of `balancedDims i M` lie between `M` and `2 * M`. -/
theorem prod_balancedDims_bounds (i : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    M ≤ ∏ k : Fin (i + 1), balancedDims i M k ∧
    ∏ k : Fin (i + 1), balancedDims i M k ≤ 2 * M := by
  have hprod_split : ∏ k : Fin (i + 1), balancedDims i M k =
      balancedDims i M 0 * ∏ r ∈ Finset.Icc 1 i, balancedUpperDim M r := by
    rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_bij (fun (k : Fin i) _ => i - k.val)
      (fun k _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ _ k₂ _ h => Fin.ext (by omega))
      (fun r hr => ⟨⟨i - r, by simp only [mem_Icc] at hr; omega⟩, mem_univ _,
        by simp only [mem_Icc] at hr ⊢; omega⟩)
      (fun k _ => ?_)
    unfold balancedDims
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    congr 1
    omega
  set P := ∏ r ∈ Finset.Icc 1 i, balancedUpperDim M r
  have hP_pos : 0 < P :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hP_le_M : P ≤ M := by
    have h1 := (prod_balancedUpperDim_bounds i hM).2
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i) ≤ (M : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1
        (by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i by positivity])
    rw [Real.rpow_one] at h2
    have h3 : (P : ℝ) ≤ (M : ℝ) := by
      have : (P : ℝ) = ∏ r ∈ Finset.Icc 1 i, (balancedUpperDim M r : ℝ) := by
        push_cast [P]; rfl
      linarith
    exact_mod_cast h3
  have h0 : balancedDims i M 0 = (M + P - 1) / P := by
    unfold balancedDims
    simp [P]
  rw [hprod_split, h0]
  have hdiv_ge : M ≤ ((M + P - 1) / P) * P := by
    have hmod := Nat.div_add_mod (M + P - 1) P
    have hlt := Nat.mod_lt (M + P - 1) hP_pos
    rw [mul_comm] at hmod
    omega
  have hdiv_le : ((M + P - 1) / P) * P ≤ 2 * M := by
    have hle1 : ((M + P - 1) / P) * P ≤ M + P - 1 := by
      rw [mul_comm]; exact Nat.mul_div_le (M + P - 1) P
    omega
  exact ⟨hdiv_ge, hdiv_le⟩

/-- Explicit non-recursive formula for `minSumSelectTime`: sum of `computeWinnerTime` over all
tree levels weighted by the number of nodes at each level. -/
private theorem minSumSelectTime_eq_sum :
    ∀ (i : ℕ) (dims : Fin (i + 1) → ℕ) (d : ℕ),
      minSumSelectTime i dims d =
        ∑ k : Fin (i + 1),
          (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k < j), dims j) *
            computeWinnerTime (dims k) d
  | 0, dims, d => by
    have hempty : (Finset.univ.filter fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by
      ext j; fin_cases j; simp
    rw [minSumSelectTime, Fin.sum_univ_one, hempty, Finset.prod_empty, one_mul]
  | i + 1, dims, d => by
    rw [minSumSelectTime, minSumSelectTime_eq_sum i (fun k => dims k.castSucc) d, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.univ.filter fun j : Fin (i + 2) => Fin.last (i + 1) < j) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_last j
    rw [hlast, Finset.prod_empty, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]
    congr 1
    have hfilt : (Finset.univ.filter fun j : Fin (i + 2) => k.castSucc < j) =
        insert (Fin.last (i + 1))
          ((Finset.univ.filter fun j : Fin (i + 1) => k < j).image Fin.castSucc) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
      refine Fin.lastCases ?_ (fun r => ?_) j
      · simp [Fin.castSucc_lt_last]
      · simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or]
        constructor
        · intro h; exact ⟨r, h, rfl⟩
        · rintro ⟨r', hr', heq⟩
          have := Fin.castSucc_injective (i + 1) heq
          rwa [← this]
    rw [hfilt, Finset.prod_insert, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      exact Fin.castSucc_ne_last r hr

/-- Running time bound for `minSumSelectTime` on `balancedDims i M`:
at most `3 * (i * M + 2^(i + 2) * M^(1 + 2^(-i))) * d`. -/
theorem minSumSelectTime_balanced_le (i : ℕ) {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) :
    (minSumSelectTime i (balancedDims i M) d : ℝ) ≤
      3 * ((i : ℝ) * M + (2 : ℝ) ^ (i + 2) * (M : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i)) * d := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hd_pos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [minSumSelectTime_eq_sum]
  push_cast
  rw [Fin.sum_univ_succ]
  -- Bound the leaf term (k = 0): (∏_{j > 0} dims j) * computeWinnerTime (dims 0) d
  have hleaf : ((∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => (0 : Fin (i + 1)) < j),
      (balancedDims i M j : ℝ)) * (computeWinnerTime (balancedDims i M 0) d : ℝ)) ≤
      3 * ((2 : ℝ) ^ (i + 2) * (M : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i)) * d := by
    have hcw := lem_timeCW (m := balancedDims i M 0) hd
    have hprod_gt0 : (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => (0 : Fin (i + 1)) < j),
        balancedDims i M j) * balancedDims i M 0 = ∏ j : Fin (i + 1), balancedDims i M j := by
      have hfilt : (Finset.univ.filter fun j : Fin (i + 1) => (0 : Fin (i + 1)) < j) =
          Finset.univ.erase 0 := by
        ext j
        simp only [mem_filter, mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.pos_iff_ne_zero]
        tauto
      rw [hfilt, mul_comm, Finset.mul_prod_erase _ _ (mem_univ 0)]
    have hprod_le : (∏ j : Fin (i + 1), balancedDims i M j : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (prod_balancedDims_bounds i hM).2
    -- Bound dims 0 ≤ 2^(i+1) * M^(2^-i)
    set P := ∏ r ∈ Finset.Icc 1 i, balancedUpperDim M r
    have hP_pos : 0 < P :=
      Finset.prod_pos fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hP_ge : ((2 : ℝ)⁻¹ ^ i) * (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i) ≤ (P : ℝ) := by
      have := (prod_balancedUpperDim_bounds i hM).1
      simpa [P] using this
    have hdim0_le : (balancedDims i M 0 : ℝ) ≤ (2 : ℝ) ^ (i + 1) * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) := by
      have h0 : balancedDims i M 0 = (M + P - 1) / P := by unfold balancedDims; simp [P]
      rw [h0]
      have hdiv : (((M + P - 1) / P : ℕ) : ℝ) ≤ (M : ℝ) / P + 1 := by
        have hnat : ((M + P - 1) / P) * P ≤ M + P - 1 := by
          rw [mul_comm]; exact Nat.mul_div_le _ _
        have hR : (((M + P - 1) / P : ℕ) : ℝ) * P ≤ (M : ℝ) + P := by
          have : ((M + P - 1) / P) * P ≤ M + P := le_trans hnat (Nat.sub_le _ _)
          exact_mod_cast this
        have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
        have hle' : (((M + P - 1) / P : ℕ) : ℝ) ≤ ((M : ℝ) + P) / P := (le_div_iff₀ hP').mpr hR
        rwa [add_div, div_self hP'.ne'] at hle'
      have hMdivP : (M : ℝ) / P ≤ (2 : ℝ) ^ i * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hP_pos)]
        calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ = (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i + (1 - (2 : ℝ)⁻¹ ^ i)) := by ring_nf
          _ = (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) * (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i) :=
              Real.rpow_add hMpos _ _
          _ = ((2 : ℝ) ^ i * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i)) *
                (((2 : ℝ)⁻¹ ^ i) * (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ i)) := by
              rw [inv_pow]; field_simp
          _ ≤ ((2 : ℝ) ^ i * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i)) * P :=
              mul_le_mul_of_nonneg_left hP_ge (by positivity)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (Real.one_le_rpow hM1 (by positivity))
      calc (((M + P - 1) / P : ℕ) : ℝ) ≤ (M : ℝ) / P + 1 := hdiv
        _ ≤ (2 : ℝ) ^ i * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) + (2 : ℝ) ^ i * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) :=
            by linarith
        _ = (2 : ℝ) ^ (i + 1) * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i) := by ring
    have hprod_gt0_R :
        (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => (0 : Fin (i + 1)) < j),
          (balancedDims i M j : ℝ)) * (balancedDims i M 0 : ℝ) =
        (∏ j : Fin (i + 1), (balancedDims i M j : ℝ)) := by
      exact_mod_cast hprod_gt0
    calc (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => (0 : Fin (i + 1)) < j),
            (balancedDims i M j : ℝ)) * (computeWinnerTime (balancedDims i M 0) d : ℝ)
        ≤ (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => (0 : Fin (i + 1)) < j),
            (balancedDims i M j : ℝ)) * (3 * (balancedDims i M 0 : ℝ) ^ 2 * d) :=
          mul_le_mul_of_nonneg_left hcw (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = 3 * ((∏ j : Fin (i + 1), (balancedDims i M j : ℝ)) * (balancedDims i M 0 : ℝ)) * d := by
          rw [← hprod_gt0_R]; ring
      _ ≤ 3 * ((2 * (M : ℝ)) * ((2 : ℝ) ^ (i + 1) * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ i))) * d := by
          gcongr
      _ = 3 * ((2 : ℝ) ^ (i + 2) * (M : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i)) * d := by
          rw [Real.rpow_add hMpos, Real.rpow_one]; ring
  -- Bound each internal level k.succ: (∏_{j > k.succ} dims j) * (dims k.succ)^2 ≤ M
  have hinternal : ∀ k : Fin i,
      (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
        (balancedDims i M j : ℝ)) * (computeWinnerTime (balancedDims i M k.succ) d : ℝ) ≤
      3 * (M : ℝ) * d := by
    intro k
    have hcw := lem_timeCW (m := balancedDims i M k.succ) hd
    set t : ℕ := i - k.val
    have ht_pos : 1 ≤ t := by omega
    have ht_le : t ≤ i := by omega
    -- Product of dims j for j > k.succ equals ∏_{r=1}^{t-1} balancedUpperDim M r
    have hprod_tail :
        (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
          (balancedDims i M j : ℝ)) ≤ (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (t - 1)) := by
      have hbij : (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
          (balancedDims i M j : ℝ)) =
          ∏ r ∈ Finset.Icc 1 (t - 1), (balancedUpperDim M r : ℝ) := by
        refine Finset.prod_bij (fun (j : Fin (i + 1)) _ => i + 1 - j.val)
          (fun j hj => by
            simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_succ] at hj
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun j₁ hj₁ j₂ hj₂ h => by
            simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_succ] at hj₁ hj₂
            exact Fin.ext (by omega))
          (fun r hr => by
            simp only [mem_Icc] at hr
            refine ⟨⟨i + 1 - r, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_succ]
            omega)
          (fun j hj => by
            simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_succ] at hj
            unfold balancedDims
            have hne : j.val ≠ 0 := by omega
            simp [hne])
      rw [hbij]
      exact (prod_balancedUpperDim_bounds (t - 1) hM).2
    have hdim_k : (balancedDims i M k.succ : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ t) := by
      unfold balancedDims
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, show i + 1 - (k.val + 1) = t by omega]
      unfold balancedUpperDim
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hM1 (by positivity)) (Nat.floor_le (by positivity))
    have hsq_le : (balancedDims i M k.succ : ℝ) ^ 2 ≤ (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ (t - 1)) := by
      calc (balancedDims i M k.succ : ℝ) ^ 2
          ≤ ((M : ℝ) ^ ((2 : ℝ)⁻¹ ^ t)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hdim_k 2
        _ = (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ t * 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
        _ = (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ (t - 1)) := by
            congr 1
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
            ring
    have hprod_sq : (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
        (balancedDims i M j : ℝ)) * (balancedDims i M k.succ : ℝ) ^ 2 ≤ (M : ℝ) := by
      calc (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
              (balancedDims i M j : ℝ)) * (balancedDims i M k.succ : ℝ) ^ 2
          ≤ (M : ℝ) ^ (1 - (2 : ℝ)⁻¹ ^ (t - 1)) * (M : ℝ) ^ ((2 : ℝ)⁻¹ ^ (t - 1)) :=
            mul_le_mul hprod_tail hsq_le (sq_nonneg _) (by positivity)
        _ = (M : ℝ) ^ ((1 - (2 : ℝ)⁻¹ ^ (t - 1)) + (2 : ℝ)⁻¹ ^ (t - 1)) :=
            (Real.rpow_add hMpos _ _).symm
        _ = (M : ℝ) := by rw [sub_add_cancel, Real.rpow_one]
    calc (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
            (balancedDims i M j : ℝ)) * (computeWinnerTime (balancedDims i M k.succ) d : ℝ)
        ≤ (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
            (balancedDims i M j : ℝ)) * (3 * (balancedDims i M k.succ : ℝ) ^ 2 * d) :=
          mul_le_mul_of_nonneg_left hcw (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = 3 * ((∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
            (balancedDims i M j : ℝ)) * (balancedDims i M k.succ : ℝ) ^ 2) * d := by ring
      _ ≤ 3 * (M : ℝ) * d := by gcongr
  have hsum_int : ∑ k : Fin i,
      (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
        (balancedDims i M j : ℝ)) * (computeWinnerTime (balancedDims i M k.succ) d : ℝ) ≤
      3 * ((i : ℝ) * M) * d := by
    calc ∑ k : Fin i,
          (∏ j ∈ Finset.univ.filter (fun j : Fin (i + 1) => k.succ < j),
            (balancedDims i M j : ℝ)) * (computeWinnerTime (balancedDims i M k.succ) d : ℝ)
        ≤ ∑ _k : Fin i, (3 * (M : ℝ) * d) := Finset.sum_le_sum fun k _ => hinternal k
      _ = 3 * ((i : ℝ) * M) * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

end BalancedTreeBounds

section ChernoffAndAlg1

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact probability that `m` i.i.d. uniform `s`-tuples from `Fin N` all avoid a fixed index `i0`
is `((N - 1) / N)^(m * s)`. Kept polymorphic in `(N, s, m)` to avoid evaluating large finite
cardinalities in the kernel. -/
private theorem prob_avoid_single_point (N s m : ℕ) [NeZero N] (i0 : Fin N) :
    ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin N)) m).toOuterMeasure
        {ω | ∀ j : Fin m, ∀ t : Fin s, ω j t ≠ i0}).toReal =
      (((N - 1 : ℕ) : ℝ) / N) ^ (m * s) := by
  classical
  rw [Cslib.Probability.PMF.iid_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hunif : ∀ ω : Fin m → Fin s → Fin N,
      (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin s → Fin N) ω).toReal =
        ((N : ℝ) ^ (m * s))⁻¹ := by
    intro ω
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm s m, Nat.cast_pow]
  simp_rw [hunif, ← Finset.mul_sum, Set.mem_ofPred_eq]
  rw [Finset.sum_boole]
  let Tgood : Finset (Fin s → Fin N) :=
    Fintype.piFinset fun _ : Fin s => Finset.univ.erase i0
  have hfilt : (Finset.univ.filter fun ω : Fin m → Fin s → Fin N =>
      ∀ j : Fin m, ∀ t : Fin s, ω j t ≠ i0) =
      Fintype.piFinset fun _ : Fin m => Tgood := by
    ext ω
    simp [Tgood, Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset]
  have hTgood : Tgood.card = (N - 1) ^ s := by
    simp [Tgood, Fintype.card_piFinset, Finset.card_erase_of_mem (mem_univ i0)]
  simp_rw [hTgood, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm s m]
  rw [Nat.cast_pow, div_pow, div_eq_inv_mul]

/-- Abstract counterexample upper bound for a single-spike point set in `ℝ^1` (`N` points:
one at `e₀`, `N - 1` at `0`), parameterized by opaque `(N, a, m)` so the kernel never reduces
large powers or finite types. -/
private theorem lem_chernoff_counterexample_abstract (N a m : ℕ) (hN : 0 < N) (ha : 0 < a)
    (hbad : ((5 : ℝ)⁻¹ ^ (1 + 1)) * √(1 * (1 - (N : ℝ)⁻¹) / N) < (1 : ℝ) / a - (N : ℝ)⁻¹)
    (hstrict_m : ((m - 1 : ℕ) : ℝ) < (1 - (3 / 10 : ℝ) ^ (1 + 1)) * m) :
    have : NeZero N := ⟨hN.ne'⟩
    let i0 : Fin N := ⟨0, hN⟩
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let A : Fin N → EuclideanSpace ℝ (Fin 1) := fun k => if k = i0 then e₀ else 0
    ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (Fin a → Fin N)) m).toOuterMeasure
        {ω | (1 - (3 / 10 : ℝ) ^ (1 + 1)) * m ≤
          gammaGoodCount A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (fun j => empiricalMean A (ω j))}).toReal ≤
      Real.exp (-(((m * a : ℕ) : ℝ) / N)) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, EuclideanSpace.single]
  let i0 : Fin N := ⟨0, hN⟩
  let A : Fin N → EuclideanSpace ℝ (Fin 1) := fun k => if k = i0 then e₀ else 0
  have hsumA : ∑ k : Fin N, A k = e₀ := by
    unfold A; simp [Finset.sum_ite_eq']
  have hmean : pointMean A = ((N : ℝ)⁻¹) • e₀ := by
    rw [pointMean_eq_inv_card_smul_sum, hsumA, Fintype.card_fin]
  have hopt : optCost A = 1 - (N : ℝ)⁻¹ := by
    have hsq0 : sqCost A 0 = 1 := by
      rw [sqCost_eq_sum_norm_sq]
      unfold A
      rw [Finset.sum_eq_single i0]
      · simp [he₀_norm]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (mem_univ i0) h
    have hmv := mean_variance_decomposition A 0
    rw [hsq0, Fintype.card_fin, sub_zero, hmean, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))] at hmv
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsimp : (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by field_simp
    linarith
  have hnot_good_of_hit : ∀ (S : Fin a → Fin N),
      (∃ t : Fin a, S t = i0) →
      ¬ IsGammaGood A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (empiricalMean A S) := by
    intro S ⟨t0, ht0⟩
    rw [isGammaGood_iff_norm_sub_le]
    push Not
    let K : ℕ := (Finset.univ.filter fun t : Fin a => S t = i0).card
    have hK_pos : 1 ≤ K :=
      Finset.one_le_card.mpr ⟨t0, mem_filter.mpr ⟨mem_univ _, ht0⟩⟩
    have hemp : empiricalMean A S = ((K : ℝ) / a) • e₀ := by
      rw [empiricalMean_eq_inv_smul_sum]
      unfold A
      have hsum : ∑ t : Fin a, (if S t = i0 then e₀ else 0) = (K : ℝ) • e₀ := by
        rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hsum, smul_smul, div_eq_inv_mul]
    have hdiff : empiricalMean A S - pointMean A = ((K : ℝ) / a - (N : ℝ)⁻¹) • e₀ := by
      rw [hemp, hmean, sub_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, Fintype.card_fin, hopt]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have h1a_le : (1 : ℝ) / a ≤ (K : ℝ) / a := div_le_div_of_nonneg_right hK1 ha_pos.le
    have hpos_diff : 0 ≤ (1 : ℝ) / a - (N : ℝ)⁻¹ := by
      have : 0 ≤ ((5 : ℝ)⁻¹ ^ (1 + 1)) * √(1 * (1 - (N : ℝ)⁻¹) / N) := by positivity
      linarith
    have hge : (1 : ℝ) / a - (N : ℝ)⁻¹ ≤ |(K : ℝ) / a - (N : ℝ)⁻¹| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact lt_of_lt_of_le hbad hge
  have hsub : {ω : Fin m → Fin a → Fin N |
      (1 - (3 / 10 : ℝ) ^ (1 + 1)) * m ≤
        gammaGoodCount A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (fun j => empiricalMean A (ω j))} ⊆
      {ω : Fin m → Fin a → Fin N | ∀ j : Fin m, ∀ t : Fin a, ω j t ≠ i0} := by
    intro ω hω j t hhit
    simp only [Set.mem_ofPred_eq, gammaGoodCount] at hω
    have hbad_j : ¬ IsGammaGood A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (empiricalMean A (ω j)) :=
      hnot_good_of_hit (ω j) ⟨t, hhit⟩
    have hle : (Finset.univ.filter fun j' : Fin m =>
        IsGammaGood A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (empiricalMean A (ω j'))).card ≤ m - 1 := by
      have hsub_erase : (Finset.univ.filter fun j' : Fin m =>
          IsGammaGood A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (empiricalMean A (ω j'))) ⊆
          Finset.univ.erase j := by
        intro j' hj'
        refine Finset.mem_erase.mpr ⟨?_, mem_univ _⟩
        intro heq
        rw [heq] at hj'
        exact hbad_j (mem_filter.mp hj').2
      have h1 := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hleR : ((Finset.univ.filter fun j' : Fin m =>
        IsGammaGood A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (empiricalMean A (ω j'))).card : ℝ) ≤
        ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith
  have hmono :
      ((Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFintype (Fin a → Fin N)) m).toOuterMeasure
          {ω | (1 - (3 / 10 : ℝ) ^ (1 + 1)) * m ≤
            gammaGoodCount A 1 ((5 : ℝ)⁻¹ ^ (1 + 1)) (fun j => empiricalMean A (ω j))}).toReal ≤
        (((N - 1 : ℕ) : ℝ) / N) ^ (m * a) := by
    rw [← prob_avoid_single_point N a m i0]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)
  have h1 : ((N - 1 : ℕ) : ℝ) / N ≤ Real.exp (-(1 / (N : ℝ))) := by
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hfrac : ((N - 1 : ℕ) : ℝ) / N = 1 - 1 / (N : ℝ) := by rw [hN1]; field_simp
    rw [hfrac]
    linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
  have hpow : (((N - 1 : ℕ) : ℝ) / N) ^ (m * a) ≤ Real.exp (-(((m * a : ℕ) : ℝ) / N)) := by
    calc (((N - 1 : ℕ) : ℝ) / N) ^ (m * a)
        ≤ (Real.exp (-(1 / (N : ℝ)))) ^ (m * a) :=
          pow_le_pow_left₀ (by positivity) h1 (m * a)
      _ = Real.exp (((m * a : ℕ) : ℝ) * (-(1 / (N : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(((m * a : ℕ) : ℝ) / N)) := by congr 1; ring
  exact hmono.trans hpow

/-- **Counterexample to literal `\label{lem:chernoff}` (`main.tex:699-702`)**:
At recursion depth `i = 1`, `a = 13889 ≥ 2 · 25^2 · (10/3)^2`, `b = 3`, `ε = 1`,
`δ = exp (-10 / 3) ∈ (0, 1)`, and `m = 10 = b · log δ⁻¹`, there exists a finite point set `A`
in `ℝ^1` (`N = 350000` points: one point at `1` and `349999` points at `0`) for which the
probability that at least `(1 - (3/10)^2)` of the `m` empirical means are `5^(-2)`-good is
strictly less than `1 - δ`. This arises because the Chernoff exponent in `main.tex:710` omits
the factor `25^(i+1) / a = (1/2) (3/10)^(i+1)`. -/
theorem lem_chernoff_counterexample :
    let i : ℕ := 1
    let a : ℕ := 13889
    let b : ℕ := 3
    let ε : ℝ := 1
    let δ : ℝ := Real.exp (-(10 / 3 : ℝ))
    let m : ℕ := 10
    (2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) ≤ a) ∧
    (0 < δ ∧ δ < 1) ∧
    ((m : ℝ) = b * Real.log δ⁻¹) ∧
    ∃ (N : ℕ) (_ : NeZero N) (A : Fin N → EuclideanSpace ℝ (Fin 1)),
      ((Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFintype (Fin a → Fin N)) m).toOuterMeasure
          {ω | (1 - (3 / 10 : ℝ) ^ (i + 1)) * m ≤
            gammaGoodCount A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (fun j => empiricalMean A (ω j))}).toReal <
        1 - δ := by
  dsimp only
  have ha_ge : 2 * (25 : ℝ) ^ (1 + 1) * (10 / 3 : ℝ) ^ (1 + 1) ≤ (13889 : ℕ) := by norm_num
  have hδ_pos : 0 < Real.exp (-(10 / 3 : ℝ)) := Real.exp_pos _
  have hδ_lt1 : Real.exp (-(10 / 3 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hm_eq : ((10 : ℕ) : ℝ) = (3 : ℕ) * Real.log (Real.exp (-(10 / 3 : ℝ)))⁻¹ := by
    rw [← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num
  refine ⟨ha_ge, ⟨hδ_pos, hδ_lt1⟩, hm_eq, ?_⟩
  have hN_pos : 0 < 350000 := by norm_num
  have ha_pos : 0 < 13889 := by norm_num
  have hbad : ((5 : ℝ)⁻¹ ^ (1 + 1)) * √(1 * (1 - ((350000 : ℕ) : ℝ)⁻¹) / (350000 : ℕ)) <
      (1 : ℝ) / (13889 : ℕ) - ((350000 : ℕ) : ℝ)⁻¹ := by
    have hsq : (((5 : ℝ)⁻¹ ^ (1 + 1)) * √(1 * (1 - ((350000 : ℕ) : ℝ)⁻¹) / (350000 : ℕ))) ^ 2 <
        ((1 : ℝ) / (13889 : ℕ) - ((350000 : ℕ) : ℝ)⁻¹) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hstrict_m : ((10 - 1 : ℕ) : ℝ) < (1 - (3 / 10 : ℝ) ^ (1 + 1)) * (10 : ℕ) := by norm_num
  have hmain := lem_chernoff_counterexample_abstract 350000 13889 10 hN_pos ha_pos hbad hstrict_m
  refine ⟨350000, ⟨hN_pos.ne'⟩,
    fun k : Fin 350000 => if k = ⟨0, hN_pos⟩ then EuclideanSpace.single 0 (1 : ℝ) else 0, ?_⟩
  have hexp_le : Real.exp (-(((10 * 13889 : ℕ) : ℝ) / (350000 : ℕ))) ≤ Real.exp (-(1 / 3 : ℝ)) :=
    Real.exp_le_exp.mpr (by push_cast; norm_num)
  have hexp_third : Real.exp (-(1 / 3 : ℝ)) ≤ 13 / 18 := by
    have := Real.exp_neg_le_one_sub_add_sq_div_two (x := (1 / 3 : ℝ)) (by norm_num)
    norm_num at this ⊢
    linarith
  have hexp_delta : Real.exp (-(10 / 3 : ℝ)) ≤ 1 / 8 := by
    have h2 : (8 : ℝ) ≤ Real.exp (10 / 3 : ℝ) := by
      have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 3 := Real.two_pow_le_exp 3
      have h4 : Real.exp 3 ≤ Real.exp (10 / 3 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      norm_num at h3 ⊢
      linarith
    rw [Real.exp_neg]
    calc (Real.exp (10 / 3 : ℝ))⁻¹ ≤ (8 : ℝ)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h2
      _ = 1 / 8 := by norm_num
  have hgap : (13 / 18 : ℝ) < 1 - Real.exp (-(10 / 3 : ℝ)) := by linarith
  exact lt_of_le_of_lt (hmain.trans (hexp_le.trans hexp_third)) hgap

/-- **Lemma `lem:chernoff` (sharp repair 1, `main.tex:699-713`)**:
retaining the `25^(i+1) / a = (1/2) (3/10)^(i+1)` factor in the Chernoff exponent of `main.tex:710`,
for `a ≥ 2 · 25^(i+1) · (10/3)^(i+1)` and `b ≥ 6 · (10/3)^(i+1)` (with `s ≥ a / ε`,
`m ≥ b · log δ⁻¹`), at least `(1 - (3/10)^(i+1)) * m` of the `m` empirical means are
`5^(-(i+1))`-good with probability at least `1 - δ`. -/
theorem lem_chernoff_repaired [Nonempty ι] (A : ι → E) (i : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    {m s : ℕ}
    (hs : 2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) / ε ≤ s)
    (hm : 6 * (10 / 3 : ℝ) ^ (i + 1) * Real.log δ⁻¹ ≤ m) :
    1 - δ ≤ ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)) m).toOuterMeasure
        {ω | (1 - (3 / 10 : ℝ) ^ (i + 1)) * m ≤
          gammaGoodCount A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (fun j => empiricalMean A (ω j))}).toReal := by
  classical
  have hs_pos : 0 < s := by
    have h1 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast h1
  set p := Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)
  let badScore : Fin m → (Fin s → ι) → ℝ :=
    fun _ S => if ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A S) then 1 else 0
  have hscore_icc : ∀ (j : Fin m) (S : Fin s → ι),
      S ∈ p.support → badScore j S ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ S _; dsimp only [badScore]; split_ifs <;> norm_num
  have hbad_one : ∀ j : Fin m,
      ∑ S : Fin s → ι, (p S).toReal * badScore j S ≤ (1 / 2 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) := by
    intro j
    have hsum_eq : ∑ S : Fin s → ι, (p S).toReal * badScore j S =
        (p.toOuterMeasure
          {S | ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A S)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [badScore]
    rw [hsum_eq]
    have hmk := prob_not_isGammaGood_le A hs_pos hε (by positivity : (0 : ℝ) < (5 : ℝ)⁻¹ ^ (i + 1))
    refine hmk.trans ?_
    have hpow25 : ((5 : ℝ)⁻¹ ^ (i + 1)) ^ 2 = ((25 : ℝ) ^ (i + 1))⁻¹ := by
      rw [inv_pow, inv_pow, ← pow_mul, mul_comm (i + 1) 2, pow_mul]
      norm_num
    rw [hpow25]
    have hse : 2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) ≤ (s : ℝ) * ε :=
      (div_le_iff₀ hε).mp hs
    have hinv310 : (3 / 10 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hden : (0 : ℝ) < (s : ℝ) * ε * ((25 : ℝ) ^ (i + 1))⁻¹ := by positivity
    rw [div_le_iff₀ hden]
    have hcalc : (1 / 2 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) *
        ((2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1)) * ((25 : ℝ) ^ (i + 1))⁻¹) = 1 := by
      have h25ne : (25 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      calc (1 / 2 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) *
            ((2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1)) * ((25 : ℝ) ^ (i + 1))⁻¹)
          = ((3 / 10 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1)) *
              ((25 : ℝ) ^ (i + 1) * ((25 : ℝ) ^ (i + 1))⁻¹) := by ring
        _ = 1 * 1 := by rw [hinv310, mul_inv_cancel₀ h25ne]
        _ = 1 := mul_one 1
    have hle2 : (2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1)) * ((25 : ℝ) ^ (i + 1))⁻¹ ≤
        (s : ℝ) * ε * ((25 : ℝ) ^ (i + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hse (by positivity)
    have hle3 := mul_le_mul_of_nonneg_left hle2
      (show (0 : ℝ) ≤ (1 / 2 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) by positivity)
    linarith
  set μ_bad : ℝ := (1 / 2 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) * m
  have hmean : ∑ j : Fin m, ∑ S : Fin s → ι, (p S).toReal * badScore j S ≤ μ_bad := by
    calc ∑ j : Fin m, ∑ S : Fin s → ι, (p S).toReal * badScore j S
        ≤ ∑ _j : Fin m, ((1 / 2 : ℝ) * (3 / 10 : ℝ) ^ (i + 1)) :=
          Finset.sum_le_sum fun j _ => hbad_one j
      _ = μ_bad := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hchern := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one (p := fun _ : Fin m => p)
    badScore hscore_icc hmean (δ := 1) (by norm_num) (by norm_num)
  rw [← Cslib.Probability.PMF.iid_eq_pi] at hchern
  have htwo : (1 + (1 : ℝ)) * μ_bad = (3 / 10 : ℝ) ^ (i + 1) * m := by dsimp only [μ_bad]; ring
  rw [htwo] at hchern
  set goodEvent : Set (Fin m → Fin s → ι) :=
    {ω | (1 - (3 / 10 : ℝ) ^ (i + 1)) * m ≤
      gammaGoodCount A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (fun j => empiricalMean A (ω j))}
  have hfail_sub : goodEventᶜ ⊆
      {ω : Fin m → Fin s → ι | (3 / 10 : ℝ) ^ (i + 1) * m ≤ ∑ j : Fin m, badScore j (ω j)} := by
    intro ω hω
    simp only [goodEvent, gammaGoodCount, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_ofPred_eq]
    have hsum_card : ∑ j : Fin m, badScore j (ω j) =
        ((Finset.univ.filter fun j : Fin m =>
          ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j))).card : ℝ) := by
      dsimp only [badScore]
      rw [Finset.sum_boole]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j => IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j)))
    rw [Finset.card_univ, Fintype.card_fin] at htot
    have htotR :
        ((Finset.univ.filter fun j : Fin m =>
          IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j))).card : ℝ) +
        ((Finset.univ.filter fun j : Fin m =>
          ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j))).card : ℝ) =
        (m : ℝ) := by exact_mod_cast htot
    rw [hsum_card]
    linarith
  have hexp_le : Real.exp (-((1 : ℝ) ^ 2 * μ_bad / 3)) ≤ δ := by
    have hlog_eq : δ = Real.exp (-Real.log δ⁻¹) := by
      rw [Real.log_inv, neg_neg, Real.exp_log hδ0]
    rw [hlog_eq]
    apply Real.exp_le_exp.mpr
    dsimp only [μ_bad]
    have hinv310 : (3 / 10 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hm
      (show (0 : ℝ) ≤ (1 / 6 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) by positivity)
    have hlhs : (1 / 6 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) *
        (6 * (10 / 3 : ℝ) ^ (i + 1) * Real.log δ⁻¹) = Real.log δ⁻¹ := by
      calc (1 / 6 : ℝ) * (3 / 10 : ℝ) ^ (i + 1) *
            (6 * (10 / 3 : ℝ) ^ (i + 1) * Real.log δ⁻¹)
          = ((3 / 10 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1)) * Real.log δ⁻¹ := by ring
        _ = Real.log δ⁻¹ := by rw [hinv310, one_mul]
    linarith
  have hfail_le : ((Cslib.Probability.PMF.iid p m).toOuterMeasure goodEventᶜ).toReal ≤ δ := by
    calc ((Cslib.Probability.PMF.iid p m).toOuterMeasure goodEventᶜ).toReal
        ≤ ((Cslib.Probability.PMF.iid p m).toOuterMeasure
            {ω | (3 / 10 : ℝ) ^ (i + 1) * m ≤ ∑ j : Fin m, badScore j (ω j)}).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.OuterMeasure.mono _ hfail_sub)
      _ ≤ Real.exp (-((1 : ℝ) ^ 2 * μ_bad / 3)) := hchern
      _ ≤ δ := hexp_le
  have htot := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (Cslib.Probability.PMF.iid p m)
    goodEvent
  linarith

/-- **Lemma `lem:chernoff` (sharp repair 2, keeping `b = 3`)**:
if `b = 3` is kept fixed independently of `i`, then increasing `a` to
`25^(i+1) · (10/3)^(i+1) · exp (1 + (1/3) (10/3)^(i+1))` recovers the `1 - δ` probability bound
via the sharp multiplicative Chernoff inequality (`pi_sum_ge_one_add_mul_le_exp_log`). -/
theorem lem_chernoff_repaired_fixed_b [Nonempty ι] (A : ι → E) (i : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    {m s : ℕ}
    (hs : (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) *
      Real.exp (1 + (1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1)) / ε ≤ s)
    (hm : 3 * Real.log δ⁻¹ ≤ m) :
    1 - δ ≤ ((Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)) m).toOuterMeasure
        {ω | (1 - (3 / 10 : ℝ) ^ (i + 1)) * m ≤
          gammaGoodCount A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (fun j => empiricalMean A (ω j))}).toReal := by
  classical
  have hs_pos : 0 < s := by
    have h1 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast h1
  set E_i : ℝ := Real.exp (1 + (1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1))
  have hE_gt1 : 1 < E_i := Real.one_lt_exp_iff.mpr (by positivity)
  set p := Cslib.Probability.PMF.uniformOfFintype (Fin s → ι)
  let badScore : Fin m → (Fin s → ι) → ℝ :=
    fun _ S => if ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A S) then 1 else 0
  have hscore_icc : ∀ (j : Fin m) (S : Fin s → ι),
      S ∈ p.support → badScore j S ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ S _; dsimp only [badScore]; split_ifs <;> norm_num
  have hinv310 : (3 / 10 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hbad_one : ∀ j : Fin m,
      ∑ S : Fin s → ι, (p S).toReal * badScore j S ≤ (3 / 10 : ℝ) ^ (i + 1) / E_i := by
    intro j
    have hsum_eq : ∑ S : Fin s → ι, (p S).toReal * badScore j S =
        (p.toOuterMeasure
          {S | ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A S)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [badScore]
    rw [hsum_eq]
    have hmk := prob_not_isGammaGood_le A hs_pos hε (by positivity : (0 : ℝ) < (5 : ℝ)⁻¹ ^ (i + 1))
    refine hmk.trans ?_
    have hpow25 : ((5 : ℝ)⁻¹ ^ (i + 1)) ^ 2 = ((25 : ℝ) ^ (i + 1))⁻¹ := by
      rw [inv_pow, inv_pow, ← pow_mul, mul_comm (i + 1) 2, pow_mul]
      norm_num
    rw [hpow25]
    have hse : (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) * E_i ≤ (s : ℝ) * ε :=
      (div_le_iff₀ hε).mp hs
    have hden : (0 : ℝ) < (s : ℝ) * ε * ((25 : ℝ) ^ (i + 1))⁻¹ := by positivity
    rw [div_le_iff₀ hden]
    have hcalc : (3 / 10 : ℝ) ^ (i + 1) / E_i *
        ((25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) * E_i * ((25 : ℝ) ^ (i + 1))⁻¹) = 1 := by
      have h25ne : (25 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      have hEne : E_i ≠ 0 := by positivity
      calc (3 / 10 : ℝ) ^ (i + 1) / E_i *
            ((25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) * E_i * ((25 : ℝ) ^ (i + 1))⁻¹)
          = ((3 / 10 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1)) *
              ((25 : ℝ) ^ (i + 1) * ((25 : ℝ) ^ (i + 1))⁻¹) * (E_i / E_i) := by ring
        _ = 1 * 1 * 1 := by rw [hinv310, mul_inv_cancel₀ h25ne, div_self hEne]
        _ = 1 := by norm_num
    have hle2 : ((25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) * E_i) * ((25 : ℝ) ^ (i + 1))⁻¹ ≤
        (s : ℝ) * ε * ((25 : ℝ) ^ (i + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hse (by positivity)
    have hle3 := mul_le_mul_of_nonneg_left hle2
      (show (0 : ℝ) ≤ (3 / 10 : ℝ) ^ (i + 1) / E_i by positivity)
    linarith
  set μ_bad : ℝ := ((3 / 10 : ℝ) ^ (i + 1) / E_i) * m
  have hmean : ∑ j : Fin m, ∑ S : Fin s → ι, (p S).toReal * badScore j S ≤ μ_bad := by
    calc ∑ j : Fin m, ∑ S : Fin s → ι, (p S).toReal * badScore j S
        ≤ ∑ _j : Fin m, ((3 / 10 : ℝ) ^ (i + 1) / E_i) := Finset.sum_le_sum fun j _ => hbad_one j
      _ = μ_bad := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hchern := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log (p := fun _ : Fin m => p)
    badScore hscore_icc hmean (δ := E_i - 1) (by linarith)
  rw [← Cslib.Probability.PMF.iid_eq_pi] at hchern
  have h1add : 1 + (E_i - 1) = E_i := by ring
  have hthresh : (1 + (E_i - 1)) * μ_bad = (3 / 10 : ℝ) ^ (i + 1) * m := by
    rw [h1add]; dsimp only [μ_bad]; field_simp
  rw [hthresh] at hchern
  set goodEvent : Set (Fin m → Fin s → ι) :=
    {ω | (1 - (3 / 10 : ℝ) ^ (i + 1)) * m ≤
      gammaGoodCount A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (fun j => empiricalMean A (ω j))}
  have hfail_sub : goodEventᶜ ⊆
      {ω : Fin m → Fin s → ι | (3 / 10 : ℝ) ^ (i + 1) * m ≤ ∑ j : Fin m, badScore j (ω j)} := by
    intro ω hω
    simp only [goodEvent, gammaGoodCount, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_ofPred_eq]
    have hsum_card : ∑ j : Fin m, badScore j (ω j) =
        ((Finset.univ.filter fun j : Fin m =>
          ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j))).card : ℝ) := by
      dsimp only [badScore]; rw [Finset.sum_boole]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j => IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j)))
    rw [Finset.card_univ, Fintype.card_fin] at htot
    have htotR :
        ((Finset.univ.filter fun j : Fin m =>
          IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j))).card : ℝ) +
        ((Finset.univ.filter fun j : Fin m =>
          ¬ IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (empiricalMean A (ω j))).card : ℝ) =
        (m : ℝ) := by exact_mod_cast htot
    rw [hsum_card]; linarith
  have hexp_le :
      Real.exp (μ_bad * (E_i - 1 - (1 + (E_i - 1)) * Real.log (1 + (E_i - 1)))) ≤ δ := by
    rw [h1add]
    have hlogE : Real.log E_i = 1 + (1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1) := Real.log_exp _
    rw [hlogE]
    have hlog_eq : δ = Real.exp (-Real.log δ⁻¹) := by
      rw [Real.log_inv, neg_neg, Real.exp_log hδ0]
    rw [hlog_eq]
    apply Real.exp_le_exp.mpr
    dsimp only [μ_bad]
    have hEne : E_i ≠ 0 := by positivity
    have hsimp : ((3 / 10 : ℝ) ^ (i + 1) / E_i * m) *
        (E_i - 1 - E_i * (1 + (1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1))) =
        -(1 / 3 : ℝ) * m - ((3 / 10 : ℝ) ^ (i + 1) / E_i) * m := by
      have h1 : ((3 / 10 : ℝ) ^ (i + 1) / E_i * m) *
          (E_i * (-(1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1))) = -(1 / 3 : ℝ) * m := by
        calc ((3 / 10 : ℝ) ^ (i + 1) / E_i * m) *
              (E_i * (-(1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1)))
            = -(1 / 3 : ℝ) * ((3 / 10 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1)) *
                (E_i / E_i) * m := by ring
          _ = -(1 / 3 : ℝ) * 1 * 1 * m := by rw [hinv310, div_self hEne]
          _ = -(1 / 3 : ℝ) * m := by ring
      have h2 : E_i - 1 - E_i * (1 + (1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1)) =
          E_i * (-(1 / 3 : ℝ) * (10 / 3 : ℝ) ^ (i + 1)) - 1 := by ring
      rw [h2, mul_sub, mul_one, h1]
    rw [hsimp]
    have hnn : 0 ≤ ((3 / 10 : ℝ) ^ (i + 1) / E_i) * m := by positivity
    linarith
  have hfail_le : ((Cslib.Probability.PMF.iid p m).toOuterMeasure goodEventᶜ).toReal ≤ δ := by
    calc ((Cslib.Probability.PMF.iid p m).toOuterMeasure goodEventᶜ).toReal
        ≤ ((Cslib.Probability.PMF.iid p m).toOuterMeasure
            {ω | (3 / 10 : ℝ) ^ (i + 1) * m ≤ ∑ j : Fin m, badScore j (ω j)}).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.OuterMeasure.mono _ hfail_sub)
      _ ≤ Real.exp (μ_bad * (E_i - 1 - (1 + (E_i - 1)) * Real.log (1 + (E_i - 1)))) := hchern
      _ ≤ δ := hexp_le
  have htot := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (Cslib.Probability.PMF.iid p m)
    goodEvent
  linarith

/-- Reindexing `minSumSelect` as an aggregation routine `(Fin (∏ k, dims k) → E) → E` for
Algorithm 1 (`meanEstimatePMF`). -/
@[expose] noncomputable def minSumSelectAgg (i : ℕ) (dims : Fin (i + 1) → ℕ)
    (hpos : ∀ k, 0 < dims k) (P : Fin (∏ k, dims k) → E) : E :=
  let e : ((k : Fin (i + 1)) → Fin (dims k)) ≃ Fin (∏ k, dims k) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin]))
  minSumSelect i dims hpos (fun x => P (e x))

/-- **Theorem `thm:alg1` (repaired accuracy, sample complexity, and running time)**
(`main.tex:617-624,716-729`):
For any depth `i : ℕ`, `ε > 0`, `δ ∈ (0, 1)`, using the repaired Chernoff parameters
`s = ⌈2 · 25^(i+1) · (10/3)^(i+1) / ε⌉` and `M = ⌈6 · (10/3)^(i+1) · log δ⁻¹⌉` with balanced
cluster tree `dims = balancedDims i M`, Algorithm 1 run with `MinSumSelect` outputs a
`(1 + ε)`-approximate Euclidean mean with probability at least `1 - δ`. -/
theorem thm_alg1_repaired_accuracy [Nonempty ι] (A : ι → E) (i : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let s := ⌈2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) / ε⌉₊
    let M := ⌈6 * (10 / 3 : ℝ) ^ (i + 1) * Real.log δ⁻¹⌉₊
    let dims := balancedDims i M
    let hM : 1 ≤ M := Nat.ceil_pos.mpr (by
      have hlog : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv₀ hδ0 |>.mpr hδ1)
      positivity)
    1 - δ ≤ ((meanEstimatePMF A (∏ k, dims k) s
      (minSumSelectAgg i dims (balancedDims_pos i hM))).toOuterMeasure
        {c | IsApproxMean A ε c}).toReal := by
  classical
  extract_lets s M dims hM
  have hm_ge : 6 * (10 / 3 : ℝ) ^ (i + 1) * Real.log δ⁻¹ ≤ (∏ k, dims k : ℕ) := by
    have h1 : 6 * (10 / 3 : ℝ) ^ (i + 1) * Real.log δ⁻¹ ≤ (M : ℝ) := Nat.le_ceil _
    have h2 : (M : ℝ) ≤ (∏ k, dims k : ℕ) := by exact_mod_cast (prod_balancedDims_bounds i hM).1
    exact h1.trans h2
  have hs_ge : 2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) / ε ≤ s := Nat.le_ceil _
  refine (lem_chernoff_repaired A i hε hδ0 hs_ge hm_ge).trans ?_
  refine meanEstimatePMF_prob_ge A (∏ k, dims k) s
    (minSumSelectAgg i dims (balancedDims_pos i hM))
    {P | (1 - (3 / 10 : ℝ) ^ (i + 1)) * (∏ k, dims k : ℕ) ≤
      gammaGoodCount A ε ((5 : ℝ)⁻¹ ^ (i + 1)) P}
    {c | IsApproxMean A ε c} ?_
  intro P hgood
  simp only [Set.mem_ofPred_eq] at hgood ⊢
  rw [← isGammaGood_one_iff A hε.le]
  have hpow_cancel : (5 : ℝ) ^ (i + 1) * ((5 : ℝ)⁻¹ ^ (i + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  rw [← hpow_cancel]
  unfold minSumSelectAgg
  let e : ((k : Fin (i + 1)) → Fin (dims k)) ≃ Fin (∏ k, dims k) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin]))
  apply lem_induction A i dims (balancedDims_pos i hM) (by positivity)
  unfold gammaGoodCount at hgood ⊢
  have hcard_eq : (Finset.univ.filter fun x =>
      IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (P (e x))).card =
      (Finset.univ.filter fun j : Fin (∏ k, dims k) =>
        IsGammaGood A ε ((5 : ℝ)⁻¹ ^ (i + 1)) (P j)).card := by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => by simpa using hx)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)
  rw [hcard_eq]
  have hprod_cast : (∏ k : Fin (i + 1), (dims k : ℝ)) = ((∏ k : Fin (i + 1), dims k : ℕ) : ℝ) :=
    (Nat.cast_prod _ _).symm
  rw [hprod_cast]
  exact hgood

/-- **Theorem `thm:alg1` (fixed-depth asymptotic sample & time complexity, `main.tex:617-624`)**:
For any fixed recursion depth `i : ℕ`, there exists a constant `C_i > 0` (explicitly computable in
terms of `i`) such that for all `ε ∈ (0, 1]`, `δ ∈ (0, 1/e]`, and `d ≥ 1`, Algorithm 1 +
`MinSumSelect` uses at most `C_i * ε⁻¹ * log δ⁻¹` samples and runs in time at most
`C_i * (ε⁻¹ + (log δ⁻¹) ^ (2⁻¹ ^ i)) * log δ⁻¹ * d`, while outputting a `(1 + ε)`-approximate
Euclidean mean with probability at least `1 - δ` (matching Abstract item 2 with `γ = 2^(-i)`). -/
theorem thm_alg1_fixed_depth (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ Real.exp (-1) →
        ∀ {d : ℕ}, 1 ≤ d →
          let s := ⌈2 * (25 : ℝ) ^ (i + 1) * (10 / 3 : ℝ) ^ (i + 1) / ε⌉₊
          let M := ⌈6 * (10 / 3 : ℝ) ^ (i + 1) * Real.log δ⁻¹⌉₊
          let dims := balancedDims i M
          ((∏ k, dims k) * s : ℝ) ≤ C * ε⁻¹ * Real.log δ⁻¹ ∧
          (alg1TotalTime i dims s d : ℝ) ≤
            C * (ε⁻¹ + (Real.log δ⁻¹) ^ ((2 : ℝ)⁻¹ ^ i)) * Real.log δ⁻¹ * d := by
  set α : ℝ := (10 / 3 : ℝ) ^ (i + 1)
  set A_i : ℝ := 2 * (25 : ℝ) ^ (i + 1) * α
  set B_i : ℝ := 6 * α
  -- Choose C large enough to absorb all i-dependent factors cleanly
  set C : ℝ := 4 * (B_i + 1) * (A_i + 1) +
    3 * (i : ℝ) * (B_i + 1) + 3 * (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i)
  refine ⟨C, by positivity, ?_⟩
  intro ε δ hε0 hε1 hδ0 hδe d hd
  dsimp only
  set x := Real.log δ⁻¹
  have hx1 : 1 ≤ x := by
    have hinv : Real.exp 1 ≤ δ⁻¹ := by
      have : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
      rw [← this]
      exact (inv_le_inv₀ (Real.exp_pos _) hδ0).mpr hδe
    exact (Real.le_log_iff_exp_le (inv_pos.mpr hδ0)).mpr hinv
  have hinv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hM_ge1 : 1 ≤ ⌈B_i * x⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hM_le : (⌈B_i * x⌉₊ : ℝ) ≤ (B_i + 1) * x := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ B_i * x by positivity)
    linarith
  have hs_le : (⌈A_i / ε⌉₊ : ℝ) ≤ (A_i + 1) * ε⁻¹ := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ A_i / ε by positivity)
    have hdiv : A_i / ε = A_i * ε⁻¹ := div_eq_mul_inv A_i ε
    linarith
  have hprod_le : ((∏ k, balancedDims i ⌈B_i * x⌉₊ k : ℕ) : ℝ) ≤ 2 * (B_i + 1) * x := by
    have h1 : ((∏ k, balancedDims i ⌈B_i * x⌉₊ k : ℕ) : ℝ) ≤ 2 * (⌈B_i * x⌉₊ : ℝ) := by
      exact_mod_cast (prod_balancedDims_bounds i hM_ge1).2
    linarith
  have hsamp : ((∏ k, balancedDims i ⌈B_i * x⌉₊ k : ℕ) : ℝ) * (⌈A_i / ε⌉₊ : ℝ) ≤
      (4 * (B_i + 1) * (A_i + 1)) * ε⁻¹ * x := by
    calc ((∏ k, balancedDims i ⌈B_i * x⌉₊ k : ℕ) : ℝ) * (⌈A_i / ε⌉₊ : ℝ)
        ≤ (2 * (B_i + 1) * x) * ((A_i + 1) * ε⁻¹) :=
          mul_le_mul hprod_le hs_le (Nat.cast_nonneg _) (by positivity)
      _ ≤ (4 * (B_i + 1) * (A_i + 1)) * ε⁻¹ * x := by
          nlinarith [show (0 : ℝ) ≤ (B_i + 1) * (A_i + 1) * ε⁻¹ * x by positivity]
  have hx_rpow_ge1 : 1 ≤ x ^ ((2 : ℝ)⁻¹ ^ i) := Real.one_le_rpow hx1 (by positivity)
  have hM_rpow : (⌈B_i * x⌉₊ : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i) ≤
      (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x) := by
    have hxr : x ^ (1 + (2 : ℝ)⁻¹ ^ i) = x ^ ((2 : ℝ)⁻¹ ^ i) * x := by
      rw [Real.rpow_add (by linarith : 0 < x), Real.rpow_one, mul_comm x]
    calc (⌈B_i * x⌉₊ : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i)
        ≤ ((B_i + 1) * x) ^ (1 + (2 : ℝ)⁻¹ ^ i) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by positivity)
      _ = (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) * x ^ (1 + (2 : ℝ)⁻¹ ^ i) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x) := by rw [hxr]
  have hmss := minSumSelectTime_balanced_le i hM_ge1 hd
  constructor
  · have hC_ge : 4 * (B_i + 1) * (A_i + 1) ≤ C := by
      dsimp only [C]
      linarith [show (0 : ℝ) ≤ 3 * (i : ℝ) * (B_i + 1) +
        3 * (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) by positivity]
    calc ((∏ k, balancedDims i ⌈B_i * x⌉₊ k : ℕ) : ℝ) * (⌈A_i / ε⌉₊ : ℝ)
        ≤ (4 * (B_i + 1) * (A_i + 1)) * ε⁻¹ * x := hsamp
      _ ≤ C * ε⁻¹ * x := by gcongr
  · unfold alg1TotalTime
    push_cast
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hterm1 : ((∏ k, balancedDims i ⌈B_i * x⌉₊ k : ℕ) : ℝ) * (⌈A_i / ε⌉₊ : ℝ) * d ≤
        (4 * (B_i + 1) * (A_i + 1)) * ε⁻¹ * x * d := by
      gcongr
    have hterm2 : (minSumSelectTime i (balancedDims i ⌈B_i * x⌉₊) d : ℝ) ≤
        (3 * (i : ℝ) * (B_i + 1) +
          3 * (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i)) *
          x ^ ((2 : ℝ)⁻¹ ^ i) * x * d := by
      have hsub1 : (i : ℝ) * (⌈B_i * x⌉₊ : ℝ) ≤
          (i : ℝ) * (B_i + 1) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x) := by
        calc (i : ℝ) * (⌈B_i * x⌉₊ : ℝ)
            ≤ (i : ℝ) * ((B_i + 1) * x) := mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg i)
          _ = (i : ℝ) * (B_i + 1) * (1 * x) := by ring
          _ ≤ (i : ℝ) * (B_i + 1) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x) := by gcongr
      have hsub2 : (2 : ℝ) ^ (i + 2) * (⌈B_i * x⌉₊ : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i) ≤
          (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x) := by
        calc (2 : ℝ) ^ (i + 2) * (⌈B_i * x⌉₊ : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i)
            ≤ (2 : ℝ) ^ (i + 2) * ((B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x)) :=
              mul_le_mul_of_nonneg_left hM_rpow (by positivity)
          _ = (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x) := by
              ring
      calc (minSumSelectTime i (balancedDims i ⌈B_i * x⌉₊) d : ℝ)
          ≤ 3 * ((i : ℝ) * (⌈B_i * x⌉₊ : ℝ) +
              (2 : ℝ) ^ (i + 2) * (⌈B_i * x⌉₊ : ℝ) ^ (1 + (2 : ℝ)⁻¹ ^ i)) * d := hmss
        _ ≤ 3 * ((i : ℝ) * (B_i + 1) * (x ^ ((2 : ℝ)⁻¹ ^ i) * x) +
              (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) *
                (x ^ ((2 : ℝ)⁻¹ ^ i) * x)) * d := by gcongr
        _ = (3 * (i : ℝ) * (B_i + 1) +
              3 * (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i)) *
              x ^ ((2 : ℝ)⁻¹ ^ i) * x * d := by ring
    have hprod_cast : (∏ k, (balancedDims i ⌈B_i * x⌉₊ k : ℝ)) =
        ((∏ k, balancedDims i ⌈B_i * x⌉₊ k : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
    rw [hprod_cast]
    have hC1 : 4 * (B_i + 1) * (A_i + 1) ≤ C := by
      dsimp only [C]
      linarith [show (0 : ℝ) ≤ 3 * (i : ℝ) * (B_i + 1) +
        3 * (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) by positivity]
    have hC2 : 3 * (i : ℝ) * (B_i + 1) +
        3 * (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i) ≤ C := by
      dsimp only [C]
      linarith [show (0 : ℝ) ≤ 4 * (B_i + 1) * (A_i + 1) by positivity]
    have hcomb1 : (4 * (B_i + 1) * (A_i + 1)) * ε⁻¹ * x * d ≤ C * ε⁻¹ * x * d := by gcongr
    have hcomb2 : (3 * (i : ℝ) * (B_i + 1) +
        3 * (2 : ℝ) ^ (i + 2) * (B_i + 1) ^ (1 + (2 : ℝ)⁻¹ ^ i)) *
        x ^ ((2 : ℝ)⁻¹ ^ i) * x * d ≤ C * x ^ ((2 : ℝ)⁻¹ ^ i) * x * d := by gcongr
    linarith [show C * (ε⁻¹ + x ^ ((2 : ℝ)⁻¹ ^ i)) * x * d =
      C * ε⁻¹ * x * d + C * x ^ ((2 : ℝ)⁻¹ ^ i) * x * d by ring]

end ChernoffAndAlg1

end Papers.arxiv_2406_05254
