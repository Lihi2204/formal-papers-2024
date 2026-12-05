module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v1), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2410_03968.GameFormulation
import Mathlib.Algebra.Order.Rearrangement

/-!
# Polytope Inner Minimization and Rearrangement Ordering (`arXiv:2410.03968v1`)

This module establishes the concavity difference-quotient inequalities, exact inner minimization of
$\bm q^\top f(\bm p)$ over the total-variation polytope $N(\hat{\bm p})$ in both budget regimes,
and descending-order rearrangement monotonicity for *Decoding Game: On Minimax Optimality of
Heuristic Text Generation Strategies* by Sijin Chen, Omar Hagrass, and Jason M. Klusowski
(`arXiv:2410.03968v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_03968.sub_shift_antitoneOn`,
  `Papers.arxiv_2410_03968.add_shift_antitoneOn`,
  `Papers.arxiv_2410_03968.genThresholdSum_mono`,
  `Papers.arxiv_2410_03968.genSupportThreshold_spec`,
  `Papers.arxiv_2410_03968.one_lt_genThresholdSum_of_gt`: concavity monotonicity of forward and
  backward finite differences and specification of the support cutoff `genSupportThreshold`.
- `Papers.arxiv_2410_03968.pairPerturb`: pairwise coordinate shift
  $\hat{\bm p} - \delta \bm e_i + \delta \bm e_j$ on `StdSimplex ℝ (Fin d)`.
- `Papers.arxiv_2410_03968.oneStepObjWorstCase_eq_of_lt_last`,
  `Papers.arxiv_2410_03968.oneStepObjWorstCase_eq_bot_of_tail_ne_zero`,
  `Papers.arxiv_2410_03968.oneStepObjWorstCase_eq_of_tail_eq_zero`: exact inner minimization
  of $\bm q^\top f(\bm p)$ over the total-variation ball $N(\hat{\bm p})$ in both budget regimes.
- `Papers.arxiv_2410_03968.permuteSimplex`,
  `Papers.arxiv_2410_03968.oneStepObjWorstCase_le_permuteSimplex_of_antitone`,
  `Papers.arxiv_2410_03968.oneStepObjWorstCase_le_sortDesc`: rearrangement monotonicity showing
  descending-order sorting of $\bm q$ weakly improves the worst-case payoff.

## Source correspondence

- `theory.tex:67–84`:
  general $f$-Decoding Game assumptions, regularization weights, and threshold sums.
- `appendix.tex:48–76, 136–158`: polytope vertex reduction in Cases 1 and 2 and rearrangement
  ordering of
  optimal Strategist distributions.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on non-degenerate difference
quotients `f (pHat.weights 0 - ε) < f (pHat.weights 0)` under `SatisfiesGenObjectiveAss`.
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter Set
open scoped Topology

section DifferenceQuotientsAndThresholds

/-- Under sorted positive weights and `SatisfiesGenObjectiveAss`, the budget `ε` is positive. -/
theorem eps_pos_of_satisfiesGenObjectiveAss {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hAss : SatisfiesGenObjectiveAss f pHat ε) : 0 < ε := by
  rw [isSortedPosSimplex_iff] at hOrd
  rw [satisfiesGenObjectiveAss_def] at hAss
  rcases hAss.2.2 with ⟨hLast, _, _⟩ | ⟨hε, _, _⟩
  · exact lt_of_lt_of_le (hOrd.1 (Fin.rev 0)) hLast
  · exact hε

/-- Under sorted positive weights and `SatisfiesGenObjectiveAss`, `ε < pHat.weights 0`. -/
theorem eps_lt_weights_zero_of_satisfiesGenObjectiveAss {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hAss : SatisfiesGenObjectiveAss f pHat ε) : ε < pHat.weights 0 := by
  rw [isSortedPosSimplex_iff] at hOrd
  rw [satisfiesGenObjectiveAss_def] at hAss
  rcases hAss.2.2 with ⟨_, h0, _⟩ | ⟨_, hLast, _⟩
  · exact h0
  · exact lt_of_lt_of_le hLast (hOrd.2 (Fin.zero_le (Fin.rev 0)))

/-- Under `SatisfiesGenObjectiveAss`, the vocabulary size `d` is at least `2`. -/
theorem two_le_of_satisfiesGenObjectiveAss {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hAss : SatisfiesGenObjectiveAss f pHat ε) :
    2 ≤ d := by
  rw [satisfiesGenObjectiveAss_def] at hAss
  by_contra hd
  have hd1 : d = 1 := by have := NeZero.ne d; omega
  have hrev : Fin.rev (0 : Fin d) = 0 := by ext; simp [hd1]
  rcases hAss.2.2 with ⟨hLast, h0, _⟩ | ⟨_, _, hSum⟩
  · rw [hrev] at hLast; exact not_lt_of_ge hLast h0
  · rw [hrev] at hSum
    have hemp : (Finset.univ.filter fun i : Fin d ↦ i < (0 : Fin d)) = ∅ := by ext i; simp
    rw [hemp, Finset.sum_empty] at hSum; linarith

/-- For concave `f` on `(0, ∞)` and `0 < ε`, `x ↦ f x - f (x - ε)` is antitone on `(ε, ∞)`. -/
theorem sub_shift_antitoneOn {f : ℝ → ℝ} {ε : ℝ} (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hε : 0 < ε) : AntitoneOn (fun x ↦ f x - f (x - ε)) (Set.Ioi ε) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  let D : ℝ := b - a + ε
  have hD : 0 < D := by dsimp [D]; linarith
  have ht1 : 0 ≤ (b - a) / D := div_nonneg (sub_nonneg.mpr hab) hD.le
  have ht2 : 0 ≤ ε / D := div_nonneg hε.le hD.le
  have htsum : (b - a) / D + ε / D = 1 := by rw [← add_div, div_self hD.ne']
  have hcomb1 : ((b - a) / D) • (a - ε) + (ε / D) • b = a := by
    simp only [smul_eq_mul]; dsimp [D]; field_simp [hD.ne']; ring
  have hcomb2 : (ε / D) • (a - ε) + ((b - a) / D) • b = b - ε := by
    simp only [smul_eq_mul]; dsimp [D]; field_simp [hD.ne']; ring
  have hc1 := hConc.2 (Set.mem_Ioi.mpr (sub_pos.mpr ha))
    (Set.mem_Ioi.mpr (lt_trans hε hb)) ht1 ht2 htsum
  have hc2 := hConc.2 (Set.mem_Ioi.mpr (sub_pos.mpr ha))
    (Set.mem_Ioi.mpr (lt_trans hε hb)) ht2 ht1 (by linarith)
  rw [hcomb1] at hc1; rw [hcomb2] at hc2
  simp only [smul_eq_mul] at hc1 hc2
  have hadd : ((b - a) / D + ε / D) * f (a - ε) + (ε / D + (b - a) / D) * f b ≤
      f a + f (b - ε) := by linarith
  have hsum2 : ε / D + (b - a) / D = 1 := by linarith
  rw [htsum, hsum2, one_mul, one_mul] at hadd; linarith

/-- For concave `f` on `(0, ∞)` and `0 < ε`, `x ↦ f (x + ε) - f x` is antitone on `(0, ∞)`. -/
theorem add_shift_antitoneOn {f : ℝ → ℝ} {ε : ℝ} (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hε : 0 < ε) : AntitoneOn (fun x ↦ f (x + ε) - f x) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have h := sub_shift_antitoneOn hConc hε (Set.mem_Ioi.mpr (by linarith : ε < a + ε))
    (Set.mem_Ioi.mpr (by linarith : ε < b + ε)) (by linarith)
  simpa [add_sub_cancel_right] using h

/-- For concave `f` on `(0, ∞)` and `0 < ε < x`, `f (x + ε) - f x ≤ f x - f (x - ε)`. -/
theorem add_shift_le_sub_shift {f : ℝ → ℝ} {ε x : ℝ} (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hε : 0 < ε) (hx : ε < x) : f (x + ε) - f x ≤ f x - f (x - ε) := by
  have h := sub_shift_antitoneOn hConc hε (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith)) (by linarith : x ≤ x + ε)
  simpa [add_sub_cancel_right] using h

/-- If `f` is concave on `(0, ∞)` and `f (pHat.weights 0 - ε) < f (pHat.weights 0)`, then every
active coordinate `ε < pHat.weights i` has strictly positive backward difference. -/
theorem backwardDiff_pos_of_weights_gt_eps {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hConc : ConcaveOn ℝ (Set.Ioi 0) f) (hε : 0 < ε)
    (hNondeg : f (pHat.weights 0 - ε) < f (pHat.weights 0)) {i : Fin d}
    (hi : ε < pHat.weights i) : 0 < f (pHat.weights i) - f (pHat.weights i - ε) := by
  rw [isSortedPosSimplex_iff] at hOrd
  have hi0 := hOrd.2 (Fin.zero_le i)
  have hle := sub_shift_antitoneOn hConc hε (Set.mem_Ioi.mpr hi)
    (Set.mem_Ioi.mpr (lt_of_lt_of_le hi hi0)) hi0
  linarith

/-- Under `f (pHat.weights 0 - ε) < f (pHat.weights 0)` and `0 < ε`, the regularization weight
`genRegWeight f pHat ε i` is strictly positive whenever `ε < pHat.weights i`. -/
theorem genRegWeight_pos_of_weights_gt_eps {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hConc : ConcaveOn ℝ (Set.Ioi 0) f) (hε : 0 < ε)
    (hNondeg : f (pHat.weights 0 - ε) < f (pHat.weights 0)) {i : Fin d}
    (hi : ε < pHat.weights i) : 0 < genRegWeight f pHat ε i := by
  rw [genRegWeight_def]
  exact div_pos hε (backwardDiff_pos_of_weights_gt_eps hOrd hConc hε hNondeg hi)

/-- Monotonicity of general prefix threshold sums $\sum_{i < I} (f(\hat p_i) - f(\hat p_I)) / w_i$
for sorted positive `pHat`, monotone `f`, and nonnegative denominators `w`. -/
theorem thresholdSum_mono_general {d : ℕ} {f : ℝ → ℝ} {pHat : StdSimplex ℝ (Fin d)}
    {w : Fin d → ℝ} (hOrd : IsSortedPosSimplex pHat) (hMono : MonotoneOn f (Set.Ioi 0))
    {I J : Fin d} (hIJ : I ≤ J) (hw : ∀ k : Fin d, k < J → 0 ≤ w k) :
    ∑ i ∈ Finset.univ.filter (· < I), (f (pHat.weights i) - f (pHat.weights I)) / w i ≤
      ∑ i ∈ Finset.univ.filter (· < J), (f (pHat.weights i) - f (pHat.weights J)) / w i := by
  rw [isSortedPosSimplex_iff] at hOrd
  have hsub : Finset.univ.filter (· < I) ⊆ Finset.univ.filter (· < J) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_lt_of_le hk hIJ
  have hfJI : f (pHat.weights J) ≤ f (pHat.weights I) :=
    hMono (Set.mem_Ioi.mpr (hOrd.1 J)) (Set.mem_Ioi.mpr (hOrd.1 I)) (hOrd.2 hIJ)
  calc
    ∑ i ∈ Finset.univ.filter (· < I), (f (pHat.weights i) - f (pHat.weights I)) / w i
      ≤ ∑ i ∈ Finset.univ.filter (· < I), (f (pHat.weights i) - f (pHat.weights J)) / w i :=
        Finset.sum_le_sum fun i hi ↦ div_le_div_of_nonneg_right (by linarith)
          (hw i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hIJ))
    _ ≤ ∑ i ∈ Finset.univ.filter (· < J), (f (pHat.weights i) - f (pHat.weights J)) / w i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ div_nonneg
          (sub_nonneg.mpr (hMono (Set.mem_Ioi.mpr (hOrd.1 J)) (Set.mem_Ioi.mpr (hOrd.1 i))
            (hOrd.2 (Finset.mem_filter.mp hi).2.le)))
          (hw i (Finset.mem_filter.mp hi).2)

/-- The cumulative threshold sum `genThresholdSum f pHat ε` is monotone across active indices
`{I : Fin d | ε < pHat.weights I}`. -/
theorem genThresholdSum_mono {d : ℕ} {f : ℝ → ℝ} {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ}
    (hOrd : IsSortedPosSimplex pHat) (hMono : MonotoneOn f (Set.Ioi 0)) (hε : 0 ≤ ε)
    {I J : Fin d} (hIJ : I ≤ J) (hJ : ε < pHat.weights J) :
    genThresholdSum f pHat ε I ≤ genThresholdSum f pHat ε J := by
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  rw [genThresholdSum_def, genThresholdSum_def]
  exact thresholdSum_mono_general hOrd hMono hIJ fun k hkJ ↦ sub_nonneg.mpr <|
    hMono (Set.mem_Ioi.mpr (sub_pos.mpr (lt_of_lt_of_le hJ (hOrd'.2 hkJ.le))))
      (Set.mem_Ioi.mpr (hOrd'.1 k)) (by linarith)

/-- When `ε < pHat.weights 0`, `genSupportThreshold f pHat ε` satisfies
`genThresholdSum f pHat ε hatI ≤ 1` and `ε < pHat.weights hatI`. -/
theorem genSupportThreshold_spec {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hε0 : ε < pHat.weights 0) :
    genThresholdSum f pHat ε (genSupportThreshold f pHat ε) ≤ 1 ∧
      ε < pHat.weights (genSupportThreshold f pHat ε) := by
  let S := Finset.univ.filter fun I : Fin d ↦
    genThresholdSum f pHat ε I ≤ 1 ∧ ε < pHat.weights I
  have hne : S.Nonempty := ⟨0, by simp [S, hε0]⟩
  have heq : genSupportThreshold f pHat ε = S.max' hne := by
    simp [genSupportThreshold_def, S, hne]
  rw [heq]
  exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2

/-- Every active index strictly beyond `genSupportThreshold f pHat ε` has cumulative threshold
sum strictly exceeding `1`. -/
theorem one_lt_genThresholdSum_of_gt {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hε0 : ε < pHat.weights 0) {I : Fin d}
    (hgt : genSupportThreshold f pHat ε < I) (hI : ε < pHat.weights I) :
    1 < genThresholdSum f pHat ε I := by
  let S := Finset.univ.filter fun J : Fin d ↦
    genThresholdSum f pHat ε J ≤ 1 ∧ ε < pHat.weights J
  have hne : S.Nonempty := ⟨0, by simp [S, hε0]⟩
  have heq : genSupportThreshold f pHat ε = S.max' hne := by
    simp [genSupportThreshold_def, S, hne]
  by_contra hle
  exact not_lt_of_ge (heq ▸ Finset.le_max' S I
    (Finset.mem_filter.mpr ⟨Finset.mem_univ I, not_lt.mp hle, hI⟩)) hgt

/-- Every index up to `genSupportThreshold f pHat ε` has strictly positive regularization weight
under `SatisfiesGenObjectiveAss` and `f (pHat.weights 0 - ε) < f (pHat.weights 0)`. -/
theorem genRegWeight_pos_le_genSupportThreshold {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hAss : SatisfiesGenObjectiveAss f pHat ε)
    (hNondeg : f (pHat.weights 0 - ε) < f (pHat.weights 0)) :
    ∀ i ≤ genSupportThreshold f pHat ε, 0 < genRegWeight f pHat ε i := by
  intro i hi
  have hε := eps_pos_of_satisfiesGenObjectiveAss hOrd hAss
  have hε0 := eps_lt_weights_zero_of_satisfiesGenObjectiveAss hOrd hAss
  have hSpec := genSupportThreshold_spec (f := f) hε0
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  rw [satisfiesGenObjectiveAss_def] at hAss
  exact genRegWeight_pos_of_weights_gt_eps hOrd hAss.2.1 hε hNondeg
    (lt_of_lt_of_le hSpec.2 (hOrd'.2 hi))

end DifferenceQuotientsAndThresholds

section InnerMinimization

/-- Pairwise coordinate perturbation $\hat{\bm p} - \delta \bm e_i + \delta \bm e_j$ on
`StdSimplex ℝ (Fin d)` shifting probability mass `δ` from `i` to a distinct coordinate `j`. -/
noncomputable def pairPerturb {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (δ : ℝ) (i j : Fin d)
    (hne : i ≠ j) (hδ0 : 0 ≤ δ) (hδi : δ ≤ pHat.weights i) : StdSimplex ℝ (Fin d) :=
  mkStdSimplex
    (fun k ↦ pHat.weights k - (if k = i then δ else 0) + (if k = j then δ else 0))
    (fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, hne, sub_nonneg, add_zero]; exact hδi
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte, sub_zero]; linarith [pHat.weights_nonneg k]
        · simp only [hki, hkj, ↓reduceIte, sub_zero, add_zero]; exact pHat.weights_nonneg k)
    (by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, pHat.total_of_fintype]
      ring)

lemma pairPerturb_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (δ : ℝ) (i j : Fin d)
    (hne : i ≠ j) (hδ0 : 0 ≤ δ) (hδi : δ ≤ pHat.weights i) (k : Fin d) :
    (pairPerturb pHat δ i j hne hδ0 hδi).weights k =
      pHat.weights k - (if k = i then δ else 0) + (if k = j then δ else 0) := by
  simp [pairPerturb]

@[simp]
lemma pairPerturb_weights_apply {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (δ : ℝ) (i j : Fin d)
    (hne : i ≠ j) (hδ0 : 0 ≤ δ) (hδi : δ ≤ pHat.weights i) (k : Fin d) :
    (pairPerturb pHat δ i j hne hδ0 hδi).weights k =
      pHat.weights k - (if k = i then δ else 0) + (if k = j then δ else 0) := by
  simp [pairPerturb]

/-- The total-variation distance between `pairPerturb pHat δ i j ...` and `pHat` is `δ`. -/
theorem tvDist_pairPerturb {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (δ : ℝ) (i j : Fin d)
    (hne : i ≠ j) (hδ0 : 0 ≤ δ) (hδi : δ ≤ pHat.weights i) :
    tvDist (pairPerturb pHat δ i j hne hδ0 hδi) pHat = δ := by
  rw [tvDist_eq_sum_pos_part]
  have hterm : ∀ k : Fin d,
      max ((pairPerturb pHat δ i j hne hδ0 hδi).weights k - pHat.weights k) 0 =
        if k = j then δ else 0 := fun k ↦ by
    rw [pairPerturb_weights_apply]
    by_cases hkj : k = j
    · subst hkj; simp only [hne.symm, ↓reduceIte, sub_zero, add_sub_cancel_left]
      exact max_eq_left hδ0
    · by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, hkj, add_zero, sub_sub_cancel_left]
        exact max_eq_right (neg_nonpos.mpr hδ0)
      · simp [hki, hkj]
  simp_rw [hterm]; simp

/-- Whenever `δ ≤ ε`, `pairPerturb pHat δ i j ...` lies in `tvBall pHat ε`. -/
theorem pairPerturb_mem_tvBall {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) {δ ε : ℝ} (i j : Fin d)
    (hne : i ≠ j) (hδ0 : 0 ≤ δ) (hδi : δ ≤ pHat.weights i) (hδε : δ ≤ ε) :
    pairPerturb pHat δ i j hne hδ0 hδi ∈ tvBall pHat ε := by
  rw [mem_tvBall_iff, tvDist_pairPerturb]; exact hδε

/-- If `pHat` has strictly positive weights and `δ < pHat.weights i`, then every weight of
`pairPerturb pHat δ i j ...` is strictly positive. -/
theorem pairPerturb_weights_pos {d : ℕ} {pHat : StdSimplex ℝ (Fin d)}
    (hPos : ∀ k : Fin d, 0 < pHat.weights k) {δ : ℝ} {i j : Fin d} (hne : i ≠ j)
    (hδ0 : 0 ≤ δ) (hδi : δ < pHat.weights i) (k : Fin d) :
    0 < (pairPerturb pHat δ i j hne hδ0 hδi.le).weights k := by
  rw [pairPerturb_weights_apply]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, hne, add_zero]; linarith
  · by_cases hkj : k = j
    · subst hkj; simp only [hki, ↓reduceIte, sub_zero]; linarith [hPos k]
    · simp only [hki, hkj, ↓reduceIte, sub_zero, add_zero]; exact hPos k

private lemma oneStepObjPayoff_pairPerturb {d : ℕ} {f : ℝ → ℝ}
    {q pHat : StdSimplex ℝ (Fin d)} (hPos : ∀ k : Fin d, 0 < pHat.weights k) {δ : ℝ}
    {i j : Fin d} (hne : i ≠ j) (hδ0 : 0 ≤ δ) (hδi : δ < pHat.weights i) :
    oneStepObjPayoff f q (pairPerturb pHat δ i j hne hδ0 hδi.le) =
      Real.toEReal ((∑ k : Fin d, q.weights k * f (pHat.weights k)) -
        (q.weights i * (f (pHat.weights i) - f (pHat.weights i - δ)) -
          q.weights j * (f (pHat.weights j + δ) - f (pHat.weights j)))) := by
  rw [oneStepObjPayoff_eq_sum_real f q _ (fun k _ ↦ pairPerturb_weights_pos hPos hne hδ0 hδi k)]
  congr 1
  have hterm : ∀ k : Fin d,
      q.weights k * f ((pairPerturb pHat δ i j hne hδ0 hδi.le).weights k) =
        q.weights k * f (pHat.weights k) -
          (if k = i then q.weights i * (f (pHat.weights i) - f (pHat.weights i - δ)) else 0) +
          (if k = j then q.weights j * (f (pHat.weights j + δ) - f (pHat.weights j)) else 0) :=
    fun k ↦ by
      rw [pairPerturb_weights_apply]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, hne, add_zero]; ring
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte, sub_zero]; ring
        · simp only [hki, hkj, ↓reduceIte, sub_zero, add_zero]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- For `2 ≤ d`, the off-diagonal pair set of `Fin d` is nonempty. -/
lemma offDiag_univ_nonempty_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ : Finset (Fin d)).offDiag.Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩

/-- Exact inner minimization over `tvBall pHat ε` when `0 < ε < pHat.weights (Fin.rev 0)` and
`2 ≤ d`: the worst-case $f$-payoff reduces to a finite maximum over off-diagonal vertex pairs
`(i, j)` with `i ≠ j`. -/
theorem oneStepObjWorstCase_eq_of_lt_last {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hConc : ConcaveOn ℝ (Set.Ioi 0) f) (hd : 2 ≤ d) (hε0 : 0 < ε)
    (hεLast : ε < pHat.weights (Fin.rev 0)) :
    oneStepObjWorstCase f q pHat ε =
      Real.toEReal ((∑ k : Fin d, q.weights k * f (pHat.weights k)) -
        (Finset.univ : Finset (Fin d)).offDiag.sup' (offDiag_univ_nonempty_of_two_le hd)
          (fun ij ↦ q.weights ij.1 * (f (pHat.weights ij.1) - f (pHat.weights ij.1 - ε)) -
            q.weights ij.2 * (f (pHat.weights ij.2 + ε) - f (pHat.weights ij.2)))) := by
  rw [isSortedPosSimplex_iff] at hOrd
  have hgt_all : ∀ k : Fin d, ε < pHat.weights k := fun k ↦
    lt_of_lt_of_le hεLast (hOrd.2 (Fin.le_rev_iff.mpr (Fin.zero_le _)))
  let hOff := offDiag_univ_nonempty_of_two_le hd
  let u : Fin d → ℝ := fun i ↦ f (pHat.weights i) - f (pHat.weights i - ε)
  let v : Fin d → ℝ := fun j ↦ f (pHat.weights j + ε) - f (pHat.weights j)
  let M : ℝ := (Finset.univ : Finset (Fin d)).offDiag.sup' hOff
    (fun ij ↦ q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2)
  change oneStepObjWorstCase f q pHat ε =
    Real.toEReal ((∑ k : Fin d, q.weights k * f (pHat.weights k)) - M)
  apply le_antisymm
  · obtain ⟨⟨i, j⟩, hij_mem, hij_eq⟩ := Finset.exists_mem_eq_sup' hOff
      (fun ij ↦ q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2)
    have hne : i ≠ j := (Finset.mem_offDiag.mp hij_mem).2.2
    rw [oneStepObjWorstCase_def]
    refine le_trans (biInf_le _
      (pairPerturb_mem_tvBall pHat i j hne hε0.le (hgt_all i).le le_rfl)) ?_
    rw [oneStepObjPayoff_pairPerturb hOrd.1 hne hε0.le (hgt_all i)]
    change Real.toEReal ((∑ k : Fin d, q.weights k * f (pHat.weights k)) -
      (q.weights i * u i - q.weights j * v j)) ≤ _
    rw [← hij_eq]
  · rw [oneStepObjWorstCase_def]
    refine le_iInf₂ fun p hp ↦ ?_
    rw [mem_tvBall_iff] at hp
    have hp_pos : ∀ k : Fin d, 0 < p.weights k := fun k ↦ by
      have habs := abs_sub_le_tvDist p pHat k; have hk := hgt_all k
      linarith [(abs_le.mp habs).1]
    rw [oneStepObjPayoff_eq_sum_real f q p (fun k _ ↦ hp_pos k), EReal.coe_le_coe_iff]
    let a : Fin d → ℝ := fun k ↦ max (pHat.weights k - p.weights k) 0
    let b : Fin d → ℝ := fun k ↦ max (p.weights k - pHat.weights k) 0
    let S : ℝ := tvDist p pHat
    have ha_sum : ∑ k : Fin d, a k = S := (tvDist_eq_sum_neg_part p pHat).symm
    have hb_sum : ∑ k : Fin d, b k = S := (tvDist_eq_sum_pos_part p pHat).symm
    have hcoord : ∀ k : Fin d,
        f (pHat.weights k) - (a k / ε) * u k + (b k / ε) * v k ≤ f (p.weights k) := fun k ↦ by
      have habs := abs_sub_le_tvDist p pHat k
      rcases le_total (p.weights k) (pHat.weights k) with hle | hge
      · have hak : a k = pHat.weights k - p.weights k := max_eq_left (sub_nonneg.mpr hle)
        have hbk : b k = 0 := max_eq_right (sub_nonpos.mpr hle)
        have hak_le : a k ≤ ε := by
          rw [hak, ← abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]; exact habs.trans hp
        have hcomb : (1 - a k / ε) • pHat.weights k + (a k / ε) • (pHat.weights k - ε) =
            p.weights k := by
          simp only [smul_eq_mul]; rw [hak]; field_simp [hε0.ne']; ring
        have hc := hConc.2 (Set.mem_Ioi.mpr (hOrd.1 k))
          (Set.mem_Ioi.mpr (sub_pos.mpr (hgt_all k)))
          (sub_nonneg.mpr ((div_le_one hε0).mpr hak_le))
          (div_nonneg (le_max_right _ _) hε0.le) (by ring)
        rw [hcomb] at hc; simp only [smul_eq_mul] at hc
        rw [hbk, zero_div, zero_mul, add_zero]; dsimp [u]; linarith
      · have hak : a k = 0 := max_eq_right (sub_nonpos.mpr hge)
        have hbk : b k = p.weights k - pHat.weights k := max_eq_left (sub_nonneg.mpr hge)
        have hbk_le : b k ≤ ε := by
          rw [hbk, ← abs_of_nonneg (sub_nonneg.mpr hge)]; exact habs.trans hp
        have hcomb : (1 - b k / ε) • pHat.weights k + (b k / ε) • (pHat.weights k + ε) =
            p.weights k := by
          simp only [smul_eq_mul]; rw [hbk]; field_simp [hε0.ne']; ring
        have hc := hConc.2 (Set.mem_Ioi.mpr (hOrd.1 k))
          (Set.mem_Ioi.mpr (add_pos (hOrd.1 k) hε0))
          (sub_nonneg.mpr ((div_le_one hε0).mpr hbk_le))
          (div_nonneg (le_max_right _ _) hε0.le) (by ring)
        rw [hcomb] at hc; simp only [smul_eq_mul] at hc
        rw [hak, zero_div, zero_mul, sub_zero]; dsimp [v]; linarith
    have hM_nonneg : 0 ≤ M := by
      let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
      have hm01 := Finset.le_sup' (fun ij : Fin d × Fin d ↦
        q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2)
        (show (i0, i1) ∈ Finset.univ.offDiag by simp [i0, i1, Fin.ext_iff])
      have hm10 := Finset.le_sup' (fun ij : Fin d × Fin d ↦
        q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2)
        (show (i1, i0) ∈ Finset.univ.offDiag by simp [i0, i1, Fin.ext_iff])
      have := add_shift_le_sub_shift hConc hε0 (hgt_all i0)
      have := add_shift_le_sub_shift hConc hε0 (hgt_all i1)
      have := q.weights_nonneg i0; have := q.weights_nonneg i1; dsimp [M]; nlinarith
    have hsum_bound :
        ∑ i : Fin d, a i * (q.weights i * u i) - ∑ j : Fin d, b j * (q.weights j * v j) ≤
          ε * M := by
      rcases (tvDist_nonneg p pHat).eq_or_lt with hS_zero | hS_pos
      · have ha0 : ∀ i : Fin d, a i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_right _ _)).mp
            (ha_sum.trans hS_zero.symm) i (Finset.mem_univ i)
        have hb0 : ∀ j : Fin d, b j = 0 := fun j ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_right _ _)).mp
            (hb_sum.trans hS_zero.symm) j (Finset.mem_univ j)
        simp only [ha0, hb0, zero_mul, Finset.sum_const_zero, sub_zero]
        exact mul_nonneg hε0.le hM_nonneg
      · have hab_diag : ∀ k : Fin d, a k * b k = 0 := fun k ↦ by
          rcases le_total (p.weights k) (pHat.weights k) with hle | hge
          · simp [b, max_eq_right (sub_nonpos.mpr hle)]
          · simp [a, max_eq_right (sub_nonpos.mpr hge)]
        have hprod : S * (∑ i : Fin d, a i * (q.weights i * u i) -
            ∑ j : Fin d, b j * (q.weights j * v j)) =
            ∑ ij ∈ (Finset.univ : Finset (Fin d)).offDiag,
              a ij.1 * b ij.2 * (q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2) := by
          calc
            S * (∑ i : Fin d, a i * (q.weights i * u i) -
                ∑ j : Fin d, b j * (q.weights j * v j))
              = (∑ i : Fin d, a i * (q.weights i * u i)) * (∑ j : Fin d, b j) -
                  (∑ i : Fin d, a i) * (∑ j : Fin d, b j * (q.weights j * v j)) := by
                rw [ha_sum, hb_sum]; ring
            _ = ∑ i : Fin d, ∑ j : Fin d,
                  a i * b j * (q.weights i * u i - q.weights j * v j) := by
                rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
            _ = ∑ ij ∈ Finset.univ ×ˢ Finset.univ,
                  a ij.1 * b ij.2 * (q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2) := by
                rw [Finset.sum_product]
            _ = _ := by
                symm; refine Finset.sum_subset (by intro x _; simp) fun x _ hx ↦ ?_
                have hxeq : x.1 = x.2 := by simpa [Finset.mem_offDiag] using hx
                rw [hxeq, hab_diag x.2, zero_mul]
        have hprod_le : ∑ ij ∈ (Finset.univ : Finset (Fin d)).offDiag,
            a ij.1 * b ij.2 * (q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2) ≤
              S * (S * M) := calc
          _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin d)).offDiag, a ij.1 * b ij.2 * M :=
              Finset.sum_le_sum fun ij hij ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun xy : Fin d × Fin d ↦
                  q.weights xy.1 * u xy.1 - q.weights xy.2 * v xy.2) hij)
                (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          _ = (∑ ij ∈ Finset.univ ×ˢ Finset.univ, a ij.1 * b ij.2) * M := by
              rw [← Finset.sum_mul]; congr 1
              refine Finset.sum_subset (by intro x _; simp) fun x _ hx ↦ ?_
              have hxeq : x.1 = x.2 := by simpa [Finset.mem_offDiag] using hx
              rw [hxeq, hab_diag x.2]
          _ = S * (S * M) := by
              rw [Finset.sum_product]
              simp_rw [← Finset.mul_sum, hb_sum, ← Finset.sum_mul, ha_sum]; ring
        exact (le_of_mul_le_mul_left (hprod ▸ hprod_le) hS_pos).trans
          (mul_le_mul_of_nonneg_right hp hM_nonneg)
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hcoord k) (q.weights_nonneg k)
    have h2 : ∑ k : Fin d, q.weights k * (f (pHat.weights k) - (a k / ε) * u k + (b k / ε) * v k) =
        (∑ k : Fin d, q.weights k * f (pHat.weights k)) -
          (∑ k : Fin d, a k * (q.weights k * u k) -
            ∑ k : Fin d, b k * (q.weights k * v k)) / ε := by
      have hrew : ∀ k : Fin d,
          q.weights k * (f (pHat.weights k) - (a k / ε) * u k + (b k / ε) * v k) =
            q.weights k * f (pHat.weights k) - (a k * (q.weights k * u k)) / ε +
              (b k * (q.weights k * v k)) / ε := fun _ ↦ by ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]; ring
    have hdiv_le : (∑ k : Fin d, a k * (q.weights k * u k) -
        ∑ k : Fin d, b k * (q.weights k * v k)) / ε ≤ M :=
      (div_le_iff₀ hε0).mpr (by linarith [hsum_bound])
    linarith

/-- In the unbounded-zero regime $\lim_{x \downarrow 0} f(x) = -\infty$ with
`ε < pHat.weights 0`, any positive weight `q.weights j ≠ 0` on `pHat.weights j ≤ ε` yields
worst-case payoff `⊥` ($-\infty$). -/
theorem oneStepObjWorstCase_eq_bot_of_tail_ne_zero {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hε0 : ε < pHat.weights 0)
    (hBot : Tendsto f (𝓝[>] 0) atBot)
    (hTail : ∃ j : Fin d, pHat.weights j ≤ ε ∧ q.weights j ≠ 0) :
    oneStepObjWorstCase f q pHat ε = ⊥ := by
  rcases hTail with ⟨j, hj_le, hqj_ne⟩
  have hj0 : j ≠ 0 := fun hjeq ↦ not_lt_of_ge (hjeq ▸ hj_le) hε0
  let pZ := pairPerturb pHat (pHat.weights j) j 0 hj0 (pHat.weights_nonneg j) le_rfl
  have hpZ_mem : pZ ∈ tvBall pHat ε :=
    pairPerturb_mem_tvBall pHat j 0 hj0 (pHat.weights_nonneg j) le_rfl hj_le
  have hpay_bot : oneStepObjPayoff f q pZ = ⊥ := by
    rw [oneStepObjPayoff_def]
    have hqj_pos : 0 < q.weights j := lt_of_le_of_ne (q.weights_nonneg j) (Ne.symm hqj_ne)
    have hpZ_j : pZ.weights j = 0 := by simp [pZ, hj0]
    have hterm : (if q.weights j = 0 then (0 : EReal)
        else (q.weights j : EReal) * extObjVal f (pZ.weights j)) = ⊥ := by
      rw [ite_eq_right_iff.mpr fun h ↦ (hqj_ne h).elim, hpZ_j,
        extObjVal_of_nonpos_of_tendsto_atBot hBot le_rfl, EReal.coe_mul_bot_of_pos hqj_pos]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hterm, EReal.bot_add]
  rw [eq_bot_iff, oneStepObjWorstCase_def]
  exact (biInf_le _ hpZ_mem).trans hpay_bot.le

/-- When `ε < pHat.weights 0`, the active set `{i : Fin d | ε < pHat.weights i}` is nonempty. -/
lemma activeSet_nonempty_of_lt_zero {d : ℕ} [NeZero d]
    {pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hε0 : ε < pHat.weights 0) :
    (Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hε0⟩⟩

/-- Exact inner minimization over `tvBall pHat ε` when
`pHat.weights (Fin.rev 0) ≤ ε < pHat.weights 0` and `q` vanishes on `{j | pHat.weights j ≤ ε}`:
the worst-case $f$-payoff equals
$\bm q^\top f(\hat{\bm p}) - \max_{i : \hat p_i > \epsilon} q_i (f(\hat p_i) -
  f(\hat p_i - \epsilon))$
and is attained at a vertex shifting mass `ε` to `Fin.rev 0`. -/
theorem oneStepObjWorstCase_eq_of_tail_eq_zero {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hMono : MonotoneOn f (Set.Ioi 0)) (hConc : ConcaveOn ℝ (Set.Ioi 0) f)
    (hLast : pHat.weights (Fin.rev 0) ≤ ε) (hε0 : ε < pHat.weights 0)
    (hqTail : ∀ j : Fin d, pHat.weights j ≤ ε → q.weights j = 0) :
    oneStepObjWorstCase f q pHat ε =
      Real.toEReal ((∑ i : Fin d, q.weights i * f (pHat.weights i)) -
        (Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i).sup'
          (activeSet_nonempty_of_lt_zero hε0)
          (fun i ↦ q.weights i * (f (pHat.weights i) - f (pHat.weights i - ε)))) ∧
      ∃ pOpt ∈ tvBall pHat ε, oneStepObjPayoff f q pOpt = oneStepObjWorstCase f q pHat ε := by
  rw [isSortedPosSimplex_iff] at hOrd
  have hε_pos : 0 < ε := lt_of_lt_of_le (hOrd.1 (Fin.rev 0)) hLast
  let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
  have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
  let u : Fin d → ℝ := fun i ↦ f (pHat.weights i) - f (pHat.weights i - ε)
  let M₂ : ℝ := A.sup' hAne (fun i ↦ q.weights i * u i)
  obtain ⟨iStar, hiStar_mem, hiStar_eq⟩ :=
    Finset.exists_mem_eq_sup' hAne (fun i ↦ q.weights i * u i)
  have hiStar_gt : ε < pHat.weights iStar := (Finset.mem_filter.mp hiStar_mem).2
  have hne_last : iStar ≠ Fin.rev 0 := fun heq ↦ not_lt_of_ge hLast (heq ▸ hiStar_gt)
  let pStar := pairPerturb pHat ε iStar (Fin.rev 0) hne_last hε_pos.le hiStar_gt.le
  have hpStar_mem : pStar ∈ tvBall pHat ε :=
    pairPerturb_mem_tvBall pHat iStar (Fin.rev 0) hne_last hε_pos.le hiStar_gt.le le_rfl
  have hpStar_val : oneStepObjPayoff f q pStar =
      Real.toEReal ((∑ i : Fin d, q.weights i * f (pHat.weights i)) - M₂) := by
    rw [oneStepObjPayoff_pairPerturb hOrd.1 hne_last hε_pos.le hiStar_gt]
    congr 1; rw [hqTail (Fin.rev 0) hLast, zero_mul, sub_zero]
    change (∑ k : Fin d, q.weights k * f (pHat.weights k)) - q.weights iStar * u iStar = _
    rw [← hiStar_eq]
  have hUpper : oneStepObjWorstCase f q pHat ε ≤
      Real.toEReal ((∑ i : Fin d, q.weights i * f (pHat.weights i)) - M₂) := by
    rw [oneStepObjWorstCase_def, ← hpStar_val]; exact biInf_le _ hpStar_mem
  have hLower : Real.toEReal ((∑ i : Fin d, q.weights i * f (pHat.weights i)) - M₂) ≤
      oneStepObjWorstCase f q pHat ε := by
    rw [oneStepObjWorstCase_def]
    refine le_iInf₂ fun p hp ↦ ?_
    rw [mem_tvBall_iff] at hp
    have hp_supp_pos : ∀ k : Fin d, q.weights k ≠ 0 → 0 < p.weights k := fun k hqk ↦ by
      have hk_gt : ε < pHat.weights k := by
        by_contra hle; exact hqk (hqTail k (not_lt.mp hle))
      linarith [(abs_le.mp (abs_sub_le_tvDist p pHat k)).1]
    rw [oneStepObjPayoff_eq_sum_real f q p hp_supp_pos, EReal.coe_le_coe_iff]
    have hM₂_nonneg : 0 ≤ M₂ := le_trans
      (mul_nonneg (q.weights_nonneg 0) (sub_nonneg.mpr (hMono
        (Set.mem_Ioi.mpr (sub_pos.mpr hε0)) (Set.mem_Ioi.mpr (hOrd.1 0)) (by linarith))))
      (Finset.le_sup' (fun i ↦ q.weights i * u i) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hε0⟩))
    let y : Fin d → ℝ := fun i ↦ max (pHat.weights i - p.weights i) 0
    have hy_sum : ∑ i ∈ A, y i ≤ ε := calc
      ∑ i ∈ A, y i ≤ ∑ i : Fin d, y i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _
      _ = tvDist p pHat := (tvDist_eq_sum_neg_part p pHat).symm
      _ ≤ ε := hp
    have hterm : ∀ i ∈ A, q.weights i * (f (pHat.weights i) - f (p.weights i)) ≤
        (y i / ε) * M₂ := fun i hiA ↦ by
      have hi_gt : ε < pHat.weights i := (Finset.mem_filter.mp hiA).2
      have hy_le : y i ≤ ε := max_le
        (((by rw [abs_sub_comm]; exact le_abs_self _ :
          pHat.weights i - p.weights i ≤ |p.weights i - pHat.weights i|).trans
          (abs_sub_le_tvDist p pHat i)).trans hp) hε_pos.le
      have hp_ge : pHat.weights i - y i ≤ p.weights i := by
        linarith [le_max_left (pHat.weights i - p.weights i) 0]
      have hpos_sub : 0 < pHat.weights i - y i := by linarith
      have hf_mono : f (pHat.weights i - y i) ≤ f (p.weights i) :=
        hMono (Set.mem_Ioi.mpr hpos_sub) (Set.mem_Ioi.mpr (lt_of_lt_of_le hpos_sub hp_ge)) hp_ge
      have hcomb : (1 - y i / ε) • pHat.weights i + (y i / ε) • (pHat.weights i - ε) =
          pHat.weights i - y i := by
        simp only [smul_eq_mul]; field_simp [hε_pos.ne']; ring
      have hc := hConc.2 (Set.mem_Ioi.mpr (hOrd.1 i)) (Set.mem_Ioi.mpr (sub_pos.mpr hi_gt))
        (sub_nonneg.mpr ((div_le_one hε_pos).mpr hy_le))
        (div_nonneg (le_max_right _ _) hε_pos.le) (by ring)
      rw [hcomb] at hc; simp only [smul_eq_mul] at hc
      have hdiff : f (pHat.weights i) - f (p.weights i) ≤ (y i / ε) * u i := by dsimp [u]; linarith
      calc
        q.weights i * (f (pHat.weights i) - f (p.weights i))
          ≤ (y i / ε) * (q.weights i * u i) := by
              have := mul_le_mul_of_nonneg_left hdiff (q.weights_nonneg i); linarith
        _ ≤ (y i / ε) * M₂ := mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ q.weights k * u k) hiA)
              (div_nonneg (le_max_right _ _) hε_pos.le)
    have hsum_diff : ∑ i : Fin d, q.weights i * f (pHat.weights i) -
        ∑ i : Fin d, q.weights i * f (p.weights i) ≤ M₂ := calc
      _ = ∑ i : Fin d, q.weights i * (f (pHat.weights i) - f (p.weights i)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i ∈ A, q.weights i * (f (pHat.weights i) - f (p.weights i)) := by
            symm; refine Finset.sum_subset (Finset.subset_univ A) fun i _ hiA ↦ ?_
            rw [hqTail i (by simpa [A] using hiA), zero_mul]
      _ ≤ ∑ i ∈ A, (y i / ε) * M₂ := Finset.sum_le_sum fun i hiA ↦ hterm i hiA
      _ = ((∑ i ∈ A, y i) / ε) * M₂ := by rw [← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ 1 * M₂ := mul_le_mul_of_nonneg_right ((div_le_one hε_pos).mpr hy_sum) hM₂_nonneg
      _ = M₂ := one_mul M₂
    linarith
  exact ⟨le_antisymm hUpper hLower,
    ⟨pStar, hpStar_mem, hpStar_val.trans (le_antisymm hUpper hLower).symm⟩⟩

end InnerMinimization

section RearrangementOrdering

/-- Permute the coordinates of a probability vector `q` on `Fin d` by a permutation `σ`. -/
noncomputable def permuteSimplex {d : ℕ} (q : StdSimplex ℝ (Fin d)) (σ : Equiv.Perm (Fin d)) :
    StdSimplex ℝ (Fin d) :=
  mkStdSimplex (fun i ↦ q.weights (σ i)) (fun i ↦ q.weights_nonneg (σ i))
    (by rw [Equiv.sum_comp σ]; exact q.total_of_fintype)

lemma permuteSimplex_def {d : ℕ} (q : StdSimplex ℝ (Fin d)) (σ : Equiv.Perm (Fin d))
    (i : Fin d) : (permuteSimplex q σ).weights i = q.weights (σ i) := by
  simp [permuteSimplex]

@[simp]
lemma permuteSimplex_weights_apply {d : ℕ} (q : StdSimplex ℝ (Fin d)) (σ : Equiv.Perm (Fin d))
    (i : Fin d) : (permuteSimplex q σ).weights i = q.weights (σ i) := by
  simp [permuteSimplex]

private lemma sum_mul_le_perm_of_antitone {d : ℕ} {g w : Fin d → ℝ}
    (hg : Antitone g) (σ : Equiv.Perm (Fin d)) (hAnti : Antitone (w ∘ σ)) :
    ∑ k : Fin d, w k * g k ≤ ∑ k : Fin d, w (σ k) * g k := by
  have hmv : Monovary (w ∘ σ) g := fun i j hij ↦
    hAnti (lt_of_not_ge fun hle ↦ not_le_of_gt hij (hg hle)).le
  simpa [Function.comp_apply] using hmv.sum_comp_perm_mul_le_sum_mul (σ := σ.symm)

private lemma exists_prefix_image_ge {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    ∃ r : Fin d, r ≤ i ∧ i ≤ σ r := by
  let U := Finset.univ.filter fun r : Fin d ↦ r ≤ i
  let V := Finset.univ.filter fun k : Fin d ↦ k < i
  have hVU : V.card < U.card := Finset.card_lt_card
    ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.le⟩,
      fun hsub ↦ lt_irrefl i (Finset.mem_filter.mp
        (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))).2⟩
  have hnot_sub : ¬ U ⊆ V.image σ.symm := fun hsub ↦
    not_lt_of_ge ((Finset.card_image_of_injective V σ.symm.injective) ▸
      Finset.card_le_card hsub) hVU
  obtain ⟨r, hrU, hr_not⟩ := Finset.not_subset.mp hnot_sub
  refine ⟨r, (Finset.mem_filter.mp hrU).2, ?_⟩
  by_contra hlt
  exact hr_not (Finset.mem_image.mpr
    ⟨σ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩, σ.symm_apply_apply r⟩)

private lemma exists_suffix_image_le {d : ℕ} (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    ∃ s : Fin d, j ≤ s ∧ σ s ≤ j := by
  let T := Finset.univ.filter fun s : Fin d ↦ j ≤ s
  let W := Finset.univ.filter fun m : Fin d ↦ j < m
  have hWT : W.card < T.card := Finset.card_lt_card
    ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.le⟩,
      fun hsub ↦ lt_irrefl j (Finset.mem_filter.mp
        (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩))).2⟩
  have hnot_sub : ¬ T ⊆ W.image σ.symm := fun hsub ↦
    not_lt_of_ge ((Finset.card_image_of_injective W σ.symm.injective) ▸
      Finset.card_le_card hsub) hWT
  obtain ⟨s, hsT, hs_not⟩ := Finset.not_subset.mp hnot_sub
  refine ⟨s, (Finset.mem_filter.mp hsT).2, ?_⟩
  by_contra hlt
  exact hs_not (Finset.mem_image.mpr
    ⟨σ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩, σ.symm_apply_apply s⟩)

/-- Sorting any Strategist distribution `q` into descending order via a permutation `σ`
(`Antitone (q.weights ∘ σ)`) weakly increases `oneStepObjWorstCase f q pHat ε`. -/
theorem oneStepObjWorstCase_le_permuteSimplex_of_antitone {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hAss : SatisfiesGenObjectiveAss f pHat ε) (σ : Equiv.Perm (Fin d))
    (hAnti : Antitone (q.weights ∘ σ)) :
    oneStepObjWorstCase f q pHat ε ≤ oneStepObjWorstCase f (permuteSimplex q σ) pHat ε := by
  have hd := two_le_of_satisfiesGenObjectiveAss hAss
  have hε := eps_pos_of_satisfiesGenObjectiveAss hOrd hAss
  have hOrd' := (isSortedPosSimplex_iff pHat).mp hOrd
  rw [satisfiesGenObjectiveAss_def] at hAss
  rcases hAss with ⟨hMono, hConc, hRegime⟩
  have hf_anti : Antitone (fun k : Fin d ↦ f (pHat.weights k)) := fun i j hij ↦
    hMono (Set.mem_Ioi.mpr (hOrd'.1 j)) (Set.mem_Ioi.mpr (hOrd'.1 i)) (hOrd'.2 hij)
  have hlin : ∑ k : Fin d, q.weights k * f (pHat.weights k) ≤
      ∑ k : Fin d, (permuteSimplex q σ).weights k * f (pHat.weights k) := by
    simpa [permuteSimplex_weights_apply] using sum_mul_le_perm_of_antitone hf_anti σ hAnti
  rcases hRegime with ⟨hLast, hε0, hBot⟩ | ⟨_, hεLast, _⟩
  · by_cases hTail : ∃ j : Fin d, pHat.weights j ≤ ε ∧ q.weights j ≠ 0
    · rw [oneStepObjWorstCase_eq_bot_of_tail_ne_zero hε0 hBot hTail]; exact bot_le
    · push Not at hTail
      have hTail_perm : ∀ j : Fin d, pHat.weights j ≤ ε →
          (permuteSimplex q σ).weights j = 0 := fun j hj ↦ by
        rw [permuteSimplex_weights_apply]
        by_contra hne
        obtain ⟨r, hrj, hj_le⟩ := exists_prefix_image_ge σ j
        have hpos : 0 < q.weights (σ j) := lt_of_le_of_ne (q.weights_nonneg (σ j)) (Ne.symm hne)
        exact (lt_of_lt_of_le hpos (hAnti hrj)).ne' (hTail (σ r) ((hOrd'.2 hj_le).trans hj))
      rw [(oneStepObjWorstCase_eq_of_tail_eq_zero hOrd hMono hConc hLast hε0 hTail).1,
        (oneStepObjWorstCase_eq_of_tail_eq_zero hOrd hMono hConc hLast hε0 hTail_perm).1,
        EReal.coe_le_coe_iff]
      let A := Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i
      have hAne : A.Nonempty := activeSet_nonempty_of_lt_zero hε0
      let u : Fin d → ℝ := fun i ↦ f (pHat.weights i) - f (pHat.weights i - ε)
      have hsup : A.sup' hAne (fun i ↦ q.weights (σ i) * u i) ≤
          A.sup' hAne (fun i ↦ q.weights i * u i) := Finset.sup'_le hAne _ fun i hiA ↦ by
        have hi_eps : ε < pHat.weights i := (Finset.mem_filter.mp hiA).2
        by_cases hwi : q.weights (σ i) = 0
        · rw [hwi, zero_mul]
          exact le_trans (mul_nonneg (q.weights_nonneg 0) (sub_nonneg.mpr (hMono
            (Set.mem_Ioi.mpr (sub_pos.mpr hε0)) (Set.mem_Ioi.mpr (hOrd'.1 0)) (by linarith))))
            (Finset.le_sup' (fun k ↦ q.weights k * u k)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hε0⟩))
        · obtain ⟨r, hri, hi_le⟩ := exists_prefix_image_ge σ i
          have hw_le : q.weights (σ i) ≤ q.weights (σ r) := hAnti hri
          have hσr_pos : 0 < q.weights (σ r) :=
            lt_of_lt_of_le (lt_of_le_of_ne (q.weights_nonneg (σ i)) (Ne.symm hwi)) hw_le
          have hσr_eps : ε < pHat.weights (σ r) := by
            by_contra hle; exact hσr_pos.ne' (hTail (σ r) (not_lt.mp hle))
          have hu_le : u i ≤ u (σ r) := sub_shift_antitoneOn hConc hε
            (Set.mem_Ioi.mpr hσr_eps) (Set.mem_Ioi.mpr hi_eps) (hOrd'.2 hi_le)
          have hui0 : 0 ≤ u i := sub_nonneg.mpr (hMono (Set.mem_Ioi.mpr (sub_pos.mpr hi_eps))
            (Set.mem_Ioi.mpr (hOrd'.1 i)) (by linarith))
          exact (mul_le_mul hw_le hu_le hui0 hσr_pos.le).trans
            (Finset.le_sup' (fun k ↦ q.weights k * u k)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσr_eps⟩))
      simp only [permuteSimplex_weights_apply] at hlin ⊢; linarith
  · rw [oneStepObjWorstCase_eq_of_lt_last hOrd hConc hd hε hεLast,
      oneStepObjWorstCase_eq_of_lt_last hOrd hConc hd hε hεLast, EReal.coe_le_coe_iff]
    have hgt_all : ∀ k : Fin d, ε < pHat.weights k := fun k ↦
      lt_of_lt_of_le hεLast (hOrd'.2 (Fin.le_rev_iff.mpr (Fin.zero_le _)))
    let hOff := offDiag_univ_nonempty_of_two_le hd
    let u : Fin d → ℝ := fun i ↦ f (pHat.weights i) - f (pHat.weights i - ε)
    let v : Fin d → ℝ := fun j ↦ f (pHat.weights j + ε) - f (pHat.weights j)
    have hsup : (Finset.univ : Finset (Fin d)).offDiag.sup' hOff
        (fun ij ↦ q.weights (σ ij.1) * u ij.1 - q.weights (σ ij.2) * v ij.2) ≤
      (Finset.univ : Finset (Fin d)).offDiag.sup' hOff
        (fun ij ↦ q.weights ij.1 * u ij.1 - q.weights ij.2 * v ij.2) :=
      Finset.sup'_le hOff _ fun ⟨i, j⟩ hij ↦ by
        have hne : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
        obtain ⟨r, hri, hir⟩ := exists_prefix_image_ge σ i
        obtain ⟨s, hjs, hsj⟩ := exists_suffix_image_le σ j
        have hkm : σ r ≠ σ s := fun heq ↦ by
          rcases lt_or_gt_of_ne hne with hij_lt | hji_lt
          · have hrs : r = s := σ.injective heq
            exact not_lt_of_ge (hjs.trans (hrs ▸ hri)) hij_lt
          · exact not_lt_of_ge (hir.trans (heq ▸ hsj)) hji_lt
        have hu0 : 0 ≤ u i := sub_nonneg.mpr (hMono (Set.mem_Ioi.mpr (sub_pos.mpr (hgt_all i)))
          (Set.mem_Ioi.mpr (hOrd'.1 i)) (by linarith))
        have hv0 : 0 ≤ v (σ s) := sub_nonneg.mpr (hMono (Set.mem_Ioi.mpr (hOrd'.1 (σ s)))
          (Set.mem_Ioi.mpr (add_pos (hOrd'.1 (σ s)) hε)) (by linarith))
        have h1 : q.weights (σ i) * u i ≤ q.weights (σ r) * u (σ r) := mul_le_mul (hAnti hri)
          (sub_shift_antitoneOn hConc hε (Set.mem_Ioi.mpr (hgt_all (σ r)))
            (Set.mem_Ioi.mpr (hgt_all i)) (hOrd'.2 hir)) hu0 (q.weights_nonneg (σ r))
        have h2 : q.weights (σ s) * v (σ s) ≤ q.weights (σ j) * v j := mul_le_mul (hAnti hjs)
          (add_shift_antitoneOn hConc hε (Set.mem_Ioi.mpr (hOrd'.1 j))
            (Set.mem_Ioi.mpr (hOrd'.1 (σ s))) (hOrd'.2 hsj)) hv0 (q.weights_nonneg (σ j))
        have hmem : (σ r, σ s) ∈ (Finset.univ : Finset (Fin d)).offDiag :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hkm⟩
        have hle := Finset.le_sup'
          (fun xy : Fin d × Fin d ↦ q.weights xy.1 * u xy.1 - q.weights xy.2 * v xy.2) hmem
        linarith
    simp only [permuteSimplex_weights_apply] at hlin ⊢; linarith

/-- Sorting `q` via `Tuple.sortDesc q.weights` weakly increases the worst-case $f$-payoff. -/
theorem oneStepObjWorstCase_le_sortDesc {d : ℕ} [NeZero d] {f : ℝ → ℝ}
    {q pHat : StdSimplex ℝ (Fin d)} {ε : ℝ} (hOrd : IsSortedPosSimplex pHat)
    (hAss : SatisfiesGenObjectiveAss f pHat ε) :
    oneStepObjWorstCase f q pHat ε ≤
      oneStepObjWorstCase f (permuteSimplex q (Tuple.sortDesc q.weights)) pHat ε :=
  oneStepObjWorstCase_le_permuteSimplex_of_antitone hOrd hAss
    (Tuple.sortDesc q.weights) (Tuple.antitone_sortDesc q.weights)

end RearrangementOrdering

end Papers.arxiv_2410_03968
