module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Explicit construction of recurrent neural networks effectively approximating discrete
   dynamical systems", arXiv:2409.19278 (v1), https://arxiv.org/abs/2409.19278. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19278.RnnConstruction

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies

Formalizes compiling counterexamples and sharp repairs for two discrepancies in
Nakayama--Yoneda (`arXiv:2409.19278v1`):

1. **Section 2 Voronoi cell-width spacing condition (`lines 186–187`) vs. covering radius**:
   For any $K \ge 2$ and any $a_0, \dots, a_{K-1} \in \mathbb{R}$, the $K$ Voronoi cell-width
   quantities $\frac{a_0 + a_1}{2} + 1$, $\frac{a_{k+1} - a_{k-1}}{2}$ ($1 \le k \le K - 2$), and
   $1 - \frac{a_{K-2} + a_{K-1}}{2}$ sum identically to $2$ (`grid_spacing_sum_eq_two`).
   Consequently, their maximum is at least $2 / K$, so no $K$-point grid satisfies the literal
   Section 2 cell-width bound (`SatisfiesLiteralCellWidthBound`) when $\delta < 2 / K$—in
   particular for $\delta = C / K$ with $1 < C < 2$
   (`not_satisfiesLiteralCellWidthBound_of_lt_two_div`,
   `counterexample_literal_cell_width_C_three_halves`).
   However, the quantization error estimate $|x - \bar{x}| \le C / K$ requires only the
   *covering radius* (half-cell width) bound ($a_1 + 1 \le C / K$, $(a_{k+1} - a_k)/2 \le C / K$,
   $1 - a_K \le C / K$), which IS satisfiable for every $K \ge 1$ and every $C > 1$
   (`covering_radius_grid_exists_C_three_halves`), so **Theorem 1 holds verbatim** for all
   $K \ge 1$ and $C > 1$.

2. **Recurrent matrix rank bound (`rank W < L - 1` vs. `rank W ≤ L - 1`, Section 2 Remark 1,
   lines 376–379)**:
   Remark 1 states that the rank of $W = Y X^{-1}$ is strictly less than $L - 1$ because $Y$ is
   the product of an $N \times (L - 1)$ matrix and an $(L - 1) \times N$ matrix. Such a
   factorization implies $W.\mathrm{rank} \le L - 1$, not strict $W.\mathrm{rank} < L - 1$.
   We construct full-hypothesis counterexamples (`counterexample_remark_rank_L_two` and
   `counterexample_remark_rank_L_one`) using actual delay-coordinate dynamical systems,
   valid grids `G : ValidGrid`, invertible Gram matrices `G.rnnGramMatrix`, and the paper's
   constructed recurrent matrices `W = G.rnnRecurrentMatrix`, achieving `W.rank = L - 1`.

## Source correspondence

- `main.tex` Section 2 (lines 186–187):
  `SatisfiesLiteralCellWidthBound`, `grid_spacing_sum_eq_two`,
  `not_satisfiesLiteralCellWidthBound_of_lt_two_div`,
  `counterexample_literal_cell_width_C_three_halves`,
  `covering_radius_grid_exists_C_three_halves`.
- `main.tex` Section 2, Remark 1 (lines 376–379):
  `counterexample_remark_rank_L_two`, `counterexample_remark_rank_L_one`.

## Formalization Notes

Detailed discussion in `README.md#formalization-notes`.
-/

public section

open Filter Set

namespace Papers.arxiv_2409_19278

section GridSpacingErratum

/-- Literal Voronoi cell-width spacing condition from Section 2 (lines 186–187): for $K \ge 2$ and
grid points $a : \mathrm{Fin}\ K \to \mathbb{R}$,
$\frac{a_1 + a_2}{2} + 1 \le \delta$, $\frac{a_{k+1} - a_{k-1}}{2} \le \delta$ for $1 < k < K$,
and $1 - \frac{a_{K-1} + a_K}{2} \le \delta$. -/
def SatisfiesLiteralCellWidthBound {K : ℕ} (hK : 2 ≤ K) (a : Fin K → ℝ) (δ : ℝ) : Prop :=
  (a ⟨0, Nat.lt_of_lt_of_le (by decide) hK⟩ + a ⟨1, hK⟩) / 2 + 1 ≤ δ ∧
  (∀ k : Fin (K - 2),
    (a ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
      a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2 ≤ δ) ∧
  1 - (a ⟨K - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩ +
    a ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩) / 2 ≤ δ

/-- Definitional characterization of `SatisfiesLiteralCellWidthBound`. -/
lemma satisfiesLiteralCellWidthBound_def {K : ℕ} (hK : 2 ≤ K) (a : Fin K → ℝ) (δ : ℝ) :
    SatisfiesLiteralCellWidthBound hK a δ ↔
      (a ⟨0, Nat.lt_of_lt_of_le (by decide) hK⟩ + a ⟨1, hK⟩) / 2 + 1 ≤ δ ∧
      (∀ k : Fin (K - 2),
        (a ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
          a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2 ≤ δ) ∧
      1 - (a ⟨K - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩ +
        a ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩) / 2 ≤ δ := by
  rfl

/-- Telescoping identity for the $K$ Voronoi cell-width quantities of Section 2 (lines 186–187):
for every $K \ge 2$ and every tuple $a : \mathrm{Fin}\ K \to \mathbb{R}$,
$\left(\frac{a_0 + a_1}{2} + 1\right) + \sum_{k=1}^{K-2} \frac{a_{k+1} - a_{k-1}}{2} +
\left(1 - \frac{a_{K-2} + a_{K-1}}{2}\right) = 2$. -/
theorem grid_spacing_sum_eq_two :
    ∀ {K : ℕ} (hK : 2 ≤ K) (a : Fin K → ℝ),
      ((a ⟨0, Nat.lt_of_lt_of_le (by decide) hK⟩ + a ⟨1, hK⟩) / 2 + 1) +
        (∑ k : Fin (K - 2),
          (a ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
           a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2) +
        (1 - (a ⟨K - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩ +
          a ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩) / 2) = 2 := by
  intro K
  induction K with
  | zero => intro hK; omega
  | succ K ih =>
      intro hK a
      rcases lt_or_eq_of_le hK with hgt | heq
      · have hK2 : 2 ≤ K := Nat.lt_succ_iff.mp hgt
        let a' : Fin K → ℝ := fun i ↦ a ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        have hih := ih hK2 a'
        have hsplit :
            (∑ k : Fin (K + 1 - 2),
              (a ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
               a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2) =
            (∑ k : Fin (K - 2),
              (a' ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
               a' ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2) +
              (a ⟨K, Nat.lt_succ_self K⟩ -
                a' ⟨K - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK2) (by decide)⟩) / 2 := by
          let f : Fin ((K - 2) + 1) → ℝ := fun k ↦
            (a ⟨k.1 + 2, by omega⟩ - a ⟨k.1, by omega⟩) / 2
          have hcast_sum :
              (∑ k : Fin (K + 1 - 2),
                (a ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
                 a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2) =
              ∑ k : Fin ((K - 2) + 1), f k := by
            refine Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              ?_ ?_ ?_
            · intro k₁ _ k₂ _ heq'
              exact Fin.ext (Fin.mk.inj heq')
            · intro k _
              exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro k _
              rfl
          rw [hcast_sum, Fin.sum_univ_castSucc]
          dsimp [f, a']
          congr 4
          exact Fin.ext (by dsimp; omega)
        rw [hsplit]
        have h_right :
            (a ⟨K + 1 - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩ +
              a ⟨K + 1 - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩) / 2 =
            (a' ⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK2) (by decide)⟩ +
              a ⟨K, Nat.lt_succ_self K⟩) / 2 := by
          have h1 :
              (⟨K + 1 - 2, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩ :
                Fin (K + 1)) =
                ⟨(⟨K - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK2) (by decide)⟩ :
                  Fin K).1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 :
              (⟨K + 1 - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hK) (by decide)⟩ :
                Fin (K + 1)) = ⟨K, Nat.lt_succ_self K⟩ :=
            Fin.ext (by dsimp)
          rw [h1, h2]
        rw [h_right]
        dsimp [a'] at hih ⊢
        linarith
      · have hK_eq : K = 1 := by omega
        subst hK_eq
        simp only [Nat.reduceSubDiff]
        ring

/-- No $K$-point grid satisfies the literal Section 2 Voronoi cell-width bound
`SatisfiesLiteralCellWidthBound hK a δ` when $K \ge 2$ and $\delta < 2 / K$; in particular,
$\delta = C / K$ with $1 < C < 2$ is impossible for the literal cell-width inequality. -/
theorem not_satisfiesLiteralCellWidthBound_of_lt_two_div {K : ℕ} (hK : 2 ≤ K) (a : Fin K → ℝ)
    {δ : ℝ} (hδ : δ < 2 / (K : ℝ)) :
    ¬ SatisfiesLiteralCellWidthBound hK a δ := by
  intro hsat
  rcases hsat with ⟨hleft, hmid_pt, hright⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsum := grid_spacing_sum_eq_two hK a
  have hmid :
      (∑ k : Fin (K - 2),
        (a ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
         a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2) ≤
        ((K - 2 : ℕ) : ℝ) * δ := by
    calc
      (∑ k : Fin (K - 2),
        (a ⟨k.1 + 2, Nat.add_lt_of_lt_sub k.2⟩ -
         a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le _ _)⟩) / 2)
        ≤ ∑ _k : Fin (K - 2), δ := Finset.sum_le_sum fun k _ ↦ hmid_pt k
      _ = ((K - 2 : ℕ) : ℝ) * δ := by simp
  have hcast : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - (2 : ℕ) := Nat.cast_sub hK
  have htotal : (2 : ℝ) ≤ (K : ℝ) * δ := by
    rw [hcast] at hmid
    push_cast at hmid
    linarith
  have hge : 2 / (K : ℝ) ≤ δ := (div_le_iff₀' hKpos).mpr htotal
  linarith

/-- Concrete counterexample to the literal Section 2 Voronoi cell-width inequality with
$C = 3/2 \in (1, 2)$ and $K = 3$: no $3$-point grid satisfies cell widths $\le (3/2)/3 = 1/2$. -/
theorem counterexample_literal_cell_width_C_three_halves :
    ∀ a : Fin 3 → ℝ, ¬ SatisfiesLiteralCellWidthBound (by decide) a ((3 / 2 : ℝ) / 3) :=
  fun a ↦ not_satisfiesLiteralCellWidthBound_of_lt_two_div (by decide) a (by norm_num)

/-- Sharp repair for the same parameters $C = 3/2 \in (1, 2)$ and $K = 3$: a covering-radius
`ValidGrid` with $\delta = (3/2)/3 = 1/2 > 1/3$ DOES exist for every $L$ and $y$, so the
quantization error $|x - \bar{x}| \le C / K$ and Theorem 1 hold verbatim. -/
theorem covering_radius_grid_exists_C_three_halves (L : ℕ) (y : ℤ → ℝ) :
    Nonempty (ValidGrid L y 3 ((3 / 2 : ℝ) / 3)) :=
  exists_validGrid L y (by decide) (by norm_num)

end GridSpacingErratum

section RemarkRankErratum

/-- Full-hypothesis counterexample to strict inequality `rank W < L - 1` in Remark 1
(lines 376–379) for $L = 2$: there exist a delay-coordinate dynamical system $\Phi$ on
$[-1, 1]^2$, a recursive generated time series $y$ with maximum Lyapunov exponent
$\lambda = \log \sqrt{2} > 0$, a valid $1$-point grid `G` ($K = 1$, $C = 3/2$), and an activation
function $h : \mathbb{R} \to [-1, 1]$ with invertible Gram matrix `G.rnnGramMatrix`, such that
the constructed recurrent weight matrix `W = G.rnnRecurrentMatrix` satisfies
`W.rank = 1 = L - 1` (hence `¬ (W.rank < L - 1)` while `W.rank ≤ L - 1`). -/
theorem counterexample_remark_rank_L_two :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (y : ℤ → ℝ) (lam : ℝ)
      (G : ValidGrid 2 y 1 ((3 / 2 : ℝ) / 1)) (h : ℝ → ℝ),
      IsDelayCoordMap 2 Φ ∧
      GeneratesTimeSeries 2 Φ y ∧
      IsRecursiveTimeSeries 2 y ∧
      HasMaxLyapunovExp 2 Φ lam ∧
      0 ≤ lam ∧
      (∀ x : ℝ, h x ∈ Icc (-1 : ℝ) 1) ∧
      IsUnit (G.rnnGramMatrix (le_refl 1) h) ∧
      ¬ ((G.rnnRecurrentMatrix (le_refl 1) h).rank < 2 - 1) ∧
      (G.rnnRecurrentMatrix (le_refl 1) h).rank ≤ 2 - 1 := by
  obtain ⟨Φ, y, lam, hΦ, hy, hrec, hlam, hlam_pos, _⟩ := theorem_hypotheses_nonvacuous
  have hK : 1 ≤ 1 := le_refl 1
  obtain ⟨G⟩ := exists_validGrid 2 y hK (by norm_num : (1 : ℝ) / (1 : ℕ) < (3 / 2 : ℝ) / 1)
  obtain ⟨h, hrange, hX⟩ := G.exists_activation_invertible hK
  have hN_eq : G.dictSize hK = 1 :=
    le_antisymm (by simpa using G.dictSize_le hK) (G.dictSize_pos hK)
  have hY_one : G.rnnTargetMatrix hK = 1 := by
    ext i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    rw [ValidGrid.rnnTargetMatrix_apply, Matrix.one_apply_eq]
    simp only [Nat.reduceSub, Fin.sum_univ_one, Fin.val_zero, zero_add]
    have hidx : G.keyIdx hK i ⟨1, by decide⟩ = G.keyIdx hK i ⟨0, by decide⟩ :=
      Fin.ext (by omega)
    rw [ValidGrid.adjointKey_def, ValidGrid.keyReal_def, ValidGrid.keyReal_def, hidx]
    exact one_div_mul_cancel (G.ne_zero _)
  have hWX : G.rnnRecurrentMatrix hK h * G.rnnGramMatrix hK h = 1 := by
    have hdet : IsUnit (G.rnnGramMatrix hK h).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hX
    rw [ValidGrid.rnnRecurrentMatrix_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, hY_one]
  have hrank_ge : 1 ≤ (G.rnnRecurrentMatrix hK h).rank := by
    calc
      1 = G.dictSize hK := hN_eq.symm
      _ = Fintype.card (Fin (G.dictSize hK)) := (Fintype.card_fin _).symm
      _ = (1 : Matrix (Fin (G.dictSize hK)) (Fin (G.dictSize hK)) ℝ).rank :=
            Matrix.rank_one.symm
      _ = (G.rnnRecurrentMatrix hK h * G.rnnGramMatrix hK h).rank := by rw [hWX]
      _ ≤ (G.rnnRecurrentMatrix hK h).rank := Matrix.rank_mul_le_left _ _
  exact ⟨Φ, y, lam, G, h, hΦ, hy, hrec, hlam, le_of_lt hlam_pos, hrange, hX,
    by omega, G.rank_rnnRecurrentMatrix_le hK h⟩

/-- Full-hypothesis counterexample to strict inequality `rank W < L - 1` in Remark 1
(lines 376–379) for $L = 1$: for $\Phi(w) = -w$ on $[-1, 1]^1$, $y(t) = (-1)^t / 2$,
$\lambda = 0$, $K = 1$, and $C = 3/2$, the constructed recurrent weight matrix $W$ has rank
$0 = L - 1$, refuting strict `W.rank < L - 1` while confirming `W.rank ≤ L - 1`. -/
theorem counterexample_remark_rank_L_one :
    ∃ (Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (y : ℤ → ℝ) (lam : ℝ)
      (G : ValidGrid 1 y 1 ((3 / 2 : ℝ) / 1)) (h : ℝ → ℝ),
      IsDelayCoordMap 1 Φ ∧
      GeneratesTimeSeries 1 Φ y ∧
      IsRecursiveTimeSeries 1 y ∧
      HasMaxLyapunovExp 1 Φ lam ∧
      0 ≤ lam ∧
      (∀ x : ℝ, h x ∈ Icc (-1 : ℝ) 1) ∧
      IsUnit (G.rnnGramMatrix (le_refl 1) h) ∧
      ¬ ((G.rnnRecurrentMatrix (le_refl 1) h).rank < 1 - 1) ∧
      (G.rnnRecurrentMatrix (le_refl 1) h).rank ≤ 1 - 1 := by
  let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦ -w
  let y : ℤ → ℝ := fun t ↦ if Even t then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  have hΦ : IsDelayCoordMap 1 Φ := by
    rw [isDelayCoordMap_def]
    refine ⟨?_, ?_⟩
    · intro w hw i
      have hwi := hw i
      simp only [Φ, PiLp.neg_apply, mem_Icc] at hwi ⊢
      constructor <;> linarith
    · intro _ _ i
      exact Fin.elim0 i
  have hy : GeneratesTimeSeries 1 Φ y := by
    rw [generatesTimeSeries_def]
    refine ⟨?_, ?_⟩
    · intro t
      dsimp [y]
      split_ifs <;> constructor <;> norm_num
    · intro t
      ext i
      fin_cases i
      simp only [delayVec_apply, Fin.zero_eta, Fin.val_zero, Nat.cast_zero, sub_zero, Φ,
        PiLp.neg_apply, y]
      by_cases ht : Even t
      · have ht1 : ¬ Even (t + 1) := by
          intro h
          have h1 : Even (1 : ℤ) := (Int.even_add.mp h).mp ht
          exact (by decide : ¬ Even (1 : ℤ)) h1
        simp [ht, ht1]
        ring
      · have ht1 : Even (t + 1) := by
          rw [Int.even_add]
          exact iff_of_false ht (by decide)
        simp [ht, ht1]
        ring
  have hrec : IsRecursiveTimeSeries 1 y := by
    rw [isRecursiveTimeSeries_def]
    intro ε hε
    refine ⟨fun j : ℕ ↦ -(2 * (j : ℤ)), ?_, ?_⟩
    · rw [Filter.tendsto_atBot]
      intro b
      refine Filter.eventually_atTop.mpr ⟨Int.toNat (-b), fun j hj ↦ ?_⟩
      omega
    · intro j
      have hvec : delayVec 1 y (-(2 * (j : ℤ))) = delayVec 1 y 0 := by
        ext i
        fin_cases i
        have hev : Even (-(2 * (j : ℤ))) := ⟨-(j : ℤ), by ring⟩
        have hev0 : Even (0 : ℤ) := ⟨0, by ring⟩
        simp [delayVec_apply, y, hev, hev0]
      rw [hvec, sub_self, norm_zero]
      exact hε
  have hquot_one : ∀ w w' : EuclideanSpace ℝ (Fin 1), w ≠ w' →
      ‖Φ w - Φ w'‖ / ‖w - w'‖ = 1 := by
    intro w w' hne
    have hpos : 0 < ‖w - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hnorm : ‖Φ w - Φ w'‖ = ‖w - w'‖ := by
      dsimp [Φ]
      rw [show -w - -w' = -(w - w') by abel, norm_neg]
    rw [hnorm, div_self (ne_of_gt hpos)]
  have hbdd : BddAbove (lyapunovQuotientSet 1 Φ) := by
    refine ⟨1, ?_⟩
    intro q hq
    rcases mem_lyapunovQuotientSet_iff.mp hq with ⟨w, _, w', _, hne, rfl⟩
    exact le_of_eq (hquot_one w w' hne)
  have hmem_one : (1 : ℝ) ∈ lyapunovQuotientSet 1 Φ := by
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let w' : EuclideanSpace ℝ (Fin 1) := 0
    have hw : w ∈ DelayCube 1 := fun _ ↦ by simp [w]
    have hw' : w' ∈ DelayCube 1 := fun _ ↦ by simp [w']
    have hne : w ≠ w' := by
      intro heq
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      simp [w, w'] at h0
    rw [mem_lyapunovQuotientSet_iff]
    exact ⟨w, hw, w', hw', hne, (hquot_one w w' hne).symm⟩
  have hsup : sSup (lyapunovQuotientSet 1 Φ) = 1 := by
    refine le_antisymm ?_ (le_csSup hbdd hmem_one)
    refine csSup_le ⟨1, hmem_one⟩ ?_
    intro q hq
    rcases mem_lyapunovQuotientSet_iff.mp hq with ⟨w, _, w', _, hne, rfl⟩
    exact le_of_eq (hquot_one w w' hne)
  have hlam : HasMaxLyapunovExp 1 Φ 0 := by
    rw [hasMaxLyapunovExp_def]
    exact ⟨hbdd, by rw [hsup, Real.exp_zero]⟩
  have hK : 1 ≤ 1 := le_refl 1
  obtain ⟨G⟩ := exists_validGrid 1 y hK (by norm_num : (1 : ℝ) / (1 : ℕ) < (3 / 2 : ℝ) / 1)
  obtain ⟨h, hrange, hX⟩ := G.exists_activation_invertible hK
  exact ⟨Φ, y, 0, G, h, hΦ, hy, hrec, hlam, le_refl 0, hrange, hX,
    by omega, G.rank_rnnRecurrentMatrix_le hK h⟩

end RemarkRankErratum

end Papers.arxiv_2409_19278
