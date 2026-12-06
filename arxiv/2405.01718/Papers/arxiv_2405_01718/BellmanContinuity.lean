module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.BellmanProperties

/-!
# Continuity, Regularity Preservation, and Uniform-Limit Theorems for `normNCVaRBellmanOp`

Continuity in the confidence level $y \in (0, 1]$, preservation of Assumption 2
(`IsNCVaRInitValue`), and uniform-limit regularity theorems for `normNCVaRBellmanOp` from
Section 4 of Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning
with Conditional Value-at-Risk* (`arXiv:2405.01718v1`):

1. Parametric $L^1$-retraction of `weightedBoxConstraint p (fun _ ↦ 1)` across $[0, 1]$
   (`exists_weightedBoxConstraint_l1_dist_le`) and Berge-type continuity of `weightedBoxConstraint`
   suprema (`continuousOn_weightedBoxSup`).
2. Perspective continuity on $[0, 1]$ (`continuousOn_perspective_of_bdd`), continuity of
   `normNCVaRBellmanActionVal` and `normNCVaRBellmanOp` on $(0, 1]$
   (`continuousOn_normNCVaRBellmanActionVal`, `continuousOn_normNCVaRBellmanOp`), and preservation
   of `IsNCVaRInitValue 1` under one-step application, value-iteration iterates, and finite-horizon
   recursion (`isNCVaRInitValue_normNCVaRBellmanOp`, `isNCVaRInitValue_iterate_normNCVaRBellmanOp`,
   `isNCVaRInitValue_dynamicNormNCVaRFinite`).
3. Uniform-limit preservation of `ContinuousOn`, `ConcaveOn`, and `IsNCVaRInitValue`
   (`continuousOn_of_tendsto_uniform`, `concaveOn_of_tendsto`,
   `isNCVaRInitValue_of_tendsto_uniform`).

## Source correspondence

* Section 4: Assumption 2, Lemma 1, and regularity of the Bellman fixed point in Theorem 2.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

section WeightedBoxContinuity

/-- **Parametric $L^1$-retraction of `weightedBoxConstraint p (fun _ ↦ 1)` across $[0, 1]$**:
given any feasible $u$ at level $y_1 \in [0, 1]$ and target level $y_2 \in [0, 1]$, there exists
a feasible $v$ at level $y_2$ with $\sum_{x'} p(x') |v(x') - u(x')| \le |y_1 - y_2|$. -/
theorem exists_weightedBoxConstraint_l1_dist_le {S : Type*} [Fintype S]
    {p : S → ℝ} (hp : IsProbDist p) {y₁ y₂ : ℝ}
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1)
    {u : S → ℝ} (hu : u ∈ weightedBoxConstraint p (fun _ ↦ 1) y₁) :
    ∃ v ∈ weightedBoxConstraint p (fun _ ↦ 1) y₂,
      ∑ x' : S, p x' * |v x' - u x'| ≤ |y₁ - y₂| := by
  have hu' := (mem_weightedBoxConstraint_iff p (fun _ ↦ 1) y₁ u).mp hu
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · have h1y₁_pos : 0 < 1 - y₁ := by linarith [hy₂.2]
    have h1y₂_nn : 0 ≤ 1 - y₂ := sub_nonneg.mpr hy₂.2
    let r : ℝ := (1 - y₂) / (1 - y₁)
    have hr0 : 0 ≤ r := div_nonneg h1y₂_nn h1y₁_pos.le
    have hr1 : r ≤ 1 := (div_le_one h1y₁_pos).mpr (by linarith)
    let v : S → ℝ := fun x' ↦ 1 - r * (1 - u x')
    have hv_sum : ∑ x' : S, p x' * v x' = y₂ := by
      calc ∑ x' : S, p x' * v x'
          = ∑ x' : S, (p x' - r * (p x' - p x' * u x')) :=
            Finset.sum_congr rfl fun x' _ ↦ by dsimp only [v]; ring
        _ = (∑ x' : S, p x') - r * ((∑ x' : S, p x') - ∑ x' : S, p x' * u x') := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 1 - ((1 - y₂) / (1 - y₁)) * (1 - y₁) := by rw [hp.sum_eq_one, hu'.2]
        _ = y₂ := by rw [div_mul_cancel₀ _ h1y₁_pos.ne']; ring
    refine ⟨v, (mem_weightedBoxConstraint_iff p (fun _ ↦ 1) y₂ v).mpr ⟨fun x' ↦ ?_, hv_sum⟩, ?_⟩
    · have h1u_nn : 0 ≤ 1 - u x' := sub_nonneg.mpr (hu'.1 x').2
      have h1u_le : 1 - u x' ≤ 1 := sub_le_self 1 (hu'.1 x').1
      have hprod : r * (1 - u x') ≤ 1 :=
        (mul_le_mul_of_nonneg_left h1u_le hr0).trans (by linarith)
      exact ⟨sub_nonneg.mpr hprod, sub_le_self 1 (mul_nonneg hr0 h1u_nn)⟩
    · have hv_ge : ∀ x' : S, u x' ≤ v x' := fun x' ↦ by
        dsimp only [v]
        linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hu'.1 x').2) hr1]
      calc ∑ x' : S, p x' * |v x' - u x'|
          = ∑ x' : S, (p x' * v x' - p x' * u x') := Finset.sum_congr rfl fun x' _ ↦ by
            rw [abs_of_nonneg (sub_nonneg.mpr (hv_ge x'))]; ring
        _ = (∑ x' : S, p x' * v x') - ∑ x' : S, p x' * u x' := by rw [Finset.sum_sub_distrib]
        _ = y₂ - y₁ := by rw [hv_sum, hu'.2]
        _ ≤ |y₁ - y₂| := by rw [abs_sub_comm]; exact le_abs_self _
  · refine ⟨u, hu, ?_⟩
    simp
  · have hy₁_pos : 0 < y₁ := hy₂.1.trans_lt hgt
    let r : ℝ := y₂ / y₁
    have hr0 : 0 ≤ r := div_nonneg hy₂.1 hy₁_pos.le
    have hr1 : r ≤ 1 := (div_le_one hy₁_pos).mpr hgt.le
    let v : S → ℝ := fun x' ↦ r * u x'
    have hv_sum : ∑ x' : S, p x' * v x' = y₂ := by
      calc ∑ x' : S, p x' * v x'
          = r * ∑ x' : S, p x' * u x' := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by dsimp only [v]; ring
        _ = (y₂ / y₁) * y₁ := by rw [hu'.2]
        _ = y₂ := div_mul_cancel₀ _ hy₁_pos.ne'
    refine ⟨v, (mem_weightedBoxConstraint_iff p (fun _ ↦ 1) y₂ v).mpr ⟨fun x' ↦ ?_, hv_sum⟩, ?_⟩
    · exact ⟨mul_nonneg hr0 (hu'.1 x').1,
        (mul_le_mul_of_nonneg_left (hu'.1 x').2 hr0).trans (by linarith)⟩
    · have hv_le : ∀ x' : S, v x' ≤ u x' := fun x' ↦ by
        dsimp only [v]; exact mul_le_of_le_one_left (hu'.1 x').1 hr1
      calc ∑ x' : S, p x' * |v x' - u x'|
          = ∑ x' : S, (p x' * u x' - p x' * v x') := Finset.sum_congr rfl fun x' _ ↦ by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hv_le x'))]; ring
        _ = (∑ x' : S, p x' * u x') - ∑ x' : S, p x' * v x' := by rw [Finset.sum_sub_distrib]
        _ = y₁ - y₂ := by rw [hu'.2, hv_sum]
        _ ≤ |y₁ - y₂| := le_abs_self _

/-- **Berge-type continuity of parametric `weightedBoxConstraint` suprema on $[0, 1]$**:
if `hp : IsProbDist p` and each slice $W(x', \cdot)$ is continuous on $[0, 1]$, then
$y \mapsto \sup_{u \in \mathrm{weightedBoxConstraint}\,p\,1\,y} \sum_{x'} p(x') W(x', u(x'))$
is continuous on $[0, 1]$. -/
theorem continuousOn_weightedBoxSup {S : Type*} [Fintype S]
    {p : S → ℝ} (hp : IsProbDist p) {W : S → ℝ → ℝ}
    (hW : ∀ x' : S, ContinuousOn (W x') (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun y : ℝ ↦ sSup ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
      weightedBoxConstraint p (fun _ ↦ 1) y)) (Set.Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨x₀, _⟩ := hp.exists_pos
  have : Nonempty S := ⟨x₀⟩
  let F : ℝ → ℝ := fun y ↦ sSup ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
    weightedBoxConstraint p (fun _ ↦ 1) y)
  have hmax : ∀ x' : S, ∃ m ∈ Set.Icc (0 : ℝ) 1,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, |W x' u| ≤ |W x' m| := fun x' ↦
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_abs.comp_continuousOn (hW x'))
  choose m _ hm using hmax
  let M_W : ℝ := 1 + ∑ x' : S, |W x' (m x')|
  have hM_W_pos : 0 < M_W := by
    have hs : 0 ≤ ∑ x' : S, |W x' (m x')| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [M_W]; linarith
  have hW_bdd : ∀ (x' : S), ∀ u ∈ Set.Icc (0 : ℝ) 1, |W x' u| ≤ M_W := fun x' u hu ↦
    (hm x' u hu).trans ((Finset.single_le_sum (f := fun z : S ↦ |W z (m z)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x')).trans (by dsimp only [M_W]; linarith))
  have hne : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 →
      (weightedBoxConstraint p (fun _ ↦ 1) y).Nonempty := fun {y} hy ↦
    (nonempty_weightedBoxConstraint_iff hp (fun _ ↦ zero_le_one) y).mpr
      ⟨hy.1, by simpa [hp.sum_eq_one] using hy.2⟩
  have hbdd : ∀ {y : ℝ},
      BddAbove ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
        weightedBoxConstraint p (fun _ ↦ 1) y) := fun {y} ↦ by
    refine ⟨M_W, ?_⟩; rintro _ ⟨u, hu, rfl⟩
    have hu' := (mem_weightedBoxConstraint_iff p (fun _ ↦ 1) y u).mp hu
    calc ∑ x' : S, p x' * W x' (u x')
        ≤ ∑ x' : S, p x' * M_W := Finset.sum_le_sum fun x' _ ↦
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hW_bdd x' (u x') (hu'.1 x')))
            (hp.nonneg x')
      _ = M_W := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [Metric.continuousOn_iff]; intro y₀ hy₀ ε hε
  have hunif : ∀ x' : S, ∃ δx > 0, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |u₁ - u₂| < δx → |W x' u₁ - W x' u₂| < ε / 3 := fun x' ↦ by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hW x')
    simpa only [Real.dist_eq] using Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by linarith)
  choose δx hδx_pos hδx using hunif
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δx
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x' _ ↦ hδx_pos x'
  have hδ : ∀ (x' : S), ∀ u₁ ∈ Set.Icc (0 : ℝ) 1, ∀ u₂ ∈ Set.Icc (0 : ℝ) 1,
      |u₁ - u₂| < δ → |W x' u₁ - W x' u₂| < ε / 3 := fun x' u₁ hu₁ u₂ hu₂ hlt ↦
    hδx x' u₁ hu₁ u₂ hu₂ (hlt.trans_le (Finset.inf'_le δx (Finset.mem_univ x')))
  let η : ℝ := min δ (ε * δ / (6 * M_W))
  have hη_pos : 0 < η := lt_min hδ_pos (div_pos (mul_pos hε hδ_pos) (by positivity))
  have hstep : ∀ {y₁ y₂ : ℝ}, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
      |y₁ - y₂| < η → F y₁ ≤ F y₂ + 2 / 3 * ε := fun {y₁ y₂} hy₁ hy₂ hdist ↦ by
    refine csSup_le ((hne hy₁).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu' := (mem_weightedBoxConstraint_iff p (fun _ ↦ 1) y₁ u).mp hu
    obtain ⟨v, hv, hL1⟩ := exists_weightedBoxConstraint_l1_dist_le hp hy₂ hu
    have hv' := (mem_weightedBoxConstraint_iff p (fun _ ↦ 1) y₂ v).mp hv
    have hterm : ∀ x' : S, p x' * (W x' (u x') - W x' (v x')) ≤
        p x' * (ε / 3) + (2 * M_W / δ) * (p x' * |v x' - u x'|) := fun x' ↦ by
      have hdiff : W x' (u x') - W x' (v x') ≤ ε / 3 + (2 * M_W / δ) * |v x' - u x'| := by
        by_cases hlt : |u x' - v x'| < δ
        · have h1 := (le_abs_self _).trans (hδ x' (u x') (hu'.1 x') (v x') (hv'.1 x') hlt).le
          have h2 : 0 ≤ (2 * M_W / δ) * |v x' - u x'| := by positivity
          linarith
        · have hge : δ ≤ |v x' - u x'| := by rw [abs_sub_comm]; exact not_lt.mp hlt
          have h1 : W x' (u x') - W x' (v x') ≤ 2 * M_W := by
            linarith [le_abs_self (W x' (u x')), neg_le_abs (W x' (v x')),
              hW_bdd x' (u x') (hu'.1 x'), hW_bdd x' (v x') (hv'.1 x')]
          have h2 : 2 * M_W ≤ (2 * M_W / δ) * |v x' - u x'| := by
            calc 2 * M_W = (2 * M_W / δ) * δ := by rw [div_mul_cancel₀ _ hδ_pos.ne']
              _ ≤ (2 * M_W / δ) * |v x' - u x'| := mul_le_mul_of_nonneg_left hge (by positivity)
          linarith [hε]
      calc p x' * (W x' (u x') - W x' (v x'))
          ≤ p x' * (ε / 3 + (2 * M_W / δ) * |v x' - u x'|) :=
            mul_le_mul_of_nonneg_left hdiff (hp.nonneg x')
        _ = p x' * (ε / 3) + (2 * M_W / δ) * (p x' * |v x' - u x'|) := by ring
    have hdiff_sum : (∑ x' : S, p x' * W x' (u x')) - ∑ x' : S, p x' * W x' (v x') ≤
        2 / 3 * ε := by
      calc (∑ x' : S, p x' * W x' (u x')) - ∑ x' : S, p x' * W x' (v x')
          = ∑ x' : S, p x' * (W x' (u x') - W x' (v x')) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x' _ ↦ by ring
        _ ≤ ∑ x' : S, (p x' * (ε / 3) + (2 * M_W / δ) * (p x' * |v x' - u x'|)) :=
            Finset.sum_le_sum fun x' _ ↦ hterm x'
        _ = (∑ x' : S, p x') * (ε / 3) + (2 * M_W / δ) * ∑ x' : S, p x' * |v x' - u x'| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 1 * (ε / 3) + (2 * M_W / δ) * |y₁ - y₂| := by
            rw [hp.sum_eq_one]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL1 (by positivity))
        _ ≤ 1 * (ε / 3) + (2 * M_W / δ) * (ε * δ / (6 * M_W)) := by
            have hle : |y₁ - y₂| ≤ ε * δ / (6 * M_W) := hdist.le.trans (min_le_right _ _)
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity))
        _ = 2 / 3 * ε := by
            have hM : M_W ≠ 0 := hM_W_pos.ne'
            have hd : δ ≠ 0 := hδ_pos.ne'
            field_simp; ring
    have hv_le : ∑ x' : S, p x' * W x' (v x') ≤ F y₂ := le_csSup hbdd ⟨v, hv, rfl⟩
    linarith
  refine ⟨η, hη_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 := hstep hy hy₀ hdist
  have h2 := hstep hy₀ hy (by rwa [abs_sub_comm])
  rw [abs_lt]; constructor <;> linarith

/-- Finite nonempty infimum of `ContinuousOn` functions is `ContinuousOn`. -/
theorem continuousOn_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) D) :
    ContinuousOn (fun y ↦ s.inf' hs (fun i ↦ g i y)) D := by
  classical
  have : Nonempty {i : ι // i ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  rw [Metric.continuousOn_iff]; intro y₀ hy₀ ε hε
  have hchoice : ∀ i : {i : ι // i ∈ s}, ∃ δ > 0,
      ∀ y ∈ D, dist y y₀ < δ → dist (g i.1 y) (g i.1 y₀) < ε := fun i ↦
    Metric.continuousOn_iff.mp (hg i.1 i.2) y₀ hy₀ ε hε
  choose δ hδ_pos hδ using hchoice
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  refine ⟨δ₀, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i,
    fun y hy hdist ↦ ?_⟩
  have hpt : ∀ i ∈ s, |g i y - g i y₀| < ε := fun i hi ↦ by
    simpa [Real.dist_eq] using hδ ⟨i, hi⟩ y hy
      (hdist.trans_le (Finset.inf'_le δ (Finset.mem_univ ⟨i, hi⟩)))
  obtain ⟨i₁, hi₁, hmin₁⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ g i y)
  obtain ⟨i₂, hi₂, hmin₂⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ g i y₀)
  rw [Real.dist_eq, abs_lt]; constructor
  · have h1 := Finset.inf'_le (fun i ↦ g i y₀) hi₁
    have h2 := (abs_lt.mp (hpt i₁ hi₁)).1
    linarith [hmin₁]
  · have h1 := Finset.inf'_le (fun i ↦ g i y) hi₂
    have h2 := (abs_lt.mp (hpt i₂ hi₂)).2
    linarith [hmin₂]

end WeightedBoxContinuity

section BellmanContinuityAndRegularity

/-- **Continuity of the perspective slice on $[0, B]$**: if $V(x, \cdot)$ is uniformly
bounded and continuous on $(0, B]$, then $u \mapsto \mathbf{1}_{u \ne 0} u V(x, u)$ is continuous
on $[0, B]$. -/
theorem continuousOn_perspective_of_bdd {B M : ℝ} {f : ℝ → ℝ}
    (hf_bdd : ∀ u ∈ Set.Ioc (0 : ℝ) B, |f u| ≤ M)
    (hf_cont : ContinuousOn f (Set.Ioc (0 : ℝ) B)) :
    ContinuousOn (fun u : ℝ ↦ if u = 0 then 0 else u * f u) (Set.Icc (0 : ℝ) B) := by
  let W : ℝ → ℝ := fun u ↦ if u = 0 then 0 else u * f u
  intro u₀ hu₀
  rcases hu₀.1.eq_or_lt with rfl | hu₀_pos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    let M₀ : ℝ := max M 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨ε / M₀, div_pos hε hM₀_pos, fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    rw [Real.dist_eq]; change |W u - W 0| < ε
    dsimp only [W]; simp only [↓reduceIte, sub_zero]
    by_cases hu0 : u = 0
    · simpa [hu0] using hε
    · simp only [hu0, ↓reduceIte]
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      calc |u * f u| = u * |f u| := by rw [abs_mul, abs_of_pos hu_pos]
        _ ≤ u * M₀ := mul_le_mul_of_nonneg_left
            ((hf_bdd u ⟨hu_pos, hu.2⟩).trans (le_max_left M 1)) hu_pos.le
        _ < (ε / M₀) * M₀ := by
            have hu_lt : u < ε / M₀ := by simpa [abs_of_pos hu_pos] using hdist
            exact mul_lt_mul_of_pos_right hu_lt hM₀_pos
        _ = ε := div_mul_cancel₀ _ hM₀_pos.ne'
  · have hmul : ContinuousOn (fun u : ℝ ↦ u * f u) (Set.Ioc (0 : ℝ) B) :=
      continuousOn_id.mul hf_cont
    have hc : ContinuousWithinAt (fun u : ℝ ↦ u * f u) (Set.Ioc (0 : ℝ) B) u₀ :=
      hmul u₀ ⟨hu₀_pos, hu₀.2⟩
    have hcW : ContinuousWithinAt W (Set.Ioc (0 : ℝ) B) u₀ := by
      refine hc.congr_of_eventuallyEq (Eventually.mono (self_mem_nhdsWithin) ?_) ?_
      · intro u hu; dsimp only [W]; simp only [hu.1.ne', ↓reduceIte]
      · dsimp only [W]; simp only [hu₀_pos.ne', ↓reduceIte]
    refine hcW.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hu₀_pos),
      self_mem_nhdsWithin] with u hu1 hu2
    exact ⟨hu1, hu2.2⟩

/-- Under `IsNCVaRInitValue B V`, the perspective slice
$u \mapsto \mathbf{1}_{u \ne 0} u V(x, u)$ is continuous on $[0, B]$ for every $x \in S$. -/
theorem IsNCVaRInitValue.continuousOn_perspective {S : Type*} {B : ℝ}
    {V : S → ℝ → ℝ} (hV : IsNCVaRInitValue B V) (x : S) :
    ContinuousOn (fun u : ℝ ↦ if u = 0 then 0 else u * V x u) (Set.Icc (0 : ℝ) B) := by
  obtain ⟨M, hM⟩ := hV.bdd
  exact continuousOn_perspective_of_bdd (fun u hu ↦ hM x u hu) (hV.continuousOn x)

/-- **Continuity of `normNCVaRBellmanActionVal` on $(0, 1]$**: if $1 \le \kappa(x, a)$ and $V$ is
uniformly bounded and continuous on $S \times (0, 1]$, then
$y \mapsto \mathrm{normNCVaRBellmanActionVal}\,P\,C\,\kappa\,\gamma\,V\,x\,y\,a$ is continuous
on $(0, 1]$. -/
theorem continuousOn_normNCVaRBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} (γ : ℝ)
    (x : S) (a : A) (hκ : 1 ≤ κ x a) {V : S → ℝ → ℝ}
    (hV_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V x' y'| ≤ M)
    (hV_cont : ∀ x' : S, ContinuousOn (V x') (Set.Ioc (0 : ℝ) 1)) :
    ContinuousOn (fun y : ℝ ↦ normNCVaRBellmanActionVal P C κ γ V x y a) (Set.Ioc (0 : ℝ) 1) := by
  rcases hV_bdd with ⟨M, hM⟩
  have hκ_pos : 0 < κ x a := zero_lt_one.trans_le hκ
  let p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  let W : S → ℝ → ℝ := fun x' u ↦ if u = 0 then 0 else u * V x' u
  have hW_cont : ∀ x' : S, ContinuousOn (W x') (Set.Icc (0 : ℝ) 1) := fun x' ↦
    continuousOn_perspective_of_bdd (fun u hu ↦ hM x' u hu) (hV_cont x')
  let F : ℝ → ℝ := fun z ↦ sSup ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
    weightedBoxConstraint p (fun _ ↦ 1) z)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := continuousOn_weightedBoxSup hp hW_cont
  let M₀ : ℝ := max M 0
  have hW_bdd : ∀ (x' : S), ∀ u ∈ Set.Icc (0 : ℝ) 1, W x' u ≤ M₀ := fun x' u hu ↦ by
    dsimp only [W]
    by_cases hu0 : u = 0
    · simp [hu0, M₀]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      simp only [hu0, ↓reduceIte]
      calc u * V x' u ≤ u * M₀ := mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans ((hM x' u ⟨hu_pos, hu.2⟩).trans (le_max_left M 0))) hu.1
        _ ≤ 1 * M₀ := mul_le_mul_of_nonneg_right hu.2 (le_max_right M 0)
        _ = M₀ := one_mul _
  have hF_eq : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      normNCVaRBellmanActionVal P C κ γ V x y a = C x a + γ * (F (y / κ x a) / (y / κ x a)) :=
    fun y hy ↦ by
      let z : ℝ := y / κ x a
      have hz_pos : 0 < z := div_pos hy.1 hκ_pos
      have hz_le : z ≤ 1 := (div_le_one hκ_pos).mpr (hy.2.trans hκ)
      have hset : ncvarXiSet y (κ x a) p = ncvarXiSet z 1 p := by
        ext ξ; simp only [ncvarXiSet_def, Set.mem_ofPred_eq, z, div_div_eq_mul_div, one_mul]
      have hfun : (fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (y * ξ x' / κ x a) * p x') =
          fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (z * ξ x') * p x' := by
        ext ξ; refine Finset.sum_congr rfl fun x' _ ↦ by rw [div_mul_eq_mul_div]
      have hne_xi : (ncvarXiSet z 1 p).Nonempty := (nonempty_ncvarXiSet_iff hz_pos hp).mpr hz_le
      have hne_box : (weightedBoxConstraint p (fun _ ↦ 1) z).Nonempty :=
        (nonempty_weightedBoxConstraint_iff hp (fun _ ↦ zero_le_one) z).mpr
          ⟨hz_pos.le, by simpa [hp.sum_eq_one] using hz_le⟩
      have hbdd_box : BddAbove ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
          weightedBoxConstraint p (fun _ ↦ 1) z) := by
        refine ⟨M₀, ?_⟩; rintro _ ⟨u, hu, rfl⟩
        have hu' := (mem_weightedBoxConstraint_iff p (fun _ ↦ 1) z u).mp hu
        calc ∑ x' : S, p x' * W x' (u x')
            ≤ ∑ x' : S, p x' * M₀ := Finset.sum_le_sum fun x' _ ↦
              mul_le_mul_of_nonneg_left (hW_bdd x' (u x') (hu'.1 x')) (hp.nonneg x')
          _ = M₀ := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
      let e := ncvarXiSetEquivWeightedBox hz_pos 1 p
      have hval : ∀ ξ : ncvarXiSet z 1 p,
          z * (∑ x' : S, ξ.1 x' * V x' (z * ξ.1 x') * p x') =
            ∑ x' : S, p x' * W x' ((e ξ).1 x') := fun ξ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
        dsimp only [W, e]; rw [ncvarXiSetEquivWeightedBox_apply]
        by_cases hξ0 : ξ.1 x' = 0
        · simp [hξ0]
        · simp only [mul_ne_zero hz_pos.ne' hξ0, ↓reduceIte]; ring
      have hbdd_xi : BddAbove ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (z * ξ x') * p x') ''
          ncvarXiSet z 1 p) := by
        obtain ⟨Mf, hMf⟩ := hbdd_box
        refine ⟨Mf / z, ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
        rw [le_div_iff₀' hz_pos, hval ⟨ξ, hξ⟩]
        exact hMf ⟨(e ⟨ξ, hξ⟩).1, (e ⟨ξ, hξ⟩).2, rfl⟩
      have hsup_eq : z * sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (z * ξ x') * p x') ''
          ncvarXiSet z 1 p) = F z := by
        refine le_antisymm ?_ ?_
        · rw [← le_div_iff₀' hz_pos]
          refine csSup_le (hne_xi.image _) ?_; rintro _ ⟨ξ, hξ, rfl⟩
          rw [le_div_iff₀' hz_pos, hval ⟨ξ, hξ⟩]
          exact le_csSup hbdd_box ⟨(e ⟨ξ, hξ⟩).1, (e ⟨ξ, hξ⟩).2, rfl⟩
        · refine csSup_le (hne_box.image _) ?_; rintro _ ⟨u, hu, rfl⟩
          let ξ := e.symm ⟨u, hu⟩
          have h1 := hval ξ; rw [e.apply_symm_apply] at h1
          dsimp only at h1 ⊢; rw [← h1]
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd_xi ⟨ξ.1, ξ.2, rfl⟩) hz_pos.le
      have hs : sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (z * ξ x') * p x') ''
          ncvarXiSet z 1 p) = F z / z :=
        (eq_div_iff hz_pos.ne').mpr (by rw [mul_comm]; exact hsup_eq)
      rw [normNCVaRBellmanActionVal_apply, hset, hfun, hs]
  have hcomp_cont : ContinuousOn (fun y : ℝ ↦ C x a + γ * (F (y / κ x a) / (y / κ x a)))
      (Set.Ioc (0 : ℝ) 1) := by
    have hmap : Set.MapsTo (fun y : ℝ ↦ y / κ x a) (Set.Ioc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
      fun y hy ↦ ⟨(div_pos hy.1 hκ_pos).le, (div_le_one hκ_pos).mpr (hy.2.trans hκ)⟩
    have hdiv_cont : ContinuousOn (fun y : ℝ ↦ y / κ x a) (Set.Ioc (0 : ℝ) 1) :=
      (continuous_id.div_const (κ x a)).continuousOn
    exact continuousOn_const.add (continuousOn_const.mul
      ((hF_cont.comp hdiv_cont hmap).div hdiv_cont
        fun y hy ↦ (div_pos hy.1 hκ_pos).ne'))
  exact hcomp_cont.congr fun y hy ↦ hF_eq y hy

/-- **Continuity of `normNCVaRBellmanOp` on $(0, 1]$**: if `IsDecisionDependentBudget κ Kmax`
and $V$ is uniformly bounded and continuous on $S \times (0, 1]$, then
$y \mapsto \mathrm{normNCVaRBellmanOp}\,P\,C\,\kappa\,\gamma\,V\,x\,y$ is continuous on $(0, 1]$. -/
theorem continuousOn_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax : ℝ}
    (hκ : IsDecisionDependentBudget κ Kmax) (γ : ℝ) (x : S) {V : S → ℝ → ℝ}
    (hV_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V x' y'| ≤ M)
    (hV_cont : ∀ x' : S, ContinuousOn (V x') (Set.Ioc (0 : ℝ) 1)) :
    ContinuousOn (fun y : ℝ ↦ normNCVaRBellmanOp P C κ γ V x y) (Set.Ioc (0 : ℝ) 1) := by
  have hcongr : (fun y : ℝ ↦ normNCVaRBellmanOp P C κ γ V x y) =
      fun y : ℝ ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ normNCVaRBellmanActionVal P C κ γ V x y a) := by
    ext y; exact normNCVaRBellmanOp_apply P C κ γ V x y
  rw [hcongr]
  exact continuousOn_finset_inf' Finset.univ_nonempty fun a _ ↦
    continuousOn_normNCVaRBellmanActionVal P C γ x a (hκ.one_le x a) hV_bdd hV_cont

/-- Uniform bound on `normNCVaRBellmanOp P C κ γ V` on $S \times (0, 1]$ given a uniform bound
$|V(x', y')| \le M$ on $S \times (0, 1]$. -/
theorem abs_normNCVaRBellmanOp_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ M : ℝ}
    (hγ : 0 ≤ γ) (hκ : IsDecisionDependentBudget κ Kmax) {V : S → ℝ → ℝ}
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V x' y'| ≤ M)
    (x : S) {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    |normNCVaRBellmanOp P C κ γ V x y| ≤
      (∑ x' : S, ∑ a' : A, |C x' a'|) + γ * max M 0 := by
  let V₀ : S → ℝ → ℝ := fun _ _ ↦ 0
  let B : ℝ := ∑ x' : S, ∑ a' : A, |C x' a'|
  have hC_le_B : ∀ x' a', |C x' a'| ≤ B := fun x' a' ↦
    (Finset.single_le_sum (f := fun a'' : A ↦ |C x' a''|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a')).trans
      (Finset.single_le_sum (f := fun x'' : S ↦ ∑ a'' : A, |C x'' a''|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x'))
  have h0 : |normNCVaRBellmanOp P C κ γ V₀ x y| ≤ B := by
    have hact : (fun a : A ↦ normNCVaRBellmanActionVal P C κ γ V₀ x y a) = fun a ↦ C x a := by
      ext a; rw [normNCVaRBellmanActionVal_apply]
      have hne : (ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)).Nonempty :=
        (nonempty_ncvarXiSet_iff hy.1 (P x a).isProbDist_toProbDist).mpr
          (hy.2.trans (hκ.one_le x a))
      have himg : ((fun ξ : S → ℝ ↦
          ∑ x' : S, ξ x' * V₀ x' (y * ξ x' / κ x a) * (P x a x').toReal) ''
            ncvarXiSet y (κ x a) (fun x' ↦ (P x a x').toReal)) = {0} := by
        ext val
        simp only [V₀, mul_zero, zero_mul, Finset.sum_const_zero, Set.mem_image,
          Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; obtain ⟨ξ, hξ⟩ := hne; exact ⟨ξ, hξ, rfl⟩⟩
      rw [himg, csSup_singleton, mul_zero, add_zero]
    rw [normNCVaRBellmanOp_apply, hact, abs_le]
    refine ⟨Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦
      by linarith [neg_le_abs (C x a), hC_le_B x a], ?_⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (Finset.inf'_le (fun a ↦ C x a) (Finset.mem_univ a₀)).trans
      ((le_abs_self (C x a₀)).trans (hC_le_B x a₀))
  have hdiff := abs_normNCVaRBellmanOp_sub_le (V₁ := V) (V₂ := V₀) P C κ hγ (le_max_right M 0)
    hy.1 (fun a ↦ hy.2.trans (hκ.one_le x a))
    (fun x' y' hy' ↦ by
      change |V x' y' - 0| ≤ max M 0
      rw [sub_zero]; exact (hV x' y' hy').trans (le_max_left M 0))
  have htri : |normNCVaRBellmanOp P C κ γ V x y| ≤
      |normNCVaRBellmanOp P C κ γ V x y - normNCVaRBellmanOp P C κ γ V₀ x y| +
        |normNCVaRBellmanOp P C κ γ V₀ x y| := by
    simpa [sub_add_cancel] using abs_add_le
      (normNCVaRBellmanOp P C κ γ V x y - normNCVaRBellmanOp P C κ γ V₀ x y)
      (normNCVaRBellmanOp P C κ γ V₀ x y)
  linarith

/-- **One-step preservation of Assumption 2 (`IsNCVaRInitValue 1`) by `normNCVaRBellmanOp`**:
when $0 \le \gamma$ and `IsDecisionDependentBudget κ Kmax`, if $V$ satisfies `IsNCVaRInitValue 1 V`,
then `normNCVaRBellmanOp P C κ γ V` also satisfies `IsNCVaRInitValue 1`. -/
theorem isNCVaRInitValue_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ : 0 ≤ γ) (hκ : IsDecisionDependentBudget κ Kmax) {V : S → ℝ → ℝ}
    (hV : IsNCVaRInitValue 1 V) :
    IsNCVaRInitValue 1 (normNCVaRBellmanOp P C κ γ V) := by
  obtain ⟨M, hM⟩ := hV.bdd
  refine isNCVaRInitValue_iff.mpr ⟨⟨(∑ x' : S, ∑ a' : A, |C x' a'|) + γ * max M 0,
      fun x y hy ↦ abs_normNCVaRBellmanOp_le P C hγ hκ hM x hy⟩,
    fun x ↦ continuousOn_normNCVaRBellmanOp P C hκ γ x ⟨M, hM⟩ (fun x' ↦ hV.continuousOn x'),
    fun x ↦ concaveOn_mul_normNCVaRBellmanOp P C hγ hκ x hV.concaveOn⟩

/-- **Multi-step preservation of `IsNCVaRInitValue 1` along value iteration**: for every
$t \in \mathbb{N}$, `(normNCVaRBellmanOp P C κ γ)^[t] V₀` satisfies `IsNCVaRInitValue 1`. -/
theorem isNCVaRInitValue_iterate_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ : 0 ≤ γ) (hκ : IsDecisionDependentBudget κ Kmax) {V₀ : S → ℝ → ℝ}
    (hV₀ : IsNCVaRInitValue 1 V₀) (t : ℕ) :
    IsNCVaRInitValue 1 ((normNCVaRBellmanOp P C κ γ)^[t] V₀) := by
  induction t with
  | zero => exact hV₀
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact isNCVaRInitValue_normNCVaRBellmanOp P C hγ hκ ih

/-- The zero initial value function $V_0 \equiv 0$ satisfies `IsNCVaRInitValue B`. -/
theorem isNCVaRInitValue_zero {S : Type*} (B : ℝ) :
    IsNCVaRInitValue B (fun (_ : S) (_ : ℝ) ↦ (0 : ℝ)) :=
  isNCVaRInitValue_iff.mpr ⟨⟨0, fun _ _ _ ↦ by simp⟩, fun _ ↦ continuousOn_const,
    fun _ ↦ ⟨convex_Icc 0 B, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩⟩

/-- Every finite-horizon recursion `dynamicNormNCVaRFinite P C κ γ t` satisfies Assumption 2
(`IsNCVaRInitValue 1`). -/
theorem isNCVaRInitValue_dynamicNormNCVaRFinite {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ}
    (hγ : 0 ≤ γ) (hκ : IsDecisionDependentBudget κ Kmax) (t : ℕ) :
    IsNCVaRInitValue 1 (dynamicNormNCVaRFinite P C κ γ t) := by
  have heq : dynamicNormNCVaRFinite P C κ γ t =
      (normNCVaRBellmanOp P C κ γ)^[t] (fun _ _ ↦ 0) := by
    induction t with
    | zero => ext x y; simp
    | succ t ih => ext x y; rw [dynamicNormNCVaRFinite_succ, Function.iterate_succ_apply', ih]
  rw [heq]
  exact isNCVaRInitValue_iterate_normNCVaRBellmanOp P C hγ hκ (isNCVaRInitValue_zero 1) t

/-- **Uniform-limit preservation of `ContinuousOn`**: if each $f_t$ is continuous on $s$ and
$f_t \to g$ uniformly on $s$, then $g$ is continuous on $s$. -/
theorem continuousOn_of_tendsto_uniform {s : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ t : ℕ, ContinuousOn (f t) s)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ t ≥ N, ∀ y ∈ s, |f t y - g y| ≤ ε) :
    ContinuousOn g s := by
  rw [Metric.continuousOn_iff]; intro y₀ hy₀ ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 4) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hf N) y₀ hy₀ (ε / 4) (by linarith)
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 : |g y - f N y| ≤ ε / 4 := by rw [abs_sub_comm]; exact hN N le_rfl y hy
  have h2 : |f N y - f N y₀| < ε / 4 := by simpa [Real.dist_eq] using hδ y hy hdist
  have h3 : |f N y₀ - g y₀| ≤ ε / 4 := hN N le_rfl y₀ hy₀
  have htri : |g y - g y₀| ≤ |g y - f N y| + |f N y - f N y₀| + |f N y₀ - g y₀| := by
    calc |g y - g y₀| = |(g y - f N y) + ((f N y - f N y₀) + (f N y₀ - g y₀))| := by ring_nf
      _ ≤ |g y - f N y| + |(f N y - f N y₀) + (f N y₀ - g y₀)| := abs_add_le _ _
      _ ≤ |g y - f N y| + (|f N y - f N y₀| + |f N y₀ - g y₀|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = |g y - f N y| + |f N y - f N y₀| + |f N y₀ - g y₀| := by ring
  linarith

/-- **Pointwise-limit preservation of `ConcaveOn`**: if $D \subseteq \mathbb{R}$ is convex and
each $f_t$ is concave on $D$ and converges pointwise on $D$ to $g$, then $g$ is concave on $D$. -/
theorem concaveOn_of_tendsto {D : Set ℝ} (hD : Convex ℝ D) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ t : ℕ, ConcaveOn ℝ D (f t))
    (htend : ∀ y ∈ D, Tendsto (fun t : ℕ ↦ f t y) atTop (nhds (g y))) :
    ConcaveOn ℝ D g := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hLHS : Tendsto (fun t : ℕ ↦ a * f t x + b * f t y) atTop
      (nhds (a * g x + b * g y)) :=
    ((htend x hx).const_mul a).add ((htend y hy).const_mul b)
  have hRHS : Tendsto (fun t : ℕ ↦ f t (a * x + b * y)) atTop
      (nhds (g (a * x + b * y))) :=
    htend (a * x + b * y) (hD hx hy ha hb hab)
  exact le_of_tendsto_of_tendsto' hLHS hRHS fun t ↦ by
    have ht := (hf t).2 hx hy ha hb hab
    simpa only [smul_eq_mul] using ht

/-- **Uniform-limit preservation of `IsNCVaRInitValue B`**: if $V_t \to V^*$ uniformly on
$S \times (0, B]$ and each $V_t$ satisfies `IsNCVaRInitValue B`, while $V^*$ is uniformly
bounded on $S \times (0, B]$, then $V^*$ satisfies `IsNCVaRInitValue B`. -/
theorem isNCVaRInitValue_of_tendsto_uniform {S : Type*} {B : ℝ}
    {V : ℕ → S → ℝ → ℝ} {Vstar : S → ℝ → ℝ}
    (hV : ∀ t : ℕ, IsNCVaRInitValue B (V t))
    (hVstar_bdd : ∃ M : ℝ, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) B, |Vstar x y| ≤ M)
    (hunif : ∀ ε > 0, ∃ N : ℕ,
      ∀ t ≥ N, ∀ x : S, ∀ y ∈ Set.Ioc (0 : ℝ) B, |V t x y - Vstar x y| ≤ ε) :
    IsNCVaRInitValue B Vstar := by
  refine isNCVaRInitValue_iff.mpr ⟨hVstar_bdd, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact continuousOn_of_tendsto_uniform (fun t ↦ (hV t).continuousOn x)
      fun ε hε ↦ by obtain ⟨N, hN⟩ := hunif ε hε; exact ⟨N, fun t ht y hy ↦ hN t ht x y hy⟩
  · refine concaveOn_of_tendsto (convex_Icc 0 B) (fun t ↦ (hV t).concaveOn x) fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp
    · simp only [hy_pos.ne', ↓reduceIte]
      have htendV : Tendsto (fun t : ℕ ↦ V t x y) atTop (nhds (Vstar x y)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
        refine ⟨N, fun t ht ↦ ?_⟩
        rw [Real.dist_eq]
        exact (hN t ht x y ⟨hy_pos, hy.2⟩).trans_lt (half_lt_self hε)
      exact htendV.const_mul y

end BellmanContinuityAndRegularity

end Papers.arxiv_2405_01718
