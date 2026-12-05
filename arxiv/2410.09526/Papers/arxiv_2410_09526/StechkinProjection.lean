module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v1), https://arxiv.org/abs/2410.09526v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2410_09526.MainResult
public import Papers.arxiv_2410_09526.StechkinPerturbation

import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Generic Well-Posedness of Renormed Metric Projections (`arXiv:2410.09526`)

Derivation of the Stečkin-type generic renormed metric-projection theorem on complete real normed
spaces from the parametric variational framework, together with concrete intended-domain
instantiations on the infinite-dimensional separable Banach space `ℓ¹(ℕ)`
(`lp (fun _ : ℕ ↦ ℝ) 1`), following Hristina Topalova and Nadia Zlateva,
*Generic continuity of the perturbed minima of certain parametric optimization problems*
(`arXiv:2410.09526v1`):

- **Residual bounded-seminorm and arbitrarily close equivalent-norm metric projections**: for any
  nonempty, closed, convex, bounded subset `M` of a Banach space `E`, any countable dense set
  `W ⊆ E`, any equivalent norm `ν₀ ∈ equivNorms E`, and any `ε > 0`, there exist an equivalent norm
  `ν ∈ equivNorms E` within distance `ε` of `ν₀`, a dense `G_δ` superset `V ⊇ W`, and a map
  `proj : E → M` such that at every `p ∈ V` the minimization of `x ↦ ν (p - x)` over `M` is
  well-posed (attains a strong minimum at `proj p`), `metricProjSet ν M p = {(proj p).1}`, and
  `proj` is continuous on `V` both in the ambient norm and with respect to `ν`
  (`exists_dense_isGδ_boundedSeminorm_wellPosed_metricProj`,
  `exists_equivNorm_dense_isGδ_wellPosed_metricProj`,
  `exists_equivNorm_dense_isGδ_wellPosed_metricProj_of_separableSpace`,
  `exists_equivNorm_wellPosed_metricProj_on_countable`).
- **Infinite-dimensional `ℓ¹(ℕ)` instantiation**: verification that `lp (fun _ : ℕ ↦ ℝ) 1` is
  separable and infinite-dimensional (`separableSpace_lpOneNat`, `not_finiteDimensional_lpOneNat`),
  construction of the nonempty, closed, convex, bounded shifted closed unit ball
  `lpOneShiftedBall` avoiding the origin, and unconditional instantiation of the Stečkin
  perturbation space and renormed well-posed metric projection on `lp (fun _ : ℕ ↦ ℝ) 1`
  (`lpOneShiftedBall`, `isPerturbationSpace_lpOneShiftedBall`,
  `exists_lpOne_equivNorm_dense_isGδ_wellPosed_metricProj`,
  `exists_lpOne_countable_dense_and_equivNorm_wellPosed_metricProj`).

## Main declarations

- `Papers.arxiv_2410_09526.exists_dense_isGδ_boundedSeminorm_wellPosed_metricProj`
- `Papers.arxiv_2410_09526.exists_equivNorm_dense_isGδ_wellPosed_metricProj`
- `exists_equivNorm_dense_isGδ_wellPosed_metricProj_of_separableSpace`
- `Papers.arxiv_2410_09526.exists_equivNorm_wellPosed_metricProj_on_countable`
- `Papers.arxiv_2410_09526.separableSpace_lpOneNat`,
  `Papers.arxiv_2410_09526.not_finiteDimensional_lpOneNat`
- `Papers.arxiv_2410_09526.lpOneShiftedBall`,
  `Papers.arxiv_2410_09526.lpOneShiftedBall_def`,
  `Papers.arxiv_2410_09526.lpOneShiftedBall_nonempty`,
  `Papers.arxiv_2410_09526.isClosed_lpOneShiftedBall`,
  `Papers.arxiv_2410_09526.convex_lpOneShiftedBall`,
  `Papers.arxiv_2410_09526.isBounded_lpOneShiftedBall`,
  `Papers.arxiv_2410_09526.zero_notMem_lpOneShiftedBall`,
  `Papers.arxiv_2410_09526.metricDist_zero_lpOneShiftedBall_pos`
- `Papers.arxiv_2410_09526.isPerturbationSpace_lpOneShiftedBall`
- `Papers.arxiv_2410_09526.exists_lpOne_equivNorm_dense_isGδ_wellPosed_metricProj`,
  `exists_lpOne_countable_dense_and_equivNorm_wellPosed_metricProj`

## Source correspondence

- `intro-a.tex`: Stečkin-like generic well-posedness and continuity
  of renormed metric projections (`\label{thm:stech}`, lines 172–182), including
  continuity along a prescribed countable dense set `W` and application to separable Banach spaces
  without uniformly convex renormings such as `ℓ¹(ℕ)` (line 182).
- `stech-a.tex`: Section 5 (`\label{sec:stech}`, lines 137–158),
  derivation of `\label{thm:stech}` from `\label{pro:stech-ps}`, and
  `\label{lem:N0-open}`.

## Formalization Notes

- None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2410_09526

/-! ### 1. Generic Well-Posedness of Renormed Metric Projections -/

section StechkinProjection

/-- For any nonempty, closed, convex, and bounded subset `M` of a real Banach space `E` and any
countable dense subset `W ⊆ E`, there exists a dense `G_δ` subset `G_set` of `BoundedSeminorm E`
such that every `ν ∈ G_set` admits a dense `G_δ` superset `V ⊇ W` and a map `proj : E → M`
attaining the strong minimum of `x ↦ ν (p - x.1)` on `M` for all `p ∈ V`, with single-valued metric
projection `{(proj p).1}` and continuity of `proj`, `(proj ·).1`, and `metricDist ν · M` on `V`. -/
theorem exists_dense_isGδ_boundedSeminorm_wellPosed_metricProj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : Set E} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M)
    {W : Set E} (hW_count : W.Countable) (hW_dense : Dense W) :
    ∃ G_set : Set (BoundedSeminorm E), IsGδ G_set ∧ Dense G_set ∧
      ∀ ν ∈ G_set, ∃ V : Set E, IsGδ V ∧ Dense V ∧ W ⊆ V ∧
        ∃ proj : E → M,
          (∀ p ∈ V, IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) (proj p)) ∧
          (∀ p ∈ V, ν (p - (proj p).1) = metricDist ν p M) ∧
          (∀ p ∈ V, metricProjSet ν M p = {(proj p).1}) ∧
          (∀ p ∈ V, ∀ u : ℕ → E, (∀ n, u n ∈ M) →
            Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p M)) →
              Tendsto u atTop (𝓝 (proj p).1) ∧
                Tendsto (fun n ↦ ν (u n - (proj p).1)) atTop (𝓝 0)) ∧
          ContinuousOn proj V ∧
          ContinuousOn (fun p ↦ (proj p).1) V ∧
          ContinuousOn (fun p ↦ metricDist ν p M) V := by
  have : Nonempty M := hM_ne.to_subtype
  have : CompleteSpace M := hM_closed.completeSpace_coe
  obtain ⟨G_set, hG_gδ, hG_dense, hmain⟩ :=
    exists_dense_isGδ_parametric_strongMin
      (P := E) (X := M) (G := BoundedSeminorm E)
      (f := fun _ _ ↦ (0 : EReal)) (eval := stechkinEval M)
      (fun _ ↦ isProperBddBelow_const_zero)
      (fun _ ↦ lowerSemicontinuous_const)
      (isUniformlyEpiContinuous_const (fun _ : M ↦ (0 : EReal)))
      (isPerturbationSpace_stechkinEval hM_ne hM_closed hM_conv hM_bdd)
      hW_count hW_dense
  refine ⟨G_set, hG_gδ, hG_dense, fun ν hν ↦ ?_⟩
  obtain ⟨V, hV_gδ, hV_dense, hWV, proj, hmin₀, _, _, hcont_proj, _, _, hcont_eval⟩ := hmain ν hν
  have hmin : ∀ p ∈ V, IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) (proj p) :=
    fun p hp ↦ isStrongMin_zero_add_stechkinEval_iff.mp (hmin₀ p hp)
  have hdist : ∀ p ∈ V, ν (p - (proj p).1) = metricDist ν p M :=
    fun p hp ↦ (hmin p hp).eq_metricDist
  have hcont_val : ContinuousOn (fun p ↦ (proj p).1) V :=
    continuous_subtype_val.comp_continuousOn hcont_proj
  have hcont_mdist : ContinuousOn (fun p ↦ metricDist ν p M) V :=
    hcont_eval.congr fun p hp ↦ (hdist p hp).symm.trans (stechkinEval_apply M ν p (proj p)).symm
  exact ⟨V, hV_gδ, hV_dense, hWV, proj, hmin, hdist,
    fun p hp ↦ (hmin p hp).metricProjSet_eq_singleton,
    fun p hp u huM hu_min ↦
      ⟨(hmin p hp).tendsto_of_tendsto_metricDist huM hu_min,
        (hmin p hp).tendsto_seminorm_sub_of_tendsto_metricDist huM hu_min⟩,
    hcont_proj, hcont_val, hcont_mdist⟩

/-- Stečkin-type generic well-posedness of renormed metric projections: given a nonempty, closed,
convex, bounded subset `M` of a real Banach space `E`, a countable dense subset `W ⊆ E`, an
equivalent norm `ν₀ ∈ equivNorms E`, and `ε > 0`, there exist an equivalent norm `ν ∈ equivNorms E`
with `dist ν ν₀ < ε`, a dense `G_δ` subset `V ⊆ E` containing `W`, and a map `proj : E → M` such
that for every `p ∈ V`, `x ↦ ν (p - x.1)` attains a strong minimum on `M` at `proj p`,
`metricProjSet ν M p = {(proj p).1}`, every `ν`-minimizing sequence in `M` converges to
`(proj p).1`, and `proj` is continuous on `V` both in the ambient norm and with respect to `ν`. -/
theorem exists_equivNorm_dense_isGδ_wellPosed_metricProj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : Set E} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M)
    {W : Set E} (hW_count : W.Countable) (hW_dense : Dense W)
    {ν₀ : BoundedSeminorm E} (hν₀ : ν₀ ∈ equivNorms E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ equivNorms E, dist ν ν₀ < ε ∧
      ∃ V : Set E, IsGδ V ∧ Dense V ∧ W ⊆ V ∧
        ∃ proj : E → M,
          (∀ p ∈ V, IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) (proj p)) ∧
          (∀ p ∈ V, ν (p - (proj p).1) = metricDist ν p M) ∧
          (∀ p ∈ V, metricProjSet ν M p = {(proj p).1}) ∧
          (∀ p ∈ V, ∀ u : ℕ → E, (∀ n, u n ∈ M) →
            Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p M)) →
              Tendsto u atTop (𝓝 (proj p).1) ∧
                Tendsto (fun n ↦ ν (u n - (proj p).1)) atTop (𝓝 0)) ∧
          ContinuousOn proj V ∧
          ContinuousOn (fun p ↦ (proj p).1) V ∧
          (∀ p ∈ V, ∀ η > 0, ∃ δ > 0, ∀ q ∈ V, ν (q - p) < δ →
            ν ((proj q).1 - (proj p).1) < η) := by
  obtain ⟨G_set, _, hG_dense, hG_proj⟩ :=
    exists_dense_isGδ_boundedSeminorm_wellPosed_metricProj
      hM_ne hM_closed hM_conv hM_bdd hW_count hW_dense
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_equivNorms ν₀ hν₀
  obtain ⟨ν, hν_ball, hν_G⟩ := Metric.dense_iff.mp hG_dense ν₀ (min ε r₀) (lt_min hε hr₀)
  rw [Metric.mem_ball, lt_min_iff] at hν_ball
  have hν_equiv : ν ∈ equivNorms E := hball_sub (Metric.mem_ball.mpr hν_ball.2)
  obtain ⟨V, hV_gδ, hV_dense, hWV, proj, hmin, hdist, hproj_set, htendsto,
    hcont_proj, hcont_val, _⟩ := hG_proj ν hν_G
  obtain ⟨a, b, ha, hb, hab⟩ := mem_equivNorms_iff.mp hν_equiv
  have hcont_ν : ∀ p ∈ V, ∀ η > 0, ∃ δ > 0, ∀ q ∈ V, ν (q - p) < δ →
      ν ((proj q).1 - (proj p).1) < η := by
    intro p hp η hη
    obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ :=
      Metric.continuousOn_iff.mp hcont_val p hp (η / b) (div_pos hη hb)
    refine ⟨a * δ₀, mul_pos ha hδ₀, fun q hqV hq_lt ↦ ?_⟩
    have hqp_norm : dist q p < δ₀ := by
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left ((hab (q - p)).1.trans_lt hq_lt) ha.le
    have hproj_norm : ‖(proj q).1 - (proj p).1‖ < η / b := by
      rw [← dist_eq_norm]
      exact hδ₀_cont q hqV hqp_norm
    calc
      ν ((proj q).1 - (proj p).1) ≤ b * ‖(proj q).1 - (proj p).1‖ :=
        (hab ((proj q).1 - (proj p).1)).2
      _ < b * (η / b) := mul_lt_mul_of_pos_left hproj_norm hb
      _ = η := mul_div_cancel₀ η hb.ne'
  exact ⟨ν, hν_equiv, hν_ball.1, V, hV_gδ, hV_dense, hWV, proj,
    hmin, hdist, hproj_set, htendsto, hcont_proj, hcont_val, hcont_ν⟩

/-- Separable Banach space corollary of `exists_equivNorm_dense_isGδ_wellPosed_metricProj`: on a
separable real Banach space `E`, for every nonempty, closed, convex, bounded set `M ⊆ E`, every
equivalent norm `ν₀ ∈ equivNorms E`, and every `ε > 0`, there exist an equivalent norm
`ν ∈ equivNorms E` within distance `ε` of `ν₀`, a dense `G_δ` set `V ⊆ E`, and a single-valued
continuous well-posed metric projection `proj : E → M` on `V`. -/
theorem exists_equivNorm_dense_isGδ_wellPosed_metricProj_of_separableSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {M : Set E} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M)
    {ν₀ : BoundedSeminorm E} (hν₀ : ν₀ ∈ equivNorms E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ equivNorms E, dist ν ν₀ < ε ∧
      ∃ V : Set E, IsGδ V ∧ Dense V ∧
        ∃ proj : E → M,
          (∀ p ∈ V, IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) (proj p)) ∧
          (∀ p ∈ V, ν (p - (proj p).1) = metricDist ν p M) ∧
          (∀ p ∈ V, metricProjSet ν M p = {(proj p).1}) ∧
          (∀ p ∈ V, ∀ u : ℕ → E, (∀ n, u n ∈ M) →
            Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p M)) →
              Tendsto u atTop (𝓝 (proj p).1) ∧
                Tendsto (fun n ↦ ν (u n - (proj p).1)) atTop (𝓝 0)) ∧
          ContinuousOn proj V ∧
          ContinuousOn (fun p ↦ (proj p).1) V ∧
          (∀ p ∈ V, ∀ η > 0, ∃ δ > 0, ∀ q ∈ V, ν (q - p) < δ →
            ν ((proj q).1 - (proj p).1) < η) := by
  obtain ⟨W, hW_count, hW_dense⟩ := TopologicalSpace.exists_countable_dense E
  obtain ⟨ν, hν, hdist, V, hV_gδ, hV_dense, _, proj, hproj⟩ :=
    exists_equivNorm_dense_isGδ_wellPosed_metricProj
      hM_ne hM_closed hM_conv hM_bdd hW_count hW_dense hν₀ hε
  exact ⟨ν, hν, hdist, V, hV_gδ, hV_dense, proj, hproj⟩

/-- Direct countable-subset specialization of `exists_equivNorm_dense_isGδ_wellPosed_metricProj`:
fixing in advance a countable dense subset `W ⊆ E`, there exists an `ε`-close equivalent norm
`ν ∈ equivNorms E` to `ν₀` whose metric projection onto `M` is well-posed, single-valued, and
continuous along `W`. -/
theorem exists_equivNorm_wellPosed_metricProj_on_countable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : Set E} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M)
    {W : Set E} (hW_count : W.Countable) (hW_dense : Dense W)
    {ν₀ : BoundedSeminorm E} (hν₀ : ν₀ ∈ equivNorms E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ equivNorms E, dist ν ν₀ < ε ∧
      ∃ proj : E → M,
        (∀ p ∈ W, IsStrongMin (fun x : M ↦ (ν (p - x.1) : EReal)) (proj p)) ∧
        (∀ p ∈ W, ν (p - (proj p).1) = metricDist ν p M) ∧
        (∀ p ∈ W, metricProjSet ν M p = {(proj p).1}) ∧
        (∀ p ∈ W, ∀ u : ℕ → E, (∀ n, u n ∈ M) →
          Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p M)) →
            Tendsto u atTop (𝓝 (proj p).1) ∧
              Tendsto (fun n ↦ ν (u n - (proj p).1)) atTop (𝓝 0)) ∧
        ContinuousOn proj W ∧
        ContinuousOn (fun p ↦ (proj p).1) W ∧
        (∀ p ∈ W, ∀ η > 0, ∃ δ > 0, ∀ q ∈ W, ν (q - p) < δ →
          ν ((proj q).1 - (proj p).1) < η) := by
  obtain ⟨ν, hν, hdist_ν, V, _, _, hWV, proj,
    hmin, hdist, hproj_set, htendsto, hcont_proj, hcont_val, hcont_ν⟩ :=
    exists_equivNorm_dense_isGδ_wellPosed_metricProj
      hM_ne hM_closed hM_conv hM_bdd hW_count hW_dense hν₀ hε
  refine ⟨ν, hν, hdist_ν, proj,
    fun p hp ↦ hmin p (hWV hp),
    fun p hp ↦ hdist p (hWV hp),
    fun p hp ↦ hproj_set p (hWV hp),
    fun p hp ↦ htendsto p (hWV hp),
    hcont_proj.mono hWV,
    hcont_val.mono hWV,
    fun p hp η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_cont⟩ := hcont_ν p (hWV hp) η hη
  exact ⟨δ, hδ, fun q hqW hq_lt ↦ hδ_cont q (hWV hqW) hq_lt⟩

end StechkinProjection

/-! ### 2. Infinite-Dimensional `ℓ¹(ℕ)` Intended-Domain Instantiation -/

section LpOneInstantiation

/-- The real sequence space `ℓ¹(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 1`) is separable. -/
theorem separableSpace_lpOneNat :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
  lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 1) ENNReal.one_ne_top

/-- The real sequence space `ℓ¹(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 1`) is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lpOneNat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hfd
  have : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := hfd
  have : Finite ℕ := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 1)).finite
  exact _root_.not_finite ℕ

/-- Concrete closed, convex, bounded target set in `ℓ¹(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 1`): the closed
unit ball centered at `2 e₀ = lp.single 1 0 2`, strictly separated from the origin. -/
noncomputable def lpOneShiftedBall : Set (lp (fun _ : ℕ ↦ ℝ) 1) :=
  Metric.closedBall (lp.single 1 (0 : ℕ) (2 : ℝ)) 1

/-- Unfolding characterization of `lpOneShiftedBall`. -/
theorem lpOneShiftedBall_def :
    lpOneShiftedBall = Metric.closedBall (lp.single 1 (0 : ℕ) (2 : ℝ)) 1 := by
  rfl

/-- `lpOneShiftedBall` is nonempty, witnessed by its center `lp.single 1 0 2`. -/
theorem lpOneShiftedBall_nonempty : lpOneShiftedBall.Nonempty := by
  rw [lpOneShiftedBall_def]
  exact ⟨lp.single 1 (0 : ℕ) (2 : ℝ), Metric.mem_closedBall_self zero_le_one⟩

/-- `lpOneShiftedBall` is closed in `lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem isClosed_lpOneShiftedBall : IsClosed lpOneShiftedBall := by
  rw [lpOneShiftedBall_def]
  exact Metric.isClosed_closedBall

/-- `lpOneShiftedBall` is convex over `ℝ`. -/
theorem convex_lpOneShiftedBall : Convex ℝ lpOneShiftedBall := by
  rw [lpOneShiftedBall_def]
  exact convex_closedBall _ 1

/-- `lpOneShiftedBall` is metrically bounded in `lp (fun _ : ℕ ↦ ℝ) 1`. -/
theorem isBounded_lpOneShiftedBall : Bornology.IsBounded lpOneShiftedBall := by
  rw [lpOneShiftedBall_def]
  exact Metric.isBounded_closedBall

/-- The origin `0` of `lp (fun _ : ℕ ↦ ℝ) 1` does not belong to `lpOneShiftedBall`. -/
theorem zero_notMem_lpOneShiftedBall :
    (0 : lp (fun _ : ℕ ↦ ℝ) 1) ∉ lpOneShiftedBall := by
  rw [lpOneShiftedBall_def, Metric.mem_closedBall, dist_zero_left,
    lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_one 0 2]
  norm_num

/-- For every equivalent norm `ν ∈ equivNorms (lp (fun _ : ℕ ↦ ℝ) 1)`, the origin lies at strictly
positive `ν`-distance from `lpOneShiftedBall`. -/
theorem metricDist_zero_lpOneShiftedBall_pos
    {ν : BoundedSeminorm (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hν : ν ∈ equivNorms (lp (fun _ : ℕ ↦ ℝ) 1)) :
    0 < metricDist ν 0 lpOneShiftedBall := by
  have heq : metricDist ν 0 lpOneShiftedBall = sInf (ν '' lpOneShiftedBall) := by
    rw [metricDist_def]
    congr 1
    ext r
    simp only [mem_image, zero_sub, map_neg_eq_map]
  rw [heq]
  exact sInf_image_pos_of_mem_equivNorms lpOneShiftedBall_nonempty
    isClosed_lpOneShiftedBall zero_notMem_lpOneShiftedBall hν

/-- Concrete Stečkin perturbation-space instantiation on `ℓ¹(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 1`) for the
shifted closed unit ball `lpOneShiftedBall`. -/
theorem isPerturbationSpace_lpOneShiftedBall :
    IsPerturbationSpace
      (fun (_ : lp (fun _ : ℕ ↦ ℝ) 1) (_ : lpOneShiftedBall) ↦ (0 : EReal))
      (stechkinEval lpOneShiftedBall) :=
  isPerturbationSpace_stechkinEval lpOneShiftedBall_nonempty isClosed_lpOneShiftedBall
    convex_lpOneShiftedBall isBounded_lpOneShiftedBall

/-- Concrete `ℓ¹(ℕ)` renormed metric-projection theorem for a prescribed countable dense set
`W ⊆ lp (fun _ : ℕ ↦ ℝ) 1`: for any `ε > 0`, there exist an equivalent norm `ν` on `ℓ¹(ℕ)` within
distance `ε` of the canonical `ℓ¹` norm `normBoundedSeminorm _`, a dense `G_δ` superset `V ⊇ W`,
and a continuous single-valued well-posed metric projection onto `lpOneShiftedBall` along `V`. -/
theorem exists_lpOne_equivNorm_dense_isGδ_wellPosed_metricProj
    {W : Set (lp (fun _ : ℕ ↦ ℝ) 1)} (hW_count : W.Countable) (hW_dense : Dense W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ equivNorms (lp (fun _ : ℕ ↦ ℝ) 1),
      dist ν (normBoundedSeminorm (lp (fun _ : ℕ ↦ ℝ) 1)) < ε ∧
      ∃ V : Set (lp (fun _ : ℕ ↦ ℝ) 1), IsGδ V ∧ Dense V ∧ W ⊆ V ∧
        ∃ proj : lp (fun _ : ℕ ↦ ℝ) 1 → lpOneShiftedBall,
          (∀ p ∈ V, IsStrongMin (fun x : lpOneShiftedBall ↦ (ν (p - x.1) : EReal)) (proj p)) ∧
          (∀ p ∈ V, ν (p - (proj p).1) = metricDist ν p lpOneShiftedBall) ∧
          (∀ p ∈ V, metricProjSet ν lpOneShiftedBall p = {(proj p).1}) ∧
          (∀ p ∈ V, ∀ u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1, (∀ n, u n ∈ lpOneShiftedBall) →
            Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p lpOneShiftedBall)) →
              Tendsto u atTop (𝓝 (proj p).1) ∧
                Tendsto (fun n ↦ ν (u n - (proj p).1)) atTop (𝓝 0)) ∧
          ContinuousOn proj V ∧
          ContinuousOn (fun p ↦ (proj p).1) V ∧
          (∀ p ∈ V, ∀ η > 0, ∃ δ > 0, ∀ q ∈ V, ν (q - p) < δ →
            ν ((proj q).1 - (proj p).1) < η) :=
  exists_equivNorm_dense_isGδ_wellPosed_metricProj
    lpOneShiftedBall_nonempty isClosed_lpOneShiftedBall
    convex_lpOneShiftedBall isBounded_lpOneShiftedBall
    hW_count hW_dense normBoundedSeminorm_mem_equivNorms hε

/-- Unconditional `ℓ¹(ℕ)` intended-domain witness: for every `ε > 0`, `lp (fun _ : ℕ ↦ ℝ) 1` admits
a countable dense subset `W`, an equivalent norm `ν` within distance `ε` of the canonical `ℓ¹` norm
`normBoundedSeminorm _`, a dense `G_δ` superset `V ⊇ W`, and a continuous single-valued well-posed
metric projection `proj : lp (fun _ : ℕ ↦ ℝ) 1 → lpOneShiftedBall` along `V`. -/
theorem exists_lpOne_countable_dense_and_equivNorm_wellPosed_metricProj
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set (lp (fun _ : ℕ ↦ ℝ) 1), W.Countable ∧ Dense W ∧
      ∃ ν ∈ equivNorms (lp (fun _ : ℕ ↦ ℝ) 1),
        dist ν (normBoundedSeminorm (lp (fun _ : ℕ ↦ ℝ) 1)) < ε ∧
        ∃ V : Set (lp (fun _ : ℕ ↦ ℝ) 1), IsGδ V ∧ Dense V ∧ W ⊆ V ∧
          ∃ proj : lp (fun _ : ℕ ↦ ℝ) 1 → lpOneShiftedBall,
            (∀ p ∈ V, IsStrongMin (fun x : lpOneShiftedBall ↦ (ν (p - x.1) : EReal)) (proj p)) ∧
            (∀ p ∈ V, ν (p - (proj p).1) = metricDist ν p lpOneShiftedBall) ∧
            (∀ p ∈ V, metricProjSet ν lpOneShiftedBall p = {(proj p).1}) ∧
            (∀ p ∈ V, ∀ u : ℕ → lp (fun _ : ℕ ↦ ℝ) 1, (∀ n, u n ∈ lpOneShiftedBall) →
              Tendsto (fun n ↦ ν (p - u n)) atTop (𝓝 (metricDist ν p lpOneShiftedBall)) →
                Tendsto u atTop (𝓝 (proj p).1) ∧
                  Tendsto (fun n ↦ ν (u n - (proj p).1)) atTop (𝓝 0)) ∧
            ContinuousOn proj V ∧
            ContinuousOn (fun p ↦ (proj p).1) V ∧
            (∀ p ∈ V, ∀ η > 0, ∃ δ > 0, ∀ q ∈ V, ν (q - p) < δ →
              ν ((proj q).1 - (proj p).1) < η) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := separableSpace_lpOneNat
  obtain ⟨W, hW_count, hW_dense⟩ := TopologicalSpace.exists_countable_dense (lp (fun _ : ℕ ↦ ℝ) 1)
  exact ⟨W, hW_count, hW_dense,
    exists_lpOne_equivNorm_dense_isGδ_wellPosed_metricProj hW_count hW_dense hε⟩

end LpOneInstantiation

end Papers.arxiv_2410_09526
