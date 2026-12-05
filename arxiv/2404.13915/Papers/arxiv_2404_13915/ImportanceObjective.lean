module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu,
   and Takeshi Hatanaka, "Angle-Aware Coverage with Camera Rotational Motion Control",
   arXiv:2404.13915 (v1), https://arxiv.org/abs/2404.13915. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13915.Geometry

/-!
# Importance Index Dynamics, Coverage Objective, and Voronoi-Like Decomposition

Formalization under standard Lean axioms of the multi-drone importance-index update law, global
coverage objective, asymptotic and finite-horizon task-completion bounds, and Voronoi-like
per-drone contribution decomposition from Zhiyuan Lu, Muhammad Hanif, Takumi Shimizu, and Takeshi
Hatanaka, *Angle-Aware Coverage with Camera Rotational Motion Control* (`arXiv:2404.13915v1`,
Sections 2.2–2.3, Section 3 equations (9)–(11), and Appendix A equation (20)):

1. **Multi-drone maximum performance and importance-index ODE**: `maxDronePerf` over a
   finite nonempty drone index set, range bounds in `(0, 1]`, continuity on the non-collision locus,
   trajectory predicates `IsImportanceTraj` and `IsImportanceForwardTraj`, exact
   exponential-integral solution formula on `[0, ∞)`, positivity and nonnegativity invariance,
   monotonicity (`AntitoneOn`), and two-sided exponential decay bounds.
2. **Coverage objective $J$ and task-completion efficiency**: `coverageObjective`
   ($J = \sum_j \psi_j$), time-derivative identities, monotonic decrease, asymptotic convergence
   $J(t) \to 0$ whenever drones remain in compact non-collision sets (including
   `IsInDroneSpace P` for compact `P` when $z_j \ne z_c$), and linear decay / finite-time
   horizon bounds $T \le J(0) / \gamma$ under $\dot{J} \le -\gamma$.
3. **Voronoi-like dominance partition, per-drone contribution $I_i$, and orientation analysis**:
   both the printed sublevel cell `printedVoronoiCell` and the repaired dominance cell
   `voronoiCell`, strict dominance characterization of `NoVoronoiBoundary`,
   neighborhood constancy of `voronoiCell`, pairwise disjointness and exact decomposition
   $-\sum_i I_i = -\sum_j \delta \max_i h(p_i, q_j) \psi_j$ under `NoVoronoiBoundary`, a
   canonical tie-broken partition `tieBrokenVoronoiCell` on `Fin n` valid without
   `NoVoronoiBoundary`, and a three-drone benchmark counterexample showing that the printed
   `≤` orientation in equation (11) violates both equation (9) and Appendix A equation (20).

## Main declarations

* `maxDronePerf`, `le_maxDronePerf`, `maxDronePerf_le_iff`,
  `exists_eq_maxDronePerf`, `maxDronePerf_pos`, `maxDronePerf_le_one`,
  `maxDronePerf_mem_Icc`, `continuousOn_maxDronePerf`
* `IsImportanceTraj`, `IsImportanceForwardTraj`,
  `importanceForwardTraj_eq_mul_exp_integral`, `importanceForwardTraj_pos`,
  `importanceForwardTraj_nonneg`, `antitoneOn_importanceForwardTraj`,
  `mul_exp_le_importanceForwardTraj`, `importanceForwardTraj_le_mul_exp`
* `coverageObjective`, `hasDerivAt_coverageObjective`,
  `hasDerivWithinAt_coverageObjective`, `antitoneOn_coverageObjective`,
  `tendsto_coverageObjective_atTop_zero`,
  `tendsto_coverageObjective_atTop_zero_of_isInDroneSpace`,
  `coverageObjective_le_sub_mul`, `horizon_le_coverageObjective_div`,
  `horizon_le_coverageObjective_div_of_isImportanceForwardTraj`
* `printedVoronoiCell`, `voronoiCell`, `NoVoronoiBoundary`,
  `noVoronoiBoundary_iff_strict`, `droneContribution`,
  `printedDroneContribution`, `eventually_voronoiCell_eq_of_noVoronoiBoundary`,
  `pairwiseDisjoint_voronoiCell_of_noVoronoiBoundary`,
  `biUnion_voronoiCell_eq_univ`,
  `neg_sum_droneContribution_eq_of_noVoronoiBoundary`
* `bestDroneIndex`, `tieBrokenVoronoiCell`,
  `tieBrokenDroneContribution`, `neg_sum_tieBrokenDroneContribution_eq`,
  `exists_printedVoronoiCell_sum_ne_objective_rate`

## Source correspondence

* Section 2.2, equation (7): `maxDronePerf`,
  `IsImportanceTraj`, `IsImportanceForwardTraj`,
  `importanceForwardTraj_eq_mul_exp_integral`.
* Section 2.3, equation (8) and task-completion rate $\dot{J} \le -\gamma$:
  `coverageObjective`, `hasDerivAt_coverageObjective`,
  `tendsto_coverageObjective_atTop_zero`,
  `tendsto_coverageObjective_atTop_zero_of_isInDroneSpace`,
  `coverageObjective_le_sub_mul`, `horizon_le_coverageObjective_div`.
* Section 3, equations (9)–(11) and Appendix A equation (20): `voronoiCell`, `printedVoronoiCell`,
  `NoVoronoiBoundary`, `droneContribution`,
  `eventually_voronoiCell_eq_of_noVoronoiBoundary`,
  `neg_sum_droneContribution_eq_of_noVoronoiBoundary`,
  `hasDerivAt_importance_of_mem_voronoiCell`,
  `tieBrokenVoronoiCell`, `neg_sum_tieBrokenDroneContribution_eq`.

## Formalization Notes

* Section 3 equation (11) writes
  $\mathcal{V}_i(p) := \{j \in \mathcal{M} \mid h(p_i, q_j) \le h(p_k, q_j)\ \forall k \in
  \mathcal{I}\}$, which selects drones minimizing $h(\cdot, q_j)$ rather than maximizing it. Under
  this `≤` orientation, neither equation (9) nor the Appendix A equation (20) substitution
  $\dot{\psi}_j = -\delta h(p_i, q_j) \psi_j$ on $j \in \mathcal{V}_i(p)$ holds
  (`exists_printedVoronoiCell_sum_ne_objective_rate`). Reversing the inequality to
  dominance $h(p_k, q_j) \le h(p_i, q_j)$ (`voronoiCell`) restores both identities under
  `NoVoronoiBoundary`, and breaking ties by the least maximizing index
  (`tieBrokenVoronoiCell`) restores equation (9) unconditionally.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2404_13915

private lemma continuousAt_finset_sup' {ι α β : Type*} [TopologicalSpace α] [SemilatticeSup β]
    [TopologicalSpace β] [ContinuousSup β] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → β} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ s.sup' hs (fun i ↦ f i y)) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hcongr : (fun y ↦ (t.cons i hit).sup' (Finset.cons_nonempty hit) (fun k ↦ f k y)) =
        fun y ↦ f i y ⊔ t.sup' hne (fun k ↦ f k y) := by
      ext y; exact Finset.sup'_cons hne (fun k ↦ f k y)
    rw [hcongr]
    exact (hf i (Finset.mem_cons_self i t)).sup (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

private lemma continuousAt_coveragePerf_apply {ι : Type*}
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ} (fov σ₁ σ₂ : ℝ)
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)} {i : ι}
    (hw : worldRelVec zc (p i) q ≠ 0) :
    ContinuousAt (fun p' : ι → EuclideanSpace ℝ (Fin 4) ↦
      coveragePerf (R i) zc fov σ₁ σ₂ (p' i) q) p :=
  ContinuousAt.comp (f := fun p' : ι → EuclideanSpace ℝ (Fin 4) ↦ p' i)
    (continuousAt_coveragePerf fov σ₁ σ₂ hw) (continuous_apply i).continuousAt

private lemma le_of_hasDerivAt_nonpos_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hnonpos : ∀ s ∈ Ioo a b, f' s ≤ 0) : f b ≤ f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf hd
    have hdiv : (f b - f a) / (b - a) ≤ 0 := hslope ▸ hnonpos c hc
    have hpos : 0 < b - a := sub_pos.mpr hlt
    rcases div_nonpos_iff.mp hdiv with ⟨_, hle⟩ | ⟨hnum, _⟩ <;> linarith

private lemma hasDerivAt_mul_exp {f : ℝ → ℝ} {d : ℝ} (c : ℝ) {s : ℝ} (hf : HasDerivAt f d s) :
    HasDerivAt (fun u ↦ f u * Real.exp (c * u)) ((d + c * f s) * Real.exp (c * s)) s := by
  have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).exp
  convert hf.mul hexp using 1; ring

private lemma tendsto_sum_atTop_zero {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ}
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ j ∈ s, f j t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    simpa only [add_zero] using (hf j (Finset.mem_insert_self j t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-! ## 1. Multi-Drone Maximum Performance and Importance-Index Dynamics -/

section MaxPerf

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Best coverage performance $\max_{i \in \mathcal{I}} h(p_i, q)$ achieved across a finite
nonempty team of drones at configuration `p` with camera frames `R` on a virtual target `q`. -/
noncomputable def maxDronePerf (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ coveragePerf (R i) zc fov σ₁ σ₂ (p i) q)

theorem maxDronePerf_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    maxDronePerf R zc fov σ₁ σ₂ p q =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ coveragePerf (R i) zc fov σ₁ σ₂ (p i) q) :=
  rfl

/-- Every individual drone's coverage performance is bounded above by `maxDronePerf`. -/
theorem le_maxDronePerf (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) (i : ι) :
    coveragePerf (R i) zc fov σ₁ σ₂ (p i) q ≤ maxDronePerf R zc fov σ₁ σ₂ p q :=
  Finset.le_sup' (f := fun k ↦ coveragePerf (R k) zc fov σ₁ σ₂ (p k) q) (Finset.mem_univ i)

@[simp, grind =] theorem maxDronePerf_le_iff {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ : ℝ} {p : ι → EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)} {c : ℝ} :
    maxDronePerf R zc fov σ₁ σ₂ p q ≤ c ↔
      ∀ i, coveragePerf (R i) zc fov σ₁ σ₂ (p i) q ≤ c := by simp [maxDronePerf_def]

@[simp, grind =] theorem lt_maxDronePerf_iff {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ : ℝ} {p : ι → EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)} {c : ℝ} :
    c < maxDronePerf R zc fov σ₁ σ₂ p q ↔
      ∃ i, c < coveragePerf (R i) zc fov σ₁ σ₂ (p i) q := by simp [maxDronePerf_def]

/-- Some drone `i : ι` attains the team-wide maximum performance `maxDronePerf`. -/
theorem exists_eq_maxDronePerf (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    ∃ i, coveragePerf (R i) zc fov σ₁ σ₂ (p i) q = maxDronePerf R zc fov σ₁ σ₂ p q := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k ↦ coveragePerf (R k) zc fov σ₁ σ₂ (p k) q)
  exact ⟨i, hi.symm⟩

/-- `maxDronePerf` is strictly positive everywhere. -/
theorem maxDronePerf_pos (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    0 < maxDronePerf R zc fov σ₁ σ₂ p q := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (coveragePerf_pos (R i₀) zc fov σ₁ σ₂ (p i₀) q).trans_le
    (le_maxDronePerf R zc fov σ₁ σ₂ p q i₀)

/-- `maxDronePerf` is bounded above by `1` everywhere. -/
theorem maxDronePerf_le_one (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    maxDronePerf R zc fov σ₁ σ₂ p q ≤ 1 :=
  maxDronePerf_le_iff.mpr fun i ↦ coveragePerf_le_one (R i) zc fov σ₁ σ₂ (p i) q

/-- `maxDronePerf` always lies in `[0, 1]`. -/
theorem maxDronePerf_mem_Icc (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    maxDronePerf R zc fov σ₁ σ₂ p q ∈ Icc 0 1 :=
  ⟨(maxDronePerf_pos R zc fov σ₁ σ₂ p q).le, maxDronePerf_le_one R zc fov σ₁ σ₂ p q⟩

/-- `p' ↦ maxDronePerf R zc fov σ₁ σ₂ p' q` is continuous at every multi-drone configuration `p`
where no drone collides with `q` (`∀ i, worldRelVec zc (p i) q ≠ 0`). -/
theorem continuousAt_maxDronePerf {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc : ℝ}
    (fov σ₁ σ₂ : ℝ) {p : ι → EuclideanSpace ℝ (Fin 4)} {q : EuclideanSpace ℝ (Fin 5)}
    (hw : ∀ i, worldRelVec zc (p i) q ≠ 0) :
    ContinuousAt (fun p' ↦ maxDronePerf R zc fov σ₁ σ₂ p' q) p :=
  continuousAt_finset_sup' Finset.univ_nonempty fun i _ ↦
    continuousAt_coveragePerf_apply fov σ₁ σ₂ (hw i)

/-- `p ↦ maxDronePerf R zc fov σ₁ σ₂ p q` is continuous on
`{p | ∀ i, worldRelVec zc (p i) q ≠ 0}`. -/
theorem continuousOn_maxDronePerf (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (q : EuclideanSpace ℝ (Fin 5)) :
    ContinuousOn (fun p ↦ maxDronePerf R zc fov σ₁ σ₂ p q)
      {p | ∀ i, worldRelVec zc (p i) q ≠ 0} :=
  fun _ hw ↦ (continuousAt_maxDronePerf fov σ₁ σ₂ hw).continuousWithinAt

end MaxPerf

section ImportanceODEDefs

variable {ι κ : Type*} [Fintype ι] [Nonempty ι]

/-- Two-sided differential update law $\dot{\psi}_j(t) = -\delta \max_i h(p_i(t), q_j) \psi_j(t)$
on a time domain `S ⊆ ℝ` for the target importance indices `ψ : ℝ → κ → ℝ`. -/
def IsImportanceTraj (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ δ : ℝ)
    (p : ℝ → ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (ψ : ℝ → κ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ j,
    HasDerivAt (fun s ↦ ψ s j) (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) t

theorem isImportanceTraj_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ℝ → ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : ℝ → κ → ℝ) (S : Set ℝ) :
    IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ S =
      ∀ t ∈ S, ∀ j,
        HasDerivAt (fun s ↦ ψ s j) (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) t :=
  rfl

@[simp, grind =] theorem isImportanceTraj_iff {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ δ : ℝ} {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)}
    {q : κ → EuclideanSpace ℝ (Fin 5)} {ψ : ℝ → κ → ℝ} {S : Set ℝ} :
    IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ S ↔
      ∀ t ∈ S, ∀ j,
        HasDerivAt (fun s ↦ ψ s j) (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) t :=
  Iff.rfl

/-- Forward differential update law $\dot{\psi}_j(t) = -\delta \max_i h(p_i(t), q_j) \psi_j(t)$
within `[0, ∞)` (`Set.Ici 0`) for target importance trajectories defined on nonnegative time. -/
def IsImportanceForwardTraj (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ℝ → ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : ℝ → κ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), ∀ j,
    HasDerivWithinAt (fun s ↦ ψ s j)
      (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) (Ici 0) t

theorem isImportanceForwardTraj_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ℝ → ι → EuclideanSpace ℝ (Fin 4))
    (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : ℝ → κ → ℝ) :
    IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ =
      ∀ t ∈ Ici (0 : ℝ), ∀ j,
        HasDerivWithinAt (fun s ↦ ψ s j)
          (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) (Ici 0) t :=
  rfl

@[simp, grind =] theorem isImportanceForwardTraj_iff
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} :
    IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ ↔
      ∀ t ∈ Ici (0 : ℝ), ∀ j,
        HasDerivWithinAt (fun s ↦ ψ s j)
          (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) (Ici 0) t :=
  Iff.rfl

end ImportanceODEDefs

section ImportanceODEProps

variable {ι κ : Type*} [Fintype ι] [Nonempty ι]
  {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
  {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {ψ : ℝ → κ → ℝ}

/-- Every `IsImportanceTraj` on a superset of `[0, ∞)` restricts to
`IsImportanceForwardTraj`. -/
theorem IsImportanceTraj.isImportanceForwardTraj {S : Set ℝ}
    (hψ : IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ S) (hS : Ici (0 : ℝ) ⊆ S) :
    IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ :=
  fun t ht j ↦ (hψ t (hS ht) j).hasDerivWithinAt

/-- Every `IsImportanceForwardTraj` has two-sided derivatives on `(0, ∞)`. -/
theorem IsImportanceForwardTraj.hasDerivAt (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ)
    {t : ℝ} (ht : 0 < t) (j : κ) :
    HasDerivAt (fun s ↦ ψ s j) (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) t :=
  (hψ t ht.le j).hasDerivAt (Ici_mem_nhds ht)

/-- Every `IsImportanceForwardTraj` satisfies `IsImportanceTraj` on `(0, ∞)`. -/
theorem IsImportanceForwardTraj.isImportanceTraj_Ioi
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) :
    IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ (Ioi 0) :=
  fun _ ht j ↦ hψ.hasDerivAt ht j

/-- Each component `t ↦ ψ t j` of `IsImportanceForwardTraj` is continuous on `[0, ∞)`. -/
theorem IsImportanceForwardTraj.continuousOn
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (j : κ) :
    ContinuousOn (fun s ↦ ψ s j) (Ici 0) :=
  fun t ht ↦ (hψ t ht j).continuousWithinAt

/-- Exact exponential-integral representation
$\psi_j(t) = \psi_j(0) \exp(-\delta \int_0^t \max_i h(p_i(s), q_j)\,ds)$ for `t ≥ 0` along any
forward importance trajectory whose drone paths `t ↦ p t i` are continuous on `[0, ∞)` and avoid
target `q j`. -/
theorem importanceForwardTraj_eq_mul_exp_integral {j : κ}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ)
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Ici 0))
    (hw : ∀ t ∈ Ici (0 : ℝ), ∀ i, worldRelVec zc (p t i) (q j) ≠ 0) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    ψ t j = ψ 0 j * Real.exp (-δ * ∫ s in (0 : ℝ)..t, maxDronePerf R zc fov σ₁ σ₂ (p s) (q j)) := by
  rcases (ht : 0 ≤ t).eq_or_lt with rfl | ht_pos
  · simp
  · let g : ℝ → ℝ := fun s ↦ maxDronePerf R zc fov σ₁ σ₂ (p s) (q j)
    have hg_cont : ContinuousOn g (Ici 0) :=
      (continuousOn_maxDronePerf R zc fov σ₁ σ₂ (q j)).comp (continuousOn_pi.mpr hp) fun s hs ↦
        hw s hs
    have hprim : ∀ s ∈ Icc 0 t,
        HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g s) (Icc 0 t) s := fun s hs ↦ by
      have : Fact (s ∈ Icc 0 t) := ⟨hs⟩
      exact integral_hasDerivWithinAt_right
        ((hg_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self)).intervalIntegrable)
        ((hg_cont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Icc s)
        ((hg_cont.mono Icc_subset_Ici_self) s hs)
    let F : ℝ → ℝ := fun s ↦ ψ s j * Real.exp (δ * ∫ u in (0 : ℝ)..s, g u)
    have hF_cont : ContinuousOn F (Icc 0 t) :=
      ((hψ.continuousOn j).mono Icc_subset_Ici_self).mul <|
        Real.continuous_exp.comp_continuousOn <|
          continuousOn_const.mul fun s hs ↦ (hprim s hs).continuousWithinAt
    have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F 0 s := fun s hs ↦ by
      have hd1 := hψ.hasDerivAt hs.1 j
      have hd2 := (((hprim s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).const_mul δ).exp
      convert hd1.mul hd2 using 1; ring
    have hle1 : F t ≤ F 0 := le_of_hasDerivAt_nonpos_Ioo ht_pos.le hF_cont hF_deriv fun _ _ ↦ le_rfl
    have hle2 : (-F) t ≤ (-F) 0 := le_of_hasDerivAt_nonpos_Ioo ht_pos.le hF_cont.neg
      (fun s hs ↦ by simpa using (hF_deriv s hs).neg) fun _ _ ↦ le_rfl
    have hFt : ψ t j * Real.exp (δ * ∫ u in (0 : ℝ)..t, g u) = ψ 0 j := by
      simpa [F] using le_antisymm hle1 (neg_le_neg_iff.mp hle2)
    calc
      ψ t j = (ψ t j * Real.exp (δ * ∫ u in (0 : ℝ)..t, g u)) *
          Real.exp (-δ * ∫ u in (0 : ℝ)..t, g u) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = ψ 0 j * Real.exp (-δ * ∫ u in (0 : ℝ)..t, g u) := by rw [hFt]

/-- Strict positivity of `ψ 0 j` is preserved for all `t ≥ 0` along any forward importance
trajectory, without requiring continuity of the drone trajectories `p`. -/
theorem importanceForwardTraj_pos {j : κ} (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ)
    (hψ₀ : 0 < ψ 0 j) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : 0 < ψ t j := by
  by_contra hle
  push Not at hle
  let Z : Set ℝ := Icc 0 t ∩ {s | ψ s j ≤ 0}
  have hZ_bdd : BddBelow Z := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hZ_closed : IsClosed Z :=
    ((hψ.continuousOn j).mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let t₁ := sInf Z
  have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hle⟩ hZ_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    linarith [show ψ 0 j ≤ 0 from h0 ▸ ht₁_mem.2]
  let V : ℝ → ℝ := fun s ↦ ψ s j * Real.exp (|δ| * s)
  have hV_cont : ContinuousOn V (Icc 0 t₁) :=
    ((hψ.continuousOn j).mono Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V _ ht₁_pos hV_cont
    (fun s hs ↦ hasDerivAt_mul_exp |δ| (hψ.hasDerivAt hs.1 j))
  have hc_pos : 0 < ψ c j := by
    by_contra hnp
    push Not at hnp
    exact not_lt_of_ge (csInf_le hZ_bdd ⟨⟨hc.1.le, hc.2.le.trans ht₁_mem.1.2⟩, hnp⟩) hc.2
  have hg_mem := maxDronePerf_mem_Icc R zc fov σ₁ σ₂ (p c) (q j)
  have hle_abs : δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j) ≤ |δ| :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hg_mem.1]
      exact mul_le_of_le_one_right (abs_nonneg δ) hg_mem.2)
  have hfac : -δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j) * ψ c j + |δ| * ψ c j =
      (|δ| - δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j)) * ψ c j := by ring
  have hd_nn : 0 ≤ (-δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j) * ψ c j + |δ| * ψ c j) *
      Real.exp (|δ| * c) := by
    rw [hfac]
    exact mul_nonneg (mul_nonneg (by linarith) hc_pos.le) (Real.exp_pos _).le
  have hV_t₁ : V t₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht₁_mem.2 (Real.exp_pos _).le
  have hV_0 : 0 < V 0 := by simpa [V] using hψ₀
  have hslope_neg : (V t₁ - V 0) / (t₁ - 0) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht₁_pos)
  linarith [hslope]

/-- Nonnegativity of `ψ 0 j` is preserved for all `t ≥ 0` along any forward importance
trajectory. -/
theorem importanceForwardTraj_nonneg {j : κ} (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ)
    (hψ₀ : 0 ≤ ψ 0 j) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : 0 ≤ ψ t j := by
  by_contra hneg
  push Not at hneg
  let Z : Set ℝ := Icc 0 t ∩ {s | 0 ≤ ψ s j}
  have hZ_bdd : BddAbove Z := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hZ_closed : IsClosed Z :=
    ((hψ.continuousOn j).mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₀ := sSup Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hψ₀⟩ hZ_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    linarith [show 0 ≤ ψ t j from heq ▸ ht₀_mem.2]
  let W : ℝ → ℝ := fun s ↦ ψ s j * Real.exp (-|δ| * s)
  have hW_cont : ContinuousOn W (Icc t₀ t) :=
    ((hψ.continuousOn j).mono fun s (hs : s ∈ Icc t₀ t) ↦ le_trans ht₀_mem.1.1 hs.1).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W _ ht₀_lt hW_cont
    (fun s hs ↦ hasDerivAt_mul_exp (-|δ|) (hψ.hasDerivAt (lt_of_le_of_lt ht₀_mem.1.1 hs.1) j))
  have hc_neg : ψ c j < 0 := by
    by_contra hnn
    push Not at hnn
    exact not_lt_of_ge (le_csSup hZ_bdd ⟨⟨le_trans ht₀_mem.1.1 hc.1.le, hc.2.le⟩, hnn⟩) hc.1
  have hg_mem := maxDronePerf_mem_Icc R zc fov σ₁ σ₂ (p c) (q j)
  have hneg_le : -|δ| ≤ δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j) := by
    have habs := neg_abs_le (δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j))
    rw [abs_mul, abs_of_nonneg hg_mem.1] at habs
    exact le_trans (neg_le_neg (mul_le_of_le_one_right (abs_nonneg δ) hg_mem.2)) habs
  have hfac : -δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j) * ψ c j + -|δ| * ψ c j =
      (δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j) + |δ|) * (-ψ c j) := by ring
  have hd_nn : 0 ≤ (-δ * maxDronePerf R zc fov σ₁ σ₂ (p c) (q j) * ψ c j + -|δ| * ψ c j) *
      Real.exp (-|δ| * c) := by
    rw [hfac]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  have hW_t : W t < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
  have hW_t₀ : 0 ≤ W t₀ := mul_nonneg ht₀_mem.2 (Real.exp_pos _).le
  have hslope_neg : (W t - W t₀) / (t - t₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht₀_lt)
  linarith [hslope]

/-- When `0 ≤ δ` and `0 ≤ ψ 0 j`, `t ↦ ψ t j` is antitone on `[0, ∞)`. -/
theorem antitoneOn_importanceForwardTraj {j : κ}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (hδ : 0 ≤ δ) (hψ₀ : 0 ≤ ψ 0 j) :
    AntitoneOn (fun t ↦ ψ t j) (Ici 0) := by
  intro a ha b _ hab
  refine le_of_hasDerivAt_nonpos_Ioo hab
    ((hψ.continuousOn j).mono (fun s hs ↦ le_trans ha hs.1))
    (fun s hs ↦ hψ.hasDerivAt (lt_of_le_of_lt ha hs.1) j) (fun s hs ↦ ?_)
  have hprod : 0 ≤ δ * maxDronePerf R zc fov σ₁ σ₂ (p s) (q j) * ψ s j :=
    mul_nonneg (mul_nonneg hδ (maxDronePerf_pos R zc fov σ₁ σ₂ (p s) (q j)).le)
      (importanceForwardTraj_nonneg hψ hψ₀ (le_trans ha hs.1.le))
  linarith

/-- Exponential lower bound $\psi_j(0) e^{-\delta t} \le \psi_j(t)$ for `t ≥ 0` when `0 ≤ δ` and
`0 ≤ ψ 0 j`, reflecting `maxDronePerf ≤ 1`. -/
theorem mul_exp_le_importanceForwardTraj {j : κ}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (hδ : 0 ≤ δ) (hψ₀ : 0 ≤ ψ 0 j)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ψ 0 j * Real.exp (-δ * t) ≤ ψ t j := by
  let A : ℝ → ℝ := -(fun s ↦ ψ s j * Real.exp (δ * s))
  have hA_cont : ContinuousOn A (Icc 0 t) :=
    (((hψ.continuousOn j).mono Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).neg
  have hle : A t ≤ A 0 := le_of_hasDerivAt_nonpos_Ioo ht hA_cont
    (fun s hs ↦ (hasDerivAt_mul_exp δ (hψ.hasDerivAt hs.1 j)).neg) fun s hs ↦ by
      have hg_le := maxDronePerf_le_one R zc fov σ₁ σ₂ (p s) (q j)
      have hψ_nn := importanceForwardTraj_nonneg hψ hψ₀ hs.1.le
      have hfac : -δ * maxDronePerf R zc fov σ₁ σ₂ (p s) (q j) * ψ s j + δ * ψ s j =
          δ * (1 - maxDronePerf R zc fov σ₁ σ₂ (p s) (q j)) * ψ s j := by ring
      rw [hfac]
      exact neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr hg_le)) hψ_nn) (Real.exp_pos _).le)
  have h0_le : ψ 0 j ≤ ψ t j * Real.exp (δ * t) := by simpa [A] using neg_le_neg hle
  calc
    ψ 0 j * Real.exp (-δ * t) ≤ (ψ t j * Real.exp (δ * t)) * Real.exp (-δ * t) :=
      mul_le_mul_of_nonneg_right h0_le (Real.exp_pos _).le
    _ = ψ t j * Real.exp (δ * t + -δ * t) := by rw [mul_assoc, ← Real.exp_add]
    _ = ψ t j := by ring_nf; simp

/-- Exponential upper bound $\psi_j(t) \le \psi_j(0) e^{-\delta h_{\min} t}$ for `t ≥ 0` when
`0 ≤ δ`, `0 ≤ ψ 0 j`, and `hmin ≤ maxDronePerf R zc fov σ₁ σ₂ (p s) (q j)` on `(0, t)`. -/
theorem importanceForwardTraj_le_mul_exp {hmin : ℝ} {j : κ}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (hδ : 0 ≤ δ) (hψ₀ : 0 ≤ ψ 0 j)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hmin_le : ∀ s ∈ Ioo 0 t, hmin ≤ maxDronePerf R zc fov σ₁ σ₂ (p s) (q j)) :
    ψ t j ≤ ψ 0 j * Real.exp (-δ * hmin * t) := by
  let B : ℝ → ℝ := fun s ↦ ψ s j * Real.exp ((δ * hmin) * s)
  have hB_cont : ContinuousOn B (Icc 0 t) :=
    ((hψ.continuousOn j).mono Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hle : B t ≤ B 0 := le_of_hasDerivAt_nonpos_Ioo ht hB_cont
    (fun s hs ↦ hasDerivAt_mul_exp (δ * hmin) (hψ.hasDerivAt hs.1 j)) fun s hs ↦ by
      have hψ_nn := importanceForwardTraj_nonneg hψ hψ₀ hs.1.le
      have hfac : -δ * maxDronePerf R zc fov σ₁ σ₂ (p s) (q j) * ψ s j + (δ * hmin) * ψ s j =
          -(δ * (maxDronePerf R zc fov σ₁ σ₂ (p s) (q j) - hmin) * ψ s j) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr (hmin_le s hs))) hψ_nn)) (Real.exp_pos _).le
  have ht_le : ψ t j * Real.exp (δ * hmin * t) ≤ ψ 0 j := by simpa [B] using hle
  calc
    ψ t j = (ψ t j * Real.exp (δ * hmin * t)) * Real.exp (-δ * hmin * t) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ ψ 0 j * Real.exp (-δ * hmin * t) :=
      mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le

end ImportanceODEProps

/-! ## 2. Coverage Objective $J$ and Task-Completion Efficiency -/

section ObjectiveAlgebra

variable {κ : Type*} [Fintype κ]

/-- Global coverage objective $J(\psi) = \sum_{j \in \mathcal{M}} \psi_j$ aggregating the remaining
importance weights over all discretized virtual target cells. -/
def coverageObjective (ψ : κ → ℝ) : ℝ := ∑ j, ψ j

theorem coverageObjective_def (ψ : κ → ℝ) : coverageObjective ψ = ∑ j, ψ j := rfl

@[simp, grind =] theorem coverageObjective_zero : coverageObjective (0 : κ → ℝ) = 0 := by
  simp [coverageObjective_def]

@[simp, grind =] theorem coverageObjective_add (ψ₁ ψ₂ : κ → ℝ) :
    coverageObjective (ψ₁ + ψ₂) = coverageObjective ψ₁ + coverageObjective ψ₂ := by
  simp [coverageObjective_def, Finset.sum_add_distrib]

@[simp, grind =] theorem coverageObjective_sub (ψ₁ ψ₂ : κ → ℝ) :
    coverageObjective (ψ₁ - ψ₂) = coverageObjective ψ₁ - coverageObjective ψ₂ := by
  simp [coverageObjective_def, Finset.sum_sub_distrib]

@[simp, grind =] theorem coverageObjective_neg (ψ : κ → ℝ) :
    coverageObjective (-ψ) = -coverageObjective ψ := by
  simp [coverageObjective_def, Finset.sum_neg_distrib]

@[simp, grind =] theorem coverageObjective_smul (c : ℝ) (ψ : κ → ℝ) :
    coverageObjective (c • ψ) = c * coverageObjective ψ := by
  simp [coverageObjective_def, Finset.mul_sum]

/-- `coverageObjective ψ` is nonnegative whenever all target weights `ψ j` are
nonnegative. -/
theorem coverageObjective_nonneg {ψ : κ → ℝ} (hψ : ∀ j, 0 ≤ ψ j) : 0 ≤ coverageObjective ψ :=
  Finset.sum_nonneg fun j _ ↦ hψ j

/-- For nonnegative weights `ψ`, `coverageObjective ψ = 0` holds if and only if every `ψ j = 0`. -/
theorem coverageObjective_eq_zero_iff_of_nonneg {ψ : κ → ℝ} (hψ : ∀ j, 0 ≤ ψ j) :
    coverageObjective ψ = 0 ↔ ∀ j, ψ j = 0 := by
  rw [coverageObjective_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hψ j]; simp

end ObjectiveAlgebra

section ObjectiveDynamics

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
  {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
  {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {ψ : ℝ → κ → ℝ}

/-- Time-derivative identity
$\dot{J}(t) = -\sum_j \delta \max_i h(p_i(t), q_j) \psi_j(t)$ along `IsImportanceTraj`. -/
theorem hasDerivAt_coverageObjective {S : Set ℝ} {t : ℝ}
    (hψ : IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ S) (ht : t ∈ S) :
    HasDerivAt (fun s ↦ coverageObjective (ψ s))
      (-∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j, ψ s j)
      (∑ j, (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ hψ t ht j
  have hrew : ∑ j, (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) =
      -∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hrew]; exact hsum

/-- Forward time-derivative identity within `[0, ∞)` for `coverageObjective` along any
`IsImportanceForwardTraj`. -/
theorem hasDerivWithinAt_coverageObjective {t : ℝ}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ coverageObjective (ψ s))
      (-∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) (Ici 0) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j, ψ s j)
      (∑ j, (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ hψ t ht j
  have hrew : ∑ j, (-δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j) =
      -∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ (p t) (q j) * ψ t j := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hrew]; exact hsum

/-- When `0 ≤ δ` and `∀ j, 0 ≤ ψ 0 j`, the global coverage objective `t ↦ coverageObjective (ψ t)`
is monotonically nonincreasing (`AntitoneOn`) on `[0, ∞)`. -/
theorem antitoneOn_coverageObjective (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ)
    (hδ : 0 ≤ δ) (hψ₀ : ∀ j, 0 ≤ ψ 0 j) :
    AntitoneOn (fun t ↦ coverageObjective (ψ t)) (Ici 0) :=
  fun _ ha _ hb hab ↦ Finset.sum_le_sum fun j _ ↦
    antitoneOn_importanceForwardTraj hψ hδ (hψ₀ j) ha hb hab

/-- Asymptotic convergence $J(t) \to 0$ as $t \to \infty$: whenever `0 < δ`, `∀ j, 0 ≤ ψ 0 j`, and
each drone `i`'s trajectory remains in a compact set `K i ⊆ {v | ∀ j, worldRelVec zc v (q j) ≠ 0}`,
the global coverage objective converges to `0`. -/
theorem tendsto_coverageObjective_atTop_zero {K : ι → Set (EuclideanSpace ℝ (Fin 4))}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (hδ : 0 < δ)
    (hψ₀ : ∀ j, 0 ≤ ψ 0 j) (hK_compact : ∀ i, IsCompact (K i))
    (hK_noncoll : ∀ i, K i ⊆ {v | ∀ j, worldRelVec zc v (q j) ≠ 0})
    (hpK : ∀ t ∈ Ici (0 : ℝ), ∀ i, p t i ∈ K i) :
    Tendsto (fun t ↦ coverageObjective (ψ t)) atTop (𝓝 0) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hK₀_ne : (K i₀).Nonempty := ⟨p 0 i₀, hpK 0 le_rfl i₀⟩
  refine tendsto_sum_atTop_zero Finset.univ fun j _ ↦ ?_
  have hcont_j : ContinuousOn (fun v ↦ coveragePerf (R i₀) zc fov σ₁ σ₂ v (q j)) (K i₀) :=
    (continuousOn_coveragePerf (R i₀) zc fov σ₁ σ₂ (q j)).mono fun v hv ↦ hK_noncoll i₀ hv j
  obtain ⟨v_min, _, hv_min⟩ := (hK_compact i₀).exists_isMinOn hK₀_ne hcont_j
  let hmin := coveragePerf (R i₀) zc fov σ₁ σ₂ v_min (q j)
  have hhmin_pos : 0 < hmin := coveragePerf_pos (R i₀) zc fov σ₁ σ₂ v_min (q j)
  have hupper : Tendsto (fun t : ℝ ↦ ψ 0 j * Real.exp (-δ * hmin * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ (-δ * hmin) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (ψ 0 j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact importanceForwardTraj_nonneg hψ (hψ₀ j) ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine importanceForwardTraj_le_mul_exp hψ hδ.le (hψ₀ j) ht fun s hs ↦ ?_
    exact (hv_min (hpK s hs.1.le i₀)).trans (le_maxDronePerf R zc fov σ₁ σ₂ (p s) (q j) i₀)

/-- Concrete asymptotic convergence $J(t) \to 0$ on the drone configuration space
$\mathcal{P} \times [0, 2\pi) \times [0, \pi/2]$ when the planar workspace $\mathcal{P}$ is compact
and all target altitudes differ from the flight altitude $z_c$ (`∀ j, targetZ (q j) ≠ zc`). -/
theorem tendsto_coverageObjective_atTop_zero_of_isInDroneSpace
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (hδ : 0 < δ)
    (hψ₀ : ∀ j, 0 ≤ ψ 0 j) (hP : IsCompact P) (hz : ∀ j, targetZ (q j) ≠ zc)
    (hpP : ∀ t ∈ Ici (0 : ℝ), ∀ i, IsInDroneSpace P (p t i)) :
    Tendsto (fun t ↦ coverageObjective (ψ t)) atTop (𝓝 0) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)
  let Φ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun x ↦ mkDroneState (x.1 0) (x.1 1) x.2.1 x.2.2
  have hΦ_eq : Φ = fun x ↦ e.symm ![x.1 0, x.1 1, x.2.1, x.2.2] := by
    ext x k; fin_cases k <;> simp [Φ, e]
  have hΦ_cont : Continuous Φ := by
    rw [hΦ_eq]
    refine e.symm.continuous.comp (continuous_pi fun k ↦ ?_)
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  let K₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
    P ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (Real.pi / 2))
  have hK : IsCompact (Φ '' K₀) := (hP.prod (isCompact_Icc.prod isCompact_Icc)).image hΦ_cont
  refine tendsto_coverageObjective_atTop_zero (K := fun _ ↦ Φ '' K₀) hψ hδ hψ₀
    (fun _ ↦ hK) (fun _ v _ j ↦ worldRelVec_ne_zero_of_targetZ_ne v (hz j)) (fun t ht i ↦ ?_)
  obtain ⟨hpos, hφ, hϕ⟩ := isInDroneSpace_iff.mp (hpP t ht i)
  exact ⟨⟨dronePos2D (p t i), gimbalHoriz (p t i), gimbalVert (p t i)⟩,
    ⟨hpos, Ico_subset_Icc_self hφ, hϕ⟩, by simp [Φ]⟩

end ObjectiveDynamics

section TaskEfficiency

variable {κ : Type*} [Fintype κ]

/-- Linear task-efficiency decay $J(t) \le J(0) - \gamma t$ on `[0, T]` whenever the forward
derivative of `t ↦ coverageObjective (ψ t)` within `[0, T]` is bounded above by `-γ` on `(0, T)`. -/
theorem coverageObjective_le_sub_mul {ψ : ℝ → κ → ℝ} {d : ℝ → ℝ} {γ T : ℝ}
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun u ↦ coverageObjective (ψ u)) (d s) (Icc 0 T) s)
    (hle : ∀ s ∈ Ioo 0 T, d s ≤ -γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    coverageObjective (ψ t) ≤ coverageObjective (ψ 0) - γ * t := by
  let F : ℝ → ℝ := fun s ↦ coverageObjective (ψ s) + γ * s
  have hJ_cont : ContinuousOn (fun u ↦ coverageObjective (ψ u)) (Icc 0 T) :=
    fun s hs ↦ (hd s hs).continuousWithinAt
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    (hJ_cont.mono (Icc_subset_Icc_right ht.2)).add
      (continuous_const.mul continuous_id).continuousOn
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (d s + γ) s := fun s hs ↦ by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdJ := (hd s (Ioo_subset_Icc_self hsT)).hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
    have hdγ : HasDerivAt (fun u : ℝ ↦ γ * u) γ s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul γ
    exact hdJ.add hdγ
  have hF_le : F t ≤ F 0 := le_of_hasDerivAt_nonpos_Ioo ht.1 hF_cont hF_deriv fun s hs ↦ by
    linarith [hle s ⟨hs.1, hs.2.trans_le ht.2⟩]
  have h0 : F 0 = coverageObjective (ψ 0) := by simp [F]
  linarith [show F t = coverageObjective (ψ t) + γ * t from rfl]

/-- Finite-horizon task-completion bound $T \le J(0) / \gamma$ whenever `0 ≤ T`, `0 < γ`,
`0 ≤ coverageObjective (ψ T)`, and $\dot{J} \le -\gamma$ holds on `[0, T]`. -/
theorem horizon_le_coverageObjective_div {ψ : ℝ → κ → ℝ} {d : ℝ → ℝ} {γ T : ℝ}
    (hT : 0 ≤ T) (hγ : 0 < γ) (hJT : 0 ≤ coverageObjective (ψ T))
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun u ↦ coverageObjective (ψ u)) (d s) (Icc 0 T) s)
    (hle : ∀ s ∈ Ioo 0 T, d s ≤ -γ) :
    T ≤ coverageObjective (ψ 0) / γ :=
  (le_div_iff₀ hγ).mpr (by linarith [coverageObjective_le_sub_mul hd hle ⟨hT, le_rfl⟩])

/-- Along any `IsImportanceForwardTraj` with `∀ j, 0 ≤ ψ 0 j`, maintaining a positive
decay rate `γ ≤ ∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ (p s) (q j) * ψ s j` over `(0, T)` (`0 ≤ T`)
forces the horizon bound $T \le J(0) / \gamma$. -/
theorem horizon_le_coverageObjective_div_of_isImportanceForwardTraj
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ γ T : ℝ}
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ)
    (hψ₀ : ∀ j, 0 ≤ ψ 0 j) (hT : 0 ≤ T) (hγ : 0 < γ)
    (hrate : ∀ s ∈ Ioo 0 T, γ ≤ ∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ (p s) (q j) * ψ s j) :
    T ≤ coverageObjective (ψ 0) / γ :=
  horizon_le_coverageObjective_div hT hγ
    (coverageObjective_nonneg fun j ↦ importanceForwardTraj_nonneg hψ (hψ₀ j) hT)
    (fun _ hs ↦ (hasDerivWithinAt_coverageObjective hψ hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ neg_le_neg (hrate s hs))

end TaskEfficiency

/-! ## 3. Voronoi-Like Partition, Drone Contribution $I_i$, and Orientation Analysis -/

section BoundaryFreeDefs

variable {ι κ : Type*}

/-- Non-boundary dominance condition asserting that every target `q j` has a unique maximizing
drone `i` under `coveragePerf`. -/
def NoVoronoiBoundary (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) : Prop :=
  ∀ j, ∃! i, ∀ k,
    coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) ≤ coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j)

theorem noVoronoiBoundary_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    NoVoronoiBoundary R zc fov σ₁ σ₂ p q = ∀ j, ∃! i, ∀ k,
      coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) ≤ coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) :=
  rfl

@[simp, grind =] theorem noVoronoiBoundary_iff
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} :
    NoVoronoiBoundary R zc fov σ₁ σ₂ p q ↔ ∀ j, ∃! i, ∀ k,
      coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) ≤ coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) :=
  Iff.rfl

/-- `NoVoronoiBoundary` holds if and only if for each target `j` there exists a drone `i`
that strictly dominates all other drones `k ≠ i` on `q j`. -/
theorem noVoronoiBoundary_iff_strict
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} :
    NoVoronoiBoundary R zc fov σ₁ σ₂ p q ↔ ∀ j, ∃ i, ∀ k, k ≠ i →
      coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) <
        coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨i, hi, huniq⟩ := h j
    refine ⟨i, fun k hk ↦ lt_of_le_of_ne (hi k) fun heq ↦ hk ?_⟩
    exact huniq k fun m ↦ (hi m).trans_eq heq.symm
  · obtain ⟨i, hi⟩ := h j
    refine ⟨i, fun k ↦ ?_, fun i' hi' ↦ by_contra fun hne ↦ not_lt_of_ge (hi' i) (hi i' hne)⟩
    by_cases hk : k = i
    · subst hk; exact le_rfl
    · exact (hi k hk).le

end BoundaryFreeDefs

section FiniteVoronoi

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Printed Voronoi-like sublevel cell
$\{j \in \mathcal{M} \mid \forall k \in \mathcal{I},\ h(p_i, q_j) \le h(p_k, q_j)\}$ from equation
(11), which assigns target `j` to drones minimizing rather than maximizing `coveragePerf`. -/
noncomputable def printedVoronoiCell (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (i : ι) : Finset κ := by
  classical
  exact Finset.univ.filter fun j ↦
    ∀ k, coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ≤ coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j)

@[simp, grind =] theorem mem_printedVoronoiCell_iff
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {i : ι} {j : κ} :
    j ∈ printedVoronoiCell R zc fov σ₁ σ₂ p q i ↔ ∀ k,
      coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) ≤
        coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) := by
  simp [printedVoronoiCell]

/-- Repaired Voronoi-like dominance cell
$\mathcal{V}_i(p) = \{j \in \mathcal{M} \mid \forall k \in \mathcal{I},\ h(p_k, q_j) \le
h(p_i, q_j)\}$ assigning target `j` to drones achieving maximal coverage performance on `q j`. -/
noncomputable def voronoiCell (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (i : ι) : Finset κ := by
  classical
  exact Finset.univ.filter fun j ↦
    ∀ k, coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) ≤ coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j)

@[simp, grind =] theorem mem_voronoiCell_iff
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {i : ι} {j : κ} :
    j ∈ voronoiCell R zc fov σ₁ σ₂ p q i ↔ ∀ k,
      coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) ≤
        coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) := by
  simp [voronoiCell]

/-- Per-drone coverage rate contribution
$I_i(p, \psi) = \sum_{j \in \mathcal{V}_i(p)} \delta h(p_i, q_j) \psi_j$ over `voronoiCell`. -/
noncomputable def droneContribution (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (ψ : κ → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i, δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j

theorem droneContribution_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (ψ : κ → ℝ) (i : ι) :
    droneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
        δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j := rfl

/-- Per-drone sum over the printed sublevel cell `printedVoronoiCell`. -/
noncomputable def printedDroneContribution (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (ψ : κ → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ printedVoronoiCell R zc fov σ₁ σ₂ p q i,
    δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j

theorem printedDroneContribution_def (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (ψ : κ → ℝ) (i : ι) :
    printedDroneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j ∈ printedVoronoiCell R zc fov σ₁ σ₂ p q i,
        δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j := rfl

@[simp, grind =] theorem droneContribution_zero (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ δ : ℝ) (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (i : ι) : droneContribution R zc fov σ₁ σ₂ δ p q 0 i = 0 := by simp [droneContribution_def]

/-- `droneContribution` is nonnegative when `0 ≤ δ` and `∀ j, 0 ≤ ψ j`. -/
theorem droneContribution_nonneg {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {zc fov σ₁ σ₂ δ : ℝ} {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : κ → ℝ} (hδ : 0 ≤ δ) (hψ : ∀ j, 0 ≤ ψ j) (i : ι) :
    0 ≤ droneContribution R zc fov σ₁ σ₂ δ p q ψ i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg hδ (coveragePerf_pos (R i) zc fov σ₁ σ₂ (p i) (q j)).le) (hψ j)

/-- **Local constancy of `voronoiCell`**: if `NoVoronoiBoundary R zc fov σ₁ σ₂ p q` holds
and no drone collides with any target (`∀ i j, worldRelVec zc (p i) (q j) ≠ 0`), then in a
neighborhood of `p`, `NoVoronoiBoundary` persists and every cell `voronoiCell R zc fov σ₁ σ₂ p' q i`
is constant and equal to `voronoiCell R zc fov σ₁ σ₂ p q i`. -/
theorem eventually_voronoiCell_eq_of_noVoronoiBoundary
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    (hnb : NoVoronoiBoundary R zc fov σ₁ σ₂ p q) (hw : ∀ i j, worldRelVec zc (p i) (q j) ≠ 0) :
    ∀ᶠ p' in 𝓝 p, NoVoronoiBoundary R zc fov σ₁ σ₂ p' q ∧
      ∀ i, voronoiCell R zc fov σ₁ σ₂ p' q i = voronoiCell R zc fov σ₁ σ₂ p q i := by
  have hstrict := noVoronoiBoundary_iff_strict.mp hnb
  have hall : ∀ j : κ, ∀ᶠ p' in 𝓝 p, ∃ i₀ : ι,
      (∀ k, k ≠ i₀ → coveragePerf (R k) zc fov σ₁ σ₂ (p' k) (q j) <
        coveragePerf (R i₀) zc fov σ₁ σ₂ (p' i₀) (q j)) ∧
      (∀ k, k ≠ i₀ → coveragePerf (R k) zc fov σ₁ σ₂ (p k) (q j) <
        coveragePerf (R i₀) zc fov σ₁ σ₂ (p i₀) (q j)) := fun j ↦ by
    obtain ⟨i₀, hi₀⟩ := hstrict j
    have hk_ev : ∀ k : ι, ∀ᶠ p' in 𝓝 p, k ≠ i₀ →
        coveragePerf (R k) zc fov σ₁ σ₂ (p' k) (q j) <
          coveragePerf (R i₀) zc fov σ₁ σ₂ (p' i₀) (q j) := fun k ↦ by
      by_cases hk : k = i₀
      · exact Eventually.of_forall fun _ hne ↦ False.elim (hne hk)
      · exact ((continuousAt_coveragePerf_apply fov σ₁ σ₂ (hw k j)).eventually_lt
          (continuousAt_coveragePerf_apply fov σ₁ σ₂ (hw i₀ j)) (hi₀ k hk)).mono fun _ hlt _ ↦ hlt
    exact (eventually_all.mpr hk_ev).mono fun _ hp' ↦ ⟨i₀, hp', hi₀⟩
  filter_upwards [eventually_all.mpr hall] with p' hp'
  refine ⟨noVoronoiBoundary_iff_strict.mpr fun j ↦ ⟨(hp' j).choose, (hp' j).choose_spec.1⟩,
    fun i ↦ ?_⟩
  ext j
  obtain ⟨i₀, hp'j, hpj⟩ := hp' j
  have hchar : ∀ r : ι → EuclideanSpace ℝ (Fin 4),
      (∀ k, k ≠ i₀ → coveragePerf (R k) zc fov σ₁ σ₂ (r k) (q j) <
        coveragePerf (R i₀) zc fov σ₁ σ₂ (r i₀) (q j)) →
      (j ∈ voronoiCell R zc fov σ₁ σ₂ r q i ↔ i = i₀) := fun r hr ↦ by
    rw [mem_voronoiCell_iff]
    refine ⟨fun hle ↦ by_contra fun hne ↦ not_lt_of_ge (hle i₀) (hr i hne), fun heq ↦ ?_⟩
    subst heq; intro k; by_cases hk : k = i
    · subst hk; exact le_rfl
    · exact (hr k hk).le
  rw [hchar p' hp'j, hchar p hpj]

/-- Under `NoVoronoiBoundary`, the dominance cells `voronoiCell R zc fov σ₁ σ₂ p q i` are
pairwise disjoint across `Set.univ`. -/
theorem pairwiseDisjoint_voronoiCell_of_noVoronoiBoundary
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    (hnb : NoVoronoiBoundary R zc fov σ₁ σ₂ p q) :
    (univ : Set ι).PairwiseDisjoint (voronoiCell R zc fov σ₁ σ₂ p q) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
  obtain ⟨i₀, _, huniq⟩ := hnb j
  exact (huniq i₁ (mem_voronoiCell_iff.mp hj₁)).trans (huniq i₂ (mem_voronoiCell_iff.mp hj₂)).symm

end FiniteVoronoi

section NonemptyVoronoi

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]

/-- Membership of `j` in `voronoiCell R zc fov σ₁ σ₂ p q i` is equivalent to drone `i` attaining
`maxDronePerf` at `q j`. -/
theorem mem_voronoiCell_iff_eq_maxDronePerf
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {i : ι} {j : κ} :
    j ∈ voronoiCell R zc fov σ₁ σ₂ p q i ↔
      coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) = maxDronePerf R zc fov σ₁ σ₂ p (q j) := by
  rw [mem_voronoiCell_iff, ← maxDronePerf_le_iff]
  exact ⟨fun hle ↦ le_antisymm (le_maxDronePerf R zc fov σ₁ σ₂ p (q j) i) hle,
    fun heq ↦ heq.symm.le⟩

/-- On `voronoiCell R zc fov σ₁ σ₂ p q i`, `maxDronePerf` equals drone `i`'s performance
`coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j)`. -/
theorem maxDronePerf_eq_of_mem_voronoiCell
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {i : ι} {j : κ}
    (hj : j ∈ voronoiCell R zc fov σ₁ σ₂ p q i) :
    maxDronePerf R zc fov σ₁ σ₂ p (q j) = coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) :=
  (mem_voronoiCell_iff_eq_maxDronePerf.mp hj).symm

/-- For any finite nonempty drone team, the dominance cells `voronoiCell R zc fov σ₁ σ₂ p q i`
cover all targets `Finset.univ`. -/
theorem biUnion_voronoiCell_eq_univ [DecidableEq κ]
    (R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : ι → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Finset.univ.biUnion (voronoiCell R zc fov σ₁ σ₂ p q) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_maxDronePerf R zc fov σ₁ σ₂ p (q j)
  exact ⟨i, mem_voronoiCell_iff_eq_maxDronePerf.mpr hi⟩

/-- Under `NoVoronoiBoundary`, the sum of `droneContribution` across all drones
equals the global importance decay sum $\sum_j \delta \max_i h(p_i, q_j) \psi_j$. -/
theorem sum_droneContribution_eq_of_noVoronoiBoundary
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {ψ : κ → ℝ}
    (hnb : NoVoronoiBoundary R zc fov σ₁ σ₂ p q) :
    ∑ i, droneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ p (q j) * ψ j := by
  classical
  have hcongr : ∀ i : ι, droneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j ∈ voronoiCell R zc fov σ₁ σ₂ p q i,
        δ * maxDronePerf R zc fov σ₁ σ₂ p (q j) * ψ j := fun i ↦ by
    rw [droneContribution_def]
    refine Finset.sum_congr rfl fun j hj ↦ by rw [maxDronePerf_eq_of_mem_voronoiCell hj]
  simp_rw [hcongr]
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (voronoiCell R zc fov σ₁ σ₂ p q) := by
    simpa only [Finset.coe_univ] using pairwiseDisjoint_voronoiCell_of_noVoronoiBoundary hnb
  rw [← Finset.sum_biUnion hdisj, biUnion_voronoiCell_eq_univ]

/-- Repaired equation (9) identity
$-\sum_i I_i = -\sum_j \delta \max_i h(p_i, q_j) \psi_j$ under `NoVoronoiBoundary`. -/
theorem neg_sum_droneContribution_eq_of_noVoronoiBoundary
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)} {ψ : κ → ℝ}
    (hnb : NoVoronoiBoundary R zc fov σ₁ σ₂ p q) :
    -∑ i, droneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      -∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ p (q j) * ψ j :=
  congrArg Neg.neg (sum_droneContribution_eq_of_noVoronoiBoundary hnb)

/-- Along any `IsImportanceTraj`, if `NoVoronoiBoundary R zc fov σ₁ σ₂ (p t) q` holds at
time `t ∈ S`, then $\dot{J}(t) = -\sum_i I_i(p(t), \psi(t))$. -/
theorem hasDerivAt_coverageObjective_voronoi
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} {S : Set ℝ} {t : ℝ}
    (hψ : IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ S) (ht : t ∈ S)
    (hnb : NoVoronoiBoundary R zc fov σ₁ σ₂ (p t) q) :
    HasDerivAt (fun s ↦ coverageObjective (ψ s))
      (-∑ i, droneContribution R zc fov σ₁ σ₂ δ (p t) q (ψ t) i) t := by
  rw [neg_sum_droneContribution_eq_of_noVoronoiBoundary hnb]
  exact hasDerivAt_coverageObjective hψ ht

/-- Along any `IsImportanceTraj`, for `j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i`, the
importance update law simplifies to $\dot{\psi}_j(t) = -\delta h(p_i(t), q_j) \psi_j(t)$ as used in
Appendix A equation (20). -/
theorem hasDerivAt_importance_of_mem_voronoiCell
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} {S : Set ℝ} {t : ℝ} {i : ι} {j : κ}
    (hψ : IsImportanceTraj R zc fov σ₁ σ₂ δ p q ψ S) (ht : t ∈ S)
    (hj : j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i) :
    HasDerivAt (fun s ↦ ψ s j) (-δ * coveragePerf (R i) zc fov σ₁ σ₂ (p t i) (q j) * ψ t j) t := by
  rw [← maxDronePerf_eq_of_mem_voronoiCell hj]; exact hψ t ht j

/-- Forward `[0, ∞)` counterpart of `hasDerivAt_importance_of_mem_voronoiCell`. -/
theorem hasDerivWithinAt_importance_of_mem_voronoiCell
    {R : ι → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ δ : ℝ}
    {p : ℝ → ι → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {ψ : ℝ → κ → ℝ} {t : ℝ} {i : ι} {j : κ}
    (hψ : IsImportanceForwardTraj R zc fov σ₁ σ₂ δ p q ψ) (ht : t ∈ Ici (0 : ℝ))
    (hj : j ∈ voronoiCell R zc fov σ₁ σ₂ (p t) q i) :
    HasDerivWithinAt (fun s ↦ ψ s j)
      (-δ * coveragePerf (R i) zc fov σ₁ σ₂ (p t i) (q j) * ψ t j) (Ici 0) t := by
  rw [← maxDronePerf_eq_of_mem_voronoiCell hj]; exact hψ t ht j

end NonemptyVoronoi

section TieBrokenPartition

variable {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]

/-- Least drone index `i : Fin n` attaining `maxDronePerf` on target `q`, providing a
canonical tie-breaking selector across Voronoi boundaries. -/
noncomputable def bestDroneIndex (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    Fin n := by
  classical
  let M := Finset.univ.filter fun i : Fin n ↦
    coveragePerf (R i) zc fov σ₁ σ₂ (p i) q = maxDronePerf R zc fov σ₁ σ₂ p q
  have hne : M.Nonempty := by
    obtain ⟨i, hi⟩ := exists_eq_maxDronePerf R zc fov σ₁ σ₂ p q
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  exact M.min' hne

/-- `bestDroneIndex` always attains `maxDronePerf`. -/
theorem coveragePerf_bestDroneIndex (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 5)) :
    coveragePerf (R (bestDroneIndex R zc fov σ₁ σ₂ p q)) zc fov σ₁ σ₂
        (p (bestDroneIndex R zc fov σ₁ σ₂ p q)) q =
      maxDronePerf R zc fov σ₁ σ₂ p q := by
  classical
  let M := Finset.univ.filter fun i : Fin n ↦
    coveragePerf (R i) zc fov σ₁ σ₂ (p i) q = maxDronePerf R zc fov σ₁ σ₂ p q
  have hne : M.Nonempty := by
    obtain ⟨i, hi⟩ := exists_eq_maxDronePerf R zc fov σ₁ σ₂ p q
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hmem : bestDroneIndex R zc fov σ₁ σ₂ p q ∈ M := by
    simpa [bestDroneIndex, M] using Finset.min'_mem M hne
  exact (Finset.mem_filter.mp hmem).2

/-- Canonical tie-broken Voronoi cell assigning each target `j` to `bestDroneIndex` on `Fin n`. -/
noncomputable def tieBrokenVoronoiCell (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (zc fov σ₁ σ₂ : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (i : Fin n) : Finset κ :=
  Finset.univ.filter fun j ↦ bestDroneIndex R zc fov σ₁ σ₂ p (q j) = i

@[simp, grind =] theorem mem_tieBrokenVoronoiCell_iff
    {R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : Fin n → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    {i : Fin n} {j : κ} :
    j ∈ tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q i ↔ bestDroneIndex R zc fov σ₁ σ₂ p (q j) = i := by
  simp [tieBrokenVoronoiCell]

/-- Under `NoVoronoiBoundary`, `tieBrokenVoronoiCell` coincides with
`voronoiCell`. -/
theorem tieBrokenVoronoiCell_eq_voronoiCell_of_noVoronoiBoundary
    {R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {zc fov σ₁ σ₂ : ℝ}
    {p : Fin n → EuclideanSpace ℝ (Fin 4)} {q : κ → EuclideanSpace ℝ (Fin 5)}
    (hnb : NoVoronoiBoundary R zc fov σ₁ σ₂ p q) (i : Fin n) :
    tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q i = voronoiCell R zc fov σ₁ σ₂ p q i := by
  ext j
  rw [mem_tieBrokenVoronoiCell_iff, mem_voronoiCell_iff_eq_maxDronePerf]
  refine ⟨fun heq ↦ heq ▸ coveragePerf_bestDroneIndex R zc fov σ₁ σ₂ p (q j), fun hi ↦ ?_⟩
  obtain ⟨i₀, _, huniq⟩ := hnb j
  have hbest : j ∈ voronoiCell R zc fov σ₁ σ₂ p q (bestDroneIndex R zc fov σ₁ σ₂ p (q j)) :=
    mem_voronoiCell_iff_eq_maxDronePerf.mpr (coveragePerf_bestDroneIndex R zc fov σ₁ σ₂ p (q j))
  have hi_mem : j ∈ voronoiCell R zc fov σ₁ σ₂ p q i := mem_voronoiCell_iff_eq_maxDronePerf.mpr hi
  exact (huniq _ (mem_voronoiCell_iff.mp hbest)).trans
    (huniq i (mem_voronoiCell_iff.mp hi_mem)).symm

/-- `tieBrokenVoronoiCell` forms a pairwise-disjoint family unconditionally. -/
theorem pairwiseDisjoint_tieBrokenVoronoiCell
    (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    (univ : Set (Fin n)).PairwiseDisjoint (tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
  exact (mem_tieBrokenVoronoiCell_iff.mp hj₁).symm.trans (mem_tieBrokenVoronoiCell_iff.mp hj₂)

/-- `tieBrokenVoronoiCell` covers `Finset.univ` unconditionally. -/
theorem biUnion_tieBrokenVoronoiCell_eq_univ [DecidableEq κ]
    (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ : ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) :
    Finset.univ.biUnion (tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q) = Finset.univ := by
  ext j; simp

/-- Per-drone contribution summed over `tieBrokenVoronoiCell` on `Fin n`. -/
noncomputable def tieBrokenDroneContribution
    (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ δ : ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (ψ : κ → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q i,
    δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j

theorem tieBrokenDroneContribution_def
    (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ δ : ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5))
    (ψ : κ → ℝ) (i : Fin n) :
    tieBrokenDroneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j ∈ tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q i,
        δ * coveragePerf (R i) zc fov σ₁ σ₂ (p i) (q j) * ψ j := rfl

/-- Unconditional partition identity
$-\sum_{i : \mathrm{Fin}\,n} I_i^{\mathrm{tb}} = -\sum_j \delta \max_i h(p_i, q_j) \psi_j$ holding
even when targets lie on Voronoi boundaries. -/
theorem neg_sum_tieBrokenDroneContribution_eq
    (R : Fin n → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (zc fov σ₁ σ₂ δ : ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin 4)) (q : κ → EuclideanSpace ℝ (Fin 5)) (ψ : κ → ℝ) :
    -∑ i, tieBrokenDroneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      -∑ j, δ * maxDronePerf R zc fov σ₁ σ₂ p (q j) * ψ j := by
  classical
  congr 1
  have hcongr : ∀ i : Fin n, tieBrokenDroneContribution R zc fov σ₁ σ₂ δ p q ψ i =
      ∑ j ∈ tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q i,
        δ * maxDronePerf R zc fov σ₁ σ₂ p (q j) * ψ j := fun i ↦ by
    rw [tieBrokenDroneContribution_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain rfl := mem_tieBrokenVoronoiCell_iff.mp hj; rw [coveragePerf_bestDroneIndex]
  simp_rw [hcongr]
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q) := by
    simpa only [Finset.coe_univ] using pairwiseDisjoint_tieBrokenVoronoiCell R zc fov σ₁ σ₂ p q
  rw [← Finset.sum_biUnion hdisj, biUnion_tieBrokenVoronoiCell_eq_univ]

end TieBrokenPartition

section Counterexample

/-- **Benchmark counterexample to the printed `≤` orientation in equation (11)**: for three
spatially separated drones (`Fin 3`) with `R = fun _ ↦ downwardCameraFrame`, benchmark parameters
`zc = 1`, `fov = π / 6`, `σ₁ = 13 / 100`, `σ₂ = 18 / 100`, `δ = 5`, states
$p_i \in [-1, 1]^2 \times [0, 2\pi) \times (0, \pi/2]$, target
$q_0 \in [-1, 1]^2 \times [0, 1/2] \times [-\pi, \pi) \times [\pi/6, \pi/2]$, and positive weight
`ψ = fun _ ↦ 1`, `NoVoronoiBoundary` holds, yet under `printedVoronoiCell`:
1. $-\sum_i \mathrm{printedDroneContribution}\dots i \ne -\sum_j 5 \max_i h(p_i, q_j) \psi_j$
   (refuting equation (9)), and
2. there is a drone `i` and target `0 ∈ printedVoronoiCell ... i` for which
   `maxDronePerf ... (q 0) ≠ coveragePerf ... (p i) (q 0)` (refuting the Appendix A equation (20)
   substitution $\dot{\psi}_j = -\delta h(p_i, q_j) \psi_j$). -/
theorem exists_printedVoronoiCell_sum_ne_objective_rate :
    ∃ (p : Fin 3 → EuclideanSpace ℝ (Fin 4)) (q : Fin 1 → EuclideanSpace ℝ (Fin 5)),
      let R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun _ ↦ downwardCameraFrame
      let ψ : Fin 1 → ℝ := fun _ ↦ 1
      Function.Injective (fun i ↦ dronePos2D (p i)) ∧
      (∀ i, IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} (p i) ∧
        0 < gimbalVert (p i)) ∧
      (∀ j, IsInVirtualSpace
        {w | w 0 ∈ Icc (-1) 1 ∧ w 1 ∈ Icc (-1) 1 ∧ w 2 ∈ Icc 0 (1 / 2)} (q j) ∧
        Real.pi / 6 ≤ viewVert (q j)) ∧
      (∀ j, 0 < ψ j) ∧
      NoVoronoiBoundary R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q ∧
      -∑ i : Fin 3, printedDroneContribution R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ i ≠
        -∑ j : Fin 1,
          5 * maxDronePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p (q j) * ψ j ∧
      ∃ i : Fin 3, (0 : Fin 1) ∈ printedVoronoiCell R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q i ∧
        maxDronePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p (q 0) ≠
          coveragePerf (R i) 1 (Real.pi / 6) (13 / 100) (18 / 100) (p i) (q 0) := by
  let R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun _ ↦ downwardCameraFrame
  let p : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    ![mkDroneState (-1) 0 0 (Real.pi / 12),
      mkDroneState 0 0 0 (Real.pi / 4),
      mkDroneState 1 0 0 (Real.pi / 2)]
  let q₀ : EuclideanSpace ℝ (Fin 5) := mkTargetPoint 0 0 0 0 (Real.pi / 4)
  let q : Fin 1 → EuclideanSpace ℝ (Fin 5) := fun _ ↦ q₀
  let ψ : Fin 1 → ℝ := fun _ ↦ 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hw0 : worldRelVec 1 (p 0) q₀ = WithLp.toLp 2 ![1, 0, -1] := by
    ext k; fin_cases k <;> simp [p, q₀, worldRelVec_def]
  have hw1 : worldRelVec 1 (p 1) q₀ = WithLp.toLp 2 ![0, 0, -1] := by
    ext k; fin_cases k <;> simp [p, q₀, worldRelVec_def]
  have hw2 : worldRelVec 1 (p 2) q₀ = WithLp.toLp 2 ![-1, 0, -1] := by
    ext k; fin_cases k <;> simp [p, q₀, worldRelVec_def]
  have hnw0 : ‖worldRelVec 1 (p 0) q₀‖ = Real.sqrt 2 := by
    rw [hw0, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
  have hnw1 : ‖worldRelVec 1 (p 1) q₀‖ = 1 := by
    rw [hw1, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
  have hnw2 : ‖worldRelVec 1 (p 2) q₀‖ = Real.sqrt 2 := by
    rw [hw2, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
  have hb0 : bodyRelVec downwardCameraFrame 1 (p 0) q₀ = WithLp.toLp 2 ![1, 0, 1] := by
    ext k; fin_cases k <;>
      simp [bodyRelVec_def, downwardCameraFrame_def, hw0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hb1 : bodyRelVec downwardCameraFrame 1 (p 1) q₀ = WithLp.toLp 2 ![0, 0, 1] := by
    ext k; fin_cases k <;>
      simp [bodyRelVec_def, downwardCameraFrame_def, hw1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hb2 : bodyRelVec downwardCameraFrame 1 (p 2) q₀ = WithLp.toLp 2 ![-1, 0, 1] := by
    ext k; fin_cases k <;>
      simp [bodyRelVec_def, downwardCameraFrame_def, hw2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hfov0 : fovPenalty downwardCameraFrame 1 (Real.pi / 6) (p 0) q₀ = 0 := by
    have hb0_sph : (WithLp.toLp 2 ![1, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3)) =
        Real.sqrt 2 • sphericalUnitVec 0 (Real.pi / 4) := by
      ext k; fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply,
          sphericalUnitVec_zero, Real.cos_zero, Real.cos_pi_div_four, one_mul, smul_eq_mul]
        field_simp; norm_num
      · simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, PiLp.smul_apply, Fin.isValue,
          sphericalUnitVec_two, Real.sin_pi_div_four, smul_eq_mul]
        field_simp; norm_num
    have hcos : fovCosine downwardCameraFrame 1 (p 0) q₀ = Real.cos (Real.pi / 6) := by
      rw [fovCosine_def, norm_bodyRelVec, hnw0, hb0, hb0_sph, real_inner_smul_right,
        opticalAxis_def]
      simp only [p, Matrix.cons_val_zero, gimbalHoriz_mkDroneState, gimbalVert_mkDroneState,
        inner_sphericalUnitVec_same_az]
      rw [mul_div_cancel_left₀ _ hsqrt2_ne]
      have hsub : Real.pi / 12 - Real.pi / 4 = -(Real.pi / 6) := by ring
      rw [hsub, Real.cos_neg]
    rw [fovPenalty_def, hcos, Real.arccos_cos (by positivity) (by linarith)]; ring
  have hfov1 : fovPenalty downwardCameraFrame 1 (Real.pi / 6) (p 1) q₀ = Real.pi ^ 2 / 144 := by
    have hcos : fovCosine downwardCameraFrame 1 (p 1) q₀ = Real.cos (Real.pi / 4) := by
      rw [fovCosine_def, norm_bodyRelVec, hnw1, div_one, hb1, PiLp.inner_apply,
        Fin.sum_univ_three]
      simp [p, Real.sin_pi_div_four, Real.cos_pi_div_four]
    rw [fovPenalty_def, hcos, Real.arccos_cos (by positivity) (by linarith)]; ring
  have hfov2 : fovPenalty downwardCameraFrame 1 (Real.pi / 6) (p 2) q₀ = Real.pi ^ 2 / 144 := by
    have hcos : fovCosine downwardCameraFrame 1 (p 2) q₀ = Real.cos (Real.pi / 4) := by
      rw [fovCosine_def, norm_bodyRelVec, hnw2, hb2, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [p, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons,
        opticalAxis_zero, opticalAxis_one, opticalAxis_two, gimbalHoriz_mkDroneState,
        gimbalVert_mkDroneState, Real.cos_pi_div_two, Real.sin_pi_div_two, RCLike.inner_apply,
        conj_trivial, Real.cos_pi_div_four]
      field_simp; norm_num
    rw [fovPenalty_def, hcos, Real.arccos_cos (by positivity) (by linarith)]; ring
  have hang0 : anglePenalty 1 (p 0) q₀ = Real.pi ^ 2 / 4 := by
    have hvc : viewCosine 1 (p 0) q₀ = 0 := by
      rw [viewCosine_def, hnw0, hw0, PiLp.inner_apply, Fin.sum_univ_three]
      simp [q₀, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [anglePenalty_def, hvc, Real.arccos_zero]; ring
  have hang1 : anglePenalty 1 (p 1) q₀ = 9 * Real.pi ^ 2 / 16 := by
    have hvc : viewCosine 1 (p 1) q₀ = Real.cos (3 * Real.pi / 4) := by
      rw [viewCosine_def, hnw1, div_one, hw1, PiLp.inner_apply, Fin.sum_univ_three]
      have h34 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h34, Real.cos_pi_sub]
      simp [q₀, Real.sin_pi_div_four, Real.cos_pi_div_four]
    rw [anglePenalty_def, hvc, Real.arccos_cos (by positivity) (by linarith)]; ring
  have hang2 : anglePenalty 1 (p 2) q₀ = Real.pi ^ 2 := by
    have hvc : viewCosine 1 (p 2) q₀ = -1 := by
      rw [viewCosine_def, hnw2, hw2, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [q₀, viewDir_zero, viewDir_one, viewDir_two, viewHoriz_mkTargetPoint,
        viewVert_mkTargetPoint, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four,
        Real.sin_pi_div_four, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp; norm_num
    rw [anglePenalty_def, hvc, Real.arccos_neg_one]
  let h : Fin 3 → ℝ := fun i ↦ coveragePerf (R i) 1 (Real.pi / 6) (13 / 100) (18 / 100) (p i) q₀
  have hh2_lt_1 : h 2 < h 1 := by
    dsimp only [h, R]
    rw [coveragePerf_def, coveragePerf_def, hfov2, hfov1, hang2, hang1,
      ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
    exact sub_pos.mp (by ring_nf; positivity)
  have hh1_lt_0 : h 1 < h 0 := by
    dsimp only [h, R]
    rw [coveragePerf_def, coveragePerf_def, hfov1, hfov0, hang1, hang0,
      ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
    exact sub_pos.mp (by ring_nf; positivity)
  have hh2_lt_0 : h 2 < h 0 := hh2_lt_1.trans hh1_lt_0
  have hnb : NoVoronoiBoundary R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q := by
    rw [noVoronoiBoundary_iff_strict]
    intro j; fin_cases j; refine ⟨0, fun k hk ↦ ?_⟩; fin_cases k
    · exact False.elim (hk rfl)
    · exact hh1_lt_0
    · exact hh2_lt_0
  have hmax_eq : maxDronePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q₀ = h 0 := by
    refine le_antisymm (maxDronePerf_le_iff.mpr fun k ↦ ?_)
      (le_maxDronePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q₀ 0)
    fin_cases k
    · exact le_rfl
    · exact hh1_lt_0.le
    · exact hh2_lt_0.le
  have hpv0 : printedVoronoiCell R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q 0 = ∅ := by
    ext j; fin_cases j
    simp only [mem_printedVoronoiCell_iff, Finset.notMem_empty, iff_false, not_forall]
    exact ⟨2, not_le.mpr hh2_lt_0⟩
  have hpv1 : printedVoronoiCell R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q 1 = ∅ := by
    ext j; fin_cases j
    simp only [mem_printedVoronoiCell_iff, Finset.notMem_empty, iff_false, not_forall]
    exact ⟨2, not_le.mpr hh2_lt_1⟩
  have hpv2_mem : (0 : Fin 1) ∈
      printedVoronoiCell R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q 2 := by
    rw [mem_printedVoronoiCell_iff]
    intro k; fin_cases k
    · exact hh2_lt_0.le
    · exact hh2_lt_1.le
    · exact le_rfl
  have hpv2 : printedVoronoiCell R 1 (Real.pi / 6) (13 / 100) (18 / 100) p q 2 = {0} := by
    ext j; fin_cases j; simp [hpv2_mem]
  have hsum_printed :
      ∑ i : Fin 3, printedDroneContribution R 1 (Real.pi / 6) (13 / 100) (18 / 100) 5 p q ψ i =
        5 * h 2 := by
    rw [Fin.sum_univ_three, printedDroneContribution_def, printedDroneContribution_def,
      printedDroneContribution_def, hpv0, hpv1, hpv2]
    simp [h, q, ψ]
  have hsum_true :
      ∑ j : Fin 1, 5 * maxDronePerf R 1 (Real.pi / 6) (13 / 100) (18 / 100) p (q j) * ψ j =
        5 * h 0 := by simp [q, ψ, hmax_eq]
  have hmem_drone : ∀ {x ϕ : ℝ}, x ∈ Icc (-1) 1 → 0 < ϕ → ϕ ≤ Real.pi / 2 →
      IsInDroneSpace {v | v 0 ∈ Icc (-1) 1 ∧ v 1 ∈ Icc (-1) 1} (mkDroneState x 0 0 ϕ) ∧
        0 < gimbalVert (mkDroneState x 0 0 ϕ) := fun hx hϕ0 hϕ1 ↦ by
    simp only [isInDroneSpace_iff, dronePos2D_mkDroneState, gimbalHoriz_mkDroneState,
      gimbalVert_mkDroneState]
    exact ⟨⟨⟨hx, by norm_num⟩, ⟨le_rfl, by positivity⟩, ⟨hϕ0.le, hϕ1⟩⟩, hϕ0⟩
  refine ⟨p, q, ?_, ?_, ?_, fun _ ↦ zero_lt_one, hnb, ?_, 2, hpv2_mem, ?_⟩
  · intro i₁ i₂ heq
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases i₁ <;> fin_cases i₂ <;> simp [p] at hx ⊢ <;> norm_num at hx
  · intro i; fin_cases i
    · exact hmem_drone (by norm_num) (by positivity) (by linarith)
    · exact hmem_drone (by norm_num) (by positivity) (by linarith)
    · exact hmem_drone (by norm_num) (by positivity) le_rfl
  · intro j; fin_cases j
    simp only [q, q₀, isInVirtualSpace_iff, targetPos3D_mkTargetPoint, viewHoriz_mkTargetPoint,
      viewVert_mkTargetPoint]
    exact ⟨⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by linarith, hpi⟩,
      ⟨by positivity, by linarith⟩⟩, by linarith⟩
  · rw [hsum_printed, hsum_true]; intro heq; linarith [hh2_lt_0]
  · rw [show q 0 = q₀ from rfl, hmax_eq]; exact hh2_lt_0.ne'

end Counterexample

end Papers.arxiv_2404_13915
