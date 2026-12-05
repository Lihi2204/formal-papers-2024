module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Yu, Yair Censor, Guojie Luo,
   "Floorplanning with I/O assignment via feasibility-seeking and superiorization methods",
   arXiv:2406.03165 (v1), https://arxiv.org/abs/2406.03165, DOI:
   https://doi.org/10.1109/TCAD.2024.3408106.. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.ParacontractingSequence
public import Papers.arxiv_2406_03165.Formulation
public import Papers.arxiv_2406_03165.ActiveIndices
public import Papers.arxiv_2406_03165.ImprovedRadius

/-!
# Local Convergence of Sequential MAP for Floorplanning

Formalizes the global attraction radii, local attractor theorems for basic floorplanning and
floorplanning with I/O pin assignment, Lyapunov stability of the one-sweep MAP operator, and a
concrete 3-module, 2-I/O intended-domain witness (`arXiv:2406.03165v1`, Sec. IV-A and Appendix B)
under standard Lean axioms.

## Main declarations

* `nonempty_univ_pairIdx`, `globalRoughRadius`, `globalImprovedRadius`, `globalImprovedRadius_pos`:
  global rough and improved attraction radii across all module pairs `i < j`.
* `IsSweepOrder.frequently_eq`, `IsSweepOrder.frequently_eq_equiv`: cyclic sweep schedules visit
  every constraint index infinitely often.
* `stable_local_attractor_of_radius`, `stable_local_attractor`, `stable_local_attractor_const`,
  `stable_local_attractor_rough`: local attractor theorems for basic floorplanning under varying and
  constant relaxations.
* `ioConstraintFamily`, `stable_local_attractor_io`: local attractor theorem extended to
  floorplanning with I/O pin assignment.
* `sweepMapSet`, `mem_sweepMapSet_iff`, `isLyapunovStable_sweepMap`: one-sweep sequential MAP
  operator and its Lyapunov stability at feasible floorplans.
* `witnessFloorplan`, `local_attractor_intended_witness`: concrete 3-module, 2-I/O intended-domain
  non-vacuity check.

## Source correspondence

* `tcad.tex` (`arXiv:2406.03165v1`, Sec. IV-A & Appendix B):
  - Definition 3 (Active Indices): `activeIndices`, `mem_activeIndices_iff_convexProjection_mem`.
  - Definition 4 (Escaping Distance): `escapingDist`, `escapingDist_eq_inf'`.
  - Definition 5 (Separating Distance): `separatingDist`, `separatingDist_eq_inf'`,
    `separatingDist_pos`.
  - Lemma 2 (rough attraction radius): `roughAttractionRadius`,
    `activeIndices_eq_of_mem_ball_rough`.
  - Lemma 3 (Appendix B): `card_activeIndices_bounds`, `card_activeIndices_eq_one_or_two`.
  - Lemma 4 (Appendix B): `k1AttractionRadius`, `k1AttractionRadius_pos`,
    `activeIndices_eq_of_mem_ball_k1`.
  - Lemma 5 (Appendix B): `hyperplaneGap`, `k2AttractionRadius`, `k2AttractionRadius_pos`,
    `activeIndices_subset_of_mem_ball_k2`.
  - Lemma 6 (Appendix B): `improvedAttractionRadius`, `improvedAttractionRadius_pos`,
    `activeIndices_subset_of_mem_ball_improved`.
  - Theorem 1 (Stable Local Attractor): `globalRoughRadius`, `globalImprovedRadius`,
    `stable_local_attractor`, `stable_local_attractor_const`, `stable_local_attractor_rough`,
    `stable_local_attractor_io`, `isLyapunovStable_sweepMap`.

## Standing modeling notes

* In Definitions 3 and 5, an infeasible directional piece `C_{i,j,k} = ∅` (when `w_i + w_j > W` or
  `h_i + h_j > H`) has empty metric projection; defining `activeIndices` via `metricProjSet`
  intersection and `separatingDist` via `Metric.infDist` on the union of non-active pieces avoids
  empty-set totalization artifacts while matching the finite minimum whenever all non-active pieces
  are nonempty.
* In Theorem 1, convergence to a common fixed point uses that each constraint index is visited
  infinitely often along the schedule (guaranteed by cyclic sweep order) and that relaxation
  parameters stay strictly inside `(0, 2)` (`[η, 2 - η]` with `η > 0`, or constant `λ ∈ (0, 2)`).
-/

namespace Papers.arxiv_2406_03165

open Filter Metric Set Topology

public section

/-! ### 1. Global Attraction Radii & Cyclic Sweep Schedules -/

/-- Nonemptiness of `PairIdx N` whenever `2 ≤ N`. -/
theorem nonempty_univ_pairIdx {N : ℕ} (hN : 2 ≤ N) :
    (Finset.univ : Finset (PairIdx N)).Nonempty :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩, Finset.mem_univ _⟩

/-- Global rough attraction radius across all module pairs `i < j` (defaulting to `1` if
`N < 2`). -/
noncomputable def globalRoughRadius (fp : Floorplan) (z_star : CoordSpace fp.totalDim) : ℝ :=
  if h : (Finset.univ : Finset (PairIdx fp.numModules)).Nonempty then
    Finset.univ.inf' h fun idx ↦ roughAttractionRadius fp idx.1.1 idx.1.2 z_star
  else 1

theorem globalRoughRadius_def (fp : Floorplan) (z_star : CoordSpace fp.totalDim) :
    globalRoughRadius fp z_star = if h : (Finset.univ : Finset (PairIdx fp.numModules)).Nonempty
      then Finset.univ.inf' h fun idx ↦ roughAttractionRadius fp idx.1.1 idx.1.2 z_star
      else 1 := by rfl

/-- When `2 ≤ fp.numModules`, `globalRoughRadius` equals the minimum over `PairIdx`. -/
theorem globalRoughRadius_eq_inf' {fp : Floorplan} (hN : 2 ≤ fp.numModules)
    (z_star : CoordSpace fp.totalDim) : globalRoughRadius fp z_star =
      Finset.univ.inf' (nonempty_univ_pairIdx hN) fun idx ↦
        roughAttractionRadius fp idx.1.1 idx.1.2 z_star := by
  rw [globalRoughRadius_def]; split_ifs with h
  · rfl
  · exact absurd (nonempty_univ_pairIdx hN) h

/-- Pairwise upper bound `globalRoughRadius fp z_star ≤ roughAttractionRadius fp i j z_star`. -/
theorem globalRoughRadius_le (fp : Floorplan) (z_star : CoordSpace fp.totalDim)
    (idx : PairIdx fp.numModules) :
    globalRoughRadius fp z_star ≤ roughAttractionRadius fp idx.1.1 idx.1.2 z_star := by
  have hne : (Finset.univ : Finset (PairIdx fp.numModules)).Nonempty := ⟨idx, Finset.mem_univ idx⟩
  rw [globalRoughRadius_def]; split_ifs
  exact Finset.inf'_le _ (Finset.mem_univ idx)

/-- Global improved attraction radius across all module pairs `i < j` (defaulting to `1` if
`N < 2`). -/
noncomputable def globalImprovedRadius (fp : Floorplan) (z_star : CoordSpace fp.totalDim) : ℝ :=
  if h : (Finset.univ : Finset (PairIdx fp.numModules)).Nonempty then
    Finset.univ.inf' h fun idx ↦ improvedAttractionRadius fp idx.1.1 idx.1.2 z_star
  else 1

theorem globalImprovedRadius_def (fp : Floorplan) (z_star : CoordSpace fp.totalDim) :
    globalImprovedRadius fp z_star = if h : (Finset.univ : Finset (PairIdx fp.numModules)).Nonempty
      then Finset.univ.inf' h fun idx ↦ improvedAttractionRadius fp idx.1.1 idx.1.2 z_star
      else 1 := by rfl

/-- When `2 ≤ fp.numModules`, `globalImprovedRadius` equals the minimum over `PairIdx`. -/
theorem globalImprovedRadius_eq_inf' {fp : Floorplan} (hN : 2 ≤ fp.numModules)
    (z_star : CoordSpace fp.totalDim) : globalImprovedRadius fp z_star =
      Finset.univ.inf' (nonempty_univ_pairIdx hN) fun idx ↦
        improvedAttractionRadius fp idx.1.1 idx.1.2 z_star := by
  rw [globalImprovedRadius_def]; split_ifs with h
  · rfl
  · exact absurd (nonempty_univ_pairIdx hN) h

/-- Pairwise upper bound
`globalImprovedRadius fp z_star ≤ improvedAttractionRadius fp i j z_star`. -/
theorem globalImprovedRadius_le (fp : Floorplan) (z_star : CoordSpace fp.totalDim)
    (idx : PairIdx fp.numModules) :
    globalImprovedRadius fp z_star ≤ improvedAttractionRadius fp idx.1.1 idx.1.2 z_star := by
  have hne : (Finset.univ : Finset (PairIdx fp.numModules)).Nonempty := ⟨idx, Finset.mem_univ idx⟩
  rw [globalImprovedRadius_def]; split_ifs
  exact Finset.inf'_le _ (Finset.mem_univ idx)

/-- Positivity of `globalImprovedRadius` at any feasible floorplan `z_star ∈ basicFeasibleSet fp`
when `fp.IsPositive` and `2 ≤ fp.numModules`. -/
theorem globalImprovedRadius_pos {fp : Floorplan} (hfp : fp.IsPositive) (hN : 2 ≤ fp.numModules)
    {z_star : CoordSpace fp.totalDim} (hz_star : z_star ∈ basicFeasibleSet fp) :
    0 < globalImprovedRadius fp z_star := by
  rw [globalImprovedRadius_eq_inf' hN, Finset.lt_inf'_iff]; intro idx _
  refine improvedAttractionRadius_pos hfp idx.2.ne one_ne_zero ?_
  rw [mem_setValuedFixedPoints_relaxedProjSet_iff one_ne_zero]
  exact mem_basicFeasibleSet_iff.mp hz_star idx.1.1 idx.1.2 idx.2

/-- Every cyclic sweep schedule `IsSweepOrder M t` visits each index infinitely often. -/
theorem IsSweepOrder.frequently_eq {M : ℕ} {t : ℕ → Fin M} (ht : IsSweepOrder M t) (i : Fin M) :
    Filter.Frequently (fun n ↦ t n = i) atTop := by
  rw [isSweepOrder_iff] at ht; refine frequently_atTop.mpr fun a ↦ ?_
  have hi : i ∈ Finset.univ.image (fun j : Fin M ↦ t (a * M + j.1)) := by
    rw [ht a]; exact Finset.mem_univ i
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
  exact ⟨a * M + j.1, (Nat.le_mul_of_pos_right a i.pos).trans (Nat.le_add_right _ _), hj⟩

/-- Transport of `IsSweepOrder.frequently_eq` along an equivalence `Fin M ≃ ι`. -/
theorem IsSweepOrder.frequently_eq_equiv {M : ℕ} {ι : Type*} (e : Fin M ≃ ι) {t : ℕ → Fin M}
    (ht : IsSweepOrder M t) (idx : ι) : Filter.Frequently (fun n ↦ e (t n) = idx) atTop :=
  (ht.frequently_eq (e.symm idx)).mono fun _ hn ↦ by rw [hn, Equiv.apply_symm_apply]

/-! ### 2. Local Attractor Theorems & I/O Extension -/

private theorem exists_activePiece_step {fp : Floorplan} {z_star x y : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ basicFeasibleSet fp) (idx : PairIdx fp.numModules)
    (hsub : activeIndices fp idx.1.1 idx.1.2 x ⊆ activeIndices fp idx.1.1 idx.1.2 z_star)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    (hy : y ∈ relaxedProjSet (pairConstraintSet fp idx.1.1 idx.1.2) lam x) :
    ∃ k : {k : RelPos // k ∈ activeIndices fp idx.1.1 idx.1.2 z_star},
      y = FixedPoint.relaxedConvexProj (pairConstraintPiece fp idx.1.1 idx.1.2 k.1) lam x ∧
        dist y z_star ≤ dist x z_star := by
  obtain ⟨k, hk_x, rfl⟩ :=
    (mem_relaxedProjSet_pairConstraintSet_iff_exists_activeIndices fp idx.1.1 idx.1.2 lam x y).mp hy
  have hk_s := hsub hk_x
  have hz_k := (mem_activeIndices_of_mem_pairConstraintSet_iff
    (mem_basicFeasibleSet_iff.mp hz_star idx.1.1 idx.1.2 idx.2)).mp hk_s
  let K := pairConstraintPiece fp idx.1.1 idx.1.2 k
  have hne : K.Nonempty := ⟨z_star, hz_k⟩
  have hcl := isClosed_pairConstraintPiece fp idx.1.1 idx.1.2 k
  have hcv := convex_pairConstraintPiece fp idx.1.1 idx.1.2 k
  have hnonexp := FixedPoint.isNonexpansiveOn_relaxedConvexProj hne hcl hcv hlam
    (mem_univ x) (mem_univ z_star)
  rw [FixedPoint.relaxedConvexProj_eq_self_of_mem hne hcl hcv lam hz_k] at hnonexp
  exact ⟨⟨k, hk_s⟩, rfl, by simpa only [dist_eq_norm] using hnonexp⟩

private theorem local_traj_stay_and_step {N : ℕ} {ι J : Type*} {C : ι → Set (CoordSpace N)}
    {K : J → Set (CoordSpace N)} {projOf : J → ι} {z_star : CoordSpace N} {r ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 r) {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) 2) {t : ℕ → ι}
    {z : ℕ → CoordSpace N} (htraj : IsSequentialMapTraj C lam t z) {n₀ : ℕ}
    (hn₀ : z n₀ ∈ ball z_star ε)
    (hstep : ∀ x y : CoordSpace N, x ∈ ball z_star r → ∀ c : ι, ∀ l ∈ Set.Icc (0 : ℝ) 2,
      y ∈ relaxedProjSet (C c) l x → ∃ j : J, projOf j = c ∧
        y = FixedPoint.relaxedConvexProj (K j) l x ∧ dist y z_star ≤ dist x z_star) :
    (∀ d, dist (z (n₀ + d)) z_star ≤ dist (z n₀) z_star) ∧ (∀ n ≥ n₀, z n ∈ ball z_star ε) ∧
      ∃ s : ℕ → J, (∀ d, projOf (s d) = t (n₀ + d)) ∧
        ∀ d, z (n₀ + (d + 1)) =
          FixedPoint.relaxedConvexProj (K (s d)) (lam (n₀ + d)) (z (n₀ + d)) := by
  rw [isSequentialMapTraj_iff] at htraj
  have hd_le : ∀ d : ℕ, dist (z (n₀ + d)) z_star ≤ dist (z n₀) z_star := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hin := mem_ball.mpr (ih.trans_lt ((mem_ball.mp hn₀).trans hε.2))
      obtain ⟨_, -, -, hd⟩ := hstep (z (n₀ + d)) (z (n₀ + d + 1)) hin (t (n₀ + d)) _
        (hlam (n₀ + d)) (htraj (n₀ + d))
      rw [← Nat.add_assoc]; exact hd.trans ih
  have hstay : ∀ n ≥ n₀, z n ∈ ball z_star ε := fun n hn ↦ by
    have hle := hd_le (n - n₀); rw [Nat.add_sub_of_le hn] at hle
    exact mem_ball.mpr (hle.trans_lt (mem_ball.mp hn₀))
  have hex : ∀ d : ℕ, ∃ j : J, projOf j = t (n₀ + d) ∧
      z (n₀ + (d + 1)) =
        FixedPoint.relaxedConvexProj (K j) (lam (n₀ + d)) (z (n₀ + d)) := fun d ↦ by
    have hin := mem_ball.mpr ((hd_le d).trans_lt ((mem_ball.mp hn₀).trans hε.2))
    obtain ⟨j, hp, heq, -⟩ := hstep (z (n₀ + d)) (z (n₀ + d + 1)) hin (t (n₀ + d)) _
      (hlam (n₀ + d)) (htraj (n₀ + d))
    rw [← Nat.add_assoc]; exact ⟨j, hp, heq⟩
  exact ⟨hd_le, hstay, fun d ↦ (hex d).choose, fun d ↦ (hex d).choose_spec.1,
    fun d ↦ (hex d).choose_spec.2⟩

private theorem pigeonhole_frequently_projOf {ι J : Type*} [Finite J] {projOf : J → ι}
    {t : ℕ → ι} {s : ℕ → J} {n₀ : ℕ} (hs : ∀ d, projOf (s d) = t (n₀ + d)) {c : ι}
    (hfreq : Filter.Frequently (fun n ↦ t n = c) atTop) :
    ∃ j : J, projOf j = c ∧ Filter.Frequently (fun d ↦ s d = j) atTop := by
  have hshift : Filter.Frequently (fun d ↦ t (n₀ + d) = c) atTop := by
    rw [frequently_atTop] at hfreq ⊢; intro a
    obtain ⟨m, hm, hmc⟩ := hfreq (n₀ + a)
    exact ⟨m - n₀, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
  by_contra hnone
  have hall : ∀ᶠ d in atTop, ∀ j : J, ¬(projOf j = c ∧ s d = j) :=
    eventually_all.mpr fun j ↦ by
      by_cases hpj : projOf j = c
      · exact (not_frequently.mp fun hfj ↦ hnone ⟨j, hpj, hfj⟩).mono fun _ hne h ↦ hne h.2
      · exact Filter.Eventually.of_forall fun _ h ↦ hpj h.1
  exact hshift (hall.mono fun d hd htc ↦ hd (s d) ⟨(hs d).trans htc, rfl⟩)

private theorem tendsto_of_shift {X : Type*} [TopologicalSpace X] {z : ℕ → X} {z_tilde : X}
    (n₀ : ℕ) (h : Tendsto (fun d ↦ z (n₀ + d)) atTop (𝓝 z_tilde)) :
    Tendsto z atTop (𝓝 z_tilde) :=
  (tendsto_add_atTop_iff_nat n₀).mp (by simpa only [Nat.add_comm] using h)

/-- General local attractor theorem for sequential MAP with any positive radius `r` on which active
indices stay contained in `activeIndices fp i j z_star`. -/
theorem stable_local_attractor_of_radius {fp : Floorplan}
    {lam_fixed : PairIdx fp.numModules → ℝ} (hlam_fixed : ∀ idx, lam_fixed idx ≠ 0)
    {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ ⋂ idx : PairIdx fp.numModules,
      setValuedFixedPoints
        (relaxedProjSet (pairConstraintSet fp idx.1.1 idx.1.2) (lam_fixed idx)))
    {r : ℝ} (hr : ∀ idx : PairIdx fp.numModules, ∀ w ∈ ball z_star r,
      activeIndices fp idx.1.1 idx.1.2 w ⊆ activeIndices fp idx.1.1 idx.1.2 z_star)
    {t : ℕ → PairIdx fp.numModules} (hfreq : ∀ idx, Filter.Frequently (fun n ↦ t n = idx) atTop)
    {lam : ℕ → ℝ} (hlam : ∃ η > 0, ∀ n, lam n ∈ Set.Icc η (2 - η))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 r) {z : ℕ → CoordSpace fp.totalDim}
    (htraj : IsSequentialMapTraj (fun idx ↦ pairConstraintSet fp idx.1.1 idx.1.2) lam t z)
    {n₀ : ℕ} (hn₀ : z n₀ ∈ ball z_star ε) :
    (∀ n ≥ n₀, z n ∈ ball z_star ε) ∧
      ∃ z_tilde ∈ (⋂ idx : PairIdx fp.numModules,
        setValuedFixedPoints
          (relaxedProjSet (pairConstraintSet fp idx.1.1 idx.1.2) (lam_fixed idx))) ∩
        ball z_star ε, Tendsto z atTop (𝓝 z_tilde) := by
  have hfeas_eq := iInter_setValuedFixedPoints_relaxedProjSet
    (fun idx : PairIdx fp.numModules ↦ pairConstraintSet fp idx.1.1 idx.1.2) lam_fixed hlam_fixed
  have hz_feas : z_star ∈ basicFeasibleSet fp := by rwa [basicFeasibleSet_def, ← hfeas_eq]
  obtain ⟨η, hη, hlam_η⟩ := hlam
  let J := Σ idx : PairIdx fp.numModules,
    {k : RelPos // k ∈ activeIndices fp idx.1.1 idx.1.2 z_star}
  let K_fam : J → Set (CoordSpace fp.totalDim) :=
    fun j ↦ pairConstraintPiece fp j.1.1.1 j.1.1.2 j.2.1
  obtain ⟨hd_le, hstay, s, hs_proj, hs_step⟩ := local_traj_stay_and_step (K := K_fam)
    (projOf := Sigma.fst) hε (fun n ↦ ⟨by linarith [(hlam_η n).1], by linarith [(hlam_η n).2]⟩)
    htraj hn₀ fun x y hx idx l hl hy ↦ by
      obtain ⟨k, heq, hd⟩ := exists_activePiece_step hz_feas idx (hr idx x hx) hl hy
      exact ⟨⟨idx, k⟩, rfl, heq, hd⟩
  have hz_K : ∀ j : J, z_star ∈ K_fam j := fun j ↦ (mem_activeIndices_of_mem_pairConstraintSet_iff
    (mem_basicFeasibleSet_iff.mp hz_feas j.1.1.1 j.1.1.2 j.1.2)).mp j.2.2
  have hK : ∀ j : J, (K_fam j).Nonempty ∧ IsClosed (K_fam j) ∧ Convex ℝ (K_fam j) := fun j ↦
    ⟨⟨z_star, hz_K j⟩, isClosed_pairConstraintPiece _ _ _ _, convex_pairConstraintPiece _ _ _ _⟩
  obtain ⟨z_tilde, hlim, hfix⟩ := FixedPoint.tendsto_relaxedConvexProj_varying hK
    ⟨z_star, mem_iInter.mpr hz_K⟩ hη (fun d ↦ hlam_η (n₀ + d)) (z := fun d ↦ z (n₀ + d)) hs_step
  have hcl := isClosed_closedBall.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun d ↦ mem_closedBall.mpr (hd_le d))
  refine ⟨hstay, z_tilde, ⟨hfeas_eq.symm ▸ mem_iInter.mpr fun idx ↦ ?_,
    mem_ball.mpr ((mem_closedBall.mp hcl).trans_lt (mem_ball.mp hn₀))⟩, tendsto_of_shift n₀ hlim⟩
  obtain ⟨j, rfl, hfj⟩ := pigeonhole_frequently_projOf hs_proj (hfreq idx)
  exact mem_pairConstraintSet_iff.mpr ⟨j.2.1, hfix j hfj⟩

/-- **Stable Local Attractor Theorem** (improved radius `globalImprovedRadius fp z_star`): once a
sequential MAP trajectory with uniformly bounded relaxations `lam n ∈ [η, 2 - η]` (`η > 0`) and
infinitely-often-visited constraints enters `ball z_star ε` (`0 < ε < globalImprovedRadius`), all
subsequent iterates remain in `ball z_star ε` and converge to a common fixed point in
`ball z_star ε`. -/
theorem stable_local_attractor {fp : Floorplan} (hfp : fp.IsPositive)
    {lam_fixed : PairIdx fp.numModules → ℝ} (hlam_fixed : ∀ idx, lam_fixed idx ≠ 0)
    {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ ⋂ idx : PairIdx fp.numModules,
      setValuedFixedPoints
        (relaxedProjSet (pairConstraintSet fp idx.1.1 idx.1.2) (lam_fixed idx)))
    {t : ℕ → PairIdx fp.numModules} (hfreq : ∀ idx, Filter.Frequently (fun n ↦ t n = idx) atTop)
    {lam : ℕ → ℝ} (hlam : ∃ η > 0, ∀ n, lam n ∈ Set.Icc η (2 - η))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (globalImprovedRadius fp z_star))
    {z : ℕ → CoordSpace fp.totalDim}
    (htraj : IsSequentialMapTraj (fun idx ↦ pairConstraintSet fp idx.1.1 idx.1.2) lam t z)
    {n₀ : ℕ} (hn₀ : z n₀ ∈ ball z_star ε) :
    (∀ n ≥ n₀, z n ∈ ball z_star ε) ∧
      ∃ z_tilde ∈ (⋂ idx : PairIdx fp.numModules,
        setValuedFixedPoints
          (relaxedProjSet (pairConstraintSet fp idx.1.1 idx.1.2) (lam_fixed idx))) ∩
        ball z_star ε, Tendsto z atTop (𝓝 z_tilde) :=
  stable_local_attractor_of_radius hlam_fixed hz_star (fun idx _ hw ↦
    activeIndices_subset_of_mem_ball_improved hfp idx.2.ne (hlam_fixed idx)
      (mem_iInter.mp hz_star idx) (ball_subset_ball (globalImprovedRadius_le fp z_star idx) hw))
    hfreq hlam hε htraj hn₀

/-- Constant-relaxation (`lam ∈ (0, 2)`) specialization of the local attractor theorem, proved
directly via `FixedPoint.tendsto_relaxedConvexProj_const`. -/
theorem stable_local_attractor_const {fp : Floorplan} (hfp : fp.IsPositive)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    {z_star : CoordSpace fp.totalDim} (hz_star : z_star ∈ basicFeasibleSet fp)
    {t : ℕ → PairIdx fp.numModules} (hfreq : ∀ idx, Filter.Frequently (fun n ↦ t n = idx) atTop)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (globalImprovedRadius fp z_star))
    {z : ℕ → CoordSpace fp.totalDim}
    (htraj : IsSequentialMapTraj (fun idx ↦ pairConstraintSet fp idx.1.1 idx.1.2)
      (fun _ ↦ lam) t z)
    {n₀ : ℕ} (hn₀ : z n₀ ∈ ball z_star ε) :
    (∀ n ≥ n₀, z n ∈ ball z_star ε) ∧
      ∃ z_tilde ∈ basicFeasibleSet fp ∩ ball z_star ε, Tendsto z atTop (𝓝 z_tilde) := by
  let J := Σ idx : PairIdx fp.numModules,
    {k : RelPos // k ∈ activeIndices fp idx.1.1 idx.1.2 z_star}
  let K_fam : J → Set (CoordSpace fp.totalDim) :=
    fun j ↦ pairConstraintPiece fp j.1.1.1 j.1.1.2 j.2.1
  obtain ⟨hd_le, hstay, s, hs_proj, hs_step⟩ := local_traj_stay_and_step (K := K_fam)
    (projOf := Sigma.fst) hε (fun _ ↦ ⟨hlam.1.le, hlam.2.le⟩) htraj hn₀ fun x y hx idx l hl hy ↦ by
      have hsub := activeIndices_subset_of_mem_ball_improved hfp idx.2.ne hlam.1.ne'
        ((mem_setValuedFixedPoints_relaxedProjSet_iff hlam.1.ne').mpr
          (mem_basicFeasibleSet_iff.mp hz_star idx.1.1 idx.1.2 idx.2))
        (ball_subset_ball (globalImprovedRadius_le fp z_star idx) hx)
      obtain ⟨k, heq, hd⟩ := exists_activePiece_step hz_star idx hsub hl hy
      exact ⟨⟨idx, k⟩, rfl, heq, hd⟩
  have hz_K : ∀ j : J, z_star ∈ K_fam j := fun j ↦ (mem_activeIndices_of_mem_pairConstraintSet_iff
    (mem_basicFeasibleSet_iff.mp hz_star j.1.1.1 j.1.1.2 j.1.2)).mp j.2.2
  have hK : ∀ j : J, (K_fam j).Nonempty ∧ IsClosed (K_fam j) ∧ Convex ℝ (K_fam j) := fun j ↦
    ⟨⟨z_star, hz_K j⟩, isClosed_pairConstraintPiece _ _ _ _, convex_pairConstraintPiece _ _ _ _⟩
  obtain ⟨z_tilde, hlim, hfix⟩ := FixedPoint.tendsto_relaxedConvexProj_const hK
    ⟨z_star, mem_iInter.mpr hz_K⟩ hlam (z := fun d ↦ z (n₀ + d)) hs_step
  have hcl := isClosed_closedBall.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun d ↦ mem_closedBall.mpr (hd_le d))
  refine ⟨hstay, z_tilde, ⟨basicFeasibleSet_def fp ▸ mem_iInter.mpr fun idx ↦ ?_,
    mem_ball.mpr ((mem_closedBall.mp hcl).trans_lt (mem_ball.mp hn₀))⟩, tendsto_of_shift n₀ hlim⟩
  obtain ⟨j, rfl, hfj⟩ := pigeonhole_frequently_projOf hs_proj (hfreq idx)
  exact mem_pairConstraintSet_iff.mpr ⟨j.2.1, hfix j hfj⟩

/-- Local attractor theorem under the rough attraction radius `globalRoughRadius fp z_star`. -/
theorem stable_local_attractor_rough {fp : Floorplan}
    {lam_fixed : PairIdx fp.numModules → ℝ} (hlam_fixed : ∀ idx, lam_fixed idx ≠ 0)
    {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ ⋂ idx : PairIdx fp.numModules,
      setValuedFixedPoints
        (relaxedProjSet (pairConstraintSet fp idx.1.1 idx.1.2) (lam_fixed idx)))
    {t : ℕ → PairIdx fp.numModules} (hfreq : ∀ idx, Filter.Frequently (fun n ↦ t n = idx) atTop)
    {lam : ℕ → ℝ} (hlam : ∃ η > 0, ∀ n, lam n ∈ Set.Icc η (2 - η))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (globalRoughRadius fp z_star))
    {z : ℕ → CoordSpace fp.totalDim}
    (htraj : IsSequentialMapTraj (fun idx ↦ pairConstraintSet fp idx.1.1 idx.1.2) lam t z)
    {n₀ : ℕ} (hn₀ : z n₀ ∈ ball z_star ε) :
    (∀ n ≥ n₀, z n ∈ ball z_star ε) ∧
      ∃ z_tilde ∈ (⋂ idx : PairIdx fp.numModules,
        setValuedFixedPoints
          (relaxedProjSet (pairConstraintSet fp idx.1.1 idx.1.2) (lam_fixed idx))) ∩
        ball z_star ε, Tendsto z atTop (𝓝 z_tilde) :=
  stable_local_attractor_of_radius hlam_fixed hz_star (fun idx _ hw ↦
    (activeIndices_eq_of_mem_ball_rough (hlam_fixed idx) (mem_iInter.mp hz_star idx)
      (ball_subset_ball (globalRoughRadius_le fp z_star idx) hw)).subset)
    hfreq hlam hε htraj hn₀

/-- Indexed constraint family combining pairwise module constraints and I/O pin boundary-side
constraints. -/
def ioConstraintFamily (fp : Floorplan) (ioSide : Fin fp.numIO → RelPos) :
    PairIdx fp.numModules ⊕ Fin fp.numIO → Set (CoordSpace fp.totalDim)
  | .inl idx => pairConstraintSet fp idx.1.1 idx.1.2
  | .inr p => ioPinSideSet fp p (ioSide p)

theorem ioConstraintFamily_def (fp : Floorplan) (ioSide : Fin fp.numIO → RelPos)
    (c : PairIdx fp.numModules ⊕ Fin fp.numIO) :
    ioConstraintFamily fp ioSide c = match c with
      | .inl idx => pairConstraintSet fp idx.1.1 idx.1.2
      | .inr p => ioPinSideSet fp p (ioSide p) := by cases c <;> rfl

/-- Local attractor theorem extended to floorplanning with I/O pin assignment: sequential MAP over
`ioConstraintFamily fp ioSide` converges locally to `ioFeasibleSet fp ioSide ∩ ball z_star ε`. -/
theorem stable_local_attractor_io {fp : Floorplan} (hfp : fp.IsPositive)
    {ioSide : Fin fp.numIO → RelPos} {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ ioFeasibleSet fp ioSide)
    {t : ℕ → PairIdx fp.numModules ⊕ Fin fp.numIO}
    (hfreq : ∀ c, Filter.Frequently (fun n ↦ t n = c) atTop)
    {lam : ℕ → ℝ} (hlam : ∃ η > 0, ∀ n, lam n ∈ Set.Icc η (2 - η))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (globalImprovedRadius fp z_star))
    {z : ℕ → CoordSpace fp.totalDim}
    (htraj : IsSequentialMapTraj (ioConstraintFamily fp ioSide) lam t z)
    {n₀ : ℕ} (hn₀ : z n₀ ∈ ball z_star ε) :
    (∀ n ≥ n₀, z n ∈ ball z_star ε) ∧
      ∃ z_tilde ∈ ioFeasibleSet fp ioSide ∩ ball z_star ε, Tendsto z atTop (𝓝 z_tilde) := by
  obtain ⟨hz_basic, hz_io⟩ := mem_ioFeasibleSet_iff.mp hz_star
  obtain ⟨η, hη, hlam_η⟩ := hlam
  let J := (Σ idx : PairIdx fp.numModules,
    {k : RelPos // k ∈ activeIndices fp idx.1.1 idx.1.2 z_star}) ⊕ Fin fp.numIO
  let K_fam : J → Set (CoordSpace fp.totalDim)
    | .inl j => pairConstraintPiece fp j.1.1.1 j.1.1.2 j.2.1
    | .inr p => ioPinSideSet fp p (ioSide p)
  obtain ⟨hd_le, hstay, s, hs_proj, hs_step⟩ := local_traj_stay_and_step (K := K_fam)
    (projOf := Sum.map Sigma.fst id) hε
    (fun n ↦ ⟨by linarith [(hlam_η n).1], by linarith [(hlam_η n).2]⟩) htraj hn₀
    fun x y hx c l hl hy ↦ by
      rw [ioConstraintFamily_def] at hy; cases c with
      | inl idx =>
        have hsub := activeIndices_subset_of_mem_ball_improved hfp idx.2.ne one_ne_zero
          ((mem_setValuedFixedPoints_relaxedProjSet_iff one_ne_zero).mpr
            (mem_basicFeasibleSet_iff.mp hz_basic idx.1.1 idx.1.2 idx.2))
          (ball_subset_ball (globalImprovedRadius_le fp z_star idx) hx)
        obtain ⟨k, heq, hd⟩ := exists_activePiece_step hz_basic idx hsub hl hy
        exact ⟨.inl ⟨idx, k⟩, rfl, heq, hd⟩
      | inr p =>
        have hne : (ioPinSideSet fp p (ioSide p)).Nonempty := ⟨z_star, hz_io p⟩
        have hcl := isClosed_ioPinSideSet fp p (ioSide p)
        have hcv := convex_ioPinSideSet fp p (ioSide p)
        have heq := (mem_relaxedProjSet_convex_iff hne hcl hcv).mp hy
        have hnonexp := FixedPoint.isNonexpansiveOn_relaxedConvexProj hne hcl hcv hl
          (mem_univ x) (mem_univ z_star)
        rw [FixedPoint.relaxedConvexProj_eq_self_of_mem hne hcl hcv l (hz_io p)] at hnonexp
        exact ⟨.inr p, rfl, heq, heq ▸ by simpa only [dist_eq_norm] using hnonexp⟩
  have hz_K : ∀ j : J, z_star ∈ K_fam j := fun j ↦ by
    cases j with
    | inl j => exact (mem_activeIndices_of_mem_pairConstraintSet_iff
        (mem_basicFeasibleSet_iff.mp hz_basic j.1.1.1 j.1.1.2 j.1.2)).mp j.2.2
    | inr p => exact hz_io p
  have hK : ∀ j : J, (K_fam j).Nonempty ∧ IsClosed (K_fam j) ∧ Convex ℝ (K_fam j) := fun j ↦ by
    cases j with
    | inl j => exact ⟨⟨z_star, hz_K (.inl j)⟩, isClosed_pairConstraintPiece _ _ _ _,
        convex_pairConstraintPiece _ _ _ _⟩
    | inr p => exact ⟨⟨z_star, hz_io p⟩, isClosed_ioPinSideSet _ _ _, convex_ioPinSideSet _ _ _⟩
  obtain ⟨z_tilde, hlim, hfix⟩ := FixedPoint.tendsto_relaxedConvexProj_varying hK
    ⟨z_star, mem_iInter.mpr hz_K⟩ hη (fun d ↦ hlam_η (n₀ + d)) (z := fun d ↦ z (n₀ + d)) hs_step
  have hcl := isClosed_closedBall.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun d ↦ mem_closedBall.mpr (hd_le d))
  refine ⟨hstay, z_tilde, ⟨mem_ioFeasibleSet_iff.mpr ⟨basicFeasibleSet_def fp ▸ mem_iInter.mpr
    fun idx ↦ ?_, fun p ↦ ?_⟩, mem_ball.mpr ((mem_closedBall.mp hcl).trans_lt (mem_ball.mp hn₀))⟩,
    tendsto_of_shift n₀ hlim⟩
  · obtain ⟨j, hj, hfj⟩ := pigeonhole_frequently_projOf hs_proj (hfreq (.inl idx))
    rcases j with ⟨idx', k⟩ | _
    · cases hj; exact mem_pairConstraintSet_iff.mpr ⟨k.1, hfix _ hfj⟩
    · cases hj
  · obtain ⟨j, hj, hfj⟩ := pigeonhole_frequently_projOf hs_proj (hfreq (.inr p))
    rcases j with _ | p'
    · cases hj
    · cases hj; exact hfix (.inr p') hfj

/-! ### 3. One-Sweep Lyapunov Stability & Intended-Domain Witness -/

/-- Set-valued one-sweep MAP operator composing `M` sequential relaxed projections along `order`. -/
def sweepMapSet (fp : Floorplan) (lam : ℝ) {M : ℕ} (order : Fin M → PairIdx fp.numModules)
    (z : CoordSpace fp.totalDim) : Set (CoordSpace fp.totalDim) :=
  {w | ∃ u : Fin (M + 1) → CoordSpace fp.totalDim, u 0 = z ∧ u (Fin.last M) = w ∧
    ∀ s : Fin M, u s.succ ∈
      relaxedProjSet (pairConstraintSet fp (order s).1.1 (order s).1.2) lam (u s.castSucc)}

theorem sweepMapSet_def (fp : Floorplan) (lam : ℝ) {M : ℕ}
    (order : Fin M → PairIdx fp.numModules) (z : CoordSpace fp.totalDim) :
    sweepMapSet fp lam order z =
      {w | ∃ u : Fin (M + 1) → CoordSpace fp.totalDim, u 0 = z ∧ u (Fin.last M) = w ∧
        ∀ s : Fin M, u s.succ ∈
          relaxedProjSet (pairConstraintSet fp (order s).1.1 (order s).1.2) lam (u s.castSucc)} :=
  by rfl

@[simp, grind =] theorem mem_sweepMapSet_iff {fp : Floorplan} {lam : ℝ} {M : ℕ}
    {order : Fin M → PairIdx fp.numModules} {z w : CoordSpace fp.totalDim} :
    w ∈ sweepMapSet fp lam order z ↔
      ∃ u : Fin (M + 1) → CoordSpace fp.totalDim, u 0 = z ∧ u (Fin.last M) = w ∧
        ∀ s : Fin M, u s.succ ∈
          relaxedProjSet (pairConstraintSet fp (order s).1.1 (order s).1.2) lam (u s.castSucc) :=
  Iff.rfl

/-- Lyapunov stability of the one-sweep MAP operator `sweepMapSet fp lam order` (`lam ∈ (0, 2)`) at
every feasible floorplan `z_star ∈ basicFeasibleSet fp` when `fp.IsPositive` and
`2 ≤ fp.numModules`. -/
theorem isLyapunovStable_sweepMap {fp : Floorplan} (hfp : fp.IsPositive)
    (hN : 2 ≤ fp.numModules) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) {M : ℕ}
    (order : Fin M → PairIdx fp.numModules) {z_star : CoordSpace fp.totalDim}
    (hz_star : z_star ∈ basicFeasibleSet fp) :
    IsLyapunovStable (sweepMapSet fp lam order) z_star := by
  rw [isLyapunovStable_iff]; refine ⟨?_, fun ε hε ↦ ?_⟩
  · rw [mem_setValuedFixedPoints_iff, mem_sweepMapSet_iff]
    exact ⟨fun _ ↦ z_star, rfl, rfl, fun s ↦ self_mem_relaxedProjSet lam
      (mem_basicFeasibleSet_iff.mp hz_star (order s).1.1 (order s).1.2 (order s).2)⟩
  · let δ := min ε (globalImprovedRadius fp z_star)
    refine ⟨δ, lt_min hε (globalImprovedRadius_pos hfp hN hz_star), fun z hz0 hstep n _ ↦ ?_⟩
    have hall : ∀ k : ℕ, z k ∈ ball z_star δ := fun k ↦ by
      induction k with
      | zero => exact hz0
      | succ k ih =>
        obtain ⟨u, hu0, huM, hus⟩ := mem_sweepMapSet_iff.mp (hstep k)
        have hub : ∀ m : Fin (M + 1), u m ∈ ball z_star δ := Fin.induction (hu0.symm ▸ ih)
          fun m ihm ↦ by
            have hsub := activeIndices_subset_of_mem_ball_improved hfp (order m).2.ne hlam.1.ne'
              ((mem_setValuedFixedPoints_relaxedProjSet_iff hlam.1.ne').mpr
                (mem_basicFeasibleSet_iff.mp hz_star (order m).1.1 (order m).1.2 (order m).2))
              (ball_subset_ball (globalImprovedRadius_le fp z_star (order m))
                (ball_subset_ball (min_le_right _ _) ihm))
            obtain ⟨_, -, hd⟩ := exists_activePiece_step hz_star (order m) hsub
              ⟨hlam.1.le, hlam.2.le⟩ (hus m)
            exact mem_ball.mpr (hd.trans_lt (mem_ball.mp ihm))
        exact huM ▸ hub (Fin.last M)
    exact ball_subset_ball (min_le_left _ _) (hall n)

end

@[expose] public section

/-- Concrete 3-module, 2-I/O floorplan (`W = 10`, `H = 10`, `w = ![2, 3, 2]`, `h = ![2, 2, 3]`) for
intended-domain non-vacuity verification. -/
def witnessFloorplan : Floorplan where
  numModules := 3
  numIO := 2
  dieWidth := 10
  dieHeight := 10
  width := ![2, 3, 2]
  height := ![2, 2, 3]

end

public section

/-- Intended-domain non-vacuity check on a 3-module, 2-I/O floorplan: constructs a feasible
floorplan `z_star ∈ basicFeasibleSet witnessFloorplan`, an overlapping initial configuration
`z₀ ∉ basicFeasibleSet witnessFloorplan` inside
`ball z_star (globalImprovedRadius witnessFloorplan z_star / 2)`, and a cyclic schedule satisfying
all hypotheses of `stable_local_attractor`. -/
theorem local_attractor_intended_witness :
    ∃ (z_star z₀ : CoordSpace witnessFloorplan.totalDim)
      (t : ℕ → PairIdx witnessFloorplan.numModules),
      witnessFloorplan.IsPositive ∧ 2 ≤ witnessFloorplan.numModules ∧
      z_star ∈ basicFeasibleSet witnessFloorplan ∧
      z₀ ∉ basicFeasibleSet witnessFloorplan ∧
      0 < globalImprovedRadius witnessFloorplan z_star ∧
      z₀ ∈ ball z_star (globalImprovedRadius witnessFloorplan z_star / 2) ∧
      (∀ idx, Filter.Frequently (fun n ↦ t n = idx) atTop) := by
  let wf := witnessFloorplan
  have hw_val : ∀ i : Fin wf.numModules, wf.width i =
      if i.1 = 0 then 2 else if i.1 = 1 then 3 else 2 := by
    change ∀ i : Fin 3, (![2, 3, 2] : Fin 3 → ℝ) i = _
    intro i; fin_cases i <;> norm_num
  have hh_val : ∀ i : Fin wf.numModules, wf.height i =
      if i.1 = 0 then 2 else if i.1 = 1 then 2 else 3 := by
    change ∀ i : Fin 3, (![2, 2, 3] : Fin 3 → ℝ) i = _
    intro i; fin_cases i <;> norm_num
  have hfp : wf.IsPositive := wf.isPositive_iff.mpr
    ⟨by norm_num [wf, witnessFloorplan], by norm_num [wf, witnessFloorplan],
      fun i ↦ by rw [hw_val i]; split_ifs <;> norm_num,
      fun i ↦ by rw [hh_val i]; split_ifs <;> norm_num⟩
  let xs : Fin wf.totalDim → ℝ := fun k ↦ if k.1 = 0 then 1 else if k.1 = 1 then 4 else 7
  let ys : Fin wf.totalDim → ℝ := fun k ↦ if k.1 = 0 then 1 else if k.1 = 1 then 4 else 6
  let z_star : CoordSpace wf.totalDim := mkCoord xs ys
  let m1 : Fin wf.numModules := ⟨1, by decide⟩
  let m2 : Fin wf.numModules := ⟨2, by decide⟩
  let z₀ : CoordSpace wf.totalDim :=
    updateTwo z_star (xModIdx wf m1) (yModIdx wf m1) (21 / 5) (21 / 5)
  have hLB : ∀ idx : PairIdx wf.numModules,
      z_star ∈ pairConstraintPiece wf idx.1.1 idx.1.2 .L ∧
        z_star ∈ pairConstraintPiece wf idx.1.1 idx.1.2 .B := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    have hij_v : i.1 < j.1 := hij; have hj_v : j.1 < 3 := j.2
    simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
      mem_boundaryXSet_iff, mem_boundaryYSet_iff, z_star, xMod_mkCoord, yMod_mkCoord,
      hw_val, hh_val, xs, ys, Fin.val_castAdd]
    have hW : wf.dieWidth = 10 := rfl; have hH : wf.dieHeight = 10 := rfl
    rw [hW, hH]; split_ifs <;> first | omega | norm_num
  have hz_star : z_star ∈ basicFeasibleSet wf :=
    basicFeasibleSet_def wf ▸ mem_iInter.mpr fun idx ↦ mem_pairConstraintSet_iff.mpr
      ⟨.L, (hLB idx).1⟩
  have hz₀_not : z₀ ∉ basicFeasibleSet wf := fun hmem ↦ by
    have hp := (pairConstraintSet_eq_nonOverlapSet_inter_pairBoundarySet wf m1 m2 ▸
      mem_basicFeasibleSet_iff.mp hmem m1 m2 (Fin.mk_lt_mk.mpr (by decide))).1
    have hno := mem_nonOverlapSet_iff_or.mp hp
    have hx1 : xMod wf z₀ m1 = 21 / 5 :=
      updateTwo_apply_fst z_star (yModIdx_ne_xModIdx wf m1 m1).symm _ _
    have hy1 : yMod wf z₀ m1 = 21 / 5 := updateTwo_apply_snd z_star _ _ _ _
    have hx2 : xMod wf z₀ m2 = 7 := by
      have hne : xModIdx wf m2 ≠ xModIdx wf m1 := fun h ↦ by cases congrArg Fin.val h
      exact (updateTwo_apply_other z_star hne (yModIdx_ne_xModIdx wf m1 m2).symm _ _).trans
        (by change xMod wf z_star m2 = 7; rw [xMod_mkCoord]; norm_num [xs, m2])
    have hy2 : yMod wf z₀ m2 = 6 := by
      have hne : yModIdx wf m2 ≠ yModIdx wf m1 := fun h ↦ by
        have hv : wf.numModules + wf.numIO + 2 = wf.numModules + wf.numIO + 1 := congrArg Fin.val h
        omega
      exact (updateTwo_apply_other z_star (yModIdx_ne_xModIdx wf m2 m1) hne _ _).trans
        (by change yMod wf z_star m2 = 6; rw [yMod_mkCoord]; norm_num [ys, m2])
    rw [hx1, hx2, hy1, hy2, hw_val m1, hw_val m2, hh_val m1, hh_val m2] at hno
    norm_num [m1, m2] at hno
  have hrad_ge : Real.sqrt 2 ≤ globalImprovedRadius wf z_star := by
    rw [globalImprovedRadius_eq_inf' (by decide : 2 ≤ wf.numModules), Finset.le_inf'_iff]
    intro idx _
    have hz_idx : z_star ∈ pairConstraintSet wf idx.1.1 idx.1.2 :=
      mem_pairConstraintSet_iff.mpr ⟨.L, (hLB idx).1⟩
    have hz_fp := (mem_setValuedFixedPoints_relaxedProjSet_iff one_ne_zero).mpr hz_idx
    have hsub : ({RelPos.L, RelPos.B} : Finset RelPos) ⊆
        activeIndices wf idx.1.1 idx.1.2 z_star := by
      intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact (mem_activeIndices_of_mem_pairConstraintSet_iff hz_idx).mpr (hLB idx).1
      · exact Finset.mem_singleton.mp hk' ▸
          (mem_activeIndices_of_mem_pairConstraintSet_iff hz_idx).mpr (hLB idx).2
    have hge2 : 2 ≤ (activeIndices wf idx.1.1 idx.1.2 z_star).card :=
      (by decide : ({RelPos.L, RelPos.B} : Finset RelPos).card = 2) ▸ Finset.card_le_card hsub
    have hcard2 : (activeIndices wf idx.1.1 idx.1.2 z_star).card = 2 := by
      have hb := card_activeIndices_bounds hfp one_ne_zero hz_fp; omega
    rw [improvedAttractionRadius_def, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (by omega)]
    refine (?_ : Real.sqrt 2 ≤ _).trans (le_k2AttractionRadius hfp one_ne_zero hz_fp hcard2)
    have hij_v : idx.1.1.1 < idx.1.2.1 := idx.2; have hj_v : idx.1.2.1 < 3 := idx.1.2.2
    have hw4 : (4 : ℝ) ≤ wf.width idx.1.1 + wf.width idx.1.2 := by
      rw [hw_val, hw_val]; split_ifs <;> first | omega | norm_num
    have hh4 : (4 : ℝ) ≤ wf.height idx.1.1 + wf.height idx.1.2 := by
      rw [hh_val, hh_val]; split_ifs <;> first | omega | norm_num
    have hsq : Real.sqrt 2 = 4 / (2 * Real.sqrt 2) := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    conv_lhs => rw [hsq]
    exact le_min (div_le_div_of_nonneg_right hw4 (by positivity))
      (div_le_div_of_nonneg_right hh4 (by positivity))
  have hdist_sq : dist z₀ z_star ^ 2 = 2 / 25 := by
    have hsub := dist_sq_sub_dist_sq_updateTwo z_star z_star
      (yModIdx_ne_xModIdx wf m1 m1).symm (21 / 5) (21 / 5)
    have hx1 : z_star (xModIdx wf m1) = 4 := by
      change xMod wf z_star m1 = 4; rw [xMod_mkCoord]; norm_num [xs, m1]
    have hy1 : z_star (yModIdx wf m1) = 4 := by
      change yMod wf z_star m1 = 4; rw [yMod_mkCoord]; norm_num [ys, m1]
    rw [dist_self, hx1, hy1, dist_comm] at hsub; linarith
  have hz₀_ball : z₀ ∈ ball z_star (globalImprovedRadius wf z_star / 2) := by
    rw [mem_ball]
    have hle : Real.sqrt 2 / 2 ≤ globalImprovedRadius wf z_star / 2 := by linarith
    have hhalf : (1 : ℝ) / 2 ≤ (globalImprovedRadius wf z_star / 2) ^ 2 :=
      (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num :
        (1 : ℝ) / 2 = (Real.sqrt 2 / 2) ^ 2).trans_le (pow_le_pow_left₀ (by positivity) hle 2)
    have hpos : 0 < globalImprovedRadius wf z_star / 2 := by
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    exact (abs_lt_of_sq_lt_sq' (by linarith) hpos.le).2
  let e := Fintype.equivFin (PairIdx wf.numModules)
  let M := Fintype.card (PairIdx wf.numModules)
  have hM : 0 < M := Fintype.card_pos_iff.mpr
    ⟨⟨(⟨0, by decide⟩, m1), Fin.mk_lt_mk.mpr (by decide)⟩⟩
  let t : ℕ → PairIdx wf.numModules := fun n ↦ e.symm ⟨n % M, Nat.mod_lt n hM⟩
  have hfreq : ∀ idx, Filter.Frequently (fun n ↦ t n = idx) atTop := fun idx ↦
    frequently_atTop.mpr fun a ↦ ⟨M * a + (e idx).1,
      (Nat.le_mul_of_pos_left a hM).trans (Nat.le_add_right _ _), by
        have hm : (M * a + (e idx).1) % M = (e idx).1 :=
          (Nat.mul_add_mod M a (e idx).1).trans (Nat.mod_eq_of_lt (e idx).2)
        dsimp [t]; rw [show (⟨(M * a + (e idx).1) % M, _⟩ : Fin M) = e idx from Fin.ext hm,
          Equiv.symm_apply_apply]⟩
  exact ⟨z_star, z₀, t, hfp, by decide, hz_star, hz₀_not,
    globalImprovedRadius_pos hfp (by decide) hz_star, hz₀_ball, hfreq⟩

end
end Papers.arxiv_2406_03165
