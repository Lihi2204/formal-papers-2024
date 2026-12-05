module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Adaptive Optimization
   for Stochastic Renewal Systems", arXiv:2401.07170 (v1), https://arxiv.org/abs/2401.07170.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07170.VirtualQueues

/-!
# Adaptive Renewal Optimization Algorithm and Analytical Constants (`arXiv:2401.07170v1`)

This module formalizes the hierarchical adaptive renewal optimization algorithm of Section III-F
(including the closed-form strongly convex quadratic minimization Eq. (43) and
$H[k]$-measurability of the queue and auxiliary states) and all analytical constants of Sections
IV–V of `arXiv:2401.07170v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07170.rowScore`, `Papers.arxiv_2401_07170.selectOptRowIdx`,
  `Papers.arxiv_2401_07170.gammaQuadObj`, `Papers.arxiv_2401_07170.gammaStep`: per-task
  hierarchical row selection and $\gamma[k]$ quadratic update Eq. (43) with strongly
  convex pushback `gammaQuadObj_pushback`.
* `Papers.arxiv_2401_07170.algQ`, `Papers.arxiv_2401_07170.algJ`,
  `Papers.arxiv_2401_07170.algGamma`, `Papers.arxiv_2401_07170.algRowIdx`,
  `Papers.arxiv_2401_07170.algDecision`, `Papers.arxiv_2401_07170.algZ`: sample-path and
  stochastic adaptive algorithm trajectories and their history measurability.
* `Papers.arxiv_2401_07170.constBeta1`, `Papers.arxiv_2401_07170.constBeta2`,
  `Papers.arxiv_2401_07170.constD1`, `Papers.arxiv_2401_07170.constD2`,
  `Papers.arxiv_2401_07170.constC1`, `Papers.arxiv_2401_07170.constC2`,
  `Papers.arxiv_2401_07170.constD0`, `Papers.arxiv_2401_07170.constLambda`,
  `Papers.arxiv_2401_07170.constEta`, `Papers.arxiv_2401_07170.constRho`,
  `Papers.arxiv_2401_07170.constExpBoundD`: analytical constants of Sections IV–V.

## Source correspondence

* Sections III-F, IV, and V of `adaptive-renewals-v11.tex` (`arXiv:2401.07170v1`), equations
  Eq. (43), Eqs. (54)–(55), Eqs. (58)–(59), Eqs. (65)–(66), Eqs. (75)–(76), and the
  exponential moment constants of Corollary 1.
-/

public section

namespace Papers.arxiv_2401_07170

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### Adaptive Renewal Optimization Algorithm (Section III-F) -/

/-- Per-row max-weight / drift-plus-penalty objective $-v R_r + J T_r + Q^\top Y_r$ minimized at
the start of task $k$ (Section III-F). -/
def rowScore {n : ℕ} (v : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  -v * vecRew w + J * vecDur w + ⟪Q, vecPen w⟫

theorem rowScore_def {n : ℕ} (v : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    rowScore v Q J w = -v * vecRew w + J * vecDur w + ⟪Q, vecPen w⟫ := by rfl

/-- Optimal row index selected for task matrix $M$, minimizing `rowScore v Q J` and breaking ties
in favor of the smallest indexed row (Section III-F). -/
def selectOptRowIdx {n : ℕ} (v : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J : ℝ)
    (M : TaskMatrix n) : Fin M.1.1 :=
  let scores := Finset.univ.image fun r : Fin M.1.1 ↦ rowScore v Q J (M.2 r)
  have hne : scores.Nonempty := ⟨rowScore v Q J (M.2 ⟨0, M.1.2⟩),
    Finset.mem_image.mpr ⟨⟨0, M.1.2⟩, Finset.mem_univ _, rfl⟩⟩
  let minVal := scores.min' hne
  let optSet := Finset.univ.filter fun r : Fin M.1.1 ↦ rowScore v Q J (M.2 r) = minVal
  have hopt : optSet.Nonempty := by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.min'_mem scores hne)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  optSet.min' hopt

theorem rowScore_selectOptRowIdx_le {n : ℕ} (v : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J : ℝ)
    (M : TaskMatrix n) (r : Fin M.1.1) :
    rowScore v Q J (M.2 (selectOptRowIdx v Q J M)) ≤ rowScore v Q J (M.2 r) := by
  let scores := Finset.univ.image fun r' : Fin M.1.1 ↦ rowScore v Q J (M.2 r')
  have hne : scores.Nonempty := ⟨rowScore v Q J (M.2 ⟨0, M.1.2⟩),
    Finset.mem_image.mpr ⟨⟨0, M.1.2⟩, Finset.mem_univ _, rfl⟩⟩
  let minVal := scores.min' hne
  let optSet := Finset.univ.filter fun r' : Fin M.1.1 ↦ rowScore v Q J (M.2 r') = minVal
  have hopt : optSet.Nonempty := by
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.min'_mem scores hne)
    exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
  have hmem : selectOptRowIdx v Q J M ∈ optSet := Finset.min'_mem optSet hopt
  have heq : rowScore v Q J (M.2 (selectOptRowIdx v Q J M)) = minVal :=
    (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.min'_le scores _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)

theorem rowScore_selectOptRowIdx_lt_of_lt {n : ℕ} (v : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J : ℝ)
    (M : TaskMatrix n) {r : Fin M.1.1} (hr : r < selectOptRowIdx v Q J M) :
    rowScore v Q J (M.2 (selectOptRowIdx v Q J M)) < rowScore v Q J (M.2 r) := by
  refine lt_of_le_of_ne (rowScore_selectOptRowIdx_le v Q J M r) fun h_eq ↦ ?_
  let scores := Finset.univ.image fun r' : Fin M.1.1 ↦ rowScore v Q J (M.2 r')
  have hne : scores.Nonempty := ⟨rowScore v Q J (M.2 ⟨0, M.1.2⟩),
    Finset.mem_image.mpr ⟨⟨0, M.1.2⟩, Finset.mem_univ _, rfl⟩⟩
  let minVal := scores.min' hne
  let optSet := Finset.univ.filter fun r' : Fin M.1.1 ↦ rowScore v Q J (M.2 r') = minVal
  have hopt : optSet.Nonempty := by
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.min'_mem scores hne)
    exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
  have hmem : selectOptRowIdx v Q J M ∈ optSet := Finset.min'_mem optSet hopt
  have hr_mem : r ∈ optSet := Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, h_eq.symm.trans (Finset.mem_filter.mp hmem).2⟩
  exact not_le_of_gt hr (Finset.min'_le optSet r hr_mem)

/-- Quadratic objective $\gamma (-v R + J T + Q^\top Y) +
\frac{\gamma_{\mathrm{prev}} \alpha v^2}{2} (\gamma - \gamma_{\mathrm{prev}})^2$ minimized by
$\gamma[k]$ on $[\gamma_{\min}, \gamma_{\max}]$ (Section III-F). -/
def gammaQuadObj {n : ℕ} (v α : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J γPrev : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 2))) (γ : ℝ) : ℝ :=
  γ * rowScore v Q J w + (γPrev * α * v ^ 2 / 2) * (γ - γPrev) ^ 2

theorem gammaQuadObj_def {n : ℕ} (v α : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J γPrev : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 2))) (γ : ℝ) :
    gammaQuadObj v α Q J γPrev w γ =
      γ * rowScore v Q J w + (γPrev * α * v ^ 2 / 2) * (γ - γPrev) ^ 2 := by rfl

/-- Explicit closed-form update `\eqref{eq:gamma}` for $\gamma[k]$. -/
def gammaStep {n : ℕ} (tMin tMax v α : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J γPrev : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  projInterval (gammaMin tMax) (gammaMax tMin)
    (γPrev + (v * vecRew w - J * vecDur w - ⟪Q, vecPen w⟫) / (γPrev * α * v ^ 2))

theorem gammaStep_def {n : ℕ} (tMin tMax v α : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (J γPrev : ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 2))) :
    gammaStep tMin tMax v α Q J γPrev w =
      projInterval (gammaMin tMax) (gammaMax tMin)
        (γPrev + (v * vecRew w - J * vecDur w - ⟪Q, vecPen w⟫) / (γPrev * α * v ^ 2)) := by rfl

/-- Strongly convex pushback inequality for the $\gamma[k]$ quadratic minimization step
(`\eqref{eq:gamma}` and Section III-G): `gammaStep` uniquely minimizes `gammaQuadObj` on
$[\gamma_{\min}, \gamma_{\max}]$ with pushback modulus $\gamma_{\mathrm{prev}} \alpha v^2$. -/
theorem gammaQuadObj_pushback {n : ℕ} {tMin tMax v α : ℝ} {Q : EuclideanSpace ℝ (Fin n)}
    {J γPrev : ℝ} {w : EuclideanSpace ℝ (Fin (n + 2))} {γStar : ℝ}
    (htMin : 0 < tMin) (ht : tMin ≤ tMax) (hv : 0 < v) (hα : 0 < α) (hγPrev : 0 < γPrev)
    (hγStar : γStar ∈ Set.Icc (gammaMin tMax) (gammaMax tMin)) :
    gammaQuadObj v α Q J γPrev w (gammaStep tMin tMax v α Q J γPrev w) +
        (γPrev * α * v ^ 2 / 2) * (γStar - gammaStep tMin tMax v α Q J γPrev w) ^ 2 ≤
      gammaQuadObj v α Q J γPrev w γStar := by
  set β : ℝ := γPrev * α * v ^ 2
  have hβ : 0 < β := by positivity
  set g : ℝ := rowScore v Q J w
  set z : ℝ := γPrev - g / β
  have hz_eq : γPrev + (v * vecRew w - J * vecDur w - ⟪Q, vecPen w⟫) / β = z := by
    simp only [z, g, rowScore_def]
    ring
  set γHat : ℝ := gammaStep tMin tMax v α Q J γPrev w
  have hγHat_def : γHat = projInterval (gammaMin tMax) (gammaMax tMin) z := by
    rw [← hz_eq]
    rfl
  have hlo_hi : gammaMin tMax ≤ gammaMax tMin := gammaMin_le_gammaMax htMin ht
  have hprod : 0 ≤ (γStar - γHat) * (γHat - z) := by
    rw [hγHat_def, projInterval_def]
    rcases lt_or_ge z (gammaMin tMax) with hz1 | hz1
    · have hmin : min (gammaMax tMin) z = z := min_eq_right (hz1.le.trans hlo_hi)
      rw [hmin, max_eq_left hz1.le]
      exact mul_nonneg (sub_nonneg.mpr hγStar.1) (sub_nonneg.mpr hz1.le)
    · rcases lt_or_ge (gammaMax tMin) z with hz2 | hz2
      · rw [min_eq_left hz2.le, max_eq_right hlo_hi]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hγStar.2) (sub_nonpos.mpr hz2.le)
      · rw [min_eq_right hz2, max_eq_right hz1]
        simp
  have hid : gammaQuadObj v α Q J γPrev w γStar -
      gammaQuadObj v α Q J γPrev w γHat - (β / 2) * (γStar - γHat) ^ 2 =
      β * ((γStar - γHat) * (γHat - z)) := by
    simp only [gammaQuadObj_def, z]
    have hβ_ne : β ≠ 0 := hβ.ne'
    field_simp [hβ_ne]
    ring
  nlinarith [mul_nonneg hβ.le hprod]

/-- Coupled pre-task state `(Q[t+1], J[t+1], γ[t])` of the adaptive algorithm at step `t : ℕ`. -/
private def algPreState {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) : ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℝ
  | 0 => (0, 0, gammaMin tMax)
  | t + 1 =>
    let st := algPreState tMin tMax v α q a t
    let Qk := st.1
    let Jk := st.2.1
    let γPrev := st.2.2
    let M := a (t + 1)
    let w := M.2 (selectOptRowIdx v Qk Jk M)
    let γk := gammaStep tMin tMax v α Qk Jk γPrev w
    let Qnext : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ projInterval 0 (q i * v) (Qk i + vecPen w i)
    let Jnext : ℝ := max (Jk + vecDur w - 1 / γk) 0
    (Qnext, Jnext, γk)

/-- Virtual queue state $Q[k] \in \mathbb{R}^n$ generated by the adaptive algorithm for task $k$. -/
def algQ {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (algPreState tMin tMax v α q a (k - 1)).1

/-- Virtual queue state $J[k] \in \mathbb{R}$ generated by the adaptive algorithm for task $k$. -/
def algJ {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) : ℝ :=
  (algPreState tMin tMax v α q a (k - 1)).2.1

/-- Auxiliary variable $\gamma[k] \in [\gamma_{\min}, \gamma_{\max}]$ generated by the adaptive
algorithm, initialized at $\gamma[0] = \gamma_{\min}$ and updated via `\eqref{eq:gamma}`. -/
def algGamma {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) : ℝ :=
  (algPreState tMin tMax v α q a k).2.2

/-- Row index selected by the adaptive algorithm at task $k$. -/
def algRowIdx {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) : Fin (a k).1.1 :=
  selectOptRowIdx v (algQ tMin tMax v α q a k) (algJ tMin tMax v α q a k) (a k)

/-- Decision vector $(T[k], R[k], Y[k]) \in \mathrm{Row}(a[k])$ selected by the adaptive algorithm
at task $k$. -/
def algDecision {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (a k).2 (algRowIdx tMin tMax v α q a k)

/-- Euclidean queue norm $Z[k] = \|Q[k]\|$ analyzed in Section V. -/
def algZ {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) : ℝ :=
  ‖algQ tMin tMax v α q a k‖

@[simp]
theorem algQ_one {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) :
    algQ tMin tMax v α q a 1 = 0 := by rfl

@[simp]
theorem algJ_one {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) :
    algJ tMin tMax v α q a 1 = 0 := by rfl

@[simp]
theorem algGamma_zero {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) :
    algGamma tMin tMax v α q a 0 = gammaMin tMax := by rfl

theorem algRowIdx_def {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    algRowIdx tMin tMax v α q a k =
      selectOptRowIdx v (algQ tMin tMax v α q a k) (algJ tMin tMax v α q a k) (a k) := by rfl

theorem algDecision_def {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    algDecision tMin tMax v α q a k = (a k).2 (algRowIdx tMin tMax v α q a k) := by rfl

theorem algDecision_mem_rowSet {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    algDecision tMin tMax v α q a k ∈ rowSet (a k) :=
  mem_rowSet_iff _ _ |>.mpr ⟨algRowIdx tMin tMax v α q a k, rfl⟩

theorem rowScore_algDecision_le {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) {w : EuclideanSpace ℝ (Fin (n + 2))}
    (hw : w ∈ rowSet (a k)) :
    rowScore v (algQ tMin tMax v α q a k) (algJ tMin tMax v α q a k)
      (algDecision tMin tMax v α q a k) ≤
    rowScore v (algQ tMin tMax v α q a k) (algJ tMin tMax v α q a k) w := by
  obtain ⟨r, rfl⟩ := (mem_rowSet_iff _ _).mp hw
  exact rowScore_selectOptRowIdx_le _ _ _ _ r

theorem algGamma_step {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    algGamma tMin tMax v α q a k =
      gammaStep tMin tMax v α (algQ tMin tMax v α q a k) (algJ tMin tMax v α q a k)
        (algGamma tMin tMax v α q a (k - 1)) (algDecision tMin tMax v α q a k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hadd : 1 + t = t + 1 := by omega
  rw [hadd]
  simp [algGamma, algPreState, algQ, algJ, algDecision, algRowIdx]

theorem algGamma_mem_Icc {n : ℕ} {tMin tMax : ℝ} (htMin : 0 < tMin) (ht : tMin ≤ tMax)
    (v α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (a : ℕ → TaskMatrix n) (k : ℕ) :
    algGamma tMin tMax v α q a k ∈ Set.Icc (gammaMin tMax) (gammaMax tMin) := by
  have hlo_hi := gammaMin_le_gammaMax htMin ht
  cases k with
  | zero => exact ⟨le_rfl, hlo_hi⟩
  | succ t =>
    rw [algGamma_step tMin tMax v α q a (by omega), gammaStep_def]
    exact projInterval_mem_Icc hlo_hi _

theorem algQ_succ {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    algQ tMin tMax v α q a (k + 1) =
      WithLp.toLp 2 fun i : Fin n ↦
        projInterval 0 (q i * v) (algQ tMin tMax v α q a k i +
          vecPen (algDecision tMin tMax v α q a k) i) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hadd : 1 + t = t + 1 := by omega
  rw [hadd]
  simp [algQ, algJ, algPreState, algDecision, algRowIdx]

theorem algJ_succ {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    algJ tMin tMax v α q a (k + 1) =
      max (algJ tMin tMax v α q a k + vecDur (algDecision tMin tMax v α q a k) -
        1 / algGamma tMin tMax v α q a k) 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hadd : 1 + t = t + 1 := by omega
  rw [hadd]
  simp [algQ, algJ, algGamma, algPreState, algDecision, algRowIdx]

theorem algQ_eq_virtualQueueQ {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    algQ tMin tMax v α q a k =
      virtualQueueQ v q (algDecision tMin tMax v α q a) k := by
  induction k with
  | zero =>
    change (algPreState tMin tMax v α q a 0).1 = _
    simp [algPreState]
  | succ m ih =>
    cases m with
    | zero => simp
    | succ t =>
      rw [algQ_succ tMin tMax v α q a (by omega),
        virtualQueueQ_succ v q (algDecision tMin tMax v α q a) (by omega), ih]

theorem algJ_eq_virtualQueueJ {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    algJ tMin tMax v α q a k =
      virtualQueueJ (algDecision tMin tMax v α q a) (algGamma tMin tMax v α q a) k := by
  induction k with
  | zero =>
    change (algPreState tMin tMax v α q a 0).2.1 = _
    simp [algPreState]
  | succ m ih =>
    cases m with
    | zero => simp
    | succ t =>
      rw [algJ_succ tMin tMax v α q a (by omega),
        virtualQueueJ_succ (algDecision tMin tMax v α q a) (algGamma tMin tMax v α q a) (by omega),
        ih]

@[simp]
theorem algZ_def {n : ℕ} (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (a : ℕ → TaskMatrix n) (k : ℕ) :
    algZ tMin tMax v α q a k = ‖algQ tMin tMax v α q a k‖ := by rfl

/-! ### Measurability of the adaptive algorithm wrt history $\sigma$-algebras -/

private theorem continuous_rowScore_uncurry {n : ℕ} (v : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦
      rowScore v p.1 p.2.1 p.2.2 := by
  simp only [rowScore_def]
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦
      -v * vecRew p.2.2 :=
    continuous_const.mul (continuous_vecRew.comp (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦
      p.2.1 * vecDur p.2.2 :=
    (continuous_fst.comp continuous_snd).mul
      (continuous_vecDur.comp (continuous_snd.comp continuous_snd))
  have h3 : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦
      ⟪p.1, vecPen p.2.2⟫ :=
    continuous_inner.comp (continuous_fst.prodMk
      (continuous_vecPen.comp (continuous_snd.comp continuous_snd)))
  exact (h1.add h2).add h3

private theorem measurable_selectOptRowVec {n : ℕ} (v : ℝ) :
    Measurable fun p : (EuclideanSpace ℝ (Fin n) × ℝ) × TaskMatrix n ↦
      p.2.2 (selectOptRowIdx v p.1.1 p.1.2 p.2) := by
  have hscore : ∀ r : ℕ, Measurable fun p : (EuclideanSpace ℝ (Fin n) × ℝ) × TaskMatrix n ↦
      rowScore v p.1.1 p.1.2 (rowAt p.2 r) := fun r ↦
    (continuous_rowScore_uncurry v).measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_rowAt r).comp measurable_snd)))
  have hsel : ∀ (m r : ℕ),
      MeasurableSet {p : (EuclideanSpace ℝ (Fin n) × ℝ) × TaskMatrix n |
        numRows p.2 = m ∧ (selectOptRowIdx v p.1.1 p.1.2 p.2).1 = r} := fun m r ↦ by
    by_cases hrm : r < m
    · have heq : {p : (EuclideanSpace ℝ (Fin n) × ℝ) × TaskMatrix n |
          numRows p.2 = m ∧ (selectOptRowIdx v p.1.1 p.1.2 p.2).1 = r} =
          {p | numRows p.2 = m} ∩
          (⋂ r' ∈ Finset.range m,
            {p | rowScore v p.1.1 p.1.2 (rowAt p.2 r) ≤
              rowScore v p.1.1 p.1.2 (rowAt p.2 r')}) ∩
          (⋂ r' ∈ Finset.range r,
            {p | rowScore v p.1.1 p.1.2 (rowAt p.2 r) <
              rowScore v p.1.1 p.1.2 (rowAt p.2 r')}) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
        constructor
        · rintro ⟨hm, hr⟩
          refine ⟨⟨hm, fun r' hr' ↦ ?_⟩, fun r' hr' ↦ ?_⟩
          · have hr1 : r < numRows p.2 := hm ▸ hrm
            have hr2 : r' < numRows p.2 := hm ▸ hr'
            rw [rowAt_of_lt p.2 hr1, rowAt_of_lt p.2 hr2]
            have hidx : (⟨r, numRows_def p.2 ▸ hr1⟩ : Fin p.2.1.1) =
                selectOptRowIdx v p.1.1 p.1.2 p.2 := by
              ext; exact hr.symm
            rw [hidx]
            exact rowScore_selectOptRowIdx_le v p.1.1 p.1.2 p.2 _
          · have hr1 : r < numRows p.2 := hm ▸ hrm
            have hr2 : r' < numRows p.2 := lt_trans hr' hr1
            rw [rowAt_of_lt p.2 hr1, rowAt_of_lt p.2 hr2]
            have hidx : (⟨r, numRows_def p.2 ▸ hr1⟩ : Fin p.2.1.1) =
                selectOptRowIdx v p.1.1 p.1.2 p.2 := by
              ext; exact hr.symm
            rw [hidx]
            exact rowScore_selectOptRowIdx_lt_of_lt v p.1.1 p.1.2 p.2
              (show (⟨r', numRows_def p.2 ▸ hr2⟩ : Fin p.2.1.1) <
                selectOptRowIdx v p.1.1 p.1.2 p.2 by
                rw [← hidx]; exact hr')
        · rintro ⟨⟨hm, hle⟩, hlt⟩
          refine ⟨hm, ?_⟩
          have hr1 : r < p.2.1.1 := numRows_def p.2 ▸ hm ▸ hrm
          let rFin : Fin p.2.1.1 := ⟨r, hr1⟩
          let optFin : Fin p.2.1.1 := selectOptRowIdx v p.1.1 p.1.2 p.2
          have hrAt : rowAt p.2 r = p.2.2 rFin := rowAt_fin p.2 rFin
          rcases lt_trichotomy optFin rFin with h1 | h2 | h3
          · have hlt' := hlt optFin.1 h1
            rw [hrAt, rowAt_fin] at hlt'
            exact absurd hlt' (not_lt_of_ge (rowScore_selectOptRowIdx_le v p.1.1 p.1.2 p.2 rFin))
          · exact congrArg Fin.val h2
          · have hlt_m : optFin.1 < m := by
              have := optFin.2
              have := numRows_def p.2
              omega
            have hle' := hle optFin.1 hlt_m
            rw [hrAt, rowAt_fin] at hle'
            exact absurd hle' (not_le_of_gt
              (rowScore_selectOptRowIdx_lt_of_lt v p.1.1 p.1.2 p.2 h3))
      rw [heq]
      refine ((measurable_numRows.comp measurable_snd
        (measurableSet_singleton m)).inter ?_).inter ?_
      · exact MeasurableSet.biInter (Set.to_countable _) fun r' _ ↦
          measurableSet_le (hscore r) (hscore r')
      · exact MeasurableSet.biInter (Set.to_countable _) fun r' _ ↦
          measurableSet_lt (hscore r) (hscore r')
    · have hempty : {p : (EuclideanSpace ℝ (Fin n) × ℝ) × TaskMatrix n |
          numRows p.2 = m ∧ (selectOptRowIdx v p.1.1 p.1.2 p.2).1 = r} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hm hr
        exact hrm (hr ▸ hm ▸ (numRows_def p.2).symm ▸ (selectOptRowIdx v p.1.1 p.1.2 p.2).2)
      rw [hempty]
      exact MeasurableSet.empty
  intro s hs
  have hpre : (fun p : (EuclideanSpace ℝ (Fin n) × ℝ) × TaskMatrix n ↦
      p.2.2 (selectOptRowIdx v p.1.1 p.1.2 p.2)) ⁻¹' s =
      ⋃ m : ℕ, ⋃ r : ℕ,
        ({p | numRows p.2 = m ∧ (selectOptRowIdx v p.1.1 p.1.2 p.2).1 = r} ∩
          (fun p : (EuclideanSpace ℝ (Fin n) × ℝ) × TaskMatrix n ↦ rowAt p.2 r) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      refine ⟨numRows p.2, (selectOptRowIdx v p.1.1 p.1.2 p.2).1, ⟨rfl, rfl⟩, ?_⟩
      rwa [rowAt_fin]
    · rintro ⟨_, r, ⟨_, hr⟩, hp⟩
      rw [← hr, rowAt_fin] at hp
      exact hp
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun r ↦
    (hsel m r).inter (((measurable_rowAt r).comp measurable_snd) hs)

private theorem measurable_gammaStep_uncurry {n : ℕ} (tMin tMax v α : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦
      gammaStep tMin tMax v α p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [gammaStep_def]
  refine (continuous_projInterval _ _).measurable.comp ?_
  have hnum : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin (n + 2)) ↦
      v * vecRew p.2.2.2 - p.2.1 * vecDur p.2.2.2 - ⟪p.1, vecPen p.2.2.2⟫ := by
    have hw : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin (n + 2)) ↦ p.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have h1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin (n + 2)) ↦ v * vecRew p.2.2.2 :=
      measurable_const.mul (measurable_vecRew.comp hw)
    have h2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin (n + 2)) ↦ p.2.1 * vecDur p.2.2.2 :=
      (measurable_fst.comp measurable_snd).mul (measurable_vecDur.comp hw)
    have h3 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
        EuclideanSpace ℝ (Fin (n + 2)) ↦ ⟪p.1, vecPen p.2.2.2⟫ :=
      continuous_inner.measurable.comp (measurable_fst.prodMk (measurable_vecPen.comp hw))
    exact (h1.sub h2).sub h3
  have hγ : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin (n + 2)) ↦ p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact hγ.add (hnum.div ((hγ.mul measurable_const).mul measurable_const))

private theorem measurable_algPreState_history {Ω : Type*} {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : ℕ → Ω → TaskMatrix n) (t : ℕ) :
    @Measurable Ω (EuclideanSpace ℝ (Fin n) × ℝ × ℝ)
      (historyMeasurableSpace A (t + 1)) inferInstance
      (fun ω ↦ algPreState tMin tMax v α q (fun k ↦ A k ω) t) := by
  induction t with
  | zero =>
    let _ : MeasurableSpace Ω := historyMeasurableSpace A 1
    exact measurable_const
  | succ t ih =>
    let _ : MeasurableSpace Ω := historyMeasurableSpace A (t + 2)
    have hprev : Measurable (fun ω ↦ algPreState tMin tMax v α q (fun k ↦ A k ω) t) :=
      ih.mono (historyMeasurableSpace_mono A (k₁ := t + 1) (k₂ := t + 2) (by omega)) le_rfl
    have hAt : Measurable (A (t + 1)) :=
      measurable_of_mem_history A (j := t + 1) (k := t + 2) (by omega) (by omega)
    have hQk : Measurable (fun ω ↦ (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1) :=
      measurable_fst.comp hprev
    have hJk : Measurable (fun ω ↦ (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1) :=
      measurable_fst.comp (measurable_snd.comp hprev)
    have hγPrev : Measurable (fun ω ↦ (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.2) :=
      measurable_snd.comp (measurable_snd.comp hprev)
    have hw : Measurable (fun ω ↦ (A (t + 1) ω).2 (selectOptRowIdx v
        (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
        (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1 (A (t + 1) ω))) :=
      (measurable_selectOptRowVec v).comp ((hQk.prodMk hJk).prodMk hAt)
    have hγk : Measurable (fun ω ↦ gammaStep tMin tMax v α
        (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
        (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1
        (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.2
        ((A (t + 1) ω).2 (selectOptRowIdx v
          (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
          (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1 (A (t + 1) ω)))) :=
      (measurable_gammaStep_uncurry tMin tMax v α).comp (hQk.prodMk (hJk.prodMk (hγPrev.prodMk hw)))
    have hQnext : Measurable (fun ω ↦ WithLp.toLp 2 fun i : Fin n ↦ projInterval 0 (q i * v)
        ((algPreState tMin tMax v α q (fun k ↦ A k ω) t).1 i +
          vecPen ((A (t + 1) ω).2 (selectOptRowIdx v
            (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
            (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1 (A (t + 1) ω))) i)) := by
      have hcoord : Measurable (fun ω (i : Fin n) ↦ projInterval 0 (q i * v)
          ((algPreState tMin tMax v α q (fun k ↦ A k ω) t).1 i +
            vecPen ((A (t + 1) ω).2 (selectOptRowIdx v
              (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
              (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1 (A (t + 1) ω))) i)) :=
        Measurable.of_eval fun i ↦
          (continuous_projInterval 0 (q i * v)).measurable.comp
            (((EuclideanSpace.proj i).continuous.measurable.comp hQk).add
              ((EuclideanSpace.proj i).continuous.measurable.comp (measurable_vecPen.comp hw)))
      exact (WithLp.measurable_toLp 2 _).comp hcoord
    have hJnext : Measurable (fun ω ↦ max ((algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1 +
        vecDur ((A (t + 1) ω).2 (selectOptRowIdx v
          (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
          (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1 (A (t + 1) ω))) -
        1 / gammaStep tMin tMax v α
          (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
          (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1
          (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.2
          ((A (t + 1) ω).2 (selectOptRowIdx v
            (algPreState tMin tMax v α q (fun k ↦ A k ω) t).1
            (algPreState tMin tMax v α q (fun k ↦ A k ω) t).2.1 (A (t + 1) ω)))) 0) :=
      ((hJk.add (measurable_vecDur.comp hw)).sub (measurable_const.div hγk)).max measurable_const
    exact hQnext.prodMk (hJnext.prodMk hγk)

theorem measurable_algQ_history {Ω : Type*} {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : ℕ → Ω → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    @Measurable Ω (EuclideanSpace ℝ (Fin n))
      (historyMeasurableSpace A k) inferInstance
      (fun ω ↦ algQ tMin tMax v α q (fun j ↦ A j ω) k) := by
  have hsub : k - 1 + 1 = k := by omega
  have hm := measurable_fst.comp (measurable_algPreState_history tMin tMax v α q A (k - 1))
  rwa [hsub] at hm

theorem measurable_algJ_history {Ω : Type*} {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : ℕ → Ω → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    @Measurable Ω ℝ (historyMeasurableSpace A k) inferInstance
      (fun ω ↦ algJ tMin tMax v α q (fun j ↦ A j ω) k) := by
  have hsub : k - 1 + 1 = k := by omega
  have hm := measurable_fst.comp (measurable_snd.comp
    (measurable_algPreState_history tMin tMax v α q A (k - 1)))
  rwa [hsub] at hm

theorem measurable_algZ_history {Ω : Type*} {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : ℕ → Ω → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    @Measurable Ω ℝ (historyMeasurableSpace A k) inferInstance
      (fun ω ↦ algZ tMin tMax v α q (fun j ↦ A j ω) k) :=
  continuous_norm.measurable.comp (measurable_algQ_history tMin tMax v α q A hk)

theorem measurable_algGamma_history {Ω : Type*} {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : ℕ → Ω → TaskMatrix n) (t : ℕ) :
    @Measurable Ω ℝ (historyMeasurableSpace A (t + 1)) inferInstance
      (fun ω ↦ algGamma tMin tMax v α q (fun j ↦ A j ω) t) :=
  measurable_snd.comp (measurable_snd.comp (measurable_algPreState_history tMin tMax v α q A t))

theorem measurable_algDecision_history {Ω : Type*} {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : ℕ → Ω → TaskMatrix n) {k : ℕ} (hk : 1 ≤ k) :
    @Measurable Ω (EuclideanSpace ℝ (Fin (n + 2)))
      (historyMeasurableSpace A (k + 1)) inferInstance
      (fun ω ↦ algDecision tMin tMax v α q (fun j ↦ A j ω) k) := by
  have hQ := (measurable_algQ_history tMin tMax v α q A hk).mono
    (historyMeasurableSpace_mono A (k₁ := k) (k₂ := k + 1) (by omega)) le_rfl
  have hJ := (measurable_algJ_history tMin tMax v α q A hk).mono
    (historyMeasurableSpace_mono A (k₁ := k) (k₂ := k + 1) (by omega)) le_rfl
  have hAk := measurable_of_mem_history A (j := k) (k := k + 1) hk (by omega)
  exact (measurable_selectOptRowVec v).comp ((hQ.prodMk hJ).prodMk hAk)

theorem isDecisionVec_algDecision {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    {A : ℕ → Ω → TaskMatrix n} (hA : ∀ k : ℕ, 1 ≤ k → Measurable (A k))
    {k : ℕ} (hk : 1 ≤ k) :
    IsDecisionVec A k (fun ω ↦ algDecision tMin tMax v α q (fun j ↦ A j ω) k) :=
  isDecisionVec_iff.mpr ⟨(measurable_algDecision_history tMin tMax v α q A hk).mono
    (historyMeasurableSpace_le hA (k + 1)) le_rfl,
   fun ω ↦ algDecision_mem_rowSet tMin tMax v α q (fun j ↦ A j ω) k⟩

theorem isCausalDecisionPolicy_algDecision {Ω : Type*} {n : ℕ}
    (tMin tMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (A : ℕ → Ω → TaskMatrix n) (U : Ω → ℝ) :
    IsCausalDecisionPolicy A U (fun k ω ↦ algDecision tMin tMax v α q (fun j ↦ A j ω) k) :=
  isCausalDecisionPolicy_iff.mpr fun k hk ↦
    ⟨(measurable_algDecision_history tMin tMax v α q A hk).mono
      (historyMeasurableSpace_le_causal A U (k + 1)) le_rfl,
     fun ω ↦ algDecision_mem_rowSet tMin tMax v α q (fun j ↦ A j ω) k⟩

/-! ### Analytical constants of Sections IV and V -/

/-- Constant $\beta_1 = \frac{1 + r_{\max} + \sum_{i=1}^n q_i y_{i,\min}}{t_{\min}}$
(`\eqref{eq:theta1}`). -/
def constBeta1 {n : ℕ} (tMin rMax : ℝ) (q : EuclideanSpace ℝ (Fin n)) (yMin : Fin n → ℝ) : ℝ :=
  (1 + rMax + ∑ i : Fin n, q i * yMin i) / tMin

theorem constBeta1_def {n : ℕ} (tMin rMax : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) :
    constBeta1 tMin rMax q yMin = (1 + rMax + ∑ i : Fin n, q i * yMin i) / tMin := by rfl

/-- Constant $\beta_2 = \frac{1}{v} \lceil \alpha v \gamma_{\max}(\gamma_{\max} -
\gamma_{\min}) \rceil (t_{\max} - t_{\min})$ (`\eqref{eq:theta2}`). -/
def constBeta2 (tMin tMax v α : ℝ) : ℝ :=
  (1 / v) * (⌈α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax)⌉ : ℝ) * (tMax - tMin)

theorem constBeta2_def (tMin tMax v α : ℝ) :
    constBeta2 tMin tMax v α =
      (1 / v) * (⌈α * v * gammaMax tMin * (gammaMax tMin - gammaMin tMax)⌉ : ℝ) *
        (tMax - tMin) := by rfl

/-- Constant $d_1$ in Theorem 1 (`\eqref{eq:d1}`). -/
def constD1 {n : ℕ} (tMin tMax rMax c v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) : ℝ :=
  (driftConstB tMin tMax c +
    (1 / (2 * (gammaMin tMax) ^ 2 * α)) *
      (rMax + c * ‖q‖ +
        (tMax - tMin) * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) ^ 2) / tMin

theorem constD1_def {n : ℕ} (tMin tMax rMax c v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) :
    constD1 tMin tMax rMax c v α q yMin =
      (driftConstB tMin tMax c +
        (1 / (2 * (gammaMin tMax) ^ 2 * α)) *
          (rMax + c * ‖q‖ +
            (tMax - tMin) * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) ^ 2) /
        tMin := by rfl

/-- Constant $d_2$ in Theorem 1 (`\eqref{eq:d2}`). -/
def constD2 {n : ℕ} (tMin tMax rMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) (θStar : ℝ) : ℝ :=
  let β := constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α
  ((1 / 2) * ‖q‖ ^ 2 + (1 / 2) * β ^ 2 +
    (α / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 + θStar * β) / tMin

theorem constD2_def {n : ℕ} (tMin tMax rMax v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) (θStar : ℝ) :
    constD2 tMin tMax rMax v α q yMin θStar =
      ((1 / 2) * ‖q‖ ^ 2 +
        (1 / 2) * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) ^ 2 +
        (α / 2) * (gammaMax tMin - gammaMin tMax) ^ 2 +
        θStar * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α)) / tMin := by rfl

/-- Constant $c_1 = r_{\max} + \frac{(t_{\max} - t_{\min})(1 + r_{\max})}{t_{\min}}$ for tuning
$\alpha$ in Section IV-C (`\eqref{eq:c1}`). -/
def constC1 (tMin tMax rMax : ℝ) : ℝ :=
  rMax + (tMax - tMin) * (1 + rMax) / tMin

theorem constC1_def (tMin tMax rMax : ℝ) :
    constC1 tMin tMax rMax = rMax + (tMax - tMin) * (1 + rMax) / tMin := by rfl

/-- Constant $c_2 = \frac{t_{\max} - t_{\min}}{t_{\min}} \bigl(\frac{t_{\max}}{t_{\min}} +
\frac{t_{\min}}{t_{\max}} - 2\bigr)$ for tuning $\alpha$ in Section IV-C (`\eqref{eq:c2}`). -/
def constC2 (tMin tMax : ℝ) : ℝ :=
  ((tMax - tMin) / tMin) * (tMax / tMin + tMin / tMax - 2)

theorem constC2_def (tMin tMax : ℝ) :
    constC2 tMin tMax = ((tMax - tMin) / tMin) * (tMax / tMin + tMin / tMax - 2) := by rfl

/-- Constant $d_0 = 2 r_{\max} + 2(\beta_1 + \beta_2)(t_{\max} - t_{\min}) + c^2 / v$ in
Theorem 2 (`\eqref{eq:d0}`). -/
def constD0 {n : ℕ} (tMin tMax rMax c v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) : ℝ :=
  2 * rMax + 2 * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) * (tMax - tMin) +
    c ^ 2 / v

theorem constD0_def {n : ℕ} (tMin tMax rMax c v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) :
    constD0 tMin tMax rMax c v α q yMin =
      2 * rMax + 2 * (constBeta1 tMin rMax q yMin + constBeta2 tMin tMax v α) * (tMax - tMin) +
        c ^ 2 / v := by rfl

/-- Threshold $\lambda = \max\bigl\{\frac{v d_0}{s} - \frac{s}{4}, \frac{s}{2}\bigr\}$ in
Theorem 2 (`\eqref{eq:lambda}`). -/
def constLambda {n : ℕ} (tMin tMax rMax c v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) (s : ℝ) : ℝ :=
  max (v * constD0 tMin tMax rMax c v α q yMin / s - s / 4) (s / 2)

theorem constLambda_def {n : ℕ} (tMin tMax rMax c v α : ℝ) (q : EuclideanSpace ℝ (Fin n))
    (yMin : Fin n → ℝ) (s : ℝ) :
    constLambda tMin tMax rMax c v α q yMin s =
      max (v * constD0 tMin tMax rMax c v α q yMin / s - s / 4) (s / 2) := by rfl

/-- Exponential moment parameter $\eta = \frac{s / 2}{c^2 + c s / 6}$ in Corollary 1
(`\eqref{eq:eta}`). -/
def constEta (c s : ℝ) : ℝ :=
  (s / 2) / (c ^ 2 + c * s / 6)

theorem constEta_def (c s : ℝ) : constEta c s = (s / 2) / (c ^ 2 + c * s / 6) := by rfl

/-- Geometric contraction factor $\rho = 1 - \eta s / 4$ in Corollary 1 (`\eqref{eq:rho}`). -/
def constRho (c s : ℝ) : ℝ :=
  1 - constEta c s * s / 4

theorem constRho_def (c s : ℝ) : constRho c s = 1 - constEta c s * s / 4 := by rfl

/-- Steady-state exponential bound $d = \frac{(e^{\eta c} - \rho) e^{\eta \lambda}}{1 - \rho}$ in
Corollary 1 (`\eqref{eq:d}`). -/
def constExpBoundD (c s lam : ℝ) : ℝ :=
  (Real.exp (constEta c s * c) - constRho c s) * Real.exp (constEta c s * lam) /
    (1 - constRho c s)

theorem constExpBoundD_def (c s lam : ℝ) :
    constExpBoundD c s lam =
      (Real.exp (constEta c s * c) - constRho c s) * Real.exp (constEta c s * lam) /
        (1 - constRho c s) := by rfl

end

end Papers.arxiv_2401_07170
