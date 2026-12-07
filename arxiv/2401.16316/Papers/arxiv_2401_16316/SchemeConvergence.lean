module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.ProjectionConsistency
public import Papers.arxiv_2401_16316.PSDStepContraction

/-!
# Convex-Splitting Trajectory, Uniform $H_h^1$ Bound, and Optimal Convergence

Constructs the unique positivity-preserving trajectory `convexSplittingSeq` of the first-order
convex-splitting finite-difference scheme (2.6) from Theorem 2.3, proves its uniform-in-time
$H_h^1$ bound (2.10) along projected initial data, and establishes the optimal
$\ell^\infty(0, T; H_h^{-1}) \cap \ell^2(0, T; H_h^1)$ convergence estimate of Theorem 2.4 under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_16316.convexSplittingStep` and
  `Papers.arxiv_2401_16316.convexSplittingSeq`: exact step map and discrete solution trajectory
  of the convex-splitting scheme (2.6).
- `Papers.arxiv_2401_16316.convexSplittingSeq_uniform_gradNorm_bound`: uniform-in-time $H_h^1$
  bound (2.10) along projected initial data $\mathcal{P}_h \Phi_N(0)$ (Theorem 2.3).
- `Papers.arxiv_2401_16316.convexSplitting_convergence`: optimal-rate convergence estimate
  $\|\tilde{\phi}^k\|_{-1,h} + (\varepsilon^2 \Delta t \sum_{m=1}^k
  \|\nabla_h \tilde{\phi}^m\|_2^2)^{1/2} \le C_2 (\Delta t + h^2)$ (Theorem 2.4 / Equation (2.15)).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Sections 2.2 and 2.3:
  `\label{CH-positivity}`,
  `\label{thm:preliminary-convergence}` (Equation (2.15)).

## Formalization notes

None in the statements formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Finset

/-! ### 1. Grid Norm Triangle and Cauchy--Schwarz Helpers -/

lemma abs_hMinusOneInner_le_norm_mul {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    |hMinusOneInner u v| ≤ hMinusOneNorm u * hMinusOneNorm v := by
  let ψu := weightedInvElliptic (unitEdgeCoeff N) u
  let ψv := weightedInvElliptic (unitEdgeCoeff N) v
  have hgu : gradNorm ψu.1 = hMinusOneNorm u := by
    have hsq : (gradNorm ψu.1) ^ 2 = (hMinusOneNorm u) ^ 2 := by
      rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm]
    nlinarith [gradNorm_nonneg ψu.1, hMinusOneNorm_nonneg u]
  have hgv : gradNorm ψv.1 = hMinusOneNorm v := by
    have hsq : (gradNorm ψv.1) ^ 2 = (hMinusOneNorm v) ^ 2 := by
      rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm]
    nlinarith [gradNorm_nonneg ψv.1, hMinusOneNorm_nonneg v]
  rw [hMinusOneInner_def u v, ← hgu, ← hgv]
  exact abs_edgeInner_grad_le ψu.1 ψv.1

lemma hMinusOneNorm_smul {N : ℕ} [NeZero N] (c : ℝ) (u : MeanZeroGrid N) :
    hMinusOneNorm (c • u) = |c| * hMinusOneNorm u := by
  have hsq : (hMinusOneNorm (c • u)) ^ 2 = (|c| * hMinusOneNorm u) ^ 2 := by
    rw [sq_hMinusOneNorm, hMinusOneInner_smul_left, hMinusOneInner_smul_right,
      ← sq_hMinusOneNorm, mul_pow, sq_abs]
    ring
  have hrhs : 0 ≤ |c| * hMinusOneNorm u :=
    mul_nonneg (abs_nonneg c) (hMinusOneNorm_nonneg u)
  nlinarith [hMinusOneNorm_nonneg (c • u)]

lemma hMinusOneNorm_neg {N : ℕ} [NeZero N] (u : MeanZeroGrid N) :
    hMinusOneNorm (-u) = hMinusOneNorm u := by
  rw [show -u = (-1 : ℝ) • u from (neg_one_smul ℝ u).symm, hMinusOneNorm_smul]
  simp

lemma hMinusOneNorm_add_le {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    hMinusOneNorm (u + v) ≤ hMinusOneNorm u + hMinusOneNorm v := by
  have hsq : (hMinusOneNorm (u + v)) ^ 2 ≤ (hMinusOneNorm u + hMinusOneNorm v) ^ 2 := by
    rw [sq_hMinusOneNorm, hMinusOneInner_add_left, hMinusOneInner_add_right,
      hMinusOneInner_add_right, hMinusOneInner_comm v u, ← sq_hMinusOneNorm u,
      ← sq_hMinusOneNorm v]
    have hcs := (le_abs_self (hMinusOneInner u v)).trans (abs_hMinusOneInner_le_norm_mul u v)
    linarith
  nlinarith [hMinusOneNorm_nonneg (u + v), hMinusOneNorm_nonneg u, hMinusOneNorm_nonneg v]

lemma l2Norm_add_le {N : ℕ} [NeZero N] (u v : GridFun N) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have hsq : (l2Norm (u + v)) ^ 2 ≤ (l2Norm u + l2Norm v) ^ 2 := by
    rw [sq_l2Norm, cellInner_add_left, cellInner_add_right, cellInner_add_right,
      cellInner_comm v u, ← sq_l2Norm u, ← sq_l2Norm v]
    have hcs := (le_abs_self (cellInner u v)).trans (abs_cellInner_le_l2Norm u v)
    linarith
  nlinarith [l2Norm_nonneg (u + v), l2Norm_nonneg u, l2Norm_nonneg v]

lemma l2Norm_neg {N : ℕ} [NeZero N] (u : GridFun N) :
    l2Norm (-u) = l2Norm u := by
  have hsq : (l2Norm (-u)) ^ 2 = (l2Norm u) ^ 2 := by
    rw [sq_l2Norm, sq_l2Norm, cellInner_neg_left, cellInner_neg_right, neg_neg]
  nlinarith [l2Norm_nonneg (-u), l2Norm_nonneg u]

lemma gradNorm_add_le {N : ℕ} [NeZero N] (u v : GridFun N) :
    gradNorm (u + v) ≤ gradNorm u + gradNorm v := by
  have hsq : (gradNorm (u + v)) ^ 2 ≤ (gradNorm u + gradNorm v) ^ 2 := by
    rw [sq_gradNorm, edgeInner_grad_add_left, edgeInner_grad_add_right,
      edgeInner_grad_add_right, edgeInner_grad_comm v u, ← sq_gradNorm u, ← sq_gradNorm v]
    have hcs := (le_abs_self (edgeInner (discreteGrad u) (discreteGrad v))).trans
      (abs_edgeInner_grad_le u v)
    linarith
  nlinarith [gradNorm_nonneg (u + v), gradNorm_nonneg u, gradNorm_nonneg v]

lemma gradNorm_neg {N : ℕ} [NeZero N] (u : GridFun N) :
    gradNorm (-u) = gradNorm u := by
  have hsq : (gradNorm (-u)) ^ 2 = (gradNorm u) ^ 2 := by
    rw [sq_gradNorm, sq_gradNorm, edgeInner_grad_neg_left, edgeInner_grad_neg_right, neg_neg]
  nlinarith [gradNorm_nonneg (-u), gradNorm_nonneg u]

lemma l2Norm_const_one {N : ℕ} [NeZero N] :
    l2Norm (fun _ : GridIdx N ↦ (1 : ℝ)) = 1 := by
  have hsq : (l2Norm (fun _ : GridIdx N ↦ (1 : ℝ))) ^ 2 = 1 := by
    rw [sq_l2Norm, cellInner_def]
    have hc := gridMean_const (N := N) 1
    rw [gridMean_def, cellInner_def] at hc
    exact hc
  nlinarith [l2Norm_nonneg (fun _ : GridIdx N ↦ (1 : ℝ))]

lemma abs_gridMean_le_l2Norm {N : ℕ} [NeZero N] (u : GridFun N) :
    |gridMean u| ≤ l2Norm u := by
  have h2 := abs_cellInner_le_l2Norm u (fun _ ↦ 1)
  rw [gridMean_def]
  exact h2.trans_eq (by rw [l2Norm_const_one, mul_one])

/-! ### 2. Exact Trajectory of the Convex-Splitting Scheme (Theorem 2.3) -/

/-- Exact one-step solution map $\phi^k \mapsto \phi^{k+1}$ of the first-order convex-splitting
scheme (2.6) when $\varepsilon > 0$, $\Delta t > 0$, and $|\overline{\phi^k}| < 1$. -/
def convexSplittingStep {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev : GridFun N) : GridFun N :=
  if h : 0 < ε ∧ 0 < dt ∧ |gridMean uPrev| < 1 then
    Classical.choose (exists_unique_convexSplittingStep (θ₀ := θ₀) h.1 h.2.1 h.2.2).exists
  else uPrev

lemma convexSplittingStep_spec {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev : GridFun N} (hmean : |gridMean uPrev| < 1) :
    IsConvexSplittingStep θ₀ ε dt uPrev (convexSplittingStep θ₀ ε dt uPrev) ∧
      linfNorm (convexSplittingStep θ₀ ε dt uPrev) < 1 := by
  have h : 0 < ε ∧ 0 < dt ∧ |gridMean uPrev| < 1 := ⟨hε, hdt, hmean⟩
  unfold convexSplittingStep
  split_ifs
  exact Classical.choose_spec
    (exists_unique_convexSplittingStep (θ₀ := θ₀) h.1 h.2.1 h.2.2).exists

lemma convexSplittingStep_unique {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {uPrev uNext : GridFun N} (hmean : |gridMean uPrev| < 1)
    (hstep : IsConvexSplittingStep θ₀ ε dt uPrev uNext) (hlinf : linfNorm uNext < 1) :
    uNext = convexSplittingStep θ₀ ε dt uPrev := by
  have hu := exists_unique_convexSplittingStep (N := N) (θ₀ := θ₀) hε hdt hmean
  exact hu.unique ⟨hstep, hlinf⟩ (convexSplittingStep_spec hε hdt hmean)

lemma gridMean_convexSplittingStep {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (uPrev : GridFun N) :
    gridMean (convexSplittingStep θ₀ ε dt uPrev) = gridMean uPrev := by
  by_cases h : 0 < ε ∧ 0 < dt ∧ |gridMean uPrev| < 1
  · have hstep := (convexSplittingStep_spec (θ₀ := θ₀) h.1 h.2.1 h.2.2).1
    have hadm := ((isConvexSplittingStep_iff_psdFirstVar_zero h.2.1.ne').mp hstep).1
    rw [inAdmissibleSet_iff, gridMean_sub] at hadm
    linarith
  · unfold convexSplittingStep
    split_ifs
    rfl

/-- Discrete trajectory $\{\phi^m\}_{m \ge 0}$ generated by the convex-splitting scheme (2.6)
starting from initial datum `u₀`. -/
def convexSplittingSeq {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (u₀ : GridFun N) : ℕ → GridFun N
  | 0 => u₀
  | m + 1 => convexSplittingStep θ₀ ε dt (convexSplittingSeq θ₀ ε dt u₀ m)

@[simp]
lemma convexSplittingSeq_zero {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (u₀ : GridFun N) :
    convexSplittingSeq θ₀ ε dt u₀ 0 = u₀ := by
  unfold convexSplittingSeq; rfl

@[simp]
lemma convexSplittingSeq_succ {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (u₀ : GridFun N) (m : ℕ) :
    convexSplittingSeq θ₀ ε dt u₀ (m + 1) =
      convexSplittingStep θ₀ ε dt (convexSplittingSeq θ₀ ε dt u₀ m) := by
  conv_lhs => unfold convexSplittingSeq

lemma convexSplittingSeq_gridMean {N : ℕ} [NeZero N] (θ₀ ε dt : ℝ) (u₀ : GridFun N) (m : ℕ) :
    gridMean (convexSplittingSeq θ₀ ε dt u₀ m) = gridMean u₀ := by
  induction m with
  | zero => simp
  | succ k ih => rw [convexSplittingSeq_succ, gridMean_convexSplittingStep, ih]

lemma convexSplittingSeq_step {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    {u₀ : GridFun N} (hmean : |gridMean u₀| < 1) (m : ℕ) :
    IsConvexSplittingStep θ₀ ε dt (convexSplittingSeq θ₀ ε dt u₀ m)
        (convexSplittingSeq θ₀ ε dt u₀ (m + 1)) ∧
      linfNorm (convexSplittingSeq θ₀ ε dt u₀ (m + 1)) < 1 := by
  rw [convexSplittingSeq_succ]
  refine convexSplittingStep_spec hε hdt ?_
  rwa [convexSplittingSeq_gridMean]

lemma convexSplittingSeq_linfNorm_lt_one {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) {u₀ : GridFun N} (hu₀ : ∀ p, |u₀ p| < 1) (m : ℕ) :
    ∀ p, |convexSplittingSeq θ₀ ε dt u₀ m p| < 1 := by
  have hlinf0 : linfNorm u₀ < 1 := (linfNorm_lt_iff u₀).mpr hu₀
  have hmean0 : |gridMean u₀| < 1 :=
    (abs_gridMean_le_l2Norm u₀).trans_lt ((l2Norm_le_linfNorm u₀).trans_lt hlinf0)
  cases m with
  | zero => simpa using hu₀
  | succ k =>
    exact (linfNorm_lt_iff _).mp (convexSplittingSeq_step (θ₀ := θ₀) hε hdt hmean0 k).2

lemma convexSplittingSeq_eq_of_steps {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) {u₀ : GridFun N} (hmean : |gridMean u₀| < 1) {ψ : ℕ → GridFun N}
    (h0 : ψ 0 = u₀)
    (hstep : ∀ m, IsConvexSplittingStep θ₀ ε dt (ψ m) (ψ (m + 1)) ∧ linfNorm (ψ (m + 1)) < 1)
    (m : ℕ) :
    ψ m = convexSplittingSeq θ₀ ε dt u₀ m := by
  induction m with
  | zero => simpa using h0
  | succ k ih =>
    rw [convexSplittingSeq_succ, ← ih]
    have hmk : |gridMean (ψ k)| < 1 := by
      rw [ih, convexSplittingSeq_gridMean]
      exact hmean
    exact convexSplittingStep_unique hε hdt hmk (hstep k).1 (hstep k).2

private lemma floryHugginsPotential_le_two_log_two {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    floryHugginsPotential s ≤ 2 * Real.log 2 := by
  rw [floryHugginsPotential_def]
  have hunit : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * Real.log x ≤ 0 := fun x hx0 hx1 ↦ by
    rcases eq_or_lt_of_le hx0 with rfl | _
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
  have htwo : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → x * Real.log x ≤ 2 * Real.log 2 := fun x hx1 hx2 ↦ by
    have hlog_le : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    exact mul_le_mul hx2 hlog_le hlog_nn (by norm_num)
  rcases le_total 0 s with hs0 | hs0
  · linarith [htwo (1 + s) (by linarith) (by linarith),
      hunit (1 - s) (by linarith) (by linarith)]
  · linarith [hunit (1 + s) (by linarith) (by linarith),
      htwo (1 - s) (by linarith) (by linarith)]

/-- Theorem 2.3 (uniform-in-time $H_h^1$ stability along projected initial data): along the
convex-splitting trajectory $\phi^m$ started from $\phi^0 = \mathcal{P}_h \mathcal{P}_N \Phi(0)$,
there exist $K_0 \in \mathbb{N}$ and $C_1 \ge 0$ independent of $K, \Delta t, m$ such that
$\|\nabla_h \phi^m\|_2 \le C_1$ for all $K \ge K_0$, $\Delta t > 0$, and $m \ge 0$. -/
theorem convexSplittingSeq_uniform_gradNorm_bound {θ₀ ε T ε₀ : ℝ} (hθ₀ : 0 < θ₀) (hε : 0 < ε)
    (hT : 0 < T) (hε₀ : 0 < ε₀) {Φ : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hsep : HasStrictSeparation T ε₀ Φ) :
    ∃ (K₀ : ℕ) (C₁ : ℝ), 0 ≤ C₁ ∧ ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt → ∀ m : ℕ,
      gradNorm (convexSplittingSeq θ₀ ε dt
        (gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ 0))) m) ≤ C₁ := by
  obtain ⟨K₀, C₄, _, hproj⟩ := fourierProj_strict_separation hT hε₀ hR hsep
  let C₁ : ℝ := Real.sqrt ((2 / ε ^ 2) * (2 * Real.log 2 + 9 * ε ^ 2 * C₄ ^ 2 + θ₀ / 2))
  refine ⟨K₀, C₁, Real.sqrt_nonneg _, fun K hK dt hdt m ↦ ?_⟩
  let u₀ : GridFun (2 * K + 1) := gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ 0))
  obtain ⟨hsep0, hnorm0⟩ := hproj K hK 0 ⟨le_rfl, hT.le⟩
  have hu₀_lt : ∀ p, |u₀ p| < 1 := fun p ↦ by
    have hp := hsep0 (gridPoint (2 * K + 1) p)
    have hu : u₀ p = (fourierProj K 4 (Φ 0)) (gridPoint (2 * K + 1) p) := by
      dsimp [u₀]; rw [gridSample_apply]
    rw [hu]
    exact abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hmean0 : |gridMean u₀| < 1 :=
    (abs_gridMean_le_l2Norm u₀).trans_lt ((l2Norm_le_linfNorm u₀).trans_lt
      ((linfNorm_lt_iff u₀).mpr hu₀_lt))
  have hstep : ∀ n, IsConvexSplittingStep θ₀ ε dt (convexSplittingSeq θ₀ ε dt u₀ n)
      (convexSplittingSeq θ₀ ε dt u₀ (n + 1)) := fun n ↦
    (convexSplittingSeq_step hε hdt hmean0 n).1
  have hbnd : ∀ n p, |convexSplittingSeq θ₀ ε dt u₀ n p| < 1 :=
    convexSplittingSeq_linfNorm_lt_one hε hdt hu₀_lt
  have hgrad := uniform_gradNorm_bound hθ₀ hε hdt hstep hbnd m
  rw [convexSplittingSeq_zero] at hgrad
  have he0_le : discreteFreeEnergy θ₀ ε u₀ ≤ 2 * Real.log 2 + 9 * ε ^ 2 * C₄ ^ 2 := by
    rw [discreteFreeEnergy_def]
    have hpot : cellInner (fun p ↦ floryHugginsPotential (u₀ p)) (fun _ ↦ 1) ≤
        2 * Real.log 2 := by
      have h1 := cellInner_le_cellInner_of_nonneg (N := 2 * K + 1)
        (u := fun p ↦ floryHugginsPotential (u₀ p)) (v := fun _ ↦ 2 * Real.log 2)
        (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) fun p ↦
          floryHugginsPotential_le_two_log_two (le_of_lt (abs_lt.mp (hu₀_lt p)).1)
            (le_of_lt (abs_lt.mp (hu₀_lt p)).2)
      have hconst : cellInner (fun _ : GridIdx (2 * K + 1) ↦ 2 * Real.log 2) (fun _ ↦ 1) =
          2 * Real.log 2 := by
        rw [← gridMean_def, gridMean_const]
      exact h1.trans_eq hconst
    have hg0 : gradNorm u₀ ≤ 3 * Real.sqrt 2 * C₄ :=
      (gradNorm_gridSample_le (fourierProj K 4 (Φ 0))).trans
        (mul_le_mul_of_nonneg_left hnorm0 (by positivity))
    have hg0_sq : (gradNorm u₀) ^ 2 ≤ 18 * C₄ ^ 2 := by
      have hsq := pow_le_pow_left₀ (gradNorm_nonneg u₀) hg0 2
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (gradNorm u₀) ^ 2 ≤ (3 * Real.sqrt 2 * C₄) ^ 2 := hsq
        _ = 9 * (Real.sqrt 2) ^ 2 * C₄ ^ 2 := by ring
        _ = 18 * C₄ ^ 2 := by rw [h2]; ring
    have hl2_nn : 0 ≤ (θ₀ / 2) * (l2Norm u₀) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith [sq_nonneg ε]
  have hsq : (gradNorm (convexSplittingSeq θ₀ ε dt u₀ m)) ^ 2 ≤ C₁ ^ 2 := by
    have hlog2 : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))
    have hnonneg : 0 ≤ (2 / ε ^ 2) * (2 * Real.log 2 + 9 * ε ^ 2 * C₄ ^ 2 + θ₀ / 2) := by
      positivity
    rw [show C₁ ^ 2 = (2 / ε ^ 2) * (2 * Real.log 2 + 9 * ε ^ 2 * C₄ ^ 2 + θ₀ / 2) from
      Real.sq_sqrt hnonneg]
    calc (gradNorm (convexSplittingSeq θ₀ ε dt u₀ m)) ^ 2
        ≤ (2 / ε ^ 2) * (discreteFreeEnergy θ₀ ε u₀ + θ₀ / 2) := hgrad
      _ ≤ (2 / ε ^ 2) * (2 * Real.log 2 + 9 * ε ^ 2 * C₄ ^ 2 + θ₀ / 2) := by gcongr
  nlinarith [gradNorm_nonneg (convexSplittingSeq θ₀ ε dt u₀ m), Real.sqrt_nonneg
    ((2 / ε ^ 2) * (2 * Real.log 2 + 9 * ε ^ 2 * C₄ ^ 2 + θ₀ / 2))]

/-! ### 3. Optimal-Rate Convergence of the Convex-Splitting Scheme (Theorem 2.4) -/

private lemma scheme_step_error_energy_ineq {N : ℕ} [NeZero N] {θ₀ ε dt : ℝ} (hε : 0 < ε)
    (hdt : 0 < dt) {ΦN_prev ΦN_next φ_prev φ_next τ : GridFun N}
    (hΦN_next_lt : ∀ p, |ΦN_next p| < 1) (hφ_next_lt : ∀ p, |φ_next p| < 1)
    (hΦN_eq : ∀ p, (ΦN_next p - ΦN_prev p) / dt =
      discreteLaplacian (chemicalPotential θ₀ ε ΦN_prev ΦN_next) p + τ p)
    (hφ_step : IsConvexSplittingStep θ₀ ε dt φ_prev φ_next)
    (he_prev_mean : gridMean (ΦN_prev - φ_prev) = 0)
    (he_next_mean : gridMean (ΦN_next - φ_next) = 0)
    (hτ_mean : gridMean τ = 0) :
    let ePrev : MeanZeroGrid N := ⟨ΦN_prev - φ_prev, (mem_meanZeroGrid_iff _).mpr he_prev_mean⟩
    let eNext : MeanZeroGrid N := ⟨ΦN_next - φ_next, (mem_meanZeroGrid_iff _).mpr he_next_mean⟩
    (hMinusOneNorm eNext) ^ 2 - (hMinusOneNorm ePrev) ^ 2 +
      ε ^ 2 * dt * (gradNorm eNext.1) ^ 2 ≤
      (2 * θ₀ ^ 2 / ε ^ 2) * dt * (hMinusOneNorm ePrev) ^ 2 +
        (1 / (128 * ε ^ 2)) * dt * hMinusOneSq τ := by
  intro ePrev eNext
  let fhDiff : GridFun N := fun p ↦ floryHugginsDeriv (ΦN_next p) - floryHugginsDeriv (φ_next p)
  let mFh : MeanZeroGrid N :=
    ⟨discreteLaplacian fhDiff, (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian _)⟩
  let mPrev : MeanZeroGrid N :=
    ⟨discreteLaplacian ePrev.1, (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian _)⟩
  let mLap : MeanZeroGrid N := ⟨discreteLaplacian (discreteLaplacian eNext.1),
    (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian _)⟩
  let mTau : MeanZeroGrid N := ⟨τ, (mem_meanZeroGrid_iff _).mpr hτ_mean⟩
  have hdiff_eq : eNext - ePrev =
      dt • mFh + (-θ₀ * dt) • mPrev + (-ε ^ 2 * dt) • mLap + dt • mTau := by
    ext p
    have hp1 := hΦN_eq p
    have hp2 := (isConvexSplittingStep_iff θ₀ ε dt φ_prev φ_next).mp hφ_step p
    have hchem : discreteLaplacian (chemicalPotential θ₀ ε ΦN_prev ΦN_next) p -
        discreteLaplacian (chemicalPotential θ₀ ε φ_prev φ_next) p =
        discreteLaplacian fhDiff p - θ₀ * discreteLaplacian ePrev.1 p -
          ε ^ 2 * discreteLaplacian (discreteLaplacian eNext.1) p := by
      have hc : chemicalPotential θ₀ ε ΦN_prev ΦN_next - chemicalPotential θ₀ ε φ_prev φ_next =
          fhDiff - θ₀ • ePrev.1 - ε ^ 2 • discreteLaplacian eNext.1 := by
        ext q
        simp only [Pi.sub_apply, chemicalPotential_apply, Pi.smul_apply, smul_eq_mul, fhDiff,
          ePrev, eNext]
        rw [discreteLaplacian_sub, Pi.sub_apply]
        ring
      have hdl := congrArg discreteLaplacian hc
      rw [discreteLaplacian_sub, discreteLaplacian_sub, discreteLaplacian_sub,
        discreteLaplacian_smul, discreteLaplacian_smul] at hdl
      exact congrFun hdl p
    have hstep_e : (eNext.1 p - ePrev.1 p) / dt =
        discreteLaplacian fhDiff p - θ₀ * discreteLaplacian ePrev.1 p -
          ε ^ 2 * discreteLaplacian (discreteLaplacian eNext.1) p + τ p := by
      have hlhs : (eNext.1 p - ePrev.1 p) / dt =
          (ΦN_next p - ΦN_prev p) / dt - (φ_next p - φ_prev p) / dt := by
        change ((ΦN_next p - φ_next p) - (ΦN_prev p - φ_prev p)) / dt = _
        ring
      rw [hlhs, hp1, hp2, ← hchem]
      ring
    have hmul := congrArg (fun x ↦ dt * x) hstep_e
    rw [mul_div_cancel₀ _ hdt.ne'] at hmul
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mFh, mPrev, mLap, mTau]
    linarith
  have h2 := two_mul_hMinusOneInner_sub_eq eNext ePrev
  have hpair : hMinusOneInner eNext (eNext - ePrev) =
      dt * (-cellInner eNext.1 fhDiff) +
      (-θ₀ * dt) * (-cellInner eNext.1 ePrev.1) +
      (-ε ^ 2 * dt) * (-cellInner eNext.1 (discreteLaplacian eNext.1)) +
      dt * hMinusOneInner eNext mTau := by
    rw [hdiff_eq]
    simp only [hMinusOneInner_add_right, hMinusOneInner_smul_right]
    dsimp only [mFh, mPrev, mLap]
    rw [hMinusOneInner_discreteLaplacian, hMinusOneInner_discreteLaplacian,
      hMinusOneInner_discreteLaplacian]
  have hnonneg_lhs : 0 ≤ (hMinusOneNorm (eNext - ePrev)) ^ 2 := sq_nonneg _
  have hfh_nonpos : dt * (-cellInner eNext.1 fhDiff) ≤ 0 := by
    have hci : 0 ≤ cellInner eNext.1 fhDiff := by
      rw [cellInner_def]
      refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ ?_)
      have hp1 := abs_lt.mp (hΦN_next_lt p)
      have hp2 := abs_lt.mp (hφ_next_lt p)
      have hmon := floryHugginsDeriv_sub_mul_ge hp1.1 hp1.2 hp2.1 hp2.2
      change 0 ≤ (ΦN_next p - φ_next p) *
        (floryHugginsDeriv (ΦN_next p) - floryHugginsDeriv (φ_next p))
      linarith
    nlinarith
  have hlap_eq : (-ε ^ 2 * dt) * (-cellInner eNext.1 (discreteLaplacian eNext.1)) =
      -(ε ^ 2 * dt * (gradNorm eNext.1) ^ 2) := by
    rw [inner_discreteLaplacian_eq_neg, ← sq_gradNorm]
    ring
  have hcs_prev : 2 * ((-θ₀ * dt) * (-cellInner eNext.1 ePrev.1)) ≤
      (ε ^ 2 * dt / 2) * (gradNorm eNext.1) ^ 2 +
        (2 * θ₀ ^ 2 / ε ^ 2) * dt * (hMinusOneNorm ePrev) ^ 2 := by
    have hci := abs_cellInner_meanZero_le eNext ePrev
    have hy : 2 * (|θ₀| * hMinusOneNorm ePrev) * gradNorm eNext.1 ≤
        (ε ^ 2 / 2) * (gradNorm eNext.1) ^ 2 +
          (2 * θ₀ ^ 2 / ε ^ 2) * (hMinusOneNorm ePrev) ^ 2 := by
      have hsq : 0 ≤ (ε ^ 2 * gradNorm eNext.1 - 2 * |θ₀| * hMinusOneNorm ePrev) ^ 2 :=
        sq_nonneg _
      have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hid : ε ^ 2 * ((ε ^ 2 / 2) * (gradNorm eNext.1) ^ 2 +
            (2 * θ₀ ^ 2 / ε ^ 2) * (hMinusOneNorm ePrev) ^ 2 -
            2 * (|θ₀| * hMinusOneNorm ePrev) * gradNorm eNext.1) =
          (1 / 2 : ℝ) * (ε ^ 2 * gradNorm eNext.1 - 2 * |θ₀| * hMinusOneNorm ePrev) ^ 2 := by
        have habs : |θ₀| ^ 2 = θ₀ ^ 2 := sq_abs θ₀
        field_simp [he2.ne']
        nlinarith
      have hnonneg : 0 ≤ ε ^ 2 * ((ε ^ 2 / 2) * (gradNorm eNext.1) ^ 2 +
          (2 * θ₀ ^ 2 / ε ^ 2) * (hMinusOneNorm ePrev) ^ 2 -
          2 * (|θ₀| * hMinusOneNorm ePrev) * gradNorm eNext.1) := by
        rw [hid]
        positivity
      nlinarith
    have h1 : 2 * ((-θ₀ * dt) * (-cellInner eNext.1 ePrev.1)) ≤
        2 * dt * (|θ₀| * |cellInner eNext.1 ePrev.1|) := by
      have hle := le_abs_self (θ₀ * cellInner eNext.1 ePrev.1)
      rw [abs_mul] at hle
      nlinarith
    have h2' : 2 * dt * (|θ₀| * |cellInner eNext.1 ePrev.1|) ≤
        dt * (2 * (|θ₀| * hMinusOneNorm ePrev) * gradNorm eNext.1) := by
      have h3 := mul_le_mul_of_nonneg_left hci (abs_nonneg θ₀)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left hy hdt.le
    linarith
  have hcs_tau : 2 * (dt * hMinusOneInner eNext mTau) ≤
      (ε ^ 2 * dt / 2) * (gradNorm eNext.1) ^ 2 + (1 / (128 * ε ^ 2)) * dt * hMinusOneSq τ := by
    have hcs1 := (le_abs_self _).trans (abs_hMinusOneInner_le_norm_mul eNext mTau)
    have hp1 := hMinusOneNorm_le_gradNorm eNext
    have hτ_sq : hMinusOneSq τ = (hMinusOneNorm mTau) ^ 2 := by
      rw [hMinusOneSq_def, sq_hMinusOneNorm]
      have hmt : toMeanZero τ = mTau := Subtype.ext (toMeanZero_val_of_mean_zero hτ_mean)
      rw [hmt]
    have hy : 2 * (((1 / 16 : ℝ) * hMinusOneNorm mTau) * gradNorm eNext.1) ≤
        (ε ^ 2 / 2) * (gradNorm eNext.1) ^ 2 +
          (1 / (128 * ε ^ 2)) * (hMinusOneNorm mTau) ^ 2 := by
      have hsq : 0 ≤ (ε ^ 2 * gradNorm eNext.1 - (1 / 8 : ℝ) * hMinusOneNorm mTau) ^ 2 :=
        sq_nonneg _
      have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hid : ε ^ 2 * ((ε ^ 2 / 2) * (gradNorm eNext.1) ^ 2 +
            (1 / (128 * ε ^ 2)) * (hMinusOneNorm mTau) ^ 2 -
            2 * (((1 / 16 : ℝ) * hMinusOneNorm mTau) * gradNorm eNext.1)) =
          (1 / 2 : ℝ) * (ε ^ 2 * gradNorm eNext.1 - (1 / 8 : ℝ) * hMinusOneNorm mTau) ^ 2 := by
        field_simp [he2.ne']
        ring
      have hnonneg : 0 ≤ ε ^ 2 * ((ε ^ 2 / 2) * (gradNorm eNext.1) ^ 2 +
          (1 / (128 * ε ^ 2)) * (hMinusOneNorm mTau) ^ 2 -
          2 * (((1 / 16 : ℝ) * hMinusOneNorm mTau) * gradNorm eNext.1)) := by
        rw [hid]
        positivity
      nlinarith
    have hprod : hMinusOneInner eNext mTau ≤
        ((1 / 16 : ℝ) * hMinusOneNorm mTau) * gradNorm eNext.1 := by
      calc hMinusOneInner eNext mTau ≤ hMinusOneNorm eNext * hMinusOneNorm mTau := hcs1
        _ ≤ ((1 / 16 : ℝ) * gradNorm eNext.1) * hMinusOneNorm mTau :=
            mul_le_mul_of_nonneg_right hp1 (hMinusOneNorm_nonneg mTau)
        _ = ((1 / 16 : ℝ) * hMinusOneNorm mTau) * gradNorm eNext.1 := by ring
    have h4 : 2 * hMinusOneInner eNext mTau ≤
        (ε ^ 2 / 2) * (gradNorm eNext.1) ^ 2 +
          (1 / (128 * ε ^ 2)) * (hMinusOneNorm mTau) ^ 2 :=
      (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans hy
    have h5 := mul_le_mul_of_nonneg_left h4 hdt.le
    rw [hτ_sq]
    linarith
  linarith

/-- Theorem 2.4 (`\label{thm:preliminary-convergence}`, Equation (2.15)): optimal-rate
$\ell^\infty(0, T; H_h^{-1}) \cap \ell^2(0, T; H_h^1)$ convergence estimate for the
first-order convex-splitting scheme (2.6). -/
theorem convexSplitting_convergence {θ₀ ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) :
    ∃ (K₀ : ℕ) (C₂ : ℝ), 0 < C₂ ∧ ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt → ∀ {k : ℕ},
      ((k : ℝ) * dt ≤ T) →
      let N : ℕ := 2 * K + 1
      let u₀ : GridFun N := gridSample (fourierProj K 4 (Φ 0))
      let φ : ℕ → GridFun N := convexSplittingSeq θ₀ ε dt u₀
      let err : ℕ → GridFun N := fun m ↦ gridSample (fourierProj K 4 (Φ ((m : ℝ) * dt))) - φ m
      ∃ hm : gridMean (err k) = 0,
        hMinusOneNorm ⟨err k, (mem_meanZeroGrid_iff _).mpr hm⟩ +
          Real.sqrt (ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 k, (gradNorm (err m)) ^ 2) ≤
          C₂ * (dt + (meshSize N) ^ 2) := by
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := ((inRegularityClass_iff T Φ).mp hR).1
  have hpde' := (satisfiesCHPDE_iff θ₀ ε T Φ Φ_t).mp hpde
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_strictSeparation_of_abs_lt_one hT.le hΦ_cont hpde'.1
  obtain ⟨K_sep, _, _, hproj_sep⟩ := fourierProj_strict_separation hT hε₀ hR hsep
  obtain ⟨K_tau, C_τ, hC_τ, htau_sum⟩ := sum_schemeTruncationResidual_sq_le hT hR hd hpde
  let K₀ : ℕ := max K_sep K_tau
  let A : ℝ := 2 * θ₀ ^ 2 / ε ^ 2
  let B : ℝ := 1 / (128 * ε ^ 2)
  let M₂ : ℝ := Real.sqrt (Real.exp (A * T) * B * C_τ)
  let C₂ : ℝ := 2 * max M₂ 1
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨K₀, C₂, hC₂_pos, fun K hK dt hdt k hk ↦ ?_⟩
  intro N u₀ φ err
  have hK_sep : K ≥ K_sep := (le_max_left _ _).trans hK
  have hK_tau : K ≥ K_tau := (le_max_right _ _).trans hK
  have hu₀_lt : ∀ p, |u₀ p| < 1 := fun p ↦ by
    have hs := (hproj_sep K hK_sep 0 ⟨le_rfl, hT.le⟩).1 (gridPoint N p)
    have hu : u₀ p = (fourierProj K 4 (Φ 0)) (gridPoint N p) := by
      dsimp [u₀]; rw [gridSample_apply]
    rw [hu]
    exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmean0 : |gridMean u₀| < 1 :=
    (abs_gridMean_le_l2Norm u₀).trans_lt ((l2Norm_le_linfNorm u₀).trans_lt
      ((linfNorm_lt_iff u₀).mpr hu₀_lt))
  have herr_mean : ∀ m : ℕ, (m : ℝ) * dt ≤ T → gridMean (err m) = 0 := fun m hm ↦ by
    have hm_mem : (m : ℝ) * dt ∈ Icc 0 T := ⟨by positivity, hm⟩
    have h1 := (fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K 4 hm_mem).2
    have h0 := (fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K 4 ⟨le_rfl, hT.le⟩).2
    have h2 : gridMean (φ m) = gridMean u₀ := convexSplittingSeq_gridMean θ₀ ε dt u₀ m
    dsimp [err]
    rw [gridMean_sub, h1, h2]
    change _ - gridMean (gridSample (N := N) (fourierProj K 4 (Φ 0))) = 0
    rw [h0, sub_self]
  let errMZ : ℕ → MeanZeroGrid N := fun m ↦ toMeanZero (err m)
  have herrMZ_eq : ∀ m : ℕ, (m : ℝ) * dt ≤ T → (errMZ m).1 = err m := fun m hm ↦
    toMeanZero_val_of_mean_zero (herr_mean m hm)
  have hgronwall : ∀ n ≤ k,
      (hMinusOneNorm (errMZ n)) ^ 2 +
        ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 n, (gradNorm (err m)) ^ 2 ≤
      Real.exp ((n : ℝ) * A * dt) *
        (B * (dt * ∑ m ∈ Finset.range n,
          hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m))) := by
    intro n hn
    induction n with
    | zero =>
      have he0 : err 0 = 0 := by simp [err, φ, u₀]
      have hz0 : errMZ 0 = 0 := by ext p; simp [errMZ, he0]
      rw [hz0]
      have hh0 : hMinusOneNorm (0 : MeanZeroGrid N) = 0 := by
        have hsq : (hMinusOneNorm (0 : MeanZeroGrid N)) ^ 2 = 0 := by
          rw [sq_hMinusOneNorm, hMinusOneInner_eq_cellInner]
          simp
        exact sq_eq_zero_iff.mp hsq
      simp [hh0]
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hn
      have hih := ih hm_le
      have hm1_T : ((m + 1 : ℕ) : ℝ) * dt ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hdt.le).trans hk
      have hm_T : (m : ℝ) * dt ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hdt.le).trans hk
      have hm_mem : (m : ℝ) * dt ∈ Icc 0 T := ⟨by positivity, hm_T⟩
      have hm1_mem : ((m + 1 : ℕ) : ℝ) * dt ∈ Icc 0 T := ⟨by positivity, hm1_T⟩
      have hΦN_lt : ∀ p,
          |gridSample (N := N) (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt))) p| < 1 :=
        fun p ↦ by
          have hs := (hproj_sep K hK_sep _ hm1_mem).1 (gridPoint N p)
          rw [gridSample_apply]
          exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hφ_lt : ∀ p, |φ (m + 1) p| < 1 :=
        convexSplittingSeq_linfNorm_lt_one hε hdt hu₀_lt (m + 1)
      have hΦN_eq : ∀ p,
          (gridSample (N := N) (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt))) p -
              gridSample (N := N) (fourierProj K 4 (Φ ((m : ℝ) * dt))) p) / dt =
            discreteLaplacian (chemicalPotential θ₀ ε
              (gridSample (N := N) (fourierProj K 4 (Φ ((m : ℝ) * dt))))
              (gridSample (N := N) (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt))))) p +
              schemeTruncationResidual θ₀ ε dt K Φ m p := fun p ↦ by
        rw [schemeTruncationResidual_apply]
        ring
      have hφ_step : IsConvexSplittingStep θ₀ ε dt (φ m) (φ (m + 1)) :=
        (convexSplittingSeq_step hε hdt hmean0 m).1
      have hτ_mean : gridMean (schemeTruncationResidual θ₀ ε dt K Φ m) = 0 :=
        gridMean_schemeTruncationResidual_eq_zero hT hε₀ hR hsep hd hpde hm_mem hm1_mem
      have hm1_mean : gridMean (err (m + 1)) = 0 := herr_mean (m + 1) hm1_T
      have hineq := scheme_step_error_energy_ineq hε hdt hΦN_lt hφ_lt hΦN_eq hφ_step
        (herr_mean m hm_T) hm1_mean hτ_mean
      dsimp only at hineq
      have he_m : (⟨gridSample (N := N) (fourierProj K 4 (Φ ((m : ℝ) * dt))) - φ m,
          (mem_meanZeroGrid_iff _).mpr (herr_mean m hm_T)⟩ : MeanZeroGrid N) = errMZ m :=
        Subtype.ext (herrMZ_eq m hm_T).symm
      have he_m1 : (⟨gridSample (N := N) (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt))) -
            φ (m + 1),
          (mem_meanZeroGrid_iff _).mpr hm1_mean⟩ : MeanZeroGrid N) = errMZ (m + 1) :=
        Subtype.ext (herrMZ_eq (m + 1) hm1_T).symm
      change (hMinusOneNorm (⟨gridSample (N := N) (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt))) -
              φ (m + 1), (mem_meanZeroGrid_iff _).mpr hm1_mean⟩ : MeanZeroGrid N)) ^ 2 -
            (hMinusOneNorm (⟨gridSample (N := N) (fourierProj K 4 (Φ ((m : ℝ) * dt))) - φ m,
              (mem_meanZeroGrid_iff _).mpr (herr_mean m hm_T)⟩ : MeanZeroGrid N)) ^ 2 +
            ε ^ 2 * dt * (gradNorm (err (m + 1))) ^ 2 ≤
          (2 * θ₀ ^ 2 / ε ^ 2) * dt * (hMinusOneNorm (⟨gridSample (N := N) (fourierProj K 4
              (Φ ((m : ℝ) * dt))) - φ m,
            (mem_meanZeroGrid_iff _).mpr (herr_mean m hm_T)⟩ : MeanZeroGrid N)) ^ 2 +
            (1 / (128 * ε ^ 2)) * dt *
              hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) at hineq
      rw [he_m, he_m1] at hineq
      have hstep_b : (hMinusOneNorm (errMZ (m + 1))) ^ 2 +
            ε ^ 2 * dt * (gradNorm (err (m + 1))) ^ 2 ≤
          (1 + A * dt) * (hMinusOneNorm (errMZ m)) ^ 2 +
            B * dt * hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) := by
        dsimp [A, B]; linarith
      have hsum_split : ∑ j ∈ Finset.Icc 1 (m + 1), (gradNorm (err j)) ^ 2 =
          (∑ j ∈ Finset.Icc 1 m, (gradNorm (err j)) ^ 2) + (gradNorm (err (m + 1))) ^ 2 :=
        Finset.sum_Icc_succ_top (by omega) _
      have hSm_nn : 0 ≤ ε ^ 2 * dt * ∑ j ∈ Finset.Icc 1 m, (gradNorm (err j)) ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg ε) hdt.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hAdt_nn : 0 ≤ A * dt := mul_nonneg hA_nn hdt.le
      have h1Adt : (hMinusOneNorm (errMZ (m + 1))) ^ 2 +
            ε ^ 2 * dt * ∑ j ∈ Finset.Icc 1 (m + 1), (gradNorm (err j)) ^ 2 ≤
          (1 + A * dt) * ((hMinusOneNorm (errMZ m)) ^ 2 +
            ε ^ 2 * dt * ∑ j ∈ Finset.Icc 1 m, (gradNorm (err j)) ^ 2) +
            B * dt * hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) := by
        rw [hsum_split, mul_add]
        nlinarith
      have hexp_1 : 1 + A * dt ≤ Real.exp (A * dt) := by
        linarith [Real.add_one_le_exp (A * dt)]
      have hexp_mul : (1 + A * dt) * ((hMinusOneNorm (errMZ m)) ^ 2 +
            ε ^ 2 * dt * ∑ j ∈ Finset.Icc 1 m, (gradNorm (err j)) ^ 2) ≤
          Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) *
            (B * (dt * ∑ j ∈ Finset.range m,
              hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ j))) := by
        have h1 := mul_le_mul_of_nonneg_left hih (by positivity : 0 ≤ 1 + A * dt)
        have hT_nn : 0 ≤ B * (dt * ∑ j ∈ Finset.range m,
            hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ j)) := by
          refine mul_nonneg hB_nn (mul_nonneg hdt.le (Finset.sum_nonneg fun j _ ↦ ?_))
          rw [hMinusOneSq_def]
          exact hMinusOneInner_self_nonneg _
        have h2 := mul_le_mul_of_nonneg_right hexp_1
          (mul_nonneg (Real.exp_pos ((m : ℝ) * A * dt)).le hT_nn)
        have hexp_eq : Real.exp (A * dt) * Real.exp ((m : ℝ) * A * dt) =
            Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) := by
          rw [← Real.exp_add]
          congr 1; push_cast; ring
        calc (1 + A * dt) * ((hMinusOneNorm (errMZ m)) ^ 2 +
                ε ^ 2 * dt * ∑ j ∈ Finset.Icc 1 m, (gradNorm (err j)) ^ 2)
            ≤ (1 + A * dt) * (Real.exp ((m : ℝ) * A * dt) *
                (B * (dt * ∑ j ∈ Finset.range m,
                  hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ j)))) := h1
          _ ≤ Real.exp (A * dt) * (Real.exp ((m : ℝ) * A * dt) *
                (B * (dt * ∑ j ∈ Finset.range m,
                  hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ j)))) := h2
          _ = Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) *
                (B * (dt * ∑ j ∈ Finset.range m,
                  hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ j))) := by
              rw [← mul_assoc, hexp_eq]
      have hexp_ge1 : 1 ≤ Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) :=
        Real.one_le_exp (by positivity)
      have htau_nn : 0 ≤ B * dt * hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) := by
        refine mul_nonneg (mul_nonneg hB_nn hdt.le) ?_
        rw [hMinusOneSq_def]
        exact hMinusOneInner_self_nonneg _
      have htau_le : B * dt * hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) ≤
          Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) *
            (B * dt * hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m)) :=
        le_mul_of_one_le_left htau_nn hexp_ge1
      have hsum_range :
          Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) *
              (B * (dt * ∑ j ∈ Finset.range m,
                hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ j))) +
            Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) *
              (B * dt * hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m)) =
          Real.exp (((m + 1 : ℕ) : ℝ) * A * dt) *
            (B * (dt * ∑ j ∈ Finset.range (m + 1),
              hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ j))) := by
        rw [Finset.sum_range_succ]
        ring
      linarith
  have hgk := hgronwall k le_rfl
  have hexp_k : Real.exp ((k : ℝ) * A * dt) ≤ Real.exp (A * T) :=
    Real.exp_le_exp.mpr (by
      calc (k : ℝ) * A * dt = A * ((k : ℝ) * dt) := by ring
        _ ≤ A * T := mul_le_mul_of_nonneg_left hk hA_nn)
  have htau_k := htau_sum K hK_tau hdt hk
  have htau_k_nn : 0 ≤ dt * ∑ m ∈ Finset.range k,
      hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) := by
    refine mul_nonneg hdt.le (Finset.sum_nonneg fun m _ ↦ ?_)
    rw [hMinusOneSq_def]
    exact hMinusOneInner_self_nonneg _
  have hbound_sq : (hMinusOneNorm (errMZ k)) ^ 2 +
        ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 k, (gradNorm (err m)) ^ 2 ≤
      (max M₂ 1 * (dt + (meshSize N) ^ 2)) ^ 2 := by
    have h1 : Real.exp ((k : ℝ) * A * dt) *
          (B * (dt * ∑ m ∈ Finset.range k,
            hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m))) ≤
        Real.exp (A * T) * B * (C_τ * (dt + (meshSize N) ^ 2) ^ 2) :=
      (mul_le_mul hexp_k (mul_le_mul_of_nonneg_left htau_k hB_nn)
        (mul_nonneg hB_nn htau_k_nn) (Real.exp_pos _).le).trans_eq (by ring)
    have hM2_sq : M₂ ^ 2 = Real.exp (A * T) * B * C_τ :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.exp_pos _).le hB_nn) hC_τ)
    have h2 : Real.exp (A * T) * B * (C_τ * (dt + (meshSize N) ^ 2) ^ 2) =
        M₂ ^ 2 * (dt + (meshSize N) ^ 2) ^ 2 := by
      rw [hM2_sq]; ring
    have h3 : M₂ ^ 2 * (dt + (meshSize N) ^ 2) ^ 2 ≤
        (max M₂ 1 * (dt + (meshSize N) ^ 2)) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left M₂ 1) 2
    exact hgk.trans ((h1.trans_eq h2).trans h3)
  refine ⟨herr_mean k hk, ?_⟩
  have heK_eq : (⟨err k, (mem_meanZeroGrid_iff _).mpr (herr_mean k hk)⟩ : MeanZeroGrid N) =
      errMZ k := Subtype.ext (herrMZ_eq k hk).symm
  rw [heK_eq]
  have hsum_nn : 0 ≤ ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 k, (gradNorm (err m)) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) hdt.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1_sq : (hMinusOneNorm (errMZ k)) ^ 2 ≤ (max M₂ 1 * (dt + (meshSize N) ^ 2)) ^ 2 := by
    linarith
  have h2_sq : (Real.sqrt (ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 k, (gradNorm (err m)) ^ 2)) ^ 2 ≤
      (max M₂ 1 * (dt + (meshSize N) ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hsum_nn]
    linarith [sq_nonneg (hMinusOneNorm (errMZ k))]
  have hrhs_nn : 0 ≤ max M₂ 1 * (dt + (meshSize N) ^ 2) := by
    have := (meshSize_pos N).le
    positivity
  have h1 : hMinusOneNorm (errMZ k) ≤ max M₂ 1 * (dt + (meshSize N) ^ 2) := by
    rw [← Real.sqrt_sq (hMinusOneNorm_nonneg (errMZ k)), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt h1_sq
  have h2 : Real.sqrt (ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 k, (gradNorm (err m)) ^ 2) ≤
      max M₂ 1 * (dt + (meshSize N) ^ 2) := by
    rw [← Real.sqrt_sq (Real.sqrt_nonneg _), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt h2_sq
  dsimp [C₂]
  linarith

end Papers.arxiv_2401_16316
