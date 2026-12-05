module

public import Papers.arxiv_2407_19640.BenchmarkDDEs
public import Papers.arxiv_2407_19640.GaussianProcessOpt
public import Papers.arxiv_2407_19640.RetardedBanach
public import Papers.arxiv_2407_19640.SindyRegression

/-!
# Delay and Parameter Discovery via Bayesian Optimization and SINDy

Formalization of Section 5 (`\label{sec:methods}`, lines 321–339, `\eqref{eq:opttau}`, Footnote 3,
and the Figure 1 end-to-end discovery pipeline) and its integration with Sections 2, 3, 4, and 6
of Alessandro Pecile, Nicola Demo, Marco Tezzele, Gianluigi Rozza, and Dimitri Breda,
*Data-driven Discovery of Delay Differential Equations with Discrete Delays* (`arXiv:2407.19640`),
staged in `main_with_bib.tex`.

## Main declarations

* SINDy matrix residual and `\eqref{eq:opttau}` candidate optimization (in
  `Papers.arxiv_2407_19640`):
  `sindyMatrixResidualSq`, `sindyMatrixResidual`, `sindyMatrixResidual_eq_zero_iff`,
  `exists_sindyMinimizerMatrix_of_pos`, `sindyMatrixResidual_le_of_isMinOn`,
  `tendsto_sindyMatrixResidual_of_isMinOn`, `exists_isMinOn_candidate_error`,
  `isMinOn_sindyDelayError_of_exact`, `interpolatedDelaySnapshotMatrix`,
  `abs_sub_interpolatedDelaySnapshotMatrix_le`, `frobenius_sub_interpolatedDelaySnapshotMatrix_le`.
* Closed-loop Expected Improvement BO over finite candidate grids:
  `productCandEmbed`, `productCandEmbed_injective`, `boNextAcquisition`,
  `boNextAcquisition_mem_eq_zero`, `boNextAcquisition_not_mem_pos`,
  `not_mem_of_isMaxOn_boNextAcquisition`, `not_mem_of_isMinOn_neg_boNextAcquisition`,
  `boTrajectory_reaches_univ`, `boTrajectory_global_min`, `boEarlyStop_isMinOn_of_zero`.
* Multivariate superfluous-delay embedding and ordered-pair symmetry:
  `embedColMap`, `embedPolyExponent`, `polyLibraryMatrix_multiDelay_embed`,
  `multiDelay_embed_exact`, `swapDelayIdxEquiv`, `swapTwoDelayColEquiv`,
  `sindyObjective_multiDelay_swap`, `isMinOn_ordered_iff_distinct`.
* Exclusion of trivial and small delays (Footnote 3):
  `multiDelayAugmentedMatrix_zero_block`, `zeroDelay_polyLibrary_not_injective`,
  `sindyObjective_zero_delay_nonunique`, `tendsto_delaySnapshotMatrix_zero`,
  `tendsto_polyLibrary_multiDelay_zero`, `tendsto_finiteDiff_residual_zero`.
* End-to-end discovery, reconstructed RFDE prediction, and Section 6 witnesses:
  `discreteDelaySol_sindy_exact`, `logistic_globalSol_sec6_sindy_exact`,
  `sir_globalSol_sec6_sindy_exact`, `mackeyGlass_globalSol_sec6_sindy_exact`,
  `multiDelay_globalSol_sec6_sindy_exact`, `sec6_logistic_bo_discovery_witness`,
  `sindyReconstructedRHS`, `reconstructed_prediction_dist_le`,
  `sec6_logistic_reconstructed_prediction_eqOn`, `sec6_mackeyGlass_joint_bo_witness`.

## Source correspondence

* `main_with_bib.tex`:
  * Section 1 Figure 1 (`\label{fig:scheme}`, lines 89–93) & Section 5 (`\label{sec:methods}`,
    `\eqref{eq:opttau}`, lines 321–339): `sindyMatrixResidual`,
    `exists_sindyMinimizerMatrix_of_pos`, `sindyMatrixResidual_le_of_isMinOn`,
    `exists_isMinOn_candidate_error`, `isMinOn_sindyDelayError_of_exact`,
    `boNextAcquisition`, `boTrajectory_reaches_univ`, `boTrajectory_global_min`,
    `boEarlyStop_isMinOn_of_zero`, `productCandEmbed_injective`, `multiDelay_embed_exact`,
    `interpolatedDelaySnapshotMatrix`, `sindyReconstructedRHS`,
    `discreteDelaySol_reconstructed_sindy_exact`, `reconstructed_prediction_dist_le`.
  * Section 5 Footnote 3 (line 338): `zeroDelay_polyLibrary_not_injective`,
    `sindyObjective_zero_delay_nonunique`, `tendsto_delaySnapshotMatrix_zero`,
    `tendsto_polyLibrary_multiDelay_zero`, `tendsto_finiteDiff_residual_zero`.
  * Section 6 (`\label{sec:results}`, lines 340–445): `isMinOn_ordered_iff_distinct` (ordered
    delay pairs $\tau_1 > \tau_2$ in Section 6.4), `logistic_globalSol_sec6_sindy_exact`,
    `sir_globalSol_sec6_sindy_exact`, `mackeyGlass_globalSol_sec6_sindy_exact`,
    `multiDelay_globalSol_sec6_sindy_exact`, `sec6_logistic_bo_discovery_witness`,
    `sec6_logistic_reconstructed_prediction_eqOn`, and `sec6_mackeyGlass_joint_bo_witness`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2407_19640

/-! ### 1. Matrix Reconstruction Error and Candidate Delay Optimization -/

section CandidateOptimization

/-- Squared Frobenius reconstruction error $\|X' - \Theta \Xi\|_F^2$ summed across state
columns $c \in \mathrm{Fin}\, n$. -/
noncomputable def sindyMatrixResidualSq {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) : ℝ :=
  ∑ c : Fin n, ‖WithLp.toLp 2 (X'ᵀ c) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ c)‖ ^ 2

/-- Definitional formula for `sindyMatrixResidualSq`. -/
lemma sindyMatrixResidualSq_def {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) :
    sindyMatrixResidualSq X' Θ Ξ =
      ∑ c : Fin n, ‖WithLp.toLp 2 (X'ᵀ c) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ c)‖ ^ 2 := rfl

/-- Nonnegativity of `sindyMatrixResidualSq`. -/
lemma sindyMatrixResidualSq_nonneg {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) :
    0 ≤ sindyMatrixResidualSq X' Θ Ξ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Entrywise expansion of `sindyMatrixResidualSq`. -/
theorem sindyMatrixResidualSq_eq_sum_sq {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) :
    sindyMatrixResidualSq X' Θ Ξ =
      ∑ c : Fin n, ∑ i : Fin m, (X' i c - ∑ j : ι, Θ i j * Ξ j c) ^ 2 := by
  rw [sindyMatrixResidualSq_def]
  exact sum_norm_sq_residual_eq X' Θ Ξ

/-- Frobenius reconstruction error $\|X' - \Theta \Xi\|_F$ used in delay and parameter
candidate minimization. -/
noncomputable def sindyMatrixResidual {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) : ℝ :=
  Real.sqrt (sindyMatrixResidualSq X' Θ Ξ)

/-- Definitional formula for `sindyMatrixResidual`. -/
lemma sindyMatrixResidual_def {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) :
    sindyMatrixResidual X' Θ Ξ = Real.sqrt (sindyMatrixResidualSq X' Θ Ξ) := rfl

/-- Nonnegativity of `sindyMatrixResidual`. -/
lemma sindyMatrixResidual_nonneg {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) :
    0 ≤ sindyMatrixResidual X' Θ Ξ :=
  Real.sqrt_nonneg _

/-- Squared value of `sindyMatrixResidual` equals `sindyMatrixResidualSq`. -/
@[simp, grind =]
lemma sindyMatrixResidual_sq {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) :
    sindyMatrixResidual X' Θ Ξ ^ 2 = sindyMatrixResidualSq X' Θ Ξ :=
  Real.sq_sqrt (sindyMatrixResidualSq_nonneg X' Θ Ξ)

/-- Exact zero-residual equivalence: `sindyMatrixResidual X' Θ Ξ = 0 ↔ X' = Θ * Ξ`. -/
theorem sindyMatrixResidual_eq_zero_iff {m n : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin n) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin n) ℝ) :
    sindyMatrixResidual X' Θ Ξ = 0 ↔ X' = Θ * Ξ := by
  rw [sindyMatrixResidual_def, Real.sqrt_eq_zero (sindyMatrixResidualSq_nonneg X' Θ Ξ),
    sindyMatrixResidualSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    sindyMatrixEq_iff_norm_residual_zero]
  refine ⟨fun h c ↦ sq_eq_zero_iff.mp (h c (Finset.mem_univ c)), fun h c _ ↦ by simp [h c]⟩

/-- Scalar-state specialization (`n = 1`): `sindyMatrixResidual` equals the Euclidean residual
norm on column `0`. -/
theorem sindyMatrixResidual_finOne_eq_norm {m : ℕ} {ι : Type*} [Fintype ι]
    (X' : Matrix (Fin m) (Fin 1) ℝ) (Θ : Matrix (Fin m) ι ℝ)
    (Ξ : Matrix ι (Fin 1) ℝ) :
    sindyMatrixResidual X' Θ Ξ =
      ‖WithLp.toLp 2 (X'ᵀ 0) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ 0)‖ := by
  rw [sindyMatrixResidual_def, sindyMatrixResidualSq_def, Fin.sum_univ_one]
  exact Real.sqrt_sq (norm_nonneg _)

/-- For every regularization weight `0 < lam`, library matrix `Θ`, and derivative snapshot `X'`,
there exists a coefficient matrix `Ξ` whose columns simultaneously minimize the convex
$\ell_1$-regularized SINDy objective. -/
theorem exists_sindyMinimizerMatrix_of_pos {m n : ℕ} {ι : Type*} [Fintype ι]
    (Θ : Matrix (Fin m) ι ℝ) (X' : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Ξ : Matrix ι (Fin n) ℝ,
      ∀ c : Fin n,
        IsMinOn (sindyObjective Θ (WithLp.toLp 2 (X'ᵀ c)) lam) Set.univ
          (WithLp.toLp 2 (Ξᵀ c)) := by
  choose ξ hξ using fun c : Fin n ↦
    exists_isMinOn_sindyObjective_of_pos Θ (WithLp.toLp 2 (X'ᵀ c)) hlam
  refine ⟨Matrix.of fun j c ↦ ξ c j, fun c ↦ ?_⟩
  rw [show WithLp.toLp 2 ((Matrix.of fun j c ↦ ξ c j)ᵀ c) = ξ c from rfl]
  exact hξ c

/-- Residual bound for any column-wise SINDy minimizer matrix `Ξ` when an exact representation
`X' = Θ * ΞStar` exists: $\|X' - \Theta \Xi\|_F \le \lambda \|\Xi^*\|_{1,2}$. -/
theorem sindyMatrixResidual_le_of_isMinOn {m n : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {X' : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {ΞStar Ξ : Matrix ι (Fin n) ℝ} (hexact : X' = Θ * ΞStar)
    (hmin : ∀ c : Fin n,
      IsMinOn (sindyObjective Θ (WithLp.toLp 2 (X'ᵀ c)) lam) Set.univ
        (WithLp.toLp 2 (Ξᵀ c))) :
    sindyMatrixResidual X' Θ Ξ ≤
      lam * Real.sqrt (∑ c : Fin n, (∑ j : ι, |ΞStar j c|) ^ 2) := by
  have hcol_bound : ∀ c : Fin n,
      ‖WithLp.toLp 2 (X'ᵀ c) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ c)‖ ≤ lam * ∑ j : ι, |ΞStar j c| := by
    intro c
    have hex_c : WithLp.toLp 2 (Θ *ᵥ (WithLp.toLp 2 (ΞStarᵀ c)).ofLp) = WithLp.toLp 2 (X'ᵀ c) :=
      congrArg (WithLp.toLp 2) ((sindyMatrixEq_iff_cols X' Θ ΞStar).mp hexact c).symm
    change ‖WithLp.toLp 2 (X'ᵀ c) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ c)‖ ≤ lam * ∑ x : ι, |ΞStarᵀ c x|
    simpa only [WithLp.ofLp_toLp] using
      norm_residual_le_of_isMinOn_sindyObjective hlam hex_c (hmin c)
  have hsq : sindyMatrixResidualSq X' Θ Ξ ≤ lam ^ 2 * ∑ c : Fin n, (∑ j : ι, |ΞStar j c|) ^ 2 := by
    rw [sindyMatrixResidualSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    calc
      ‖WithLp.toLp 2 (X'ᵀ c) - WithLp.toLp 2 (Θ *ᵥ Ξᵀ c)‖ ^ 2
          ≤ (lam * ∑ j : ι, |ΞStar j c|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hcol_bound c) 2
      _ = lam ^ 2 * (∑ j : ι, |ΞStar j c|) ^ 2 := mul_pow _ _ _
  rw [sindyMatrixResidual_def]
  calc
    Real.sqrt (sindyMatrixResidualSq X' Θ Ξ)
        ≤ Real.sqrt (lam ^ 2 * ∑ c : Fin n, (∑ j : ι, |ΞStar j c|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (lam ^ 2) * Real.sqrt (∑ c : Fin n, (∑ j : ι, |ΞStar j c|) ^ 2) :=
      Real.sqrt_mul (sq_nonneg lam) _
    _ = lam * Real.sqrt (∑ c : Fin n, (∑ j : ι, |ΞStar j c|) ^ 2) := by rw [Real.sqrt_sq hlam]

/-- Convergence of the SINDy matrix residual to `0` as `lam → 0⁺` whenever `X' = Θ * ΞStar`. -/
theorem tendsto_sindyMatrixResidual_of_isMinOn {m n : ℕ} {ι : Type*} [Fintype ι]
    {Θ : Matrix (Fin m) ι ℝ} {X' : Matrix (Fin m) (Fin n) ℝ} {ΞStar : Matrix ι (Fin n) ℝ}
    (hexact : X' = Θ * ΞStar) (Ξ : ℝ → Matrix ι (Fin n) ℝ)
    (hmin : ∀ lam > 0, ∀ c : Fin n,
      IsMinOn (sindyObjective Θ (WithLp.toLp 2 (X'ᵀ c)) lam) Set.univ
        (WithLp.toLp 2 ((Ξ lam)ᵀ c))) :
    Tendsto (fun lam ↦ sindyMatrixResidual X' Θ (Ξ lam)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C : ℝ := Real.sqrt (∑ c : Fin n, (∑ j : ι, |ΞStar j c|) ^ 2)
  have hcont : Continuous fun lam : ℝ ↦ lam * C := continuous_id.mul continuous_const
  have hbound : Tendsto (fun lam : ℝ ↦ lam * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ sindyMatrixResidual_nonneg _ _ _) ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  exact sindyMatrixResidual_le_of_isMinOn hlam.le hexact (hmin lam hlam)

/-- Every objective `g : ι → ℝ` on a nonempty finite candidate set attains a global minimum. -/
theorem exists_isMinOn_candidate_error {ι : Type*} [Finite ι] [Nonempty ι] (g : ι → ℝ) :
    ∃ iBar : ι, IsMinOn g Set.univ iBar := by
  let _ := Fintype.ofFinite ι
  obtain ⟨iBar, _, hiBar⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  exact ⟨iBar, fun i _ ↦ hiBar i (Finset.mem_univ i)⟩

/-- Exact-recovery global minimality: if a nonnegative candidate error `g : ι → ℝ` attains
`0` at `iStar` (e.g. `sindyMatrixResidual X' (Θ iStar) (Ξ iStar) = 0`), then `iStar` is a global
minimizer of `g` on `Set.univ`. -/
theorem isMinOn_sindyDelayError_of_exact {ι : Type*} (g : ι → ℝ)
    (hnn : ∀ i, 0 ≤ g i) {iStar : ι} (hzero : g iStar = 0) :
    IsMinOn g Set.univ iStar := fun i _ ↦ hzero ▸ hnn i

/-- Interpolated delayed snapshot matrix reconstructing `x_j(t_i - τ)` via piecewise linear
interpolation on a uniform grid `uniformGrid t₀ dt N`. -/
noncomputable def interpolatedDelaySnapshotMatrix {m n : ℕ} (x : ℝ → Fin n → ℝ)
    (t₀ dt : ℝ) (N : ℕ) (t : Fin m → ℝ) (τ : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ uniformGridInterp x t₀ dt N (t i - τ) j

/-- Definitional formula for `interpolatedDelaySnapshotMatrix`. -/
lemma interpolatedDelaySnapshotMatrix_def {m n : ℕ} (x : ℝ → Fin n → ℝ)
    (t₀ dt : ℝ) (N : ℕ) (t : Fin m → ℝ) (τ : ℝ) :
    interpolatedDelaySnapshotMatrix x t₀ dt N t τ =
      Matrix.of fun i j ↦ uniformGridInterp x t₀ dt N (t i - τ) j := rfl

@[simp, grind =]
lemma interpolatedDelaySnapshotMatrix_apply {m n : ℕ} (x : ℝ → Fin n → ℝ)
    (t₀ dt : ℝ) (N : ℕ) (t : Fin m → ℝ) (τ : ℝ) (i : Fin m) (j : Fin n) :
    interpolatedDelaySnapshotMatrix x t₀ dt N t τ i j =
      uniformGridInterp x t₀ dt N (t i - τ) j := rfl

/-- Entrywise linear-interpolation error bound between `delaySnapshotMatrix` and
`interpolatedDelaySnapshotMatrix` on a uniform grid with `2 ≤ N` and `0 < dt`. -/
theorem abs_sub_interpolatedDelaySnapshotMatrix_le {m n N : ℕ} {x : ℝ → Fin n → ℝ}
    {t₀ dt L τ : ℝ} {t : Fin m → ℝ} (hN : 2 ≤ N) (hdt : 0 < dt)
    (ht : ∀ i : Fin m, t i - τ ∈ Icc t₀ (t₀ + ((N - 1 : ℕ) : ℝ) * dt))
    (hlip : ∀ j : Fin n, ∀ u ∈ Icc t₀ (t₀ + ((N - 1 : ℕ) : ℝ) * dt),
      ∀ v ∈ Icc t₀ (t₀ + ((N - 1 : ℕ) : ℝ) * dt), |x u j - x v j| ≤ L * |u - v|)
    (i : Fin m) (j : Fin n) :
    |delaySnapshotMatrix x t τ i j -
        interpolatedDelaySnapshotMatrix x t₀ dt N t τ i j| ≤ L * dt / 2 := by
  simp only [delaySnapshotMatrix_apply, interpolatedDelaySnapshotMatrix_apply]
  exact abs_sub_uniformGridInterp_le hN hdt (ht i) j (hlip j)

/-- Frobenius norm error bound between `delaySnapshotMatrix` and
`interpolatedDelaySnapshotMatrix` over `m` time samples and `n` state variables. -/
theorem frobenius_sub_interpolatedDelaySnapshotMatrix_le {m n N : ℕ} {x : ℝ → Fin n → ℝ}
    {t₀ dt L τ : ℝ} {t : Fin m → ℝ} (hN : 2 ≤ N) (hdt : 0 < dt) (hL : 0 ≤ L)
    (ht : ∀ i : Fin m, t i - τ ∈ Icc t₀ (t₀ + ((N - 1 : ℕ) : ℝ) * dt))
    (hlip : ∀ j : Fin n, ∀ u ∈ Icc t₀ (t₀ + ((N - 1 : ℕ) : ℝ) * dt),
      ∀ v ∈ Icc t₀ (t₀ + ((N - 1 : ℕ) : ℝ) * dt), |x u j - x v j| ≤ L * |u - v|) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n,
        (delaySnapshotMatrix x t τ i j -
          interpolatedDelaySnapshotMatrix x t₀ dt N t τ i j) ^ 2) ≤
      Real.sqrt ((m : ℝ) * n) * (L * dt / 2) := by
  have hsum : ∑ i : Fin m, ∑ j : Fin n,
      (delaySnapshotMatrix x t τ i j -
        interpolatedDelaySnapshotMatrix x t₀ dt N t τ i j) ^ 2 ≤
      (m : ℝ) * n * (L * dt / 2) ^ 2 := by
    calc
      ∑ i : Fin m, ∑ j : Fin n,
          (delaySnapshotMatrix x t τ i j -
            interpolatedDelaySnapshotMatrix x t₀ dt N t τ i j) ^ 2
          ≤ ∑ _i : Fin m, ∑ _j : Fin n, (L * dt / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub_interpolatedDelaySnapshotMatrix_le hN hdt ht hlip i j) 2
      _ = (m : ℝ) * n * (L * dt / 2) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n,
        (delaySnapshotMatrix x t τ i j -
          interpolatedDelaySnapshotMatrix x t₀ dt N t τ i j) ^ 2)
        ≤ Real.sqrt (((m : ℝ) * n) * (L * dt / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((m : ℝ) * n) * Real.sqrt ((L * dt / 2) ^ 2) :=
      Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) _
    _ = Real.sqrt ((m : ℝ) * n) * (L * dt / 2) := by
      rw [Real.sqrt_sq (div_nonneg (mul_nonneg hL hdt.le) (by norm_num))]

end CandidateOptimization

/-! ### 2. Closed-Loop Expected Improvement Bayesian Optimization on Candidate Grids -/

section ClosedLoopBO

/-- Embedding of a finite Cartesian candidate product $T_1 \times \cdots \times T_k$ into
`EuclideanSpace ℝ (Fin k)`. -/
def productCandEmbed {k : ℕ} {r : Fin k → ℕ}
    (cand : ∀ j : Fin k, Fin (r j) → ℝ) (idx : ∀ j : Fin k, Fin (r j)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j ↦ cand j (idx j)

/-- Definitional formula for `productCandEmbed`. -/
lemma productCandEmbed_def {k : ℕ} {r : Fin k → ℕ}
    (cand : ∀ j : Fin k, Fin (r j) → ℝ) (idx : ∀ j : Fin k, Fin (r j)) :
    productCandEmbed cand idx = WithLp.toLp 2 fun j ↦ cand j (idx j) := rfl

@[simp, grind =]
lemma productCandEmbed_apply {k : ℕ} {r : Fin k → ℕ}
    (cand : ∀ j : Fin k, Fin (r j) → ℝ) (idx : ∀ j : Fin k, Fin (r j)) (j : Fin k) :
    productCandEmbed cand idx j = cand j (idx j) := rfl

/-- Coordinatewise injectivity of each factor grid `cand j` implies injectivity of the
Cartesian product embedding `productCandEmbed cand`. -/
theorem productCandEmbed_injective {k : ℕ} {r : Fin k → ℕ}
    {cand : ∀ j : Fin k, Fin (r j) → ℝ} (hcand : ∀ j, Function.Injective (cand j)) :
    Function.Injective (productCandEmbed cand) := by
  intro a b hab
  ext j
  have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v j) hab
  simp only [productCandEmbed_apply] at hpt
  exact Fin.ext_iff.mp (hcand j hpt)

/-- Expected Improvement acquisition score evaluated at candidate `cand i` given nonempty
evaluated index set `S : Finset ι` and black-box error `g`. -/
noncomputable def boNextAcquisition (σ ℓ : ℝ) {ι V : Type*} [NormedAddCommGroup V]
    [DecidableEq ι] (cand : ι → V) (g : V → ℝ)
    (S : Finset ι) (hS : S.Nonempty) (i : ι) : ℝ :=
  let _ : Nonempty S := hS.to_subtype
  gpExpectedImprovement σ ℓ (fun s : S ↦ cand s.1) (fun s : S ↦ g (cand s.1)) (cand i)

/-- Definitional formula for `boNextAcquisition`. -/
lemma boNextAcquisition_def (σ ℓ : ℝ) {ι V : Type*} [NormedAddCommGroup V]
    [DecidableEq ι] (cand : ι → V) (g : V → ℝ)
    (S : Finset ι) (hS : S.Nonempty) (i : ι) :
    boNextAcquisition σ ℓ cand g S hS i =
      let _ : Nonempty S := hS.to_subtype
      gpExpectedImprovement σ ℓ (fun s : S ↦ cand s.1) (fun s : S ↦ g (cand s.1)) (cand i) :=
  rfl

/-- `boNextAcquisition` vanishes at every already-evaluated candidate index `i ∈ S` when
`σ ≠ 0`, `ℓ ≠ 0`, and `cand` is injective. -/
theorem boNextAcquisition_mem_eq_zero {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    {S : Finset ι} (hS : S.Nonempty) {i : ι} (hi : i ∈ S) :
    boNextAcquisition σ ℓ cand g S hS i = 0 := by
  have _ : Nonempty S := hS.to_subtype
  have hsub : Function.Injective (fun s : S ↦ cand s.1) := fun a b hab ↦
    Subtype.ext (hcand hab)
  simpa only [boNextAcquisition_def] using
    gpExpectedImprovement_obs hσ hℓ hsub (fun s : S ↦ g (cand s.1)) ⟨i, hi⟩

/-- `boNextAcquisition` is strictly positive at every unevaluated candidate index `i ∉ S`
when `σ ≠ 0`, `ℓ ≠ 0`, and `cand` is injective. -/
theorem boNextAcquisition_not_mem_pos {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    {S : Finset ι} (hS : S.Nonempty) {i : ι} (hi : i ∉ S) :
    0 < boNextAcquisition σ ℓ cand g S hS i := by
  have _ : Nonempty S := hS.to_subtype
  have hsub : Function.Injective (fun s : S ↦ cand s.1) := fun a b hab ↦
    Subtype.ext (hcand hab)
  have hnot : cand i ∉ Set.range (fun s : S ↦ cand s.1) := by
    rintro ⟨⟨j, hj⟩, heq⟩
    exact hi (hcand heq ▸ hj)
  simpa only [boNextAcquisition_def] using
    gpExpectedImprovement_pos_of_not_mem_range hσ hℓ hsub (fun s : S ↦ g (cand s.1)) hnot

/-- As long as unevaluated candidates remain (`S ≠ Finset.univ`), every global maximizer of
`boNextAcquisition` is strictly outside `S` (no duplicate evaluations). -/
theorem not_mem_of_isMaxOn_boNextAcquisition {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    {S : Finset ι} (hS : S.Nonempty) (hne : S ≠ Finset.univ) {iNext : ι}
    (hmax : IsMaxOn (boNextAcquisition σ ℓ cand g S hS) Set.univ iNext) :
    iNext ∉ S := by
  intro himem
  have hmiss : ∃ j : ι, j ∉ S := by
    by_contra hnone
    push Not at hnone
    exact hne (Finset.eq_univ_of_forall hnone)
  obtain ⟨j, hj⟩ := hmiss
  have hpos : 0 < boNextAcquisition σ ℓ cand g S hS j :=
    boNextAcquisition_not_mem_pos hσ hℓ hcand g hS hj
  have hzero : boNextAcquisition σ ℓ cand g S hS iNext = 0 :=
    boNextAcquisition_mem_eq_zero hσ hℓ hcand g hS himem
  have hle : boNextAcquisition σ ℓ cand g S hS j ≤
      boNextAcquisition σ ℓ cand g S hS iNext := hmax (Set.mem_univ j)
  linarith

/-- Minimization formulation (`z = argmin (-EI)`): as long as `S ≠ Finset.univ`, every
minimizer of `-boNextAcquisition` selects an unevaluated candidate outside `S`. -/
theorem not_mem_of_isMinOn_neg_boNextAcquisition {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    {S : Finset ι} (hS : S.Nonempty) (hne : S ≠ Finset.univ) {iNext : ι}
    (hmin : IsMinOn (fun i ↦ -boNextAcquisition σ ℓ cand g S hS i) Set.univ iNext) :
    iNext ∉ S := by
  have hmax : IsMaxOn (boNextAcquisition σ ℓ cand g S hS) Set.univ iNext := fun j hj ↦
    neg_le_neg_iff.mp (hmin hj)
  exact not_mem_of_isMaxOn_boNextAcquisition hσ hℓ hcand g hS hne hmax

/-- Each Bayesian optimization acquisition step from `S ≠ Finset.univ` strictly increases the
evaluated set cardinality by `1`. -/
theorem card_insert_of_isMaxOn_boNextAcquisition {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    {S : Finset ι} (hS : S.Nonempty) (hne : S ≠ Finset.univ) {iNext : ι}
    (hmax : IsMaxOn (boNextAcquisition σ ℓ cand g S hS) Set.univ iNext) :
    (insert iNext S).card = S.card + 1 :=
  Finset.card_insert_of_notMem
    (not_mem_of_isMaxOn_boNextAcquisition hσ hℓ hcand g hS hne hmax)

private lemma boTrajectory_props {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    (S : ℕ → Finset ι) (hS0 : (S 0).Nonempty)
    (hstep : ∀ t, (S t = Finset.univ ∧ S (t + 1) = S t) ∨
      ∃ (hSt : (S t).Nonempty), S t ≠ Finset.univ ∧
        ∃ iNext, IsMaxOn (boNextAcquisition σ ℓ cand g (S t) hSt) Set.univ iNext ∧
          S (t + 1) = insert iNext (S t)) :
    ∀ t : ℕ, (S t).Nonempty ∧ (S t).card = min (Fintype.card ι) ((S 0).card + t) := by
  intro t
  induction t with
  | zero => exact ⟨hS0, (min_eq_right (Finset.card_le_univ (S 0))).symm⟩
  | succ t ih =>
      rcases ih with ⟨hSt_ne, hcard_t⟩
      rcases hstep t with ⟨huniv, heq⟩ | ⟨hSt, hne, iNext, hmax, hins⟩
      · refine ⟨heq ▸ hSt_ne, ?_⟩
        rw [heq, huniv, Finset.card_univ]
        have hle : Fintype.card ι ≤ (S 0).card + t := by
          rw [← Finset.card_univ (α := ι), ← huniv, hcard_t]; exact min_le_right _ _
        exact (min_eq_left (le_trans hle (Nat.le_succ _))).symm
      · have hlt : (S t).card < Fintype.card ι :=
          lt_of_le_of_ne (Finset.card_le_univ _) (fun h ↦ hne (Finset.eq_univ_of_card _ h))
        rw [min_def] at hcard_t
        have hcard_eq : (S t).card = (S 0).card + t := by split_ifs at hcard_t <;> omega
        have hcard_succ : (S (t + 1)).card = (S t).card + 1 :=
          hins ▸ card_insert_of_isMaxOn_boNextAcquisition hσ hℓ hcand g hSt hne hmax
        refine ⟨hins ▸ Finset.insert_nonempty _ _, ?_⟩
        rw [hcard_succ, hcard_eq, Nat.add_assoc]
        exact (min_eq_right (by omega : (S 0).card + (t + 1) ≤ Fintype.card ι)).symm

/-- Finite-step exhaustion of any GP Expected Improvement trajectory: starting from nonempty
`S 0`, every candidate in `Finset.univ` is evaluated within at most `Fintype.card ι - (S 0).card`
BO iterations. -/
theorem boTrajectory_reaches_univ {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    (S : ℕ → Finset ι) (hS0 : (S 0).Nonempty)
    (hstep : ∀ t, (S t = Finset.univ ∧ S (t + 1) = S t) ∨
      ∃ (hSt : (S t).Nonempty), S t ≠ Finset.univ ∧
        ∃ iNext, IsMaxOn (boNextAcquisition σ ℓ cand g (S t) hSt) Set.univ iNext ∧
          S (t + 1) = insert iNext (S t)) :
    S (Fintype.card ι - (S 0).card) = Finset.univ := by
  have hcard := (boTrajectory_props hσ hℓ hcand g S hS0 hstep (Fintype.card ι - (S 0).card)).2
  rw [Nat.add_sub_of_le (Finset.card_le_univ (S 0)), min_self] at hcard
  exact Finset.eq_univ_of_card _ hcard

/-- Global optimality guarantee for closed-loop Expected Improvement BO: at step
`N := Fintype.card ι - (S 0).card`, the observed incumbent in `S N` attains the global minimum
of `g ∘ cand` over the entire finite candidate set. -/
theorem boTrajectory_global_min {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
    {cand : ι → V} (hcand : Function.Injective cand) (g : V → ℝ)
    (S : ℕ → Finset ι) (hS0 : (S 0).Nonempty)
    (hstep : ∀ t, (S t = Finset.univ ∧ S (t + 1) = S t) ∨
      ∃ (hSt : (S t).Nonempty), S t ≠ Finset.univ ∧
        ∃ iNext, IsMaxOn (boNextAcquisition σ ℓ cand g (S t) hSt) Set.univ iNext ∧
          S (t + 1) = insert iNext (S t)) :
    ∃ iBar ∈ S (Fintype.card ι - (S 0).card),
      IsMinOn (fun i ↦ g (cand i)) Set.univ iBar := by
  have huniv := boTrajectory_reaches_univ hσ hℓ hcand g S hS0 hstep
  have hne := (boTrajectory_props hσ hℓ hcand g S hS0 hstep (Fintype.card ι - (S 0).card)).1
  obtain ⟨iBar, hiBar, hmin⟩ := Finset.exists_min_image _ (fun i ↦ g (cand i)) hne
  exact ⟨iBar, hiBar, fun i _ ↦ hmin i (huniv ▸ Finset.mem_univ i)⟩

/-- Early stopping optimality: if a nonnegative objective `g` attains `0` at an evaluated candidate
`i ∈ S`, then any incumbent minimizer `iBar` over `S` is already a global minimizer over the
entire candidate grid. -/
theorem boEarlyStop_isMinOn_of_zero {ι V : Type*} (cand : ι → V) (g : V → ℝ)
    (hnn : ∀ i, 0 ≤ g (cand i)) (S : Finset ι) {i iBar : ι} (hi : i ∈ S)
    (hminS : IsMinOn (fun j ↦ g (cand j)) S iBar) (hzero : g (cand i) = 0) :
    IsMinOn (fun j ↦ g (cand j)) Set.univ iBar := by
  have hiBar0 : g (cand iBar) = 0 := le_antisymm ((hminS hi).trans_eq hzero) (hnn iBar)
  exact isMinOn_sindyDelayError_of_exact (fun j ↦ g (cand j)) hnn hiBar0

end ClosedLoopBO

/-! ### 3. Superfluous-Delay Embedding and Ordered-Pair Symmetry -/

section MultivariateDelays

/-- Column index map lifting `(k' + 1) * n` augmented columns to `(k + 1) * n` augmented
columns along an injection `e : Fin k' ↪ Fin k`. -/
def embedColMap {n k' k : ℕ} (e : Fin k' ↪ Fin k)
    (c' : Fin ((k' + 1) * n)) : Fin ((k + 1) * n) :=
  let p := finProdFinEquiv.symm c'
  finProdFinEquiv (Fin.cases 0 (fun r ↦ (e r).succ) p.1, p.2)

/-- Injectivity of `embedColMap e`. -/
theorem embedColMap_injective {n k' k : ℕ} (e : Fin k' ↪ Fin k) :
    Function.Injective (embedColMap (n := n) e) := by
  intro a b hab
  have hp := Prod.ext_iff.mp (finProdFinEquiv.injective hab)
  have hp1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 := by
    cases h1 : (finProdFinEquiv.symm a).1 using Fin.cases with
    | zero =>
      cases h2 : (finProdFinEquiv.symm b).1 using Fin.cases with
      | zero => rfl
      | succ r2 =>
        have hzero := hp.1; rw [h1, h2] at hzero
        exact absurd hzero (Fin.succ_ne_zero _).symm
    | succ r1 =>
      cases h2 : (finProdFinEquiv.symm b).1 using Fin.cases with
      | zero =>
        have hzero := hp.1; rw [h1, h2] at hzero
        exact absurd hzero (Fin.succ_ne_zero _)
      | succ r2 =>
        have hsuc := hp.1; rw [h1, h2] at hsuc
        simp only [Fin.cases_succ] at hsuc
        exact congrArg Fin.succ (e.injective (Fin.succ_inj.mp hsuc))
  exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp.2)

private lemma embedColMap_apply_zero {n k' k : ℕ} (e : Fin k' ↪ Fin k) (j : Fin n) :
    embedColMap (n := n) e (finProdFinEquiv (0, j)) = finProdFinEquiv (0, j) := by
  simp [embedColMap]

private lemma embedColMap_apply_succ {n k' k : ℕ} (e : Fin k' ↪ Fin k)
    (r : Fin k') (j : Fin n) :
    embedColMap (n := n) e (finProdFinEquiv (r.succ, j)) =
      finProdFinEquiv ((e r).succ, j) := by
  simp [embedColMap]

/-- Lift of a `k'`-delay monomial exponent `α' : PolyExponent ((k' + 1) * n) d` into the larger
`k`-delay polynomial exponent space `PolyExponent ((k + 1) * n) d` along an embedding
`e : Fin k' ↪ Fin k`, padding unused delay slots with `0`. -/
noncomputable def embedPolyExponent {n k' k d : ℕ} (e : Fin k' ↪ Fin k)
    (α' : PolyExponent ((k' + 1) * n) d) : PolyExponent ((k + 1) * n) d := by
  classical
  refine ⟨fun c ↦ if h : ∃ c', embedColMap e c' = c then α'.1 (Classical.choose h) else 0, ?_⟩
  have hinj : Function.Injective (embedColMap (n := n) e) := embedColMap_injective e
  let img := Finset.univ.image (embedColMap (n := n) e)
  have hsplit : (∑ c : Fin ((k + 1) * n),
      if h : ∃ c', embedColMap (n := n) e c' = c then α'.1 (Classical.choose h) else 0) =
      ∑ c ∈ img, if h : ∃ c', embedColMap (n := n) e c' = c then α'.1 (Classical.choose h) else 0 :=
    (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
      have hno : ¬ ∃ c', embedColMap (n := n) e c' = c := fun ⟨c', hc'⟩ ↦
        hc (Finset.mem_image.mpr ⟨c', Finset.mem_univ _, hc'⟩)
      simp [hno]).symm
  have hsum : (∑ c : Fin ((k + 1) * n),
      if h : ∃ c', embedColMap (n := n) e c' = c then α'.1 (Classical.choose h) else 0) =
      ∑ c' : Fin ((k' + 1) * n), α'.1 c' := by
    rw [hsplit, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hex : ∃ c₀, embedColMap (n := n) e c₀ = embedColMap (n := n) e c' := ⟨c', rfl⟩
    rw [dite_eq_left hex, hinj (Classical.choose_spec hex)]
  exact hsum.le.trans α'.2

private lemma embedPolyExponent_apply_embed {n k' k d : ℕ} (e : Fin k' ↪ Fin k)
    (α' : PolyExponent ((k' + 1) * n) d) (c' : Fin ((k' + 1) * n)) :
    (embedPolyExponent e α').1 (embedColMap e c') = α'.1 c' := by
  classical
  have hex : ∃ c₀, embedColMap (n := n) e c₀ = embedColMap (n := n) e c' := ⟨c', rfl⟩
  dsimp only [embedPolyExponent]
  rw [dite_eq_left hex, embedColMap_injective e (Classical.choose_spec hex)]

private lemma embedPolyExponent_apply_not_mem {n k' k d : ℕ} (e : Fin k' ↪ Fin k)
    (α' : PolyExponent ((k' + 1) * n) d) {c : Fin ((k + 1) * n)}
    (hc : c ∉ Finset.univ.image (embedColMap (n := n) e)) :
    (embedPolyExponent e α').1 c = 0 := by
  classical
  have hno : ¬ ∃ c', embedColMap (n := n) e c' = c := fun ⟨c', hc'⟩ ↦
    hc (Finset.mem_image.mpr ⟨c', Finset.mem_univ c', hc'⟩)
  dsimp only [embedPolyExponent]
  exact dite_eq_right hno

/-- Injectivity of `embedPolyExponent e`. -/
theorem embedPolyExponent_injective {n k' k d : ℕ} (e : Fin k' ↪ Fin k) :
    Function.Injective (embedPolyExponent (n := n) (d := d) e) := by
  intro α₁ α₂ h
  refine Subtype.ext (funext fun c' ↦ ?_)
  simpa only [embedPolyExponent_apply_embed] using
    congrArg (fun β : PolyExponent ((k + 1) * n) d ↦ β.1 (embedColMap e c')) h

private lemma multiDelayAugmentedMatrix_embed_entry {m n k' k : ℕ} (x : ℝ → Fin n → ℝ)
    (t : Fin m → ℝ) {τ' : Fin k' → ℝ} {τ : Fin k → ℝ} (e : Fin k' ↪ Fin k)
    (hτ : ∀ r, τ (e r) = τ' r) (i : Fin m) (c' : Fin ((k' + 1) * n)) :
    multiDelayAugmentedMatrix x t τ i (embedColMap e c') =
      multiDelayAugmentedMatrix x t τ' i c' := by
  rw [← finProdFinEquiv.apply_symm_apply c']
  obtain ⟨r, j⟩ := finProdFinEquiv.symm c'
  cases r using Fin.cases with
  | zero => rw [embedColMap_apply_zero, multiDelayAugmentedMatrix_apply_zero,
      multiDelayAugmentedMatrix_apply_zero]
  | succ s => rw [embedColMap_apply_succ, multiDelayAugmentedMatrix_apply_succ,
      multiDelayAugmentedMatrix_apply_succ, delaySnapshotMatrix_apply, delaySnapshotMatrix_apply,
      hτ s]

/-- Evaluating the `k`-delay polynomial library at `embedPolyExponent e α'` coincides with
evaluating the `k'`-delay polynomial library at `α'` whenever `∀ r, τ (e r) = τ' r`. -/
theorem polyLibraryMatrix_multiDelay_embed {m n k' k d : ℕ} (x : ℝ → Fin n → ℝ)
    (t : Fin m → ℝ) {τ' : Fin k' → ℝ} {τ : Fin k → ℝ} (e : Fin k' ↪ Fin k)
    (hτ : ∀ r, τ (e r) = τ' r) (i : Fin m) (α' : PolyExponent ((k' + 1) * n) d) :
    polyLibraryMatrix d (multiDelayAugmentedMatrix x t τ) i (embedPolyExponent e α') =
      polyLibraryMatrix d (multiDelayAugmentedMatrix x t τ') i α' := by
  classical
  simp only [polyLibraryMatrix_apply, monomialEval_def]
  let S : Finset (Fin ((k + 1) * n)) := Finset.univ.image (embedColMap e)
  have hcompl : ∏ c ∈ Sᶜ, (multiDelayAugmentedMatrix x t τ i c) ^
      ((embedPolyExponent e α').1 c) = 1 := Finset.prod_eq_one fun c hc ↦ by
    rw [embedPolyExponent_apply_not_mem e α' (Finset.mem_compl.mp hc), pow_zero]
  rw [← Finset.prod_mul_prod_compl S, hcompl, mul_one,
    Finset.prod_image (fun a _ b _ h ↦ embedColMap_injective e h)]
  exact Finset.prod_congr rfl fun c' _ ↦ by
    rw [embedPolyExponent_apply_embed, multiDelayAugmentedMatrix_embed_entry x t e hτ i c']

/-- If a trajectory admits an exact degree-`d` polynomial SINDy representation using `k'`
delays `τ'`, and `τ` extends `τ'` into a larger `k`-delay candidate vector along
`e : Fin k' ↪ Fin k`, then the lifted coefficient matrix `Ξ` achieves exact zero reconstruction
residual in the `k`-delay library with identical columnwise $\ell_1$ norms. -/
theorem multiDelay_embed_exact {m n k' k d : ℕ} {x : ℝ → Fin n → ℝ} {t : Fin m → ℝ}
    {X' : Matrix (Fin m) (Fin n) ℝ} {τ' : Fin k' → ℝ} {τ : Fin k → ℝ} (e : Fin k' ↪ Fin k)
    (hτ : ∀ r, τ (e r) = τ' r) {Ξ' : Matrix (PolyExponent ((k' + 1) * n) d) (Fin n) ℝ}
    (hexact : X' = polyLibraryMatrix d (multiDelayAugmentedMatrix x t τ') * Ξ') :
    ∃ Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ,
      X' = polyLibraryMatrix d (multiDelayAugmentedMatrix x t τ) * Ξ ∧
      ∀ c : Fin n, ∑ α, |Ξ α c| = ∑ α', |Ξ' α' c| := by
  classical
  let img := Finset.univ.image (embedPolyExponent (n := n) (d := d) e)
  let Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ := Matrix.of fun α c ↦
    if h : ∃ α', embedPolyExponent e α' = α then Ξ' (Classical.choose h) c else 0
  have hinj : Function.Injective (embedPolyExponent (n := n) (d := d) e) :=
    embedPolyExponent_injective e
  have hΞ_embed : ∀ α' c, Ξ (embedPolyExponent e α') c = Ξ' α' c := fun α' c ↦ by
    have hex : ∃ α₀, embedPolyExponent (n := n) (d := d) e α₀ = embedPolyExponent e α' := ⟨α', rfl⟩
    simp only [Ξ, Matrix.of_apply, dite_eq_left hex, hinj (Classical.choose_spec hex)]
  have hΞ_out : ∀ α c, α ∉ img → Ξ α c = 0 := fun α c hα ↦ by
    have hno : ¬ ∃ α', embedPolyExponent (n := n) (d := d) e α' = α := by
      rintro ⟨α', hα'⟩
      exact hα (Finset.mem_image.mpr ⟨α', Finset.mem_univ _, hα'⟩)
    simp only [Ξ, Matrix.of_apply, dite_eq_right hno]
  refine ⟨Ξ, ?_, fun c ↦ ?_⟩
  · ext i c
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ img)
      (fun α _ hα ↦ by rw [hΞ_out α c hα, mul_zero]),
      Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    have hsum_eq : ∑ α' : PolyExponent ((k' + 1) * n) d,
        polyLibraryMatrix d (multiDelayAugmentedMatrix x t τ) i (embedPolyExponent e α') *
          Ξ (embedPolyExponent e α') c =
        ∑ α' : PolyExponent ((k' + 1) * n) d,
          polyLibraryMatrix d (multiDelayAugmentedMatrix x t τ') i α' * Ξ' α' c :=
      Finset.sum_congr rfl fun α' _ ↦ by
        rw [polyLibraryMatrix_multiDelay_embed x t e hτ i α', hΞ_embed α' c]
    rw [hsum_eq, ← Matrix.mul_apply, ← hexact]
  · rw [← Finset.sum_subset (Finset.subset_univ img) (fun α _ hα ↦ by rw [hΞ_out α c hα, abs_zero]),
      Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun α' _ ↦ by rw [hΞ_embed α' c]

/-- Column index involution swapping the two delay columns `(1, 0)` and `(2, 0)` in a
scalar two-delay augmented snapshot matrix. -/
def swapDelayIdxEquiv : Fin ((2 + 1) * 1) ≃ Fin ((2 + 1) * 1) :=
  Equiv.swap (finProdFinEquiv (1, 0)) (finProdFinEquiv (2, 0))

/-- Polynomial-library column permutation induced by swapping the two delays $\tau_1 \leftrightarrow
\tau_2$ in a scalar two-delay SINDy library (`n = 1, k = 2`). -/
def swapTwoDelayColEquiv (d : ℕ) :
    PolyExponent ((2 + 1) * 1) d ≃ PolyExponent ((2 + 1) * 1) d where
  toFun α := ⟨fun c ↦ α.1 (swapDelayIdxEquiv c), by
    simpa only [Equiv.sum_comp swapDelayIdxEquiv] using α.2⟩
  invFun α := ⟨fun c ↦ α.1 (swapDelayIdxEquiv c), by
    simpa only [Equiv.sum_comp swapDelayIdxEquiv] using α.2⟩
  left_inv α := Subtype.ext (funext fun _ ↦ by simp [swapDelayIdxEquiv])
  right_inv α := Subtype.ext (funext fun _ ↦ by simp [swapDelayIdxEquiv])

@[simp, grind =]
lemma swapTwoDelayColEquiv_apply (d : ℕ) (α : PolyExponent ((2 + 1) * 1) d)
    (c : Fin ((2 + 1) * 1)) :
    (swapTwoDelayColEquiv d α).1 c = α.1 (swapDelayIdxEquiv c) := rfl

@[simp, grind =]
lemma swapTwoDelayColEquiv_symm (d : ℕ) :
    (swapTwoDelayColEquiv d).symm = swapTwoDelayColEquiv d :=
  Equiv.ext fun _ ↦ rfl

private lemma multiDelayAugmentedMatrix_swap_entry (x : ℝ → Fin 1 → ℝ) {m : ℕ}
    (t : Fin m → ℝ) (τ₁ τ₂ : ℝ) (i : Fin m) (c : Fin ((2 + 1) * 1)) :
    multiDelayAugmentedMatrix x t ![τ₂, τ₁] i (swapDelayIdxEquiv c) =
      multiDelayAugmentedMatrix x t ![τ₁, τ₂] i c := by
  rw [← finProdFinEquiv.apply_symm_apply c]
  obtain ⟨r, j⟩ := finProdFinEquiv.symm c
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have h0 : swapDelayIdxEquiv (finProdFinEquiv (0, 0)) = finProdFinEquiv (0, 0) := by decide
  have h1 : swapDelayIdxEquiv (finProdFinEquiv (1, 0)) = finProdFinEquiv (2, 0) := by decide
  have h2 : swapDelayIdxEquiv (finProdFinEquiv (2, 0)) = finProdFinEquiv (1, 0) := by decide
  cases r using Fin.cases with
  | zero =>
    rw [h0, multiDelayAugmentedMatrix_apply_zero, multiDelayAugmentedMatrix_apply_zero]
  | succ s =>
    cases s using Fin.cases with
    | zero =>
      change multiDelayAugmentedMatrix x t ![τ₂, τ₁] i
          (swapDelayIdxEquiv (finProdFinEquiv (1, 0))) =
        multiDelayAugmentedMatrix x t ![τ₁, τ₂] i (finProdFinEquiv ((0 : Fin 2).succ, 0))
      rw [h1]
      change multiDelayAugmentedMatrix x t ![τ₂, τ₁] i (finProdFinEquiv ((1 : Fin 2).succ, 0)) =
        multiDelayAugmentedMatrix x t ![τ₁, τ₂] i (finProdFinEquiv ((0 : Fin 2).succ, 0))
      rw [multiDelayAugmentedMatrix_apply_succ, multiDelayAugmentedMatrix_apply_succ]; simp
    | succ s' =>
      obtain rfl : s' = 0 := Subsingleton.elim s' 0
      change multiDelayAugmentedMatrix x t ![τ₂, τ₁] i
          (swapDelayIdxEquiv (finProdFinEquiv (2, 0))) =
        multiDelayAugmentedMatrix x t ![τ₁, τ₂] i (finProdFinEquiv ((1 : Fin 2).succ, 0))
      rw [h2]
      change multiDelayAugmentedMatrix x t ![τ₂, τ₁] i (finProdFinEquiv ((0 : Fin 2).succ, 0)) =
        multiDelayAugmentedMatrix x t ![τ₁, τ₂] i (finProdFinEquiv ((1 : Fin 2).succ, 0))
      rw [multiDelayAugmentedMatrix_apply_succ, multiDelayAugmentedMatrix_apply_succ]; simp

/-- Swapping `(τ₁, τ₂) ↔ (τ₂, τ₁)` permutes the columns of `polyLibraryMatrix d` via
`swapTwoDelayColEquiv d`. -/
theorem polyLibraryMatrix_multiDelay_swap {m : ℕ} (d : ℕ) (x : ℝ → Fin 1 → ℝ)
    (t : Fin m → ℝ) (τ₁ τ₂ : ℝ) (i : Fin m) (α : PolyExponent ((2 + 1) * 1) d) :
    polyLibraryMatrix d (multiDelayAugmentedMatrix x t ![τ₂, τ₁]) i (swapTwoDelayColEquiv d α) =
      polyLibraryMatrix d (multiDelayAugmentedMatrix x t ![τ₁, τ₂]) i α := by
  simp only [polyLibraryMatrix_apply, monomialEval_def, swapTwoDelayColEquiv_apply]
  rw [← Equiv.prod_comp swapDelayIdxEquiv]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hinv : swapDelayIdxEquiv (swapDelayIdxEquiv j) = j := by simp [swapDelayIdxEquiv]
  rw [hinv, multiDelayAugmentedMatrix_swap_entry]

/-- Exact invariance of the scalar two-delay SINDy objective under swapping `(τ₁, τ₂) ↔ (τ₂, τ₁)`
and permuting coefficients via `swapTwoDelayColEquiv d`. -/
theorem sindyObjective_multiDelay_swap {m : ℕ} (d : ℕ) (x : ℝ → Fin 1 → ℝ)
    (t : Fin m → ℝ) (τ₁ τ₂ lam : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (PolyExponent ((2 + 1) * 1) d)) :
    sindyObjective (polyLibraryMatrix d (multiDelayAugmentedMatrix x t ![τ₂, τ₁])) b lam
        (WithLp.toLp 2 (fun α ↦ ξ (swapTwoDelayColEquiv d α))) =
      sindyObjective (polyLibraryMatrix d (multiDelayAugmentedMatrix x t ![τ₁, τ₂])) b lam ξ := by
  rw [sindyObjective_def, sindyObjective_def]
  have hmul :
      polyLibraryMatrix d (multiDelayAugmentedMatrix x t ![τ₂, τ₁]) *ᵥ
          (WithLp.toLp 2 (fun α ↦ ξ (swapTwoDelayColEquiv d α))).ofLp =
        polyLibraryMatrix d (multiDelayAugmentedMatrix x t ![τ₁, τ₂]) *ᵥ ξ.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (swapTwoDelayColEquiv d)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hinv : swapTwoDelayColEquiv d (swapTwoDelayColEquiv d α) = α := by
      simpa only [swapTwoDelayColEquiv_symm] using (swapTwoDelayColEquiv d).symm_apply_apply α
    rw [polyLibraryMatrix_multiDelay_swap, hinv]
  have hl1 : Optimization.weightedL1 lam (WithLp.toLp 2 (fun α ↦ ξ (swapTwoDelayColEquiv d α))) =
      Optimization.weightedL1 lam ξ := by
    rw [Optimization.weightedL1_def, Optimization.weightedL1_def]
    congr 1
    exact Equiv.sum_comp (swapTwoDelayColEquiv d) (fun α ↦ |ξ α|)
  rw [hmul, hl1]

/-- For any swap-symmetric function `F u v = F v u` on a grid `g : Fin r → ℝ`, every distinct
grid pair `p.1 ≠ p.2` matches an ordered pair `q.2 < q.1` with equal objective value. -/
theorem exists_ordered_eq_of_swap_symm {r : ℕ} {g : Fin r → ℝ} {F : ℝ → ℝ → ℝ}
    (hsymm : ∀ u v, F u v = F v u) {p : Fin r × Fin r} (hne : p.1 ≠ p.2) :
    ∃ q : {q : Fin r × Fin r // q.2 < q.1}, F (g q.1.1) (g q.1.2) = F (g p.1) (g p.2) := by
  rcases lt_trichotomy p.2.1 p.1.1 with hlt | heq | hgt
  · exact ⟨⟨p, hlt⟩, rfl⟩
  · exact absurd (Fin.ext heq.symm) hne
  · exact ⟨⟨(p.2, p.1), hgt⟩, hsymm (g p.2) (g p.1)⟩

/-- Minimizing a swap-symmetric objective over all distinct grid pairs
`{p : Fin r × Fin r // p.1 ≠ p.2}` achieves its global minimum if and only if minimizing over
strictly ordered pairs `{q : Fin r × Fin r // q.2 < q.1}` attains the same minimum value. -/
theorem isMinOn_ordered_iff_distinct {r : ℕ} {g : Fin r → ℝ} {F : ℝ → ℝ → ℝ}
    (hsymm : ∀ u v, F u v = F v u) {q₀ : {q : Fin r × Fin r // q.2 < q.1}} :
    IsMinOn (fun q : {q : Fin r × Fin r // q.2 < q.1} ↦ F (g q.1.1) (g q.1.2))
        Set.univ q₀ ↔
      IsMinOn (fun p : {p : Fin r × Fin r // p.1 ≠ p.2} ↦ F (g p.1.1) (g p.1.2))
        Set.univ ⟨q₀.1, ne_of_gt q₀.2⟩ := by
  constructor
  · intro hmin p _
    obtain ⟨q, hq⟩ := exists_ordered_eq_of_swap_symm (g := g) hsymm p.2
    exact (hmin (Set.mem_univ q)).trans_eq hq
  · intro hmin q _
    exact hmin (Set.mem_univ ⟨q.1, ne_of_gt q.2⟩)

end MultivariateDelays

/-! ### 4. Footnote 3: Exclusion of Trivial Delay `τ = 0` and Small-Delay Degeneracy -/

section ZeroAndSmallDelays

/-- At `τ = 0`, the single-delay augmented matrix `multiDelayAugmentedMatrix x t (fun _ ↦ 0)`
duplicates block `0` into block `1` identically. -/
theorem multiDelayAugmentedMatrix_zero_block {m n : ℕ} (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ)
    (i : Fin m) (j : Fin n) :
    multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0) i (finProdFinEquiv (1, j)) =
      multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0) i (finProdFinEquiv (0, j)) := by
  change multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0) i
      (finProdFinEquiv ((0 : Fin 1).succ, j)) =
    multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0) i (finProdFinEquiv (0, j))
  rw [multiDelayAugmentedMatrix_apply_succ, delaySnapshotMatrix_zero,
    multiDelayAugmentedMatrix_apply_zero]

/-- Column-rank degeneracy at `τ = 0`: for `n ≥ 1` and `d ≥ 1`, the augmented polynomial library
at `τ = 0` has identical linear columns for `x_0(t)` and `x_0(t - 0)`, so `Θ.mulVec` is never
injective. -/
theorem zeroDelay_polyLibrary_not_injective {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) :
    let Θ := polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0))
    ¬ Function.Injective Θ.mulVec := by
  classical
  intro Θ hinj
  let j0 : Fin n := ⟨0, hn⟩
  let c0 : Fin ((1 + 1) * n) := finProdFinEquiv (0, j0)
  let c1 : Fin ((1 + 1) * n) := finProdFinEquiv (Fin.succ 0, j0)
  have hc01 : c0 ≠ c1 := fun h ↦ by
    have hp := congrArg (fun c ↦ (finProdFinEquiv.symm c).1) h
    simp [c0, c1] at hp
  let α0 : PolyExponent ((1 + 1) * n) d := ⟨Pi.single c0 1, by simp [hd]⟩
  let α1 : PolyExponent ((1 + 1) * n) d := ⟨Pi.single c1 1, by simp [hd]⟩
  have hα : α0 ≠ α1 := fun h ↦ by
    have hpt := congrArg (fun α : PolyExponent ((1 + 1) * n) d ↦ α.1 c1) h
    simp [α0, α1, Pi.single_eq_of_ne hc01.symm] at hpt
  let v0 : PolyExponent ((1 + 1) * n) d → ℝ := Pi.single α0 1
  let v1 : PolyExponent ((1 + 1) * n) d → ℝ := Pi.single α1 1
  have hmv : Θ *ᵥ v0 = Θ *ᵥ v1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, v0, v1, Pi.single_apply]
    rw [Finset.sum_eq_single α0 (fun α _ hne ↦ by simp [hne])
        (fun hmem ↦ absurd (Finset.mem_univ α0) hmem),
      Finset.sum_eq_single α1 (fun α _ hne ↦ by simp [hne])
        (fun hmem ↦ absurd (Finset.mem_univ α1) hmem)]
    simp only [↓reduceIte, mul_one, Θ, polyLibraryMatrix_apply, α0, α1, monomialEval_single,
      pow_one]
    exact (multiDelayAugmentedMatrix_zero_block x t i j0).symm
  have hv := hinj hmv
  have h0 := congrFun hv α0
  simp [v0, v1, Pi.single_eq_same, Pi.single_eq_of_ne hα] at h0

/-- Non-uniqueness of zero-delay SINDy regression: at `τ = 0` (for `n ≥ 1, d ≥ 1`), every exact
fit `Θ *ᵥ ξStar = b` admits a distinct exact global minimizer `ξ' ≠ ξStar` of
`sindyObjective Θ b 0`. -/
theorem sindyObjective_zero_delay_nonunique {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (x : ℝ → Fin n → ℝ) (t : Fin m → ℝ) {b : EuclideanSpace ℝ (Fin m)}
    {ξStar : EuclideanSpace ℝ (PolyExponent ((1 + 1) * n) d)}
    (hexact : WithLp.toLp 2
      (polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0)) *ᵥ ξStar.ofLp) = b) :
    let Θ := polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0))
    ∃ ξ' : EuclideanSpace ℝ (PolyExponent ((1 + 1) * n) d),
      ξ' ≠ ξStar ∧ WithLp.toLp 2 (Θ *ᵥ ξ'.ofLp) = b ∧
      IsMinOn (sindyObjective Θ b 0) Set.univ ξ' := by
  classical
  intro Θ
  have hnotinj : ¬ Function.Injective Θ.mulVec := zeroDelay_polyLibrary_not_injective hn hd x t
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨u, v, huv_eq, huv_ne⟩ := hnotinj
  let ξ' : EuclideanSpace ℝ (PolyExponent ((1 + 1) * n) d) :=
    WithLp.toLp 2 (ξStar.ofLp + (u - v))
  have hne : ξ' ≠ ξStar := fun h ↦ huv_ne (sub_eq_zero.mp (by
    simpa only [ξ', WithLp.ofLp_toLp, add_eq_left] using congrArg WithLp.ofLp h))
  have hfit : WithLp.toLp 2 (Θ *ᵥ ξ'.ofLp) = b := by
    have hmv : Θ *ᵥ ξ'.ofLp = Θ *ᵥ ξStar.ofLp := by
      simp only [ξ', Matrix.mulVec_add, Matrix.mulVec_sub, huv_eq, sub_self, add_zero]
    rw [hmv, hexact]
  exact ⟨ξ', hne, hfit, isMinOn_sindyObjective_zero_of_mulVec_eq hfit⟩

/-- Continuity limit of delayed snapshots: if each coordinate `s ↦ x s j` is continuous at every
sample time `t i`, then `delaySnapshotMatrix x t τ` converges to `snapshotMatrix x t` as
`τ → 0`. -/
theorem tendsto_delaySnapshotMatrix_zero {m n : ℕ} {x : ℝ → Fin n → ℝ} {t : Fin m → ℝ}
    (hcont : ∀ i j, ContinuousAt (fun s ↦ x s j) (t i)) :
    Tendsto (fun τ : ℝ ↦ delaySnapshotMatrix x t τ) (𝓝 (0 : ℝ))
      (𝓝 (snapshotMatrix x t)) := by
  rw [show (𝓝 (snapshotMatrix x t) : Filter (Matrix (Fin m) (Fin n) ℝ)) =
    𝓝 (Matrix.of (snapshotMatrix x t)) from rfl]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hsub : Tendsto (fun τ : ℝ ↦ t i - τ) (𝓝 (0 : ℝ)) (𝓝 (t i)) := by
    simpa only [sub_zero] using
      (continuousAt_const.fun_sub continuousAt_id :
        ContinuousAt (fun τ : ℝ ↦ t i - τ) 0).tendsto
  exact (hcont i j).tendsto.comp hsub

/-- Continuity limit of delayed polynomial libraries: as `τ → 0`, the delayed polynomial library
converges to the degenerate duplicated `τ = 0` library. -/
theorem tendsto_polyLibrary_multiDelay_zero {m n d : ℕ} {x : ℝ → Fin n → ℝ} {t : Fin m → ℝ}
    (hcont : ∀ i j, ContinuousAt (fun s ↦ x s j) (t i)) :
    Tendsto (fun τ : ℝ ↦
        polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ τ)))
      (𝓝 (0 : ℝ))
      (𝓝 (polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0)))) := by
  rw [show (𝓝 (polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0))) :
      Filter (Matrix (Fin m) (PolyExponent ((1 + 1) * n) d) ℝ)) =
    𝓝 (Matrix.of (polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0))))
    from rfl]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun α ↦ ?_
  simp only [polyLibraryMatrix_apply, monomialEval_def]
  have hfactor : ∀ c : Fin ((1 + 1) * n),
      Tendsto (fun τ : ℝ ↦
          (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ τ) i c) ^ (α.1 c))
        (𝓝 (0 : ℝ))
        (𝓝 ((multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0) i c) ^ (α.1 c))) := by
    intro c
    refine Tendsto.pow ?_ (α.1 c)
    rw [← finProdFinEquiv.apply_symm_apply c]
    obtain ⟨r, j⟩ := finProdFinEquiv.symm c
    cases r using Fin.cases with
    | zero =>
      simp only [multiDelayAugmentedMatrix_apply_zero, snapshotMatrix_apply]
      exact tendsto_const_nhds
    | succ s =>
      obtain rfl : s = 0 := Subsingleton.elim s 0
      simp only [multiDelayAugmentedMatrix_apply_succ, delaySnapshotMatrix_apply, sub_zero]
      have hsub : Tendsto (fun τ : ℝ ↦ t i - τ) (𝓝 (0 : ℝ)) (𝓝 (t i)) := by
        simpa only [sub_zero] using
          (continuousAt_const.fun_sub continuousAt_id :
            ContinuousAt (fun τ : ℝ ↦ t i - τ) 0).tendsto
      exact (hcont i j).tendsto.comp hsub
  classical
  have hprod : ∀ S : Finset (Fin ((1 + 1) * n)),
      Tendsto (fun τ : ℝ ↦
          ∏ c ∈ S, (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ τ) i c) ^ (α.1 c))
        (𝓝 (0 : ℝ))
        (𝓝 (∏ c ∈ S,
          (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ 0) i c) ^ (α.1 c))) := by
    intro S
    induction S using Finset.induction with
    | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
    | @insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hfactor a).mul ih
  exact hprod Finset.univ

/-- Small-delay finite-difference derivative collapse: for any trajectory `x` differentiable at
`t₀, ..., t_{m-1}` (without assuming any delay equation), the 2-term sparse vector putting `+1/τ`
on `x_c(t)` and `-1/τ` on `x_c(t - τ)` gives library predictions converging to
`derivSnapshotMatrix x t · c` as `τ → 0` (`τ ≠ 0`), while its $\ell_1$ norm diverges as
`2 / |τ|`. -/
theorem tendsto_finiteDiff_residual_zero {m n d : ℕ} (hd : 1 ≤ d)
    {x : ℝ → Fin n → ℝ} {v : Fin m → Fin n → ℝ} {t : Fin m → ℝ}
    (hderiv : ∀ i c, HasDerivAt (fun s ↦ x s c) (v i c) (t i)) (c : Fin n) :
    let c0 : Fin ((1 + 1) * n) := finProdFinEquiv (0, c)
    let c1 : Fin ((1 + 1) * n) := finProdFinEquiv (Fin.succ 0, c)
    let α0 : PolyExponent ((1 + 1) * n) d := ⟨Pi.single c0 1, by simp [hd]⟩
    let α1 : PolyExponent ((1 + 1) * n) d := ⟨Pi.single c1 1, by simp [hd]⟩
    let ξfd : ℝ → EuclideanSpace ℝ (PolyExponent ((1 + 1) * n) d) := fun τ ↦
      WithLp.toLp 2 (fun α ↦ if α = α0 then 1 / τ else if α = α1 then -(1 / τ) else 0)
    Tendsto (fun τ : ℝ ↦
        WithLp.toLp 2
          (polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ τ)) *ᵥ
            (ξfd τ).ofLp))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (WithLp.toLp 2 (fun i ↦ derivSnapshotMatrix x t i c))) := by
  classical
  intro c0 c1 α0 α1 ξfd
  have hc01 : c0 ≠ c1 := fun h ↦ by
    have hp := congrArg (fun k ↦ (finProdFinEquiv.symm k).1) h
    simp [c0, c1] at hp
  have hα : α0 ≠ α1 := fun h ↦ by
    have hpt := congrArg (fun α : PolyExponent ((1 + 1) * n) d ↦ α.1 c1) h
    simp [α0, α1, Pi.single_eq_of_ne hc01.symm] at hpt
  have hcoord : ∀ i : Fin m,
      Tendsto (fun τ : ℝ ↦
          (polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ τ)) *ᵥ
            (ξfd τ).ofLp) i)
        (𝓝[≠] (0 : ℝ)) (𝓝 (derivSnapshotMatrix x t i c)) := by
    intro i
    have hval : ∀ τ : ℝ,
        (polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ τ)) *ᵥ
          (ξfd τ).ofLp) i = (x (t i) c - x (t i - τ) c) / τ := fun τ ↦ by
      let Θ := polyLibraryMatrix d (multiDelayAugmentedMatrix x t (fun _ : Fin 1 ↦ τ))
      have hsplit : ∀ α : PolyExponent ((1 + 1) * n) d,
          Θ i α * (ξfd τ).ofLp α =
            (if α = α0 then Θ i α0 * (1 / τ) else 0) +
            (if α = α1 then Θ i α1 * -(1 / τ) else 0) := fun α ↦ by
        by_cases h1 : α = α0
        · subst h1; simp [ξfd, hα]
        · by_cases h2 : α = α1
          · subst h2; simp [ξfd, h1]
          · simp [ξfd, h1, h2]
      change ∑ α : PolyExponent ((1 + 1) * n) d, Θ i α * (ξfd τ).ofLp α =
        (x (t i) c - x (t i - τ) c) / τ
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
      have hm0 : Θ i α0 = x (t i) c := by
        simp only [Θ, polyLibraryMatrix_apply, α0, monomialEval_single, pow_one, c0]
        exact multiDelayAugmentedMatrix_apply_zero x t (fun _ : Fin 1 ↦ τ) i c
      have hm1 : Θ i α1 = x (t i - τ) c := by
        simp only [Θ, polyLibraryMatrix_apply, α1, monomialEval_single, pow_one, c1]
        exact multiDelayAugmentedMatrix_apply_succ x t (fun _ : Fin 1 ↦ τ) i 0 c
      rw [hm0, hm1]; ring
    simp_rw [hval]
    have hneg_base : Tendsto (fun τ : ℝ ↦ -τ) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using
        Tendsto.mono_left (continuous_neg.tendsto (0 : ℝ)) nhdsWithin_le_nhds
    have hneg_tend : Tendsto (fun τ : ℝ ↦ -τ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg_base
        (eventually_mem_nhdsWithin.mono fun _ hx ↦ neg_ne_zero.mpr hx)
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp (hderiv i c)).comp hneg_tend
    rw [show derivSnapshotMatrix x t i c = v i c from (hderiv i c).deriv]
    refine hsl.congr fun τ ↦ ?_
    simp only [Function.comp_def, smul_eq_mul, inv_neg, ← sub_eq_add_neg]; ring
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hcoord)

end ZeroAndSmallDelays

/-! ### 5. End-to-End Integration of Sections 2, 3, 4, 5, and 6 -/

section EndToEndIntegration

/-- General bridge from a global discrete-delay RFDE solution `x : ℝ → EuclideanSpace ℝ (Fin n)`
(`ODE.IsGlobalRetardedSol τ (discreteDelayField τvec g) φ x`) at positive sample times `0 < t i`
to the exact delayed polynomial SINDy factorization `X' = Θ(X, X_τ) Ξ`. -/
theorem discreteDelaySol_sindy_exact {m n k d : ℕ} {τ : ℝ}
    {τvec : Fin k → ℝ}
    {g : (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ODE.IsGlobalRetardedSol τ (discreteDelayField τvec g) φ x)
    {t : Fin m → ℝ} (ht : ∀ i : Fin m, 0 < t i)
    {Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ}
    (hrep : ∀ (i : Fin m) (c : Fin n),
      discreteDelayField τvec g (ODE.historySegment x (t i)) c =
        ∑ α : PolyExponent ((k + 1) * n) d,
          polyLibraryMatrix d
            (multiDelayAugmentedMatrix (fun s j ↦ x s j) t τvec) i α * Ξ α c) :
    derivSnapshotMatrix (fun s j ↦ x s j) t =
      polyLibraryMatrix d (multiDelayAugmentedMatrix (fun s j ↦ x s j) t τvec) * Ξ := by
  ext i c
  have hdx : HasDerivAt x (discreteDelayField τvec g (ODE.historySegment x (t i))) (t i) :=
    hx.hasDerivAt (ht i)
  have hcoord : HasDerivAt (fun s ↦ x s c)
      (discreteDelayField τvec g (ODE.historySegment x (t i)) c) (t i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
      (t i) hdx
  rw [derivSnapshotMatrix_apply, hcoord.deriv, Matrix.mul_apply, hrep i c]

/-- End-to-end delay logistic discovery: any global solution for `ρ` with `τ = 1` and `φ ≡ 0.1`
satisfies the exact degree-2 delayed SINDy factorization and minimizes the unregularized SINDy
objective at `τ = 1` on any strictly positive sample grid. -/
theorem logistic_globalSol_sec6_sindy_exact {m : ℕ} (ρ : ℝ)
    {x : ℝ → ℝ} (hx : ODE.IsGlobalRetardedSol 1 (delayLogisticRHS ρ 1) (fun _ ↦ 0.1) x)
    {t : Fin m → ℝ} (ht : ∀ i : Fin m, 0 < t i) :
    let Xaug := multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t (fun (_ : Fin 1) ↦ 1)
    let Θ := polyLibraryMatrix 2 Xaug
    let X' := derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t
    ∃ ξ : EuclideanSpace ℝ (PolyExponent ((1 + 1) * 1) 2),
      WithLp.toLp 2 (Θ *ᵥ ξ.ofLp) = WithLp.toLp 2 (fun i ↦ X' i 0) ∧
      IsMinOn (sindyObjective Θ (WithLp.toLp 2 (fun i ↦ X' i 0)) 0) Set.univ ξ := by
  have hderiv : ∀ i : Fin m, HasDerivAt x (ρ * x (t i) * (1 - x (t i - 1))) (t i) := fun i ↦ by
    simpa only [delayLogisticRHS_apply, ODE.historySegment_apply, add_zero, sub_eq_add_neg] using
      hx.hasDerivAt (ht i)
  exact logistic_sindy_exact hderiv

/-- End-to-end delayed SIR discovery: any global solution of `sirRHS 3 1 1` starting from
`φ ≡ (0.9, 0.1, 0)` satisfies $r(t) = 1 - s(t) - i(t)$ for all `t ≥ 0` and obeys the exact
10-column degree-2 reduced SINDy matrix equation on `(s, i)` at every positive sample grid. -/
theorem sir_globalSol_sec6_sindy_exact {m : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalRetardedSol 1 (sirRHS 3 1 1)
      (fun _ ↦ WithLp.toLp 2 ![0.9, 0.1, 0]) x)
    {t : Fin m → ℝ} (ht : ∀ k : Fin m, 0 < t k) :
    let s : ℝ → ℝ := fun u ↦ x u 0
    let i : ℝ → ℝ := fun u ↦ x u 1
    let Θ := polyLibraryMatrix 2 (sirFeatureMatrix s i t 1)
    (∀ u ≥ 0, x u 2 = 1 - s u - i u) ∧
      ∃ Ξ : Matrix (PolyExponent 3 2) (Fin 2) ℝ,
        derivSnapshotMatrix (fun u ↦ ![s u, i u]) t = Θ * Ξ := by
  intro s i Θ
  refine ⟨fun u hu ↦ (sir_sec6_total_population hx u hu).2, ?_⟩
  have hproj : ∀ (idx : Fin 3) (k : Fin m),
      HasDerivAt (fun u ↦ x u idx) (sirRHS 3 1 1 (ODE.historySegment x (t k)) idx) (t k) :=
    fun idx k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) idx).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
      (t k) (hx.hasDerivAt (ht k))
  have hs : ∀ k : Fin m, HasDerivAt s (-3 * s (t k) * i (t k)) (t k) := fun k ↦
    (hproj 0 k).congr_deriv (by
      simp only [sirRHS_zero, ODE.historySegment_apply, add_zero, s, i]; ring)
  have hi : ∀ k : Fin m, HasDerivAt i (3 * s (t k) * i (t k) - 1 * i (t k - 1)) (t k) :=
    fun k ↦ (hproj 1 k).congr_deriv (by
      simp only [sirRHS_one, ODE.historySegment_apply, add_zero, sub_eq_add_neg, s, i])
  exact sir_sindy_exact hs hi

/-- End-to-end Mackey–Glass discovery: the unique nonnegative global solution for
`β = 6, γ = 3, α = 10, τ = 1, φ ≡ 0.1` satisfies the exact 10-column physics-informed SINDy
factorization at `(τ, α) = (1, 10)` on any positive sample grid. -/
theorem mackeyGlass_globalSol_sec6_sindy_exact {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ k : Fin m, 0 < t k) :
    ∃ x : ℝ → ℝ,
      ODE.IsGlobalRetardedSol 1 (mackeyGlassRHS 6 3 1 10) (fun _ ↦ 0.1) x ∧
      (∀ u ≥ -1, 0 ≤ x u) ∧
      ∃ ξ : EuclideanSpace ℝ (PolyExponent 3 2),
        WithLp.toLp 2 (polyLibraryMatrix 2 (mackeyGlassFeatureMatrix x 10 t 1) *ᵥ ξ.ofLp) =
          WithLp.toLp 2 (fun k ↦ derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t k 0) := by
  obtain ⟨x, hx, hx_nn, _⟩ := existsUnique_nonneg_isGlobalRetardedSol_mackeyGlass_sec6
  have hderiv : ∀ k : Fin m,
      HasDerivAt x (6 * (x (t k - 1) / (1 + x (t k - 1) ^ 10)) - 3 * x (t k)) (t k) :=
    fun k ↦ (hx.hasDerivAt (ht k)).congr_deriv (by
      simp only [mackeyGlassRHS_apply, hillResponse_apply, ODE.historySegment_apply, add_zero,
        sub_eq_add_neg]; ring)
  obtain ⟨ξ, hξ⟩ := mackeyGlass_sindy_exact (m := m) (α := 10) (x := x) (t := t)
    (β := 6) (γ := 3) (τ := 1) hderiv
  exact ⟨x, hx, hx_nn, ξ, hξ⟩

/-- End-to-end multiple-delay discovery: the unique global solution for
`a = -1, b = -0.5, τ₁ = 1, τ₂ = 0.5, φ ≡ 1.2` satisfies the exact 20-column degree-3 delayed
SINDy factorization at `(τ₁, τ₂) = (1, 0.5)` on any positive sample grid. -/
theorem multiDelay_globalSol_sec6_sindy_exact {m : ℕ} {t : Fin m → ℝ}
    (ht : ∀ k : Fin m, 0 < t k) :
    ∃ x : ℝ → ℝ,
      ODE.IsGlobalRetardedSol 1 (multiDelayRHS (-1) (-0.5) 1 0.5) (fun _ ↦ 1.2) x ∧
      ∃ ξ : EuclideanSpace ℝ (PolyExponent ((2 + 1) * 1) 3),
        WithLp.toLp 2 (polyLibraryMatrix 3
            (multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t ![1, 0.5]) *ᵥ ξ.ofLp) =
          WithLp.toLp 2 (fun k ↦ derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t k 0) := by
  obtain ⟨x, hx, _⟩ := existsUnique_isGlobalRetardedSol_multiDelay_sec6
  have hderiv : ∀ k : Fin m,
      HasDerivAt x ((-1) * x (t k - 1) ^ 2 + (-0.5) * x (t k - 0.5) ^ 3) (t k) := fun k ↦ by
    simpa only [multiDelayRHS_apply, ODE.historySegment_apply, sub_eq_add_neg] using
      hx.hasDerivAt (ht k)
  obtain ⟨ξ, hξ⟩ := multiDelay_sindy_exact (m := m) (x := x) (t := t)
    (a := -1) (b := -0.5) (τ₁ := 1) (τ₂ := 0.5) hderiv
  exact ⟨x, hx, ξ, hξ⟩

private lemma sindyMatrixResidual_col0_zero {m : ℕ} {ι : Type*} [Fintype ι]
    {X' : Matrix (Fin m) (Fin 1) ℝ} {Θ : Matrix (Fin m) ι ℝ}
    {ξ : EuclideanSpace ℝ ι}
    (hξ : WithLp.toLp 2 (Θ *ᵥ ξ.ofLp) = WithLp.toLp 2 (fun i ↦ X' i 0)) :
    sindyMatrixResidual X' Θ (Matrix.of fun α _ ↦ ξ α) = 0 := by
  rw [sindyMatrixResidual_eq_zero_iff, sindyMatrixEq_iff_cols]
  intro c
  obtain rfl : c = 0 := Subsingleton.elim c 0
  ext i
  have hpt := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hξ
  simpa only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] using hpt.symm

/-- Concrete closed-loop discovery witness for the delay logistic equation (`ρ = 1.8`, `τ = 1`)
sampled on `t = ![1, 2, 3]` over `τCand = ![0.5, 1.0, 2.0]`: `τCand 1 = 1` attains zero SINDy
matrix residual and minimizes the candidate objective, while `boNextAcquisition` from `S₀ = {0}`
vanishes at `0`, is strictly positive at `1` and `2`, and selects an unvisited delay index. -/
theorem sec6_logistic_bo_discovery_witness :
    let τCand : Fin 3 → ℝ := ![0.5, 1.0, 2.0]
    let t : Fin 3 → ℝ := ![1, 2, 3]
    let S₀ : Finset (Fin 3) := {0}
    ∃ x : ℝ → ℝ,
      ODE.IsGlobalRetardedSol 1 (delayLogisticRHS 1.8 1) (fun _ ↦ 0.1) x ∧
      Function.Injective τCand ∧
      ∃ Ξ : Fin 3 → Matrix (PolyExponent ((1 + 1) * 1) 2) (Fin 1) ℝ,
        let X' := derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t
        let g : ℝ → ℝ := fun τ ↦
          if h : ∃ i, τCand i = τ then
            sindyMatrixResidual X'
              (polyLibraryMatrix 2
                (multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t (fun _ ↦ τ)))
              (Ξ (Classical.choose h))
          else 0
        sindyMatrixResidual X'
            (polyLibraryMatrix 2
              (multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t (fun _ ↦ τCand 1)))
            (Ξ 1) = 0 ∧
        IsMinOn (fun i ↦ g (τCand i)) Set.univ 1 ∧
        boNextAcquisition 1 1 τCand g S₀ (Finset.singleton_nonempty 0) 0 = 0 ∧
        0 < boNextAcquisition 1 1 τCand g S₀ (Finset.singleton_nonempty 0) 1 ∧
        0 < boNextAcquisition 1 1 τCand g S₀ (Finset.singleton_nonempty 0) 2 ∧
        ∀ iNext,
          IsMaxOn (boNextAcquisition 1 1 τCand g S₀ (Finset.singleton_nonempty 0))
            Set.univ iNext → iNext ∉ S₀ := by
  classical
  intro τCand t S₀
  obtain ⟨⟨x, hx, _, _⟩, _⟩ := delayLogistic_sec6_osc_wellposed
  have ht : ∀ i : Fin 3, 0 < t i := fun i ↦ by fin_cases i <;> norm_num [t]
  obtain ⟨ξ, hξ_eq, _⟩ := logistic_globalSol_sec6_sindy_exact 1.8 hx ht
  have hcand : Function.Injective τCand := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> (try exact rfl) <;> norm_num [τCand] at hab
  let Ξ1 : Matrix (PolyExponent ((1 + 1) * 1) 2) (Fin 1) ℝ := Matrix.of fun α _ ↦ ξ α
  let Ξ : Fin 3 → Matrix (PolyExponent ((1 + 1) * 1) 2) (Fin 1) ℝ := fun i ↦
    if i = 1 then Ξ1 else 0
  let X' := derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t
  let g : ℝ → ℝ := fun τ ↦
    if h : ∃ i, τCand i = τ then
      sindyMatrixResidual X'
        (polyLibraryMatrix 2
          (multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t (fun _ ↦ τ)))
        (Ξ (Classical.choose h))
    else 0
  have hres1 : sindyMatrixResidual X'
      (polyLibraryMatrix 2
        (multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ x s) t (fun _ ↦ τCand 1)))
      (Ξ 1) = 0 := by
    rw [show τCand 1 = 1 by norm_num [τCand], show Ξ 1 = Ξ1 by simp [Ξ]]
    exact sindyMatrixResidual_col0_zero hξ_eq
  have hg1 : g (τCand 1) = 0 := by
    have hex : ∃ i, τCand i = τCand 1 := ⟨1, rfl⟩
    dsimp only [g]; rw [dite_eq_left hex, hcand (Classical.choose_spec hex)]; exact hres1
  have hnn : ∀ i : Fin 3, 0 ≤ g (τCand i) := fun i ↦ by
    dsimp only [g]; split_ifs <;> [exact sindyMatrixResidual_nonneg _ _ _; exact le_rfl]
  have hS₀_ne : S₀ ≠ Finset.univ := fun h ↦ by
    have hmem : (1 : Fin 3) ∈ S₀ := h ▸ Finset.mem_univ 1; simp [S₀] at hmem
  refine ⟨x, hx, hcand, Ξ, hres1, isMinOn_sindyDelayError_of_exact (fun i ↦ g (τCand i)) hnn hg1,
    boNextAcquisition_mem_eq_zero one_ne_zero one_ne_zero hcand g _ (Finset.mem_singleton_self 0),
    boNextAcquisition_not_mem_pos one_ne_zero one_ne_zero hcand g _ (by simp [S₀]),
    boNextAcquisition_not_mem_pos one_ne_zero one_ne_zero hcand g _ (by simp [S₀]),
    fun iNext hmax ↦ not_mem_of_isMaxOn_boNextAcquisition one_ne_zero one_ne_zero hcand g _
      hS₀_ne hmax⟩

/-- Discrete-delay right-hand side reconstructed from a polynomial SINDy coefficient matrix
`Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ` acting on current and delayed states
`(x(t), x(t - τ_0), ..., x(t - τ_{k-1}))`. -/
def sindyReconstructedRHS {n k d : ℕ}
    (Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun c ↦
    ∑ α : PolyExponent ((k + 1) * n) d,
      monomialEval (fun p : Fin ((k + 1) * n) ↦
        let q := finProdFinEquiv.symm p; v q.1 q.2) α.1 * Ξ α c

/-- Definitional formula for `sindyReconstructedRHS`. -/
lemma sindyReconstructedRHS_def {n k d : ℕ}
    (Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :
    sindyReconstructedRHS Ξ v =
      WithLp.toLp 2 fun c ↦
        ∑ α : PolyExponent ((k + 1) * n) d,
          monomialEval (fun p : Fin ((k + 1) * n) ↦
            let q := finProdFinEquiv.symm p; v q.1 q.2) α.1 * Ξ α c := rfl

@[simp, grind =]
lemma sindyReconstructedRHS_apply {n k d : ℕ}
    (Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) (c : Fin n) :
    sindyReconstructedRHS Ξ v c =
      ∑ α : PolyExponent ((k + 1) * n) d,
        monomialEval (fun p : Fin ((k + 1) * n) ↦
          let q := finProdFinEquiv.symm p; v q.1 q.2) α.1 * Ξ α c := rfl

/-- Evaluating the discrete-delay vector field induced by `sindyReconstructedRHS Ξ` along
`ODE.historySegment x (t i)` matches row `i` of `polyLibraryMatrix d * Ξ`. -/
theorem discreteDelayField_sindyReconstructedRHS_eq {m n k d : ℕ} (τvec : Fin k → ℝ)
    (Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ) (i : Fin m) (c : Fin n) :
    discreteDelayField τvec (sindyReconstructedRHS Ξ) (ODE.historySegment x (t i)) c =
      (polyLibraryMatrix d (multiDelayAugmentedMatrix (fun s j ↦ x s j) t τvec) * Ξ) i c := by
  rw [discreteDelayField_historySegment, sindyReconstructedRHS_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1; rw [polyLibraryMatrix_apply]; congr 1; ext p
  rw [← finProdFinEquiv.apply_symm_apply p, multiDelayAugmentedMatrix_apply]
  obtain ⟨q1, q2⟩ := finProdFinEquiv.symm p
  cases q1 using Fin.cases <;> simp

/-- Any global solution of the SINDy-reconstructed discrete-delay RFDE `sindyReconstructedRHS Ξ`
automatically satisfies the exact SINDy factorization on every positive sample grid. -/
theorem discreteDelaySol_reconstructed_sindy_exact {m n k d : ℕ} {τ : ℝ} {τvec : Fin k → ℝ}
    {Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ} {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ODE.IsGlobalRetardedSol τ (discreteDelayField τvec (sindyReconstructedRHS Ξ)) φ x)
    {t : Fin m → ℝ} (ht : ∀ i : Fin m, 0 < t i) :
    derivSnapshotMatrix (fun s j ↦ x s j) t =
      polyLibraryMatrix d (multiDelayAugmentedMatrix (fun s j ↦ x s j) t τvec) * Ξ :=
  discreteDelaySol_sindy_exact hx ht fun i c ↦
    discreteDelayField_sindyReconstructedRHS_eq τvec Ξ x t i c

/-- Grönwall stability and prediction agreement for global solutions of a Lipschitz
SINDy-reconstructed discrete-delay RFDE: trajectories from perturbed histories stay within
`historySupNorm τ (φ₁ - φ₂) * exp (L * t)`. -/
theorem reconstructed_prediction_dist_le {n k d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {τvec : Fin k → ℝ} (hτvec : ∀ j, τvec j ∈ Icc 0 τ)
    {Ξ : Matrix (PolyExponent ((k + 1) * n) d) (Fin n) ℝ} {L : NNReal}
    (hg : LipschitzWith L (sindyReconstructedRHS Ξ))
    {φ₁ φ₂ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₁ : ODE.IsGlobalRetardedSol τ (discreteDelayField τvec (sindyReconstructedRHS Ξ)) φ₁ x₁)
    (hx₂ : ODE.IsGlobalRetardedSol τ (discreteDelayField τvec (sindyReconstructedRHS Ξ)) φ₂ x₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x₁ t - x₂ t‖ ≤ ODE.historySupNorm τ (φ₁ - φ₂) * Real.exp ((L : ℝ) * t) :=
  norm_sub_le_discreteDelay hτ hτvec hg hx₁ hx₂ ht

/-- Linear state monomial exponent `(1, 0)` in the degree-2 single-delay scalar library. -/
def logisticMonomialX : PolyExponent ((1 + 1) * 1) 2 :=
  ⟨Pi.single (finProdFinEquiv (0, 0)) 1, by simp⟩

/-- Bilinear state-delay monomial exponent `(1, 1)` in the degree-2 single-delay scalar library. -/
def logisticMonomialXXτ : PolyExponent ((1 + 1) * 1) 2 :=
  ⟨Pi.single (finProdFinEquiv (0, 0)) 1 + Pi.single (finProdFinEquiv (1, 0)) 1,
    by simp [Finset.sum_add_distrib]⟩

/-- Exact sparse SINDy coefficient matrix for the delay logistic equation
$x'(t) = \rho x(t) - \rho x(t) x(t - \tau)$ in the degree-2 single-delay library. -/
noncomputable def logisticSparseMatrix (ρ : ℝ) :
    Matrix (PolyExponent ((1 + 1) * 1) 2) (Fin 1) ℝ :=
  Matrix.of fun α _ ↦
    if α = logisticMonomialX then ρ else if α = logisticMonomialXXτ then -ρ else 0

/-- Definitional formula for `logisticSparseMatrix`. -/
lemma logisticSparseMatrix_def (ρ : ℝ) :
    logisticSparseMatrix ρ = Matrix.of fun α _ ↦
      if α = logisticMonomialX then ρ else if α = logisticMonomialXXτ then -ρ else 0 := rfl

private lemma discreteDelayField_logisticSparseMatrix_eq (ρ τ : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    discreteDelayField (fun _ : Fin 1 ↦ τ) (sindyReconstructedRHS (logisticSparseMatrix ρ))
        (ODE.historySegment (fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ z s) t) 0 =
      delayLogisticRHS ρ τ (ODE.historySegment z t) := by
  classical
  have hα : logisticMonomialX ≠ logisticMonomialXXτ := fun h ↦ by
    have hpt := congrArg (fun α : PolyExponent ((1 + 1) * 1) 2 ↦ α.1 (finProdFinEquiv (1, 0))) h
    simp [logisticMonomialX, logisticMonomialXXτ] at hpt
  rw [discreteDelayField_sindyReconstructedRHS_eq (τvec := fun _ : Fin 1 ↦ τ)
      (Ξ := logisticSparseMatrix ρ) (x := fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ z s)
      (t := fun _ : Fin 1 ↦ t) 0 0, Matrix.mul_apply]
  let Θ := polyLibraryMatrix 2
    (multiDelayAugmentedMatrix (fun s (_ : Fin 1) ↦ z s) (fun _ : Fin 1 ↦ t) (fun _ : Fin 1 ↦ τ))
  have hterm : ∀ α : PolyExponent ((1 + 1) * 1) 2,
      Θ 0 α * logisticSparseMatrix ρ α 0 =
        (if α = logisticMonomialX then Θ 0 logisticMonomialX * ρ else 0) +
        (if α = logisticMonomialXXτ then Θ 0 logisticMonomialXXτ * (-ρ) else 0) := fun α ↦ by
    dsimp only [logisticSparseMatrix, Matrix.of_apply]
    by_cases h1 : α = logisticMonomialX
    · subst h1; simp [hα]
    · by_cases h2 : α = logisticMonomialXXτ
      · subst h2; simp [h1]
      · simp [h1, h2]
  change ∑ α : PolyExponent ((1 + 1) * 1) 2, Θ 0 α * logisticSparseMatrix ρ α 0 =
    delayLogisticRHS ρ τ (ODE.historySegment z t)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  have hmX : Θ 0 logisticMonomialX = z t := by
    simp only [Θ, polyLibraryMatrix_apply, logisticMonomialX, monomialEval_single, pow_one]
    exact multiDelayAugmentedMatrix_apply_zero (fun s _ ↦ z s) (fun _ : Fin 1 ↦ t) _ 0 0
  have hmXXτ : Θ 0 logisticMonomialXXτ = z t * z (t - τ) := by
    simp only [Θ, polyLibraryMatrix_apply, logisticMonomialXXτ, monomialEval_add,
      monomialEval_single, pow_one]
    rw [multiDelayAugmentedMatrix_apply_zero (fun s _ ↦ z s) (fun _ : Fin 1 ↦ t) _ 0 0,
      show finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = finProdFinEquiv ((0 : Fin 1).succ, 0)
        from rfl,
      multiDelayAugmentedMatrix_apply_succ (fun s _ ↦ z s) (fun _ : Fin 1 ↦ t) _ 0 0 0]; rfl
  simp only [hmX, hmXXτ, delayLogisticRHS_apply, ODE.historySegment_apply, add_zero, sub_eq_add_neg]
  ring

/-- Future-state prediction theorem for the delay logistic equation: any global solution `xHat`
of the reconstructed discrete-delay RFDE `discreteDelayField ![τ]
(sindyReconstructedRHS (logisticSparseMatrix ρ))` agrees identically on `Ici (-τ)` with the
ground-truth delay logistic solution `x` sharing the same initial history `φ`. -/
theorem sec6_logistic_reconstructed_prediction_eqOn {ρ τ : ℝ} (hτ : 0 < τ)
    {φ x xHat : ℝ → ℝ}
    (hx : ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ x)
    (hxHat : ODE.IsGlobalRetardedSol τ
      (discreteDelayField (fun _ : Fin 1 ↦ τ) (sindyReconstructedRHS (logisticSparseMatrix ρ)))
      (fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ φ s)
      (fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ xHat s)) :
    EqOn xHat x (Ici (-τ)) := by
  have hxHat_log : ODE.IsGlobalRetardedSol τ (delayLogisticRHS ρ τ) φ xHat := by
    refine (ODE.isGlobalRetardedSol_iff _ _ _ _).mpr ⟨?_, ?_, fun t ht ↦ ?_⟩
    · exact fun s hs ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hxHat.eqOn hs)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).continuous.comp_continuousOn
        hxHat.continuousOn
    · have hcoord : HasDerivWithinAt xHat
          (discreteDelayField (fun _ : Fin 1 ↦ τ)
            (sindyReconstructedRHS (logisticSparseMatrix ρ))
            (ODE.historySegment (fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ xHat s) t) 0)
          (Ici 0) t :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt
          t (hxHat.hasDerivWithinAt t ht)
      rwa [discreteDelayField_logisticSparseMatrix_eq] at hcoord
  exact eqOn_of_isGlobalRetardedSol_delayLogistic hτ hxHat_log hx (eqOn_refl _ _)

/-- Concrete joint `(τ, α)` parameter discovery witness for the Mackey–Glass equation
(`β = 6, γ = 3, α = 10, τ = 1, φ ≡ 0.1`) over `τCand × αCand = {0.5, 1.0, 2.0} × {5, 10}`
embedded into `EuclideanSpace ℝ (Fin 2)` via `productCandEmbed`: `(1.0, 10)` achieves zero SINDy
matrix residual and minimizes the candidate objective, while `boNextAcquisition` from
`S₀ = {(0, 0)}` vanishes at `(0, 0)` and is strictly positive at unvisited pairs. -/
theorem sec6_mackeyGlass_joint_bo_witness :
    let τCand : Fin 3 → ℝ := ![0.5, 1.0, 2.0]
    let αCand : Fin 2 → ℕ := ![5, 10]
    let r : Fin 2 → ℕ := ![3, 2]
    let cand1D : ∀ j : Fin 2, Fin (r j) → ℝ := fun j ↦ match j with
      | ⟨0, _⟩ => τCand
      | ⟨1, _⟩ => fun i ↦ (αCand i : ℝ)
    let cand : Fin 3 × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun p ↦
      productCandEmbed cand1D (fun j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2)
    let t : Fin 3 → ℝ := ![1, 2, 3]
    let S₀ : Finset (Fin 3 × Fin 2) := {(0, 0)}
    ∃ x : ℝ → ℝ,
      ODE.IsGlobalRetardedSol 1 (mackeyGlassRHS 6 3 1 10) (fun _ ↦ 0.1) x ∧
      (∀ u ≥ -1, 0 ≤ x u) ∧
      Function.Injective cand ∧
      ∃ Ξ : Fin 3 × Fin 2 → Matrix (PolyExponent 3 2) (Fin 1) ℝ,
        let X' := derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t
        let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
          if h : ∃ p, cand p = v then
            sindyMatrixResidual X'
              (polyLibraryMatrix 2
                (mackeyGlassFeatureMatrix x (αCand (Classical.choose h).2) t
                  (τCand (Classical.choose h).1)))
              (Ξ (Classical.choose h))
          else 0
        sindyMatrixResidual X'
            (polyLibraryMatrix 2
              (mackeyGlassFeatureMatrix x (αCand 1) t (τCand 1)))
            (Ξ (1, 1)) = 0 ∧
        IsMinOn (fun p ↦ g (cand p)) Set.univ (1, 1) ∧
        boNextAcquisition 1 1 cand g S₀ (Finset.singleton_nonempty (0, 0)) (0, 0) = 0 ∧
        0 < boNextAcquisition 1 1 cand g S₀ (Finset.singleton_nonempty (0, 0)) (1, 1) ∧
        ∀ pNext,
          IsMaxOn (boNextAcquisition 1 1 cand g S₀ (Finset.singleton_nonempty (0, 0)))
            Set.univ pNext → pNext ∉ S₀ := by
  classical
  intro τCand αCand r cand1D cand t S₀
  have ht : ∀ k : Fin 3, 0 < t k := fun k ↦ by fin_cases k <;> norm_num [t]
  obtain ⟨x, hx, hx_nn, ξ, hξ_eq⟩ := mackeyGlass_globalSol_sec6_sindy_exact ht
  have hτ_inj : Function.Injective τCand := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> (try exact rfl) <;> norm_num [τCand] at hab
  have hα_inj : Function.Injective (fun i : Fin 2 ↦ (αCand i : ℝ)) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> (try exact rfl) <;> norm_num [αCand] at hab
  have hcand1D : ∀ j : Fin 2, Function.Injective (cand1D j) := fun j ↦ match j with
    | ⟨0, _⟩ => hτ_inj
    | ⟨1, _⟩ => hα_inj
  have hcand : Function.Injective cand := fun a b hab ↦
    have hidx := productCandEmbed_injective hcand1D hab
    Prod.ext (congrFun hidx 0) (congrFun hidx 1)
  let Ξ1 : Matrix (PolyExponent 3 2) (Fin 1) ℝ := Matrix.of fun α _ ↦ ξ α
  let Ξ : Fin 3 × Fin 2 → Matrix (PolyExponent 3 2) (Fin 1) ℝ := fun p ↦
    if p = (1, 1) then Ξ1 else 0
  let X' := derivSnapshotMatrix (fun s (_ : Fin 1) ↦ x s) t
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦
    if h : ∃ p, cand p = v then
      sindyMatrixResidual X'
        (polyLibraryMatrix 2
          (mackeyGlassFeatureMatrix x (αCand (Classical.choose h).2) t
            (τCand (Classical.choose h).1)))
        (Ξ (Classical.choose h))
    else 0
  have hres1 : sindyMatrixResidual X'
      (polyLibraryMatrix 2 (mackeyGlassFeatureMatrix x (αCand 1) t (τCand 1))) (Ξ (1, 1)) = 0 := by
    rw [show τCand 1 = 1 by norm_num [τCand], show αCand 1 = 10 by decide,
      show Ξ (1, 1) = Ξ1 by simp [Ξ]]
    exact sindyMatrixResidual_col0_zero hξ_eq
  have hg1 : g (cand (1, 1)) = 0 := by
    have hex : ∃ p, cand p = cand (1, 1) := ⟨(1, 1), rfl⟩
    dsimp only [g]; rw [dite_eq_left hex, hcand (Classical.choose_spec hex)]; exact hres1
  have hnn : ∀ p : Fin 3 × Fin 2, 0 ≤ g (cand p) := fun p ↦ by
    dsimp only [g]; split_ifs <;> [exact sindyMatrixResidual_nonneg _ _ _; exact le_rfl]
  have hS₀_ne : S₀ ≠ Finset.univ := fun h ↦ by
    have hmem : ((1 : Fin 3), (1 : Fin 2)) ∈ S₀ := h ▸ Finset.mem_univ (1, 1)
    simp [S₀] at hmem
  refine ⟨x, hx, hx_nn, hcand, Ξ, hres1,
    isMinOn_sindyDelayError_of_exact (fun p ↦ g (cand p)) hnn hg1,
    boNextAcquisition_mem_eq_zero one_ne_zero one_ne_zero hcand g _ (Finset.mem_singleton_self _),
    boNextAcquisition_not_mem_pos one_ne_zero one_ne_zero hcand g _ (by simp [S₀]),
    fun pNext hmax ↦ not_mem_of_isMaxOn_boNextAcquisition one_ne_zero one_ne_zero hcand g _
      hS₀_ne hmax⟩

end EndToEndIntegration

end Papers.arxiv_2407_19640
