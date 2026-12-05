module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yinjun Wang, Haixiang Lan, and Yinyu Ye, "A Tuning-Free Primal-Dual Splitting Algorithm for
Large-Scale Semidefinite Programming", arXiv:2402.00311, https://arxiv.org/abs/2402.00311.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_00311.DrsEquivalence

/-!
# Tuning-Free PDHG for Semidefinite Programming (Algorithm 5 and Theorem 2.3)

Formalization of the tuning-free adaptive primal–dual splitting algorithm (Algorithm 5) and its
convergence guarantee (Theorem 2.3) from Section 2.2 and Appendix A.3 of Wang, Lan, and Ye,
*A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming*
(`arXiv:2402.00311`):

1. **Hyperparameter constants and geometric damping weights**:
   `tuningFreeThetaMin = 10⁻⁵`, `tuningFreeThetaMax = 10⁵`, and `omegaSeq k = 2 ^ (-(k : ℝ) / 100)`
   with summability $\sum_{k=0}^\infty \omega_k < \infty$.
2. **Tuning-free adaptive update (`tuningFreeIter`, `tuningFreeSeq`, `tuningFreeAlpha`,
   `tuningFreeBeta`, `tuningFreeTheta`)**:
   At iteration $k \ge 1$ (`Algm_Conv.tex`, lines 169–184):
   - $X^k = \mathrm{Proj}_{\mathbb{S}_+^n}(X^{k-1} - \alpha_{k-1}(\mathcal{A}^T(y^k) + C))$,
   - $\theta_k = \mathrm{Proj}_{[\theta_{\min}, \theta_{\max}]}\!\left(
       \frac{\lVert X^k \rVert_F}{\lVert X^k - X^{k-1} + \alpha_{k-1}\mathcal{A}^T(y^k) \rVert_F}
     \right)$,
   - $\alpha_k = (1 - \omega_k + \omega_k \theta_k)\alpha_{k-1}$ and
     $\beta_k = (\epsilon \alpha_k)^{-1}$,
   - $y^{k+1} = y^k + \beta_k(\mathcal{A}(X^k + (\alpha_k/\alpha_{k-1})(X^k - X^{k-1})) - b)$.
3. **Exponential uniform step-size bounds and total variation (`tuningFree_stepsize_bounds`)**:
   Proves uniform positive containment
   $\alpha_k \in [\alpha_0 \exp(-((1 - \theta_{\min})/\theta_{\min}) S_\omega),\;
     \alpha_0 \exp((\theta_{\max} - 1) S_\omega)]$
   (where $S_\omega = \sum_{i=0}^\infty \omega_i$) and $\sum_k \lvert \alpha_{k+1} - \alpha_k \rvert
   < \infty$ for arbitrary $0 < \theta_{\min} \le 1 \le \theta_{\max}$ and $0 < \alpha_0$.
4. **Theorem 2.3 (`theorem_pdhg4sdp_drs`, `theorem_pdhg4sdp_drs_general`)**:
   Convergence of `(X^k, y^{k+1})` to a primal–dual KKT pair `(X*, y*)` satisfying
   `IsSdpKktPair A b C X* y*` and `IsSdpSubdiffKkt A b C X*`, proved by specializing
   `pdhgDrsOrderSeq_tendsto_isSdpKktPair` (which permits the boundary case
   $\epsilon = \lambda_{\max}(\mathcal{A}^T\mathcal{A})$ in `Algm_Conv.tex` line 173).

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `Papers.arxiv_2402_00311`:

- `tuningFreeThetaMin`, `tuningFreeThetaMax`, `omegaSeq`, `summable_omegaSeq`.
- `tuningFreeRatio`, `tuningFreeTheta`, `tuningFreeFactor`, `tuningFreeIter`, `tuningFreeSeq`,
  `tuningFreeAlpha`, `tuningFreeBeta`, `tuningFreeRawTheta`.
- `tuningFree_stepsize_bounds`, `tuningFreeSeq_eq_pdhgDrsOrderSeq`.
- `theorem_pdhg4sdp_drs_general`, `theorem_pdhg4sdp_drs`.

## Source correspondence

- `Algm_Conv.tex`: Algorithm 5 (`\label{algm:pdhg_sdp_drs}`, lines 169–184) and Theorem 2.3
  (`\label{theorem_pdhg4sdp_drs}`, lines 186–189).
- `Appendix.tex`: Proof of Theorem 2.3 (lines 240–281).

## Formalization Notes

- `Algm_Conv.tex` line 179 prints the un-damped extrapolation factor $\theta_k$ in $y^{k+1}$ rather
  than $\alpha_k / \alpha_{k-1} = 1 - \omega_k + \omega_k \theta_k$ required for the DRS coupling
  in `Appendix.tex` line 154 (`\frac{\alpha_k}{\alpha_{k-1}}`). Here `tuningFreeIter` follows
  the DRS-consistent $\alpha_k / \alpha_{k-1}$ extrapolation (and `Errata.lean` demonstrates that
  the literal un-damped $\theta_k$ disagrees with `pdhgDrsOrderStep` at step $1$).
- `Appendix.tex` lines 273–279 claim
  $\theta_{\min} \alpha_0 \le \alpha_k \le \theta_{\max} \alpha_0$,
  which fails for products $\prod_{i=1}^k (1 - \omega_i + \omega_i \theta_i)$; we prove the true
  exponential bounds
  $\alpha_0 \exp(-((1-\theta_{\min})/\theta_{\min}) S_\omega) \le \alpha_k$ and
  $\alpha_k \le \alpha_0 \exp((\theta_{\max}-1) S_\omega)$ directly in `tuningFree_stepsize_bounds`
  and exhibit counterexamples to $[\theta_{\min} \alpha_0, \theta_{\max} \alpha_0]$ in
  `Errata.lean`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_00311

section TuningFreeDefs

variable {n m : ℕ}

/-- Default minimum damping parameter $\theta_{\min} = 10^{-5}$ in Algorithm 5. -/
noncomputable def tuningFreeThetaMin : ℝ := (1e-5 : ℝ)

/-- Definitional formula for `tuningFreeThetaMin`. -/
theorem tuningFreeThetaMin_def : tuningFreeThetaMin = (1e-5 : ℝ) := by
  unfold tuningFreeThetaMin
  rfl

/-- Default maximum damping parameter $\theta_{\max} = 10^{5}$ in Algorithm 5. -/
noncomputable def tuningFreeThetaMax : ℝ := (1e5 : ℝ)

/-- Definitional formula for `tuningFreeThetaMax`. -/
theorem tuningFreeThetaMax_def : tuningFreeThetaMax = (1e5 : ℝ) := by
  unfold tuningFreeThetaMax
  rfl

/-- Weight sequence $\omega_k = 2^{-k / 100}$ from Algorithm 5 (`Algm_Conv.tex`, line 173). -/
noncomputable def omegaSeq (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 100)

/-- Definitional formula for `omegaSeq`. -/
theorem omegaSeq_def (k : ℕ) : omegaSeq k = (2 : ℝ) ^ (-(k : ℝ) / 100) := by
  unfold omegaSeq
  rfl

/-- Positivity of `omegaSeq k`. -/
theorem omegaSeq_pos (k : ℕ) : 0 < omegaSeq k := by
  rw [omegaSeq_def]
  exact Real.rpow_pos_of_pos zero_lt_two _

/-- Upper bound `omegaSeq k ≤ 1`. -/
theorem omegaSeq_le_one (k : ℕ) : omegaSeq k ≤ 1 := by
  rw [omegaSeq_def]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

/-- Geometric representation `omegaSeq k = (2 ^ (-1 / 100 : ℝ)) ^ k`. -/
theorem omegaSeq_eq_pow (k : ℕ) : omegaSeq k = ((2 : ℝ) ^ (-1 / 100 : ℝ)) ^ k := by
  rw [omegaSeq_def, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 100 : ℝ)) k,
    ← Real.rpow_mul zero_le_two]
  congr 1
  ring

/-- Summability of `omegaSeq` ($\sum_{k=0}^\infty 2^{-k/100} < \infty$). -/
theorem summable_omegaSeq : Summable omegaSeq := by
  have hbase_pos : 0 ≤ (2 : ℝ) ^ (-1 / 100 : ℝ) := Real.rpow_nonneg zero_le_two _
  have hbase_lt : (2 : ℝ) ^ (-1 / 100 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  exact (summable_geometric_of_lt_one hbase_pos hbase_lt).congr fun k ↦ (omegaSeq_eq_pow k).symm

/-- Unclamped step-size ratio
$\lVert X \rVert_F / \lVert X - X_{\mathrm{prev}}
  + \alpha_{\mathrm{prev}} \mathcal{A}^T(y) \rVert_F$
in Algorithm 5 (`Algm_Conv.tex`, line 176–178). -/
noncomputable def tuningFreeRatio (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (αPrev : ℝ) (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    ℝ :=
  ‖XCurr‖ / ‖XCurr - XPrev + αPrev • sdpAdjointOp A yCurr‖

/-- Definitional formula for `tuningFreeRatio`. -/
theorem tuningFreeRatio_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (αPrev : ℝ) (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    tuningFreeRatio A αPrev XPrev XCurr yCurr =
      ‖XCurr‖ / ‖XCurr - XPrev + αPrev • sdpAdjointOp A yCurr‖ := by
  unfold tuningFreeRatio
  rfl

/-- Clamped ratio $\theta_k = \mathrm{Proj}_{[\theta_{\min}, \theta_{\max}]}(\text{ratio})$
(`max θMin (min θMax (tuningFreeRatio ...))`). -/
noncomputable def tuningFreeTheta (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (θMin θMax αPrev : ℝ) (XPrev XCurr : Matrix.SymmFrobenius (Fin n))
    (yCurr : EuclideanSpace ℝ (Fin m)) : ℝ :=
  max θMin (min θMax (tuningFreeRatio A αPrev XPrev XCurr yCurr))

/-- Definitional formula for `tuningFreeTheta`. -/
theorem tuningFreeTheta_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (θMin θMax αPrev : ℝ) (XPrev XCurr : Matrix.SymmFrobenius (Fin n))
    (yCurr : EuclideanSpace ℝ (Fin m)) :
    tuningFreeTheta A θMin θMax αPrev XPrev XCurr yCurr =
      max θMin (min θMax (tuningFreeRatio A αPrev XPrev XCurr yCurr)) := by
  unfold tuningFreeTheta
  rfl

/-- Containment `tuningFreeTheta ... ∈ Set.Icc θMin θMax` whenever `θMin ≤ θMax`. -/
theorem tuningFreeTheta_mem_Icc (A : Fin m → Matrix.SymmFrobenius (Fin n))
    {θMin θMax : ℝ} (hθ : θMin ≤ θMax) (αPrev : ℝ)
    (XPrev XCurr : Matrix.SymmFrobenius (Fin n)) (yCurr : EuclideanSpace ℝ (Fin m)) :
    tuningFreeTheta A θMin θMax αPrev XPrev XCurr yCurr ∈ Set.Icc θMin θMax := by
  rw [tuningFreeTheta_def]
  exact ⟨le_max_left _ _, max_le hθ (min_le_left _ _)⟩

/-- Multiplicative update factor `1 - ω + ω * θ` for Algorithm 5 step sizes. -/
noncomputable def tuningFreeFactor (ω θ : ℝ) : ℝ :=
  1 - ω + ω * θ

/-- Definitional formula for `tuningFreeFactor`. -/
theorem tuningFreeFactor_def (ω θ : ℝ) : tuningFreeFactor ω θ = 1 - ω + ω * θ := by
  unfold tuningFreeFactor
  rfl

private noncomputable def tuningFreeStep (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax ω : ℝ)
    (cur : (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ) :
    (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ :=
  let XPrev := cur.1.1
  let yCurr := cur.1.2
  let αPrev := cur.2.1
  let XCurr := (ProperCone.psdCone (Fin n)).proj (XPrev - αPrev • (sdpAdjointOp A yCurr + C))
  let θk := tuningFreeTheta A θMin θMax αPrev XPrev XCurr yCurr
  let αCurr := tuningFreeFactor ω θk * αPrev
  let βCurr := (ε * αCurr)⁻¹
  let yNext :=
    yCurr + βCurr • (sdpForwardOp A (XCurr + (αCurr / αPrev) • (XCurr - XPrev)) - b)
  ((XCurr, yNext), αCurr, θk)

/-- Full recursive trajectory `k ↦ ((X k, y (k + 1)), α k, θ k)` of Algorithm 5 (Tuning-Free
PDHG for SDP, `Algm_Conv.tex` lines 169–184), with DRS-consistent step extrapolation
`α k / α (k - 1) = 1 - ω k + ω k * θ k`. -/
noncomputable def tuningFreeIter (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) :
    ℕ → (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ
  | 0 => ((X₀, y₁), α₀, 1)
  | k + 1 =>
    tuningFreeStep A b C ε θMin θMax (ω (k + 1))
      (tuningFreeIter A b C ε θMin θMax α₀ ω X₀ y₁ k)

/-- Primal-dual iterate sequence `(X k, y (k + 1))` produced by Algorithm 5. -/
noncomputable def tuningFreeSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (tuningFreeIter A b C ε θMin θMax α₀ ω X₀ y₁ k).1

/-- Primal step-size schedule `α k` produced by Algorithm 5. -/
noncomputable def tuningFreeAlpha (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (tuningFreeIter A b C ε θMin θMax α₀ ω X₀ y₁ k).2.1

/-- Dual step-size schedule `β k = (ε * α k)⁻¹` produced by Algorithm 5. -/
noncomputable def tuningFreeBeta (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (ε * tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁ k)⁻¹

/-- Clamped ratio `θ k` computed at step `k` of Algorithm 5. -/
noncomputable def tuningFreeRawTheta (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (tuningFreeIter A b C ε θMin θMax α₀ ω X₀ y₁ k).2.2

@[simp, grind =]
theorem tuningFreeSeq_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) :
    tuningFreeSeq A b C ε θMin θMax α₀ ω X₀ y₁ 0 = (X₀, y₁) := by
  unfold tuningFreeSeq tuningFreeIter
  rfl

@[simp, grind =]
theorem tuningFreeAlpha_zero (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) :
    tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁ 0 = α₀ := by
  unfold tuningFreeAlpha tuningFreeIter
  rfl

private lemma tuningFreeIter_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    tuningFreeIter A b C ε θMin θMax α₀ ω X₀ y₁ (k + 1) =
      tuningFreeStep A b C ε θMin θMax (ω (k + 1))
        (tuningFreeIter A b C ε θMin θMax α₀ ω X₀ y₁ k) := by
  change tuningFreeStep A b C ε θMin θMax (ω (k + 1))
    (tuningFreeIter A b C ε θMin θMax α₀ ω X₀ y₁ k) = _
  rfl

/-- Recurrence for `tuningFreeAlpha`. -/
theorem tuningFreeAlpha_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁ (k + 1) =
      tuningFreeFactor (ω (k + 1))
        (tuningFreeRawTheta A b C ε θMin θMax α₀ ω X₀ y₁ (k + 1)) *
        tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁ k := by
  unfold tuningFreeAlpha tuningFreeRawTheta
  rw [tuningFreeIter_succ]
  rfl

/-- One-step update formula for `tuningFreeRawTheta`. -/
theorem tuningFreeRawTheta_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    tuningFreeRawTheta A b C ε θMin θMax α₀ ω X₀ y₁ (k + 1) =
      let xy := tuningFreeSeq A b C ε θMin θMax α₀ ω X₀ y₁ k
      let αPrev := tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁ k
      let XCurr := (ProperCone.psdCone (Fin n)).proj (xy.1 - αPrev • (sdpAdjointOp A xy.2 + C))
      tuningFreeTheta A θMin θMax αPrev xy.1 XCurr xy.2 := by
  unfold tuningFreeRawTheta tuningFreeSeq tuningFreeAlpha
  rw [tuningFreeIter_succ]
  rfl

/-- One-step update formula for `tuningFreeSeq`. -/
theorem tuningFreeSeq_succ (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    tuningFreeSeq A b C ε θMin θMax α₀ ω X₀ y₁ (k + 1) =
      let xy := tuningFreeSeq A b C ε θMin θMax α₀ ω X₀ y₁ k
      let αPrev := tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁ k
      let XCurr := (ProperCone.psdCone (Fin n)).proj (xy.1 - αPrev • (sdpAdjointOp A xy.2 + C))
      let θk := tuningFreeTheta A θMin θMax αPrev xy.1 XCurr xy.2
      let αCurr := tuningFreeFactor (ω (k + 1)) θk * αPrev
      let βCurr := (ε * αCurr)⁻¹
      (XCurr, xy.2 + βCurr • (sdpForwardOp A (XCurr + (αCurr / αPrev) • (XCurr - xy.1)) - b)) := by
  unfold tuningFreeSeq tuningFreeAlpha
  rw [tuningFreeIter_succ]
  rfl

/-- Containment of `tuningFreeRawTheta (k + 1)` in `[θMin, θMax]`. -/
theorem tuningFreeRawTheta_succ_mem_Icc (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε : ℝ) {θMin θMax : ℝ} (hθ : θMin ≤ θMax) (α₀ : ℝ) (ω : ℕ → ℝ)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    tuningFreeRawTheta A b C ε θMin θMax α₀ ω X₀ y₁ (k + 1) ∈ Set.Icc θMin θMax := by
  unfold tuningFreeRawTheta
  rw [tuningFreeIter_succ]
  exact tuningFreeTheta_mem_Icc A hθ _ _ _ _

/-- Equivalence between `tuningFreeSeq` and `pdhgDrsOrderSeq` with `R = ε⁻¹` and step schedule
`tuningFreeAlpha`. -/
theorem tuningFreeSeq_eq_pdhgDrsOrderSeq (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (ε θMin θMax α₀ : ℝ) (ω : ℕ → ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    tuningFreeSeq A b C ε θMin θMax α₀ ω X₀ y₁ k =
      pdhgDrsOrderSeq A b C ε⁻¹
        (tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁) X₀ y₁ k := by
  induction k with
  | zero => rw [pdhgDrsOrderSeq_zero, tuningFreeSeq_zero]
  | succ k ih =>
    rw [pdhgDrsOrderSeq_succ, ← ih]
    unfold tuningFreeSeq tuningFreeAlpha
    rw [tuningFreeIter_succ]
    rw [pdhgDrsOrderStep_def]
    dsimp only [tuningFreeStep]
    congr 2
    simp only [div_eq_mul_inv, mul_inv]

end TuningFreeDefs

section TuningFreeConvergence

variable {n m : ℕ}

/-- Exponential uniform positive bounds and summable total variation for any step-size schedule
satisfying `α (k + 1) = (1 - ω (k + 1) + ω (k + 1) * θ_k) * α k` with
`ω k ∈ [0, 1]`, `Summable ω`, and `θ_k ∈ [θMin, θMax]` (`0 < θMin ≤ 1 ≤ θMax`).

Establishes both the lower bound `α₀ * exp(-((1 - θMin) / θMin) * ∑' k, ω k) ≤ α k`, the upper
bound `α k ≤ α₀ * exp((θMax - 1) * ∑' k, ω k)`, and `Summable (fun k ↦ |α (k + 1) - α k|)`. -/
theorem tuningFree_stepsize_bounds {α ω θ : ℕ → ℝ} {θMin θMax : ℝ}
    (hα₀ : 0 < α 0) (hθMin : 0 < θMin) (hθMin1 : θMin ≤ 1) (h1θMax : 1 ≤ θMax)
    (hω_Icc : ∀ k, ω k ∈ Set.Icc 0 1) (hω_sum : Summable ω)
    (hθ_Icc : ∀ k, θ (k + 1) ∈ Set.Icc θMin θMax)
    (hstep : ∀ k, α (k + 1) = tuningFreeFactor (ω (k + 1)) (θ (k + 1)) * α k) :
    ∃ αMin αMax : ℝ,
      0 < αMin ∧ (∀ k : ℕ, α k ∈ Set.Icc αMin αMax) ∧
        Summable (fun k : ℕ ↦ |α (k + 1) - α k|) := by
  let f : ℕ → ℝ := fun k ↦ tuningFreeFactor (ω (k + 1)) (θ (k + 1))
  let S : ℝ := ∑' i : ℕ, ω (i + 1)
  have hS_sum : Summable (fun i : ℕ ↦ ω (i + 1)) := (summable_nat_add_iff 1).mpr hω_sum
  have hS_nn : 0 ≤ S := tsum_nonneg fun i ↦ (hω_Icc (i + 1)).1
  have hf_bounds : ∀ i : ℕ,
      1 - ω (i + 1) * (1 - θMin) ≤ f i ∧
        f i ≤ 1 + ω (i + 1) * (θMax - 1) ∧
        θMin ≤ f i ∧
        Real.exp (-(ω (i + 1) * ((1 - θMin) / θMin))) ≤ f i ∧
        f i ≤ Real.exp (ω (i + 1) * (θMax - 1)) := fun i ↦ by
    have hω0 : 0 ≤ ω (i + 1) := (hω_Icc (i + 1)).1
    have hω1 : ω (i + 1) ≤ 1 := (hω_Icc (i + 1)).2
    have hθlo : θMin ≤ θ (i + 1) := (hθ_Icc i).1
    have hθhi : θ (i + 1) ≤ θMax := (hθ_Icc i).2
    have h1mω : 0 ≤ 1 - ω (i + 1) := sub_nonneg.mpr hω1
    have hf_eq : f i = 1 - ω (i + 1) + ω (i + 1) * θ (i + 1) := tuningFreeFactor_def _ _
    have hlo : 1 - ω (i + 1) * (1 - θMin) ≤ f i := by
      nlinarith [mul_le_mul_of_nonneg_left hθlo hω0]
    have hhi : f i ≤ 1 + ω (i + 1) * (θMax - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hθhi hω0]
    have hmin : θMin ≤ f i := by
      nlinarith [mul_le_mul_of_nonneg_left hθMin1 h1mω]
    have hexp_hi : f i ≤ Real.exp (ω (i + 1) * (θMax - 1)) :=
      hhi.trans (by linarith [Real.add_one_le_exp (ω (i + 1) * (θMax - 1))])
    have hinv_exp : (f i)⁻¹ ≤ Real.exp (ω (i + 1) * ((1 - θMin) / θMin)) := by
      have hf_pos : 0 < f i := hθMin.trans_le hmin
      have h1_sub : 1 - f i ≤ ω (i + 1) * (1 - θMin) := by linarith
      have hdiv : (f i)⁻¹ = 1 + (1 - f i) / f i := by
        field_simp [hf_pos.ne']
        ring
      have hfrac : (1 - f i) / f i ≤ ω (i + 1) * ((1 - θMin) / θMin) := by
        calc (1 - f i) / f i
            ≤ (ω (i + 1) * (1 - θMin)) / f i :=
              div_le_div_of_nonneg_right h1_sub hf_pos.le
          _ ≤ (ω (i + 1) * (1 - θMin)) / θMin :=
              div_le_div_of_nonneg_left (mul_nonneg hω0 (sub_nonneg.mpr hθMin1)) hθMin hmin
          _ = ω (i + 1) * ((1 - θMin) / θMin) := by ring
      calc (f i)⁻¹ = (1 - f i) / f i + 1 := by linarith
        _ ≤ ω (i + 1) * ((1 - θMin) / θMin) + 1 := by linarith
        _ ≤ Real.exp (ω (i + 1) * ((1 - θMin) / θMin)) :=
            Real.add_one_le_exp _
    have hexp_lo : Real.exp (-(ω (i + 1) * ((1 - θMin) / θMin))) ≤ f i := by
      have hf_pos : 0 < f i := hθMin.trans_le hmin
      rw [Real.exp_neg]
      have h1 : 1 ≤ Real.exp (ω (i + 1) * ((1 - θMin) / θMin)) * f i :=
        (inv_le_iff_one_le_mul₀ hf_pos).mp hinv_exp
      rw [mul_comm] at h1
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr h1
    exact ⟨hlo, hhi, hmin, hexp_lo, hexp_hi⟩
  have hsum_part : ∀ k : ℕ, ∑ i ∈ Finset.range k, ω (i + 1) ≤ S := fun k ↦
    hS_sum.sum_le_tsum (Finset.range k) (fun i _ ↦ (hω_Icc (i + 1)).1)
  have hbounds_sum : ∀ k : ℕ,
      α 0 * Real.exp (-(((1 - θMin) / θMin) * ∑ i ∈ Finset.range k, ω (i + 1))) ≤ α k ∧
        α k ≤ α 0 * Real.exp ((θMax - 1) * ∑ i ∈ Finset.range k, ω (i + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hαk_pos : 0 < α k := (mul_pos hα₀ (Real.exp_pos _)).trans_le ih.1
      have hS_add : ∑ i ∈ Finset.range (k + 1), ω (i + 1) =
          (∑ i ∈ Finset.range k, ω (i + 1)) + ω (k + 1) := Finset.sum_range_succ _ k
      obtain ⟨-, -, hmin, hexp_lo, hexp_hi⟩ := hf_bounds k
      have hfk_pos : 0 < f k := hθMin.trans_le hmin
      rw [hstep k]
      refine ⟨?_, ?_⟩
      · calc α 0 * Real.exp (-(((1 - θMin) / θMin) * ∑ i ∈ Finset.range (k + 1), ω (i + 1)))
            = (α 0 * Real.exp (-(((1 - θMin) / θMin) * ∑ i ∈ Finset.range k, ω (i + 1)))) *
                Real.exp (-(ω (k + 1) * ((1 - θMin) / θMin))) := by
              rw [hS_add, show -(((1 - θMin) / θMin) * ((∑ i ∈ Finset.range k, ω (i + 1)) +
                  ω (k + 1))) = -(((1 - θMin) / θMin) * ∑ i ∈ Finset.range k, ω (i + 1)) +
                  -(ω (k + 1) * ((1 - θMin) / θMin)) by ring, Real.exp_add]
              ring
          _ ≤ α k * f k :=
              mul_le_mul ih.1 hexp_lo (Real.exp_pos _).le hαk_pos.le
          _ = f k * α k := mul_comm _ _
      · calc f k * α k = α k * f k := mul_comm _ _
          _ ≤ (α 0 * Real.exp ((θMax - 1) * ∑ i ∈ Finset.range k, ω (i + 1))) *
                Real.exp (ω (k + 1) * (θMax - 1)) :=
              mul_le_mul ih.2 hexp_hi hfk_pos.le (mul_pos hα₀ (Real.exp_pos _)).le
          _ = α 0 * Real.exp ((θMax - 1) * ∑ i ∈ Finset.range (k + 1), ω (i + 1)) := by
              rw [hS_add, show (θMax - 1) * ((∑ i ∈ Finset.range k, ω (i + 1)) + ω (k + 1)) =
                  (θMax - 1) * (∑ i ∈ Finset.range k, ω (i + 1)) +
                    ω (k + 1) * (θMax - 1) by ring, Real.exp_add]
              ring
  let αMin : ℝ := α 0 * Real.exp (-(((1 - θMin) / θMin) * S))
  let αMax : ℝ := α 0 * Real.exp ((θMax - 1) * S)
  have hαMin_pos : 0 < αMin := mul_pos hα₀ (Real.exp_pos _)
  have hα_Icc : ∀ k : ℕ, α k ∈ Set.Icc αMin αMax := fun k ↦ by
    obtain ⟨hlo, hhi⟩ := hbounds_sum k
    have hc1 : 0 ≤ (1 - θMin) / θMin := div_nonneg (sub_nonneg.mpr hθMin1) hθMin.le
    have hc2 : 0 ≤ θMax - 1 := sub_nonneg.mpr h1θMax
    have h1 : Real.exp (-(((1 - θMin) / θMin) * S)) ≤
        Real.exp (-(((1 - θMin) / θMin) * ∑ i ∈ Finset.range k, ω (i + 1))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hsum_part k) hc1))
    have h2 : Real.exp ((θMax - 1) * ∑ i ∈ Finset.range k, ω (i + 1)) ≤
        Real.exp ((θMax - 1) * S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsum_part k) hc2)
    exact ⟨(mul_le_mul_of_nonneg_left h1 hα₀.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_left h2 hα₀.le)⟩
  let M : ℝ := max (1 - θMin) (θMax - 1)
  have hM_nn : 0 ≤ M := le_max_of_le_left (sub_nonneg.mpr hθMin1)
  have hvar_summable : Summable (fun k : ℕ ↦ αMax * M * ω (k + 1)) :=
    hS_sum.mul_left (αMax * M)
  have hvar : Summable (fun k : ℕ ↦ |α (k + 1) - α k|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hvar_summable
    have hαk_pos : 0 < α k := hαMin_pos.trans_le (hα_Icc k).1
    have hαk_le : α k ≤ αMax := (hα_Icc k).2
    have hdiff_eq : α (k + 1) - α k = (f k - 1) * α k := by
      rw [hstep k]
      ring
    have hfk_m1 : |f k - 1| ≤ M * ω (k + 1) := by
      have hω0 : 0 ≤ ω (k + 1) := (hω_Icc (k + 1)).1
      have hf_sub : f k - 1 = ω (k + 1) * (θ (k + 1) - 1) := by
        rw [show f k = 1 - ω (k + 1) + ω (k + 1) * θ (k + 1) from tuningFreeFactor_def _ _]
        ring
      have hθm1 : |θ (k + 1) - 1| ≤ M := abs_le.mpr ⟨by
        have := (hθ_Icc k).1
        have := le_max_left (1 - θMin) (θMax - 1)
        linarith, by
        have := (hθ_Icc k).2
        have := le_max_right (1 - θMin) (θMax - 1)
        linarith⟩
      rw [hf_sub, abs_mul, abs_of_nonneg hω0, mul_comm M]
      exact mul_le_mul_of_nonneg_left hθm1 hω0
    rw [hdiff_eq, abs_mul, abs_of_pos hαk_pos]
    calc |f k - 1| * α k
        ≤ (M * ω (k + 1)) * αMax :=
          mul_le_mul hfk_m1 hαk_le hαk_pos.le (mul_nonneg hM_nn (hω_Icc (k + 1)).1)
      _ = αMax * M * ω (k + 1) := by ring
  exact ⟨αMin, αMax, hαMin_pos, hα_Icc, hvar⟩

/-- Generalized **Theorem 2.3**: convergence of Algorithm 5
(Tuning-Free PDHG) for any `0 < ε`, `ε ≥ sdpOpNormSq A` (equivalently
`ε⁻¹ * sdpOpNormSq A ≤ 1`), `0 < θMin ≤ 1 ≤ θMax`, `0 < α₀`, and `ω k ∈ [0, 1]` with
`Summable ω`, whenever a KKT pair exists. -/
theorem theorem_pdhg4sdp_drs_general
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {ε θMin θMax α₀ : ℝ} {ω : ℕ → ℝ}
    (hε : 0 < ε) (hε_ge : sdpOpNormSq A ≤ ε)
    (hθMin : 0 < θMin) (hθMin1 : θMin ≤ 1) (h1θMax : 1 ≤ θMax)
    (hα₀ : 0 < α₀) (hω_Icc : ∀ k, ω k ∈ Set.Icc 0 1) (hω_sum : Summable ω)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (tuningFreeSeq A b C ε θMin θMax α₀ ω X₀ y₁ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (tuningFreeSeq A b C ε θMin θMax α₀ ω X₀ y₁ k).2) atTop (𝓝 yStar) := by
  set α := tuningFreeAlpha A b C ε θMin θMax α₀ ω X₀ y₁
  set θ := tuningFreeRawTheta A b C ε θMin θMax α₀ ω X₀ y₁
  obtain ⟨αMin, αMax, hαMin, hα_Icc, hα_var⟩ := tuningFree_stepsize_bounds
    (α := α) (ω := ω) (θ := θ) (by simpa [α] using hα₀) hθMin hθMin1 h1θMax hω_Icc hω_sum
    (fun k ↦ tuningFreeRawTheta_succ_mem_Icc A b C ε (hθMin1.trans h1θMax) α₀ ω X₀ y₁ k)
    (fun k ↦ tuningFreeAlpha_succ A b C ε θMin θMax α₀ ω X₀ y₁ k)
  have hRA : ε⁻¹ * sdpOpNormSq A ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hε).mpr hε_ge
  obtain ⟨XStar, yStar, hkkt, hsub, hX, hy⟩ := pdhgDrsOrderSeq_tendsto_isSdpKktPair
    (inv_pos.mpr hε) hRA hαMin hα_Icc hα_var X₀ y₁ hkkt_ex
  refine ⟨XStar, yStar, hkkt, hsub, ?_, ?_⟩
  · simpa only [tuningFreeSeq_eq_pdhgDrsOrderSeq] using hX
  · simpa only [tuningFreeSeq_eq_pdhgDrsOrderSeq] using hy

/-- **Theorem 2.3**: convergence of Algorithm 5 (Tuning-Free
PDHG) with its default parameters `θMin = 10⁻⁵`, `θMax = 10⁵`, `α₀ = 1`, and
`ω k = 2 ^ (-k / 100)` (`omegaSeq`), under `0 < ε`, `sdpOpNormSq A ≤ ε`, and existence of a KKT
pair. Note that `sdpOpNormSq A ≤ ε` includes the boundary equality `ε = λ_max(A^T A)`. -/
theorem theorem_pdhg4sdp_drs
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {ε : ℝ} (hε : 0 < ε) (hε_ge : sdpOpNormSq A ≤ ε)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (tuningFreeSeq A b C ε tuningFreeThetaMin tuningFreeThetaMax 1
        omegaSeq X₀ y₁ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (tuningFreeSeq A b C ε tuningFreeThetaMin tuningFreeThetaMax 1
        omegaSeq X₀ y₁ k).2) atTop (𝓝 yStar) :=
  theorem_pdhg4sdp_drs_general hε hε_ge
    (by rw [tuningFreeThetaMin_def]; norm_num)
    (by rw [tuningFreeThetaMin_def]; norm_num)
    (by rw [tuningFreeThetaMax_def]; norm_num)
    one_pos
    (fun k ↦ ⟨(omegaSeq_pos k).le, omegaSeq_le_one k⟩)
    summable_omegaSeq
    X₀ y₁ hkkt_ex

end TuningFreeConvergence

end Papers.arxiv_2402_00311
