module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01684.ChannelModel
public import Papers.arxiv_2408_01684.FarFieldAndGeometry
public import Papers.arxiv_2408_01684.DownlinkModel
public import Papers.arxiv_2408_01684.WmmseEquivalence
public import Papers.arxiv_2408_01684.Subproblems
public import Papers.arxiv_2408_01684.PhaseGradient
public import Papers.arxiv_2408_01684.PowerFeasibilityAndBounds
public import Papers.arxiv_2408_01684.AlgorithmConvergence
public import Papers.arxiv_2408_01684.SmoothWmmseObjective
public import Papers.arxiv_2408_01684.AlgorithmStationarity

/-!
# Near-Field Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks

This umbrella module re-exports and connects the Lean 4 formalization of Anastasios
Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, and Iakovos S.
Venieris, *"Near-Field Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks"*
(`arXiv:2408.01684v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module organization

* `Papers.arxiv_2408_01684.ChannelModel`: SIM phase shifts, unitary torus, Rayleigh-Sommerfeld
  diffraction coefficients, multi-layer wave-domain transfer matrix `simChain` and layer
  factorization `simChain_eq_mul_layer`, 3D UPA/ULA coordinates, spherical-wave near-field LoS
  channel `nearFieldLoSMatrix`, inline/angular discrimination (Remark 1), and Section V physical
  geometry (`interLayerMetaAtomDist`, `interLayerObliquityCos`, `bsToFirstLayerDist`,
  `distancePathLoss`).
* `Papers.arxiv_2408_01684.FarFieldAndGeometry`: far-field planar-wave LoS channel
  `farFieldLoSMatrix`, Frobenius norm identity, rank-one characterization (Remark 2), and an
  explicit rank-two $2 \times 2$ near-field spherical-wave LoS channel (Remark 3).
* `Papers.arxiv_2408_01684.DownlinkModel`: BS-to-layer-1 slicing, diagonal square-root power
  allocation, downlink signal model, transmit power feasible set, interference-plus-noise
  covariance, canonical `InformationTheory.mimoInstCapacityNats` achievable rate, and Bochner
  second-moment MSE derivation from proper complex Gaussian vectors
  (`exists_properComplexGaussian_downlink_model`).
* `Papers.arxiv_2408_01684.WmmseEquivalence`: closed-form MMSE combining `optCombiningFromCov`,
  WMMSE weight `optWeightFromCov`, Woodbury/Weinstein-Aronszajn determinant identities, log-det
  variational equivalence (`isMaxOn_weightedSumRate_iff_isMaxOn_weightedWmmseObj`), and Eq. (16a)
  minimization unboundedness witness (`weightedWmmseObj_unbounded_below`).
* `Papers.arxiv_2408_01684.Subproblems`: transmit power QCQP reduction $(\mathcal{P}2.1)$,
  convexity, strict-convexity uniqueness (`unique_isMinOn_powerSubproblemObj`), and phase-shift
  subproblem $(\mathcal{P}2.2)$ trace reduction.
* `Papers.arxiv_2408_01684.PhaseGradient`: layer-$l$ differential and `TauCeti.conjWirtingerDeriv`
  gradient formulas, $K=2,M=2,N=2,L=2$ counterexamples to Lemma 1 and Eqs. (25)–(27), and
  repaired Armijo-Goldstein projected gradient descent (`exists_armijoDescent_backtracking`,
  `weightedWmmseObj_le_projDescentStep`).
* `Papers.arxiv_2408_01684.PowerFeasibilityAndBounds`: diagonal and nonnegative square-root
  diagonal power feasibility (`diagPowerFeasibleSet`, `nonnegDiagPowerFeasibleSet`) and
  capacity upper bound `simMimoRateUpperBound`.
* `Papers.arxiv_2408_01684.AlgorithmConvergence`: four-block Algorithm 1 sequences
  (`IsSimWmmseAlgoSeq`) under both Armijo descent and exact $(\mathcal{P}2.2)$ updates, monotone
  convergence, $\epsilon$-termination, and complexity scaling `bcdComplexityTerm`.
* `Papers.arxiv_2408_01684.SmoothWmmseObjective`: uniform norm bounds, Loewner positivity, compact
  product feasibility `simBlockSet`, and $C^1$ smooth objective extension `smoothNegWmmseObj`.
* `Papers.arxiv_2408_01684.AlgorithmStationarity`: Grippo-Sciandrone accumulation-point blockwise
  optimality, $\mathbf{U}$-gradient vanishing, and Fréchet / Mordukhovich limiting KKT stationarity
  across all four blocks (`exists_exactAlgoSeq_clusterPt_stationary`).

## End-to-end integration declarations

* `Papers.arxiv_2408_01684.simChain_eq_layerSimMatrix`: identifies `simChain m Φ W` at layer $l$
  with `layerSimMatrix (simLeftFactor m Φ W l) (simRightFactor m Φ W l) (Φ l)`.
* `Papers.arxiv_2408_01684.simChain_phaseSubproblemUserObj_differential_eq`: connects user $i$'s
  phase-shift objective along `simChain` to `lemmaGradientRepaired`.
* `Papers.arxiv_2408_01684.nearFieldSimMimo_joint_nonvacuity`: verifies joint satisfaction of all
  standing model, covariance, and WMMSE variational hypotheses on a non-degenerate $K=2, M=2, N=2,
  L=2$ near-field SIM-MIMO instance.
* `Papers.arxiv_2408_01684.nearFieldSimMimo_endToEnd_convergence_nonvacuity`: witnesses a
  complete non-degenerate Algorithm 1 trajectory over `nonnegDiagPowerFeasibleSet`, monotone
  convergence below `simMimoRateUpperBound`, and a feasible limiting KKT stationary point.

## Source correspondence

* Section II, Eqs. (1)–(9), Remarks 1–3 ->
  `Papers.arxiv_2408_01684.ChannelModel`, `Papers.arxiv_2408_01684.FarFieldAndGeometry`
* Section III, Eqs. (10)–(13) & Section IV.A–IV.A.2, Eqs. (14)–(21) ->
  `Papers.arxiv_2408_01684.DownlinkModel`, `Papers.arxiv_2408_01684.WmmseEquivalence`
* Section IV.A.3–IV.A.5, Eqs. (22)–(31), Lemma 1, Algorithm 1 ->
  `Papers.arxiv_2408_01684.Subproblems`, `Papers.arxiv_2408_01684.PhaseGradient`,
  `Papers.arxiv_2408_01684.PowerFeasibilityAndBounds`,
  `Papers.arxiv_2408_01684.AlgorithmConvergence`,
  `Papers.arxiv_2408_01684.SmoothWmmseObjective`,
  `Papers.arxiv_2408_01684.AlgorithmStationarity`
* Section V, Eqs. (32)–(33) ->
  `Papers.arxiv_2408_01684.ChannelModel`

## Formalization notes

See `Papers/arxiv_2408_01684/README.md` (`## Formalization Notes`) for full details on three
mathematical repairs proved with concrete counterexamples and repaired theorems:
1. Eq. (16a): printed $\min$ over $\mathbf{Z}_k \succ \mathbf{0}$ is unbounded below
   (`weightedWmmseObj_unbounded_below`); repaired to joint $\max$ equivalence
   (`isMaxOn_weightedSumRate_iff_isMaxOn_weightedWmmseObj`).
2. Eqs. (25)–(27): printed ascent step and minorant test violate minimization of
   $(\mathcal{P}2.2)$ (`eq25_ascent_increases_phaseObj_counterexample`); repaired via descent step
   `projDescentStep` and real majorant `quadMajorant` (`exists_armijoDescent_backtracking`).
3. Lemma 1 (Eqs. (28) and (31)): omits linear contribution
   $-\mathrm{diag}(\mathbf{J}_l^* \mathbf{E}_i^* \mathbf{R}_l^*)$ present in differential Eq. (30)
   (`lemmaGradient_paperFormula_counterexample`); repaired in `lemmaGradientRepaired` and
   `conjWirtingerDeriv_layerPhaseObj_eq_repaired`.
-/

public section

open scoped ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2408_01684

/-! ### End-to-End Integration Between Multi-Layer SIM Factorization and WMMSE Block Updates -/

/-- The multi-layer SIM response matrix `simChain m Φ W` coincides with the layer-$l$ parameterized
matrix `layerSimMatrix (simLeftFactor m Φ W l) (simRightFactor m Φ W l) (Φ l)` for every layer
$l \in \{0, \dots, m\}$. -/
theorem simChain_eq_layerSimMatrix {N : ℕ} (m : ℕ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (l : Fin (m + 1)) :
    simChain m Φ W =
      layerSimMatrix (simLeftFactor m Φ W l) (simRightFactor m Φ W l) (Φ l) := by
  rw [simChain_eq_mul_layer m Φ W l, layerSimMatrix_def, phaseShiftMatrix_def]

/-- For an $(m + 1)$-layer SIM, the phase-shift subproblem objective evaluated at the multi-layer
transfer matrix `simChain m Φ W` equals `layerPhaseObj` at layer $l$, and its directional
differential with respect to layer $l$'s phase-shift vector $\boldsymbol{\phi}_l$ is given in
closed form by `lemmaGradientRepaired` whenever $\mathbf{C}_i$ and $\mathbf{D}$ are Hermitian. -/
theorem simChain_phaseSubproblemUserObj_differential_eq {N : ℕ} (m : ℕ)
    (Φ : Fin (m + 1) → Fin N → ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (l : Fin (m + 1))
    {C_i D : Matrix (Fin N) (Fin N) ℂ} (hC : C_i.IsHermitian) (hD : D.IsHermitian)
    (E_i : Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℂ) :
    phaseSubproblemUserObj C_i D E_i (simChain m Φ W) =
      layerPhaseObj C_i D E_i (simLeftFactor m Φ W l) (simRightFactor m Φ W l) (Φ l) ∧
    layerPhaseDifferential C_i D E_i (simLeftFactor m Φ W l) (simRightFactor m Φ W l) (Φ l) δ =
      2 * ∑ n : Fin N,
        (star (lemmaGradientRepaired C_i D E_i
          (simLeftFactor m Φ W l) (simRightFactor m Φ W l) (Φ l) n) * δ n).re := by
  refine ⟨?_, layerPhaseDifferential_eq_inner_repaired C_i D E_i _ _ (Φ l) δ hC hD⟩
  rw [simChain_eq_layerSimMatrix m Φ W l, layerPhaseObj_def]

/-- **Joint Intended-Domain Non-Vacuity**: There exists a concrete, non-degenerate multi-user
near-field SIM-assisted MIMO downlink system with $K = 2$ users, $M = 2$ antennas per user, $N = 2$
metasurface unit cells per layer, $L = 2$ metasurface layers ($m = 1$ inter-layer transition),
wavelength $\lambda = 1$, positive 3D Euclidean near-field distances $r_{mn}^k > 0$, unit-modulus
phase shifts $|\phi_n^l| = 1$, positive transmit power budget $P = 4$, positive noise standard
deviation $\sigma = 1$, and positive user weights $\eta_k = 1$ such that all standing hypotheses
and the WMMSE variational equivalence hold simultaneously. -/
theorem nearFieldSimMimo_joint_nonvacuity :
    ∃ (θ : Fin 2 → Fin 2 → ℝ)
      (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (W1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (η : Fin 2 → ℝ) (σ P_max : ℝ),
      0 < σ ∧ 0 < P_max ∧
      (∀ l : Fin 2, IsUnitModulus (phaseShiftVec (θ l))) ∧
      SatisfiesPowerConstraint P P_max ∧
      (∀ k : Fin 2, 0 < η k) ∧
      (∀ k : Fin 2, (P k).PosDef) ∧
      (∀ k : Fin 2,
        (interferenceNoiseCov (H k) (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P σ k).PosDef) ∧
      (∀ k : Fin 2,
        (userOptWeight H (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P σ k).PosDef) ∧
      weightedWmmseObj η H (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P σ
        (userOptWeight H (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P σ)
        (userOptCombining H (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P σ) =
        weightedSumRate η H (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P σ := by
  let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let W1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k m n ↦
    nearFieldDist (userAntennaPos ((k : ℕ) + 2 : ℝ) 0 (1 / 2) m)
      (simElementPos 2 (1 / 2) 0 0 n)
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ nearFieldLoSMatrix 1 (r k)
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.diagonal (fun _ ↦ (1 : ℂ))
  let η : Fin 2 → ℝ := fun _ ↦ 1
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hPmax : (0 : ℝ) < 4 := by norm_num
  refine ⟨θ, W, W1, H, P, η, 1, 4, hσ, hPmax, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; exact isUnitModulus_phaseShiftVec (θ l)
  · rw [satisfiesPowerConstraint_iff]
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 2 := by
      simpa using norm_sq_diagonal_real (fun _ : Fin 2 ↦ (1 : ℝ))
    simp [P, h1]
    norm_num
  · intro _; exact zero_lt_one
  · intro _
    simpa [P] using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef)
  · intro k
    exact posDef_interferenceNoiseCov (H k)
      (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P k hσ
  · intro k
    exact (weightedWmmseObj_max_eq_weightedSumRate η H
      (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P hσ (fun _ ↦ zero_le_one)).2.1 k
  · exact (weightedWmmseObj_max_eq_weightedSumRate η H
      (simChain 1 (fun l ↦ phaseShiftVec (θ l)) W) W1 P hσ (fun _ ↦ zero_le_one)).2.2

/-- **End-to-End Algorithm 1 and KKT Stationarity Non-Vacuity**: On a non-degenerate $K = 2, M = 2,
N = 2, L = 2$ near-field SIM-MIMO downlink system over `nonnegDiagPowerFeasibleSet 2 2 4`, an exact
four-block Algorithm 1 sequence exists, converges monotonically in `weightedWmmseObj` to a limit
bounded by `simMimoRateUpperBound`, and admits a feasible accumulation point `xStar` satisfying
blockwise optimality, $\mathbf{U}$-gradient vanishing, and Fréchet / Mordukhovich limiting normal
cone KKT stationarity across all four blocks. -/
theorem nearFieldSimMimo_endToEnd_convergence_nonvacuity :
    let S_P := nonnegDiagPowerFeasibleSet 2 2 4
    let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let Φ₀ : Fin 2 → Fin 2 → ℂ := fun l ↦ phaseShiftVec (θ l)
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let W1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k m n ↦
      nearFieldDist (userAntennaPos ((k : ℕ) + 2 : ℝ) 0 (1 / 2) m)
        (simElementPos 2 (1 / 2) 0 0 n)
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ nearFieldLoSMatrix 1 (r k)
    let P₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ powerAllocMatrix (fun _ ↦ 1)
    let η : Fin 2 → ℝ := fun _ ↦ 1
    let σ : ℝ := 1
    let X := simBlockSet 2 2 2 1 S_P H W W1 σ 4
    let f := smoothNegWmmseObj η H W W1 σ
    ∃ U Z P : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, ∃ Φ : ℕ → Fin 2 → Fin 2 → ℂ,
      P 0 = P₀ ∧ Φ 0 = Φ₀ ∧ IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ ∧
      (∃ J_star : ℝ, J_star ≤ simMimoRateUpperBound η H W W1 σ 4 ∧
        Filter.Tendsto
          (fun t ↦ weightedWmmseObj η H (simChain 1 (Φ t) W) W1 (P t) σ (Z t) (U t))
          Filter.atTop (nhds J_star)) ∧
      ∃ xStar ∈ Set.pi Set.univ X,
        MapClusterPt xStar Filter.atTop (fun t ↦ simBlockVec (U t) (Z t) (P t) (Φ t)) ∧
        Optimization.IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) xStar ∧
        (∀ k : Fin 2,
          xStar 0 k = userOptCombining H (simChain 1 (xStar 3) W) W1 (xStar 2) σ k ∧
          xStar 1 k = userOptWeight H (simChain 1 (xStar 3) W) W1 (xStar 2) σ k) ∧
        ((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace 2 2 2 1) 0) = 0) ∧
        (∀ i : Fin 4,
          -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace 2 2 2 1) i)) ∈
            VariationalAnalysis.frechetNormalCone (X i) (xStar i) ∧
          -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace 2 2 2 1) i)) ∈
            VariationalAnalysis.limitingNormalCone (X i) (xStar i)) := by
  intro S_P θ Φ₀ W W1 r H P₀ η σ X f
  have hSP_closed : IsClosed S_P := isClosed_nonnegDiagPowerFeasibleSet 2 2 4
  have hSP_sub : S_P ⊆ powerFeasibleSet 2 2 4 := by
    intro P hP
    rw [show S_P = nonnegDiagPowerFeasibleSet 2 2 4 from rfl, nonnegDiagPowerFeasibleSet_eq,
      Set.mem_ofPred_eq, mem_diagPowerFeasibleSet_iff] at hP
    rw [mem_powerFeasibleSet_iff]
    exact hP.1.1
  have hP₀ : P₀ ∈ S_P := by
    rw [show S_P = nonnegDiagPowerFeasibleSet 2 2 4 from rfl, nonnegDiagPowerFeasibleSet_eq,
      Set.mem_ofPred_eq, mem_diagPowerFeasibleSet_iff, satisfiesPowerConstraint_iff,
      isDiagPowerTuple_iff]
    refine ⟨⟨?_, fun k i j hij ↦ by simp [P₀, powerAllocMatrix_apply_ne _ hij]⟩, fun k m ↦ ?_⟩
    · simp [P₀, norm_sq_powerAllocMatrix (fun _ : Fin 2 ↦ zero_le_one)]; norm_num
    · simp [P₀, powerAllocMatrix_apply_same]
  have hΦ₀ : ∀ l, IsUnitModulus (Φ₀ l) := fun l ↦ isUnitModulus_phaseShiftVec (θ l)
  obtain ⟨U, Z, P, Φ, hP0, hPhi0, hseq, hlim,
      xStar, hxStar_pi, hclust, hblk, hopt, hfderiv0, hnc⟩ :=
    exists_exactAlgoSeq_clusterPt_stationary hSP_closed hSP_sub η H W W1
      zero_lt_one (fun _ ↦ zero_le_one) hP₀ hΦ₀
  exact ⟨U, Z, P, Φ, hP0, hPhi0, hseq, hlim, xStar, hxStar_pi, hclust, hblk,
    fun k ↦ hopt k one_ne_zero, hfderiv0, hnc⟩

end Papers.arxiv_2408_01684
