module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Underapproximating
   Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of
   Backward Reachable Sets", arXiv:2409.10657, https://arxiv.org/abs/2409.10657. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10657.BenchmarkSystems
public import Papers.arxiv_2409_10657.EllipsoidalROA

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End Safe Domain-of-Attraction Synthesis and Benchmark Trajectory Certificates

This module formalizes under standard Lean axioms the end-to-end synthesis of monotonic implicit
safe regions of attraction for smooth nonlinear discrete-time systems, together with complete
closed-loop and trajectory-exit certificates for the two-machine power system and the
four-dimensional controlled cart-pole system from Mohamed Serry and Jun Liu,
*"Underapproximating Safe Domains of Attraction for Discrete-Time Systems Using Implicit
Representations of Backward Reachable Sets"* (`arXiv:2409.10657`).

## Main declarations

- **General smooth implicit backward-reachable-set synthesis**:
  `exists_implicit_iterativeSafeROA_of_smooth`, `safe_attraction_of_bounding_sublevelSet`.
- **Two-machine power system synthesis and trajectory exit certificate (`n = 2`)**:
  `jacobianAtZero_twoMachineStep`, `hasUnitDiskSpectrum_jacobianAtZero_twoMachineStep`,
  `zero_mem_interior_safeDOA_twoMachine`, `exists_twoMachine_implicit_safeROA_sequence`,
  `twoMachineTheta_trajectory_init3_eight_gt_one`,
  `trajectory_twoMachineInit3_eight_notMem_safeSet`,
  `twoMachineInit3_notMem_safeDOA`, `evalVkAlgo_twoMachineInit3_80_gt_one`,
  `twoMachineInit3_notMem_iterativeSafeROA_80`.
- **Four-dimensional controlled cart-pole synthesis (`n = 4`)**:
  `jacobianAtZero_cartPoleClosedLoop`, `hasUnitDiskSpectrum_jacobianAtZero_cartPoleClosedLoop`,
  `zero_mem_interior_safeDOA_cartPole`, `mem_safeDOA_cartPole_imp_state_and_input_constraints`,
  `exists_cartPole_implicit_safeROA_sequence`.

## Source correspondence

- Sections IV–VI (`main.tex`, lines 321–485):
  `exists_implicit_iterativeSafeROA_of_smooth` unifies Theorem 5
  (`\label{thm:IterativeComputationsROA}`, line 322), Assumption 4
  (`\label{Assump:XandVsublevelsets}`, line 335), Theorem 6 (`\label{thm:ImplicitRepresentation}`,
  line 341), Algorithm 1 (`\label{Alg:EvaluatingVk}`, line 370), and the quadratic Lyapunov
  ellipsoidal safe region-of-attraction construction under Assumption 5 (`\label{Assump:fSmooth}`,
  lines 408–485); `safe_attraction_of_bounding_sublevelSet` formalizes Remarks 1–2
  (`\label{rem:UASafeROA}`, lines 326–331 and 391–404).
- Section VII.A, Two-machine system (`main.tex`, lines 491–522):
  `jacobianAtZero_twoMachineStep`, `hasUnitDiskSpectrum_jacobianAtZero_twoMachineStep`,
  `zero_mem_interior_safeDOA_twoMachine`, and `exists_twoMachine_implicit_safeROA_sequence` certify
  the end-to-end implicit safe region-of-attraction sequence for $Q = I_2$;
  `twoMachineTheta_trajectory_init3_eight_gt_one`,
  `trajectory_twoMachineInit3_eight_notMem_safeSet`,
  `twoMachineInit3_notMem_safeDOA`, `evalVkAlgo_twoMachineInit3_80_gt_one`, and
  `twoMachineInit3_notMem_iterativeSafeROA_80` certify the safe-set exit of the trajectory starting
  from $x_0^{(3)} = [-1, 0]^\intercal$ (at step $k = 8$) and its exclusion $x_0^{(3)} \notin
  \mathcal{V}_{80}$ under forward rollout evaluation (lines 515–516).
- Section VII.B, Cart-pole system (`main.tex`, lines 523–590):
  `jacobianAtZero_cartPoleClosedLoop`, `hasUnitDiskSpectrum_jacobianAtZero_cartPoleClosedLoop`,
  `zero_mem_interior_safeDOA_cartPole`, `mem_safeDOA_cartPole_imp_state_and_input_constraints`, and
  `exists_cartPole_implicit_safeROA_sequence` certify the end-to-end closed-loop safe
  region-of-attraction sequence for $Q = I_4$ together with all-time state constraints
  $x_k \in [-R_{\tilde{\mathcal{X}}}, R_{\tilde{\mathcal{X}}}]$, feedback input constraints
  $K x_k \in [-1, 1]$, and asymptotic convergence to $0_4$.

## Formalization Notes

None.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2409_10657

/-! ### General End-to-End Smooth Implicit Backward-Reachable-Set Synthesis -/

/-- **End-to-end smooth implicit safe region-of-attraction synthesis**: for any $C^2$ discrete-time
system $x_{k+1} = f(x_k)$ on $\mathbb{R}^n$ ($n \ge 1$) with equilibrium $f(0) = 0$, safe
constraint set $X = \Psi(\theta, 1)$ containing the origin in its interior, open-unit-disk Jacobian
spectrum at the origin, and positive-definite matrix $Q$, there exist a positive-definite Lyapunov
matrix $P$ solving $(Df(0))^\intercal P Df(0) - P = -Q$ and a strictly positive level $c > 0$ such
that, with $v(x) = (x^\intercal P x) / c$ and $V = \Psi(v, 1)$:
- $V$ is an initial safe region of attraction within $X$,
- every iterate $\mathcal{V}_k = \mathrm{iterativeSafeROA}\ f\ X\ V\ k$ is a safe region of
  attraction within $X$,
- the sequence $\{\mathcal{V}_k\}_{k \in \mathbb{N}}$ is non-decreasing under set inclusion and its
  union equals $\mathcal{D}_0^{\mathcal{X}}$,
- each $\mathcal{V}_k$ admits the exact $1$-sublevel representation
  $\mathcal{V}_k = \Psi(v_k, 1)$ via `implicitLevel θ v f k`, and
- the forward rollout procedure `evalVkAlgo` agrees identically with `implicitLevel θ v f k`. -/
theorem exists_implicit_iterativeSafeROA_of_smooth {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : f 0 = 0) (hX_sub : X = sublevelSet θ 1)
    (hX_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior X)
    (hf_smooth : ContDiff ℝ 2 f) (hspec : HasUnitDiskSpectrum (jacobianAtZero f))
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      P.PosDef ∧
      (jacobianAtZero f)ᵀ * P * jacobianAtZero f - P = -Q ∧
      0 < c ∧
      let v := ellipsoidalLyapunovNorm P c
      let V := sublevelSet v 1
      IsSafeROA f X V ∧
        (∀ k, IsSafeROA f X (iterativeSafeROA f X V k)) ∧
        (∀ k, iterativeSafeROA f X V k ⊆ iterativeSafeROA f X V (k + 1)) ∧
        (⋃ k : ℕ, iterativeSafeROA f X V k) = safeDOA f X ∧
        (∀ k, iterativeSafeROA f X V k = sublevelSet (implicitLevel θ v f k) 1) ∧
        (∀ k x, evalVkAlgo θ v f k x = implicitLevel θ v f k x) := by
  rcases exists_ellipsoidal_safeROA hf0 hX_int hf_smooth hspec Q hQ with
    ⟨P, hP, rB, ηB, ε, hlyap, -, -, -, -, -, -, hc_pos, hROA⟩
  rcases iterativeSafeROA_spec hROA with ⟨hiter_roa, hmono, hiUnion⟩
  exact ⟨P, _, hP, hlyap, hc_pos, hROA, hiter_roa, hmono, hiUnion,
    iterativeSafeROA_eq_sublevelSet hX_sub rfl,
    evalVkAlgo_eq_implicitLevel θ _ f⟩

/-- **Safe attraction from trajectory-dominating bounding functions**: if $V = \Psi(v, 1)$ is a safe
region of attraction within $X = \Psi(\theta, 1)$ and $\tilde{v}$ upper-bounds both
$\theta(\varphi_y(i))$ for all $0 \le i < k$ and $v(\varphi_y(k))$ for every $y \in \mathbb{R}^n$,
then $\Psi(\tilde{v}, 1) \subseteq \mathcal{V}_k$ and every trajectory starting in
$\Psi(\tilde{v}, 1)$ stays inside $X$ for all discrete times and converges to the origin. -/
theorem safe_attraction_of_bounding_sublevelSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X V : Set (EuclideanSpace ℝ (Fin n))}
    {θ v vTilde : EuclideanSpace ℝ (Fin n) → ℝ} {k : ℕ}
    (hV : IsSafeROA f X V) (hX : X = sublevelSet θ 1) (hV_sub : V = sublevelSet v 1)
    (hbound : ∀ y,
      (∀ i < k, θ (trajectory f y i) ≤ vTilde y) ∧ v (trajectory f y k) ≤ vTilde y) :
    sublevelSet vTilde 1 ⊆ iterativeSafeROA f X V k ∧
      ∀ x ∈ sublevelSet vTilde 1,
        (∀ j, trajectory f x j ∈ X) ∧ Filter.Tendsto (trajectory f x) Filter.atTop (nhds 0) := by
  have hle : ∀ y, implicitLevel θ v f k y ≤ vTilde y := fun y ↦
    (implicitLevel_le_iff θ v f k y).mpr (hbound y)
  have hsub : sublevelSet vTilde 1 ⊆ iterativeSafeROA f X V k :=
    sublevelSet_subset_iterativeSafeROA_of_le hX hV_sub hle
  exact ⟨hsub, fun _ hx ↦
    subset_safeDOA_of_subset_safeROA (isSafeROA_iterativeSafeROA hV k) hsub hx⟩

/-! ### Two-Machine Power System Synthesis and Trajectory Exit Certificate (`n = 2`) -/

/-- Exact identification of `jacobianAtZero twoMachineStep` with `twoMachineJacobian`. -/
theorem jacobianAtZero_twoMachineStep :
    jacobianAtZero twoMachineStep = twoMachineJacobian :=
  jacobianAtZero_eq_of_hasFDerivAt hasFDerivAt_twoMachineStep_zero

/-- All complex eigenvalues of `jacobianAtZero twoMachineStep` lie strictly inside the open unit
disk. -/
theorem hasUnitDiskSpectrum_jacobianAtZero_twoMachineStep :
    HasUnitDiskSpectrum (jacobianAtZero twoMachineStep) := by
  rw [jacobianAtZero_twoMachineStep]
  exact hasUnitDiskSpectrum_twoMachineJacobian

/-- The origin lies in the topological interior of the safe domain of attraction
`safeDOA twoMachineStep twoMachineSafeSet` of the two-machine power system. -/
theorem zero_mem_interior_safeDOA_twoMachine :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (safeDOA twoMachineStep twoMachineSafeSet) :=
  zero_mem_interior_safeDOA_of_smooth_unitDiskSpectrum twoMachineStep_zero
    zero_mem_interior_twoMachineSafeSet contDiff_twoMachineStep
    hasUnitDiskSpectrum_jacobianAtZero_twoMachineStep

/-- **End-to-end implicit safe region-of-attraction synthesis for the two-machine power system**:
for $Q = I_2$, there exist a positive-definite Lyapunov matrix $P$ solving
$(Df(0))^\intercal P Df(0) - P = -I_2$ and a threshold $c > 0$ whose normalized quadratic level
function $v(x) = (x^\intercal P x) / c$ generates an initial safe region of attraction
$V = \Psi(v, 1)$ and a monotonic sequence of implicit safe regions of attraction exhausting
`safeDOA twoMachineStep twoMachineSafeSet`, with exact pointwise evaluation via `evalVkAlgo`. -/
theorem exists_twoMachine_implicit_safeROA_sequence :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
      P.PosDef ∧
      (jacobianAtZero twoMachineStep)ᵀ * P * jacobianAtZero twoMachineStep - P =
        -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      0 < c ∧
      let v := ellipsoidalLyapunovNorm P c
      let V := sublevelSet v 1
      IsSafeROA twoMachineStep twoMachineSafeSet V ∧
        (∀ k, IsSafeROA twoMachineStep twoMachineSafeSet
          (iterativeSafeROA twoMachineStep twoMachineSafeSet V k)) ∧
        (∀ k, iterativeSafeROA twoMachineStep twoMachineSafeSet V k ⊆
          iterativeSafeROA twoMachineStep twoMachineSafeSet V (k + 1)) ∧
        (⋃ k : ℕ, iterativeSafeROA twoMachineStep twoMachineSafeSet V k) =
          safeDOA twoMachineStep twoMachineSafeSet ∧
        (∀ k, iterativeSafeROA twoMachineStep twoMachineSafeSet V k =
          sublevelSet (implicitLevel twoMachineTheta v twoMachineStep k) 1) ∧
        (∀ k x, evalVkAlgo twoMachineTheta v twoMachineStep k x =
          implicitLevel twoMachineTheta v twoMachineStep k x) :=
  exists_implicit_iterativeSafeROA_of_smooth twoMachineStep_zero
    twoMachineSafeSet_eq_sublevelSet zero_mem_interior_twoMachineSafeSet
    contDiff_twoMachineStep hasUnitDiskSpectrum_jacobianAtZero_twoMachineStep
    1 Matrix.PosDef.one

private lemma sin_pi_div_three_bounds :
    (866 / 1000 : ℝ) < Real.sin (Real.pi / 3) ∧
      Real.sin (Real.pi / 3) < 867 / 1000 := by
  rw [Real.sin_pi_div_three]
  have hsq : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have hlo : (1732 / 1000 : ℝ) < √(3 : ℝ) :=
    (sq_lt_sq₀ (by norm_num) hnn).mp (by rw [hsq]; norm_num)
  have hhi : √(3 : ℝ) < 1734 / 1000 :=
    (sq_lt_sq₀ hnn (by norm_num)).mp (by rw [hsq]; norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma twoMachineStep_box_step {y : EuclideanSpace ℝ (Fin 2)}
    {x1_hi x2_lo x2_hi x1_hi' x2_lo' x2_hi' : ℝ}
    (hx1_lo : -1 ≤ y.ofLp 0) (hx1_hi : y.ofLp 0 ≤ x1_hi) (hx1_nonpos : x1_hi ≤ 0)
    (hx2_nonneg : 0 ≤ x2_lo) (hx2_lo : x2_lo ≤ y.ofLp 1) (hx2_hi : y.ofLp 1 ≤ x2_hi)
    (hb1 : x1_hi + (1 / 10) * x2_hi ≤ x1_hi')
    (hb2 : x2_lo' ≤ (19 / 20) * x2_lo + (1 / 10) * (866 / 1000 - (x1_hi + 10472 / 10000)))
    (hb3 : (19 / 20) * x2_hi + (1 / 10) * (867 / 1000) ≤ x2_hi') :
    -1 ≤ (twoMachineStep y).ofLp 0 ∧
      (twoMachineStep y).ofLp 0 ≤ x1_hi' ∧
      x2_lo' ≤ (twoMachineStep y).ofLp 1 ∧
      (twoMachineStep y).ofLp 1 ≤ x2_hi' := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4
  have hpi_hi : Real.pi < 31416 / 10000 := by
    simpa [show (3.1416 : ℝ) = 31416 / 10000 by norm_num] using Real.pi_lt_d4
  rcases sin_pi_div_three_bounds with ⟨hsin3_lo, hsin3_hi⟩
  let t : ℝ := y.ofLp 0 + Real.pi / 3
  have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith
  have ht_hi : t ≤ x1_hi + 10472 / 10000 := by dsimp [t]; linarith
  have ht_le_pi : t ≤ Real.pi := by linarith
  have hsin_nonneg : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht_nonneg ht_le_pi
  have hsin_le : Real.sin t ≤ x1_hi + 10472 / 10000 := (Real.sin_le ht_nonneg).trans ht_hi
  rw [twoMachineStep_apply_zero, twoMachineStep_apply_one]
  change -1 ≤ y.ofLp 0 + (1 / 10) * y.ofLp 1 ∧
    y.ofLp 0 + (1 / 10) * y.ofLp 1 ≤ x1_hi' ∧
    x2_lo' ≤ y.ofLp 1 - (1 / 10) * (y.ofLp 1 / 2 + Real.sin t - Real.sin (Real.pi / 3)) ∧
    y.ofLp 1 - (1 / 10) * (y.ofLp 1 / 2 + Real.sin t - Real.sin (Real.pi / 3)) ≤ x2_hi'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma trajectory_negOneZero_eight_coord_one_gt_half :
    (508 / 1000 : ℝ) < (trajectory twoMachineStep (WithLp.toLp 2 ![-1, 0]) 8).ofLp 1 := by
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have h0 : -1 ≤ (trajectory twoMachineStep x0 0).ofLp 0 ∧
      (trajectory twoMachineStep x0 0).ofLp 0 ≤ -1 ∧
      (0 : ℝ) ≤ (trajectory twoMachineStep x0 0).ofLp 1 ∧
      (trajectory twoMachineStep x0 0).ofLp 1 ≤ 0 := by
    rw [trajectory_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [x0]
  have h1 : -1 ≤ (trajectory twoMachineStep x0 1).ofLp 0 ∧
      (trajectory twoMachineStep x0 1).ofLp 0 ≤ -1 ∧
      (8188 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 1).ofLp 1 ∧
      (trajectory twoMachineStep x0 1).ofLp 1 ≤ 867 / 10000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h0.1 h0.2.1 (by norm_num) (by norm_num) h0.2.2.1 h0.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  have h2 : -1 ≤ (trajectory twoMachineStep x0 2).ofLp 0 ∧
      (trajectory twoMachineStep x0 2).ofLp 0 ≤ -99133 / 100000 ∧
      (15966 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 2).ofLp 1 ∧
      (trajectory twoMachineStep x0 2).ofLp 1 ≤ 16907 / 100000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h1.1 h1.2.1 (by norm_num) (by norm_num) h1.2.2.1 h1.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  have h3 : -1 ≤ (trajectory twoMachineStep x0 3).ofLp 0 ∧
      (trajectory twoMachineStep x0 3).ofLp 0 ≤ -97442 / 100000 ∧
      (23269 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 3).ofLp 1 ∧
      (trajectory twoMachineStep x0 3).ofLp 1 ≤ 24732 / 100000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h2.1 h2.2.1 (by norm_num) (by norm_num) h2.2.2.1 h2.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  have h4 : -1 ≤ (trajectory twoMachineStep x0 4).ofLp 0 ∧
      (trajectory twoMachineStep x0 4).ofLp 0 ≤ -94968 / 100000 ∧
      (30037 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 4).ofLp 1 ∧
      (trajectory twoMachineStep x0 4).ofLp 1 ≤ 32166 / 100000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h3.1 h3.2.1 (by norm_num) (by norm_num) h3.2.2.1 h3.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  have h5 : -1 ≤ (trajectory twoMachineStep x0 5).ofLp 0 ∧
      (trajectory twoMachineStep x0 5).ofLp 0 ≤ -91751 / 100000 ∧
      (36219 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 5).ofLp 1 ∧
      (trajectory twoMachineStep x0 5).ofLp 1 ≤ 39228 / 100000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h4.1 h4.2.1 (by norm_num) (by norm_num) h4.2.2.1 h4.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  have h6 : -1 ≤ (trajectory twoMachineStep x0 6).ofLp 0 ∧
      (trajectory twoMachineStep x0 6).ofLp 0 ≤ -87828 / 100000 ∧
      (41771 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 6).ofLp 1 ∧
      (trajectory twoMachineStep x0 6).ofLp 1 ≤ 45937 / 100000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h5.1 h5.2.1 (by norm_num) (by norm_num) h5.2.2.1 h5.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  have h7 : -1 ≤ (trajectory twoMachineStep x0 7).ofLp 0 ∧
      (trajectory twoMachineStep x0 7).ofLp 0 ≤ -83234 / 100000 ∧
      (46653 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 7).ofLp 1 ∧
      (trajectory twoMachineStep x0 7).ofLp 1 ≤ 52311 / 100000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h6.1 h6.2.1 (by norm_num) (by norm_num) h6.2.2.1 h6.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  have h8 : -1 ≤ (trajectory twoMachineStep x0 8).ofLp 0 ∧
      (trajectory twoMachineStep x0 8).ofLp 0 ≤ -78002 / 100000 ∧
      (50831 / 100000 : ℝ) ≤ (trajectory twoMachineStep x0 8).ofLp 1 ∧
      (trajectory twoMachineStep x0 8).ofLp 1 ≤ 58366 / 100000 := by
    simpa only [trajectory_succ] using
      twoMachineStep_box_step h7.1 h7.2.1 (by norm_num) (by norm_num) h7.2.2.1 h7.2.2.2
        (by norm_num) (by norm_num) (by norm_num)
  linarith [h8.2.2.1]

/-- At discrete time step $k = 8$, the two-machine trajectory starting from
$x_0^{(3)} = [-1, 0]^\intercal$ satisfies $\theta(\varphi_{x_0^{(3)}}(8)) > 1$ because its second
state coordinate exceeds $1 / 2$ ($x_{2,8} > 0.508 > 0.5$). -/
theorem twoMachineTheta_trajectory_init3_eight_gt_one :
    1 < twoMachineTheta (trajectory twoMachineStep twoMachineInit3 8) := by
  let y := trajectory twoMachineStep twoMachineInit3 8
  have hy1 : (508 / 1000 : ℝ) < y.ofLp 1 := by
    dsimp [y]
    rw [twoMachineInit3_def]
    exact trajectory_negOneZero_eight_coord_one_gt_half
  have hcoord :
      (matVec (Matrix.diagonal ![1, 2]) y).ofLp 1 = 2 * y.ofLp 1 := by
    simp [ofLp_matVec, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  calc (1 : ℝ)
      < |2 * y.ofLp 1| := by
        rw [abs_of_pos (by linarith)]
        linarith
    _ = |(matVec (Matrix.diagonal ![1, 2]) y).ofLp 1| := by rw [hcoord]
    _ ≤ twoMachineTheta y := by
        rw [twoMachineTheta_def]
        exact abs_coord_le_linftyVecNorm (matVec (Matrix.diagonal ![1, 2]) y) 1

/-- At step $k = 8$, the trajectory starting from `twoMachineInit3` exits `twoMachineSafeSet`. -/
theorem trajectory_twoMachineInit3_eight_notMem_safeSet :
    trajectory twoMachineStep twoMachineInit3 8 ∉ twoMachineSafeSet := by
  rw [twoMachineSafeSet_eq_sublevelSet, mem_sublevelSet_iff]
  exact not_le_of_gt twoMachineTheta_trajectory_init3_eight_gt_one

/-- `twoMachineInit3` does not belong to the safe domain of attraction
`safeDOA twoMachineStep twoMachineSafeSet` of the two-machine power system. -/
theorem twoMachineInit3_notMem_safeDOA :
    twoMachineInit3 ∉ safeDOA twoMachineStep twoMachineSafeSet := by
  intro hmem
  exact trajectory_twoMachineInit3_eight_notMem_safeSet ((mem_safeDOA_iff.mp hmem).1 8)

/-- Forward rollout evaluation `evalVkAlgo` at $k = 80$ strictly exceeds $1$ on
`twoMachineInit3`. -/
theorem evalVkAlgo_twoMachineInit3_80_gt_one :
    1 < evalVkAlgo twoMachineTheta twoMachineV twoMachineStep 80 twoMachineInit3 := by
  rw [evalVkAlgo_eq_implicitLevel]
  exact twoMachineTheta_trajectory_init3_eight_gt_one.trans_le
    (theta_trajectory_le_implicitLevel (by norm_num : 8 < 80))

/-- Exclusion $x_0^{(3)} \notin \mathcal{V}_{80}$ certified by the $80$-step safe region of
attraction `iterativeSafeROA` of the two-machine power system. -/
theorem twoMachineInit3_notMem_iterativeSafeROA_80 :
    twoMachineInit3 ∉
      iterativeSafeROA twoMachineStep twoMachineSafeSet (sublevelSet twoMachineV 1) 80 := by
  rw [iterativeSafeROA_eq_sublevelSet twoMachineSafeSet_eq_sublevelSet rfl 80,
    mem_sublevelSet_iff, ← evalVkAlgo_eq_implicitLevel]
  exact not_le_of_gt evalVkAlgo_twoMachineInit3_80_gt_one

/-! ### Four-Dimensional Controlled Cart-Pole Synthesis (`n = 4`) -/

/-- Exact identification of `jacobianAtZero cartPoleClosedLoop` with `cartPoleJacobian`. -/
theorem jacobianAtZero_cartPoleClosedLoop :
    jacobianAtZero cartPoleClosedLoop = cartPoleJacobian :=
  jacobianAtZero_eq_of_hasFDerivAt hasFDerivAt_cartPoleClosedLoop_zero

/-- All complex eigenvalues of `jacobianAtZero cartPoleClosedLoop` lie strictly inside the open
unit disk. -/
theorem hasUnitDiskSpectrum_jacobianAtZero_cartPoleClosedLoop :
    HasUnitDiskSpectrum (jacobianAtZero cartPoleClosedLoop) := by
  rw [jacobianAtZero_cartPoleClosedLoop]
  exact hasUnitDiskSpectrum_cartPoleJacobian

/-- The origin lies in the topological interior of the safe domain of attraction
`safeDOA cartPoleClosedLoop cartPoleSafeSet` of the closed-loop cart-pole system. -/
theorem zero_mem_interior_safeDOA_cartPole :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior (safeDOA cartPoleClosedLoop cartPoleSafeSet) :=
  zero_mem_interior_safeDOA_of_smooth_unitDiskSpectrum cartPoleClosedLoop_zero
    zero_mem_interior_cartPoleSafeSet contDiff_cartPoleClosedLoop
    hasUnitDiskSpectrum_jacobianAtZero_cartPoleClosedLoop

/-- Every initial state in `safeDOA cartPoleClosedLoop cartPoleSafeSet` generates a closed-loop
cart-pole trajectory that satisfies the state box constraint
$[-R_{\tilde{\mathcal{X}}}, R_{\tilde{\mathcal{X}}}]$ and linear feedback input constraint
$K x_j \in [-1, 1]$ at every step $j \in \mathbb{N}$ while converging asymptotically to $0_4$. -/
theorem mem_safeDOA_cartPole_imp_state_and_input_constraints
    {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ safeDOA cartPoleClosedLoop cartPoleSafeSet) :
    (∀ j, trajectory cartPoleClosedLoop x j ∈ hyperRect (-cartPoleRadius) cartPoleRadius) ∧
      (∀ j, matVec cartPoleGain (trajectory cartPoleClosedLoop x j) ∈
        hyperRect (-onesVec 1) (onesVec 1)) ∧
      Filter.Tendsto (trajectory cartPoleClosedLoop x) Filter.atTop (nhds 0) := by
  let fOpen : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 4) :=
    fun z u ↦ cartPoleOpenLoop z (u.ofLp 0)
  have hf_eq : (fun z ↦ fOpen z (matVec cartPoleGain z)) = cartPoleClosedLoop := by
    funext z
    rw [cartPoleClosedLoop_def, ← ofLp_matVec]
  have hsafe_eq :
      cartPoleSafeSet = sublevelSet (closedLoopTheta cartPoleGain cartPoleRadius) 1 := by
    rw [cartPoleSafeSet_def]
    congr 1
    funext z
    exact cartPoleTheta_def z
  have hx' : x ∈ safeDOA (fun z ↦ fOpen z (matVec cartPoleGain z))
      (sublevelSet (closedLoopTheta cartPoleGain cartPoleRadius) 1) := by
    rwa [hf_eq, ← hsafe_eq]
  simpa only [hf_eq] using
    mem_safeDOA_closedLoop_imp_state_and_input_constraints fOpen cartPoleGain
      cartPoleRadius_pos hx'

/-- **End-to-end implicit safe region-of-attraction and closed-loop constraint synthesis for the
four-dimensional cart-pole system**: for $Q = I_4$, there exist a positive-definite Lyapunov matrix
$P$ solving $(Df(0))^\intercal P Df(0) - P = -I_4$ and a threshold $c > 0$ whose normalized
quadratic level function $v(x) = (x^\intercal P x) / c$ generates an initial safe region of
attraction $V = \Psi(v, 1)$ and a monotonic sequence of implicit safe regions of attraction
exhausting `safeDOA cartPoleClosedLoop cartPoleSafeSet`, with exact pointwise evaluation via
`evalVkAlgo`, such that every state in any iterate $\mathcal{V}_k$ keeps all closed-loop states in
$[-R_{\tilde{\mathcal{X}}}, R_{\tilde{\mathcal{X}}}]$ and all feedback inputs in $[-1, 1]$ while
converging to the origin. -/
theorem exists_cartPole_implicit_safeROA_sequence :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ),
      P.PosDef ∧
      (jacobianAtZero cartPoleClosedLoop)ᵀ * P * jacobianAtZero cartPoleClosedLoop - P =
        -(1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      0 < c ∧
      let v := ellipsoidalLyapunovNorm P c
      let V := sublevelSet v 1
      IsSafeROA cartPoleClosedLoop cartPoleSafeSet V ∧
        (∀ k, IsSafeROA cartPoleClosedLoop cartPoleSafeSet
          (iterativeSafeROA cartPoleClosedLoop cartPoleSafeSet V k)) ∧
        (∀ k, iterativeSafeROA cartPoleClosedLoop cartPoleSafeSet V k ⊆
          iterativeSafeROA cartPoleClosedLoop cartPoleSafeSet V (k + 1)) ∧
        (⋃ k : ℕ, iterativeSafeROA cartPoleClosedLoop cartPoleSafeSet V k) =
          safeDOA cartPoleClosedLoop cartPoleSafeSet ∧
        (∀ k, iterativeSafeROA cartPoleClosedLoop cartPoleSafeSet V k =
          sublevelSet (implicitLevel cartPoleTheta v cartPoleClosedLoop k) 1) ∧
        (∀ k x, evalVkAlgo cartPoleTheta v cartPoleClosedLoop k x =
          implicitLevel cartPoleTheta v cartPoleClosedLoop k x) ∧
        (∀ k, ∀ x ∈ iterativeSafeROA cartPoleClosedLoop cartPoleSafeSet V k,
          (∀ j, trajectory cartPoleClosedLoop x j ∈
            hyperRect (-cartPoleRadius) cartPoleRadius) ∧
            (∀ j, matVec cartPoleGain (trajectory cartPoleClosedLoop x j) ∈
              hyperRect (-onesVec 1) (onesVec 1)) ∧
            Filter.Tendsto (trajectory cartPoleClosedLoop x) Filter.atTop (nhds 0)) := by
  rcases exists_implicit_iterativeSafeROA_of_smooth cartPoleClosedLoop_zero
      cartPoleSafeSet_def zero_mem_interior_cartPoleSafeSet
      contDiff_cartPoleClosedLoop hasUnitDiskSpectrum_jacobianAtZero_cartPoleClosedLoop
      1 Matrix.PosDef.one with
    ⟨P, c, hP, hlyap, hc_pos, hROA, hiter_roa, hmono, hiUnion, hsub, heval⟩
  refine ⟨P, c, hP, hlyap, hc_pos, hROA, hiter_roa, hmono, hiUnion, hsub, heval, ?_⟩
  intro k x hx
  exact mem_safeDOA_cartPole_imp_state_and_input_constraints ((hiter_roa k).subset_safeDOA hx)

end Papers.arxiv_2409_10657
