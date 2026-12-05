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

public import Papers.arxiv_2408_01684.PowerFeasibilityAndBounds

/-!
# Algorithm 1 Monotonicity, Objective Convergence, Termination, and Complexity

This module formalizes Section IV.A.5 (Algorithm 1) of `arXiv:2408.01684v1`:
general four-block coordinate descent monotonicity and finite-time $\epsilon$-stopping, concrete
realized Algorithm 1 sequences (`IsSimWmmseAlgoSeq`) for both repaired Armijo-Goldstein projected
gradient descent and exact $(\mathcal{P}2.2)$ phase-shift updates, objective convergence to a
limit bounded by `simMimoRateUpperBound`, and computational complexity scaling, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2408_01684.bcd_step_le`, `Papers.arxiv_2408_01684.bcd_iterate_monotone`,
  `Papers.arxiv_2408_01684.bcd_iterate_tendsto`,
  `Papers.arxiv_2408_01684.bcd_increment_tendsto_zero`,
  `Papers.arxiv_2408_01684.bcd_stopping_criterion_reached`: general four-block BCD monotone
  convergence and stopping criterion lemmas.
* `Papers.arxiv_2408_01684.weightedWmmseObj_le_userOptCombining`,
  `Papers.arxiv_2408_01684.weightedWmmseObj_le_userOptWeight`,
  `Papers.arxiv_2408_01684.exists_isMinOn_phaseSubproblemSumObj_torus`: single-block WMMSE
  optimality and compact torus minimizer existence for $(\mathcal{P}2.2)$.
* `Papers.arxiv_2408_01684.IsSimWmmseAlgoSeq`,
  `Papers.arxiv_2408_01684.IsSimWmmseAlgoSeq.monotone`,
  `Papers.arxiv_2408_01684.IsSimWmmseAlgoSeq.tendsto`,
  `Papers.arxiv_2408_01684.IsSimWmmseAlgoSeq.increment_tendsto_zero`,
  `Papers.arxiv_2408_01684.IsSimWmmseAlgoSeq.stopping_criterion_reached`,
  `Papers.arxiv_2408_01684.exists_simWmmseAlgoSeq_armijo`,
  `Papers.arxiv_2408_01684.exists_simWmmseAlgoSeq_exact`: concrete Algorithm 1 iterate
  sequences and objective convergence guarantees.
* `Papers.arxiv_2408_01684.bcdComplexityTerm`, `Papers.arxiv_2408_01684.bcdComplexityTerm_def`,
  `Papers.arxiv_2408_01684.bcdComplexityTerm_add_decomp`,
  `Papers.arxiv_2408_01684.bcdComplexityTerm_eq_km`,
  `Papers.arxiv_2408_01684.bcdComplexityTerm_pos`,
  `Papers.arxiv_2408_01684.bcdComplexityTerm_mono`: complexity scaling
  $I_{\mathrm{BCD}} K (M_{\mathrm{BS}}^3 + L (N^2 + M^2))$.

## Source correspondence

* Section IV.A.5, Algorithm 1, lines 326–343: `IsSimWmmseAlgoSeq`,
  `exists_simWmmseAlgoSeq_armijo`, `exists_simWmmseAlgoSeq_exact`, `IsSimWmmseAlgoSeq.monotone`,
  `IsSimWmmseAlgoSeq.tendsto`, `IsSimWmmseAlgoSeq.stopping_criterion_reached`,
  `bcdComplexityTerm`.
-/

public section

namespace Papers.arxiv_2408_01684

open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### General Four-Block Monotonicity and Concrete Algorithm 1 Sequences -/

/-- One full four-block BCD sweep is non-decreasing whenever each block update is non-decreasing. -/
theorem bcd_step_le {αU αZ αP αΦ : Type*} (J : αU → αZ → αP → αΦ → ℝ)
    (u : ℕ → αU) (z : ℕ → αZ) (p : ℕ → αP) (φ : ℕ → αΦ)
    (hU : ∀ t, J (u t) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z t) (p t) (φ t))
    (hZ : ∀ t, J (u (t + 1)) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p t) (φ t))
    (hP : ∀ t, J (u (t + 1)) (z (t + 1)) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t))
    (hΦ : ∀ t, J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t) ≤
      J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1))) (t : ℕ) :
    J (u t) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1)) :=
  (hU t).trans ((hZ t).trans ((hP t).trans (hΦ t)))

/-- Monotonicity of a four-block BCD objective sequence. -/
theorem bcd_iterate_monotone {αU αZ αP αΦ : Type*} (J : αU → αZ → αP → αΦ → ℝ)
    (u : ℕ → αU) (z : ℕ → αZ) (p : ℕ → αP) (φ : ℕ → αΦ)
    (hU : ∀ t, J (u t) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z t) (p t) (φ t))
    (hZ : ∀ t, J (u (t + 1)) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p t) (φ t))
    (hP : ∀ t, J (u (t + 1)) (z (t + 1)) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t))
    (hΦ : ∀ t, J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t) ≤
      J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1))) :
    Monotone (fun t ↦ J (u t) (z t) (p t) (φ t)) :=
  monotone_nat_of_le_succ (bcd_step_le J u z p φ hU hZ hP hΦ)

/-- Convergence of an upper-bounded monotone four-block BCD objective sequence. -/
theorem bcd_iterate_tendsto {αU αZ αP αΦ : Type*} (J : αU → αZ → αP → αΦ → ℝ)
    (u : ℕ → αU) (z : ℕ → αZ) (p : ℕ → αP) (φ : ℕ → αΦ)
    (hU : ∀ t, J (u t) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z t) (p t) (φ t))
    (hZ : ∀ t, J (u (t + 1)) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p t) (φ t))
    (hP : ∀ t, J (u (t + 1)) (z (t + 1)) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t))
    (hΦ : ∀ t, J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t) ≤
      J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1)))
    {B : ℝ} (hB : ∀ t, J (u t) (z t) (p t) (φ t) ≤ B) :
    ∃ J_star : ℝ,
      Filter.Tendsto (fun t ↦ J (u t) (z t) (p t) (φ t)) Filter.atTop (nhds J_star) :=
  ⟨⨆ t, J (u t) (z t) (p t) (φ t),
    tendsto_atTop_ciSup (bcd_iterate_monotone J u z p φ hU hZ hP hΦ)
      ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩⟩

/-- Vanishing of successive increments of an upper-bounded monotone four-block BCD sequence. -/
theorem bcd_increment_tendsto_zero {αU αZ αP αΦ : Type*} (J : αU → αZ → αP → αΦ → ℝ)
    (u : ℕ → αU) (z : ℕ → αZ) (p : ℕ → αP) (φ : ℕ → αΦ)
    (hU : ∀ t, J (u t) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z t) (p t) (φ t))
    (hZ : ∀ t, J (u (t + 1)) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p t) (φ t))
    (hP : ∀ t, J (u (t + 1)) (z (t + 1)) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t))
    (hΦ : ∀ t, J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t) ≤
      J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1)))
    {B : ℝ} (hB : ∀ t, J (u t) (z t) (p t) (φ t) ≤ B) :
    Filter.Tendsto
      (fun t ↦ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1)) - J (u t) (z t) (p t) (φ t))
      Filter.atTop (nhds 0) := by
  obtain ⟨J_star, hJ⟩ := bcd_iterate_tendsto J u z p φ hU hZ hP hΦ hB
  have hshift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hJ
  simpa only [sub_self] using hshift.sub hJ

/-- Finite-time $\epsilon$-stopping criterion for an upper-bounded monotone four-block BCD
sequence. -/
theorem bcd_stopping_criterion_reached {αU αZ αP αΦ : Type*} (J : αU → αZ → αP → αΦ → ℝ)
    (u : ℕ → αU) (z : ℕ → αZ) (p : ℕ → αP) (φ : ℕ → αΦ)
    (hU : ∀ t, J (u t) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z t) (p t) (φ t))
    (hZ : ∀ t, J (u (t + 1)) (z t) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p t) (φ t))
    (hP : ∀ t, J (u (t + 1)) (z (t + 1)) (p t) (φ t) ≤ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t))
    (hΦ : ∀ t, J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ t) ≤
      J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1)))
    {B : ℝ} (hB : ∀ t, J (u t) (z t) (p t) (φ t) ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ,
      0 ≤ J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1)) - J (u t) (z t) (p t) (φ t) ∧
      J (u (t + 1)) (z (t + 1)) (p (t + 1)) (φ (t + 1)) - J (u t) (z t) (p t) (φ t) < ε := by
  have hinc := bcd_increment_tendsto_zero J u z p φ hU hZ hP hΦ hB
  obtain ⟨t, ht⟩ := (hinc.eventually (gt_mem_nhds hε)).exists
  exact ⟨t, sub_nonneg.mpr (bcd_step_le J u z p φ hU hZ hP hΦ t), ht⟩

/-- Step 3 (Eq. (19)): updating $\mathbf{U}$ to `userOptCombining` improves `weightedWmmseObj`. -/
theorem weightedWmmseObj_le_userOptCombining {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k) {Z : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hZ : ∀ k, (Z k).PosDef) (U : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    weightedWmmseObj η H G W1 P σ Z U ≤
      weightedWmmseObj η H G W1 P σ Z (userOptCombining H G W1 P σ) := by
  rw [weightedWmmseObj_def, weightedWmmseObj_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hη k)
  rw [userWmmseObj_def, userWmmseObj_def, wmmseUserObjFromCov_def, wmmseUserObjFromCov_def,
    userOptCombining_def]
  have htr := trace_mul_optMseFromCov_le (posDef_interferenceNoiseCov (H k) G W1 P k hσ)
    (hZ k) (effectiveUserChannel (H k) G (W1 k) (P k)) (U k)
  rw [optMseFromCov_def] at htr
  linarith

/-- Step 4 (Eq. (20)): updating $\mathbf{Z}$ to `userOptWeight` at $\mathbf{U}^{\mathrm{opt}}$
achieves the exact weighted sum rate and dominates any $\mathbf{Z} \succ \mathbf{0}$. -/
theorem weightedWmmseObj_le_userOptWeight {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k) {Z : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hZ : ∀ k, (Z k).PosDef) :
    weightedWmmseObj η H G W1 P σ Z (userOptCombining H G W1 P σ) ≤
      weightedWmmseObj η H G W1 P σ (userOptWeight H G W1 P σ)
        (userOptCombining H G W1 P σ) := by
  have hmax := weightedWmmseObj_max_eq_weightedSumRate η H G W1 P hσ hη
  rw [hmax.2.2]
  exact hmax.1 Z (userOptCombining H G W1 P σ) hZ

/-- Continuity of the cascaded wave-domain SIM matrix `simChain m Φ W` with respect to the
phase-shift vector tuple $\mathbf{\Phi}$. -/
theorem continuous_simChain {N : ℕ} (m : ℕ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ) :
    Continuous fun Φ : Fin (m + 1) → Fin N → ℂ ↦ simChain m Φ W := by
  induction m with
  | zero =>
      rw [show (fun Φ : Fin 1 → Fin N → ℂ ↦ simChain 0 Φ W) =
          fun Φ ↦ Matrix.diagonal (Φ 0) from funext fun Φ ↦ by
        rw [simChain_zero, phaseShiftMatrix_def]]
      exact Continuous.matrix_diagonal (continuous_apply (0 : Fin 1))
  | succ m ih =>
      have h1 : Continuous fun Φ : Fin (m + 2) → Fin N → ℂ ↦
          phaseShiftMatrix (Φ (Fin.last (m + 1))) := by
        rw [show (fun Φ : Fin (m + 2) → Fin N → ℂ ↦ phaseShiftMatrix (Φ (Fin.last (m + 1)))) =
            fun Φ ↦ Matrix.diagonal (Φ (Fin.last (m + 1))) from
          funext fun Φ ↦ phaseShiftMatrix_def _]
        exact Continuous.matrix_diagonal (continuous_apply (Fin.last (m + 1)))
      have h2 : Continuous fun Φ : Fin (m + 2) → Fin N → ℂ ↦
          simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) :=
        (ih (W ∘ Fin.castSucc)).comp (continuous_pi fun j ↦ continuous_apply (Fin.castSucc j))
      rw [show (fun Φ : Fin (m + 2) → Fin N → ℂ ↦ simChain (m + 1) Φ W) =
          fun Φ ↦ (phaseShiftMatrix (Φ (Fin.last (m + 1))) * W (Fin.last m)) *
            simChain m (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) from
        funext fun Φ ↦ simChain_succ m Φ W]
      exact (h1.matrix_mul continuous_const).matrix_mul h2

/-- Exact $(\mathcal{P}2.2)$ phase-shift minimizer existence on the compact product unit torus
$\prod_{l=1}^L \Phi_l$. -/
theorem exists_isMinOn_phaseSubproblemSumObj_torus {K N m : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (W : Fin m → Matrix (Fin N) (Fin N) ℂ) :
    ∃ Φ_opt ∈ Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N),
      IsMinOn (fun Φ ↦ phaseSubproblemSumObj C D E (simChain m Φ W))
        (Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N)) Φ_opt := by
  have hcompact : IsCompact (Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N)) :=
    isCompact_univ_pi fun _ ↦ isCompact_unitModulusTorus N
  have hne : (Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N)).Nonempty :=
    ⟨fun _ _ ↦ 1, fun _ _ ↦
      (mem_unitModulusTorus_iff _).mpr ((isUnitModulus_iff _).mpr fun _ ↦ by simp)⟩
  have hchain : Continuous fun Φ : Fin (m + 1) → Fin N → ℂ ↦ simChain m Φ W :=
    continuous_simChain m W
  have hobj : Continuous fun Φ : Fin (m + 1) → Fin N → ℂ ↦
      phaseSubproblemSumObj C D E (simChain m Φ W) := by
    rw [show (fun Φ : Fin (m + 1) → Fin N → ℂ ↦ phaseSubproblemSumObj C D E (simChain m Φ W)) =
        fun Φ ↦ ∑ k : Fin K,
          ((((simChain m Φ W)ᴴ * C k * simChain m Φ W * D).trace).re -
            2 * ((E k * simChain m Φ W).trace).re) from
      funext fun Φ ↦ by simp only [phaseSubproblemSumObj_def, phaseSubproblemUserObj_def]]
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    have hq : Continuous fun Φ : Fin (m + 1) → Fin N → ℂ ↦
        (((simChain m Φ W)ᴴ * C k * simChain m Φ W * D).trace).re :=
      Complex.continuous_re.comp
        ((((hchain.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
          hchain).matrix_mul continuous_const).matrix_trace)
    have hl : Continuous fun Φ : Fin (m + 1) → Fin N → ℂ ↦
        2 * ((E k * simChain m Φ W).trace).re :=
      continuous_const.mul (Complex.continuous_re.comp
        ((continuous_const.matrix_mul hchain).matrix_trace))
    exact hq.sub hl
  exact hcompact.exists_isMinOn hne hobj.continuousOn

/-- Concrete Algorithm 1 four-block sequence predicate over a feasible power
set `S_P` (such as `powerFeasibleSet`, `diagPowerFeasibleSet`, or `nonnegDiagPowerFeasibleSet`).
At each outer iteration, $\mathbf{U}$ uses Eq. (19), $\mathbf{Z}$ uses Eq. (20), $\mathbf{P}$
solves $(\mathcal{P}2.1)$, and $\mathbf{\Phi}$ takes a feasible non-decreasing update on the
unit torus. -/
structure IsSimWmmseAlgoSeq {K M N m : ℕ} (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ : ℝ) (U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Φ : ℕ → Fin (m + 1) → Fin N → ℂ) : Prop where
  init_P : P 0 ∈ S_P
  init_Phi : ∀ l, IsUnitModulus (Φ 0 l)
  init_Z : ∀ k, (Z 0 k).PosDef
  step_U : ∀ t, U (t + 1) = userOptCombining H (simChain m (Φ t) W) W1 (P t) σ
  step_Z : ∀ t, Z (t + 1) = userOptWeight H (simChain m (Φ t) W) W1 (P t) σ
  step_P_mem : ∀ t, P (t + 1) ∈ S_P
  step_P_min : ∀ t,
    IsMinOn (powerSubproblemObj
      (fun i ↦ powerQuadMatrixUser η (Z (t + 1)) (U (t + 1)) H (simChain m (Φ t) W) (W1 i))
      (fun i ↦ powerLinMatrix (η i) (Z (t + 1) i) (U (t + 1) i) (H i)
        (simChain m (Φ t) W) (W1 i)))
      S_P (P (t + 1))
  step_Phi_mem : ∀ t l, IsUnitModulus (Φ (t + 1) l)
  step_Phi_le : ∀ t,
    weightedWmmseObj η H (simChain m (Φ t) W) W1 (P (t + 1)) σ (Z (t + 1)) (U (t + 1)) ≤
      weightedWmmseObj η H (simChain m (Φ (t + 1)) W) W1 (P (t + 1)) σ (Z (t + 1)) (U (t + 1))

/-- Every iterate $\mathbf{Z}^{(t)}_k$ of an Algorithm 1 sequence is strictly positive definite. -/
theorem IsSimWmmseAlgoSeq.posDef_Z {K M N m : ℕ} {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ}
    {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (hσ : 0 < σ) (t : ℕ) (k : Fin K) :
    (Z t k).PosDef := by
  cases t with
  | zero => exact hseq.init_Z k
  | succ t => rw [hseq.step_Z t]; exact posDef_userOptWeight H _ W1 (P t) hσ k

/-- Every iterate $\mathbf{P}^{(t)}$ of an Algorithm 1 sequence belongs to `S_P`. -/
theorem IsSimWmmseAlgoSeq.mem_P {K M N m : ℕ} {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ}
    {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (t : ℕ) : P t ∈ S_P := by
  cases t with | zero => exact hseq.init_P | succ t => exact hseq.step_P_mem t

/-- Every iterate $\mathbf{\Phi}^{(t)}$ of an Algorithm 1 sequence satisfies unit modulus. -/
theorem IsSimWmmseAlgoSeq.unitModulus_Phi {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {η : Fin K → ℝ}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ : ℝ}
    {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (t : ℕ) (l : Fin (m + 1)) :
    IsUnitModulus (Φ t l) := by
  cases t with | zero => exact hseq.init_Phi l | succ t => exact hseq.step_Phi_mem t l

/-- Monotonicity of `weightedWmmseObj` along any Algorithm 1 iterate sequence. -/
theorem IsSimWmmseAlgoSeq.monotone {K M N m : ℕ} {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ}
    {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k) :
    Monotone (fun t ↦ weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t)) := by
  let J : (Fin K → Matrix (Fin M) (Fin M) ℂ) → (Fin K → Matrix (Fin M) (Fin M) ℂ) →
      (Fin K → Matrix (Fin M) (Fin M) ℂ) → (Fin (m + 1) → Fin N → ℂ) → ℝ :=
    fun u z p φ ↦ weightedWmmseObj η H (simChain m φ W) W1 p σ z u
  refine bcd_iterate_monotone J U Z P Φ ?_ ?_ ?_ hseq.step_Phi_le
  · intro t
    rw [show U (t + 1) = userOptCombining H (simChain m (Φ t) W) W1 (P t) σ from hseq.step_U t]
    exact weightedWmmseObj_le_userOptCombining η H _ W1 (P t) hσ hη (hseq.posDef_Z hσ t) (U t)
  · intro t
    rw [show U (t + 1) = userOptCombining H (simChain m (Φ t) W) W1 (P t) σ from hseq.step_U t,
      show Z (t + 1) = userOptWeight H (simChain m (Φ t) W) W1 (P t) σ from hseq.step_Z t]
    exact weightedWmmseObj_le_userOptWeight η H _ W1 (P t) hσ hη (hseq.posDef_Z hσ t)
  · intro t
    have hmax := (isMaxOn_weightedWmmseObj_P_iff_isMinOn_powerSubproblemObj η H
      (simChain m (Φ t) W) W1 σ (Z (t + 1)) (U (t + 1))
      (fun k ↦ (hseq.posDef_Z hσ (t + 1) k).isHermitian) S_P (P (t + 1))).mpr (hseq.step_P_min t)
    exact hmax (hseq.mem_P t)

/-- Unconditional capacity-ceiling bound along any Algorithm 1 iterate sequence. -/
theorem IsSimWmmseAlgoSeq.le_rateUpperBound {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {η : Fin K → ℝ}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ P_max : ℝ}
    {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    (hSP : S_P ⊆ powerFeasibleSet K M P_max) (t : ℕ) :
    weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t) ≤
      simMimoRateUpperBound η H W W1 σ P_max :=
  weightedWmmseObj_le_simMimoRateUpperBound η H (Φ t) W W1 (P t) (Z t) (U t) hσ hη
    (hseq.posDef_Z hσ t) (hseq.unitModulus_Phi t)
    ((mem_powerFeasibleSet_iff (P t) P_max).mp (hSP (hseq.mem_P t)))

/-- Convergence of the objective sequence of Algorithm 1 bounded by `simMimoRateUpperBound`. -/
theorem IsSimWmmseAlgoSeq.tendsto {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {η : Fin K → ℝ}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ P_max : ℝ}
    {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    (hSP : S_P ⊆ powerFeasibleSet K M P_max) :
    ∃ J_star : ℝ, J_star ≤ simMimoRateUpperBound η H W W1 σ P_max ∧
      Filter.Tendsto
        (fun t ↦ weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t))
        Filter.atTop (nhds J_star) := by
  let f : ℕ → ℝ := fun t ↦ weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t)
  have hmono : Monotone f := hseq.monotone hσ hη
  have hbdd : BddAbove (Set.range f) :=
    ⟨simMimoRateUpperBound η H W W1 σ P_max, by
      rintro _ ⟨t, rfl⟩; exact hseq.le_rateUpperBound hσ hη hSP t⟩
  exact ⟨⨆ t, f t, ciSup_le fun t ↦ hseq.le_rateUpperBound hσ hη hSP t,
    tendsto_atTop_ciSup hmono hbdd⟩

/-- Vanishing of successive objective increments along any Algorithm 1 iterate sequence. -/
theorem IsSimWmmseAlgoSeq.increment_tendsto_zero {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {η : Fin K → ℝ}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ P_max : ℝ}
    {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    (hSP : S_P ⊆ powerFeasibleSet K M P_max) :
    Filter.Tendsto
      (fun t ↦ weightedWmmseObj η H (simChain m (Φ (t + 1)) W) W1 (P (t + 1)) σ
          (Z (t + 1)) (U (t + 1)) -
        weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t))
      Filter.atTop (nhds 0) := by
  obtain ⟨_, _, hJ⟩ := hseq.tendsto hσ hη hSP
  simpa only [sub_self] using ((Filter.tendsto_add_atTop_iff_nat 1).mpr hJ).sub hJ

/-- Finite-time $\epsilon$-stopping termination of Algorithm 1 for any $\epsilon > 0$. -/
theorem IsSimWmmseAlgoSeq.stopping_criterion_reached {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {η : Fin K → ℝ}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ P_max : ℝ}
    {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ) (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    (hSP : S_P ⊆ powerFeasibleSet K M P_max) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ,
      0 ≤ weightedWmmseObj η H (simChain m (Φ (t + 1)) W) W1 (P (t + 1)) σ
            (Z (t + 1)) (U (t + 1)) -
          weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t) ∧
      weightedWmmseObj η H (simChain m (Φ (t + 1)) W) W1 (P (t + 1)) σ
            (Z (t + 1)) (U (t + 1)) -
          weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t) < ε := by
  have hinc := hseq.increment_tendsto_zero hσ hη hSP
  obtain ⟨t, ht⟩ := (hinc.eventually (gt_mem_nhds hε)).exists
  exact ⟨t, sub_nonneg.mpr (hseq.monotone hσ hη (Nat.le_succ t)), ht⟩

private structure SimAlgoState {K M N m : ℕ}
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)) where
  U : Fin K → Matrix (Fin M) (Fin M) ℂ
  Z : Fin K → Matrix (Fin M) (Fin M) ℂ
  P : Fin K → Matrix (Fin M) (Fin M) ℂ
  Φ : Fin (m + 1) → Fin N → ℂ
  hZ : ∀ k, (Z k).PosDef
  hP : P ∈ S_P
  hPhi : ∀ l, IsUnitModulus (Φ l)

/-- Existence of a realized Algorithm 1 sequence using repaired Armijo projected gradient descent
phase updates `projDescentStep` along any layer schedule `l_seq`. -/
theorem exists_simWmmseAlgoSeq_armijo {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} (hSP_compact : IsCompact S_P)
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ T_i κ_bar : ℝ} (hσ : 0 < σ) (hT : 0 < T_i) (hκ₁ : 0 < κ_bar) (hκ₂ : κ_bar < 1)
    (l_seq : ℕ → Fin (m + 1)) {P₀ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {Φ₀ : Fin (m + 1) → Fin N → ℂ} (hP₀ : P₀ ∈ S_P) (hΦ₀ : ∀ l, IsUnitModulus (Φ₀ l)) :
    ∃ U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ, ∃ Φ : ℕ → Fin (m + 1) → Fin N → ℂ,
      U 0 = 0 ∧ Z 0 = 1 ∧ P 0 = P₀ ∧ Φ 0 = Φ₀ ∧ IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ ∧
      (∀ t : ℕ, ∃ m_t : ℕ, 1 ≤ m_t ∧
        let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U (t + 1) k) (Z (t + 1) k)
        let D := phaseQuadRightMatrix W1 (P (t + 1))
        let E := fun k ↦
          phaseLinMatrix (η k) (W1 k) (P (t + 1) k) (Z (t + 1) k) (U (t + 1) k) (H k)
        let R_l := simLeftFactor m (Φ t) W (l_seq t)
        let J_l := simRightFactor m (Φ t) W (l_seq t)
        let grad := lemmaGradientSumRepaired C D E R_l J_l (Φ t (l_seq t))
        armijoDescentCondition (layerPhaseObjSum C D E R_l J_l) grad (Φ t (l_seq t))
          T_i κ_bar m_t ∧
        Φ (t + 1) = Function.update (Φ t) (l_seq t)
          (projDescentStep (Φ t (l_seq t)) grad (T_i * κ_bar ^ m_t))) := by
  classical
  let s₀ : SimAlgoState (K := K) (M := M) (N := N) (m := m) S_P :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, P₀, Φ₀, fun _ ↦ Matrix.PosDef.one, hP₀, hΦ₀⟩
  let nextState (t : ℕ) (s : SimAlgoState (K := K) (M := M) (N := N) (m := m) S_P) :
      SimAlgoState S_P :=
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    have hZ₁ : ∀ k, (Z₁ k).PosDef := fun k ↦ posDef_userOptWeight H G_cur W1 s.P hσ k
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    let hP_ex := hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn
    let P₁ := Classical.choose hP_ex
    have hP₁ : P₁ ∈ S_P := (Classical.choose_spec hP_ex).1
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k)
    let D := phaseQuadRightMatrix W1 P₁
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P₁ k) (Z₁ k) (U₁ k) (H k)
    let R_l := simLeftFactor m s.Φ W (l_seq t)
    let J_l := simRightFactor m s.Φ W (l_seq t)
    have hC : ∀ k, (C k).IsHermitian := fun k ↦
      isHermitian_phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k) (hZ₁ k).isHermitian
    have hD : D.IsHermitian := isHermitian_phaseQuadRightMatrix W1 P₁
    let harm_ex := exists_armijoDescent_backtracking C D E R_l J_l (s.Φ (l_seq t)) hC hD
      hT hκ₁ hκ₂
    let m_i := Classical.choose harm_ex
    let grad := lemmaGradientSumRepaired C D E R_l J_l (s.Φ (l_seq t))
    let φ_next := projDescentStep (s.Φ (l_seq t)) grad (T_i * κ_bar ^ m_i)
    let Φ₁ := Function.update s.Φ (l_seq t) φ_next
    have hΦ₁ : ∀ l, IsUnitModulus (Φ₁ l) := fun l ↦ by
      by_cases hl : l = l_seq t
      · subst hl; simp only [Φ₁, Function.update_self]
        exact (isUnitModulus_iff _).mpr (norm_projDescentStep _ _ _)
      · simp only [Φ₁, Function.update_of_ne hl]; exact s.hPhi l
    ⟨U₁, Z₁, P₁, Φ₁, hZ₁, hP₁, hΦ₁⟩
  let seq : ℕ → SimAlgoState (K := K) (M := M) (N := N) (m := m) S_P :=
    Nat.rec s₀ nextState
  refine ⟨fun t ↦ (seq t).U, fun t ↦ (seq t).Z, fun t ↦ (seq t).P, fun t ↦ (seq t).Φ,
    rfl, rfl, rfl, rfl, ⟨hP₀, hΦ₀, fun _ ↦ Matrix.PosDef.one, fun _ ↦ rfl, fun _ ↦ rfl,
      fun t ↦ (seq (t + 1)).hP, fun t ↦ ?_, fun t l ↦ (seq (t + 1)).hPhi l, fun t ↦ ?_⟩,
    fun t ↦ ?_⟩
  · let s := seq t
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    exact (Classical.choose_spec (hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn)).2
  · let s := seq t
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    have hZ₁ : ∀ k, (Z₁ k).IsHermitian :=
      fun k ↦ (posDef_userOptWeight H G_cur W1 s.P hσ k).isHermitian
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    let P₁ := Classical.choose (hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn)
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k)
    let D := phaseQuadRightMatrix W1 P₁
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P₁ k) (Z₁ k) (U₁ k) (H k)
    let R_l := simLeftFactor m s.Φ W (l_seq t)
    let J_l := simRightFactor m s.Φ W (l_seq t)
    have hC : ∀ k, (C k).IsHermitian := fun k ↦
      isHermitian_phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k) (hZ₁ k)
    have hD : D.IsHermitian := isHermitian_phaseQuadRightMatrix W1 P₁
    let harm_ex := exists_armijoDescent_backtracking C D E R_l J_l (s.Φ (l_seq t)) hC hD
      hT hκ₁ hκ₂
    let m_i := Classical.choose harm_ex
    have hm_arm := (Classical.choose_spec harm_ex).2
    rw [armijoDescentCondition_iff] at hm_arm
    have hμ : 0 < T_i * κ_bar ^ m_i := mul_pos hT (pow_pos hκ₁ m_i)
    exact weightedWmmseObj_le_projDescentStep η H s.Φ W W1 P₁ σ Z₁ U₁ (l_seq t)
      (lemmaGradientSumRepaired C D E R_l J_l (s.Φ (l_seq t))) hZ₁ (s.hPhi (l_seq t)) hμ hm_arm
  · let s := seq t
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    have hZ₁ : ∀ k, (Z₁ k).PosDef := fun k ↦ posDef_userOptWeight H G_cur W1 s.P hσ k
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    let P₁ := Classical.choose (hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn)
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k)
    let D := phaseQuadRightMatrix W1 P₁
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P₁ k) (Z₁ k) (U₁ k) (H k)
    let R_l := simLeftFactor m s.Φ W (l_seq t)
    let J_l := simRightFactor m s.Φ W (l_seq t)
    have hC : ∀ k, (C k).IsHermitian := fun k ↦
      isHermitian_phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k) (hZ₁ k).isHermitian
    have hD : D.IsHermitian := isHermitian_phaseQuadRightMatrix W1 P₁
    let harm_ex := exists_armijoDescent_backtracking C D E R_l J_l (s.Φ (l_seq t)) hC hD
      hT hκ₁ hκ₂
    exact ⟨Classical.choose harm_ex, (Classical.choose_spec harm_ex).1,
      (Classical.choose_spec harm_ex).2, rfl⟩

/-- Existence of an exact four-block cyclic Algorithm 1 sequence where Step 6 solves
$(\mathcal{P}2.2)$ globally on the unit-modulus torus. -/
theorem exists_simWmmseAlgoSeq_exact {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} (hSP_compact : IsCompact S_P)
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) {P₀ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {Φ₀ : Fin (m + 1) → Fin N → ℂ} (hP₀ : P₀ ∈ S_P) (hΦ₀ : ∀ l, IsUnitModulus (Φ₀ l)) :
    ∃ U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ, ∃ Φ : ℕ → Fin (m + 1) → Fin N → ℂ,
      U 0 = 0 ∧ Z 0 = 1 ∧ P 0 = P₀ ∧ Φ 0 = Φ₀ ∧ IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ ∧
      (∀ t, IsMinOn
        (fun Φ' ↦ phaseSubproblemSumObj
          (fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U (t + 1) k) (Z (t + 1) k))
          (phaseQuadRightMatrix W1 (P (t + 1)))
          (fun k ↦ phaseLinMatrix (η k) (W1 k) (P (t + 1) k) (Z (t + 1) k) (U (t + 1) k) (H k))
          (simChain m Φ' W))
        (Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N)) (Φ (t + 1))) := by
  classical
  let s₀ : SimAlgoState (K := K) (M := M) (N := N) (m := m) S_P :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, P₀, Φ₀, fun _ ↦ Matrix.PosDef.one, hP₀, hΦ₀⟩
  let nextState (_ : ℕ) (s : SimAlgoState (K := K) (M := M) (N := N) (m := m) S_P) :
      SimAlgoState S_P :=
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    have hZ₁ : ∀ k, (Z₁ k).PosDef := fun k ↦ posDef_userOptWeight H G_cur W1 s.P hσ k
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    let hP_ex := hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn
    let P₁ := Classical.choose hP_ex
    have hP₁ : P₁ ∈ S_P := (Classical.choose_spec hP_ex).1
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k)
    let D := phaseQuadRightMatrix W1 P₁
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P₁ k) (Z₁ k) (U₁ k) (H k)
    let hPhi_ex := exists_isMinOn_phaseSubproblemSumObj_torus C D E W
    let Φ₁ := Classical.choose hPhi_ex
    have hΦ₁ : ∀ l, IsUnitModulus (Φ₁ l) := fun l ↦
      (mem_unitModulusTorus_iff _).mp ((Classical.choose_spec hPhi_ex).1 l (Set.mem_univ l))
    ⟨U₁, Z₁, P₁, Φ₁, hZ₁, hP₁, hΦ₁⟩
  let seq : ℕ → SimAlgoState (K := K) (M := M) (N := N) (m := m) S_P :=
    Nat.rec s₀ nextState
  refine ⟨fun t ↦ (seq t).U, fun t ↦ (seq t).Z, fun t ↦ (seq t).P, fun t ↦ (seq t).Φ,
    rfl, rfl, rfl, rfl, ⟨hP₀, hΦ₀, fun _ ↦ Matrix.PosDef.one, fun _ ↦ rfl, fun _ ↦ rfl,
      fun t ↦ (seq (t + 1)).hP, fun t ↦ ?_, fun t l ↦ (seq (t + 1)).hPhi l, fun t ↦ ?_⟩,
    fun t ↦ ?_⟩
  · let s := seq t
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    exact (Classical.choose_spec (hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn)).2
  · let s := seq t
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    have hZ₁ : ∀ k, (Z₁ k).IsHermitian :=
      fun k ↦ (posDef_userOptWeight H G_cur W1 s.P hσ k).isHermitian
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    let P₁ := Classical.choose (hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn)
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k)
    let D := phaseQuadRightMatrix W1 P₁
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P₁ k) (Z₁ k) (U₁ k) (H k)
    let hPhi_ex := exists_isMinOn_phaseSubproblemSumObj_torus C D E W
    have hspec := Classical.choose_spec hPhi_ex
    have hle := hspec.2 (fun l _ ↦ (mem_unitModulusTorus_iff _).mpr (s.hPhi l))
    rw [weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H (simChain m s.Φ W) W1 P₁ σ Z₁ U₁
        hZ₁,
      weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H
        (simChain m (Classical.choose hPhi_ex) W) W1 P₁ σ Z₁ U₁ hZ₁]
    exact sub_le_sub_left hle _
  · let s := seq t
    let G_cur := simChain m s.Φ W
    let U₁ := userOptCombining H G_cur W1 s.P σ
    let Z₁ := userOptWeight H G_cur W1 s.P σ
    let A := fun i ↦ powerQuadMatrixUser η Z₁ U₁ H G_cur (W1 i)
    let B := fun i ↦ powerLinMatrix (η i) (Z₁ i) (U₁ i) (H i) G_cur (W1 i)
    let P₁ := Classical.choose (hSP_compact.exists_isMinOn ⟨s.P, s.hP⟩
      (continuous_powerSubproblemObj A B).continuousOn)
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U₁ k) (Z₁ k)
    let D := phaseQuadRightMatrix W1 P₁
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P₁ k) (Z₁ k) (U₁ k) (H k)
    exact (Classical.choose_spec (exists_isMinOn_phaseSubproblemSumObj_torus C D E W)).2

/-! ### Computational Complexity of Algorithm 1 -/

/-- Dominant computational complexity term
$I_{\mathrm{BCD}} K (M_{\mathrm{BS}}^3 + L (N^2 + M^2))$ of the four-block BCD algorithm,
combining the $O(K M_{\mathrm{BS}}^3)$ cost of the transmit power subproblem and the
$O(K L (N^2 + M^2))$ cost of the $L$-layer SIM phase-shift subproblem across $I_{\mathrm{BCD}}$
outer iterations. -/
def bcdComplexityTerm (I_BCD K M_BS L N M : ℕ) : ℕ :=
  I_BCD * K * (M_BS ^ 3 + L * (N ^ 2 + M ^ 2))

/-- Definitional equation for `bcdComplexityTerm`. -/
@[simp, grind =]
theorem bcdComplexityTerm_def (I_BCD K M_BS L N M : ℕ) :
    bcdComplexityTerm I_BCD K M_BS L N M = I_BCD * K * (M_BS ^ 3 + L * (N ^ 2 + M ^ 2)) := by
  rfl

/-- Decomposition of the per-iteration complexity into the power subproblem complexity
$I_{\mathrm{BCD}} K M_{\mathrm{BS}}^3$ and the phase-shift subproblem complexity
$I_{\mathrm{BCD}} K L (N^2 + M^2)$. -/
theorem bcdComplexityTerm_add_decomp (I_BCD K M_BS L N M : ℕ) :
    bcdComplexityTerm I_BCD K M_BS L N M =
      I_BCD * K * M_BS ^ 3 + I_BCD * K * L * (N ^ 2 + M ^ 2) := by
  unfold bcdComplexityTerm; ring

/-- Specialization of `bcdComplexityTerm` under the Section III.A antenna assumption
$M_{\mathrm{BS}} = K M$. -/
theorem bcdComplexityTerm_eq_km (I_BCD K L N M : ℕ) :
    bcdComplexityTerm I_BCD K (K * M) L N M =
      I_BCD * K * ((K * M) ^ 3 + L * (N ^ 2 + M ^ 2)) := by
  unfold bcdComplexityTerm; rfl

/-- Strictly positive computational complexity whenever $I_{\mathrm{BCD}}, K, M_{\mathrm{BS}} >
0$. -/
theorem bcdComplexityTerm_pos {I_BCD K M_BS L N M : ℕ}
    (hI : 0 < I_BCD) (hK : 0 < K) (hM_BS : 0 < M_BS) :
    0 < bcdComplexityTerm I_BCD K M_BS L N M := by
  unfold bcdComplexityTerm
  exact Nat.mul_pos (Nat.mul_pos hI hK) (Nat.add_pos_left (Nat.pow_pos hM_BS) _)

/-- Monotonicity of `bcdComplexityTerm` across all six architectural and algorithmic dimension
parameters. -/
theorem bcdComplexityTerm_mono {I₁ I₂ K₁ K₂ M_BS₁ M_BS₂ L₁ L₂ N₁ N₂ M₁ M₂ : ℕ}
    (hI : I₁ ≤ I₂) (hK : K₁ ≤ K₂) (hM_BS : M_BS₁ ≤ M_BS₂)
    (hL : L₁ ≤ L₂) (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) :
    bcdComplexityTerm I₁ K₁ M_BS₁ L₁ N₁ M₁ ≤ bcdComplexityTerm I₂ K₂ M_BS₂ L₂ N₂ M₂ := by
  unfold bcdComplexityTerm; gcongr

end Papers.arxiv_2408_01684
