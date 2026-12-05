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

public import PaperLib.Optimization.BlockCoordinateDescent.Convergence
public import Papers.arxiv_2408_01684.SmoothWmmseObjective

/-!
# Unconditional Four-Block Convergence and Limiting KKT Stationarity for Algorithm 1

This module proves that every accumulation point $(\mathbf{U}^*, \mathbf{Z}^*, \mathbf{P}^*,
\mathbf{\Phi}^*)$ of any exact four-block cyclic WMMSE Algorithm 1 sequence
converges to a feasible blockwise optimal and Fréchet / Mordukhovich limiting KKT stationary point
of the SIM-aided near-field MIMO problem without any artificial uniqueness or convexity
assumptions on $(\mathbf{P}, \mathbf{\Phi})$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for `arXiv:2408.01684v1`.

## Main declarations

* `Papers.arxiv_2408_01684.IsSimWmmseCyclicBCDSeq`,
  `Papers.arxiv_2408_01684.isSimWmmseCyclicBCDSeq_def`,
  `Papers.arxiv_2408_01684.isSimWmmseCyclicBCDSeq_iff`,
  `Papers.arxiv_2408_01684.isSimWmmseCyclicBCDSeq_of_exactAlgoSeq`,
  `Papers.arxiv_2408_01684.exists_mapClusterPt_isSimWmmseCyclicBCDSeq`: realization of
  Algorithm 1 as a bounded `Optimization.IsCyclicBCDSeq` with guaranteed accumulation points.
* `Papers.arxiv_2408_01684.isBlockwiseMinOn_of_clusterPt_isSimWmmseCyclicBCDSeq`,
  `Papers.arxiv_2408_01684.limitingStationarity_of_clusterPt_isSimWmmseCyclicBCDSeq`,
  `Papers.arxiv_2408_01684.exists_exactAlgoSeq_clusterPt_stationary`: unconditional four-block
  Grippo–Sciandrone blockwise optimality, unconstrained $\mathbf{U}$-gradient vanishing,
  closed-form $(\mathbf{U}^*, \mathbf{Z}^*)$ characterization, and Fréchet / Mordukhovich
  limiting normal-cone KKT stationarity across all four blocks.

## Source correspondence

* Section IV.A.5, Algorithm 1, lines 326–340: *"Algorithm 1 is guaranteed to
  converge to a stationary point."*
-/

public section

namespace Papers.arxiv_2408_01684

open Matrix Filter Set Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### Realization of Exact Algorithm 1 Sequences as Bounded Cyclic BCD Sequences -/

/-- Cyclic four-block coordinate descent predicate for Algorithm 1 on `simBlockSet` with
objective `smoothNegWmmseObj`. -/
def IsSimWmmseCyclicBCDSeq {K M N m : ℕ}
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ P_max : ℝ) (x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i) : Prop :=
  Optimization.IsCyclicBCDSeq (simBlockSet K M N m S_P H W W1 σ P_max)
    (fun z ↦ (smoothNegWmmseObj η H W W1 σ z : EReal)) x

/-- Definitional expansion of `IsSimWmmseCyclicBCDSeq`. -/
theorem isSimWmmseCyclicBCDSeq_def {K M N m : ℕ}
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ P_max : ℝ) (x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i) :
    IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x =
      Optimization.IsCyclicBCDSeq (simBlockSet K M N m S_P H W W1 σ P_max)
        (fun z ↦ (smoothNegWmmseObj η H W W1 σ z : EReal)) x := by
  rfl

/-- Logical characterization of `IsSimWmmseCyclicBCDSeq`. -/
@[simp, grind =]
theorem isSimWmmseCyclicBCDSeq_iff {K M N m : ℕ}
    (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ P_max : ℝ) (x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i) :
    IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x ↔
      Optimization.IsCyclicBCDSeq (simBlockSet K M N m S_P H W W1 σ P_max)
        (fun z ↦ (smoothNegWmmseObj η H W W1 σ z : EReal)) x := by
  rfl

private lemma bcdPrefix_simBlockVec_one {K M N m : ℕ}
    (U₀ Z₀ P₀ : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ₀ : Fin (m + 1) → Fin N → ℂ)
    (U₁ Z₁ P₁ : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ₁ : Fin (m + 1) → Fin N → ℂ) :
    Optimization.bcdPrefix (simBlockVec U₀ Z₀ P₀ Φ₀) (simBlockVec U₁ Z₁ P₁ Φ₁) 1 =
      simBlockVec U₁ Z₀ P₀ Φ₀ := by
  ext j; fin_cases j
  · change _ = simBlockVec U₁ Z₀ P₀ Φ₀ 0; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₀ P₀ Φ₀ 1; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₀ P₀ Φ₀ 2; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₀ P₀ Φ₀ 3; simp [Optimization.bcdPrefix_apply]

private lemma bcdPrefix_simBlockVec_two {K M N m : ℕ}
    (U₀ Z₀ P₀ : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ₀ : Fin (m + 1) → Fin N → ℂ)
    (U₁ Z₁ P₁ : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ₁ : Fin (m + 1) → Fin N → ℂ) :
    Optimization.bcdPrefix (simBlockVec U₀ Z₀ P₀ Φ₀) (simBlockVec U₁ Z₁ P₁ Φ₁) 2 =
      simBlockVec U₁ Z₁ P₀ Φ₀ := by
  ext j; fin_cases j
  · change _ = simBlockVec U₁ Z₁ P₀ Φ₀ 0; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₁ P₀ Φ₀ 1; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₁ P₀ Φ₀ 2; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₁ P₀ Φ₀ 3; simp [Optimization.bcdPrefix_apply]

private lemma bcdPrefix_simBlockVec_three {K M N m : ℕ}
    (U₀ Z₀ P₀ : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ₀ : Fin (m + 1) → Fin N → ℂ)
    (U₁ Z₁ P₁ : Fin K → Matrix (Fin M) (Fin M) ℂ) (Φ₁ : Fin (m + 1) → Fin N → ℂ) :
    Optimization.bcdPrefix (simBlockVec U₀ Z₀ P₀ Φ₀) (simBlockVec U₁ Z₁ P₁ Φ₁) 3 =
      simBlockVec U₁ Z₁ P₁ Φ₀ := by
  ext j; fin_cases j
  · change _ = simBlockVec U₁ Z₁ P₁ Φ₀ 0; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₁ P₁ Φ₀ 1; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₁ P₁ Φ₀ 2; simp [Optimization.bcdPrefix_apply]
  · change _ = simBlockVec U₁ Z₁ P₁ Φ₀ 3; simp [Optimization.bcdPrefix_apply]

private lemma simBlockVec_one_det_ge {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ} {W : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ} {σ P_max : ℝ}
    {U : Fin K → Matrix (Fin M) (Fin M) ℂ} {Z : SimBlockSpace K M N m 1}
    {P : Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : Fin (m + 1) → Fin N → ℂ}
    (hZ : Z ∈ simBlockSet K M N m S_P H W W1 σ P_max 1) (k : Fin K) :
    (1 / 2 : ℝ) ≤ (((simBlockVec U Z P Φ 1) k).det).re := by
  rw [simBlockVec_one]
  exact simBlockSet_det_ge hZ k

/-- An exact four-block Algorithm 1 sequence (`IsSimWmmseAlgoSeq` with exact $(\mathcal{P}2.2)$
updates) satisfies `IsSimWmmseCyclicBCDSeq` whenever $U^{(0)}, Z^{(0)}$ start in the compact
feasible blocks (e.g., $\mathbf{U}^{(0)} = \mathbf{0}$, $\mathbf{Z}^{(0)} = \mathbf{I}$). -/
theorem isSimWmmseCyclicBCDSeq_of_exactAlgoSeq {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    {U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : ℕ → Fin (m + 1) → Fin N → ℂ}
    (hseq : IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ)
    (hU0 : U 0 ∈ simBlockSet K M N m S_P H W W1 σ P_max 0)
    (hZ0 : Z 0 ∈ simBlockSet K M N m S_P H W W1 σ P_max 1)
    (hexact : ∀ t, IsMinOn
      (fun Φ' ↦ phaseSubproblemSumObj
        (fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U (t + 1) k) (Z (t + 1) k))
        (phaseQuadRightMatrix W1 (P (t + 1)))
        (fun k ↦ phaseLinMatrix (η k) (W1 k) (P (t + 1) k) (Z (t + 1) k) (U (t + 1) k) (H k))
        (simChain m Φ' W))
      (Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N)) (Φ (t + 1))) :
    IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max
      (fun t ↦ simBlockVec (U t) (Z t) (P t) (Φ t)) := by
  let X := simBlockSet K M N m S_P H W W1 σ P_max
  let f := smoothNegWmmseObj η H W W1 σ
  let x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i :=
    fun t ↦ simBlockVec (U t) (Z t) (P t) (Φ t)
  have hmem (t : ℕ) : x t ∈ Set.pi Set.univ X := by
    intro i _
    fin_cases i
    · change x t 0 ∈ X 0
      dsimp only [x, X]
      rw [simBlockVec_zero, simBlockSet_zero]
      cases t with
      | zero => simpa only [simBlockSet_zero] using hU0
      | succ t =>
          intro k
          rw [hseq.step_U t]
          exact (norm_userOptCombining_le H (Φ t) W W1 (P t) hσ (hseq.unitModulus_Phi t)
            ((mem_powerFeasibleSet_iff (P t) P_max).mp (hSP_sub (hseq.mem_P t))) k).trans
            (by linarith)
    · change x t 1 ∈ X 1
      dsimp only [x, X]
      rw [simBlockVec_one, simBlockSet_one]
      cases t with
      | zero => simpa only [simBlockSet_one] using hZ0
      | succ t =>
          intro k
          rw [hseq.step_Z t]
          refine ⟨posSemidef_userOptWeight_sub_one H (simChain m (Φ t) W) W1 (P t) hσ k, ?_⟩
          exact (norm_userOptWeight_le H (Φ t) W W1 (P t) hσ (hseq.unitModulus_Phi t)
            ((mem_powerFeasibleSet_iff (P t) P_max).mp (hSP_sub (hseq.mem_P t))) k).trans
            (by linarith)
    · change x t 2 ∈ X 2
      dsimp only [x, X]
      rw [simBlockVec_two, simBlockSet_two]
      exact hseq.mem_P t
    · change x t 3 ∈ X 3
      dsimp only [x, X]
      rw [simBlockVec_three, simBlockSet_three]
      intro l _
      exact (mem_unitModulusTorus_iff _).mpr (hseq.unitModulus_Phi t l)
  rw [isSimWmmseCyclicBCDSeq_iff, Optimization.isCyclicBCDSeq_iff]
  refine ⟨hmem 0, fun t ↦ hmem (t + 1), fun t i ↦ ?_⟩
  rw [isMinOn_iff]
  fin_cases i
  · change ∀ y ∈ X 0, (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 0) 0
          (x (t + 1) 0)) : EReal) ≤
        (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 0) 0 y) : EReal)
    intro y hy
    simp only [EReal.coe_le_coe_iff, Optimization.bcdPrefix_zero,
      function_update_zero_eq_simBlockVec]
    have hZ_pd : ∀ k, (Z t k).PosDef := hseq.posDef_Z hσ t
    have hZ_mem : Z t ∈ X 1 := by simpa only [x, simBlockVec_one] using hmem t 1 (mem_univ 1)
    dsimp only [f, x]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ_mem),
      smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ_mem)]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    rw [hseq.step_U t]
    exact neg_le_neg (weightedWmmseObj_le_userOptCombining η H (simChain m (Φ t) W) W1 (P t)
      hσ hη hZ_pd y)
  · change ∀ y ∈ X 1, (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 1) 1
          (x (t + 1) 1)) : EReal) ≤
        (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 1) 1 y) : EReal)
    intro y hy
    simp only [EReal.coe_le_coe_iff]
    dsimp only [f, x]
    rw [bcdPrefix_simBlockVec_one, function_update_one_eq_simBlockVec,
      function_update_one_eq_simBlockVec]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    have hZ1_mem : Z (t + 1) ∈ X 1 := by
      simpa only [x, simBlockVec_one] using hmem (t + 1) 1 (mem_univ 1)
    rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ1_mem),
      smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hy)]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    rw [hseq.step_U t, hseq.step_Z t]
    exact neg_le_neg (weightedWmmseObj_le_userOptWeight η H (simChain m (Φ t) W) W1 (P t)
      hσ hη (simBlockSet_posDef hy))
  · change ∀ y ∈ X 2, (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 2) 2
          (x (t + 1) 2)) : EReal) ≤
        (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 2) 2 y) : EReal)
    intro y hy
    simp only [EReal.coe_le_coe_iff]
    dsimp only [f, x]
    rw [bcdPrefix_simBlockVec_two, function_update_two_eq_simBlockVec,
      function_update_two_eq_simBlockVec]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    have hZ1_mem : Z (t + 1) ∈ X 1 := by
      simpa only [x, simBlockVec_one] using hmem (t + 1) 1 (mem_univ 1)
    rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ1_mem),
      smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ1_mem)]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    have hmax := (isMaxOn_weightedWmmseObj_P_iff_isMinOn_powerSubproblemObj η H
      (simChain m (Φ t) W) W1 σ (Z (t + 1)) (U (t + 1))
      (fun k ↦ (hseq.posDef_Z hσ (t + 1) k).isHermitian) S_P (P (t + 1))).mpr
      (hseq.step_P_min t)
    exact neg_le_neg (hmax (by simpa only [X, simBlockSet_two] using hy))
  · change ∀ y ∈ X 3, (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 3) 3
          (x (t + 1) 3)) : EReal) ≤
        (f (Function.update (Optimization.bcdPrefix (x t) (x (t + 1)) 3) 3 y) : EReal)
    intro y hy
    simp only [EReal.coe_le_coe_iff]
    dsimp only [f, x]
    rw [bcdPrefix_simBlockVec_three, function_update_three_eq_simBlockVec,
      function_update_three_eq_simBlockVec]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    have hZ1_mem : Z (t + 1) ∈ X 1 := by
      simpa only [x, simBlockVec_one] using hmem (t + 1) 1 (mem_univ 1)
    rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ1_mem),
      smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ1_mem)]
    simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
    have hZ_herm : ∀ k, (Z (t + 1) k).IsHermitian :=
      fun k ↦ (hseq.posDef_Z hσ (t + 1) k).isHermitian
    rw [weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H _ W1 (P (t + 1)) σ
        (Z (t + 1)) (U (t + 1)) hZ_herm,
      weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H _ W1 (P (t + 1)) σ
        (Z (t + 1)) (U (t + 1)) hZ_herm]
    have hy' : y ∈ Set.pi Set.univ (fun _ : Fin (m + 1) ↦ unitModulusTorus N) := by
      simpa only [X, simBlockSet_three] using hy
    have hphase := (hexact t) hy'
    simp only [Set.mem_ofPred_eq] at hphase
    linarith

/-- Every `IsSimWmmseCyclicBCDSeq` sequence possesses at least one feasible accumulation point
`MapClusterPt xStar atTop x` whenever `S_P` is closed and power-bounded. -/
theorem exists_mapClusterPt_isSimWmmseCyclicBCDSeq {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ} (hSP_closed : IsClosed S_P)
    (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} {x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hx : IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x) :
    ∃ xStar ∈ Set.pi Set.univ (simBlockSet K M N m S_P H W W1 σ P_max),
      MapClusterPt xStar atTop x := by
  have hcomp := isCompact_pi_simBlockSet K M N m hSP_closed hSP_sub H W W1 σ
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq (fun t ↦ hx.mem_pi t)
  exact ⟨xStar, hxStar_mem, MapClusterPt.of_comp hφ_mono.tendsto_atTop hφ_lim.mapClusterPt⟩

/-! ### Unconditional Four-Block Grippo–Sciandrone Optimality and KKT Stationarity -/

private lemma isCyclicBCDSeq_antitone {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ P_max : ℝ} {x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hx : IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x) :
    Antitone (fun t ↦ smoothNegWmmseObj η H W W1 σ (x t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hstep (i : Fin 4) :
      smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) (i.1 + 1)) ≤
        smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) i.1) := by
    have hmin := hx.isMinOn_step t i (hx.mem_coord t i)
    simp only [Set.mem_ofPred_eq, Optimization.update_bcdPrefix,
      Optimization.update_bcdPrefix_self, EReal.coe_le_coe_iff] at hmin
    exact hmin
  calc smoothNegWmmseObj η H W W1 σ (x (t + 1))
      = smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) 4) := by
          rw [Optimization.bcdPrefix_succ]
    _ ≤ smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) 3) := hstep 3
    _ ≤ smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) 2) := hstep 2
    _ ≤ smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) 1) := hstep 1
    _ ≤ smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) 0) := hstep 0
    _ = smoothNegWmmseObj η H W W1 σ (x t) := by rw [Optimization.bcdPrefix_zero]

private lemma isCyclicBCDSeq_prefix_between {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ P_max : ℝ} {x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hx : IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x) (t : ℕ) {r : ℕ} (hr : r ≤ 4) :
    smoothNegWmmseObj η H W W1 σ (x (t + 1)) ≤
        smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) r) ∧
      smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) r) ≤
        smoothNegWmmseObj η H W W1 σ (x t) := by
  have hstep (i : Fin 4) :
      smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) (i.1 + 1)) ≤
        smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) i.1) := by
    have hmin := hx.isMinOn_step t i (hx.mem_coord t i)
    simp only [Set.mem_ofPred_eq, Optimization.update_bcdPrefix,
      Optimization.update_bcdPrefix_self, EReal.coe_le_coe_iff] at hmin
    exact hmin
  have hanti_r : ∀ a b : ℕ, a ≤ b → b ≤ 4 →
      smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) b) ≤
        smoothNegWmmseObj η H W W1 σ (Optimization.bcdPrefix (x t) (x (t + 1)) a) := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step b' hab' ih =>
        have hlt : b' < 4 := Nat.lt_of_succ_le hb
        exact (hstep ⟨b', hlt⟩).trans (ih hlt.le)
  refine ⟨?_, ?_⟩
  · simpa only [Optimization.bcdPrefix_succ] using hanti_r r 4 hr le_rfl
  · simpa only [Optimization.bcdPrefix_zero] using hanti_r 0 r (Nat.zero_le r) hr

private lemma isCyclicBCDSeq_tendsto_of_subseq {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ} (hSP_closed : IsClosed S_P)
    (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} {x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hx : IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x)
    {xStar : ∀ i : Fin 4, SimBlockSpace K M N m i}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    Tendsto (fun t ↦ smoothNegWmmseObj η H W W1 σ (x t)) atTop
      (𝓝 (smoothNegWmmseObj η H W W1 σ xStar)) := by
  have hcomp := isCompact_pi_simBlockSet K M N m hSP_closed hSP_sub H W W1 σ
  obtain ⟨y_min, -, hy_min⟩ := hcomp.exists_isMinOn ⟨x 0, hx.mem_pi 0⟩
    (continuous_smoothNegWmmseObj η H W W1 σ).continuousOn
  have hbdd : BddBelow (Set.range (fun t ↦ smoothNegWmmseObj η H W W1 σ (x t))) :=
    ⟨smoothNegWmmseObj η H W W1 σ y_min, by
      rintro _ ⟨t, rfl⟩; exact hy_min (hx.mem_pi t)⟩
  have hanti := isCyclicBCDSeq_antitone hx
  have hfull := tendsto_atTop_ciInf hanti hbdd
  have hsub := ((continuous_smoothNegWmmseObj η H W W1 σ).tendsto xStar).comp hφ_lim
  have heq : ⨅ t, smoothNegWmmseObj η H W W1 σ (x t) = smoothNegWmmseObj η H W W1 σ xStar :=
    tendsto_nhds_unique (hfull.comp hφ_mono.tendsto_atTop) hsub
  rwa [heq] at hfull

private lemma userOptCombining_mem_simBlockSet {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max) (hσ : 0 < σ)
    {P : Fin K → Matrix (Fin M) (Fin M) ℂ} (hP : P ∈ S_P)
    {Φ : Fin (m + 1) → Fin N → ℂ}
    (hΦ : Φ ∈ simBlockSet K M N m S_P H W W1 σ P_max 3) :
    userOptCombining H (simChain m Φ W) W1 P σ ∈
      simBlockSet K M N m S_P H W W1 σ P_max 0 := by
  rw [simBlockSet_three] at hΦ
  rw [simBlockSet_zero]
  intro k
  have hΦu : ∀ l, IsUnitModulus (Φ l) := fun l ↦ (mem_unitModulusTorus_iff _).mp (hΦ l (mem_univ l))
  have hPf : SatisfiesPowerConstraint P P_max := (mem_powerFeasibleSet_iff P P_max).mp (hSP_sub hP)
  exact (norm_userOptCombining_le H Φ W W1 P hσ hΦu hPf k).trans (by linarith)

private lemma userOptWeight_mem_simBlockSet {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ}
    {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max) (hσ : 0 < σ)
    {P : Fin K → Matrix (Fin M) (Fin M) ℂ} (hP : P ∈ S_P)
    {Φ : Fin (m + 1) → Fin N → ℂ}
    (hΦ : Φ ∈ simBlockSet K M N m S_P H W W1 σ P_max 3) :
    userOptWeight H (simChain m Φ W) W1 P σ ∈
      simBlockSet K M N m S_P H W W1 σ P_max 1 := by
  rw [simBlockSet_three] at hΦ
  rw [simBlockSet_one]
  intro k
  have hΦu : ∀ l, IsUnitModulus (Φ l) := fun l ↦ (mem_unitModulusTorus_iff _).mp (hΦ l (mem_univ l))
  have hPf : SatisfiesPowerConstraint P P_max := (mem_powerFeasibleSet_iff P P_max).mp (hSP_sub hP)
  exact ⟨posSemidef_userOptWeight_sub_one H (simChain m Φ W) W1 P hσ k,
    (norm_userOptWeight_le H Φ W W1 P hσ hΦu hPf k).trans (by linarith)⟩

private lemma eq_userOptCombining_of_min {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    {U Z P : Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : Fin (m + 1) → Fin N → ℂ}
    (hZ : Z ∈ simBlockSet K M N m S_P H W W1 σ P_max 1)
    (hP : P ∈ S_P) (hΦ : Φ ∈ simBlockSet K M N m S_P H W W1 σ P_max 3)
    (hmin : IsMinOn (fun U' ↦ smoothNegWmmseObj η H W W1 σ (simBlockVec U' Z P Φ))
      (simBlockSet K M N m S_P H W W1 σ P_max 0) U) :
    ∀ k : Fin K, η k ≠ 0 → U k = userOptCombining H (simChain m Φ W) W1 P σ k := by
  let U_opt := userOptCombining H (simChain m Φ W) W1 P σ
  have hU_mem : U_opt ∈ simBlockSet K M N m S_P H W W1 σ P_max 0 :=
    userOptCombining_mem_simBlockSet hSP_sub hσ hP hΦ
  have hle1 : smoothNegWmmseObj η H W W1 σ (simBlockVec U Z P Φ) ≤
      smoothNegWmmseObj η H W W1 σ (simBlockVec U_opt Z P Φ) := hmin hU_mem
  rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ),
    smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ)] at hle1
  simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three] at hle1
  have hZ_pd : ∀ k, (Z k).PosDef := simBlockSet_posDef hZ
  have hterm (k : Fin K) :
      η k * userWmmseObj H (simChain m Φ W) W1 P σ Z U k ≤
        η k * userWmmseObj H (simChain m Φ W) W1 P σ Z U_opt k := by
    refine mul_le_mul_of_nonneg_left ?_ (hη k)
    dsimp only [U_opt]
    rw [userWmmseObj_def, userWmmseObj_def, wmmseUserObjFromCov_def, wmmseUserObjFromCov_def,
      userOptCombining_def]
    have htr := trace_mul_optMseFromCov_le
      (posDef_interferenceNoiseCov (H k) (simChain m Φ W) W1 P k hσ) (hZ_pd k)
      (effectiveUserChannel (H k) (simChain m Φ W) (W1 k) (P k)) (U k)
    rw [optMseFromCov_def] at htr
    linarith
  have hsum : ∑ k : Fin K, η k * userWmmseObj H (simChain m Φ W) W1 P σ Z U k =
      ∑ k : Fin K, η k * userWmmseObj H (simChain m Φ W) W1 P σ Z U_opt k :=
    le_antisymm
      (Finset.sum_le_sum fun k _ ↦ hterm k)
      (by rw [← weightedWmmseObj_def, ← weightedWmmseObj_def]; linarith)
  have hsum_eq := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hterm k)).mp hsum
  intro k hk_ne
  have hk_pos : 0 < η k := lt_of_le_of_ne (hη k) (Ne.symm hk_ne)
  have hkeq := hsum_eq k (Finset.mem_univ k)
  have huser : userWmmseObj H (simChain m Φ W) W1 P σ Z U k =
      userWmmseObj H (simChain m Φ W) W1 P σ Z U_opt k :=
    mul_left_cancel₀ hk_pos.ne' hkeq
  rw [userWmmseObj_def, userWmmseObj_def, wmmseUserObjFromCov_def, wmmseUserObjFromCov_def] at huser
  have htr_eq :
      ((Z k * mseMatrixFromCov (interferenceNoiseCov (H k) (simChain m Φ W) W1 P σ k)
          (effectiveUserChannel (H k) (simChain m Φ W) (W1 k) (P k)) (U k)).trace).re =
        ((Z k * optMseFromCov (interferenceNoiseCov (H k) (simChain m Φ W) W1 P σ k)
          (effectiveUserChannel (H k) (simChain m Φ W) (W1 k) (P k))).trace).re := by
    rw [optMseFromCov_def, ← userOptCombining_def H (simChain m Φ W) W1 P σ k]
    linarith
  exact ((trace_mul_mseMatrixFromCov_eq_iff
    (posDef_interferenceNoiseCov (H k) (simChain m Φ W) W1 P k hσ) (hZ_pd k)
    (effectiveUserChannel (H k) (simChain m Φ W) (W1 k) (P k)) (U k)).mp htr_eq).trans
    (userOptCombining_def H (simChain m Φ W) W1 P σ k).symm

private lemma eq_userOptWeight_of_min {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ}
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    {Z P : Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : Fin (m + 1) → Fin N → ℂ}
    (hZ : Z ∈ simBlockSet K M N m S_P H W W1 σ P_max 1)
    (hP : P ∈ S_P) (hΦ : Φ ∈ simBlockSet K M N m S_P H W W1 σ P_max 3)
    (heq : smoothNegWmmseObj η H W W1 σ
        (simBlockVec (userOptCombining H (simChain m Φ W) W1 P σ) Z P Φ) =
      smoothNegWmmseObj η H W W1 σ
        (simBlockVec (userOptCombining H (simChain m Φ W) W1 P σ)
          (userOptWeight H (simChain m Φ W) W1 P σ) P Φ)) :
    ∀ k : Fin K, η k ≠ 0 → Z k = userOptWeight H (simChain m Φ W) W1 P σ k := by
  let U_opt := userOptCombining H (simChain m Φ W) W1 P σ
  let Z_opt := userOptWeight H (simChain m Φ W) W1 P σ
  have hZ_opt_mem : Z_opt ∈ simBlockSet K M N m S_P H W W1 σ P_max 1 :=
    userOptWeight_mem_simBlockSet hSP_sub hσ hP hΦ
  rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _ (simBlockVec_one_det_ge hZ),
    smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _
      (simBlockVec_one_det_ge hZ_opt_mem)] at heq
  simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three] at heq
  have hZ_pd : ∀ k, (Z k).PosDef := simBlockSet_posDef hZ
  have hterm (k : Fin K) :
      η k * userWmmseObj H (simChain m Φ W) W1 P σ Z U_opt k ≤
        η k * userWmmseObj H (simChain m Φ W) W1 P σ Z_opt U_opt k := by
    refine mul_le_mul_of_nonneg_left ?_ (hη k)
    rw [userWmmseObj_opt_eq_userAchievableRate H (simChain m Φ W) W1 P hσ k]
    exact userWmmseObj_le_userAchievableRate H (simChain m Φ W) W1 P hσ Z U_opt k (hZ_pd k)
  have hsum : ∑ k : Fin K, η k * userWmmseObj H (simChain m Φ W) W1 P σ Z U_opt k =
      ∑ k : Fin K, η k * userWmmseObj H (simChain m Φ W) W1 P σ Z_opt U_opt k := by
    rw [← weightedWmmseObj_def, ← weightedWmmseObj_def]; linarith
  have hsum_eq := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hterm k)).mp hsum
  intro k hk_ne
  have hk_pos : 0 < η k := lt_of_le_of_ne (hη k) (Ne.symm hk_ne)
  have huser : userWmmseObj H (simChain m Φ W) W1 P σ Z U_opt k =
      userWmmseObj H (simChain m Φ W) W1 P σ Z_opt U_opt k :=
    mul_left_cancel₀ hk_pos.ne' (hsum_eq k (Finset.mem_univ k))
  rw [userWmmseObj_opt_eq_userAchievableRate H (simChain m Φ W) W1 P hσ k,
    userWmmseObj_def, userAchievableRate_def] at huser
  have hiff := (wmmseUserObjFromCov_eq_achievableRate_iff
    (posDef_interferenceNoiseCov (H k) (simChain m Φ W) W1 P k hσ)
    (hZ_pd k)
    (effectiveUserChannel (H k) (simChain m Φ W) (W1 k) (P k)) (U_opt k)).mp huser
  exact hiff.2.trans (userOptWeight_def H (simChain m Φ W) W1 P σ k).symm

private lemma smoothNegWmmseObj_congr_eta {K M N m : ℕ}
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ : ℝ)
    {U₁ U₂ Z₁ Z₂ P : Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ : Fin (m + 1) → Fin N → ℂ}
    (hU : ∀ k, η k ≠ 0 → U₁ k = U₂ k) (hZ : ∀ k, η k ≠ 0 → Z₁ k = Z₂ k) :
    smoothNegWmmseObj η H W W1 σ (simBlockVec U₁ Z₁ P Φ) =
      smoothNegWmmseObj η H W W1 σ (simBlockVec U₂ Z₂ P Φ) := by
  rw [smoothNegWmmseObj_def, smoothNegWmmseObj_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : η k = 0
  · simp [hk]
  · simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three,
      userMseMatrix_def]
    rw [hU k hk, hZ k hk]

/-- **Unconditional four-block Grippo–Sciandrone convergence**: every accumulation point
`xStar` of `IsSimWmmseCyclicBCDSeq` is feasible, satisfies exact blockwise optimality across all
four blocks $(\mathbf{U}, \mathbf{Z}, \mathbf{P}, \mathbf{\Phi})$ without any uniqueness or
convexity assumptions on $(\mathbf{P}, \mathbf{\Phi})$, and realizes the exact closed-form WMMSE
filters $\mathbf{U}_k^{\mathrm{opt}}$ and $\mathbf{Z}_k^{\mathrm{opt}}$ on every active user
($\eta_k \ne 0$). -/
theorem isBlockwiseMinOn_of_clusterPt_isSimWmmseCyclicBCDSeq {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ} (hSP_closed : IsClosed S_P)
    (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    {x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hx : IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x)
    {xStar : ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hclust : MapClusterPt xStar atTop x) :
    let X := simBlockSet K M N m S_P H W W1 σ P_max
    let f := smoothNegWmmseObj η H W W1 σ
    xStar ∈ Set.pi Set.univ X ∧
      Optimization.IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) xStar ∧
      (∀ k : Fin K, η k ≠ 0 →
        xStar 0 k = userOptCombining H (simChain m (xStar 3) W) W1 (xStar 2) σ k ∧
        xStar 1 k = userOptWeight H (simChain m (xStar 3) W) W1 (xStar 2) σ k) := by
  intro X f
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  have hxStar_pi : xStar ∈ Set.pi Set.univ X :=
    (isClosed_set_pi fun i _ ↦
      isClosed_simBlockSet K M N m hSP_closed H W W1 σ P_max i).mem_of_tendsto
      hφ_lim (Eventually.of_forall fun t ↦ hx.mem_pi (φ t))
  have hf_cont : Continuous f := continuous_smoothNegWmmseObj η H W W1 σ
  have hf_full := isCyclicBCDSeq_tendsto_of_subseq hSP_closed hSP_sub hx hφ_mono hφ_lim
  have hf_prefix (r : ℕ) (hr : r ≤ 4) {α : ℕ → ℕ} (hα : Tendsto α atTop atTop) :
      Tendsto (fun t ↦ f (Optimization.bcdPrefix (x (α t)) (x (α t + 1)) r)) atTop
        (𝓝 (f xStar)) := by
    have hlo : Tendsto (fun t ↦ f (x (α t + 1))) atTop (𝓝 (f xStar)) :=
      hf_full.comp ((tendsto_add_atTop_nat 1).comp hα)
    have hhi : Tendsto (fun t ↦ f (x (α t))) atTop (𝓝 (f xStar)) := hf_full.comp hα
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun t ↦ (isCyclicBCDSeq_prefix_between hx (α t) hr).1)
      (fun t ↦ (isCyclicBCDSeq_prefix_between hx (α t) hr).2)
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_top : Tendsto ψ atTop atTop :=
    hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hψ_lim : Tendsto (x ∘ ψ) atTop (𝓝 xStar) := hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hψ_coord (j : Fin 4) : Tendsto (fun k ↦ x (ψ k) j) atTop (𝓝 (xStar j)) :=
    ((continuous_apply j).tendsto xStar).comp hψ_lim
  have hmin0 : IsMinOn (fun y ↦ f (Function.update xStar 0 y)) (X 0) (xStar 0) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Function.update_eq_self]
    have hL : Tendsto (fun k ↦ f (Optimization.bcdPrefix (x (ψ k)) (x (ψ k + 1)) 1))
        atTop (𝓝 (f xStar)) := hf_prefix 1 (by omega) hψ_top
    have hupd_R : Tendsto
        (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ k)) (x (ψ k + 1)) 0) 0 y)
        atTop (𝓝 (Function.update xStar 0 y)) := by
      have h0 : Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ k)) (x (ψ k + 1)) 0)
          atTop (𝓝 xStar) := by
        simp only [Optimization.bcdPrefix_zero]
        exact hψ_lim
      exact h0.update 0 tendsto_const_nhds
    have hR := (hf_cont.tendsto _).comp hupd_R
    refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦ ?_)
    have hstep := hx.isMinOn_step (ψ k) 0 hy
    simp only [Set.mem_ofPred_eq, Optimization.update_bcdPrefix, EReal.coe_le_coe_iff] at hstep
    exact hstep
  have hxStar_P : xStar 2 ∈ S_P := by
    simpa only [X, simBlockSet_two] using hxStar_pi 2 (mem_univ 2)
  have hxStar_U : ∀ k : Fin K, η k ≠ 0 →
      xStar 0 k = userOptCombining H (simChain m (xStar 3) W) W1 (xStar 2) σ k :=
    eq_userOptCombining_of_min hSP_sub hσ hη (hxStar_pi 1 (mem_univ 1))
      hxStar_P (hxStar_pi 3 (mem_univ 3)) fun y hy ↦ by
        have h1 := hmin0 hy
        simp only [Set.mem_ofPred_eq, Function.update_eq_self,
          function_update_zero_eq_simBlockVec] at h1
        change smoothNegWmmseObj η H W W1 σ
            (simBlockVec (xStar 0) (xStar 1) (xStar 2) (xStar 3)) ≤
          smoothNegWmmseObj η H W W1 σ (simBlockVec y (xStar 1) (xStar 2) (xStar 3))
        rwa [simBlockVec_eta]
  have hcomp_pi := isCompact_pi_simBlockSet K M N m hSP_closed hSP_sub H W W1 σ
  obtain ⟨yStar, hyStar_mem, ρ, hρ_mono, hρ_lim⟩ :=
    hcomp_pi.tendsto_subseq fun k ↦ hx.mem_pi (ψ k + 1)
  let y₀ : SimBlockSpace K M N m 0 := yStar 0
  let y₁ : SimBlockSpace K M N m 1 := yStar 1
  have hy₀ : y₀ ∈ X 0 := hyStar_mem 0 (mem_univ 0)
  have hy₁ : y₁ ∈ X 1 := hyStar_mem 1 (mem_univ 1)
  have hy₀_lim : Tendsto (fun k ↦ x (ψ (ρ k) + 1) 0) atTop (𝓝 y₀) :=
    ((continuous_apply 0).tendsto yStar).comp hρ_lim
  have hy₁_lim : Tendsto (fun k ↦ x (ψ (ρ k) + 1) 1) atTop (𝓝 y₁) :=
    ((continuous_apply 1).tendsto yStar).comp hρ_lim
  have hψρ_top : Tendsto (fun k ↦ ψ (ρ k)) atTop atTop :=
    hψ_top.comp hρ_mono.tendsto_atTop
  have hψρ_coord (j : Fin 4) : Tendsto (fun k ↦ x (ψ (ρ k)) j) atTop (𝓝 (xStar j)) :=
    (hψ_coord j).comp hρ_mono.tendsto_atTop
  have hy₀_min : IsMinOn (fun y ↦ f (simBlockVec y (xStar 1) (xStar 2) (xStar 3))) (X 0) y₀ := by
    intro y hy
    simp only [Set.mem_ofPred_eq]
    have hmid_lim : Tendsto
        (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1)
        atTop (𝓝 (simBlockVec y₀ (xStar 1) (xStar 2) (xStar 3))) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1 0)
          atTop (𝓝 (simBlockVec y₀ (xStar 1) (xStar 2) (xStar 3) 0))
        simp only [Optimization.bcdPrefix_apply, simBlockVec_zero]
        exact hy₀_lim
      · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1 1)
          atTop (𝓝 (simBlockVec y₀ (xStar 1) (xStar 2) (xStar 3) 1))
        simp only [Optimization.bcdPrefix_apply, simBlockVec_one]
        exact hψρ_coord 1
      · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1 2)
          atTop (𝓝 (simBlockVec y₀ (xStar 1) (xStar 2) (xStar 3) 2))
        simp only [Optimization.bcdPrefix_apply, simBlockVec_two]
        exact hψρ_coord 2
      · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1 3)
          atTop (𝓝 (simBlockVec y₀ (xStar 1) (xStar 2) (xStar 3) 3))
        simp only [Optimization.bcdPrefix_apply, simBlockVec_three]
        exact hψρ_coord 3
    have hf_y0_eq : f (simBlockVec y₀ (xStar 1) (xStar 2) (xStar 3)) = f xStar :=
      tendsto_nhds_unique ((hf_cont.tendsto _).comp hmid_lim) (hf_prefix 1 (by omega) hψρ_top)
    have h1 : f xStar ≤ f (Function.update xStar 0 y) := by
      have h0 := hmin0 hy
      simp only [Set.mem_ofPred_eq, Function.update_eq_self] at h0
      exact h0
    rw [function_update_zero_eq_simBlockVec] at h1
    rw [hf_y0_eq]
    exact h1
  have hy₀_U : ∀ k : Fin K, η k ≠ 0 →
      y₀ k = userOptCombining H (simChain m (xStar 3) W) W1 (xStar 2) σ k :=
    eq_userOptCombining_of_min hSP_sub hσ hη (hxStar_pi 1 (mem_univ 1))
      hxStar_P (hxStar_pi 3 (mem_univ 3)) hy₀_min
  let U_opt := userOptCombining H (simChain m (xStar 3) W) W1 (xStar 2) σ
  let Z_opt := userOptWeight H (simChain m (xStar 3) W) W1 (xStar 2) σ
  have hmid1_lim : Tendsto
      (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2)
      atTop (𝓝 (simBlockVec y₀ y₁ (xStar 2) (xStar 3))) := by
    rw [tendsto_pi_nhds]
    intro j
    fin_cases j
    · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2 0)
        atTop (𝓝 (simBlockVec y₀ y₁ (xStar 2) (xStar 3) 0))
      simp only [Optimization.bcdPrefix_apply, simBlockVec_zero]
      exact hy₀_lim
    · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2 1)
        atTop (𝓝 (simBlockVec y₀ y₁ (xStar 2) (xStar 3) 1))
      simp only [Optimization.bcdPrefix_apply, simBlockVec_one]
      exact hy₁_lim
    · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2 2)
        atTop (𝓝 (simBlockVec y₀ y₁ (xStar 2) (xStar 3) 2))
      simp only [Optimization.bcdPrefix_apply, simBlockVec_two]
      exact hψρ_coord 2
    · change Tendsto (fun k ↦ Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2 3)
        atTop (𝓝 (simBlockVec y₀ y₁ (xStar 2) (xStar 3) 3))
      simp only [Optimization.bcdPrefix_apply, simBlockVec_three]
      exact hψρ_coord 3
  have hf_y0y1_eq : f (simBlockVec y₀ y₁ (xStar 2) (xStar 3)) = f xStar :=
    tendsto_nhds_unique ((hf_cont.tendsto _).comp hmid1_lim) (hf_prefix 2 (by omega) hψρ_top)
  have hmin1 : IsMinOn (fun y ↦ f (Function.update xStar 1 y)) (X 1) (xStar 1) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Function.update_eq_self]
    have hL : Tendsto (fun k ↦ f (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2))
        atTop (𝓝 (f xStar)) := hf_prefix 2 (by omega) hψρ_top
    have hupd_R : Tendsto
        (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1) 1 y)
        atTop (𝓝 (simBlockVec y₀ y (xStar 2) (xStar 3))) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1) 1 y 0)
          atTop (𝓝 (simBlockVec y₀ y (xStar 2) (xStar 3) 0))
        simp only [simBlockVec_zero]
        exact hy₀_lim
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1) 1 y 1)
          atTop (𝓝 (simBlockVec y₀ y (xStar 2) (xStar 3) 1))
        simp only [Function.update_self, simBlockVec_one]
        exact tendsto_const_nhds
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1) 1 y 2)
          atTop (𝓝 (simBlockVec y₀ y (xStar 2) (xStar 3) 2))
        simp only [simBlockVec_two]
        exact hψρ_coord 2
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 1) 1 y 3)
          atTop (𝓝 (simBlockVec y₀ y (xStar 2) (xStar 3) 3))
        simp only [simBlockVec_three]
        exact hψρ_coord 3
    have hR := (hf_cont.tendsto _).comp hupd_R
    have hle := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦ by
      have hstep := hx.isMinOn_step (ψ (ρ k)) 1 hy
      simp only [Set.mem_ofPred_eq, Optimization.update_bcdPrefix, EReal.coe_le_coe_iff] at hstep
      exact hstep)
    have hcongr : f (simBlockVec y₀ y (xStar 2) (xStar 3)) =
        f (Function.update xStar 1 y) := by
      rw [function_update_one_eq_simBlockVec]
      exact smoothNegWmmseObj_congr_eta η H W W1 σ
        (fun k hk ↦ (hy₀_U k hk).trans (hxStar_U k hk).symm) (fun _ _ ↦ rfl)
    linarith
  have hZ_opt_mem : Z_opt ∈ X 1 :=
    userOptWeight_mem_simBlockSet hSP_sub hσ hxStar_P (hxStar_pi 3 (mem_univ 3))
  have hf_opt_eq : f (simBlockVec U_opt Z_opt (xStar 2) (xStar 3)) = f xStar := by
    have h1 : f xStar ≤ f (Function.update xStar 1 Z_opt) := by
      have h0 := hmin1 hZ_opt_mem
      simp only [Set.mem_ofPred_eq, Function.update_eq_self] at h0
      exact h0
    rw [function_update_one_eq_simBlockVec] at h1
    have hcongr1 : f (simBlockVec (xStar 0) Z_opt (xStar 2) (xStar 3)) =
        f (simBlockVec U_opt Z_opt (xStar 2) (xStar 3)) :=
      smoothNegWmmseObj_congr_eta η H W W1 σ hxStar_U (fun _ _ ↦ rfl)
    have hcongr2 : f xStar = f (simBlockVec U_opt (xStar 1) (xStar 2) (xStar 3)) := by
      conv_lhs => rw [← simBlockVec_eta xStar]
      exact smoothNegWmmseObj_congr_eta η H W W1 σ hxStar_U (fun _ _ ↦ rfl)
    have h2 : f (simBlockVec U_opt Z_opt (xStar 2) (xStar 3)) ≤
        f (simBlockVec U_opt (xStar 1) (xStar 2) (xStar 3)) := by
      dsimp only [f]
      rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _
          (simBlockVec_one_det_ge hZ_opt_mem),
        smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _
          (simBlockVec_one_det_ge (hxStar_pi 1 (mem_univ 1)))]
      simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
      exact neg_le_neg (weightedWmmseObj_le_userOptWeight η H (simChain m (xStar 3) W) W1
        (xStar 2) hσ hη (simBlockSet_posDef (hxStar_pi 1 (mem_univ 1))))
    linarith
  have hxStar_Z : ∀ k : Fin K, η k ≠ 0 → xStar 1 k = Z_opt k := by
    refine eq_userOptWeight_of_min hSP_sub hσ hη (hxStar_pi 1 (mem_univ 1))
      hxStar_P (hxStar_pi 3 (mem_univ 3)) ?_
    have hcongr : f xStar = f (simBlockVec U_opt (xStar 1) (xStar 2) (xStar 3)) := by
      conv_lhs => rw [← simBlockVec_eta xStar]
      exact smoothNegWmmseObj_congr_eta η H W W1 σ hxStar_U (fun _ _ ↦ rfl)
    linarith
  have hy₁_Z : ∀ k : Fin K, η k ≠ 0 → y₁ k = Z_opt k := by
    refine eq_userOptWeight_of_min hSP_sub hσ hη hy₁ hxStar_P (hxStar_pi 3 (mem_univ 3)) ?_
    have hcongr : f (simBlockVec y₀ y₁ (xStar 2) (xStar 3)) =
        f (simBlockVec U_opt y₁ (xStar 2) (xStar 3)) :=
      smoothNegWmmseObj_congr_eta η H W W1 σ hy₀_U (fun _ _ ↦ rfl)
    linarith
  have hmin2 : IsMinOn (fun y ↦ f (Function.update xStar 2 y)) (X 2) (xStar 2) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Function.update_eq_self]
    have hL : Tendsto (fun k ↦ f (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 3))
        atTop (𝓝 (f xStar)) := hf_prefix 3 (by omega) hψρ_top
    have hupd_R : Tendsto
        (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2) 2 y)
        atTop (𝓝 (simBlockVec y₀ y₁ y (xStar 3))) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2) 2 y 0)
          atTop (𝓝 (simBlockVec y₀ y₁ y (xStar 3) 0))
        simp only [simBlockVec_zero]
        exact hy₀_lim
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2) 2 y 1)
          atTop (𝓝 (simBlockVec y₀ y₁ y (xStar 3) 1))
        simp only [simBlockVec_one]
        exact hy₁_lim
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2) 2 y 2)
          atTop (𝓝 (simBlockVec y₀ y₁ y (xStar 3) 2))
        simp only [Function.update_self, simBlockVec_two]
        exact tendsto_const_nhds
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (ψ (ρ k))) (x (ψ (ρ k) + 1)) 2) 2 y 3)
          atTop (𝓝 (simBlockVec y₀ y₁ y (xStar 3) 3))
        simp only [simBlockVec_three]
        exact hψρ_coord 3
    have hR := (hf_cont.tendsto _).comp hupd_R
    have hle := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦ by
      have hstep := hx.isMinOn_step (ψ (ρ k)) 2 hy
      simp only [Set.mem_ofPred_eq, Optimization.update_bcdPrefix, EReal.coe_le_coe_iff] at hstep
      exact hstep)
    have hcongr : f (simBlockVec y₀ y₁ y (xStar 3)) = f (Function.update xStar 2 y) := by
      rw [function_update_two_eq_simBlockVec]
      exact smoothNegWmmseObj_congr_eta η H W W1 σ
        (fun k hk ↦ (hy₀_U k hk).trans (hxStar_U k hk).symm)
        (fun k hk ↦ (hy₁_Z k hk).trans (hxStar_Z k hk).symm)
    linarith
  have hmin3 : IsMinOn (fun y ↦ f (Function.update xStar 3 y)) (X 3) (xStar 3) := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Function.update_eq_self]
    let p : ℕ → ℕ := fun k ↦ ψ k - 1
    have hp_pos (k : ℕ) : 1 ≤ ψ k :=
      Nat.succ_le_of_lt ((Nat.zero_le (φ k)).trans_lt (hφ_mono (Nat.lt_succ_self k)))
    have hp_succ (k : ℕ) : p k + 1 = ψ k := Nat.sub_add_cancel (hp_pos k)
    have hL : Tendsto (fun k ↦ f (x (ψ k))) atTop (𝓝 (f xStar)) :=
      (hf_cont.tendsto xStar).comp hψ_lim
    have hupd_R : Tendsto
        (fun k ↦ Function.update (Optimization.bcdPrefix (x (p k)) (x (p k + 1)) 3) 3 y)
        atTop (𝓝 (Function.update xStar 3 y)) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (p k)) (x (p k + 1)) 3) 3 y 0)
          atTop (𝓝 (Function.update xStar 3 y 0))
        simp only [hp_succ]
        exact hψ_coord 0
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (p k)) (x (p k + 1)) 3) 3 y 1)
          atTop (𝓝 (Function.update xStar 3 y 1))
        simp only [hp_succ]
        exact hψ_coord 1
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (p k)) (x (p k + 1)) 3) 3 y 2)
          atTop (𝓝 (Function.update xStar 3 y 2))
        simp only [hp_succ]
        exact hψ_coord 2
      · change Tendsto
          (fun k ↦ Function.update (Optimization.bcdPrefix (x (p k)) (x (p k + 1)) 3) 3 y 3)
          atTop (𝓝 (Function.update xStar 3 y 3))
        simp only [Function.update_self]
        exact tendsto_const_nhds
    have hR := (hf_cont.tendsto _).comp hupd_R
    refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦ ?_)
    have hstep := hx.isMinOn_step (p k) 3 hy
    simp only [Set.mem_ofPred_eq, Optimization.update_bcdPrefix, hp_succ,
      EReal.coe_le_coe_iff] at hstep
    rw [show ((3 : Fin 4) : ℕ) + 1 = 4 from rfl, Optimization.bcdPrefix_succ] at hstep
    dsimp only [Function.comp_apply]
    rw [hp_succ]
    exact hstep
  have hblk : Optimization.IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) xStar := by
    rw [Optimization.isBlockwiseMinOn_iff_isMinOn_update]
    refine ⟨hxStar_pi, fun i ↦ ?_⟩
    fin_cases i
    · intro y hy; exact EReal.coe_le_coe_iff.mpr (hmin0 hy)
    · intro y hy; exact EReal.coe_le_coe_iff.mpr (hmin1 hy)
    · intro y hy; exact EReal.coe_le_coe_iff.mpr (hmin2 hy)
    · intro y hy; exact EReal.coe_le_coe_iff.mpr (hmin3 hy)
  exact ⟨hxStar_pi, hblk, fun k hk ↦ ⟨hxStar_U k hk, hxStar_Z k hk⟩⟩

/-- **Unconditional four-block Fréchet and Mordukhovich limiting KKT stationarity**: every
accumulation point `xStar` of `IsSimWmmseCyclicBCDSeq` is feasible, blockwise optimal across
$(\mathbf{U}, \mathbf{Z}, \mathbf{P}, \mathbf{\Phi})$, satisfies unconstrained stationarity
(zero partial Fréchet derivative) with respect to $\mathbf{U}$, and satisfies the Fréchet and
Mordukhovich limiting normal-cone stationarity condition on every block $i \in \{0, 1, 2, 3\}$. -/
theorem limitingStationarity_of_clusterPt_isSimWmmseCyclicBCDSeq {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ} (hSP_closed : IsClosed S_P)
    (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    {η : Fin K → ℝ} {H : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {W : Fin m → Matrix (Fin N) (Fin N) ℂ} {W1 : Fin K → Matrix (Fin N) (Fin M) ℂ}
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    {x : ℕ → ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hx : IsSimWmmseCyclicBCDSeq S_P η H W W1 σ P_max x)
    {xStar : ∀ i : Fin 4, SimBlockSpace K M N m i}
    (hclust : MapClusterPt xStar atTop x) :
    let X := simBlockSet K M N m S_P H W W1 σ P_max
    let f := smoothNegWmmseObj η H W W1 σ
    xStar ∈ Set.pi Set.univ X ∧
      Optimization.IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) xStar ∧
      (∀ k : Fin K, η k ≠ 0 →
        xStar 0 k = userOptCombining H (simChain m (xStar 3) W) W1 (xStar 2) σ k ∧
        xStar 1 k = userOptWeight H (simChain m (xStar 3) W) W1 (xStar 2) σ k) ∧
      ((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) 0) = 0) ∧
      (∀ i : Fin 4,
        -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) i)) ∈
          VariationalAnalysis.frechetNormalCone (X i) (xStar i) ∧
        -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) i)) ∈
          VariationalAnalysis.limitingNormalCone (X i) (xStar i)) := by
  intro X f
  obtain ⟨hxStar_pi, hblk, hopt⟩ :=
    isBlockwiseMinOn_of_clusterPt_isSimWmmseCyclicBCDSeq hSP_closed hSP_sub hσ hη hx hclust
  have hf_cd : ContDiff ℝ 1 f := contDiff_one_smoothNegWmmseObj η H W W1 σ
  have hfderiv0 : (fderiv ℝ f xStar).comp
      (Optimization.blockLiftCLM (SimBlockSpace K M N m) 0) = 0 := by
    let φ₀ : SimBlockSpace K M N m 0 → ℝ :=
      fun y ↦ f (xStar + Optimization.blockLiftCLM (SimBlockSpace K M N m) 0 (y - xStar 0))
    have hZ_pd : ∀ k, (xStar 1 k).PosDef := simBlockSet_posDef (hxStar_pi 1 (mem_univ 1))
    have hmin_univ : IsMinOn φ₀ Set.univ (xStar 0) := by
      intro y _
      simp only [Set.mem_ofPred_eq, φ₀, Optimization.add_blockLiftCLM_sub_eq_update,
        function_update_zero_eq_simBlockVec]
      have hcongr1 : f xStar =
          f (simBlockVec (userOptCombining H (simChain m (xStar 3) W) W1 (xStar 2) σ)
            (xStar 1) (xStar 2) (xStar 3)) := by
        conv_lhs => rw [← simBlockVec_eta xStar]
        exact smoothNegWmmseObj_congr_eta η H W W1 σ (fun k hk ↦ (hopt k hk).1) (fun _ _ ↦ rfl)
      rw [simBlockVec_eta, hcongr1]
      dsimp only [f]
      rw [smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _
          (simBlockVec_one_det_ge (hxStar_pi 1 (mem_univ 1))),
        smoothNegWmmseObj_eq_neg_weightedWmmseObj η H W W1 σ _
          (simBlockVec_one_det_ge (hxStar_pi 1 (mem_univ 1)))]
      simp only [simBlockVec_zero, simBlockVec_one, simBlockVec_two, simBlockVec_three]
      exact neg_le_neg (weightedWmmseObj_le_userOptCombining η H (simChain m (xStar 3) W) W1
        (xStar 2) hσ hη hZ_pd y)
    have hloc : IsLocalMin φ₀ (xStar 0) :=
      Filter.Eventually.of_forall fun y ↦ hmin_univ (mem_univ y)
    have hderiv_phi : fderiv ℝ φ₀ (xStar 0) = 0 := hloc.fderiv_eq_zero
    have hhas : HasFDerivAt φ₀
        ((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) 0))
        (xStar 0) := by
      have hf_at : HasFDerivAt f (fderiv ℝ f xStar)
          (xStar + Optimization.blockLiftCLM (SimBlockSpace K M N m) 0 (xStar 0 - xStar 0)) := by
        rw [sub_self, map_zero, add_zero]
        exact (hf_cd.differentiable one_ne_zero xStar).hasFDerivAt
      have harg : HasFDerivAt
          (fun y ↦ xStar + Optimization.blockLiftCLM (SimBlockSpace K M N m) 0 (y - xStar 0))
          (Optimization.blockLiftCLM (SimBlockSpace K M N m) 0) (xStar 0) := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have hzero : (fun h ↦ (xStar + Optimization.blockLiftCLM (SimBlockSpace K M N m) 0
              (xStar 0 + h - xStar 0)) -
            (xStar + Optimization.blockLiftCLM (SimBlockSpace K M N m) 0 (xStar 0 - xStar 0)) -
            (Optimization.blockLiftCLM (SimBlockSpace K M N m) 0) h) = 0 := by
          funext h
          simp [add_sub_cancel_left]
        rw [hzero]
        exact Asymptotics.isLittleO_zero _ _
      exact hf_at.comp (xStar 0) harg
    exact hhas.fderiv.symm.trans hderiv_phi
  have hnc (i : Fin 4) :
      -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) i)) ∈
          VariationalAnalysis.frechetNormalCone (X i) (xStar i) ∧
        -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) i)) ∈
          VariationalAnalysis.limitingNormalCone (X i) (xStar i) := by
    have hF := Optimization.neg_partialFDeriv_mem_frechetNormalCone_of_isBlockwiseMinOn
      hf_cd hblk i
    exact ⟨hF, VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone (X i) (xStar i) hF⟩
  exact ⟨hxStar_pi, hblk, hopt, hfderiv0, hnc⟩

/-- **End-to-end Algorithm 1 existence and stationary-point convergence**: starting from any
feasible $\mathbf{P}_0 \in S_P$ and unit-modulus $\mathbf{\Phi}_0$, the exact four-block
Algorithm 1 sequence exists, has monotonically non-decreasing `weightedWmmseObj` converging to
a finite limit bounded by `simMimoRateUpperBound`, and possesses at least one feasible
accumulation point `xStar` satisfying exact blockwise optimality, unconstrained
$\mathbf{U}$-gradient vanishing, exact closed-form $(\mathbf{U}^*, \mathbf{Z}^*)$ equality on
active users ($\eta_k \ne 0$), and Fréchet / Mordukhovich limiting KKT stationarity across all
four blocks. -/
theorem exists_exactAlgoSeq_clusterPt_stationary {K M N m : ℕ}
    {S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ)} {P_max : ℝ} (hSP_closed : IsClosed S_P)
    (hSP_sub : S_P ⊆ powerFeasibleSet K M P_max)
    (η : Fin K → ℝ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    {P₀ : Fin K → Matrix (Fin M) (Fin M) ℂ} {Φ₀ : Fin (m + 1) → Fin N → ℂ}
    (hP₀ : P₀ ∈ S_P) (hΦ₀ : ∀ l, IsUnitModulus (Φ₀ l)) :
    let X := simBlockSet K M N m S_P H W W1 σ P_max
    let f := smoothNegWmmseObj η H W W1 σ
    ∃ U Z P : ℕ → Fin K → Matrix (Fin M) (Fin M) ℂ, ∃ Φ : ℕ → Fin (m + 1) → Fin N → ℂ,
      P 0 = P₀ ∧ Φ 0 = Φ₀ ∧ IsSimWmmseAlgoSeq S_P η H W W1 σ U Z P Φ ∧
      (∃ J_star : ℝ, J_star ≤ simMimoRateUpperBound η H W W1 σ P_max ∧
        Tendsto (fun t ↦ weightedWmmseObj η H (simChain m (Φ t) W) W1 (P t) σ (Z t) (U t))
          atTop (nhds J_star)) ∧
      ∃ xStar ∈ Set.pi Set.univ X,
        MapClusterPt xStar atTop (fun t ↦ simBlockVec (U t) (Z t) (P t) (Φ t)) ∧
        Optimization.IsBlockwiseMinOn X (fun z ↦ (f z : EReal)) xStar ∧
        (∀ k : Fin K, η k ≠ 0 →
          xStar 0 k = userOptCombining H (simChain m (xStar 3) W) W1 (xStar 2) σ k ∧
          xStar 1 k = userOptWeight H (simChain m (xStar 3) W) W1 (xStar 2) σ k) ∧
        ((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) 0) = 0) ∧
        (∀ i : Fin 4,
          -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) i)) ∈
            VariationalAnalysis.frechetNormalCone (X i) (xStar i) ∧
          -((fderiv ℝ f xStar).comp (Optimization.blockLiftCLM (SimBlockSpace K M N m) i)) ∈
            VariationalAnalysis.limitingNormalCone (X i) (xStar i)) := by
  intro X f
  have hP_max : 0 ≤ P_max :=
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖P₀ k‖).trans
      ((satisfiesPowerConstraint_iff P₀ P_max).mp ((mem_powerFeasibleSet_iff P₀ P_max).mp
        (hSP_sub hP₀)))
  have hSP_comp : IsCompact S_P :=
    (isCompact_powerFeasibleSet K M P_max).of_isClosed_subset hSP_closed hSP_sub
  obtain ⟨U, Z, P, Φ, hU0_eq, hZ0_eq, hP0_eq, hPhi0_eq, hseq, hexact⟩ :=
    exists_simWmmseAlgoSeq_exact hSP_comp η H W W1 hσ hP₀ hΦ₀
  have hU0_mem : U 0 ∈ X 0 := by
    dsimp only [X]; rw [simBlockSet_zero]
    intro k
    rw [hU0_eq, Pi.zero_apply, norm_zero]
    linarith [optCombiningNormBound_nonneg K M N m H W W1 σ P_max]
  have hZ0_mem : Z 0 ∈ X 1 := by
    dsimp only [X]; rw [simBlockSet_one]
    intro k
    rw [hZ0_eq, Pi.one_apply, sub_self]
    refine ⟨Matrix.PosSemidef.zero, ?_⟩
    have hnorm1 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ = Real.sqrt M := by
      have h1 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ^ 2 = (M : ℝ) := by
        simpa using norm_sq_diagonal_real (fun _ : Fin M ↦ (1 : ℝ))
      have h2 := congrArg Real.sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _)] at h2
    rw [hnorm1]
    linarith [sqrt_le_optWeightNormBound K M N m H W W1 σ hP_max]
  have hbcd := isSimWmmseCyclicBCDSeq_of_exactAlgoSeq hSP_sub hσ hη hseq hU0_mem hZ0_mem hexact
  obtain ⟨J_star, hJ_ub, hJ_lim⟩ := hseq.tendsto hσ hη hSP_sub
  obtain ⟨xStar, -, hclust⟩ := exists_mapClusterPt_isSimWmmseCyclicBCDSeq hSP_closed hSP_sub hbcd
  obtain ⟨hxStar_pi, hblk, hopt, hfderiv0, hnc⟩ :=
    limitingStationarity_of_clusterPt_isSimWmmseCyclicBCDSeq hSP_closed hSP_sub hσ hη hbcd hclust
  exact ⟨U, Z, P, Φ, hP0_eq, hPhi0_eq, hseq, ⟨J_star, hJ_ub, hJ_lim⟩,
    xStar, hxStar_pi, hclust, hblk, hopt, hfderiv0, hnc⟩

end Papers.arxiv_2408_01684
