module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2403_11687.BilevelStochastic
public import Papers.arxiv_2403_11687.NonVacuity

/-!
# Stochastic Bilevel Non-Vacuity Witness and First-Moment Hypothesis Counterexample

1. Joint non-vacuity witness (`nonvacuity_nsid_bilevel_rate`) for `nsid_bilevel_rate` on a 2D
   semialgebraic ReLU bilevel problem over `fairCoinSpace` with active nonsmooth kinks at
   `(w(0), 0)` and strictly positive estimator variances (`= 1`) on both levels.
2. Genuine-carrier counterexample (`nsid_bilevel_l1_counterexample`) showing that the literal $L^1$
   bound $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert] \le \rho_\lambda(t)$ in `main.tex`
   line 1574 (`arXiv:2403.11687v1`, Theorem `th:nsidhgrates`, `README.md#formalization-notes`)
   fails to imply MSE decay, justifying the $L^2$ MSE hypothesis in `nsid_bilevel_rate`.
-/

public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Topology
open Real.OMinimalStructure
open scoped RealInnerProductSpace ENNReal

private def streamZeta₁ (J₁ : ℕ) (j : Fin J₁) : (ℕ → Bool) → Bool := coinEval (4 * j.1 + 1)
private def streamXi₁ (J₂ : ℕ) (j : Fin J₂) : (ℕ → Bool) → Bool := coinEval (4 * j.1 + 2)
private def streamXi₂ (i : ℕ) : (ℕ → Bool) → Bool := coinEval (4 * i + 3)

private lemma measurable_pi_blockSigma {ι : Type*} {S : Set ℕ} {φ : ι → ℕ} (hφ : ∀ i, φ i ∈ S) :
    Measurable[TauCeti.Probability.blockSigma coinEval S] (fun ω i ↦ coinEval (φ i) ω) :=
  (@measurable_pi_iff (ℕ → Bool) ι (fun _ ↦ Bool)
    (TauCeti.Probability.blockSigma coinEval S) _ _).mpr fun i ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := coinEval) (S := S) (hφ i)

private lemma coinStream_iid {ι : Type*} (φ : ι → ℕ) (hφ : Function.Injective φ) (c : ℕ) :
    (∀ j, Measurable (fun ω ↦ coinEval (φ j) ω)) ∧
    iIndepFun (fun j ω ↦ coinEval (φ j) ω) fairCoinSpace ∧
    ∀ j, fairCoinSpace.map (fun ω ↦ coinEval (φ j) ω) = fairCoinSpace.map (coinEval c) :=
  ⟨fun _ ↦ measurable_coinEval _, iIndepFun_coinEval_comp hφ,
    fun _ ↦ (map_coinEval _).trans (map_coinEval c).symm⟩

private lemma streams_iid_and_indep {α : Type*} [MeasurableSpace α] {w : (ℕ → Bool) → α}
    (hw : Measurable[TauCeti.Probability.blockSigma coinEval {n | n % 4 = 0}] w) (J₁ J₂ : ℕ) :
    ((∀ j, Measurable (streamZeta₁ J₁ j)) ∧ iIndepFun (streamZeta₁ J₁) fairCoinSpace ∧
      ∀ j, fairCoinSpace.map (streamZeta₁ J₁ j) = fairCoinSpace.map (coinEval 1)) ∧
    ((∀ j, Measurable (streamXi₁ J₂ j)) ∧ iIndepFun (streamXi₁ J₂) fairCoinSpace ∧
      ∀ j, fairCoinSpace.map (streamXi₁ J₂ j) = fairCoinSpace.map (coinEval 0)) ∧
    ((∀ i, Measurable (streamXi₂ i)) ∧ iIndepFun streamXi₂ fairCoinSpace ∧
      ∀ i, fairCoinSpace.map (streamXi₂ i) = fairCoinSpace.map (coinEval 0)) ∧
    IndepFun w (fun ω j ↦ streamZeta₁ J₁ j ω) fairCoinSpace ∧
    IndepFun (fun ω ↦ (w ω, fun j ↦ streamZeta₁ J₁ j ω))
      (fun ω j ↦ streamXi₁ J₂ j ω) fairCoinSpace ∧
    IndepFun (fun ω ↦ (w ω, (fun j ↦ streamZeta₁ J₁ j ω), (fun j ↦ streamXi₁ J₂ j ω)))
      (fun ω i ↦ streamXi₂ i ω) fairCoinSpace := by
  let B₀ : Set ℕ := {n | n % 4 = 0}; let B₁ : Set ℕ := {n | n % 4 = 1}
  let B₂ : Set ℕ := {n | n % 4 = 2}; let B₃ : Set ℕ := {n | n % 4 = 3}
  let mono {S T : Set ℕ} (h : S ⊆ T) := TauCeti.Probability.blockSigma_mono (Z := coinEval) h
  have hZ₁ := measurable_pi_blockSigma (S := B₁) (φ := fun j : Fin J₁ ↦ 4 * j.1 + 1) fun j ↦
    show (4 * j.1 + 1) % 4 = 1 by omega
  have hX₁ := measurable_pi_blockSigma (S := B₂) (φ := fun j : Fin J₂ ↦ 4 * j.1 + 2) fun j ↦
    show (4 * j.1 + 2) % 4 = 2 by omega
  have hX₂ := measurable_pi_blockSigma (S := B₃) (φ := fun i : ℕ ↦ 4 * i + 3) fun i ↦
    show (4 * i + 3) % 4 = 3 by omega
  refine ⟨coinStream_iid _ (fun _ _ h ↦ Fin.ext (by omega)) 1,
    coinStream_iid _ (fun _ _ h ↦ Fin.ext (by omega)) 0,
    coinStream_iid _ (fun _ _ h ↦ by omega) 0,
    indepFun_of_blockSigma_coinEval (Set.disjoint_left.mpr fun n h0 h1 ↦ by
      change n % 4 = 0 at h0; change n % 4 = 1 at h1; omega) hw hZ₁,
    indepFun_of_blockSigma_coinEval (Set.disjoint_left.mpr fun n h01 h2 ↦ by
      change n % 4 = 0 ∨ n % 4 = 1 at h01; change n % 4 = 2 at h2; omega)
      ((hw.mono (mono subset_union_left) le_rfl).prodMk
        (hZ₁.mono (mono subset_union_right) le_rfl)) hX₁,
    indepFun_of_blockSigma_coinEval (Set.disjoint_left.mpr fun n h012 h3 ↦ by
      change n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 at h012; change n % 4 = 3 at h3; omega)
      ((hw.mono (mono (T := B₀ ∪ (B₁ ∪ B₂)) subset_union_left) le_rfl).prodMk
        ((hZ₁.mono (mono (subset_union_left.trans subset_union_right)) le_rfl).prodMk
          (hX₁.mono (mono (subset_union_right.trans subset_union_right)) le_rfl))) hX₂⟩

/-! ### Part 1: Joint Non-Vacuity Instantiation of Stochastic Bilevel Rates -/

/-- Upper-level ReLU objective witness `sampleAssElipGradsel` indexed over
`sampleAssContlip.openLambda`. -/
noncomputable def sampleBilevelElipGradsel :
    AssElipGradsel Real.semialgebraicOMinimalStructure 2 2 2 sampleAssContlip.openLambda :=
  let E₀ := sampleAssElipGradsel; let hO := sampleAssContlip_openLambda.symm
  { eSeq := E₀.eSeq, eDerivSeq := E₀.eDerivSeq, eMap := E₀.eMap, lipE := E₀.lipE,
    lipE_nonneg := E₀.lipE_nonneg, definable_E := hO ▸ E₀.definable_E,
    definable_E_seq := fun i ↦ hO ▸ E₀.definable_E_seq i, isSelection := hO ▸ E₀.isSelection,
    hasFDerivAt := fun i ↦ hO ▸ E₀.hasFDerivAt i, lip_deriv := fun i ↦ hO ▸ E₀.lip_deriv i }
@[simp] theorem sampleBilevelElipGradsel_eSeq :
    sampleBilevelElipGradsel.eSeq = sampleAssElipGradsel.eSeq := by rfl
@[simp] theorem sampleBilevelElipGradsel_eDerivSeq :
    sampleBilevelElipGradsel.eDerivSeq = sampleAssElipGradsel.eDerivSeq := by rfl
@[simp] theorem sampleBilevelElipGradsel_eMap :
    sampleBilevelElipGradsel.eMap = sampleAssElipGradsel.eMap := by rfl
@[simp] theorem sampleBilevelElipGradsel_DE (u l : Euc 2) :
    sampleBilevelElipGradsel.DE u l = sampleAssElipGradsel.DE u l := by rfl
@[simp] theorem sampleBilevelElipGradsel_DE₁ (u l : Euc 2) :
    sampleBilevelElipGradsel.DE₁ u l = sampleAssElipGradsel.DE₁ u l := by rfl

/-- Uniform first-block conservative derivative bound $B_{E,\lambda} = 3/2$ for
`sampleBilevelElipGradsel` on `sampleAssContlip`. -/
theorem sampleAssElip : AssElip sampleAssContlip sampleBilevelElipGradsel :=
  AssElip_iff.mpr fun _ _ ↦ ⟨3 / 2, by norm_num, fun w ↦
    setSupNorm_sampleAssElipGradsel_DE₁_le w _⟩

private noncomputable def sampleNoiseRow : EucSum 2 2 →L[ℝ] Euc 1 :=
  (vecToRow (EuclideanSpace.single (0 : Fin 2) 1)).comp (fst2 2 2)
private noncomputable def sampleEHat (b : Bool) (z : EucSum 2 2) : Euc 1 :=
  sampleAssElipGradsel.eMap z + coinSign b • sampleNoiseRow z
private noncomputable def sampleEHatSeq (b : Bool) (i : Fin 2) (z : EucSum 2 2) : Euc 1 :=
  sampleAssElipGradsel.eSeq i z + (coinSign b • sampleNoiseRow) z
private noncomputable def sampleEHatDerivSeq (b : Bool) (i : Fin 2) (z : EucSum 2 2) :
    EucSum 2 2 →L[ℝ] Euc 1 := sampleAssElipGradsel.eDerivSeq i z + coinSign b • sampleNoiseRow
private noncomputable def sampleEHatDeriv (b : Bool) (z : EucSum 2 2) : EucSum 2 2 →L[ℝ] Euc 1 :=
  sampleEDerivSel z + coinSign b • sampleNoiseRow

private lemma memLp_add_coinSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (a v : E) (c : ℕ) :
    MemLp (fun ω ↦ a + coinSign (coinEval c ω) • v) 2 fairCoinSpace :=
  MemLp.of_bound (measurable_const.add (((Measurable.of_discrete (f := coinSign)).comp
    (measurable_coinEval c)).smul_const v)).aestronglyMeasurable (‖a‖ + ‖v‖)
    (ae_of_all _ fun _ ↦ (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs]))

private lemma integral_add_coinSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a v : E) (c : ℕ) :
    ∫ ω, (a + coinSign (coinEval c ω) • v) ∂fairCoinSpace = a := by
  rw [integral_coinEval c (fun b ↦ a + coinSign b • v), integral_fairCoinMeasure, coinSign_true,
    coinSign_false, one_smul, neg_one_smul, smul_add, smul_add, smul_neg, add_add_add_comm,
    add_neg_cancel, add_zero, ← add_smul]; norm_num

private lemma mem_selectionDeriv_add_const (b : Bool) (z : EucSum 2 2) :
    sampleEHatDeriv b z ∈
      selectionDeriv (sampleEHatSeq b) (sampleEHatDerivSeq b) (sampleEHat b) z := by
  have hmem : sampleEDerivSel z ∈ selectionDeriv sampleAssElipGradsel.eSeq
      sampleAssElipGradsel.eDerivSeq sampleAssElipGradsel.eMap z := by
    simpa only [AssElipGradsel.DE_def, pair2_fst2_snd2] using
      sampleEDerivSel_mem (fst2 2 2 z) (snd2 2 2 z)
  rw [selectionDeriv_def, show activeIndices (sampleEHatSeq b) (sampleEHat b) z =
      activeIndices sampleAssElipGradsel.eSeq sampleAssElipGradsel.eMap z by
    ext i; simp [sampleEHatSeq, sampleEHat]]; rw [selectionDeriv_def] at hmem
  let c : EucSum 2 2 →L[ℝ] Euc 1 := coinSign b • sampleNoiseRow
  let T := convexHull ℝ ((fun i : Fin 2 ↦ sampleEHatDerivSeq b i z) ''
    (activeIndices sampleAssElipGradsel.eSeq sampleAssElipGradsel.eMap z : Set (Fin 2)))
  change sampleEDerivSel z ∈ {A : EucSum 2 2 →L[ℝ] Euc 1 | A + c ∈ T}
  refine convexHull_min ?_ (fun A hA B hB u v hu hv huv ↦ ?_) hmem
  · rintro _ ⟨i, hi, rfl⟩; exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  · change (u • A + v • B) + c ∈ T
    exact (show u • (A + c) + v • (B + c) = (u • A + v • B) + c by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul]) ▸
      (convex_convexHull ℝ _) hA hB hu hv huv

private lemma vecVar_block₁_sampleEHatDeriv (u l : Euc 2) :
    vecVar fairCoinSpace (fun ω ↦ block₁ (sampleEHatDeriv (coinEval 1 ω) (pair2 u l))) = 1 := by
  have hb (b : Bool) : block₁ (sampleEHatDeriv b (pair2 u l)) =
      block₁ (sampleEDerivSel (pair2 u l)) + coinSign b • block₁ sampleNoiseRow := by
    ext x; simp [sampleEHatDeriv]
  have hn : ‖block₁ sampleNoiseRow‖ = 1 := by
    rw [show block₁ sampleNoiseRow = vecToRow (EuclideanSpace.single (0 : Fin 2) 1) by
      ext x; simp [sampleNoiseRow], norm_vecToRow]; simp
  have hmean : ∫ ω, block₁ (sampleEHatDeriv (coinEval 1 ω) (pair2 u l)) ∂fairCoinSpace =
      block₁ (sampleEDerivSel (pair2 u l)) := by simp_rw [hb]; exact integral_add_coinSign _ _ 1
  have hsq (ω : ℕ → Bool) : ‖block₁ (sampleEHatDeriv (coinEval 1 ω) (pair2 u l)) -
      block₁ (sampleEDerivSel (pair2 u l))‖ ^ 2 = (1 : ℝ) := by
    rw [hb, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_coinSign, hn, mul_one, one_pow]
  rw [vecVar_def, hmean]; simp_rw [hsq]; simp [probReal_univ]

/-- Genuine positive-variance stochastic upper-level estimator witness (`AssEstoch`) on
`fairCoinSpace` with strictly positive first-block gradient variance $\sigma_{E,1} = 1$. -/
noncomputable def sampleAssEstoch :
    AssEstoch sampleAssContlip sampleBilevelElipGradsel fairCoinSpace (coinEval 1) :=
  { eDerivSel := sampleEDerivSel, eDerivSel_mem := fun u l _ ↦ sampleEDerivSel_mem u l,
    measurable_eDerivSel := measurable_sampleEDerivSel_pair2, eHat := sampleEHat,
    DE_hat := fun b ↦ selectionDeriv (sampleEHatSeq b) (sampleEHatDerivSeq b) (sampleEHat b),
    eHatDeriv := sampleEHatDeriv,
    isConservativeDeriv_eHat := fun b ↦ by
      let E₀ := sampleAssElipGradsel; let U := snd2 2 2 ⁻¹' sampleAssContlip.openLambda
      have hsel : IsContinuousSelection U (sampleEHatSeq b) (sampleEHat b) := by
        dsimp only [U]; rw [sampleAssContlip_openLambda]
        exact ⟨E₀.isSelection.1.add (coinSign b • sampleNoiseRow).continuous.continuousOn,
          fun z hz ↦ (E₀.isSelection.2 z hz).imp fun _ hi ↦
            congrArg (· + coinSign b • sampleNoiseRow z) hi⟩
      have hfderiv (i : Fin 2) (z : EucSum 2 2) (hz : z ∈ U) :
          HasFDerivAt (sampleEHatSeq b i) (sampleEHatDerivSeq b i z) z := by
        dsimp only [U] at hz; rw [sampleAssContlip_openLambda] at hz
        exact (E₀.hasFDerivAt i z hz).add (coinSign b • sampleNoiseRow).hasFDerivAt
      have hcontD (i : Fin 2) : ContinuousOn (sampleEHatDerivSeq b i) U := by
        dsimp only [U]; rw [sampleAssContlip_openLambda]
        exact (LipschitzOnWith.of_dist_le_mul (K := ⟨E₀.lipE, E₀.lipE_nonneg⟩) fun z₁ hz₁ z₂ hz₂ ↦
          by rw [dist_eq_norm, dist_eq_norm]; exact E₀.lip_deriv i z₁ hz₁ z₂ hz₂).continuousOn.add
          continuousOn_const
      exact isConservativeDeriv_selectionDeriv
        (isOpen_snd2_preimage sampleAssContlip.isOpen_O) hsel hfderiv hcontD,
    eHatDeriv_mem := fun b z _ ↦ mem_selectionDeriv_add_const b z,
    sigmaE1 := 1, sigmaE2 := 0, sigmaE1_nonneg := zero_le_one, sigmaE2_nonneg := le_rfl,
    measurable_ζ := measurable_coinEval 1,
    measurable_eHat := by
      have he : Continuous sampleAssElipGradsel.eMap := continuousOn_univ.mp
        (by simpa only [preimage_univ] using sampleAssElipGradsel.isSelection.1)
      have hp : Measurable (fun p : Bool × Euc 2 × Euc 2 ↦ pair2 p.2.1 p.2.2) :=
        continuous_pair2.measurable.comp measurable_snd
      exact (he.measurable.comp hp).add (((Measurable.of_discrete (f := coinSign)).comp
        measurable_fst).smul (sampleNoiseRow.continuous.measurable.comp hp)),
    measurable_eHatDeriv := (measurable_sampleEDerivSel_pair2.comp measurable_snd).add
      (((Measurable.of_discrete (f := coinSign)).comp measurable_fst).smul_const sampleNoiseRow),
    memLp_eHat := fun _ _ ↦ memLp_add_coinSign _ _ 1,
    memLp_eHatDeriv := fun _ _ ↦ memLp_add_coinSign _ _ 1,
    unbiased_eHat := fun _ _ _ ↦ integral_add_coinSign _ _ 1,
    unbiased_eHatDeriv := fun _ _ _ ↦ integral_add_coinSign _ _ 1,
    var_eHatDeriv₁ := fun u l _ ↦ (vecVar_block₁_sampleEHatDeriv u l).le,
    var_eHatDeriv₂ := fun u l _ ↦ by
      have h2 (b : Bool) : block₂ (sampleEHatDeriv b (pair2 u l)) =
          block₂ (sampleEDerivSel (pair2 u l)) := by ext y; simp [sampleEHatDeriv, sampleNoiseRow]
      simp_rw [h2]; simp [vecVar_def, probReal_univ] }
@[simp] theorem sampleAssEstoch_sigmaE1 : sampleAssEstoch.sigmaE1 = 1 := by rfl
@[simp] theorem sampleAssEstoch_sigmaE2 : sampleAssEstoch.sigmaE2 = 0 := by rfl

/-- Strictly positive upper-level gradient variance
$\mathrm{Var}[\partial_1 \hat{E}_{\zeta}(0, 0)] = 1 > 0$. -/
theorem vecVar_sampleAssEstoch_zero :
    vecVar fairCoinSpace
      (fun ω ↦ block₁ (sampleAssEstoch.eHatDeriv (coinEval 1 ω) (pair2 0 0))) = 1 :=
  vecVar_block₁_sampleEHatDeriv 0 0

/-- Joint non-vacuity instantiation of `nsid_bilevel_rate` at $\lambda = 0 \in \Lambda$ with
active nonsmooth kinks on both levels, strictly positive estimator variances (`= 1`) on both
levels, random inner sequence $w_t$ of exact MSE $(t + 1)^{-1}$, and three independent coin
streams. -/
theorem nonvacuity_nsid_bilevel_rate :
    let C := sampleAssContlip; let E := sampleBilevelElipGradsel
    let V := sampleAssVariance; let S := sampleAssEstoch
    let l : Euc 2 := 0; let wStar := C.fixedPointSol l; let κ : ℝ := (1 - C.q)⁻¹
    let β : ℝ := 2 / (1 - C.q ^ 2); let η : ℕ → ℝ := fun j ↦
      β / (2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2) + j)
    let wSeq : ℕ → (ℕ → Bool) → Euc 2 := fun t ω ↦
      (((t : ℝ) + 1)⁻¹).sqrt • (coinSign (coinEval (4 * t + 4) ω) • EuclideanSpace.single 0 1)
    let hatGrad : ℕ → (ℕ → Bool) → (Euc 2 →L[ℝ] Euc 1) := fun t ω ↦
      nsidBilevelOutput C V.tHat V.tHatDeriv S.eHatDeriv l (wSeq t ω) η
        (fun j : Fin t ↦ coinEval (4 * j.1 + 1) ω) (fun j : Fin t ↦ coinEval (4 * j.1 + 2) ω)
        (fun i ↦ coinEval (4 * i + 3) ω) t
    l ∈ C.Λ ∧
    (activeIndices (fun i z ↦ reluPieceCLM i z) reluSampleG (pair2 wStar l)).card = 2 ∧
    (activeIndices E.eSeq E.eMap (pair2 wStar l)).card = 2 ∧
    vecVar fairCoinSpace (fun ω ↦ V.tHat (coinEval 0 ω) (pair2 0 0)) = 1 ∧
    vecVar fairCoinSpace (fun ω ↦ block₁ (S.eHatDeriv (coinEval 1 ω) (pair2 0 0))) = 1 ∧
    (∀ t : ℕ, ∫ ω, ‖wSeq t ω - wStar‖ ^ 2 ∂fairCoinSpace = ((t : ℝ) + 1)⁻¹) ∧
    ∃ M₃ ≥ 0, ∀ t ≥ 1,
      Integrable (fun ω ↦ excess ({hatGrad t ω} : Set (Euc 2 →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2) fairCoinSpace ∧
      ∫ ω, excess ({hatGrad t ω} : Set (Euc 2 →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2 ∂fairCoinSpace ≤ M₃ * (κ ^ (5 + (1 : ℝ)) / t) := by
  dsimp only
  let wSeq : ℕ → (ℕ → Bool) → Euc 2 := fun t ω ↦
    (((t : ℝ) + 1)⁻¹).sqrt • (coinSign (coinEval (4 * t + 4) ω) • EuclideanSpace.single 0 1)
  have hlΛ : (0 : Euc 2) ∈ sampleAssContlip.Λ := by simp
  have hp0 : pair2 (sampleAssContlip.fixedPointSol 0) 0 = (0 : EucSum 2 2) := by
    rw [sampleAssContlip_fixedPointSol_zero]; exact WithLp.ofLp_injective 2 rfl
  have hw_B₀ (t : ℕ) :
      Measurable[TauCeti.Probability.blockSigma coinEval {n | n % 4 = 0}] (wSeq t) :=
    Measurable.const_smul (Measurable.smul_const ((Measurable.of_discrete (f := coinSign)).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := coinEval) (S := {n | n % 4 = 0})
        (by change (4 * t + 4) % 4 = 0; omega))) (EuclideanSpace.single 0 1 : Euc 2))
      (((t : ℝ) + 1)⁻¹).sqrt
  have hw_meas (t : ℕ) : Measurable (wSeq t) :=
    (hw_B₀ t).mono (TauCeti.Probability.blockSigma_le _ fun n _ ↦ measurable_coinEval n) le_rfl
  have hw_memLp (t : ℕ) : MemLp (wSeq t) 2 fairCoinSpace :=
    MemLp.of_bound (hw_meas t).aestronglyMeasurable (((t : ℝ) + 1)⁻¹).sqrt (ae_of_all _ fun _ ↦ by
      simp [wSeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
  have hw_mse_eq (t : ℕ) :
      ∫ ω, ‖wSeq t ω - sampleAssContlip.fixedPointSol 0‖ ^ 2 ∂fairCoinSpace = ((t : ℝ) + 1)⁻¹ := by
    have he1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : Euc 2)‖ = 1 := by simp
    have hsq (ω : ℕ → Bool) :
        ‖wSeq t ω - sampleAssContlip.fixedPointSol 0‖ ^ 2 = ((t : ℝ) + 1)⁻¹ := by
      dsimp only [wSeq]; rw [sampleAssContlip_fixedPointSol_zero, sub_zero, norm_smul, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_coinSign, he1, mul_one,
        mul_one, Real.sq_sqrt (by positivity)]
    simp_rw [hsq]; simp [probReal_univ]
  have hrho_rate (t : ℕ) (ht : 1 ≤ t) :
      ((t : ℝ) + 1)⁻¹ ≤ 1 * (1 - sampleAssContlip.q)⁻¹ ^ (1 : ℝ) / t := by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [sampleAssContlip_q]; norm_num
    exact (inv_anti₀ ht_pos (by linarith)).trans
      ((one_div (t : ℝ)).symm.trans_le (div_le_div_of_nonneg_right (by norm_num) ht_pos.le))
  obtain ⟨_, hpoly⟩ := nsid_bilevel_rate (rho := fun t ↦ ((t : ℝ) + 1)⁻¹)
    sampleAssElip sampleAssVariance sampleAssEstoch hlΛ (fun _ ↦ by positivity)
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    wSeq hw_meas hw_memLp (fun t ↦ (hw_mse_eq t).le)
  obtain ⟨_, M₃, hM₃0, hM₃⟩ := hpoly zero_lt_one zero_le_one hrho_rate
  refine ⟨hlΛ, by rw [hp0, activeIndices_reluSampleG_zero]; simp,
    by simpa only [sampleBilevelElipGradsel_eSeq, sampleBilevelElipGradsel_eMap, hp0] using
      card_activeIndices_sampleAssElipGradsel_zero,
    vecVar_sampleAssVariance_zero, vecVar_sampleAssEstoch_zero, hw_mse_eq, M₃, hM₃0, fun t ht ↦ ?_⟩
  obtain ⟨⟨hζ₁_m, hζ₁_i, hζ₁_l⟩, ⟨hξ₁_m, hξ₁_i, hξ₁_l⟩, ⟨hξ₂_m, hξ₂_i, hξ₂_l⟩,
    hi1, hi2, hi3⟩ := streams_iid_and_indep (hw_B₀ t) t t
  exact hM₃ ht (streamZeta₁ t) (streamXi₁ t) streamXi₂ hζ₁_m hζ₁_i hζ₁_l hξ₁_m hξ₁_i hξ₁_l
    hξ₂_m hξ₂_i hξ₂_l hi1 hi2 hi3

/-! ### Part 2: Genuine-Carrier First-Moment Hypothesis Counterexample -/

/-- Compact convex parameter interval $[-1, 1] \subset \mathbb{R}^1$. -/
def errataLambda : Set (Euc 1) :=
  (eucEquiv 1) ⁻¹' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)
lemma errataLambda_def :
    errataLambda = (eucEquiv 1) ⁻¹' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by rfl
@[simp] lemma mem_errataLambda_iff {l : Euc 1} : l ∈ errataLambda ↔ -1 ≤ l 0 ∧ l 0 ≤ 1 := by
  simp only [errataLambda_def, mem_preimage, mem_univ_pi, mem_Icc, Fin.forall_fin_one]; rfl

private lemma isDefinableEucSum1_univ {D : Real.OMinimalStructure} {p : ℕ}
    {F : EucSum 1 1 → Euc p} (hcoord : ∀ k : Fin p, D.IsDefinableFun Set.univ
      (fun x : Fin 2 → ℝ ↦ F ((eucSumEquiv 1 1).symm ((eucEquiv 2).symm x)) k)) :
    IsDefinableEucSumMap D (snd2 1 1 ⁻¹' (Set.univ : Set (Euc 1))) F := by
  rw [isDefinableEucSumMap_def, isDefinableEucMap_def, preimage_univ, image_univ,
    (eucSumEquiv 1 1).surjective.range_eq, image_univ, (eucEquiv 2).surjective.range_eq,
    isDefinableMap_iff]
  exact ⟨IsDefinable.univ D 2, fun k ↦ (hcoord k).congr fun _ _ ↦ rfl⟩
@[simp] private lemma eucSum2_fst_zero (x : Fin 2 → ℝ) :
    ((eucSumEquiv 1 1).symm ((eucEquiv 2).symm x)).fst 0 = x 0 := rfl
@[simp] private lemma eucSum2_snd_zero (x : Fin 2 → ℝ) :
    ((eucSumEquiv 1 1).symm ((eucEquiv 2).symm x)).snd 0 = x 1 := rfl
private lemma norm_smul_id_eucOne (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ (Euc 1)‖ = |c| := by
  simp [norm_smul, Real.norm_eq_abs]
private lemma selectionDeriv_unique_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (f' : E → (E →L[ℝ] F)) (x : E) :
    selectionDeriv (fun _ : Fin 1 ↦ f) (fun _ ↦ f') f x = {f' x} := by
  rw [selectionDeriv_def, show (activeIndices (fun _ : Fin 1 ↦ f) f x : Set (Fin 1)) = {0} by
    ext i; simp [Fin.eq_zero i], image_singleton, convexHull_singleton]
private lemma definable_smul_fst2 (c : ℝ) : IsDefinableEucSumMap Real.semialgebraicOMinimalStructure
    (snd2 1 1 ⁻¹' (Set.univ : Set (Euc 1))) (c • fst2 1 1) :=
  isDefinableEucSum1_univ fun k ↦ by
    fin_cases k; exact ((IsDefinableFun.const (IsDefinable.univ _ 2) c).mul
      (IsDefinableFun.proj (IsDefinable.univ _ 2) 0)).congr fun _ _ ↦ rfl

/-- One-dimensional semialgebraic lower-level contraction witness with $T(u, \lambda) = u/2$,
$G(u, \lambda) = u$, $q = 1/2$, $w(0) = 0$, and $D_w^{\mathrm{imp}}(0) = \{0\}$. -/
noncomputable def errataContlip :
    AssContlip Real.semialgebraicOMinimalStructure 1 1 1 1 :=
  { openLambda := Set.univ, Λ := errataLambda, isOpen_O := isOpen_univ, subset_O := subset_univ _,
    nonempty_Λ := ⟨0, by simp⟩,
    isClosed_Λ := (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (eucEquiv 1).continuous,
    convex_Λ := (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).linear_preimage
      (eucEquiv 1).toLinearMap,
    tSeq := fun _ ↦ (2 : ℝ)⁻¹ • fst2 1 1, tDerivSeq := fun _ _ ↦ (2 : ℝ)⁻¹ • fst2 1 1,
    tMap := (2 : ℝ)⁻¹ • fst2 1 1, tDerivSel := fun _ ↦ (2 : ℝ)⁻¹ • fst2 1 1,
    gSeq := fun _ ↦ fst2 1 1, gDerivSeq := fun _ _ ↦ fst2 1 1,
    gMap := fst2 1 1, gDerivSel := fun _ ↦ fst2 1 1,
    lipT := 0, lipG := 0, contrT := (2 : ℝ)⁻¹, contrG := 1,
    lipT_nonneg := le_rfl, lipG_nonneg := le_rfl, contrT_nonneg := by positivity,
    contrG_nonneg := zero_le_one, contrT_le_one := by norm_num, contrG_le_one := le_rfl,
    contr_strict := Or.inl (by norm_num),
    definable_T := definable_smul_fst2 _, definable_tSeq := fun _ ↦ definable_smul_fst2 _,
    isSelection_T := ⟨((2 : ℝ)⁻¹ • fst2 1 1).continuous.continuousOn, fun _ _ ↦ ⟨0, rfl⟩⟩,
    hasFDerivAt_T := fun _ _ _ ↦ ((2 : ℝ)⁻¹ • fst2 1 1).hasFDerivAt,
    lip_deriv_T := fun _ _ _ _ _ ↦ by simp, measurable_tDerivSel := measurable_const,
    tDerivSel_mem := fun _ _ ↦ mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr rfl),
    definable_G := one_smul ℝ (fst2 1 1) ▸ definable_smul_fst2 1,
    definable_gSeq := fun _ ↦ one_smul ℝ (fst2 1 1) ▸ definable_smul_fst2 1,
    isSelection_G := ⟨(fst2 1 1).continuous.continuousOn, fun _ _ ↦ ⟨0, rfl⟩⟩,
    hasFDerivAt_G := fun _ _ _ ↦ (fst2 1 1).hasFDerivAt,
    lip_deriv_G := fun _ _ _ _ _ ↦ by simp, measurable_gDerivSel := measurable_const,
    gDerivSel_mem := fun _ _ ↦ mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr rfl),
    contractive_T := fun _ _ _ ↦ by
      rw [selectionDeriv_unique_eq, image_singleton, setSupNorm_singleton,
        show block₁ ((2 : ℝ)⁻¹ • fst2 1 1) = (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Euc 1) by
          ext x; simp, norm_smul_id_eucOne]; norm_num,
    contractive_G := fun _ _ _ ↦ by
      rw [selectionDeriv_unique_eq, image_singleton, setSupNorm_singleton,
        show block₁ (fst2 1 1) = (1 : ℝ) • ContinuousLinearMap.id ℝ (Euc 1) by ext x; simp,
        norm_smul_id_eucOne]; norm_num }
@[simp] theorem errataContlip_openLambda : errataContlip.openLambda = Set.univ := by rfl
@[simp] theorem errataContlip_Λ : errataContlip.Λ = errataLambda := by rfl
@[simp] theorem errataContlip_q : errataContlip.q = (2 : ℝ)⁻¹ := by
  simp [AssContlip.q_def, errataContlip]
@[simp] theorem errataContlip_fixedPointSol_zero : errataContlip.fixedPointSol 0 = 0 :=
  errataContlip.fixedPointSol_eq_of_eq (l := 0) (u := 0) (mem_univ 0)
    (by simp [AssContlip.phi_def, errataContlip])

private lemma block₂_errataDPhi_zero {M : EucSum 1 1 →L[ℝ] Euc 1}
    (hM : M ∈ errataContlip.DPhi (errataContlip.fixedPointSol 0) 0) : block₂ M = 0 := by
  rw [AssContlip.DPhi_def] at hM; obtain ⟨B, hB, C', hC', rfl⟩ := hM
  rw [show B = fst2 1 1 by simpa [errataContlip, selectionDeriv_unique_eq] using hB,
    show C' = (2 : ℝ)⁻¹ • fst2 1 1 by simpa [errataContlip, selectionDeriv_unique_eq] using hC',
    block₂_comp_blockLift]; ext v; simp

@[simp] theorem errataContlip_impConservativeDeriv_zero :
    errataContlip.impConservativeDeriv 0 = {0} := by
  ext X; rw [Set.mem_singleton_iff, errataContlip.mem_impConservativeDeriv_iff]
  refine ⟨fun ⟨M, hM, hX⟩ ↦ by rw [hX, block₂_errataDPhi_zero hM, ContinuousLinearMap.comp_zero],
    fun hX ↦ ?_⟩
  obtain ⟨M, hM⟩ := errataContlip.nonempty_DPhi (errataContlip.fixedPointSol 0) (mem_univ 0)
  exact ⟨M, hM, by rw [hX, block₂_errataDPhi_zero hM, ContinuousLinearMap.comp_zero]⟩

private noncomputable def errataEMap (z : EucSum 1 1) : Euc 1 := (z.fst 0 * z.snd 0) • eucOneUnit
private noncomputable def errataEDeriv (z : EucSum 1 1) : EucSum 1 1 →L[ℝ] Euc 1 :=
  (z.snd 0) • fst2 1 1 + (z.fst 0) • snd2 1 1
private lemma hasFDerivAt_errataEMap (z : EucSum 1 1) :
    HasFDerivAt errataEMap (errataEDeriv z) z := by
  let c₁ : EucSum 1 1 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp (fst2 1 1)
  let c₂ : EucSum 1 1 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp (snd2 1 1)
  refine (((c₁.hasFDerivAt (x := z)).mul (c₂.hasFDerivAt (x := z))).smul_const
    eucOneUnit).congr_fderiv ?_
  ext h i; rw [Fin.eq_zero i]; simp [errataEDeriv, eucOneUnit_def, c₁, c₂]; ring

private lemma norm_errataEDeriv_sub_le (z₁ z₂ : EucSum 1 1) :
    ‖errataEDeriv z₁ - errataEDeriv z₂‖ ≤ 1 * ‖z₁ - z₂‖ := by
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hb1 : block₁ (errataEDeriv z₁ - errataEDeriv z₂) =
      (z₁.snd 0 - z₂.snd 0) • ContinuousLinearMap.id ℝ (Euc 1) := by
    ext x i; rw [Fin.eq_zero i]; simp [errataEDeriv]; ring
  have hb2 : block₂ (errataEDeriv z₁ - errataEDeriv z₂) =
      (z₁.fst 0 - z₂.fst 0) • ContinuousLinearMap.id ℝ (Euc 1) := by
    ext y i; rw [Fin.eq_zero i]; simp [errataEDeriv]; ring
  have hz : ‖z₁ - z₂‖ ^ 2 = (z₁.fst 0 - z₂.fst 0) ^ 2 + (z₁.snd 0 - z₂.snd 0) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Finset.univ_unique]
  rw [norm_block_sq_eq_of_dim_one, hb1, hb2, norm_smul_id_eucOne, norm_smul_id_eucOne, sq_abs,
    sq_abs, hz]; linarith

private lemma definable_errataEMap : IsDefinableEucSumMap Real.semialgebraicOMinimalStructure
    (snd2 1 1 ⁻¹' errataContlip.openLambda) errataEMap :=
  isDefinableEucSum1_univ fun k ↦ by
    fin_cases k; exact ((IsDefinableFun.proj (IsDefinable.univ _ 2) 0).mul
      (IsDefinableFun.proj (IsDefinable.univ _ 2) 1)).congr fun _ _ ↦ by
      simp [errataEMap, eucOneUnit_def]

/-- Smooth semialgebraic bilinear upper-level objective $E(w, \lambda) = (w_0 \lambda_0) e_0$ with
$L_E = 1$. -/
noncomputable def errataElipGradsel :
    AssElipGradsel Real.semialgebraicOMinimalStructure 1 1 1 errataContlip.openLambda :=
  { eSeq := fun _ ↦ errataEMap, eDerivSeq := fun _ ↦ errataEDeriv, eMap := errataEMap,
    lipE := 1, lipE_nonneg := zero_le_one, definable_E := definable_errataEMap,
    definable_E_seq := fun _ ↦ definable_errataEMap,
    isSelection := ⟨fun z _ ↦ (hasFDerivAt_errataEMap z).continuousAt.continuousWithinAt,
      fun _ _ ↦ ⟨0, rfl⟩⟩,
    hasFDerivAt := fun _ z _ ↦ hasFDerivAt_errataEMap z,
    lip_deriv := fun _ z₁ _ z₂ _ ↦ norm_errataEDeriv_sub_le z₁ z₂ }
@[simp] theorem errataElipGradsel_eMap_apply (z : EucSum 1 1) :
    errataElipGradsel.eMap z = (z.fst 0 * z.snd 0) • eucOneUnit := by rfl
private lemma errataElipGradsel_DE_eq (u l : Euc 1) :
    errataElipGradsel.DE u l = {errataEDeriv (pair2 u l)} := by
  rw [AssElipGradsel.DE_def, show errataElipGradsel.eSeq = fun _ : Fin 1 ↦ errataEMap from rfl,
    show errataElipGradsel.eDerivSeq = fun _ : Fin 1 ↦ errataEDeriv from rfl,
    show errataElipGradsel.eMap = errataEMap from rfl, selectionDeriv_unique_eq]

/-- Uniform first-block conservative derivative bound $\lVert D_{E,1}(w, \lambda) \rVert_{\sup} =
|\lambda_0| \le 1$ across all $w \in \mathbb{R}^1$ for every $\lambda \in \Lambda$. -/
theorem errataAssElip : AssElip errataContlip errataElipGradsel := by
  refine AssElip_iff.mpr fun l hl ↦ ⟨1, zero_le_one, fun w ↦ ?_⟩
  rw [errataContlip_Λ, mem_errataLambda_iff] at hl
  change setSupNorm (block₁ '' errataElipGradsel.DE w l) ≤ 1
  rw [errataElipGradsel_DE_eq, image_singleton, setSupNorm_singleton,
    show block₁ (errataEDeriv (pair2 w l)) = (l 0) • ContinuousLinearMap.id ℝ (Euc 1) by
      ext x; simp [errataEDeriv], norm_smul_id_eucOne]
  exact abs_le.mpr hl

/-- At $\lambda = 0$, the composite bilevel implicit conservative derivative of `errataContlip`
and `errataElipGradsel` collapses to $\{0\}$. -/
@[simp] theorem compBilevelImpDeriv_errata_zero :
    compBilevelImpDeriv errataContlip errataElipGradsel 0 = {0} := by
  have hDE0 : errataElipGradsel.DE (errataContlip.fixedPointSol 0) 0 = {0} := by
    rw [errataContlip_fixedPointSol_zero, errataElipGradsel_DE_eq]
    congr 1; ext z; simp [errataEDeriv]
  rw [compBilevelImpDeriv_def, hDE0, errataContlip_impConservativeDeriv_zero]
  ext Y; simp [mem_affineSetMap_iff, show block₂ (0 : EucSum 1 1 →L[ℝ] Euc 1) = 0 from rfl]

/-- Noiseless lower-level estimator witness (`AssVariance`) for `errataContlip`. -/
noncomputable def errataVariance : AssVariance errataContlip fairCoinSpace (coinEval 0) :=
  { tHat := fun _ ↦ errataContlip.tMap, tHatDeriv := fun _ ↦ errataContlip.tDerivSel,
    DT_hat := fun _ ↦ selectionDeriv errataContlip.tSeq errataContlip.tDerivSeq errataContlip.tMap,
    isConservativeDeriv_tHat := fun _ ↦ errataContlip.isConservativeDeriv_T,
    tHatDeriv_mem := fun _ z hz ↦ errataContlip.tDerivSel_mem z hz,
    sigma1 := 0, sigma2 := 0, sigmaDeriv1 := 0, sigmaDeriv2 := 0,
    sigma1_nonneg := le_rfl, sigma2_nonneg := le_rfl,
    sigmaDeriv1_nonneg := le_rfl, sigmaDeriv2_nonneg := le_rfl,
    measurable_ξ := measurable_coinEval 0, measurable_tHatDeriv := measurable_const,
    measurable_tHat := ((2 : ℝ)⁻¹ • fst2 1 1).continuous.measurable.comp
      (continuous_pair2.measurable.comp measurable_snd),
    memLp_tHat := fun _ _ ↦ memLp_const _, memLp_tHatDeriv := fun _ _ ↦ memLp_const _,
    unbiased_tHat := fun _ _ _ ↦ by simp [probReal_univ],
    unbiased_tHatDeriv := fun _ _ _ ↦ by simp [probReal_univ],
    var_tHat := fun _ _ _ ↦ by simp [vecVar_def, probReal_univ],
    var_tHatDeriv₁ := fun _ _ _ ↦ by simp [vecVar_def, probReal_univ],
    var_tHatDeriv₂ := fun _ _ _ ↦ by simp [vecVar_def, probReal_univ] }
@[simp] theorem errataVariance_sigmaDeriv1 : errataVariance.sigmaDeriv1 = 0 := by rfl

private lemma continuous_errataEDeriv_pair2 :
    Continuous (fun p : Euc 1 × Euc 1 ↦ errataEDeriv (pair2 p.1 p.2)) :=
  (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).smul continuous_const).add
    (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).smul continuous_const)

/-- Noiseless upper-level estimator witness (`AssEstoch`) for `errataElipGradsel`. -/
noncomputable def errataEstoch :
    AssEstoch errataContlip errataElipGradsel fairCoinSpace (coinEval 1) :=
  { eDerivSel := errataEDeriv, eHat := fun _ ↦ errataElipGradsel.eMap,
    eHatDeriv := fun _ ↦ errataEDeriv,
    eDerivSel_mem := fun _ _ _ ↦ AssElipGradsel.DE_def _ _ _ ▸
      mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr rfl),
    measurable_eDerivSel := continuous_errataEDeriv_pair2.measurable,
    DE_hat := fun _ ↦ selectionDeriv errataElipGradsel.eSeq errataElipGradsel.eDerivSeq
      errataElipGradsel.eMap,
    isConservativeDeriv_eHat := fun _ ↦ errataElipGradsel.isConservativeDeriv_E
      errataContlip.isOpen_O,
    eHatDeriv_mem := fun _ _ _ ↦ mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr rfl),
    sigmaE1 := 0, sigmaE2 := 0, sigmaE1_nonneg := le_rfl, sigmaE2_nonneg := le_rfl,
    measurable_ζ := measurable_coinEval 1,
    measurable_eHat := (continuous_iff_continuousAt.mpr fun z ↦
      (hasFDerivAt_errataEMap z).continuousAt).measurable.comp
      (continuous_pair2.measurable.comp measurable_snd),
    measurable_eHatDeriv := continuous_errataEDeriv_pair2.measurable.comp measurable_snd,
    memLp_eHat := fun _ _ ↦ memLp_const _, memLp_eHatDeriv := fun _ _ ↦ memLp_const _,
    unbiased_eHat := fun _ _ _ ↦ by simp [probReal_univ],
    unbiased_eHatDeriv := fun _ _ _ ↦ by simp [probReal_univ],
    var_eHatDeriv₁ := fun _ _ _ ↦ by simp [vecVar_def, probReal_univ],
    var_eHatDeriv₂ := fun _ _ _ ↦ by simp [vecVar_def, probReal_univ] }

/-- Rare coin event $\bigcap_{j < 2t} \{\omega(4j) = \mathrm{true}\}$ of probability $4^{-t}$. -/
def rareSpikeEvent (t : ℕ) : Set (ℕ → Bool) := ⋂ j : Fin (2 * t), {ω | coinEval (4 * j.1) ω = true}
lemma rareSpikeEvent_def (t : ℕ) :
    rareSpikeEvent t = ⋂ j : Fin (2 * t), {ω | coinEval (4 * j.1) ω = true} := by rfl
@[simp] lemma mem_rareSpikeEvent_iff {t : ℕ} {ω : ℕ → Bool} :
    ω ∈ rareSpikeEvent t ↔ ∀ j : Fin (2 * t), coinEval (4 * j.1) ω = true := by
  simp [rareSpikeEvent_def]
private lemma measurableSet_rareSpikeEvent_blockSigma (t : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma coinEval {n | n % 4 = 0}] (rareSpikeEvent t) :=
  rareSpikeEvent_def t ▸ MeasurableSet.iInter fun j ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := coinEval) (S := {n | n % 4 = 0})
      (i := 4 * j.1) (by change (4 * j.1) % 4 = 0; omega)
      (MeasurableSet.of_discrete (s := ({true} : Set Bool)))
private lemma measurableSet_rareSpikeEvent (t : ℕ) : MeasurableSet (rareSpikeEvent t) :=
  TauCeti.Probability.blockSigma_le _ (fun n _ ↦ measurable_coinEval n) _
    (measurableSet_rareSpikeEvent_blockSigma t)

/-- Exact probability `(fairCoinSpace (rareSpikeEvent t)).toReal = (4⁻¹ : ℝ) ^ t`. -/
theorem toReal_fairCoinSpace_rareSpikeEvent (t : ℕ) :
    (fairCoinSpace (rareSpikeEvent t)).toReal = (4⁻¹ : ℝ) ^ t := by
  have hind : iIndepFun (fun j : Fin (2 * t) ↦ coinEval (4 * j.1)) fairCoinSpace :=
    iIndepFun_coinEval_comp fun _ _ h ↦ Fin.ext (by omega)
  have hsingle (j : Fin (2 * t)) :
      fairCoinSpace (coinEval (4 * j.1) ⁻¹' ({true} : Set Bool)) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply (measurable_coinEval _) MeasurableSet.of_discrete, map_coinEval,
      fairCoinMeasure_def]; simp
  rw [show rareSpikeEvent t =
      ⋂ j ∈ (Finset.univ : Finset (Fin (2 * t))), coinEval (4 * j.1) ⁻¹' ({true} : Set Bool) by
      ext ω; simp, hind.meas_biInter (fun _ _ ↦ ⟨{true}, MeasurableSet.of_discrete, rfl⟩)]
  simp_rw [hsingle]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, pow_mul]; norm_num

/-- Rare-spike inner iterate sequence taking value $2^t e_0$ on `rareSpikeEvent t` and `0`
otherwise. -/
noncomputable def errataWSeq (t : ℕ) (ω : ℕ → Bool) : Euc 1 :=
  if ∀ j : Fin (2 * t), coinEval (4 * j.1) ω = true then ((2 : ℝ) ^ t) • eucOneUnit else 0
lemma errataWSeq_def : errataWSeq = fun (t : ℕ) (ω : ℕ → Bool) ↦
    if ∀ j : Fin (2 * t), coinEval (4 * j.1) ω = true then ((2 : ℝ) ^ t) • eucOneUnit else 0 := by
  rfl
@[simp] lemma errataWSeq_apply (t : ℕ) (ω : ℕ → Bool) : errataWSeq t ω =
    if ∀ j : Fin (2 * t), coinEval (4 * j.1) ω = true then ((2 : ℝ) ^ t) • eucOneUnit else 0 := by
  rfl
private lemma errataWSeq_eq_indicator (t : ℕ) :
    errataWSeq t = (rareSpikeEvent t).indicator (fun _ ↦ ((2 : ℝ) ^ t) • eucOneUnit) := by
  ext ω; by_cases h : ω ∈ rareSpikeEvent t
  · rw [Set.indicator_of_mem h, errataWSeq_apply,
      ite_eq_left_iff.mpr fun h' ↦ (h' (mem_rareSpikeEvent_iff.mp h)).elim]
  · rw [Set.indicator_of_notMem h, errataWSeq_apply,
      ite_eq_right_iff.mpr fun h' ↦ (h (mem_rareSpikeEvent_iff.mpr h')).elim]
private lemma measurable_errataWSeq_blockSigma (t : ℕ) :
    Measurable[TauCeti.Probability.blockSigma coinEval {n | n % 4 = 0}] (errataWSeq t) :=
  errataWSeq_eq_indicator t ▸ (@measurable_const (Euc 1) (ℕ → Bool) _
    (TauCeti.Probability.blockSigma coinEval {n | n % 4 = 0}) _).indicator
    (measurableSet_rareSpikeEvent_blockSigma t)

/-- Polynomial inner-error bound $\rho_0(t) = 1$ for $t = 0$ and $\rho_0(t) = 2 / t$ for
$t \ge 1$. -/
noncomputable def errataRho (t : ℕ) : ℝ := if t = 0 then 1 else 2 / (t : ℝ)
lemma errataRho_def : errataRho = fun t : ℕ ↦ if t = 0 then 1 else 2 / (t : ℝ) := by rfl
@[simp] lemma errataRho_apply (t : ℕ) : errataRho t = if t = 0 then 1 else 2 / (t : ℝ) := by rfl

private lemma nsidBilevelOutput_errata_eq {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (wVal : Euc 1)
    (η : ℕ → ℝ) (zBatch₁ : Fin J₁ → Bool) (xBatch₁ : Fin J₂ → Bool) (xSeq₂ : ℕ → Bool) (k : ℕ) :
    nsidBilevelOutput errataContlip errataVariance.tHat errataVariance.tHatDeriv
      errataEstoch.eHatDeriv 0 wVal η zBatch₁ xBatch₁ xSeq₂ k =
      (wVal 0) • ContinuousLinearMap.id ℝ (Euc 1) := by
  rw [nsidBilevelOutput_apply]
  have hdPhi₂ : dPhi₂Bar errataContlip errataVariance.tHat errataVariance.tHatDeriv
      xBatch₁ wVal 0 = 0 := by
    rw [dPhi₂Bar_apply, block₂_tDerivBar]
    have ht2 (j : Fin J₂) :
        block₂ (errataVariance.tHatDeriv (xBatch₁ j) (pair2 wVal 0)) = 0 := by
      ext v; simp [errataVariance, errataContlip]
    have hg2 : block₂ (errataContlip.gDerivSel
        (pair2 (tBar errataVariance.tHat xBatch₁ (pair2 wVal 0)) 0)) = 0 := by
      ext v; simp [errataContlip]
    simp_rw [ht2, hg2]; simp
  have hr : nsidOutput errataContlip errataVariance.tHat errataVariance.tHatDeriv 0 wVal
      (rowToVec (block₁ (eBarDeriv errataEstoch.eHatDeriv zBatch₁ (pair2 wVal 0)))) η
      xBatch₁ xSeq₂ k = 0 := by rw [nsidOutput_apply, hdPhi₂, map_zero, zero_apply]
  have heBar : eBarDeriv errataEstoch.eHatDeriv zBatch₁ (pair2 wVal 0) =
      (wVal 0) • snd2 1 1 := by
    rw [eBarDeriv_apply]
    have hterm (j : Fin J₁) :
        errataEstoch.eHatDeriv (zBatch₁ j) (pair2 wVal 0) = (wVal 0) • snd2 1 1 := by
      ext z; simp [errataEstoch, errataEDeriv]
    simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_smul]
  rw [hr, show vecToRow (0 : Euc 1) = 0 by ext x; simp, zero_add, heBar]; ext x; simp

private lemma not_exists_one_le_div (C : ℝ) :
    ¬ ∃ M ≥ 0, ∀ t : ℕ, 1 ≤ t → (1 : ℝ) ≤ M * (C / t) := by
  rintro ⟨M, _, h⟩; let t : ℕ := max 1 (⌈M * C⌉₊ + 1)
  have ht1 : 1 ≤ t := le_max_left 1 _; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hlt : M * C < (t : ℝ) := (Nat.le_ceil _).trans_lt ((lt_add_one _).trans_le
    ((Nat.cast_add_one _).symm.trans_le (Nat.cast_le.mpr (le_max_right 1 _))))
  have hle := h t ht1; rw [← mul_div_assoc, le_div_iff₀ ht_pos, one_mul] at hle; linarith

/-- Genuine-carrier counterexample to the literal first-moment inner-iterate bound in the
statement of stochastic bilevel convergence rates: on `errataContlip`, `errataElipGradsel`,
`errataVariance`, and `errataEstoch` over `fairCoinSpace` at $\lambda = 0 \in \Lambda$, all
standing assumptions, polynomial step-size parameters, independent sample-stream conditions, and
the literal $L^1$ bound $\mathbb{E}[\lVert w_t(0) - w(0) \rVert] \le \rho_0(t) \le \kappa^1 / t$
hold simultaneously, yet the squared excess of `nsidBilevelOutput` over $D_f^{\mathrm{imp}}(0)$
has expectation identically equal to `1`, refuting all three claimed convergence rate bounds. -/
theorem nsid_bilevel_l1_counterexample :
    let C := errataContlip; let E := errataElipGradsel
    let V := errataVariance; let S := errataEstoch
    let l : Euc 1 := 0; let κ : ℝ := (1 - C.q)⁻¹
    let β : ℝ := 2 / (1 - C.q ^ 2)
    let γ : ℝ := 2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2)
    let η₀ : ℕ → ℝ := fun j ↦ β / (γ + j)
    let ζ₁ : ∀ J₁ : ℕ, Fin J₁ → (ℕ → Bool) → Bool := fun _ j ω ↦ coinEval (4 * j.1 + 1) ω
    let ξ₁ : ∀ J₂ : ℕ, Fin J₂ → (ℕ → Bool) → Bool := fun _ j ω ↦ coinEval (4 * j.1 + 2) ω
    let ξ₂ : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ coinEval (4 * i + 3) ω
    let hatGrad : (ℕ → ℝ) → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → (Euc 1 →L[ℝ] Euc 1) :=
      fun η k J₁ J₂ t ω ↦ nsidBilevelOutput C V.tHat V.tHatDeriv S.eHatDeriv l (errataWSeq t ω) η
        (fun j ↦ ζ₁ J₁ j ω) (fun j ↦ ξ₁ J₂ j ω) (fun i ↦ ξ₂ i ω) k
    AssElip C E ∧ l ∈ C.Λ ∧
    (∀ t : ℕ, 0 ≤ errataRho t) ∧ Tendsto errataRho atTop (𝓝 0) ∧
    (∀ t : ℕ, 1 ≤ t → errataRho t ≤ 1 * κ ^ (1 : ℝ) / t) ∧
    (∀ t : ℕ, Measurable (errataWSeq t)) ∧ (∀ t : ℕ, MemLp (errataWSeq t) 2 fairCoinSpace) ∧
    (∀ t : ℕ, ∫ ω, ‖errataWSeq t ω - C.fixedPointSol l‖ ∂fairCoinSpace ≤ errataRho t) ∧
    (∀ J₁ : ℕ, (∀ j, Measurable (ζ₁ J₁ j)) ∧ iIndepFun (ζ₁ J₁) fairCoinSpace ∧
      ∀ j, fairCoinSpace.map (ζ₁ J₁ j) = fairCoinSpace.map (coinEval 1)) ∧
    (∀ J₂ : ℕ, (∀ j, Measurable (ξ₁ J₂ j)) ∧ iIndepFun (ξ₁ J₂) fairCoinSpace ∧
      ∀ j, fairCoinSpace.map (ξ₁ J₂ j) = fairCoinSpace.map (coinEval 0)) ∧
    ((∀ i, Measurable (ξ₂ i)) ∧ iIndepFun ξ₂ fairCoinSpace ∧
      ∀ i, fairCoinSpace.map (ξ₂ i) = fairCoinSpace.map (coinEval 0)) ∧
    (∀ J₁ J₂ t : ℕ,
      IndepFun (errataWSeq t) (fun ω j ↦ ζ₁ J₁ j ω) fairCoinSpace ∧
      IndepFun (fun ω ↦ (errataWSeq t ω, fun j ↦ ζ₁ J₁ j ω))
        (fun ω j ↦ ξ₁ J₂ j ω) fairCoinSpace ∧
      IndepFun (fun ω ↦ (errataWSeq t ω, (fun j ↦ ζ₁ J₁ j ω), (fun j ↦ ξ₁ J₂ j ω)))
        (fun ω i ↦ ξ₂ i ω) fairCoinSpace) ∧
    (∀ (η : ℕ → ℝ) {k J₁ J₂ : ℕ} (t : ℕ), 1 ≤ k → 1 ≤ J₁ → 1 ≤ J₂ →
      ∫ ω, excess ({hatGrad η k J₁ J₂ t ω} : Set (Euc 1 →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2 ∂fairCoinSpace = 1) ∧
    ¬ (∃ M₁ ≥ 0, ∀ {k J₁ J₂ : ℕ} (t : ℕ), 1 ≤ k → 1 ≤ J₁ → 1 ≤ J₂ →
      ∫ ω, excess ({hatGrad η₀ k J₁ J₂ t ω} : Set (Euc 1 →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2 ∂fairCoinSpace ≤
        M₁ * (κ ^ 5 / k + κ ^ 4 * ((J₂ : ℝ)⁻¹ + errataRho t) + κ ^ 2 / J₁)) ∧
    ¬ (∃ M₂ ≥ 0, ∀ {k J₁ J₂ t : ℕ}, 1 ≤ k → 1 ≤ J₁ → 1 ≤ J₂ → 1 ≤ t →
      ∫ ω, excess ({hatGrad η₀ k J₁ J₂ t ω} : Set (Euc 1 →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2 ∂fairCoinSpace ≤
        M₂ * (κ ^ 2 / J₁ + κ ^ 5 * ((k : ℝ)⁻¹ + (J₂ : ℝ)⁻¹ + κ ^ (1 : ℝ) / t))) ∧
    ¬ (∃ M₃ ≥ 0, ∀ t ≥ 1,
      ∫ ω, excess ({hatGrad η₀ t t t t ω} : Set (Euc 1 →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2 ∂fairCoinSpace ≤ M₃ * (κ ^ (5 + (1 : ℝ)) / t)) := by
  dsimp only
  have hlΛ : (0 : Euc 1) ∈ errataContlip.Λ := by simp
  have hκ_eq : (1 - errataContlip.q)⁻¹ = 2 := by rw [errataContlip_q]; norm_num
  have hrho_nn (t : ℕ) : 0 ≤ errataRho t := by rw [errataRho_apply]; split_ifs <;> positivity
  have hrho_lim : Tendsto errataRho atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℕ ↦ 2 / (t : ℝ)) atTop (𝓝 (2 * 0)) :=
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr
        fun t ↦ (div_eq_mul_inv 2 (t : ℝ)).symm
    rw [mul_zero] at h0
    exact h0.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ by
      rw [errataRho_apply, ite_eq_right_iff.mpr (by omega)]⟩)
  have hrho_rate (t : ℕ) (ht : 1 ≤ t) :
      errataRho t ≤ 1 * (1 - errataContlip.q)⁻¹ ^ (1 : ℝ) / t := by
    rw [errataRho_apply, hκ_eq]; simp [show t ≠ 0 by omega]
  have hw_meas (t : ℕ) : Measurable (errataWSeq t) :=
    (measurable_errataWSeq_blockSigma t).mono
      (TauCeti.Probability.blockSigma_le _ fun n _ ↦ measurable_coinEval n) le_rfl
  have hw_lp (t : ℕ) : MemLp (errataWSeq t) 2 fairCoinSpace :=
    MemLp.of_bound (hw_meas t).aestronglyMeasurable ((2 : ℝ) ^ t) (ae_of_all _ fun ω ↦ by
      rw [errataWSeq_apply]; split_ifs <;>
        simp [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ t)])
  have hw_l1 (t : ℕ) :
      ∫ ω, ‖errataWSeq t ω - errataContlip.fixedPointSol 0‖ ∂fairCoinSpace ≤ errataRho t := by
    have hind_norm : (fun ω ↦ ‖errataWSeq t ω - errataContlip.fixedPointSol 0‖) =
        (rareSpikeEvent t).indicator (fun _ ↦ (2 : ℝ) ^ t) := by
      ext ω; rw [errataContlip_fixedPointSol_zero, sub_zero, errataWSeq_eq_indicator]
      by_cases h : ω ∈ rareSpikeEvent t <;>
        simp [h, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ t)]
    rw [hind_norm, integral_indicator_const _ (measurableSet_rareSpikeEvent t),
      Measure.real_def, toReal_fairCoinSpace_rareSpikeEvent, smul_eq_mul, ← mul_pow,
      show (4⁻¹ : ℝ) * 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, errataRho_apply]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim]
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
      exact (inv_anti₀ ht_pos (by exact_mod_cast Nat.lt_two_pow_self.le)).trans
        ((one_div (t : ℝ)).symm.trans_le (div_le_div_of_nonneg_right one_le_two ht_pos.le))
  have hmse_one (η : ℕ → ℝ) {k J₁ J₂ : ℕ} (t : ℕ) (_ : 1 ≤ k) (hJ₁ : 1 ≤ J₁) (_ : 1 ≤ J₂) :
      ∫ ω, excess ({(nsidBilevelOutput errataContlip errataVariance.tHat errataVariance.tHatDeriv
          errataEstoch.eHatDeriv 0 (errataWSeq t ω) η (fun j : Fin J₁ ↦ coinEval (4 * j.1 + 1) ω)
          (fun j : Fin J₂ ↦ coinEval (4 * j.1 + 2) ω) (fun i ↦ coinEval (4 * i + 3) ω) k)} :
        Set (Euc 1 →L[ℝ] Euc 1))
        (compBilevelImpDeriv errataContlip errataElipGradsel 0) ^ 2 ∂fairCoinSpace = 1 := by
    have he0 (c : ℝ) : (c • eucOneUnit) 0 = c := by simp [eucOneUnit_def]
    trans ∫ ω, (rareSpikeEvent t).indicator (fun _ ↦ (4 : ℝ) ^ t) ω ∂fairCoinSpace
    · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
      rw [nsidBilevelOutput_errata_eq hJ₁, compBilevelImpDeriv_errata_zero,
        excess_singleton_singleton, dist_zero_right, norm_smul_id_eucOne, sq_abs,
        errataWSeq_eq_indicator]
      by_cases hω : ω ∈ rareSpikeEvent t
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, he0, pow_right_comm]; norm_num
      · simp [hω]
    · rw [integral_indicator_const _ (measurableSet_rareSpikeEvent t), Measure.real_def,
        toReal_fairCoinSpace_rareSpikeEvent, smul_eq_mul, ← mul_pow]; norm_num
  refine ⟨errataAssElip, hlΛ, hrho_nn, hrho_lim, hrho_rate, hw_meas, hw_lp, hw_l1,
    fun J₁ ↦ (streams_iid_and_indep (measurable_errataWSeq_blockSigma 0) J₁ 0).1,
    fun J₂ ↦ (streams_iid_and_indep (measurable_errataWSeq_blockSigma 0) 0 J₂).2.1,
    (streams_iid_and_indep (measurable_errataWSeq_blockSigma 0) 0 0).2.2.1,
    fun J₁ J₂ t ↦ (streams_iid_and_indep (measurable_errataWSeq_blockSigma t) J₁ J₂).2.2.2,
    hmse_one, ?_, ?_, ?_⟩
  · rintro ⟨M₁, hM₁0, hM₁⟩; refine not_exists_one_le_div 84 ⟨M₁, hM₁0, fun t ht ↦ ?_⟩
    have h1 := @hM₁ t t t t ht ht ht
    rw [hmse_one _ t ht ht ht, hκ_eq, errataRho_apply, ite_eq_right_iff.mpr (by omega)] at h1
    refine h1.trans_eq ?_; field_simp [show (t : ℝ) ≠ 0 by positivity]; ring
  · rintro ⟨M₂, hM₂0, hM₂⟩; refine not_exists_one_le_div 132 ⟨M₂, hM₂0, fun t ht ↦ ?_⟩
    have h2 := @hM₂ t t t t ht ht ht ht
    rw [hmse_one _ t ht ht ht, hκ_eq] at h2; norm_num at h2
    refine h2.trans_eq ?_; field_simp [show (t : ℝ) ≠ 0 by positivity]; ring
  · rintro ⟨M₃, hM₃0, hM₃⟩; refine not_exists_one_le_div 64 ⟨M₃, hM₃0, fun t ht ↦ ?_⟩
    have h3 := hM₃ t ht; rw [hmse_one _ t ht ht ht, hκ_eq] at h3; norm_num at h3; exact h3

end Papers.arxiv_2403_11687
