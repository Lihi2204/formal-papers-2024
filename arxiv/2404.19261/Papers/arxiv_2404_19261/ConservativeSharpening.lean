module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v2), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.MinibatchMoments
public import Papers.arxiv_2404_19261.QuadraticModel
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration

/-!
# Conservative Sharpening in the Quadratic Regression Model

Formalizes Section 3.2 and Appendices B.2–B.3 (Theorem 3.1,
Eqs. (16)–(17)) of Atish Agarwala and Jeffrey Pennington, *High dimensional analysis reveals
conservative sharpening and a stochastic edge of stability* (`arXiv:2404.19261v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_19261.symmCurvature_entry_memLp`,
  `Papers.arxiv_2404_19261.integral_symmCurvature_entry`,
  `Papers.arxiv_2404_19261.integral_symmCurvature_mul_entry`: $L^4$ regularity, zero mean, and
  symmetric entrywise second moments of the random curvature matrices $\mathbf{M}_\gamma$.
- `Papers.arxiv_2404_19261.meanZeroVarResidual_entry_memLp`,
  `Papers.arxiv_2404_19261.integral_meanZeroVarResidual_entry`,
  `Papers.arxiv_2404_19261.integral_meanZeroVarResidual_mul_entry`: $L^4$ regularity and
  coordinate moments of $\mathbf{z}_0$.
- `Papers.arxiv_2404_19261.cons_sharp_firstDeriv`: exact expectation formula for
  $\Delta_1 \hat{\lambda}_{\alpha, 0}$ (Theorem 3.1, Eq. (16); the $O(D^{-1})$ remainder vanishes
  identically at step $0$).
- `Papers.arxiv_2404_19261.fullBatchSecondDerivExpect`,
  `Papers.arxiv_2404_19261.cons_sharp_secondDeriv_exact`,
  `Papers.arxiv_2404_19261.cons_sharp_secondDeriv_isBigO`: exact and $O(\eta^4)$ asymptotic
  formulae for $\mathbb{E}[\Delta_2 \hat{\sigma}_{\alpha, 0}] - d_2(\eta)$ (Theorem 3.1, Eq. (17)
  with prefactor $-(B^{-1} - D^{-1})$ and finite-$P$ cubic curvature correction).

## Source correspondence

- Section 3.2 & Appendix B.2 (`sgd_eos.tex:738-750`, `sgd_eos.tex:2083-2114`):
  `cons_sharp_firstDeriv`.
- Section 3.2 & Appendix B.3 (`sgd_eos.tex:753-760`, `sgd_eos.tex:2116-2194`):
  `fullBatchSecondDerivExpect`, `cons_sharp_secondDeriv_exact`, `cons_sharp_secondDeriv_isBigO`.

## Formalization notes

See `Papers/arxiv_2404_19261/README.md` (`## Formalization Notes`, item 7) for Theorem 3.1 Eq. (17):
the full-batch subtraction requires $-(B^{-1} - D^{-1})$ rather than $-B^{-1}$ and finite-$P$
models carry an additional $O(1)$-in-$P$ cubic curvature contribution.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

/-! ### 1. Full-batch baseline, quartic remainder, and independence/integrability helpers -/

/-- Full-batch expected discrete second derivative $d_2(\eta)$ ($\beta = 1$, i.e. $B = D$ and
$\mathbf{P}_t = \mathbf{I}$). -/
noncomputable def fullBatchSecondDerivExpect {D P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ) (z₀ : Ω → Fin D → ℝ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) (w' : Fin D → ℝ) (v' : Fin P → ℝ) (η : ℝ) : ℝ :=
  ∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue w' v'
    (quadSgdState η D (fun _ _ ↦ minibatchDiagMatrix Finset.univ) Q z₀ J₀ t ω).2) 0 ∂μ

theorem fullBatchSecondDerivExpect_def {D P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ) (z₀ : Ω → Fin D → ℝ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) (w' : Fin D → ℝ) (v' : Fin P → ℝ) (η : ℝ) :
    fullBatchSecondDerivExpect μ Q z₀ J₀ w' v' η = ∫ ω, discreteSecondDeriv (fun t ↦
      approxSingularValue w' v' (quadSgdState η D (fun _ _ ↦ minibatchDiagMatrix Finset.univ)
        Q z₀ J₀ t ω).2) 0 ∂μ := by rfl

/-- Quartic $\eta^4$ coefficient $c_4(\omega)$ in the exact expansion of
$\Delta_2 \hat{\sigma}_{\alpha, 0}(\omega)$. -/
noncomputable def secondDerivQuarticCoeff {D P : ℕ} (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (w' : Fin D → ℝ)
    (v' : Fin P → ℝ) (ω : Ω) : ℝ :=
  let g₀ := J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω);
  (2 * (B : ℝ) ^ 4)⁻¹ * (w' ⬝ᵥ curvatureBilin (Q ω)
    ((curvatureLeft (Q ω) g₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ curvatureBilin (Q ω) g₀ g₀)) v')

theorem secondDerivQuarticCoeff_def {D P : ℕ} (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (w' : Fin D → ℝ)
    (v' : Fin P → ℝ) (ω : Ω) :
    secondDerivQuarticCoeff B Pseq Q z₀ J₀ w' v' ω =
      let g₀ := J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω);
      (2 * (B : ℝ) ^ 4)⁻¹ * (w' ⬝ᵥ curvatureBilin (Q ω)
        ((curvatureLeft (Q ω) g₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ curvatureBilin (Q ω) g₀ g₀)) v') := by rfl

private lemma indepFun_middle_of_indepFun_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (mX : Measurable X) (mY : Measurable Y) (mZ : Measurable Z)
    (h1 : IndepFun X (fun ω ↦ (Y ω, Z ω)) μ) (h2 : IndepFun Y Z μ) :
    IndepFun Y (fun ω ↦ (X ω, Z ω)) μ := by
  have hXZ := h1.comp measurable_id measurable_snd
  have hmap_XZ := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mZ.aemeasurable).mp hXZ
  have hmap_YZ := (indepFun_iff_map_prod_eq_prod_map_map mY.aemeasurable mZ.aemeasurable).mp h2
  have hmap_XYZ : μ.map (fun ω ↦ (X ω, (Y ω, Z ω))) =
      (μ.map X).prod ((μ.map Y).prod (μ.map Z)) := by
    rw [← hmap_YZ]
    exact (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable (mY.prodMk mZ).aemeasurable).mp h1
  have := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr ‹_›
  have := (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).mpr ‹_›
  have := (Measure.isProbabilityMeasure_map_iff mZ.aemeasurable).mpr ‹_›
  have := (Measure.isProbabilityMeasure_map_iff (mX.prodMk mZ).aemeasurable).mpr ‹_›
  rw [indepFun_iff_map_prod_eq_prod_map_map mY.aemeasurable (mX.prodMk mZ).aemeasurable]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hmset : MeasurableSet {p : α × β × γ | p.2.1 ∈ s ∧ (p.1, p.2.2) ∈ t} :=
    (hs.preimage (measurable_fst.comp measurable_snd)).inter
      (ht.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmap1 : μ.map (fun ω ↦ (Y ω, (X ω, Z ω))) (s ×ˢ t) =
      μ.map (fun ω ↦ (X ω, (Y ω, Z ω))) {p | p.2.1 ∈ s ∧ (p.1, p.2.2) ∈ t} := by
    rw [Measure.map_apply (mY.prodMk (mX.prodMk mZ)) (hs.prod ht),
      Measure.map_apply (mX.prodMk (mY.prodMk mZ)) hmset]; rfl
  rw [hmap1, hmap_XYZ, Measure.prod_apply hmset]
  have hinner : ∀ x : α, ((μ.map Y).prod (μ.map Z))
      (Prod.mk x ⁻¹' {p : α × β × γ | p.2.1 ∈ s ∧ (p.1, p.2.2) ∈ t}) =
      μ.map Y s * μ.map Z {z | (x, z) ∈ t} := fun x ↦ by
    have hpre : MeasurableSet {q : β × γ | q.1 ∈ s ∧ (x, q.2) ∈ t} :=
      (hs.preimage measurable_fst).inter (ht.preimage (measurable_const.prodMk measurable_snd))
    change ((μ.map Y).prod (μ.map Z)) {q : β × γ | q.1 ∈ s ∧ (x, q.2) ∈ t} = _
    rw [Measure.prod_apply hpre, show (fun y : β ↦ μ.map Z (Prod.mk y ⁻¹'
        {q : β × γ | q.1 ∈ s ∧ (x, q.2) ∈ t})) = s.indicator (fun _ ↦ μ.map Z {z | (x, z) ∈ t})
      from funext fun y ↦ by by_cases hy : y ∈ s <;> simp [hy],
      lintegral_indicator hs, setLIntegral_const, mul_comm]
  simp_rw [hinner]
  change (∫⁻ x : α, μ.map Y s * μ.map Z (Prod.mk x ⁻¹' t) ∂μ.map X) =
    μ.map Y s * μ.map (fun ω ↦ (X ω, Z ω)) t
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht), hmap_XZ, Measure.prod_apply ht]

section PrivateEnsembleHelpers

variable {D r P B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq)
  {σ : Fin r → ℝ} {V : ℝ → ℝ} {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
  (hM : IsSymmetricCurvatureEnsemble σ V μ M) {Vz : ℝ} {z₀ : Ω → Fin D → ℝ}
  (hz : IsMeanZeroVarResidual Vz μ z₀)
  (hIndPMz : IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ)
  (hIndMz : IndepFun (fun ω γ ↦ M γ ω) z₀ μ)

include hIndPMz in
private lemma indepFun_P0_z₀ : IndepFun (Pseq 0) z₀ μ :=
  hIndPMz.comp (measurable_pi_apply 0) measurable_snd

include hP hM hz hIndPMz

private lemma indepFun_P1_P0_M_z₀ :
    IndepFun (Pseq 1) (fun ω ↦ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) μ := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with ⟨_, hM_meas, _⟩
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨hz_meas, _⟩
  exact (indepFun_middle_of_indepFun_prod
    ((measurable_pi_iff.mpr fun γ ↦ Matrix.measurable_iff.mpr (hM_meas γ)).prodMk
      (measurable_pi_iff.mpr hz_meas))
    (isUniformMinibatchSeq_measurable hP 1) (isUniformMinibatchSeq_measurable hP 0)
    (hIndPMz.comp ((measurable_pi_apply 1).prodMk (measurable_pi_apply 0)) measurable_id).symm
    (isUniformMinibatchSeq_indepFun hP one_ne_zero)).comp measurable_id measurable_swap

include hIndMz

private lemma indepFun_M_P01_z₀ :
    IndepFun (fun ω γ ↦ M γ ω) (fun ω ↦ ((Pseq 0 ω, Pseq 1 ω), z₀ ω)) μ := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with ⟨_, hM_meas, _⟩
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨hz_meas, _⟩
  exact indepFun_middle_of_indepFun_prod
    ((isUniformMinibatchSeq_measurable hP 0).prodMk (isUniformMinibatchSeq_measurable hP 1))
    (measurable_pi_iff.mpr fun γ ↦ Matrix.measurable_iff.mpr (hM_meas γ))
    (measurable_pi_iff.mpr hz_meas)
    (hIndPMz.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) measurable_id) hIndMz

private lemma indepFun_M_P0z : IndepFun (fun ω γ ↦ M γ ω) (fun ω ↦ (Pseq 0 ω, z₀ ω)) μ :=
  (indepFun_M_P01_z₀ hP hM hz hIndPMz hIndMz).comp measurable_id
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

end PrivateEnsembleHelpers

private lemma memLp_mul_four_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (f * g) 2 μ :=
  let : ENNReal.HolderTriple (4 : ENNReal) 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]; simp; norm_num⟩
  hf.mul hg

private lemma memLp_mul_two_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 4 μ) : MemLp (f * g) (4 / 3) μ :=
  let : ENNReal.HolderTriple (2 : ENNReal) 4 (4 / 3) := ⟨by
    have h43_inv : (4 / 3 : ENNReal)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩)
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) h43_inv,
      ENNReal.toReal_add (by finiteness) (by finiteness)]; simp [ENNReal.toReal_div]; norm_num⟩
  hf.mul hg

private lemma memLp_integrable_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {p : ENNReal} (hp : 1 ≤ p) (hf : MemLp f p μ) :
    Integrable f μ := memLp_one_iff_integrable.mp (hf.mono_exponent hp)

private lemma memLp_prod_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  memLp_integrable_of_le (p := 2) (by norm_num) (memLp_mul_four_four hf hg)

private lemma memLp_cube_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun ω ↦ f ω ^ 3) μ := by
  have h43 : (1 : ENNReal) ≤ 4 / 3 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  rw [show (fun ω ↦ f ω ^ 3) = fun ω ↦ (f ω * f ω) * f ω from funext fun ω ↦ by ring]
  exact memLp_integrable_of_le h43 (memLp_mul_two_four (memLp_mul_four_four hf hf) hf)

private lemma integrable_and_integral_finsetSum2 {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι₁] [Fintype ι₂] {f : ι₁ → ι₂ → Ω → ℝ}
    (hf : ∀ i₁ i₂, Integrable (f i₁ i₂) μ) :
    Integrable (fun ω ↦ ∑ i₁ : ι₁, ∑ i₂ : ι₂, f i₁ i₂ ω) μ ∧
      ∫ ω, ∑ i₁ : ι₁, ∑ i₂ : ι₂, f i₁ i₂ ω ∂μ = ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∫ ω, f i₁ i₂ ω ∂μ :=
  have hi : ∀ i₁, Integrable (fun ω ↦ ∑ i₂ : ι₂, f i₁ i₂ ω) μ :=
    fun i₁ ↦ integrable_finsetSum _ fun i₂ _ ↦ hf i₁ i₂
  ⟨integrable_finsetSum _ fun i₁ _ ↦ hi i₁, by
    rw [integral_finsetSum _ fun i₁ _ ↦ hi i₁]
    exact Finset.sum_congr rfl fun i₁ _ ↦ integral_finsetSum _ fun i₂ _ ↦ hf i₁ i₂⟩

private lemma integrable_and_integral_finsetSum3 {Ω ι₁ ι₂ ι₃ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] {f : ι₁ → ι₂ → ι₃ → Ω → ℝ}
    (hf : ∀ i₁ i₂ i₃, Integrable (f i₁ i₂ i₃) μ) :
    Integrable (fun ω ↦ ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, f i₁ i₂ i₃ ω) μ ∧
      ∫ ω, ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, f i₁ i₂ i₃ ω ∂μ =
        ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, ∫ ω, f i₁ i₂ i₃ ω ∂μ :=
  let hi := fun i₁ ↦ integrable_and_integral_finsetSum2 (hf i₁)
  ⟨integrable_finsetSum _ fun i₁ _ ↦ (hi i₁).1, by
    rw [integral_finsetSum _ fun i₁ _ ↦ (hi i₁).1]
    exact Finset.sum_congr rfl fun i₁ _ ↦ (hi i₁).2⟩

private lemma integrable_and_integral_finsetSum4 {Ω ι₁ ι₂ ι₃ ι₄ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {f : ι₁ → ι₂ → ι₃ → ι₄ → Ω → ℝ} (hf : ∀ i₁ i₂ i₃ i₄, Integrable (f i₁ i₂ i₃ i₄) μ) :
    Integrable (fun ω ↦ ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, ∑ i₄ : ι₄, f i₁ i₂ i₃ i₄ ω) μ ∧
      ∫ ω, ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, ∑ i₄ : ι₄, f i₁ i₂ i₃ i₄ ω ∂μ =
        ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, ∑ i₄ : ι₄, ∫ ω, f i₁ i₂ i₃ i₄ ω ∂μ :=
  let hi := fun i₁ ↦ integrable_and_integral_finsetSum3 (hf i₁)
  ⟨integrable_finsetSum _ fun i₁ _ ↦ (hi i₁).1, by
    rw [integral_finsetSum _ fun i₁ _ ↦ (hi i₁).1]
    exact Finset.sum_congr rfl fun i₁ _ ↦ (hi i₁).2⟩

/-! ### 2. Curvature and residual ensemble moments -/

/-- Each entry of a symmetric curvature matrix ensemble is in $L^p(\mu)$ for $p \le 4$. -/
theorem symmCurvature_entry_memLp {r P : ℕ} {σ : Fin r → ℝ} {V : ℝ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) (γ : Fin r) (i j : Fin P) {p : ENNReal}
    (hp : p ≤ 4) : MemLp (fun ω ↦ M γ ω i j) p μ := by
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with ⟨_, _, hM_mem, hM_indep, _⟩
  have := hM_indep.isProbabilityMeasure; exact (hM_mem γ i j).mono_exponent hp

/-- Each entry of a symmetric curvature matrix ensemble is $\mu$-integrable. -/
theorem symmCurvature_entry_integrable {r P : ℕ} {σ : Fin r → ℝ} {V : ℝ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) (γ : Fin r) (i j : Fin P) :
    Integrable (fun ω ↦ M γ ω i j) μ := by
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with ⟨_, _, _, hM_indep, _⟩
  have := hM_indep.isProbabilityMeasure
  exact memLp_integrable_of_le (p := 4) (by norm_num) (symmCurvature_entry_memLp hM γ i j le_rfl)

/-- Mean-zero expectation $\mathbb{E}[(\mathbf{M}_\gamma)_{ij}] = 0$. -/
theorem integral_symmCurvature_entry {r P : ℕ} {σ : Fin r → ℝ} {V : ℝ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) (γ : Fin r) (i j : Fin P) :
    ∫ ω, M γ ω i j ∂μ = 0 := by
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with ⟨_, _, _, _, _, hM_mean, _⟩
  exact hM_mean γ i j

/-- Symmetric second-moment covariance
$\mathbb{E}[(\mathbf{M}_{\gamma_1})_{ij} (\mathbf{M}_{\gamma_2})_{kl}] =
\delta_{\gamma_1 \gamma_2}(\delta_{ik}\delta_{jl} \lor \delta_{il}\delta_{jk})
V(\sigma_{\gamma_1})$. -/
theorem integral_symmCurvature_mul_entry {r P : ℕ} {σ : Fin r → ℝ} {V : ℝ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) (γ₁ γ₂ : Fin r) (i j k l : Fin P) :
    ∫ ω, M γ₁ ω i j * M γ₂ ω k l ∂μ =
      if γ₁ = γ₂ ∧ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) then V (σ γ₁) else 0 := by
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with
    ⟨hM_symm, hM_meas, _, hM_indep, hM_upper, _, hM_var⟩
  by_cases hγ : γ₁ = γ₂
  · subst hγ
    let u₁ : {q : Fin P × Fin P // q.1 ≤ q.2} := ⟨(min i j, max i j), min_le_max⟩
    let u₂ : {q : Fin P × Fin P // q.1 ≤ q.2} := ⟨(min k l, max k l), min_le_max⟩
    have hsym : ∀ (a b : Fin P) (ω : Ω), M γ₁ ω a b = M γ₁ ω (min a b) (max a b) := fun a b ω ↦ by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right hab]
      · rw [min_eq_right hba, max_eq_left hba]; exact congrFun (congrFun (hM_symm γ₁ ω).eq b) a
    have hu_iff : u₁ = u₂ ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := ⟨fun h ↦ by
      have hmin : min i j = min k l := congrArg (fun x ↦ x.1.1) h
      have hmax : max i j = max k l := congrArg (fun x ↦ x.1.2) h
      rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
      · exact Or.inl ⟨by simpa [hij, hkl] using hmin, by simpa [hij, hkl] using hmax⟩
      · exact Or.inr ⟨by simpa [hij, hlk] using hmin, by simpa [hij, hlk] using hmax⟩
      · exact Or.inr ⟨by simpa [hji, hkl] using hmax, by simpa [hji, hkl] using hmin⟩
      · exact Or.inl ⟨by simpa [hji, hlk] using hmax, by simpa [hji, hlk] using hmin⟩,
      fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _))⟩
    simp_rw [hsym i j, hsym k l]
    by_cases hu : u₁ = u₂
    · simp only [hu_iff.mp hu, and_self, ↓reduceIte]
      have hmin : min i j = min k l := congrArg (fun x ↦ x.1.1) hu
      have hmax : max i j = max k l := congrArg (fun x ↦ x.1.2) hu
      simp_rw [show ∀ ω, M γ₁ ω (min i j) (max i j) * M γ₁ ω (min k l) (max k l) =
        (M γ₁ ω (min i j) (max i j)) ^ 2 from fun ω ↦ by rw [← hmin, ← hmax, sq]]
      exact hM_var γ₁ (min i j) (max i j)
    · simp only [show ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k)) from fun h ↦ hu (hu_iff.mpr h),
        and_false, ↓reduceIte]
      have hInd : IndepFun (fun ω ↦ M γ₁ ω u₁.1.1 u₁.1.2) (fun ω ↦ M γ₁ ω u₂.1.1 u₂.1.2) μ :=
        (hM_upper γ₁).indepFun hu
      rw [hInd.integral_fun_mul_eq_mul_integral
        (hM_meas γ₁ u₁.1.1 u₁.1.2).aestronglyMeasurable
        (hM_meas γ₁ u₂.1.1 u₂.1.2).aestronglyMeasurable,
        integral_symmCurvature_entry hM γ₁ u₁.1.1 u₁.1.2, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hγ]
    have hInd : IndepFun (fun ω ↦ M γ₁ ω i j) (fun ω ↦ M γ₂ ω k l) μ :=
      (hM_indep.indepFun hγ).comp (Matrix.measurable_apply (i := i) (j := j))
        (Matrix.measurable_apply (i := k) (j := l))
    rw [hInd.integral_fun_mul_eq_mul_integral
      (hM_meas γ₁ i j).aestronglyMeasurable (hM_meas γ₂ k l).aestronglyMeasurable,
      integral_symmCurvature_entry hM γ₁ i j, zero_mul]

/-- Each coordinate of a mean-zero variance-$V_z$ residual vector is in $L^p(\mu)$ for
$p \le 4$. -/
theorem meanZeroVarResidual_entry_memLp {D : ℕ} {Vz : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀) (β : Fin D)
    {p : ENNReal} (hp : p ≤ 4) : MemLp (fun ω ↦ z₀ ω β) p μ := by
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨_, hz_mem, hz_indep, _⟩
  have := hz_indep.isProbabilityMeasure; exact (hz_mem β).mono_exponent hp

/-- Each coordinate of a mean-zero variance-$V_z$ residual vector is $\mu$-integrable. -/
theorem meanZeroVarResidual_entry_integrable {D : ℕ} {Vz : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀) (β : Fin D) :
    Integrable (fun ω ↦ z₀ ω β) μ := by
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨_, _, hz_indep, _⟩
  have := hz_indep.isProbabilityMeasure
  exact memLp_integrable_of_le (p := 4) (by norm_num) (meanZeroVarResidual_entry_memLp hz β le_rfl)

/-- Mean-zero coordinate expectation $\mathbb{E}[z_{0,\beta}] = 0$. -/
theorem integral_meanZeroVarResidual_entry {D : ℕ} {Vz : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀) (β : Fin D) :
    ∫ ω, z₀ ω β ∂μ = 0 := by
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨_, _, _, hz_mean, _⟩; exact hz_mean β

/-- Covariance $\mathbb{E}[z_{0,\beta} z_{0,\gamma}] = \delta_{\beta\gamma} V_z$. -/
theorem integral_meanZeroVarResidual_mul_entry {D : ℕ} {Vz : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀) (β γ : Fin D) :
    ∫ ω, z₀ ω β * z₀ ω γ ∂μ = if β = γ then Vz else 0 := by
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨hz_meas, _, hz_indep, _, hz_var⟩
  by_cases hβγ : β = γ
  · subst hβγ; simp only [↓reduceIte, ← sq]; exact hz_var β
  · simp only [hβγ, ↓reduceIte]
    rw [(hz_indep.indepFun hβγ).integral_fun_mul_eq_mul_integral
      (hz_meas β).aestronglyMeasurable (hz_meas γ).aestronglyMeasurable,
      integral_meanZeroVarResidual_entry hz β, zero_mul]

private lemma g₀_entry_memLp_four {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq) {Vz : ℝ}
    {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (j : Fin P) : MemLp (fun ω ↦ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) j) 4 μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨_, hz_mem, _⟩
  rw [show (fun ω ↦ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) j) = fun ω ↦ ∑ β : Fin D,
      J₀ β j * (z₀ ω β * Pseq 0 ω β β) from funext fun ω ↦ by
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun β _ ↦ by
      rw [Matrix.transpose_apply, hPS 0 ω, minibatchDiagMatrix_mulVec_apply, mul_comm (z₀ ω β)]]
  exact memLp_finsetSum Finset.univ fun β _ ↦
    ((hz_mem β).mul (isUniformMinibatchSeq_entry_memLp_top hP 0 β β)).const_mul (J₀ β j)

private def g₀Of {D P : ℕ} (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (P₀ : Matrix (Fin D) (Fin D) ℝ) (z : Fin D → ℝ) : Fin P → ℝ := J₀ᵀ *ᵥ (P₀ *ᵥ z)

private lemma measurable_mat_mulVec {m n : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 *ᵥ p.2) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)

private lemma measurable_const_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ A *ᵥ x) :=
  measurable_mat_mulVec.comp (measurable_const.prodMk measurable_id)

private lemma measurable_g₀Of {D P : ℕ} (J₀ : Matrix (Fin D) (Fin P) ℝ) :
    Measurable (fun p : Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ) ↦ g₀Of J₀ p.1 p.2) :=
  (measurable_const_mulVec J₀ᵀ).comp measurable_mat_mulVec

private lemma measurable_g₀_snd {D P r : ℕ} (J₀ : Matrix (Fin D) (Fin P) ℝ) :
    Measurable (fun q : Matrix (Fin D) (Fin D) ℝ ×
      ((Fin r → Matrix (Fin P) (Fin P) ℝ) × (Fin D → ℝ)) ↦ g₀Of J₀ q.1 q.2.2) :=
  (measurable_g₀Of J₀).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private lemma measurable_mat_sub_mulVec {m n : ℕ} :
    Measurable (fun p : (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ×
      (Fin n → ℝ) ↦ (p.1.2 - p.1.1) *ᵥ p.2) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_snd.comp measurable_fst)).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_fst.comp measurable_fst))).mul
      ((measurable_pi_apply j).comp measurable_snd))

private lemma measurable_dotProduct {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x ⬝ᵥ g x) := Finset.measurable_sum Finset.univ fun i _ ↦
  ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

private lemma measurable_mat_mulVec_const {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (v : Fin n → ℝ) :
    Measurable (fun x ↦ A x *ᵥ v) := measurable_mat_mulVec.comp (hA.prodMk measurable_const)

private lemma measurable_vecMul_mat {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {u : α → Fin m → ℝ} {A : α → Matrix (Fin m) (Fin n) ℝ}
    (hu : Measurable u) (hA : Measurable A) : Measurable (fun x ↦ u x ᵥ* A x) :=
  measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hu).mul ((Matrix.measurable_apply (i := i) (j := j)).comp hA)

private lemma integral_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hInd : IndepFun f g μ) (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, f ω * g ω ∂μ = (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ :=
  hInd.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

private lemma dot_minibatch_mulVec_eq_sum {D : ℕ} (S : Finset (Fin D)) (u y : Fin D → ℝ) :
    u ⬝ᵥ (minibatchDiagMatrix S *ᵥ y) = ∑ β : Fin D, minibatchDiagMatrix S β β * (u β * y β) :=
  Finset.sum_congr rfl fun β _ ↦ by rw [minibatchDiagMatrix_mulVec_apply]; ring

private lemma integral_dot_mulVec_P₀_z₀_sq {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) {Vz : ℝ} {z₀ : Ω → Fin D → ℝ}
    (hz : IsMeanZeroVarResidual Vz μ z₀) (hIndPz : IndepFun (Pseq 0) z₀ μ) (u : Fin D → ℝ) :
    ∫ ω, (u ⬝ᵥ (Pseq 0 ω *ᵥ z₀ ω)) ^ 2 ∂μ = batchFraction B D * Vz * (u ⬝ᵥ u) := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨hz_meas, hz_mem, _⟩
  have hpoint : ∀ ω, (u ⬝ᵥ (Pseq 0 ω *ᵥ z₀ ω)) ^ 2 = ∑ β : Fin D, ∑ γ : Fin D,
      (u β * u γ) * ((Pseq 0 ω β β * Pseq 0 ω γ γ) * (z₀ ω β * z₀ ω γ)) := fun ω ↦ by
    rw [hPS 0 ω, dot_minibatch_mulVec_eq_sum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by rw [← hPS 0 ω]; ring
  have hint : ∀ β γ : Fin D, Integrable (fun ω ↦
      (u β * u γ) * ((Pseq 0 ω β β * Pseq 0 ω γ γ) * (z₀ ω β * z₀ ω γ))) μ := fun β γ ↦
    ((memLp_prod_integrable (hz_mem β) (hz_mem γ)).bdd_mul
      ((isUniformMinibatchSeq_measurable_entry hP 0 β β).mul
        (isUniformMinibatchSeq_measurable_entry hP 0 γ γ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ show ‖Pseq 0 ω β β * Pseq 0 ω γ γ‖ ≤ (1 : ℝ) from by
        rw [norm_mul, ← one_mul (1 : ℝ)]
        exact mul_le_mul (isUniformMinibatchSeq_entry_norm_le_one hP 0 ω β β)
          (isUniformMinibatchSeq_entry_norm_le_one hP 0 ω γ γ)
          (norm_nonneg _) zero_le_one)).const_mul _
  simp_rw [hpoint]; rw [(integrable_and_integral_finsetSum2 hint).2]
  have hterm : ∀ β γ : Fin D, ∫ ω, (u β * u γ) *
      ((Pseq 0 ω β β * Pseq 0 ω γ γ) * (z₀ ω β * z₀ ω γ)) ∂μ =
      if β = γ then (u β * u β) * (batchFraction B D * Vz) else 0 := fun β γ ↦ by
    have hind : IndepFun (fun ω ↦ Pseq 0 ω β β * Pseq 0 ω γ γ) (fun ω ↦ z₀ ω β * z₀ ω γ) μ :=
      hIndPz.comp ((Matrix.measurable_apply (i := β) (j := β)).mul
        (Matrix.measurable_apply (i := γ) (j := γ)))
        ((measurable_pi_apply β).mul (measurable_pi_apply γ))
    rw [integral_const_mul, hind.integral_fun_mul_eq_mul_integral
      ((isUniformMinibatchSeq_measurable_entry hP 0 β β).mul
        (isUniformMinibatchSeq_measurable_entry hP 0 γ γ)).aestronglyMeasurable
      ((hz_meas β).mul (hz_meas γ)).aestronglyMeasurable,
      integral_minibatchDiagMatrix_pair_diag_entry hP 0 β γ,
      integral_meanZeroVarResidual_mul_entry hz β γ]
    by_cases hβγ : β = γ <;> simp [hβγ]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, dotProduct]; ring

private lemma integral_g₀_entry_sq {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq) {Vz : ℝ}
    {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀) (hIndPz : IndepFun (Pseq 0) z₀ μ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) (j : Fin P) :
    ∫ ω, ((J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) j) ^ 2 ∂μ = batchFraction B D * Vz * (J₀ᵀ * J₀) j j := by
  simp_rw [show ∀ ω, (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) j = (fun β ↦ J₀ β j) ⬝ᵥ (Pseq 0 ω *ᵥ z₀ ω)
    from fun ω ↦ by simp [Matrix.mulVec, dotProduct]]
  rw [integral_dot_mulVec_P₀_z₀_sq hP hz hIndPz]; congr 1

private lemma integral_dot_v_g₀_sq {D P r B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq) {Vz : ℝ}
    {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀) (hIndPz : IndepFun (Pseq 0) z₀ μ)
    {J₀ : Matrix (Fin D) (Fin P) ℝ} {w : Fin r → Fin D → ℝ} {v : Fin r → Fin P → ℝ}
    {σ : Fin r → ℝ} (hST : IsSingularTripleFamily J₀ w v σ) (α : Fin r) :
    ∫ ω, (v α ⬝ᵥ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))) ^ 2 ∂μ = batchFraction B D * Vz * (σ α) ^ 2 := by
  rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _, hJv, _⟩
  simp_rw [show ∀ ω, (v α ⬝ᵥ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))) ^ 2 =
      (σ α) ^ 2 * (w α ⬝ᵥ (Pseq 0 ω *ᵥ z₀ ω)) ^ 2 from fun ω ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hJv α,
      smul_dotProduct, smul_eq_mul, mul_pow]]
  rw [integral_const_mul, integral_dot_mulVec_P₀_z₀_sq hP hz hIndPz (w α), hw α α]
  simp only [↓reduceIte, mul_one]; ring

section PrivateSharedMoments

variable {D P r B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq)
  {σ : Fin r → ℝ} {V : ℝ → ℝ} {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
  (hM : IsSymmetricCurvatureEnsemble σ V μ M) {Vz : ℝ} {z₀ : Ω → Fin D → ℝ}
  (hz : IsMeanZeroVarResidual Vz μ z₀)
  (hIndPMz : IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ)
  (hIndMz : IndepFun (fun ω γ ↦ M γ ω) z₀ μ)

include hP hM hz hIndPMz hIndMz

private lemma integrable_and_integral_M2_mul_P0z (γ₁ γ₂ : Fin r) (i j k l : Fin P)
    {G : Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ) → ℝ} (mG : Measurable G)
    (hG : Integrable (fun ω ↦ G (Pseq 0 ω, z₀ ω)) μ) :
    Integrable (fun ω ↦ (M γ₁ ω i j * M γ₂ ω k l) * G (Pseq 0 ω, z₀ ω)) μ ∧
    ∫ ω, (M γ₁ ω i j * M γ₂ ω k l) * G (Pseq 0 ω, z₀ ω) ∂μ =
      (∫ ω, M γ₁ ω i j * M γ₂ ω k l ∂μ) * ∫ ω, G (Pseq 0 ω, z₀ ω) ∂μ := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hm₁ : Measurable (fun M' : Fin r → Matrix (Fin P) (Fin P) ℝ ↦ M' γ₁ i j * M' γ₂ k l) :=
    ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_pi_apply γ₁)).mul
      ((Matrix.measurable_apply (i := k) (j := l)).comp (measurable_pi_apply γ₂))
  have hind : IndepFun (fun ω ↦ M γ₁ ω i j * M γ₂ ω k l) (fun ω ↦ G (Pseq 0 ω, z₀ ω)) μ :=
    (indepFun_M_P0z hP hM hz hIndPMz hIndMz).comp hm₁ mG
  have hM2 := memLp_prod_integrable (symmCurvature_entry_memLp hM γ₁ i j le_rfl)
    (symmCurvature_entry_memLp hM γ₂ k l le_rfl)
  exact ⟨hind.integrable_mul hM2 hG, integral_mul_of_indep hind hM2 hG⟩

private lemma integral_phi_eq_zero_of_indep {w : Fin r → Fin D → ℝ}
    (hw : ∀ γ₁ γ₂ : Fin r, w γ₁ ⬝ᵥ w γ₂ = if γ₁ = γ₂ then 1 else 0)
    {Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ ω, Q ω = curvatureFromModes w (fun γ ↦ M γ ω)) (α : Fin r) (u : Fin P → ℝ)
    (Fu : (Matrix (Fin D) (Fin D) ℝ × Matrix (Fin D) (Fin D) ℝ) × (Fin D → ℝ) → Fin P → ℝ)
    (mFu : Measurable Fu)
    (hu_int : ∀ j : Fin P, Integrable (fun ω ↦ Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j) μ) :
    Integrable (fun ω ↦
      w α ⬝ᵥ curvatureBilin (Q ω) (Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω)) u) μ ∧
    ∫ ω, w α ⬝ᵥ curvatureBilin (Q ω) (Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω)) u ∂μ = 0 := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hInd_M_P01z := indepFun_M_P01_z₀ hP hM hz hIndPMz hIndMz
  have hind : ∀ j k : Fin P, IndepFun (fun ω ↦ M α ω j k)
      (fun ω ↦ Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j * u k) μ := fun j k ↦
    hInd_M_P01z.comp ((Matrix.measurable_apply (i := j) (j := k)).comp (measurable_pi_apply α))
      (((measurable_pi_apply j).comp mFu).mul measurable_const)
  have hint : ∀ j k : Fin P,
      Integrable (fun ω ↦ M α ω j k * (Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j * u k)) μ :=
    fun j k ↦ (hind j k).integrable_mul (symmCurvature_entry_integrable hM α j k)
      ((hu_int j).mul_const (u k))
  simp_rw [show ∀ ω, w α ⬝ᵥ curvatureBilin (Q ω) (Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω)) u =
      ∑ j : Fin P, ∑ k : Fin P, M α ω j k * (Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j * u k) from
    fun ω ↦ by
      rw [hQ ω, dotProduct_curvatureBilin_fromModes hw]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring]
  have hs := integrable_and_integral_finsetSum2 hint
  refine ⟨hs.1, hs.2.trans (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_)⟩
  rw [integral_mul_of_indep (hind j k) (symmCurvature_entry_integrable hM α j k)
    ((hu_int j).mul_const (u k)), integral_symmCurvature_entry hM α j k, zero_mul]

/-! ### 3. Theorem 3.1 (Part 1): First discrete derivative of NTK eigenvalues -/

private lemma integral_M_mulVec_g₀_sq (J₀ : Matrix (Fin D) (Fin P) ℝ) (α : Fin r) :
    Integrable (fun ω ↦ (M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω)) ⬝ᵥ
      (M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω))) μ ∧
    ∫ ω, (M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω)) ⬝ᵥ
        (M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω)) ∂μ =
      (P : ℝ) * V (σ α) * batchFraction B D * Vz * (J₀ᵀ * J₀).trace := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hIndPz := indepFun_P0_z₀ hIndPMz
  have hg₀_mem4 : ∀ j : Fin P, MemLp (fun ω ↦ g₀Of J₀ (Pseq 0 ω) (z₀ ω) j) 4 μ :=
    fun j ↦ g₀_entry_memLp_four hP hz J₀ j
  have hquad_term : ∀ i j k : Fin P,
      Integrable (fun ω ↦ (M α ω i j * M α ω i k) *
        (g₀Of J₀ (Pseq 0 ω) (z₀ ω) j * g₀Of J₀ (Pseq 0 ω) (z₀ ω) k)) μ ∧
      ∫ ω, (M α ω i j * M α ω i k) *
          (g₀Of J₀ (Pseq 0 ω) (z₀ ω) j * g₀Of J₀ (Pseq 0 ω) (z₀ ω) k) ∂μ =
        (∫ ω, M α ω i j * M α ω i k ∂μ) *
          ∫ ω, g₀Of J₀ (Pseq 0 ω) (z₀ ω) j * g₀Of J₀ (Pseq 0 ω) (z₀ ω) k ∂μ := fun i j k ↦
    integrable_and_integral_M2_mul_P0z hP hM hz hIndPMz hIndMz α α i j i k
      (((measurable_pi_apply j).comp (measurable_g₀Of J₀)).mul
        ((measurable_pi_apply k).comp (measurable_g₀Of J₀)))
      (memLp_prod_integrable (hg₀_mem4 j) (hg₀_mem4 k))
  simp_rw [show ∀ ω, (M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω)) ⬝ᵥ
        (M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω)) =
      ∑ i : Fin P, ∑ j : Fin P, ∑ k : Fin P, (M α ω i j * M α ω i k) *
        (g₀Of J₀ (Pseq 0 ω) (z₀ ω) j * g₀Of J₀ (Pseq 0 ω) (z₀ ω) k) from fun ω ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring]
  have hs := integrable_and_integral_finsetSum3 fun i j k ↦ (hquad_term i j k).1
  refine ⟨hs.1, ?_⟩; rw [hs.2]
  have hk : ∀ i j k : Fin P, ∫ ω, (M α ω i j * M α ω i k) *
      (g₀Of J₀ (Pseq 0 ω) (z₀ ω) j * g₀Of J₀ (Pseq 0 ω) (z₀ ω) k) ∂μ =
      if j = k then V (σ α) * ∫ ω, (g₀Of J₀ (Pseq 0 ω) (z₀ ω) j) ^ 2 ∂μ else 0 := fun i j k ↦ by
    rw [(hquad_term i j k).2, integral_symmCurvature_mul_entry hM α α i j i k]
    by_cases hjk : j = k
    · subst hjk; simp [sq]
    · have hne : ¬((i = i ∧ j = k) ∨ (i = k ∧ j = i)) := by
        rintro (⟨_, h⟩ | ⟨h1, h2⟩) <;> [exact hjk h; exact hjk (h2.trans h1)]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne, zero_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  simp only [hk, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [show ∀ j : Fin P, V (σ α) * ∫ ω, (g₀Of J₀ (Pseq 0 ω) (z₀ ω) j) ^ 2 ∂μ =
      V (σ α) * (batchFraction B D * Vz * (J₀ᵀ * J₀) j j) from fun j ↦ by
      change V (σ α) * ∫ ω, ((J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) j) ^ 2 ∂μ = _
      rw [integral_g₀_entry_sq hP hz hIndPz J₀ j],
    ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]; ring

end PrivateSharedMoments

/-- Theorem 3.1 (Eq. (16)): expectation of the step-0 discrete first
derivative $\Delta_1 \hat{\lambda}_{\alpha, 0}$ in the quadratic regression model. Under exact
isotropy of $\mathbf{M}_\gamma$ and $\mathbf{z}_0$, the $O(D^{-1})$ remainder vanishes
identically at $t = 0$. -/
theorem cons_sharp_firstDeriv {D P r B : ℕ} (hB : 1 ≤ B) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {J₀ : Matrix (Fin D) (Fin P) ℝ} {w : Fin r → Fin D → ℝ}
    {v : Fin r → Fin P → ℝ} {σ : Fin r → ℝ} (hST : IsSingularTripleFamily J₀ w v σ)
    {V : ℝ → ℝ} {Vz : ℝ} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) {z₀ : Ω → Fin D → ℝ}
    (hz : IsMeanZeroVarResidual Vz μ z₀) {Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ ω, Q ω = curvatureFromModes w (fun γ ↦ M γ ω))
    (hIndPMz : IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ)
    (hIndMz : IndepFun (fun ω γ ↦ M γ ω) z₀ μ) (α : Fin r) (η : ℝ) :
    ∫ ω, discreteFirstDeriv
      (fun t ↦ approxNtkEigenvalue (w α) (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ =
      (B : ℝ)⁻¹ * (P : ℝ) * Vz * (empiricalNTK J₀).trace * η ^ 2 * V (σ α) := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hBD : B ≤ D := isUniformMinibatchSeq_le_dim hP
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with ⟨hM_symm, _⟩
  rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _⟩
  let Fu : (Matrix (Fin D) (Fin D) ℝ × Matrix (Fin D) (Fin D) ℝ) × (Fin D → ℝ) → Fin P → ℝ :=
    fun q ↦ J₀ᵀ *ᵥ (q.1.1 *ᵥ q.2)
  have hlin := integral_phi_eq_zero_of_indep hP hM hz hIndPMz hIndMz hw hQ α (v α) Fu
    ((measurable_const_mulVec J₀ᵀ).comp
      (measurable_mat_mulVec.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    (fun j ↦ memLp_integrable_of_le (p := 4) (by norm_num) (g₀_entry_memLp_four hP hz J₀ j))
  have hquad := integral_M_mulVec_g₀_sq hP hM hz hIndPMz hIndMz J₀ α
  simp_rw [show ∀ ω, discreteFirstDeriv
        (fun t ↦ approxNtkEigenvalue (w α) (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 =
      (-2 * (η / (B : ℝ)) * σ α) *
          (w α ⬝ᵥ curvatureBilin (Q ω) (Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω)) (v α)) +
        (η / (B : ℝ)) ^ 2 *
          ((M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω)) ⬝ᵥ (M α ω *ᵥ g₀Of J₀ (Pseq 0 ω) (z₀ ω))) from
    fun ω ↦ by rw [discreteFirstDeriv_approxNtkEigenvalue_zero η B Pseq Q z₀ hST (hQ ω)
      (hM_symm α ω), hQ ω, dotProduct_curvatureBilin_fromModes hw]; rfl]
  rw [integral_add (hlin.1.const_mul _) (hquad.1.const_mul _), integral_const_mul,
    integral_const_mul, hlin.2, hquad.2, mul_zero, zero_add,
    show (empiricalNTK J₀).trace = (1 / (D : ℝ)) * (J₀ᵀ * J₀).trace from by
      rw [empiricalNTK_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm],
    batchFraction_def]
  field_simp [hBne, hDne]

/-! ### 4. Theorem 3.1 (Part 2): Second discrete derivative of singular values -/

private lemma fullBatchPseq_isUniformMinibatchSeq (D : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hprob : IsProbabilityMeasure μ) :
    IsUniformMinibatchSeq D μ (fun _ _ ↦ minibatchDiagMatrix (Finset.univ : Finset (Fin D))) := by
  rw [isUniformMinibatchSeq_iff]
  refine ⟨fun _ _ ↦ Finset.univ, fun _ _ ↦ rfl, fun _ _ ↦ Finset.card_fin D,
    fun _ ↦ measurable_const, ?_, fun _ A hA ↦ by
      rw [Finset.eq_univ_of_card A (by simp [hA])]
      simp [measureReal_def, hprob.measure_univ, Nat.choose_self]⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  by_cases hall : ∀ i ∈ S, (Finset.univ : Finset (Fin D)) ∈ sets i
  · rw [show (⋂ i ∈ S, (fun _ : Ω ↦ (Finset.univ : Finset (Fin D))) ⁻¹' sets i) = Set.univ from by
        ext ω; simpa using hall,
      hprob.measure_univ, Finset.prod_eq_one fun i hi ↦ by
        rw [show (fun _ : Ω ↦ (Finset.univ : Finset (Fin D))) ⁻¹' sets i = Set.univ from by
          ext ω; simp [hall i hi], hprob.measure_univ]]
  · push Not at hall; obtain ⟨i₀, hi₀, hi₀_not⟩ := hall
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ (Finset.univ : Finset (Fin D))) ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i₀, hi₀, hi₀_not⟩
    have h0 : μ ((fun _ : Ω ↦ (Finset.univ : Finset (Fin D))) ⁻¹' sets i₀) = 0 := by
      rw [show (fun _ : Ω ↦ (Finset.univ : Finset (Fin D))) ⁻¹' sets i₀ = ∅ from by
        ext ω; simp [hi₀_not], measure_empty]
    have hprod0 :
        ∏ i ∈ S, μ ((fun _ : Ω ↦ (Finset.univ : Finset (Fin D))) ⁻¹' sets i) = 0 :=
      Finset.prod_eq_zero hi₀ h0
    rw [hinter, measure_empty, hprod0]

private lemma sum_pair_symm_eq {P : ℕ} (c : ℝ) (u : Fin P → ℝ) (i j : Fin P) :
    ∑ k : Fin P, ∑ l : Fin P,
        (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then c else 0) * (u k * u l) =
      if i = j then c * (u i) ^ 2 else 2 * c * u i * u j := by
  have hbox : ∀ a b : Fin P, (∑ k : Fin P, ∑ l : Fin P,
      if a = k ∧ b = l then c * u i * u j else 0) = c * u i * u j := fun a b ↦ by
    rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm]) (by simp),
      Finset.sum_eq_single b (fun l _ hl ↦ by simp [hl.symm]) (by simp)]; simp
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ k l : Fin P,
        (if (i = k ∧ i = l) ∨ (i = l ∧ i = k) then c else 0) * (u k * u l) =
          if i = k ∧ i = l then c * u i * u i else 0 := fun k l ↦ by
      by_cases hk : i = k <;> by_cases hl : i = l <;> subst_vars <;> simp [*, mul_assoc]
    simp only [hterm, hbox i i, ↓reduceIte]; ring
  · have hterm : ∀ k l : Fin P,
        (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then c else 0) * (u k * u l) =
          (if i = k ∧ j = l then c * u i * u j else 0) +
            (if j = k ∧ i = l then c * u i * u j else 0) := fun k l ↦ by
      by_cases h1 : i = k ∧ j = l
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij, Ne.symm hij]; ring
      · by_cases h2 : i = l ∧ j = k
        · rcases h2 with ⟨rfl, rfl⟩; simp [hij, Ne.symm hij]; ring
        · have h3 : ¬(j = k ∧ i = l) := fun h ↦ h2 ⟨h.2, h.1⟩
          simp [h1, h2, h3]
    simp only [hterm, Finset.sum_add_distrib, hbox i j, hbox j i,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]; ring

private lemma vecMul_dot_mulVec_eq_sum {P : ℕ} (u v : Fin P → ℝ) (A B : Matrix (Fin P) (Fin P) ℝ) :
    (u ᵥ* A) ⬝ᵥ (B *ᵥ v) =
      ∑ j : Fin P, ∑ i : Fin P, ∑ k : Fin P, (A i j * B j k) * (u i * v k) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma dot_mulVec_mul_dot_mulVec_eq_sum {P : ℕ} (g a v : Fin P → ℝ)
    (A B : Matrix (Fin P) (Fin P) ℝ) :
    (g ⬝ᵥ (A *ᵥ g)) * (a ⬝ᵥ (B *ᵥ v)) = ∑ i : Fin P, ∑ j : Fin P, ∑ k : Fin P, ∑ l : Fin P,
      (A i j * B k l) * (a k * v l * (g i * g j)) := by
  simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_lhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; conv_lhs => rhs; rw [Finset.mul_sum]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private noncomputable def sdC₁ {D P : ℕ} (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (w' : Fin D → ℝ)
    (v' : Fin P → ℝ) (ω : Ω) : ℝ :=
  -(B : ℝ)⁻¹ * (w' ⬝ᵥ curvatureBilin (Q ω) (J₀ᵀ *ᵥ ((Pseq 1 ω - Pseq 0 ω) *ᵥ z₀ ω)) v')

private noncomputable def sdC₂ {D P : ℕ} (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (w' : Fin D → ℝ)
    (v' : Fin P → ℝ) (ω : Ω) : ℝ :=
  let g₀ := J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω);
  ((B : ℝ) ^ 2)⁻¹ * ((w' ⬝ᵥ curvatureBilin (Q ω)
      ((curvatureLeft (Q ω) g₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ z₀ ω)) v') +
    (w' ⬝ᵥ curvatureBilin (Q ω) (J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ (J₀ *ᵥ g₀))) v'))

private noncomputable def sdC₃ {D P : ℕ} (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (w' : Fin D → ℝ)
    (v' : Fin P → ℝ) (ω : Ω) : ℝ :=
  let g₀ := J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω);
  -((B : ℝ) ^ 3)⁻¹ * ((w' ⬝ᵥ curvatureBilin (Q ω)
      ((curvatureLeft (Q ω) g₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ (J₀ *ᵥ g₀))) v') +
    (1 / 2 : ℝ) * (w' ⬝ᵥ curvatureBilin (Q ω)
      (J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ curvatureBilin (Q ω) g₀ g₀)) v'))

private lemma integral_sum_P1_mul_rest {D P r B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq)
    {σ : Fin r → ℝ} {V : ℝ → ℝ} {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) {Vz : ℝ} {z₀ : Ω → Fin D → ℝ}
    (hz : IsMeanZeroVarResidual Vz μ z₀)
    (hIndPMz : IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ)
    (FR : Fin D → Matrix (Fin D) (Fin D) ℝ ×
      ((Fin r → Matrix (Fin P) (Fin P) ℝ) × (Fin D → ℝ)) → ℝ)
    (mFR : ∀ β₁, Measurable (FR β₁))
    (hR_int : ∀ β₁, Integrable (fun ω ↦ FR β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) μ) :
    Integrable (fun ω ↦ ∑ β₁ : Fin D, Pseq 1 ω β₁ β₁ *
      FR β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) μ ∧
    ∫ ω, ∑ β₁ : Fin D, Pseq 1 ω β₁ β₁ * FR β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω)) ∂μ =
      batchFraction B D * ∫ ω, ∑ β₁ : Fin D, FR β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω)) ∂μ := by
  have hInd_P1_rest := indepFun_P1_P0_M_z₀ hP hM hz hIndPMz
  have hP1_int : ∀ β₁ : Fin D, Integrable (fun ω ↦
      Pseq 1 ω β₁ β₁ * FR β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) μ := fun β₁ ↦
    (hR_int β₁).bdd_mul (isUniformMinibatchSeq_measurable_entry hP 1 β₁ β₁).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ isUniformMinibatchSeq_entry_norm_le_one hP 1 ω β₁ β₁)
  refine ⟨integrable_finsetSum _ fun β₁ _ ↦ hP1_int β₁, ?_⟩
  rw [integral_finsetSum _ fun β₁ _ ↦ hP1_int β₁, integral_finsetSum _ fun β₁ _ ↦ hR_int β₁,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
  have hind : IndepFun (fun ω ↦ Pseq 1 ω β₁ β₁)
      (fun ω ↦ FR β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) μ :=
    hInd_P1_rest.comp (Matrix.measurable_apply (i := β₁) (j := β₁)) (mFR β₁)
  rw [integral_mul_of_indep hind (isUniformMinibatchSeq_entry_integrable hP 1 β₁ β₁) (hR_int β₁),
    integral_minibatchDiagMatrix_entry hP 1 β₁ β₁]; simp

private lemma abs_dotProduct_le_of_le {n : ℕ} {u v : Fin n → ℝ} {Cu Cv : ℝ}
    (hu : ∀ i, |u i| ≤ Cu) (hv : ∀ i, |v i| ≤ Cv) (hCu : 0 ≤ Cu) :
    |u ⬝ᵥ v| ≤ (n : ℝ) * Cu * Cv := by
  calc |∑ i : Fin n, u i * v i|
    ≤ ∑ i : Fin n, |u i| * |v i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul])
  _ ≤ ∑ _i : Fin n, Cu * Cv :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul (hu i) (hv i) (abs_nonneg _) hCu
  _ = (n : ℝ) * Cu * Cv := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma abs_mulVec_le_of_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {v : Fin n → ℝ}
    {CA Cv : ℝ} (hA : ∀ i j, |A i j| ≤ CA) (hv : ∀ j, |v j| ≤ Cv) (hCA : 0 ≤ CA) (i : Fin m) :
    |(A *ᵥ v) i| ≤ (n : ℝ) * CA * Cv := abs_dotProduct_le_of_le (hA i) hv hCA

private lemma secondDerivQuarticCoeff_abs_le {D P r : ℕ} (c : ℝ) (w : Fin r → Fin D → ℝ)
    (v : Fin P → ℝ) (S₁ : Finset (Fin D)) (M' : Fin r → Matrix (Fin P) (Fin P) ℝ)
    (g : Fin P → ℝ) (α : Fin r) (BM Bg Kw Kv Ka : ℝ) (hBM_nn : 0 ≤ BM) (hBg_nn : 0 ≤ Bg)
    (hKw_nn : 0 ≤ Kw) (hKa_nn : 0 ≤ Ka) (hM_le : ∀ γ i j, |M' γ i j| ≤ BM)
    (hg_le : ∀ i, |g i| ≤ Bg) (hKw : ∀ β, ∑ γ : Fin r, |w γ β| ≤ Kw)
    (hwa : ∀ β, |w α β| ≤ Ka) (hva : ∀ l, |v l| ≤ Kv) :
    |c * (w α ⬝ᵥ curvatureBilin (curvatureFromModes w M') ((curvatureLeft (curvatureFromModes w M')
      g)ᵀ *ᵥ (minibatchDiagMatrix S₁ *ᵥ curvatureBilin (curvatureFromModes w M') g g)) v)| ≤
      (|c| * ((D : ℝ) ^ 2 * (P : ℝ) ^ 5 * Ka * Kw ^ 3 * Kv)) * (BM ^ 3 * Bg ^ 3) := by
  set Q := curvatureFromModes w M'
  have hQ_le : ∀ β i j, |Q β i j| ≤ Kw * BM := fun β i j ↦ by
    dsimp only [Q]; rw [curvatureFromModes_apply]; simp only [Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    calc |∑ γ : Fin r, w γ β * M' γ i j|
      ≤ ∑ γ : Fin r, |w γ β| * BM := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun γ _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM_le γ i j) (abs_nonneg _))
    _ = (∑ γ : Fin r, |w γ β|) * BM := (Finset.sum_mul _ _ _).symm
    _ ≤ Kw * BM := mul_le_mul_of_nonneg_right (hKw β) hBM_nn
  have hb_le : ∀ β, |curvatureBilin Q g g β| ≤ (P : ℝ) * Bg * ((P : ℝ) * (Kw * BM) * Bg) :=
    fun β ↦ by
      rw [curvatureBilin_apply]; exact abs_dotProduct_le_of_le hg_le
        (abs_mulVec_le_of_le (hQ_le β) hg_le (mul_nonneg hKw_nn hBM_nn)) hBg_nn
  have hL_le : ∀ β k, |curvatureLeft Q g β k| ≤ (P : ℝ) * Bg * (Kw * BM) := fun β k ↦ by
    rw [curvatureLeft_apply]; exact abs_dotProduct_le_of_le hg_le (fun i ↦ hQ_le β i k) hBg_nn
  have hu_le : ∀ k, |((curvatureLeft Q g)ᵀ *ᵥ (minibatchDiagMatrix S₁ *ᵥ curvatureBilin Q g g)) k| ≤
      (D : ℝ) * ((P : ℝ) * Bg * (Kw * BM)) * ((P : ℝ) * Bg * ((P : ℝ) * (Kw * BM) * Bg)) :=
    fun k ↦ abs_dotProduct_le_of_le (fun β ↦ hL_le β k) (fun β ↦ by
      rw [minibatchDiagMatrix_mulVec_apply, abs_mul]
      have h1 : |minibatchDiagMatrix S₁ β β| ≤ 1 := by
        rw [minibatchDiagMatrix_apply_same]; split_ifs <;> norm_num
      simpa using mul_le_mul h1 (hb_le β) (abs_nonneg _) zero_le_one) (by positivity)
  have hfin : |w α ⬝ᵥ curvatureBilin Q
      ((curvatureLeft Q g)ᵀ *ᵥ (minibatchDiagMatrix S₁ *ᵥ curvatureBilin Q g g)) v| ≤
      (D : ℝ) * Ka * ((P : ℝ) * ((D : ℝ) * ((P : ℝ) * Bg * (Kw * BM)) *
        ((P : ℝ) * Bg * ((P : ℝ) * (Kw * BM) * Bg))) * ((P : ℝ) * (Kw * BM) * Kv)) :=
    abs_dotProduct_le_of_le hwa (fun β ↦ by
      rw [curvatureBilin_apply]; exact abs_dotProduct_le_of_le hu_le
        (abs_mulVec_le_of_le (hQ_le β) hva (mul_nonneg hKw_nn hBM_nn)) (by positivity)) hKa_nn
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hfin.trans_eq (by ring)) (abs_nonneg _)

private lemma single_le_sum_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ ∑ j : ι, |f j| :=
  Finset.single_le_sum (f := fun j ↦ |f j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

section PrivateSecondDeriv

variable {D P r B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J₀ : Matrix (Fin D) (Fin P) ℝ} {w : Fin r → Fin D → ℝ} {v : Fin r → Fin P → ℝ}
  {σ : Fin r → ℝ} (hST : IsSingularTripleFamily J₀ w v σ) {V : ℝ → ℝ} {Vz : ℝ}
  {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq)
  {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ} (hM : IsSymmetricCurvatureEnsemble σ V μ M)
  {z₀ : Ω → Fin D → ℝ} (hz : IsMeanZeroVarResidual Vz μ z₀)
  {Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ}
  (hQ : ∀ ω, Q ω = curvatureFromModes w (fun γ ↦ M γ ω))
  (hIndPMz : IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ)
  (hIndMz : IndepFun (fun ω γ ↦ M γ ω) z₀ μ)

include hP hM hz hQ hIndPMz hIndMz

private lemma secondDeriv_c₄_integrable (α : Fin r) :
    Integrable (secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α)) μ := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  rcases (isSymmetricCurvatureEnsemble_iff _ _ _ _).mp hM with ⟨_, hM_meas, _⟩
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨hz_meas, _, _⟩
  let g₀ : Ω → Fin P → ℝ := fun ω ↦ J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)
  let BM : Ω → ℝ := fun ω ↦ ∑ γ : Fin r, ∑ i : Fin P, ∑ j : Fin P, |M γ ω i j|
  let Bg : Ω → ℝ := fun ω ↦ ∑ i : Fin P, |g₀ ω i|
  let Kw : ℝ := ∑ β : Fin D, ∑ γ : Fin r, |w γ β|
  let Kv : ℝ := ∑ l : Fin P, |v α l|
  let Ka : ℝ := ∑ β : Fin D, |w α β|
  let C : ℝ := |(2 * (B : ℝ) ^ 4)⁻¹| * ((D : ℝ) ^ 2 * (P : ℝ) ^ 5 * Ka * Kw ^ 3 * Kv)
  have hBM4 : MemLp BM 4 μ := memLp_finsetSum Finset.univ fun γ _ ↦
    memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
      (symmCurvature_entry_memLp hM γ i j le_rfl).abs
  have hBg4 : MemLp Bg 4 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (g₀_entry_memLp_four hP hz J₀ i).abs
  have mg_prod : Measurable (fun q : Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ) ↦
      J₀ᵀ *ᵥ (q.1 *ᵥ q.2)) := (measurable_const_mulVec J₀ᵀ).comp measurable_mat_mulVec
  have hdom : Integrable (fun ω ↦ C * (BM ω ^ 3 * Bg ω ^ 3)) μ :=
    (((indepFun_M_P0z hP hM hz hIndPMz hIndMz).comp
      ((Finset.measurable_sum Finset.univ fun γ _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ continuous_abs.measurable.comp
          ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_pi_apply γ))).pow_const 3)
      ((Finset.measurable_sum Finset.univ fun i _ ↦ continuous_abs.measurable.comp
        ((measurable_pi_apply i).comp mg_prod)).pow_const 3)).integrable_mul
      (memLp_cube_integrable hBM4) (memLp_cube_integrable hBg4)).const_mul C
  have mg₀ : Measurable g₀ := mg_prod.comp
    ((isUniformMinibatchSeq_measurable hP 0).prodMk (measurable_pi_iff.mpr hz_meas))
  have mQ : ∀ β i j, Measurable (fun ω ↦ Q ω β i j) := fun β i j ↦ by
    rw [show (fun ω ↦ Q ω β i j) = fun ω ↦ ∑ γ : Fin r, w γ β * M γ ω i j from funext fun ω ↦ by
      rw [hQ ω, curvatureFromModes_apply]; simp [Matrix.sum_apply, Matrix.smul_apply]]
    exact Finset.measurable_sum Finset.univ fun γ _ ↦ measurable_const.mul (hM_meas γ i j)
  have m_bilin : ∀ {u z : Ω → Fin P → ℝ}, Measurable u → Measurable z →
      Measurable (fun ω ↦ curvatureBilin (Q ω) (u ω) (z ω)) := fun hu hz' ↦
    measurable_pi_iff.mpr fun β ↦ by
      simp_rw [curvatureBilin_apply]
      exact measurable_dotProduct hu (measurable_mat_mulVec.comp
        ((Matrix.measurable_iff.mpr (mQ β)).prodMk hz'))
  have m_cleftT : Measurable (fun ω ↦ (curvatureLeft (Q ω) (g₀ ω))ᵀ) :=
    Matrix.measurable_iff.mpr fun k β ↦ by
      simp_rw [Matrix.transpose_apply, curvatureLeft_apply]
      exact measurable_dotProduct mg₀ (measurable_pi_iff.mpr fun i ↦ mQ β i k)
  have mu : Measurable (fun ω ↦ (curvatureLeft (Q ω) (g₀ ω))ᵀ *ᵥ
      (Pseq 1 ω *ᵥ curvatureBilin (Q ω) (g₀ ω) (g₀ ω))) :=
    measurable_mat_mulVec.comp (m_cleftT.prodMk (measurable_mat_mulVec.comp
      ((isUniformMinibatchSeq_measurable hP 1).prodMk (m_bilin mg₀ mg₀))))
  have mc4_meas : Measurable (fun ω ↦ secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α) ω) := by
    simp_rw [secondDerivQuarticCoeff_def]
    exact measurable_const.mul
      (measurable_dotProduct measurable_const (m_bilin mu measurable_const))
  refine hdom.mono' mc4_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [secondDerivQuarticCoeff_def, Real.norm_eq_abs, hQ ω, hPS 1 ω]; dsimp only [C, g₀]
  have hM_le : ∀ γ i j, |M γ ω i j| ≤ BM ω := fun γ i j ↦
    (Finset.single_le_sum (f := fun j' ↦ |M γ ω i j'|) (fun _ _ ↦ by positivity)
      (Finset.mem_univ j)).trans <|
    (Finset.single_le_sum (f := fun i' ↦ ∑ j', |M γ ω i' j'|) (fun _ _ ↦ by positivity)
      (Finset.mem_univ i)).trans <|
    Finset.single_le_sum (f := fun γ' ↦ ∑ i', ∑ j', |M γ' ω i' j'|) (fun _ _ ↦ by positivity)
      (Finset.mem_univ γ)
  exact secondDerivQuarticCoeff_abs_le ((2 * (B : ℝ) ^ 4)⁻¹) w (v α) (S 1 ω) (fun γ ↦ M γ ω)
    (g₀ ω) α (BM ω) (Bg ω) Kw Kv Ka (by positivity) (by positivity) (by positivity)
    (by positivity) hM_le (fun i ↦ single_le_sum_abs (g₀ ω) i)
    (fun β ↦ Finset.single_le_sum (f := fun β' ↦ ∑ γ : Fin r, |w γ β'|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ β))
    (fun β ↦ single_le_sum_abs (w α) β) (fun l ↦ single_le_sum_abs (v α) l)

include hST

private lemma secondDeriv_c₁_integrable_and_integral (α : Fin r) :
    Integrable (sdC₁ B Pseq Q z₀ J₀ (w α) (v α)) μ ∧
    ∫ ω, sdC₁ B Pseq Q z₀ J₀ (w α) (v α) ω ∂μ = 0 := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _, _⟩
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨_, hz_mem, _⟩
  let Fu : (Matrix (Fin D) (Fin D) ℝ × Matrix (Fin D) (Fin D) ℝ) × (Fin D → ℝ) → Fin P → ℝ :=
    fun q ↦ J₀ᵀ *ᵥ ((q.1.2 - q.1.1) *ᵥ q.2)
  have hu_int : ∀ j : Fin P, Integrable (fun ω ↦ Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j) μ :=
    fun j ↦ by
      rw [show (fun ω ↦ Fu ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j) = fun ω ↦ ∑ β : Fin D,
          J₀ β j * (z₀ ω β * Pseq 1 ω β β - z₀ ω β * Pseq 0 ω β β) from funext fun ω ↦ by
        simp only [Fu, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun β _ ↦ congrArg (J₀ β j * ·) ?_
        rw [Finset.sum_eq_single β (fun k _ hkβ ↦ by simp [Matrix.sub_apply,
          isUniformMinibatchSeq_entry_eq_zero_of_ne hP 1 ω hkβ.symm,
          isUniformMinibatchSeq_entry_eq_zero_of_ne hP 0 ω hkβ.symm])
          (fun h ↦ absurd (Finset.mem_univ β) h)]
        simp only [Matrix.sub_apply]; ring]
      exact memLp_integrable_of_le (p := 4) (by norm_num) (memLp_finsetSum Finset.univ fun β _ ↦
        (((hz_mem β).mul (isUniformMinibatchSeq_entry_memLp_top hP 1 β β)).sub
          ((hz_mem β).mul (isUniformMinibatchSeq_entry_memLp_top hP 0 β β))).const_mul (J₀ β j))
  have h0 := integral_phi_eq_zero_of_indep hP hM hz hIndPMz hIndMz hw hQ α (v α) Fu
    ((measurable_const_mulVec J₀ᵀ).comp measurable_mat_sub_mulVec) hu_int
  refine ⟨h0.1.const_mul _, ?_⟩
  change ∫ ω, -(B : ℝ)⁻¹ * _ ∂μ = 0; rw [integral_const_mul, h0.2, mul_zero]

private lemma secondDeriv_c₂_termA (α : Fin r) :
    Integrable (fun ω ↦ w α ⬝ᵥ curvatureBilin (Q ω)
      ((curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))ᵀ *ᵥ (Pseq 1 ω *ᵥ z₀ ω)) (v α)) μ ∧
    ∫ ω, w α ⬝ᵥ curvatureBilin (Q ω) ((curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))ᵀ *ᵥ
        (Pseq 1 ω *ᵥ z₀ ω)) (v α) ∂μ =
      ∑ β₀ : Fin D, ∑ β₁ : Fin D, (batchFraction B D) ^ 2 *
        ∫ ω, z₀ ω β₀ * z₀ ω β₁ * (∑ γ : Fin r, w γ β₁ *
          (((fun j ↦ J₀ β₀ j) ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α))) ∂μ := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _, _⟩
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  rcases (isMeanZeroVarResidual_iff _ _ _).mp hz with ⟨_, hz_mem, _⟩
  let GM : Fin D → Fin D → (Fin r → Matrix (Fin P) (Fin P) ℝ) → ℝ := fun β₀ β₁ M' ↦
    ∑ γ : Fin r, w γ β₁ * (((fun j ↦ J₀ β₀ j) ᵥ* M' γ) ⬝ᵥ (M' α *ᵥ v α))
  let H : Fin D → Fin D → Ω → ℝ := fun β₀ β₁ ω ↦ (z₀ ω β₀ * z₀ ω β₁) * GM β₀ β₁ (fun γ ↦ M γ ω)
  have ha_eq : ∀ ω, w α ⬝ᵥ curvatureBilin (Q ω)
        ((curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))ᵀ *ᵥ (Pseq 1 ω *ᵥ z₀ ω)) (v α) =
      ∑ β₀ : Fin D, ∑ β₁ : Fin D, (Pseq 1 ω β₁ β₁ * Pseq 0 ω β₀ β₀) * H β₀ β₁ ω := fun ω ↦ by
    rw [hQ ω, dotProduct_curvatureBilin_fromModes hw,
      mulVec_transpose_curvatureLeft_fromModes_eq_sum]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have hP0 : ∀ γ : Fin r, ((J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α) =
        ∑ β₀ : Fin D, Pseq 0 ω β₀ β₀ *
          (z₀ ω β₀ * (((fun j ↦ J₀ β₀ j) ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α))) := fun γ ↦ by
      have hg₀_exp : ∀ i : Fin P, (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) i =
          ∑ β₀ : Fin D, Pseq 0 ω β₀ β₀ * (z₀ ω β₀ * J₀ β₀ i) := fun i ↦ by
        rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun β₀ _ ↦ by
          rw [Matrix.transpose_apply, hPS 0 ω, minibatchDiagMatrix_mulVec_apply]; ring
      simp_rw [vecMul_dot_mulVec_eq_sum, hg₀_exp, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext j; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β₀ _ ↦ Finset.sum_congr rfl
        fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [show ∀ γ : Fin r, w γ ⬝ᵥ (Pseq 1 ω *ᵥ z₀ ω) =
        ∑ β₁ : Fin D, Pseq 1 ω β₁ β₁ * (w γ β₁ * z₀ ω β₁) from fun γ ↦ by
      rw [hPS 1 ω, dot_minibatch_mulVec_eq_sum], hP0, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext β₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β₀ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_
    simp only [H, GM, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
  have mGM : ∀ β₀ β₁, Measurable (GM β₀ β₁) := fun β₀ β₁ ↦
    Finset.measurable_sum Finset.univ fun γ _ ↦ measurable_const.mul (measurable_dotProduct
      (measurable_vecMul_mat measurable_const (measurable_pi_apply γ))
      (measurable_mat_mulVec_const (measurable_pi_apply α) (v α)))
  have hGM_int : ∀ β₀ β₁, Integrable (fun ω ↦ GM β₀ β₁ (fun γ ↦ M γ ω)) μ := fun β₀ β₁ ↦ by
    rw [show (fun ω ↦ GM β₀ β₁ (fun γ ↦ M γ ω)) = fun ω ↦ ∑ γ : Fin r, w γ β₁ *
        ∑ j : Fin P, (∑ i : Fin P, J₀ β₀ i * M γ ω i j) * (∑ k : Fin P, M α ω j k * v α k) from
      funext fun ω ↦ by simp only [GM, dotProduct, Matrix.vecMul, Matrix.mulVec]]
    exact memLp_integrable_of_le (p := 2) (by norm_num) (memLp_finsetSum Finset.univ fun γ _ ↦
      (memLp_finsetSum Finset.univ fun j _ ↦ memLp_mul_four_four
        (memLp_finsetSum Finset.univ fun i _ ↦
          (symmCurvature_entry_memLp hM γ i j le_rfl).const_mul _)
        (memLp_finsetSum Finset.univ fun k _ ↦
          (symmCurvature_entry_memLp hM α j k le_rfl).mul_const _)
      ).const_mul _)
  have hH_int : ∀ β₀ β₁, Integrable (H β₀ β₁) μ := fun β₀ β₁ ↦
    (hIndMz.symm.comp ((measurable_pi_apply β₀).mul (measurable_pi_apply β₁))
      (mGM β₀ β₁)).integrable_mul (memLp_prod_integrable (hz_mem β₀) (hz_mem β₁)) (hGM_int β₀ β₁)
  have hterm_int : ∀ β₀ β₁ : Fin D,
      Integrable (fun ω ↦ (Pseq 1 ω β₁ β₁ * Pseq 0 ω β₀ β₀) * H β₀ β₁ ω) μ := fun β₀ β₁ ↦
    (hH_int β₀ β₁).bdd_mul ((isUniformMinibatchSeq_measurable_entry hP 1 β₁ β₁).mul
      (isUniformMinibatchSeq_measurable_entry hP 0 β₀ β₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ show ‖Pseq 1 ω β₁ β₁ * Pseq 0 ω β₀ β₀‖ ≤ (1 : ℝ) from by
        rw [norm_mul, ← one_mul (1 : ℝ)]
        exact mul_le_mul (isUniformMinibatchSeq_entry_norm_le_one hP 1 ω β₁ β₁)
          (isUniformMinibatchSeq_entry_norm_le_one hP 0 ω β₀ β₀) (norm_nonneg _) zero_le_one)
  simp_rw [ha_eq]; have hs := integrable_and_integral_finsetSum2 hterm_int
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun β₀ _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ ?_)⟩
  have hm_P10 : Measurable (fun f : ℕ → Matrix (Fin D) (Fin D) ℝ ↦ f 1 β₁ β₁ * f 0 β₀ β₀) :=
    ((Matrix.measurable_apply (i := β₁) (j := β₁)).comp (measurable_pi_apply 1)).mul
      ((Matrix.measurable_apply (i := β₀) (j := β₀)).comp (measurable_pi_apply 0))
  have hm_H : Measurable (fun q : (Fin r → Matrix (Fin P) (Fin P) ℝ) × (Fin D → ℝ) ↦
      q.2 β₀ * q.2 β₁ * GM β₀ β₁ q.1) :=
    (((measurable_pi_apply β₀).comp measurable_snd).mul
      ((measurable_pi_apply β₁).comp measurable_snd)).mul ((mGM β₀ β₁).comp measurable_fst)
  have hind_PH : IndepFun (fun ω ↦ Pseq 1 ω β₁ β₁ * Pseq 0 ω β₀ β₀) (H β₀ β₁) μ :=
    hIndPMz.comp hm_P10 hm_H
  have hind_P10 : IndepFun (fun ω ↦ Pseq 1 ω β₁ β₁) (fun ω ↦ Pseq 0 ω β₀ β₀) μ :=
    (isUniformMinibatchSeq_indepFun hP one_ne_zero).comp
      (Matrix.measurable_apply (i := β₁) (j := β₁)) (Matrix.measurable_apply (i := β₀) (j := β₀))
  have hP10_int : Integrable (fun ω ↦ Pseq 1 ω β₁ β₁ * Pseq 0 ω β₀ β₀) μ :=
    (isUniformMinibatchSeq_entry_integrable hP 0 β₀ β₀).bdd_mul
      (isUniformMinibatchSeq_measurable_entry hP 1 β₁ β₁).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ isUniformMinibatchSeq_entry_norm_le_one hP 1 ω β₁ β₁)
  rw [integral_mul_of_indep hind_PH hP10_int (hH_int β₀ β₁),
    integral_mul_of_indep hind_P10 (isUniformMinibatchSeq_entry_integrable hP 1 β₁ β₁)
      (isUniformMinibatchSeq_entry_integrable hP 0 β₀ β₀),
    integral_minibatchDiagMatrix_entry hP 1 β₁ β₁,
    integral_minibatchDiagMatrix_entry hP 0 β₀ β₀]; simp only [↓reduceIte]; ring

private lemma secondDeriv_c₂_integrable_and_integral (hB : 1 ≤ B) (α : Fin r) :
    Integrable (sdC₂ B Pseq Q z₀ J₀ (w α) (v α)) μ ∧
    ∫ ω, sdC₂ B Pseq Q z₀ J₀ (w α) (v α) ω ∂μ = ∑ β₀ : Fin D, ∑ β₁ : Fin D, ((D : ℝ) ^ 2)⁻¹ *
      ∫ ω, z₀ ω β₀ * z₀ ω β₁ * (∑ γ : Fin r, w γ β₁ *
        (((fun j ↦ J₀ β₀ j) ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α))) ∂μ := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _, _⟩
  let Fb : (Matrix (Fin D) (Fin D) ℝ × Matrix (Fin D) (Fin D) ℝ) × (Fin D → ℝ) → Fin P → ℝ :=
    fun q ↦ J₀ᵀ *ᵥ (q.1.2 *ᵥ (J₀ *ᵥ g₀Of J₀ q.1.1 q.2))
  have hb_int : ∀ j : Fin P, Integrable (fun ω ↦ Fb ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j) μ :=
    fun j ↦ by
      rw [show (fun ω ↦ Fb ((Pseq 0 ω, Pseq 1 ω), z₀ ω) j) = fun ω ↦ ∑ β : Fin D, J₀ β j *
          ((∑ k : Fin P, J₀ β k * g₀Of J₀ (Pseq 0 ω) (z₀ ω) k) * Pseq 1 ω β β) from
        funext fun ω ↦ by
          simp only [Fb, g₀Of, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun β _ ↦ congrArg (J₀ β j * ·) ?_
          rw [Finset.sum_eq_single β (fun k _ hkβ ↦ by
              rw [isUniformMinibatchSeq_entry_eq_zero_of_ne hP 1 ω hkβ.symm, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ β) h), mul_comm _ (Pseq 1 ω β β)]]
      exact memLp_integrable_of_le (p := 4) (by norm_num) (memLp_finsetSum Finset.univ fun β _ ↦
        ((memLp_finsetSum Finset.univ fun k _ ↦
          (g₀_entry_memLp_four hP hz J₀ k).const_mul (J₀ β k)).mul
          (isUniformMinibatchSeq_entry_memLp_top hP 1 β β)).const_mul (J₀ β j))
  have ha := secondDeriv_c₂_termA hST hP hM hz hQ hIndPMz hIndMz α
  have hb := integral_phi_eq_zero_of_indep hP hM hz hIndPMz hIndMz hw hQ α (v α) Fb
    ((measurable_const_mulVec J₀ᵀ).comp (measurable_mat_mulVec.comp
      ((measurable_snd.comp measurable_fst).prodMk ((measurable_const_mulVec J₀).comp
        ((measurable_g₀Of J₀).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))))
    hb_int
  refine ⟨(ha.1.add hb.1).const_mul (((B : ℝ) ^ 2)⁻¹), ?_⟩
  change ∫ ω, ((B : ℝ) ^ 2)⁻¹ * (w α ⬝ᵥ curvatureBilin (Q ω)
      ((curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))ᵀ *ᵥ (Pseq 1 ω *ᵥ z₀ ω)) (v α) +
      w α ⬝ᵥ curvatureBilin (Q ω) (Fb ((Pseq 0 ω, Pseq 1 ω), z₀ ω)) (v α)) ∂μ = _
  rw [integral_const_mul, integral_add ha.1 hb.1, ha.2, hb.2, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₀ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
  rw [batchFraction_def, div_pow, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hBne), one_mul]

private lemma secondDeriv_c₃_termA (α : Fin r) :
    Integrable (fun ω ↦ w α ⬝ᵥ curvatureBilin (Q ω)
      ((curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))ᵀ *ᵥ
        (Pseq 1 ω *ᵥ (J₀ *ᵥ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))))) (v α)) μ ∧
    ∫ ω, w α ⬝ᵥ curvatureBilin (Q ω)
      ((curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))ᵀ *ᵥ
        (Pseq 1 ω *ᵥ (J₀ *ᵥ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))))) (v α) ∂μ =
      (batchFraction B D) ^ 2 * (P : ℝ) * (σ α) ^ 3 * V (σ α) * Vz := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _, _, hJw⟩
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  let g₀ : Ω → Fin P → ℝ := fun ω ↦ g₀Of J₀ (Pseq 0 ω) (z₀ ω)
  have hg₀_mem4 : ∀ j : Fin P, MemLp (fun ω ↦ g₀ ω j) 4 μ :=
    fun j ↦ g₀_entry_memLp_four hP hz J₀ j
  let Frest : Fin D → Matrix (Fin D) (Fin D) ℝ ×
      ((Fin r → Matrix (Fin P) (Fin P) ℝ) × (Fin D → ℝ)) → ℝ := fun β₁ q ↦
    let g := g₀Of J₀ q.1 q.2.2;
    ∑ γ : Fin r, w γ β₁ * (J₀ *ᵥ g) β₁ * ((g ᵥ* q.2.1 γ) ⬝ᵥ (q.2.1 α *ᵥ v α))
  have mFrest : ∀ β₁, Measurable (Frest β₁) := fun β₁ ↦
    Finset.measurable_sum Finset.univ fun γ _ ↦
      (measurable_const.mul ((measurable_pi_apply β₁).comp
        ((measurable_const_mulVec J₀).comp (measurable_g₀_snd J₀)))).mul (measurable_dotProduct
        (measurable_vecMul_mat (measurable_g₀_snd J₀)
          ((measurable_pi_apply γ).comp (measurable_fst.comp measurable_snd)))
        (measurable_mat_mulVec_const
          ((measurable_pi_apply α).comp (measurable_fst.comp measurable_snd)) (v α)))
  have hsplit : ∀ ω, w α ⬝ᵥ curvatureBilin (Q ω) ((curvatureLeft (Q ω) (J₀ᵀ *ᵥ
        (Pseq 0 ω *ᵥ z₀ ω)))ᵀ *ᵥ (Pseq 1 ω *ᵥ (J₀ *ᵥ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))))) (v α) =
      ∑ β₁ : Fin D, Pseq 1 ω β₁ β₁ * Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω)) := fun ω ↦ by
    change w α ⬝ᵥ curvatureBilin (Q ω)
        ((curvatureLeft (Q ω) (g₀ ω))ᵀ *ᵥ (Pseq 1 ω *ᵥ (J₀ *ᵥ g₀ ω))) (v α) = _
    rw [hQ ω, dotProduct_curvatureBilin_fromModes hw,
      mulVec_transpose_curvatureLeft_fromModes_eq_sum]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have hP1 : ∀ γ : Fin r, w γ ⬝ᵥ (Pseq 1 ω *ᵥ (J₀ *ᵥ g₀ ω)) =
        ∑ β₁ : Fin D, Pseq 1 ω β₁ β₁ * (w γ β₁ * (J₀ *ᵥ g₀ ω) β₁) :=
      fun γ ↦ by rw [hPS 1 ω, dot_minibatch_mulVec_eq_sum]
    simp_rw [hP1, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    simp only [Frest, g₀, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
  have hArest_int : ∀ β₁ : Fin D,
      Integrable (fun ω ↦ Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) μ := fun β₁ ↦ by
    have hpoint : (fun ω ↦ Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) =
        fun ω ↦ ∑ γ : Fin r, ∑ j : Fin P, ∑ i : Fin P, ∑ k : Fin P,
          (M γ ω i j * M α ω j k) * (w γ β₁ * v α k * (J₀ *ᵥ g₀ ω) β₁ * g₀ ω i) := by
      ext ω; dsimp only [Frest]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      change w γ β₁ * (J₀ *ᵥ g₀ ω) β₁ * ((g₀ ω ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α)) = _
      rw [vecMul_dot_mulVec_eq_sum]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpoint]; refine (integrable_and_integral_finsetSum4 fun γ j i k ↦ ?_).1
    have mG : Measurable (fun q : Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ) ↦
        w γ β₁ * v α k * (J₀ *ᵥ g₀Of J₀ q.1 q.2) β₁ * g₀Of J₀ q.1 q.2 i) :=
      (measurable_const.mul ((measurable_pi_apply β₁).comp
        ((measurable_const_mulVec J₀).comp (measurable_g₀Of J₀)))).mul
        ((measurable_pi_apply i).comp (measurable_g₀Of J₀))
    have hJg : MemLp (fun ω ↦ (J₀ *ᵥ g₀ ω) β₁) 4 μ := by
      have hv : (fun ω ↦ (J₀ *ᵥ g₀ ω) β₁) = fun ω ↦ ∑ l : Fin P, J₀ β₁ l * g₀ ω l := by
        ext ω; simp [Matrix.mulVec, dotProduct]
      rw [hv]; exact memLp_finsetSum Finset.univ fun l _ ↦ (hg₀_mem4 l).const_mul (J₀ β₁ l)
    have hG : Integrable (fun ω ↦ w γ β₁ * v α k * (J₀ *ᵥ g₀ ω) β₁ * g₀ ω i) μ := by
      have heq : (fun ω ↦ w γ β₁ * v α k * (J₀ *ᵥ g₀ ω) β₁ * g₀ ω i) =
          fun ω ↦ (w γ β₁ * v α k) * ((J₀ *ᵥ g₀ ω) β₁ * g₀ ω i) := by ext ω; ring
      rw [heq]; exact (memLp_prod_integrable hJg (hg₀_mem4 i)).const_mul _
    exact (integrable_and_integral_M2_mul_P0z hP hM hz hIndPMz hIndMz γ α i j j k mG hG).1
  have hP1 := integral_sum_P1_mul_rest hP hM hz hIndPMz Frest mFrest hArest_int
  simp_rw [hsplit]; refine ⟨hP1.1, ?_⟩; rw [hP1.2]
  let G' : Fin r → Fin P → Fin P → Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ) → ℝ := fun γ k i q ↦
    σ γ * v α k * (v γ ⬝ᵥ g₀Of J₀ q.1 q.2) * g₀Of J₀ q.1 q.2 i
  have mG' : ∀ γ k i, Measurable (G' γ k i) := fun γ k i ↦
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul ((measurable_pi_apply l).comp (measurable_g₀Of J₀)))).mul
      ((measurable_pi_apply i).comp (measurable_g₀Of J₀))
  have hG' : ∀ γ k i, Integrable (fun ω ↦ G' γ k i (Pseq 0 ω, z₀ ω)) μ := fun γ k i ↦ by
    have hdot := memLp_finsetSum Finset.univ fun l _ ↦ (hg₀_mem4 l).const_mul (v γ l)
    have heq : (fun ω ↦ G' γ k i (Pseq 0 ω, z₀ ω)) =
        fun ω ↦ (σ γ * v α k) * ((v γ ⬝ᵥ g₀ ω) * g₀ ω i) := by ext ω; dsimp [G', g₀]; ring
    rw [heq]; exact (memLp_prod_integrable hdot (hg₀_mem4 i)).const_mul _
  have hM_term : ∀ γ j i k,
      Integrable (fun ω ↦ (M γ ω i j * M α ω j k) * G' γ k i (Pseq 0 ω, z₀ ω)) μ ∧
      ∫ ω, (M γ ω i j * M α ω j k) * G' γ k i (Pseq 0 ω, z₀ ω) ∂μ =
        (∫ ω, M γ ω i j * M α ω j k ∂μ) * ∫ ω, G' γ k i (Pseq 0 ω, z₀ ω) ∂μ := fun γ j i k ↦
    integrable_and_integral_M2_mul_P0z hP hM hz hIndPMz hIndMz γ α i j j k (mG' γ k i) (hG' γ k i)
  have hsum_Arest : ∀ ω, (∑ β₁ : Fin D, Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) =
      ∑ γ : Fin r, ∑ j : Fin P, ∑ i : Fin P, ∑ k : Fin P,
        (M γ ω i j * M α ω j k) * G' γ k i (Pseq 0 ω, z₀ ω) := fun ω ↦ by
    have hw_dot : ∀ γ : Fin r, ∑ β₁ : Fin D, w γ β₁ * (J₀ *ᵥ g₀ ω) β₁ =
        σ γ * (v γ ⬝ᵥ g₀ ω) := fun γ ↦ by
      change w γ ⬝ᵥ (J₀ *ᵥ g₀ ω) = σ γ * (v γ ⬝ᵥ g₀ ω)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJw γ, smul_dotProduct, smul_eq_mul]
    dsimp only [Frest]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hfac : (∑ β₁ : Fin D, w γ β₁ * (J₀ *ᵥ g₀ ω) β₁ * ((g₀ ω ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α))) =
        (σ γ * (v γ ⬝ᵥ g₀ ω)) * ((g₀ ω ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α)) := by
      rw [← hw_dot γ, Finset.sum_mul]
    change _ = ∑ j, ∑ i, ∑ k, (M γ ω i j * M α ω j k) * G' γ k i (Pseq 0 ω, z₀ ω)
    rw [hfac, vecMul_dot_mulVec_eq_sum]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by dsimp [G', g₀]; ring
  simp_rw [hsum_Arest]
  rw [integral_finsetSum _ fun γ _ ↦ (integrable_and_integral_finsetSum3 fun j i k ↦
    (hM_term γ j i k).1).1]
  have hγ_sum : ∀ γ : Fin r, ∫ ω, ∑ j : Fin P, ∑ i : Fin P, ∑ k : Fin P,
      (M γ ω i j * M α ω j k) * G' γ k i (Pseq 0 ω, z₀ ω) ∂μ =
      if γ = α then (P : ℝ) * σ α * V (σ α) * (batchFraction B D * Vz * (σ α) ^ 2) else 0 := by
    intro γ
    have hstep : ∀ j i k : Fin P, ∫ ω, (M γ ω i j * M α ω j k) * G' γ k i (Pseq 0 ω, z₀ ω) ∂μ =
        if γ = α ∧ i = k then V (σ α) * (σ α * ∫ ω, (v α ⬝ᵥ g₀ ω) * (v α i * g₀ ω i) ∂μ)
        else 0 := fun j i k ↦ by
      rw [(hM_term γ j i k).2, integral_symmCurvature_mul_entry hM γ α i j j k]
      by_cases hγα : γ = α <;> by_cases hik : i = k
      · subst hγα hik
        have hp : (fun ω ↦ G' γ i i (Pseq 0 ω, z₀ ω)) =
            fun ω ↦ σ γ * ((v γ ⬝ᵥ g₀ ω) * (v γ i * g₀ ω i)) := by ext ω; dsimp [G', g₀]; ring
        simp [hp, integral_const_mul]
      · have hne : ¬((i = j ∧ j = k) ∨ (i = k ∧ j = j)) := by
          rintro (⟨rfl, rfl⟩ | ⟨h, _⟩) <;> [exact hik rfl; exact hik h]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne, zero_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hik]
      · simp [hγα]
      · simp [hγα]
    rw [(integrable_and_integral_finsetSum3 fun j i k ↦ (hM_term γ j i k).1).2]; simp_rw [hstep]
    by_cases hγα : γ = α
    · subst hγα; simp only [true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hint_i : ∀ i : Fin P, Integrable (fun ω ↦ (v γ ⬝ᵥ g₀ ω) * (v γ i * g₀ ω i)) μ :=
        fun i ↦ memLp_prod_integrable
          (memLp_finsetSum Finset.univ fun l _ ↦ (hg₀_mem4 l).const_mul (v γ l))
          ((hg₀_mem4 i).const_mul (v γ i))
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hint_i i]
      have hsq : (fun ω ↦ ∑ i : Fin P, (v γ ⬝ᵥ g₀ ω) * (v γ i * g₀ ω i)) =
          fun ω ↦ (v γ ⬝ᵥ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))) ^ 2 := by
        ext ω; rw [← Finset.mul_sum, sq]; rfl
      rw [hsq, integral_dot_v_g₀_sq hP hz (indepFun_P0_z₀ hIndPMz) hST γ]; ring
    · simp [hγα]
  simp [hγ_sum]; ring

private lemma secondDeriv_c₃_termB (α : Fin r) :
    Integrable (fun ω ↦ w α ⬝ᵥ curvatureBilin (Q ω) (J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ curvatureBilin (Q ω)
      (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))) (v α)) μ ∧
    ∫ ω, w α ⬝ᵥ curvatureBilin (Q ω) (J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ curvatureBilin (Q ω)
      (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))) (v α) ∂μ =
      (batchFraction B D) ^ 2 * V (σ α) * Vz *
        (2 * (σ α) ^ 3 - σ α * ∑ i : Fin P, (v α i) ^ 2 * (J₀ᵀ * J₀) i i) := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _, _, hJw⟩
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  let g₀ : Ω → Fin P → ℝ := fun ω ↦ g₀Of J₀ (Pseq 0 ω) (z₀ ω)
  have hg₀_mem4 : ∀ j : Fin P, MemLp (fun ω ↦ g₀ ω j) 4 μ :=
    fun j ↦ g₀_entry_memLp_four hP hz J₀ j
  let Frest : Fin D → Matrix (Fin D) (Fin D) ℝ ×
      ((Fin r → Matrix (Fin P) (Fin P) ℝ) × (Fin D → ℝ)) → ℝ := fun β₁ q ↦
    let g := g₀Of J₀ q.1 q.2.2;
    ∑ γ : Fin r, w γ β₁ * (g ⬝ᵥ (q.2.1 γ *ᵥ g)) * ((fun j ↦ J₀ β₁ j) ⬝ᵥ (q.2.1 α *ᵥ v α))
  have mFrest : ∀ β₁, Measurable (Frest β₁) := fun β₁ ↦
    Finset.measurable_sum Finset.univ fun γ _ ↦
      (measurable_const.mul (measurable_dotProduct (measurable_g₀_snd J₀)
        (measurable_mat_mulVec.comp (((measurable_pi_apply γ).comp
          (measurable_fst.comp measurable_snd)).prodMk (measurable_g₀_snd J₀))))).mul
        (measurable_dotProduct measurable_const (measurable_mat_mulVec_const
          ((measurable_pi_apply α).comp (measurable_fst.comp measurable_snd)) (v α)))
  have hsplit : ∀ ω, w α ⬝ᵥ curvatureBilin (Q ω) (J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ curvatureBilin (Q ω)
      (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)))) (v α) =
      ∑ β₁ : Fin D, Pseq 1 ω β₁ β₁ * Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω)) := fun ω ↦ by
    change w α ⬝ᵥ curvatureBilin (Q ω)
        (J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ curvatureBilin (Q ω) (g₀ ω) (g₀ ω))) (v α) = _
    rw [hQ ω, dotProduct_curvatureBilin_fromModes hw, curvatureBilin_fromModes]
    have hexp : J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ ∑ γ : Fin r, (g₀ ω ⬝ᵥ (M γ ω *ᵥ g₀ ω)) • w γ) =
        fun j ↦ ∑ β₁ : Fin D, ∑ γ : Fin r,
          J₀ β₁ j * Pseq 1 ω β₁ β₁ * ((g₀ ω ⬝ᵥ (M γ ω *ᵥ g₀ ω)) * w γ β₁) := by
      ext j; rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [Matrix.transpose_apply, hPS 1 ω, minibatchDiagMatrix_mulVec_apply, Finset.sum_apply,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp, dotProduct]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    dsimp only [Frest, g₀]; rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    conv_rhs => arg 2; arg 2; rw [dotProduct]
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_pair_int : ∀ i j, Integrable (fun ω ↦ g₀ ω i * g₀ ω j) μ := fun i j ↦
    memLp_prod_integrable (hg₀_mem4 i) (hg₀_mem4 j)
  have hBrest_int : ∀ β₁ : Fin D,
      Integrable (fun ω ↦ Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) μ := fun β₁ ↦ by
    have hpoint : (fun ω ↦ Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) =
        fun ω ↦ ∑ γ : Fin r, ∑ i : Fin P, ∑ j : Fin P, ∑ k : Fin P, ∑ l : Fin P,
          (M γ ω i j * M α ω k l) * (w γ β₁ * J₀ β₁ k * v α l * (g₀ ω i * g₀ ω j)) := by
      ext ω; dsimp only [Frest]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      change w γ β₁ * (g₀ ω ⬝ᵥ (M γ ω *ᵥ g₀ ω)) * ((fun j ↦ J₀ β₁ j) ⬝ᵥ (M α ω *ᵥ v α)) = _
      rw [mul_assoc, dot_mulVec_mul_dot_mulVec_eq_sum]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpoint]; refine integrable_finsetSum _ fun γ _ ↦
      (integrable_and_integral_finsetSum4 fun i j k l ↦ ?_).1
    exact (integrable_and_integral_M2_mul_P0z hP hM hz hIndPMz hIndMz γ α i j k l
      (measurable_const.mul (((measurable_pi_apply i).comp (measurable_g₀Of J₀)).mul
        ((measurable_pi_apply j).comp (measurable_g₀Of J₀)))) ((hg_pair_int i j).const_mul _)).1
  have hP1 := integral_sum_P1_mul_rest hP hM hz hIndPMz Frest mFrest hBrest_int
  simp_rw [hsplit]; refine ⟨hP1.1, ?_⟩; rw [hP1.2]
  let G' : Fin r → Fin P → Fin P → Fin P → Fin P →
      Matrix (Fin D) (Fin D) ℝ × (Fin D → ℝ) → ℝ := fun γ i j k l q ↦
    σ γ * v γ k * v α l * (g₀Of J₀ q.1 q.2 i * g₀Of J₀ q.1 q.2 j)
  have mG' : ∀ γ i j k l, Measurable (G' γ i j k l) := fun γ i j k l ↦
    measurable_const.mul (((measurable_pi_apply i).comp (measurable_g₀Of J₀)).mul
      ((measurable_pi_apply j).comp (measurable_g₀Of J₀)))
  have hM_term : ∀ γ i j k l,
      Integrable (fun ω ↦ (M γ ω i j * M α ω k l) * G' γ i j k l (Pseq 0 ω, z₀ ω)) μ ∧
      ∫ ω, (M γ ω i j * M α ω k l) * G' γ i j k l (Pseq 0 ω, z₀ ω) ∂μ =
        (∫ ω, M γ ω i j * M α ω k l ∂μ) * ∫ ω, G' γ i j k l (Pseq 0 ω, z₀ ω) ∂μ :=
    fun γ i j k l ↦ integrable_and_integral_M2_mul_P0z hP hM hz hIndPMz hIndMz
      γ α i j k l (mG' γ i j k l) ((hg_pair_int i j).const_mul _)
  have hsum_Brest : ∀ ω, (∑ β₁ : Fin D, Frest β₁ (Pseq 0 ω, (fun γ ↦ M γ ω, z₀ ω))) =
      ∑ γ : Fin r, ∑ i : Fin P, ∑ j : Fin P, ∑ k : Fin P, ∑ l : Fin P,
        (M γ ω i j * M α ω k l) * G' γ i j k l (Pseq 0 ω, z₀ ω) := fun ω ↦ by
    have hw_col : ∀ γ : Fin r, (∑ β₁ : Fin D, w γ β₁ * ((fun j ↦ J₀ β₁ j) ⬝ᵥ (M α ω *ᵥ v α))) =
        σ γ * (v γ ⬝ᵥ (M α ω *ᵥ v α)) := fun γ ↦ by
      have hJw_eq : (fun j ↦ ∑ β₁ : Fin D, w γ β₁ * J₀ β₁ j) = σ γ • v γ := by
        ext j; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun (hJw γ) j
      rw [← smul_eq_mul, ← smul_dotProduct, ← hJw_eq]
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β₁ _ ↦ by ring
    dsimp only [Frest]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hfac : (∑ β₁ : Fin D, w γ β₁ * (g₀ ω ⬝ᵥ (M γ ω *ᵥ g₀ ω)) *
        ((fun j ↦ J₀ β₁ j) ⬝ᵥ (M α ω *ᵥ v α))) =
        σ γ * ((g₀ ω ⬝ᵥ (M γ ω *ᵥ g₀ ω)) * (v γ ⬝ᵥ (M α ω *ᵥ v α))) := by
      rw [mul_left_comm (σ γ), ← hw_col γ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β₁ _ ↦ by ring
    change _ = ∑ i, ∑ j, ∑ k, ∑ l, (M γ ω i j * M α ω k l) * G' γ i j k l (Pseq 0 ω, z₀ ω)
    rw [hfac, dot_mulVec_mul_dot_mulVec_eq_sum]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [G', g₀]; ring
  simp_rw [hsum_Brest]
  rw [integral_finsetSum _ fun γ _ ↦ (integrable_and_integral_finsetSum4 fun i j k l ↦
    (hM_term γ i j k l).1).1]
  have hγ_sum : ∀ γ : Fin r, ∫ ω, ∑ i : Fin P, ∑ j : Fin P, ∑ k : Fin P, ∑ l : Fin P,
      (M γ ω i j * M α ω k l) * G' γ i j k l (Pseq 0 ω, z₀ ω) ∂μ =
      if γ = α then V (σ α) * Vz * batchFraction B D *
        (2 * (σ α) ^ 3 - σ α * ∑ i : Fin P, (v α i) ^ 2 * (J₀ᵀ * J₀) i i) else 0 := fun γ ↦ by
    have hstep : ∀ i j k l : Fin P,
        ∫ ω, (M γ ω i j * M α ω k l) * G' γ i j k l (Pseq 0 ω, z₀ ω) ∂μ =
          if γ = α then (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then V (σ α) else 0) *
            (v α k * v α l) * (σ α * ∫ ω, g₀ ω i * g₀ ω j ∂μ) else 0 := fun i j k l ↦ by
      rw [(hM_term γ i j k l).2, integral_symmCurvature_mul_entry hM γ α i j k l]
      by_cases hγα : γ = α
      · subst hγα
        have hp : (fun ω ↦ G' γ i j k l (Pseq 0 ω, z₀ ω)) =
            fun ω ↦ (σ γ * (v γ k * v γ l)) * (g₀ ω i * g₀ ω j) := by ext ω; dsimp [G', g₀]; ring
        rw [hp, integral_const_mul]; simp only [true_and]; split_ifs <;> ring
      · simp [hγα]
    rw [(integrable_and_integral_finsetSum4 fun i j k l ↦ (hM_term γ i j k l).1).2]
    simp_rw [hstep]
    by_cases hγα : γ = α
    · subst hγα; simp only [↓reduceIte, ← Finset.sum_mul]
      have h1 : ∀ i j : Fin P, (fun ω ↦ (v γ i * g₀ ω i) * (v γ j * g₀ ω j)) =
          fun ω ↦ (v γ i * v γ j) * (g₀ ω i * g₀ ω j) := fun _ _ ↦ by ext ω; ring
      have hij : ∀ i j : Fin P,
          (∑ k : Fin P, ∑ l : Fin P,
            (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then V (σ γ) else 0) * (v γ k * v γ l)) *
            (σ γ * ∫ ω, g₀ ω i * g₀ ω j ∂μ) =
          σ γ * V (σ γ) * (2 * ∫ ω, (v γ i * g₀ ω i) * (v γ j * g₀ ω j) ∂μ -
            if i = j then (v γ i) ^ 2 * ∫ ω, (g₀ ω i) ^ 2 ∂μ else 0) := fun i j ↦ by
        rw [sum_pair_symm_eq (V (σ γ)) (v γ) i j, h1 i j, integral_const_mul]
        by_cases hij' : i = j <;> simp [hij', ← sq] <;> ring
      simp_rw [hij, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hdot_int : ∀ i j : Fin P, Integrable (fun ω ↦ (v γ i * g₀ ω i) * (v γ j * g₀ ω j)) μ :=
        fun i j ↦ by rw [h1 i j]; exact (hg_pair_int i j).const_mul _
      have hsum_dot : (∑ i : Fin P, ∑ j : Fin P, ∫ ω, (v γ i * g₀ ω i) * (v γ j * g₀ ω j) ∂μ) =
          batchFraction B D * Vz * (σ γ) ^ 2 := by
        rw [← (integrable_and_integral_finsetSum2 hdot_int).2]
        have hsq : (fun ω ↦ ∑ i : Fin P, ∑ j : Fin P, (v γ i * g₀ ω i) * (v γ j * g₀ ω j)) =
            fun ω ↦ (v γ ⬝ᵥ (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))) ^ 2 := by
          ext ω; dsimp only [g₀, g₀Of]; rw [dotProduct, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hsq, integral_dot_v_g₀_sq hP hz (indepFun_P0_z₀ hIndPMz) hST γ]
      have hdiag : (∑ i : Fin P, ∑ j : Fin P,
          if i = j then (v γ i) ^ 2 * ∫ ω, (g₀ ω i) ^ 2 ∂μ else 0) =
          batchFraction B D * Vz * ∑ i : Fin P, (v γ i) ^ 2 * (J₀ᵀ * J₀) i i := by
        dsimp only [g₀, g₀Of]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simp_rw [integral_g₀_entry_sq hP hz (indepFun_P0_z₀ hIndPMz) J₀]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [← Finset.mul_sum]; rw [hsum_dot, hdiag]; ring
    · simp [hγα]
  simp [hγ_sum]; ring

private lemma secondDeriv_c₃_integrable_and_integral (hB : 1 ≤ B) (α : Fin r) :
    Integrable (sdC₃ B Pseq Q z₀ J₀ (w α) (v α)) μ ∧
    ∫ ω, sdC₃ B Pseq Q z₀ J₀ (w α) (v α) ω ∂μ = -((B : ℝ)⁻¹ * ((D : ℝ) ^ 2)⁻¹) * V (σ α) * Vz *
      (((P : ℝ) + 1) * (σ α) ^ 3 -
        (1 / 2 : ℝ) * σ α * ∑ i : Fin P, (v α i) ^ 2 * (J₀ᵀ * J₀) i i) := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA := secondDeriv_c₃_termA hST hP hM hz hQ hIndPMz hIndMz α
  have hB' := secondDeriv_c₃_termB hST hP hM hz hQ hIndPMz hIndMz α
  refine ⟨(hA.1.add (hB'.1.const_mul (1 / 2 : ℝ))).const_mul (-((B : ℝ) ^ 3)⁻¹), ?_⟩
  change ∫ ω, -((B : ℝ) ^ 3)⁻¹ * _ ∂μ = _
  rw [integral_const_mul, integral_add hA.1 (hB'.1.const_mul (1 / 2 : ℝ)), integral_const_mul,
    hA.2, hB'.2, batchFraction_def]
  field_simp [hBne]; ring

private lemma secondDeriv_integral_expand (hB : 1 ≤ B) (α : Fin r) (η : ℝ) :
    ∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w α) (v α)
          (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ =
      (∑ β₀ : Fin D, ∑ β₁ : Fin D, ((D : ℝ) ^ 2)⁻¹ *
        ∫ ω, z₀ ω β₀ * z₀ ω β₁ * (∑ γ : Fin r, w γ β₁ *
          (((fun j ↦ J₀ β₀ j) ᵥ* M γ ω) ⬝ᵥ (M α ω *ᵥ v α))) ∂μ) * η ^ 2 +
      (-((B : ℝ)⁻¹ * ((D : ℝ) ^ 2)⁻¹) * V (σ α) * Vz *
        (((P : ℝ) + 1) * (σ α) ^ 3 -
          (1 / 2 : ℝ) * σ α * ∑ i : Fin P, (v α i) ^ 2 * (J₀ᵀ * J₀) i i)) * η ^ 3 +
      (∫ ω, secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α) ω ∂μ) * η ^ 4 := by
  have hc1 := secondDeriv_c₁_integrable_and_integral hST hP hM hz hQ hIndPMz hIndMz α
  have hc2 := secondDeriv_c₂_integrable_and_integral hST hP hM hz hQ hIndPMz hIndMz hB α
  have hc3 := secondDeriv_c₃_integrable_and_integral hST hP hM hz hQ hIndPMz hIndMz hB α
  have hc4 : Integrable (secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α)) μ :=
    secondDeriv_c₄_integrable hP hM hz hQ hIndPMz hIndMz α
  have hf1 : Integrable (fun ω ↦ sdC₁ B Pseq Q z₀ J₀ (w α) (v α) ω * η) μ := hc1.1.mul_const η
  have hf2 : Integrable (fun ω ↦ sdC₂ B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 2) μ := hc2.1.mul_const _
  have hf3 : Integrable (fun ω ↦ sdC₃ B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 3) μ := hc3.1.mul_const _
  have hf4 : Integrable (fun ω ↦ secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 4) μ :=
    hc4.mul_const (η ^ 4)
  have h12 : Integrable (fun ω ↦ sdC₁ B Pseq Q z₀ J₀ (w α) (v α) ω * η +
      sdC₂ B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 2) μ := hf1.add hf2
  have h34 : Integrable (fun ω ↦ sdC₃ B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 3 +
      secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 4) μ := hf3.add hf4
  have hpoly : (fun ω ↦ discreteSecondDeriv (fun t ↦ approxSingularValue (w α) (v α)
        (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0) =
      fun ω ↦ (sdC₁ B Pseq Q z₀ J₀ (w α) (v α) ω * η +
          sdC₂ B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 2) +
        (sdC₃ B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 3 +
          secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α) ω * η ^ 4) := by
    ext ω; dsimp only [sdC₁, sdC₂, sdC₃]
    rw [discreteSecondDeriv_approxSingularValue_zero_poly, secondDerivQuarticCoeff_def]; ring
  rw [hpoly, integral_add h12 h34, integral_add hf1 hf2, integral_add hf3 hf4,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
    hc1.2, zero_mul, zero_add, hc2.2, hc3.2]; ring

end PrivateSecondDeriv

/-- Theorem 3.1 (Eq. (17), exact form): difference between the minibatch
expected discrete second derivative $\mathbb{E}[\Delta_2 \hat{\sigma}_{\alpha, 0}]$ and the
full-batch expectation $d_2(\eta)$, including the exact $-(B^{-1} - D^{-1})$ prefactor and the
$O(1)$-in-$P$ finite-parameter curvature contribution. -/
theorem cons_sharp_secondDeriv_exact {D P r B : ℕ} (hB : 1 ≤ B) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {J₀ : Matrix (Fin D) (Fin P) ℝ} {w : Fin r → Fin D → ℝ}
    {v : Fin r → Fin P → ℝ} {σ : Fin r → ℝ} (hST : IsSingularTripleFamily J₀ w v σ)
    {V : ℝ → ℝ} {Vz : ℝ} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) {z₀ : Ω → Fin D → ℝ}
    (hz : IsMeanZeroVarResidual Vz μ z₀) {Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ ω, Q ω = curvatureFromModes w (fun γ ↦ M γ ω))
    (hIndPMz : IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ)
    (hIndMz : IndepFun (fun ω γ ↦ M γ ω) z₀ μ) (α : Fin r) (η : ℝ) :
    ∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w α) (v α)
          (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ -
      fullBatchSecondDerivExpect μ Q z₀ J₀ (w α) (v α) η =
      -((B : ℝ)⁻¹ - (D : ℝ)⁻¹) * ((D : ℝ) ^ 2)⁻¹ * η ^ 3 * V (σ α) * Vz *
        (((P : ℝ) + 1) * (σ α) ^ 3 -
          (1 / 2 : ℝ) * σ α * ∑ i : Fin P, (v α i) ^ 2 * (J₀ᵀ * J₀) i i) +
      (∫ ω, secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α) ω -
        secondDerivQuarticCoeff D
          (fun _ _ ↦ minibatchDiagMatrix (Finset.univ : Finset (Fin D)))
          Q z₀ J₀ (w α) (v α) ω ∂μ) * η ^ 4 := by
  have hprob : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hD : 1 ≤ D := le_trans hB (isUniformMinibatchSeq_le_dim hP)
  let Pfb : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ :=
    fun _ _ ↦ minibatchDiagMatrix (Finset.univ : Finset (Fin D))
  have hPfb := fullBatchPseq_isUniformMinibatchSeq D hprob
  have hIndfb : IndepFun (fun ω t ↦ Pfb t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ :=
    indepFun_const_left (fun _ : ℕ ↦ minibatchDiagMatrix (Finset.univ : Finset (Fin D)))
      (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω))
  rw [fullBatchSecondDerivExpect_def,
    secondDeriv_integral_expand hST hP hM hz hQ hIndPMz hIndMz hB α η,
    secondDeriv_integral_expand hST hPfb hM hz hQ hIndfb hIndMz hD α η,
    integral_sub (secondDeriv_c₄_integrable hP hM hz hQ hIndPMz hIndMz α)
      (secondDeriv_c₄_integrable hPfb hM hz hQ hIndfb hIndMz α)]; ring

/-- Theorem 3.1 (Eq. (17), asymptotic $O(\eta^4)$ form). -/
theorem cons_sharp_secondDeriv_isBigO {D P r B : ℕ} (hB : 1 ≤ B) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {J₀ : Matrix (Fin D) (Fin P) ℝ} {w : Fin r → Fin D → ℝ}
    {v : Fin r → Fin P → ℝ} {σ : Fin r → ℝ} (hST : IsSingularTripleFamily J₀ w v σ)
    {V : ℝ → ℝ} {Vz : ℝ} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ}
    (hM : IsSymmetricCurvatureEnsemble σ V μ M) {z₀ : Ω → Fin D → ℝ}
    (hz : IsMeanZeroVarResidual Vz μ z₀) {Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ ω, Q ω = curvatureFromModes w (fun γ ↦ M γ ω))
    (hIndPMz : IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ)
    (hIndMz : IndepFun (fun ω γ ↦ M γ ω) z₀ μ) (α : Fin r) :
    (fun η ↦ (∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w α) (v α)
            (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ -
        fullBatchSecondDerivExpect μ Q z₀ J₀ (w α) (v α) η) -
      (-((B : ℝ)⁻¹ - (D : ℝ)⁻¹) * ((D : ℝ) ^ 2)⁻¹ * η ^ 3 * V (σ α) * Vz *
        (((P : ℝ) + 1) * (σ α) ^ 3 -
          (1 / 2 : ℝ) * σ α * ∑ i : Fin P, (v α i) ^ 2 * (J₀ᵀ * J₀) i i)))
      =O[𝓝 (0 : ℝ)] (fun η ↦ η ^ 4) := by
  let K : ℝ := ∫ ω, secondDerivQuarticCoeff B Pseq Q z₀ J₀ (w α) (v α) ω -
    secondDerivQuarticCoeff D (fun _ _ ↦ minibatchDiagMatrix (Finset.univ : Finset (Fin D)))
      Q z₀ J₀ (w α) (v α) ω ∂μ
  refine Asymptotics.IsBigO.of_bound |K| (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [sub_eq_of_eq_add (by rw [cons_sharp_secondDeriv_exact hB hST hP hM hz hQ hIndPMz hIndMz,
    add_comm]), norm_mul, Real.norm_eq_abs]

end Papers.arxiv_2404_19261
