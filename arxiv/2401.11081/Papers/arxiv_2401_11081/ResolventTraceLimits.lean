module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.QuadraticForm
public import PaperLib.Probability.SpikedSampleCovariance.ResolventTraceLimits
public import Papers.arxiv_2401_11081.Defs
public import Papers.arxiv_2401_11081.FixedPoints
public import Papers.arxiv_2401_11081.WishartAndBlocks

import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
import Papers.arxiv_2401_11081.Regularization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Resolvent Trace Asymptotics and Bag-Weight Spectral Limits

This module establishes convergence-in-measure algebra, the two-point bag-weight spectral measure
(`bagWeightMeasure`), zero-regularization Marchenko--Pastur Stieltjes limits at $\lambda \to 0^+$,
quadratic-form concentration (`tendstoInMeasure_dotProduct_mulVec_sub_trace`), resolvent trace
limits (`tendstoInMeasure_trace_inv_quadWeight`, `tendstoInMeasure_mul_trace_sq_inv_quadWeight`),
and rank-one Sherman--Morrison row-0 resolvent limits (`diagWeight_row0_limits`) under standard
Lean axioms (`arXiv:2401.11081v1`).

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  `\label{lem:var}`, `\label{proof:lem:var}` (lines 593–632).
* `main_thm_proof.tex`: `\label{lem:var}` (lines 80–97).
-/

public section

namespace Papers.arxiv_2401_11081


open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal
open TauCeti.Probability (stdGaussianMatrix measurePreserving_entry_stdGaussianMatrix
  integral_sq_gaussianReal integral_sub_pow_four_gaussianReal
  measurePreserving_splitRows_stdGaussianMatrix indepFun_splitRows_stdGaussianMatrix)

/-! ### 1. Convergence-in-measure algebra and matrix resolvent helpers -/

section ConvergenceAndMatrixTools

section TM
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Constant function converges in probability to itself. -/
theorem tendstoInMeasure_const_fn (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) ↦ c) atTop (fun _ ↦ c) :=
  fun _ hε ↦ by simp [hε.ne']

/-- Index-shift invariance for convergence in probability. -/
theorem tendstoInMeasure_shift {f : ℕ → Ω → ℝ} {L : Ω → ℝ} (R₀ : ℕ)
    (h : TendstoInMeasure P (fun r ↦ f (r + R₀)) atTop L) : TendstoInMeasure P f atTop L :=
  fun ε hε ↦ (tendsto_add_atTop_iff_nat R₀).mp (h ε hε)

variable [IsProbabilityMeasure P]

/-- A convergent deterministic scalar sequence converges in probability. -/
theorem tendstoInMeasure_seq {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    TendstoInMeasure P (fun r (_ : Ω) ↦ a r) atTop (fun _ ↦ L) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ε hε
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun r hr ↦ by
    have h := hN r hr; rw [Real.dist_eq] at h; simp [h.not_ge]

/-- Binary continuous mapping theorem for convergence in probability to constants. -/
theorem tendstoInMeasure_comp₂ {φ : ℝ × ℝ → ℝ} {a b : ℝ} (hφ : ContinuousAt φ (a, b))
    {f g : ℕ → Ω → ℝ} (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun r ω ↦ φ (f r ω, g r ω)) atTop (fun _ ↦ φ (a, b)) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢; intro ε hε
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp hφ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hf δ hδ).add (hg δ hδ)) (fun _ ↦ measureReal_nonneg) fun r ↦
    (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot hω
  have hout := hδs (max_lt (by simpa [Real.dist_eq] using hnot.1)
    (by simpa [Real.dist_eq] using hnot.2) : dist (f r ω, g r ω) (a, b) < δ)
  rw [Real.dist_eq] at hout; linarith

/-- Unary continuous mapping theorem for convergence in probability to a constant. -/
theorem tendstoInMeasure_comp {φ : ℝ → ℝ} {a : ℝ} (hφ : ContinuousAt φ a) {f : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun r ω ↦ φ (f r ω)) atTop (fun _ ↦ φ a) :=
  tendstoInMeasure_comp₂ (b := a) (hφ.comp continuousAt_fst) hf hf

/-- Sum rule for convergence in probability to constants. -/
theorem tendstoInMeasure_add {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun r ω ↦ f r ω + g r ω) atTop (fun _ ↦ a + b) :=
  tendstoInMeasure_comp₂ (continuous_fst.add continuous_snd).continuousAt hf hg

/-- Difference rule for convergence in probability to constants. -/
theorem tendstoInMeasure_sub {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun r ω ↦ f r ω - g r ω) atTop (fun _ ↦ a - b) :=
  tendstoInMeasure_comp₂ (continuous_fst.sub continuous_snd).continuousAt hf hg

/-- Scalar multiplication rule for convergence in probability to a constant. -/
theorem tendstoInMeasure_const_mul (c : ℝ) {f : ℕ → Ω → ℝ} {a : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun r ω ↦ c * f r ω) atTop (fun _ ↦ c * a) :=
  tendstoInMeasure_comp (continuous_const.mul continuous_id).continuousAt hf

/-- Product rule for convergence in probability to constants. -/
theorem tendstoInMeasure_mul {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun r ω ↦ f r ω * g r ω) atTop (fun _ ↦ a * b) :=
  tendstoInMeasure_comp₂ (continuous_fst.mul continuous_snd).continuousAt hf hg

/-- Quotient rule for convergence in probability to constants with nonzero denominator limit. -/
theorem tendstoInMeasure_div {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) (hb : b ≠ 0) :
    TendstoInMeasure P (fun r ω ↦ f r ω / g r ω) atTop (fun _ ↦ a / b) :=
  tendstoInMeasure_comp₂ (continuousAt_fst.div continuousAt_snd (by simpa using hb)) hf hg

/-- Convergence in probability from uniform-plus-vanishing-error bounds on high-probability
events. -/
theorem tendstoInMeasure_of_le_goodEvent {f : ℕ → Ω → ℝ} {L : ℝ}
    (h : ∀ δ > 0, ∃ (G : ℕ → Set Ω) (e : ℕ → Ω → ℝ), Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) ∧
      TendstoInMeasure P e atTop (fun _ ↦ (0 : ℝ)) ∧
      ∀ᶠ r in atTop, ∀ ω ∈ G r, |f r ω - L| ≤ δ + |e r ω|) :
    TendstoInMeasure P f atTop (fun _ ↦ L) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  obtain ⟨G, e, hGc, he, hbd⟩ := h (ε / 2) (half_pos hε)
  have hGc_r : Tendsto (fun r ↦ P.real (G r)ᶜ) atTop (𝓝 0) := by
    simpa [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)] using hGc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hGc_r.add ((tendstoInMeasure_iff_measureReal_norm.mp he) _ (half_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbd] with r hr
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_cases hG : ω ∈ G r
  · right; have := hr ω hG; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢; linarith
  · exact Or.inl hG

/-- Transfer convergence in probability across functions equal almost everywhere on high-probability
events. -/
theorem tendstoInMeasure_of_eqOn_goodEvent_ae {G : ℕ → Set Ω}
    (hGc : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0))
    {f g : ℕ → Ω → ℝ} {L : ℝ} (hg : TendstoInMeasure P g atTop (fun _ ↦ L))
    (heq : ∀ r, ∀ᵐ ω ∂P, ω ∈ G r → f r ω = g r ω) : TendstoInMeasure P f atTop (fun _ ↦ L) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hg ⊢; intro ε hε
  have hGc_r : Tendsto (fun r ↦ P.real (G r)ᶜ) atTop (𝓝 0) := by
    simpa [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)] using hGc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hg ε hε).add hGc_r) (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
  have hN : P {ω | ω ∈ G r ∧ f r ω ≠ g r ω} = 0 :=
    measure_mono_null (fun _ hω ↦ not_imp.mpr hω) (ae_iff.mp (heq r))
  refine ((measureReal_mono (fun ω hω ↦ by
    by_cases hG : ω ∈ G r
    · by_cases hfg : f r ω = g r ω
      · exact Or.inl (Or.inl (by simpa [hfg] using hω))
      · exact Or.inr ⟨hG, hfg⟩
    · exact Or.inl (Or.inr hG) : {ω | ε ≤ ‖f r ω - L‖} ⊆
      ({ω | ε ≤ ‖g r ω - L‖} ∪ (G r)ᶜ) ∪ {ω | ω ∈ G r ∧ f r ω ≠ g r ω})).trans
    (measureReal_union_le _ _)).trans <| by
      simpa [measureReal_def, hN] using add_le_add_right (measureReal_union_le _ _) 0

end TM

private lemma stdGauss_m4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : HasLaw Z (stdGaussianMatrix p n) P) :
    IsStandardizedFourthMomentMatrix Z P 3 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hpi := (measurePreserving_entry_stdGaussianMatrix p n).fun_comp_hasLaw hZ
  have hc : ∀ ij : Fin p × Fin n, HasLaw (fun ω ↦ Z ω ij.1 ij.2) γ P := fun ij ↦
    (measurePreserving_eval (μ := fun _ : Fin p × Fin n ↦ γ) ij).fun_comp_hasLaw hpi
  have hId : ∀ ij : Fin p × Fin n, IdentDistrib (fun ω ↦ Z ω ij.1 ij.2) id P γ :=
    fun ij ↦ (hc ij).identDistrib ⟨aemeasurable_id, Measure.map_id⟩
  have hmem4 : MemLp (id : ℝ → ℝ) 4 γ := memLp_id_gaussianReal 4
  rw [isStandardizedFourthMomentMatrix_iff]
  refine ⟨by rw [iIndepFun_iff_map_fun_eq_pi_map fun ij ↦ (hc ij).aemeasurable, hpi.map_eq];
             congr 1; funext ij; exact (hc ij).map_eq.symm,
    fun i j ↦ (hId (i, j)).integrable_iff.mpr (memLp_one_iff_integrable.mp
      (hmem4.mono_exponent (by norm_num))),
    fun i j ↦ (hId (i, j)).integral_eq.trans integral_id_gaussianReal,
    fun i j ↦ ((hId (i, j)).comp (measurable_id.pow_const 2)).integral_eq.trans
      (by simpa [γ] using integral_sq_gaussianReal 0 1),
    fun i j ↦ ((hId (i, j)).comp (measurable_id.pow_const 4)).integrable_iff.mpr
      ((hmem4.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun _ ↦ by
        simp [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)])),
    fun i j ↦ (((hId (i, j)).comp (measurable_id.pow_const 4)).integral_eq.trans
      (by simpa [γ] using integral_sub_pow_four_gaussianReal 0 1)).le⟩

private lemma woodbury_tr {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((M * Mᵀ + lam • 1)⁻¹).trace = ((n : ℝ) - (d : ℝ)) / lam + ((Mᵀ * M + lam • 1)⁻¹).trace := by
  have hBd_pd : (Mᵀ * M + lam • 1).PosDef := by
    rw [add_comm]; exact (Matrix.PosDef.one.smul hlam).add_posSemidef (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self M)
  set Bd := Mᵀ * M + lam • 1; set Rd := Bd⁻¹
  have hBd_mul : Bd * Rd = 1 :=
    Matrix.mul_nonsing_inv Bd ((Matrix.isUnit_iff_isUnit_det Bd).mp hBd_pd.isUnit)
  rw [show (M * Mᵀ + lam • 1)⁻¹ = lam⁻¹ • (1 - M * Rd * Mᵀ) from Matrix.inv_eq_right_inv <| by
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, show (M * Mᵀ + lam • 1) *
          (M * Rd * Mᵀ) = M * (Bd * Rd) * Mᵀ by simp only [Bd, Matrix.add_mul, Matrix.mul_add,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc], hBd_mul,
        Matrix.mul_one, show M * Mᵀ + lam • (1 : Matrix (Fin n) (Fin n) ℝ) - M * Mᵀ = lam • 1
          by abel, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul],
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_mul_comm (M * Rd) Mᵀ, ← Matrix.mul_assoc, show (Mᵀ * M) * Rd = 1 - lam • Rd by
      rw [show Mᵀ * M = Bd - lam • (1 : Matrix (Fin d) (Fin d) ℝ) by dsimp [Bd]; abel,
        Matrix.sub_mul, hBd_mul, Matrix.smul_mul, Matrix.one_mul],
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]; field_simp [hlam.ne']; ring

private lemma ev_ge_floor {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) {μ : ℝ}
    (hfl : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) (i : Fin d) : μ ≤ hB.eigenvalues i := by
  have hev := hB.eigenvalues_eq i; simp only [star_trivial, RCLike.re_to_real] at hev
  have ho := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal i i
  simp only [ite_true, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at ho
  have h1 := hfl (hB.eigenvectorBasis i).ofLp; rwa [ho, mul_one, ← hev] at h1

private lemma tr_inv_pow {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) {μ : ℝ}
    (hμ : 0 < μ) (hfl : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) (m : ℕ) :
    ((B⁻¹) ^ m).trace = ∑ i : Fin d, ((hB.eigenvalues i)⁻¹) ^ m := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hB.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i : Fin d ↦ (hB.eigenvalues i)⁻¹)
  have hst : star U * U = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hst' : U * star U = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have hBinv : B⁻¹ = U * Dinv * star U := Matrix.inv_eq_right_inv <| by
    have hspec := hB.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
    rw [hspec]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hst,
      Matrix.one_mul, ← Matrix.mul_assoc _ Dinv, show Matrix.diagonal hB.eigenvalues * Dinv = 1 by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
        · subst hij; simp [(hμ.trans_le (ev_ge_floor hB hfl i)).ne']
        · simp [hij], Matrix.one_mul, hst']
  have hpow : (B⁻¹) ^ m = U * Dinv ^ m * star U := by
    induction m with
    | zero => simp [hst']
    | succ k ih => rw [pow_succ, ih, hBinv]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc
        (star U) U, hst, Matrix.one_mul, ← Matrix.mul_assoc _ Dinv, ← pow_succ]
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hst, Matrix.one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]; simp only [Pi.pow_apply]

private lemma inv_abs_sum_le {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ) {C : ℝ} (hC : ∀ i, |g i| ≤ C) :
    (d : ℝ)⁻¹ * |∑ i, g i| ≤ C := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc (d : ℝ)⁻¹ * |∑ i, g i| ≤ (d : ℝ)⁻¹ * ∑ i, |g i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hd_pos.le)
    _ ≤ (d : ℝ)⁻¹ * ∑ _i : Fin d, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hC i) (inv_nonneg.mpr hd_pos.le)
    _ = C := by simp [hd_pos.ne']

private lemma tr_inv_bounds {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) {μ : ℝ}
    (hμ : 0 < μ) (hfl : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) {lam : ℝ}
    (hlam : 0 < lam) :
    |(d : ℝ)⁻¹ * (B⁻¹).trace - (d : ℝ)⁻¹ * ((B + lam • 1)⁻¹).trace| ≤ lam / μ ^ 2 ∧
      |((d : ℝ)⁻¹ * (B⁻¹).trace - (d : ℝ)⁻¹ * ((B + lam • 1)⁻¹).trace) / lam -
          (d : ℝ)⁻¹ * (B⁻¹ * B⁻¹).trace| ≤ lam / μ ^ 3 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_nat
  · simp [div_nonneg hlam.le (sq_nonneg μ), div_nonneg hlam.le (pow_nonneg hμ.le 3)]
  set ev := hB.eigenvalues
  have h1 : (B⁻¹).trace = ∑ i : Fin d, (ev i)⁻¹ := by simpa [ev] using tr_inv_pow hB hμ hfl 1
  have h2 : (B⁻¹ * B⁻¹).trace = ∑ i : Fin d, ((ev i)⁻¹) ^ 2 := by
    simpa [ev, sq] using tr_inv_pow hB hμ hfl 2
  have hsum : ((B + lam • 1)⁻¹).trace = ∑ i : Fin d, (ev i + lam)⁻¹ := by
    have hnot : -lam ∉ spectrum ℝ B := by
      rw [hB.spectrum_eq_image_range]; rintro ⟨_, ⟨i, rfl⟩, hi⟩
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hi; linarith [ev_ge_floor hB hfl i]
    rw [show B + lam • (1 : Matrix (Fin d) (Fin d) ℝ) = B - (-lam) • 1 by
        rw [neg_smul, sub_neg_eq_add], hB.trace_inv_sub_smul_one hnot]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ev, sub_neg_eq_add]
  have hev : ∀ i, μ ≤ ev i ∧ 0 < ev i ∧ 0 < ev i + lam := fun i ↦
    let hi := ev_ge_floor hB hfl i; ⟨hi, hμ.trans_le hi, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [h1, hsum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd_nat))]
    refine inv_abs_sum_le hd_nat _ fun i ↦ ?_; obtain ⟨hi, hi_pos, hil_pos⟩ := hev i
    rw [show (ev i)⁻¹ - (ev i + lam)⁻¹ = lam / (ev i * (ev i + lam)) by
      field_simp [hi_pos.ne', hil_pos.ne']; ring, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hlam.le (by positivity) (by nlinarith)
  · rw [h1, hsum, h2, show ((d : ℝ)⁻¹ * ∑ i : Fin d, (ev i)⁻¹ -
          (d : ℝ)⁻¹ * ∑ i : Fin d, (ev i + lam)⁻¹) / lam - (d : ℝ)⁻¹ * ∑ i : Fin d, ((ev i)⁻¹) ^ 2
        = (d : ℝ)⁻¹ * ∑ i : Fin d, (((ev i)⁻¹ - (ev i + lam)⁻¹) / lam - ((ev i) ^ 2)⁻¹) by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_div, inv_pow]; ring,
      abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd_nat))]
    refine inv_abs_sum_le hd_nat _ fun i ↦ ?_; obtain ⟨hi, hi_pos, hil_pos⟩ := hev i
    rw [show ((ev i)⁻¹ - (ev i + lam)⁻¹) / lam - ((ev i) ^ 2)⁻¹ =
        -(lam / ((ev i) ^ 2 * (ev i + lam))) by
        field_simp [hlam.ne', hi_pos.ne', hil_pos.ne']; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have hsq : μ ^ 2 ≤ ev i ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hlam.le (by positivity) (by nlinarith)

end ConvergenceAndMatrixTools

/-! ### 2. Two-point bag-weight spectral measure and $\lambda \to 0^+$ Stieltjes limits -/

section BagWeightSpectralLaw

open scoped Matrix.Norms.L2Operator

/-- Two-point population spectral law
$H_{k,\rho} = \frac{1}{k} \delta_1 + \frac{k - 1}{k} \delta_\rho$ associated with the bag-level /
instance-level weight matrix $E = \rho I_n + (1 - \rho) S^\top S$. -/
noncomputable def bagWeightMeasure (k : ℕ) (ρ : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((k : ℝ)⁻¹) • Measure.dirac 1 +
    ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ)) • Measure.dirac ρ

/-- Definitional formula for `bagWeightMeasure`. -/
theorem bagWeightMeasure_def (k : ℕ) (ρ : ℝ) :
    bagWeightMeasure k ρ =
      ENNReal.ofReal ((k : ℝ)⁻¹) • Measure.dirac 1 +
        ENNReal.ofReal (((k : ℝ) - 1) / (k : ℝ)) • Measure.dirac ρ := by rfl

/-- Evaluation of the Bochner integral of any real-valued function against `bagWeightMeasure`. -/
theorem integral_bagWeightMeasure {k : ℕ} (hk : 0 < k) (ρ : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(bagWeightMeasure k ρ) =
      (k : ℝ)⁻¹ * f 1 + (((k : ℝ) - 1) / (k : ℝ)) * f ρ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hint : ∀ c x : ℝ, Integrable f (ENNReal.ofReal c • Measure.dirac x) := fun c x ↦ by
    by_cases h0 : ENNReal.ofReal c = 0
    · rw [h0, zero_smul]; exact integrable_zero_measure
    · exact (integrable_smul_measure h0 ENNReal.ofReal_ne_top).mpr (integrable_dirac (by simp))
  rw [bagWeightMeasure_def, integral_add_measure (hint _ _) (hint _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (Nat.cast_nonneg k)), smul_eq_mul, smul_eq_mul]

/-- `bagWeightMeasure k ρ` is a compactly supported nonnegative probability measure whenever
$k > 0$ and $\rho \ge 0$. -/
theorem isCompactNonnegProbMeasure_bagWeightMeasure {k : ℕ} {ρ : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ) :
    IsCompactNonnegProbMeasure (bagWeightMeasure k ρ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hprob : IsProbabilityMeasure (bagWeightMeasure k ρ) := ⟨by
    rw [bagWeightMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by positivity)
        (div_nonneg (by linarith) hk_pos.le),
      show (k : ℝ)⁻¹ + ((k : ℝ) - 1) / (k : ℝ) = 1 by field_simp [hk_pos.ne']; ring,
      ENNReal.ofReal_one]⟩
  have hsub : (bagWeightMeasure k ρ).support ⊆ ({1, ρ} : Set ℝ) := by
    refine Measure.support_subset_of_isClosed (isClosed_singleton.union isClosed_singleton) ?_
    have hm : MeasurableSet ({1, ρ} : Set ℝ)ᶜ :=
      (isClosed_singleton.union isClosed_singleton).measurableSet.compl
    rw [mem_ae_iff, bagWeightMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]; simp
  exact isCompactNonnegProbMeasure_iff.mpr ⟨hprob,
    ((isCompact_singleton (x := (1 : ℝ))).union isCompact_singleton).of_isClosed_subset
      Measure.isClosed_support hsub,
    hsub.trans (by rintro x (rfl | rfl) <;> [exact zero_le_one; exact hρ])⟩

private noncomputable abbrev cmpS (ψ : ℝ) (k : ℕ) (ρ : ℝ) :=
  realCompanionMPStieltjes ψ (bagWeightMeasure k ρ)

private noncomputable abbrev cmpD (ψ : ℝ) (k : ℕ) (ρ : ℝ) :=
  realCompanionMPStieltjesDeriv ψ (bagWeightMeasure k ρ)

private lemma pop_twoPoint {n c₁ : ℕ → ℕ} [∀ r, Nonempty (Fin (n r))] {k : ℕ} {ρ : ℝ}
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hc₁_le : ∀ r, c₁ r ≤ n r)
    (hrat : Tendsto (fun r ↦ (c₁ r : ℝ) / (n r : ℝ)) atTop (𝓝 (k : ℝ)⁻¹)) :
    IsAnisotropicPopulation
      (fun r ↦ Matrix.diagonal (fun j : Fin (n r) ↦ if j.val < c₁ r then 1 else ρ))
      (bagWeightMeasure k ρ) := by
  let w : ∀ r, Fin (n r) → ℝ := fun r j ↦ if j.val < c₁ r then 1 else ρ
  let A : ∀ r, Matrix (Fin (n r)) (Fin (n r)) ℝ := fun r ↦ Matrix.diagonal (w r)
  have hH := isCompactNonnegProbMeasure_bagWeightMeasure hk hρ
  have hpsd : ∀ r, (A r).PosSemidef := fun r ↦
    Matrix.posSemidef_diagonal_iff.mpr fun j ↦ by dsimp [w]; split_ifs <;> linarith
  let μH : ProbabilityMeasure ℝ := ⟨bagWeightMeasure k ρ, hH.isProbabilityMeasure⟩
  have hspec : Tendsto (fun r ↦ (A r).spectralMeasure (hpsd r).isHermitian) atTop (𝓝 μH) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    change Tendsto (fun r ↦ ∫ x, f x ∂((A r).spectralMeasure (hpsd r).isHermitian : Measure ℝ))
      atTop (𝓝 (∫ x, f x ∂(bagWeightMeasure k ρ)))
    rw [integral_bagWeightMeasure hk ρ f, show (((k : ℝ) - 1) / (k : ℝ)) = 1 - (k : ℝ)⁻¹ by
      field_simp [(Nat.cast_pos.mpr hk).ne']]
    refine ((hrat.mul_const (f 1)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hrat).mul_const _)).congr fun r ↦ ?_
    have heig : ∑ i : Fin (n r), f ((hpsd r).isHermitian.eigenvalues i) =
        ∑ i : Fin (n r), f (w r i) := by
      have h1 : (A r).charpoly.roots =
          Multiset.map (hpsd r).isHermitian.eigenvalues Finset.univ.val := by
        simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using
          (hpsd r).isHermitian.roots_charpoly_eq_eigenvalues
      have h2 : (A r).charpoly.roots = Multiset.map (w r) Finset.univ.val := by
        rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
        · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
        · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
      simpa only [Finset.sum, Function.comp_apply, Multiset.map_map] using
        congrArg (Multiset.sum ∘ Multiset.map f) (h1.symm.trans h2)
    rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul, heig]
    have hsplit : ∑ j : Fin (n r), f (w r j) = (c₁ r : ℝ) * f 1 + ((n r - c₁ r : ℕ) : ℝ) * f ρ :=
      by rw [← (finCongr (Nat.add_sub_of_le (hc₁_le r))).sum_comp, Fin.sum_univ_add]
         simp [w, finCongr_apply]
    have hn_pos : (0 : ℝ) < n r :=
      Nat.cast_pos.mpr (by simpa using (Fintype.card_pos (α := Fin (n r))))
    change _ = (n r : ℝ)⁻¹ * _; rw [hsplit, Nat.cast_sub (hc₁_le r)]; field_simp [hn_pos.ne']
  exact (isAnisotropicPopulation_iff A (bagWeightMeasure k ρ)).mpr
    ⟨hH, ⟨max 1 ρ, le_max_of_le_left zero_le_one, Eventually.of_forall fun r ↦ by
      change ‖Matrix.diagonal (w r)‖ ≤ max 1 ρ; rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).mpr fun j ↦ ?_
      dsimp [w]; split_ifs
      · simpa only [abs_one] using le_max_left 1 ρ
      · rw [abs_of_nonneg hρ]; exact le_max_right 1 ρ⟩, hpsd, hspec⟩

private noncomputable def silvG (ψ : ℝ) (k : ℕ) (ρ x : ℝ) : ℝ :=
  ψ * ((k : ℝ)⁻¹ * (x / (1 + x)) + (((k : ℝ) - 1) / (k : ℝ)) * (ρ * x / (1 + ρ * x)))

private lemma silvG_mono {ψ ρ x y : ℝ} {k : ℕ} (hk : 0 < k) (hρ : 0 ≤ ρ) (hψ : 0 < ψ)
    (hx : 0 ≤ x) (hxy : x ≤ y) : silvG ψ k ρ x ≤ silvG ψ k ρ y := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : x / (1 + x) ≤ y / (1 + y) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h2 : ρ * x / (1 + ρ * x) ≤ ρ * y / (1 + ρ * y) := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  have hk2 : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg k)
  dsimp [silvG]; gcongr

private lemma silv_u_eq {ψ ρ : ℝ} {k : ℕ} (hk : 0 < k) (hρ0 : 0 < ρ) (hψ : 1 < ψ) :
    silvG ψ k ρ (varFixedPointU ψ k ρ)⁻¹ = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hu_spec := varFixedPoint_spec hk (Or.inl ⟨hρ0, hψ⟩)
  have hu_pos := varFixedPointU_pos hk (Or.inl ⟨hρ0, hψ⟩)
  set u := varFixedPointU ψ k ρ; rw [isVarFixedPoint_iff] at hu_spec
  dsimp [silvG]; rw [show u⁻¹ / (1 + u⁻¹) = 1 / (1 + u) by field_simp [hu_pos.ne']; ring,
    show ρ * u⁻¹ / (1 + ρ * u⁻¹) = ρ / (ρ + u) by
      have hρu : ρ + u ≠ 0 := by linarith
      field_simp [hu_pos.ne', hρu]; ring]
  calc ψ * ((k : ℝ)⁻¹ * (1 / (1 + u)) + ((k : ℝ) - 1) / (k : ℝ) * (ρ / (ρ + u)))
      = (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u)) / (k : ℝ) := by ring
    _ = 1 := by rw [hu_spec.2.1, div_self hk_pos.ne']

private lemma silv_v_eq {ψ ρ : ℝ} {k : ℕ} (hk : 0 < k) (hρ0 : 0 < ρ) (hψ : 1 < ψ)
    {lam : ℝ} (hlam : 0 < lam) :
    lam * cmpS ψ k ρ lam + silvG ψ k ρ (cmpS ψ k ρ lam) = 1 := by
  have hH := isCompactNonnegProbMeasure_bagWeightMeasure hk hρ0.le
  set v := cmpS ψ k ρ lam
  have hv_pos := realCompanionMPStieltjes_pos (zero_lt_one.trans hψ) hH hlam
  have hsil := inv_realCompanionMPStieltjes_eq (zero_lt_one.trans hψ) hH hlam
  rw [integral_bagWeightMeasure hk ρ (fun t ↦ t / (1 + t * v))] at hsil
  have h1 := congrArg (v * ·) hsil; rw [mul_inv_cancel₀ hv_pos.ne'] at h1
  dsimp [silvG]; linear_combination -h1

private lemma mp_v_nhdsGT {ψ ρ : ℝ} {k : ℕ} (hk : 0 < k) (hρ0 : 0 < ρ) (hψ : 1 < ψ) :
    Tendsto (cmpS ψ k ρ) (𝓝[>] 0) (𝓝 (varFixedPointU ψ k ρ)⁻¹) := by
  have hψ_pos := zero_lt_one.trans hψ
  have hH := isCompactNonnegProbMeasure_bagWeightMeasure hk hρ0.le
  have hu_pos := varFixedPointU_pos hk (Or.inl ⟨hρ0, hψ⟩); set u := varFixedPointU ψ k ρ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hgu := silv_u_eq hk hρ0 hψ; rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set x₁ : ℝ := max (u⁻¹ / 2) (u⁻¹ - ε / 2)
  have hx₁_nn : 0 ≤ x₁ := le_max_of_le_left (by positivity)
  have hx₁_lt : x₁ < u⁻¹ := max_lt (half_lt_self (inv_pos.mpr hu_pos)) (by linarith)
  have hgx₁_lt : silvG ψ k ρ x₁ < 1 := by
    rw [← hgu]; dsimp [silvG]
    have hx1 : x₁ / (1 + x₁) < u⁻¹ / (1 + u⁻¹) := by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
    have hx2 : ρ * x₁ / (1 + ρ * x₁) ≤ ρ * u⁻¹ / (1 + ρ * u⁻¹) := by
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith [inv_pos.mpr hu_pos])]; nlinarith
    have h1k : 0 < ψ * (k : ℝ)⁻¹ := by positivity
    have h2k : 0 ≤ ψ * (((k : ℝ) - 1) / (k : ℝ)) :=
      mul_nonneg hψ_pos.le (div_nonneg (by linarith) hk_pos.le)
    nlinarith
  set δ : ℝ := (1 - silvG ψ k ρ x₁) * u
  refine ⟨δ, mul_pos (sub_pos.mpr hgx₁_lt) hu_pos, fun lam hlam_pos hlam_dist ↦ ?_⟩
  have hlam_lt : lam < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos : 0 < lam)] at hlam_dist
  set v := cmpS ψ k ρ lam
  have hv_pos := realCompanionMPStieltjes_pos hψ_pos hH hlam_pos
  have hgv_eq := silv_v_eq hk hρ0 hψ hlam_pos
  have hv_lt : v < u⁻¹ := by
    by_contra hge; push Not at hge
    linarith [silvG_mono hk hρ0.le hψ_pos (inv_pos.mpr hu_pos).le hge, mul_pos hlam_pos hv_pos]
  have hv_gt_x₁ : x₁ < v := by
    by_contra hv_le; push Not at hv_le
    have hgv_le := silvG_mono hk hρ0.le hψ_pos hv_pos.le hv_le
    have hlv : lam * v < 1 - silvG ψ k ρ x₁ :=
      (mul_lt_mul_of_pos_left hv_lt hlam_pos).trans_le ((mul_lt_mul_of_pos_right hlam_lt
        (inv_pos.mpr hu_pos)).le.trans_eq (by dsimp [δ]; field_simp [hu_pos.ne']))
    linarith
  have hx₁_ge : u⁻¹ - ε / 2 ≤ x₁ := le_max_right _ _; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma mp_vDeriv_nhdsGT {ψ ρ : ℝ} {k : ℕ} (hk : 0 < k) (hρ0 : 0 < ρ) (hψ : 1 < ψ) :
    Tendsto (cmpD ψ k ρ) (𝓝[>] 0) (𝓝 ((k : ℝ) * (1 + varFixedPointU ψ k ρ) ^ 2 /
      (varFixedPointU ψ k ρ ^ 2 * ψ * varFixedPointV ψ k ρ))) := by
  have hψ_pos := zero_lt_one.trans hψ
  have hH := isCompactNonnegProbMeasure_bagWeightMeasure hk hρ0.le
  have hu_pos := varFixedPointU_pos hk (Or.inl ⟨hρ0, hψ⟩)
  have hvu_spec := varFixedPoint_spec hk (Or.inl ⟨hρ0, hψ⟩)
  have hden_pos := varFixedPoint_stieltjes_deriv_pos hvu_spec hk hρ0.le
  have hden_inv := varFixedPoint_stieltjes_deriv_inv_eq hvu_spec hk hρ0.le
  set u := varFixedPointU ψ k ρ; have hu_inv : 0 < u⁻¹ := inv_pos.mpr hu_pos
  have ha_eq : 1 / (1 + u⁻¹ * 1) = u / (1 + u) := by field_simp [hu_pos.ne']; ring
  have hb_eq : ρ / (1 + ρ * u⁻¹) = ρ * u / (ρ + u) := by
    have hρu : ρ + u ≠ 0 := by linarith
    field_simp [hu_pos.ne', hρu]; ring
  let F : ℝ → ℝ := fun v ↦ ((v ^ 2)⁻¹ - ψ * ((k : ℝ)⁻¹ * (1 / (1 + v * 1)) ^ 2 +
    (((k : ℝ) - 1) / (k : ℝ)) * (ρ / (1 + ρ * v)) ^ 2))⁻¹
  have hFu : F u⁻¹ = (k : ℝ) * (1 + u) ^ 2 / (u ^ 2 * ψ * varFixedPointV ψ k ρ) := by
    dsimp [F]; rwa [ha_eq, hb_eq, inv_pow, inv_inv, show (k : ℝ)⁻¹ = 1 / (k : ℝ) by rw [one_div]]
  have hF_cont : ContinuousAt F u⁻¹ := by
    refine (((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hu_inv.ne')).sub
      (continuousAt_const.mul ((continuousAt_const.mul ((continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by dsimp; linarith)).pow 2)).add (continuousAt_const.mul ((continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by dsimp; nlinarith)).pow 2))))).inv₀ ?_
    change ((u⁻¹) ^ 2)⁻¹ - ψ * ((k : ℝ)⁻¹ * (1 / (1 + u⁻¹ * 1)) ^ 2 +
      (((k : ℝ) - 1) / (k : ℝ)) * (ρ / (1 + ρ * u⁻¹)) ^ 2) ≠ 0
    rw [ha_eq, hb_eq, inv_pow, inv_inv, show (k : ℝ)⁻¹ = 1 / (k : ℝ) by rw [one_div]]
    exact hden_pos.ne'
  rw [← hFu]; refine (hF_cont.tendsto.comp (mp_v_nhdsGT hk hρ0 hψ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [Function.comp_apply, cmpD, realCompanionMPStieltjesDeriv_eq hψ_pos hH hlam,
    integral_bagWeightMeasure hk ρ (fun t ↦ t ^ 2 / (1 + t * cmpS ψ k ρ lam) ^ 2)]
  dsimp [F]; simp only [one_div, mul_one, one_mul, one_pow, inv_pow, div_pow]

private lemma mp_vSlope_nhdsGT {ψ ρ : ℝ} {k : ℕ} (hk : 0 < k) (hρ0 : 0 < ρ) (hψ : 1 < ψ) :
    Tendsto (fun lam ↦ ((varFixedPointU ψ k ρ)⁻¹ - cmpS ψ k ρ lam) / lam) (𝓝[>] 0)
      (𝓝 ((k : ℝ) * (1 + varFixedPointU ψ k ρ) ^ 2 /
        (varFixedPointU ψ k ρ ^ 2 * ψ * varFixedPointV ψ k ρ))) := by
  have hψ_pos := zero_lt_one.trans hψ
  have hH := isCompactNonnegProbMeasure_bagWeightMeasure hk hρ0.le
  set v := cmpS ψ k ρ; set v' := cmpD ψ k ρ
  set D := (k : ℝ) * (1 + varFixedPointU ψ k ρ) ^ 2 /
    (varFixedPointU ψ k ρ ^ 2 * ψ * varFixedPointV ψ k ρ)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (mp_vDeriv_nhdsGT hk hρ0 hψ) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun lam hlam_pos hlam_dist ↦ ?_⟩
  have hlam_lt : lam < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hlam_pos : 0 < lam)] at hlam_dist
  have hbound_a : ∀ a ∈ Ioo 0 lam, |(v a - v lam) / (lam - a) - D| ≤ ε / 2 :=
    fun a ⟨ha0, hal⟩ ↦ by
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v (-v') hal
        (fun x hx ↦ (hasDerivAt_realCompanionMPStieltjes hψ_pos hH
          (ha0.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hasDerivAt_realCompanionMPStieltjes hψ_pos hH (ha0.trans hx.1))
      have hξ_pos : 0 < ξ := ha0.trans hξ.1
      rw [show (v a - v lam) / (lam - a) = v' ξ by
          rw [← neg_neg (v' ξ), show -(v' ξ) = (-v') ξ from rfl, hslope]; ring, ← Real.dist_eq]
      exact (hδ_spec hξ_pos (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos]; exact hξ.2.trans hlam_lt)).le
  have hden_tend : Tendsto (fun a : ℝ ↦ lam - a) (𝓝[>] 0) (𝓝 lam) := by
    simpa using (tendsto_const_nhds (x := lam)).sub
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hle_lim : |((varFixedPointU ψ k ρ)⁻¹ - v lam) / lam - D| ≤ ε / 2 :=
    le_of_tendsto ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _ |>.comp
      (((mp_v_nhdsGT hk hρ0 hψ).sub (tendsto_const_nhds (x := v lam))).div hden_tend
        (by simpa using hlam_pos.ne')))
      (by filter_upwards [Ioo_mem_nhdsGT hlam_pos] with a ha; exact hbound_a a ha)
  rw [Real.dist_eq]; linarith

end BagWeightSpectralLaw

/-! ### 3. Zero-regularization resolvent trace limits and quadratic concentration -/

section QuadraticFormConcentration

open scoped Matrix.Norms.Frobenius

/-- Real quadratic-form concentration in probability: if `M r` is a.e.-measurable, independent of
the standard Gaussian row vector `g r ∼ 𝓝(0, I_{q r})`, and satisfies `tr((M r)ᵀ (M r)) ≤ C r → 0`
almost surely, then `g r ⬝ᵥ (M r *ᵥ g r) - tr(M r) → 0` in probability. -/
theorem tendstoInMeasure_dotProduct_mulVec_sub_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ → ℕ}
    {g : ∀ r, Ω → Fin (q r) → ℝ} {M : ∀ r, Ω → Matrix (Fin (q r)) (Fin (q r)) ℝ}
    {C : ℕ → ℝ} (hC_nn : ∀ r, 0 ≤ C r) (hC_tend : Tendsto C atTop (𝓝 0))
    (hG : ∀ r, HasLaw (fun ω ↦ Matrix.of fun (_ : Fin 1) j ↦ g r ω j)
      (TauCeti.Probability.stdGaussianMatrix 1 (q r)) P)
    (hM_meas : ∀ r, AEMeasurable (M r) P) (hIndep : ∀ r, IndepFun (M r) (g r) P)
    (hFrob : ∀ r, ∀ᵐ ω ∂P, ((M r ω)ᵀ * M r ω).trace ≤ C r) :
    TendstoInMeasure P (fun r ω ↦ g r ω ⬝ᵥ (M r ω *ᵥ g r ω) - (M r ω).trace) atTop
      (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have hL2 : ∀ r, Integrable (fun ω ↦ (g r ω ⬝ᵥ (M r ω *ᵥ g r ω) - (M r ω).trace) ^ 2) P ∧
      ∫ ω, (g r ω ⬝ᵥ (M r ω *ᵥ g r ω) - (M r ω).trace) ^ 2 ∂P ≤ 6 * C r := by
    intro r; have hZ4 := stdGauss_m4 (hG r)
    let X : Fin (q r) → Ω → ℂ := fun j ω ↦ (g r ω j : ℂ)
    let toC : Matrix (Fin (q r)) (Fin (q r)) ℝ → Matrix (Fin (q r)) (Fin (q r)) ℂ :=
      fun B ↦ Matrix.of fun i j ↦ (B i j : ℂ)
    have htoC : Measurable toC := Measurable.of_eval_matrix _ fun _ _ ↦
      Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply
    have hmem : ∀ j, MemLp (X j) 4 P := fun j ↦
      (((measurePreserving_eval (μ := fun _ : Fin 1 × Fin (q r) ↦ gaussianReal 0 1)
          ((0 : Fin 1), j)).comp (measurePreserving_entry_stdGaussianMatrix 1
          (q r))).fun_comp_hasLaw (hG r) |>.identDistrib
        ⟨aemeasurable_id, Measure.map_id⟩ |>.comp Complex.continuous_ofReal.measurable
        |>.memLp_iff.mpr ((memLp_id_gaussianReal 4).mono
          Complex.continuous_ofReal.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by simp [Complex.norm_real])))
    have hm4 : ∀ j, ∫ ω, ‖X j ω‖ ^ 4 ∂P ≤ 3 := fun j ↦ (integral_congr_ae (ae_of_all P fun _ ↦ by
      simp [X, Complex.norm_real, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)])).trans_le
      (hZ4.integral_pow_four_entry_le 0 j)
    have hMℂ_frob : ∀ᵐ ω ∂P, ‖(toC ∘ M r) ω‖ ^ 2 ≤ C r := (hFrob r).mono fun ω hω ↦ by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      simpa only [Function.comp_apply, toC, Matrix.of_apply, Complex.normSq_ofReal, ← sq,
        trace_transpose_mul_self_eq_sum_sq] using hω
    have heq_sq : (fun ω ↦ ‖star (fun i ↦ X i ω) ⬝ᵥ ((toC ∘ M r) ω *ᵥ fun i ↦ X i ω) -
          ((1 : ℝ) : ℂ) * ((toC ∘ M r) ω).trace‖ ^ 2) =
        fun ω ↦ (g r ω ⬝ᵥ (M r ω *ᵥ g r ω) - (M r ω).trace) ^ 2 := funext fun ω ↦ by
      rw [show star (fun i ↦ X i ω) ⬝ᵥ ((toC ∘ M r) ω *ᵥ fun i ↦ X i ω) -
          ((1 : ℝ) : ℂ) * ((toC ∘ M r) ω).trace =
          ((g r ω ⬝ᵥ (M r ω *ᵥ g r ω) - (M r ω).trace : ℝ) : ℂ) by
        simp only [X, Function.comp_apply, toC, dotProduct, Matrix.mulVec, Matrix.trace,
          Matrix.diag, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Matrix.of_apply,
          Complex.ofReal_one, one_mul, Complex.ofReal_sub, Complex.ofReal_sum,
          Complex.ofReal_mul], Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hMℂX : IndepFun (toC ∘ M r) (fun ω i ↦ X i ω) P := (hIndep r).comp htoC
      (measurable_pi_iff.mpr fun j ↦
        Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))
    have hindep : iIndepFun X P :=
      (hZ4.iIndepFun.precomp (g := fun j : Fin (q r) ↦ ((0 : Fin 1), j))
        fun _ _ h ↦ (Prod.ext_iff.mp h).2).comp
          (fun _ x ↦ (x : ℂ)) fun _ ↦ Complex.continuous_ofReal.measurable
    have hmean : ∀ j, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
      simpa [X, integral_complex_ofReal] using congrArg Complex.ofReal (hZ4.integral_entry 0 j)
    have hvar : ∀ j, ∫ ω, ‖X j ω‖ ^ 2 ∂P = 1 := fun j ↦ by
      simpa [X, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hZ4.integral_sq_entry 0 j
    have hint := integrable_norm_star_dotProduct_mulVec_sub_trace_sq_of_indepFun
      (htoC.comp_aemeasurable (hM_meas r)) hMℂX hindep hmem hmean hvar hm4
      (by norm_num) (hC_nn r) hMℂ_frob
    have hbd := integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun
      (htoC.comp_aemeasurable (hM_meas r)) hMℂX hindep hmem hmean hvar hm4
      (by norm_num) (hC_nn r) hMℂ_frob
    rw [heq_sq] at hint hbd; exact ⟨hint, by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hC_tend.const_mul 6).const_mul (ε ^ 2)⁻¹)
    (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
  obtain ⟨hint, hbd⟩ := hL2 r
  rw [show {ω | ε ≤ ‖g r ω ⬝ᵥ (M r ω *ᵥ g r ω) - (M r ω).trace - 0‖} =
      {ω | ε ^ 2 ≤ (g r ω ⬝ᵥ (M r ω *ᵥ g r ω) - (M r ω).trace) ^ 2} by
    ext ω; simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
    rw [← sq_le_sq₀ hε.le (abs_nonneg _), sq_abs]]
  have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hint (ε ^ 2)
  exact ((le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr (by simpa [mul_comm] using hmul)).trans
    (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (sq_nonneg ε)))

end QuadraticFormConcentration


section MatrixAndShermanMorrisonTools

/-- Measurability of a matrix-valued map from entrywise measurability. -/
theorem measurable_matrix_of_eval {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m n : ℕ} {f : Ω → Matrix (Fin m) (Fin n) α} (hf : ∀ i j, Measurable fun ω ↦ f ω i j) :
    Measurable f :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hf i j

/-- Measurability of random matrix-vector multiplication. -/
theorem measurable_matrix_mulVec {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} {v : Ω → Fin q → ℝ}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun ω ↦ A ω *ᵥ v ω) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul ((measurable_pi_apply j).comp hv)

/-- Independence of composed functions of a random variable whose law exhibits independence. -/
theorem indepFun_comp_law {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {Z : Ω → α}
    (hZ : Measurable Z) (hZm : Measure.map Z P = μ) {f : α → β} {g : α → γ}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g μ) :
    IndepFun (f ∘ Z) (g ∘ Z) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hZ).aemeasurable
    (hg.comp hZ).aemeasurable, show (fun ω ↦ ((f ∘ Z) ω, (g ∘ Z) ω)) = (fun a ↦ (f a, g a)) ∘ Z
      from rfl, ← Measure.map_map (hf.prodMk hg) hZ, ← Measure.map_map hf hZ,
    ← Measure.map_map hg hZ, hZm,
    ← indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  exact h

private lemma transpose_mul_diagonal_mul_apply {n d : ℕ} (w : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin d) ℝ) (j l : Fin d) :
    (Mᵀ * Matrix.diagonal w * M) j l = ∑ i : Fin n, M i j * w i * M i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [mul_assoc]

/-- Orthogonal congruence identity `Mᵀ E M = (Qᵀ M)ᵀ (Qᵀ E Q) (Qᵀ M)` when `Q Qᵀ = 1`. -/
theorem conj_transpose_mul_eq {n d : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQQt : Q * Qᵀ = 1)
    (E : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin d) ℝ) :
    Mᵀ * E * M = (Qᵀ * M)ᵀ * (Qᵀ * E * Q) * (Qᵀ * M) := by
  calc Mᵀ * E * M = Mᵀ * ((Q * Qᵀ) * E * (Q * Qᵀ)) * M := by
        rw [hQQt, Matrix.one_mul, Matrix.mul_one]
    _ = (Qᵀ * M)ᵀ * (Qᵀ * E * Q) * (Qᵀ * M) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Action of `Mᵀ` on a scaled basis vector `Pi.single i c`. -/
theorem transpose_mulVec_single {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (c : ℝ) : Mᵀ *ᵥ Pi.single i c = c • M i := by
  ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

/-- Action of a symmetric rank-one matrix `g ⊗ g` on a vector `x`. -/
theorem mulVec_vecMulVec {d : ℕ} (g x : Fin d → ℝ) :
    Matrix.vecMulVec g g *ᵥ x = (g ⬝ᵥ x) • g := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sherman--Morrison rank-one update formulas for `A = H + g ⊗ g` with `H ≻ 0`. -/
theorem sherman_morrison_rankOne {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (g : Fin d → ℝ) :
    let A := H + Matrix.vecMulVec g g; let s := g ⬝ᵥ (H⁻¹ *ᵥ g)
    0 ≤ s ∧ A.PosDef ∧ g ⬝ᵥ (A⁻¹ *ᵥ g) = s / (1 + s) ∧
      ‖WithLp.toLp 2 (A⁻¹ *ᵥ g)‖ ^ 2 = (1 + s)⁻¹ ^ 2 * (g ⬝ᵥ ((H⁻¹ * H⁻¹) *ᵥ g)) := by
  intro A s; set v := H⁻¹ *ᵥ g
  have hs_nn : 0 ≤ s := by simpa [star_trivial] using hH.inv.posSemidef.dotProduct_mulVec_nonneg g
  have hA_pd : A.PosDef := hH.add_posSemidef <| Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm],
      fun x ↦ by
        simp only [star_trivial, mulVec_vecMulVec, dotProduct_smul, smul_eq_mul]
        simpa [dotProduct_comm] using mul_self_nonneg (g ⬝ᵥ x)⟩
  have h1s : 0 < 1 + s := by linarith
  have hAv : A *ᵥ v = (1 + s) • g := by
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit), Matrix.one_mulVec,
      mulVec_vecMulVec, show g ⬝ᵥ v = s from rfl, add_smul, one_smul]
  have hAinv_g : A⁻¹ *ᵥ g = (1 + s)⁻¹ • v := by
    rw [← show A *ᵥ ((1 + s)⁻¹ • v) = g by
        rw [Matrix.mulVec_smul, hAv, smul_smul, inv_mul_cancel₀ h1s.ne', one_smul],
      Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA_pd.isUnit),
      Matrix.one_mulVec]
  have hvv : v ⬝ᵥ v = g ⬝ᵥ ((H⁻¹ * H⁻¹) *ᵥ g) := by
    have hsymm : (H⁻¹)ᵀ = H⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.inv.isHermitian.eq
    calc v ⬝ᵥ v = ((H⁻¹)ᵀ *ᵥ v) ⬝ᵥ g := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = g ⬝ᵥ ((H⁻¹ * H⁻¹) *ᵥ g) := by rw [hsymm, dotProduct_comm, ← Matrix.mulVec_mulVec]
  refine ⟨hs_nn, hA_pd,
    by rw [hAinv_g, dotProduct_smul, smul_eq_mul, show g ⬝ᵥ v = s from rfl, div_eq_inv_mul], ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, show ∑ i, ‖(A⁻¹ *ᵥ g) i‖ ^ 2 = (A⁻¹ *ᵥ g) ⬝ᵥ (A⁻¹ *ᵥ g) by
      simp [dotProduct, Real.norm_eq_abs, sq],
    hAinv_g, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hvv]; ring

/-- Quadratic leverage bound `0 ≤ gᵀ (H + g ⊗ g)⁻¹ g ≤ 1` when `H ≽ 0`. -/
theorem dotProduct_inv_posDef_le_one_of_add_rankOne {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) (g : Fin d → ℝ)
    (hA : (H + Matrix.vecMulVec g g).PosDef) :
    0 ≤ g ⬝ᵥ ((H + Matrix.vecMulVec g g)⁻¹ *ᵥ g) ∧
      g ⬝ᵥ ((H + Matrix.vecMulVec g g)⁻¹ *ᵥ g) ≤ 1 := by
  set A := H + Matrix.vecMulVec g g; set w := A⁻¹ *ᵥ g; set α := g ⬝ᵥ w
  have hAw : A *ᵥ w = g := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hexp : w ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (H *ᵥ w) + α ^ 2 := by
    rw [show A = H + Matrix.vecMulVec g g from rfl, Matrix.add_mulVec, dotProduct_add,
      mulVec_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm w g, sq]
  have hHw : 0 ≤ w ⬝ᵥ (H *ᵥ w) := by simpa [star_trivial] using hH.dotProduct_mulVec_nonneg w
  have hsq : α ^ 2 ≤ α := by linarith [show w ⬝ᵥ (A *ᵥ w) = α by rw [hAw, dotProduct_comm]]
  exact ⟨(sq_nonneg α).trans hsq, by nlinarith⟩


end MatrixAndShermanMorrisonTools

section ResolventTraceLimitsSection

open scoped MatrixOrder

/-- Bag-to-sample ratio `m r / n r` is identically `k⁻¹` for `k`-uniform bag partitions. -/
theorem rat_bags_div_samples {n m : ℕ → ℕ} {k : ℕ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} (hk : 0 < k) (hm : ∀ r, 0 < m r)
    (hB : ∀ r, IsBagPartition (B r) k) :
    Tendsto (fun r ↦ (m r : ℝ) / (n r : ℝ)) atTop (𝓝 (k : ℝ)⁻¹) :=
  tendsto_const_nhds.congr fun r ↦ by
    rw [(hB r).sample_eq_mul, Nat.cast_mul]
    field_simp [(Nat.cast_pos.mpr (hm r)).ne', (Nat.cast_pos.mpr hk).ne']

private lemma diagWeight_reg_trace_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d c₁ : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hψ : 1 < ψ)
    (hn_pos : ∀ r, 0 < n r) (hd_pos : ∀ r, 0 < d r) (hc₁_le : ∀ r, c₁ r ≤ n r)
    (hd_top : Tendsto d atTop atTop)
    (hrat_nd : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hrat_cn : Tendsto (fun r ↦ (c₁ r : ℝ) / (n r : ℝ)) atTop (𝓝 (k : ℝ)⁻¹))
    (hsum : Summable (fun r : ℕ ↦ ((d r : ℝ) ^ 2)⁻¹))
    {Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hZ : ∀ r, HasLaw (Z r) (stdGaussianMatrix (n r) (d r)) P) {lam : ℝ} (hlam : 0 < lam) :
    TendstoInMeasure P (fun r ω ↦ (d r : ℝ)⁻¹ *
        (((d r : ℝ)⁻¹ • ((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω) + lam • 1)⁻¹).trace)
      atTop (fun _ ↦ realCompanionMPStieltjes ψ (bagWeightMeasure k ρ) lam) := by
  have hψ_pos := zero_lt_one.trans hψ
  have hH := isCompactNonnegProbMeasure_bagWeightMeasure hk hρ0.le
  have hn_ne : ∀ r, Nonempty (Fin (n r)) := fun r ↦ ⟨⟨0, hn_pos r⟩⟩
  let W : ∀ r, Matrix (Fin (n r)) (Fin (n r)) ℝ := fun r ↦ blockWeightDiag (c₁ r) (n r) ρ
  have hMP : IsMarchenkoPasturSchedule n d ψ :=
    (isMarchenkoPasturSchedule_iff n d ψ).mpr ⟨hn_pos, hd_pos, hd_top, hψ_pos, hrat_nd⟩
  have hpop : IsAnisotropicPopulation W (bagWeightMeasure k ρ) := by
    simpa [W, blockWeightDiag_def] using pop_twoPoint hk hρ0.le hc₁_le hrat_cn
  have hWpsd : ∀ r, (W r).PosSemidef :=
    ((isAnisotropicPopulation_iff W (bagWeightMeasure k ρ)).mp hpop).2.2.1
  have hae_mp := anisotropic_sampleCovariance_tendsto_ae_stieltjesTransform_real hMP hsum
    (by norm_num) hpop fun r ↦ stdGauss_m4 (hZ r)
  refine tendstoInMeasure_of_probMeasure_ae (fun r ↦ ((measurable_const.mul
      (Continuous.matrix_trace continuous_id).measurable).comp
      TauCeti.measurable_matrix_inv).comp_aemeasurable (((continuous_const_smul (d r : ℝ)⁻¹).add
        continuous_const).measurable.comp_aemeasurable ((((Continuous.matrix_transpose
          continuous_id).matrix_mul continuous_const).matrix_mul
          continuous_id).measurable.comp_aemeasurable (hZ r).aemeasurable)) |>.aestronglyMeasurable)
    ?_
  filter_upwards [hae_mp] with ω hω
  have hlim_full := (hrat_nd.mul (hω lam hlam)).sub
    ((hrat_nd.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const lam)
  rw [show ψ * realGeneralizedMPStieltjes ψ (bagWeightMeasure k ρ) lam - (ψ - 1) / lam =
      realCompanionMPStieltjes ψ (bagWeightMeasure k ρ) lam by
    rw [realGeneralizedMPStieltjes_eq hψ_pos hH hlam]; field_simp [hψ_pos.ne', hlam.ne']; ring]
    at hlim_full
  refine hlim_full.congr fun r ↦ ?_
  have hd_pos' : (0 : ℝ) < d r := Nat.cast_pos.mpr (hd_pos r)
  have hn_pos' : (0 : ℝ) < n r := Nat.cast_pos.mpr (hn_pos r)
  let M : Matrix (Fin (n r)) (Fin (d r)) ℝ := (Real.sqrt (d r : ℝ))⁻¹ • (CFC.sqrt (W r) * Z r ω)
  have hMMt : M * Mᵀ = Matrix.anisotropicSampleCovariance (W r) (Z r ω) := by
    rw [Matrix.anisotropicSampleCovariance_eq_sampleCovariance_mul, Matrix.sampleCovariance_def,
      Fintype.card_fin, one_div, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [M, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hd_pos'.le]
  have hMtM : Mᵀ * M = (d r : ℝ)⁻¹ • ((Z r ω)ᵀ * W r * Z r ω) := by
    have hsqt : (CFC.sqrt (W r))ᵀ = CFC.sqrt (W r) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W r))).isHermitian.eq
    simp only [M, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hd_pos'.le, Matrix.transpose_mul, hsqt, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc (CFC.sqrt (W r)),
      CFC.sqrt_mul_sqrt_self (W r) (hWpsd r).nonneg]
  have hwood := woodbury_tr M hlam; rw [hMMt, hMtM] at hwood; rw [hwood]
  field_simp [hd_pos'.ne', hn_pos'.ne', hlam.ne']; ring

private lemma diagWeight_floor_props {n d c₁ : ℕ} {ρ c₀ : ℝ}
    (hd : 0 < d) (hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1) (hc₀ : 0 < c₀) (Z : Matrix (Fin n) (Fin d) ℝ)
    (hfl : ∀ v : Fin d → ℝ, c₀ * (d : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Zᵀ * Z) *ᵥ v)) :
    let H := Zᵀ * blockWeightDiag c₁ n ρ * Z; let B := (d : ℝ)⁻¹ • H
    B.IsHermitian ∧ (∀ v : Fin d → ℝ, (ρ * c₀) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) ∧
      (H⁻¹).trace = (d : ℝ)⁻¹ * (B⁻¹).trace ∧
      (d : ℝ) * ((H⁻¹ * H⁻¹).trace) = (d : ℝ)⁻¹ * (B⁻¹ * B⁻¹).trace ∧
      H.PosDef ∧ ∀ m : ℕ, ((H⁻¹) ^ m).trace ≤ (d : ℝ) * ((d : ℝ) * (ρ * c₀))⁻¹ ^ m := by
  intro H B; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hμ : 0 < ρ * c₀ := by positivity
  have hH_herm : H.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; change Hᵀ = H
    simp [H, Matrix.transpose_mul, blockWeightDiag_def, Matrix.mul_assoc]
  have hH_fl : ∀ v : Fin d → ℝ, (ρ * (c₀ * (d : ℝ))) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := fun v ↦ by
    rw [show H *ᵥ v = Zᵀ *ᵥ (blockWeightDiag c₁ n ρ *ᵥ (Z *ᵥ v)) by
        simp [H, Matrix.mul_assoc, Matrix.mulVec_mulVec],
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 : (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) := by
      symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hW : ρ * ((Z *ᵥ v) ⬝ᵥ (Z *ᵥ v)) ≤
        (Z *ᵥ v) ⬝ᵥ (blockWeightDiag c₁ n ρ *ᵥ (Z *ᵥ v)) := by
      simp only [dotProduct, blockWeightDiag_def, Matrix.mulVec_diagonal, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> nlinarith [mul_self_nonneg ((Z *ᵥ v) i)]
    exact ((mul_assoc ρ (c₀ * d) _ ▸ mul_le_mul_of_nonneg_left (hfl v) hρ0.le)).trans (h2 ▸ hW)
  have hB_herm : B.IsHermitian := by simpa [B] using hH_herm.smul (IsSelfAdjoint.all ((d : ℝ)⁻¹))
  have hB_fl : ∀ v : Fin d → ℝ, (ρ * c₀) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := fun v ↦ by
    rw [show v ⬝ᵥ (B *ᵥ v) = (d : ℝ)⁻¹ * (v ⬝ᵥ (H *ᵥ v)) by
      simp [B, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]]
    exact (by field_simp [hd_pos.ne'] : (ρ * c₀) * (v ⬝ᵥ v) = (d : ℝ)⁻¹ *
      ((ρ * (c₀ * (d : ℝ))) * (v ⬝ᵥ v))).trans_le
      (mul_le_mul_of_nonneg_left (hH_fl v) (inv_nonneg.mpr hd_pos.le))
  have hH_pd : H.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH_herm, fun x hx ↦ by
    simp only [star_trivial]; exact lt_of_lt_of_le (mul_pos (by positivity) (lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h ↦
        hx (dotProduct_self_eq_zero.mp h.symm))) (hH_fl x)⟩
  have hBinv : B⁻¹ = (d : ℝ) • H⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [show B = (d : ℝ)⁻¹ • H from rfl, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hd_pos.ne', one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH_pd.isUnit)]
  refine ⟨hB_herm, hB_fl, ?_, ?_, hH_pd, fun m ↦ ?_⟩
  · rw [hBinv, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
  · rw [hBinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    field_simp [hd_pos.ne']
  · have hBpow : ((B⁻¹) ^ m).trace ≤ (d : ℝ) * (ρ * c₀)⁻¹ ^ m := by
      rw [tr_inv_pow hB_herm hμ hB_fl m]
      exact (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ pow_le_pow_left₀
        (inv_nonneg.mpr (hμ.le.trans (ev_ge_floor hB_herm hB_fl i)))
        (inv_anti₀ hμ (ev_ge_floor hB_herm hB_fl i)) m).trans_eq (by simp)
    rw [show H⁻¹ = (d : ℝ)⁻¹ • B⁻¹ by rw [hBinv, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul],
      smul_pow, Matrix.trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hBpow (by positivity)).trans_eq
      (by rw [mul_inv, mul_pow]; ring)

private lemma tendstoInMeasure_trace_inv_diagWeight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n c₁ : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop)
    (hn_pos : ∀ r, 0 < n r) (hc₁_le : ∀ r, c₁ r ≤ n r)
    (hrat_nd : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hrat_cn : Tendsto (fun r ↦ (c₁ r : ℝ) / (n r : ℝ)) atTop (𝓝 (k : ℝ)⁻¹))
    {Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hZ : ∀ r, HasLaw (Z r) (stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹).trace)
      atTop (fun _ ↦ (varFixedPointU ψ k ρ)⁻¹) ∧
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ) *
        (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹ *
          ((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹).trace)
      atTop (fun _ ↦ (k : ℝ) * (1 + varFixedPointU ψ k ρ) ^ 2 /
        (varFixedPointU ψ k ρ ^ 2 * ψ * varFixedPointV ψ k ρ)) := by
  set u := varFixedPointU ψ k ρ
  set D := (k : ℝ) * (1 + u) ^ 2 / (u ^ 2 * ψ * varFixedPointV ψ k ρ)
  suffices hfast : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ r, r + 1 ≤ d (φ r)) →
      TendstoInMeasure P
        (fun r ω ↦ (((Z (φ r) ω)ᵀ * blockWeightDiag (c₁ (φ r)) (n (φ r)) ρ * Z (φ r) ω)⁻¹).trace)
        atTop (fun _ ↦ u⁻¹) ∧
      TendstoInMeasure P
        (fun r ω ↦ (d (φ r) : ℝ) *
          (((Z (φ r) ω)ᵀ * blockWeightDiag (c₁ (φ r)) (n (φ r)) ρ * Z (φ r) ω)⁻¹ *
            ((Z (φ r) ω)ᵀ * blockWeightDiag (c₁ (φ r)) (n (φ r)) ρ * Z (φ r) ω)⁻¹).trace)
        atTop (fun _ ↦ D) from
    ⟨tendstoInMeasure_const_of_fast_subseq hd_top fun φ hφ hdfast ↦ (hfast φ hφ hdfast).1,
     tendstoInMeasure_const_of_fast_subseq hd_top fun φ hφ hdfast ↦ (hfast φ hφ hdfast).2⟩
  intro φ hφ hdfast
  have hsum : Summable (fun r : ℕ ↦ ((d (φ r) : ℝ) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
      (fun r ↦ inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hdfast r)) 2))
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two))
  let A : ∀ r, Ω → Matrix (Fin (d (φ r))) (Fin (d (φ r))) ℝ :=
    fun r ω ↦ (Z (φ r) ω)ᵀ * blockWeightDiag (c₁ (φ r)) (n (φ r)) ρ * Z (φ r) ω
  let Rlam : ℝ → ∀ r, Ω → ℝ := fun lam r ω ↦
    (d (φ r) : ℝ)⁻¹ * (((d (φ r) : ℝ)⁻¹ • A r ω + lam • 1)⁻¹).trace
  have hreg' : ∀ lam, 0 < lam → TendstoInMeasure P (Rlam lam) atTop
      (fun _ ↦ realCompanionMPStieltjes ψ (bagWeightMeasure k ρ) lam) := fun lam hlam ↦
    diagWeight_reg_trace_conv hk hρ0 hψ (fun r ↦ hn_pos (φ r)) (fun r ↦ hd_pos (φ r))
      (fun r ↦ hc₁_le (φ r)) (hd_top.comp hφ.tendsto_atTop) (hrat_nd.comp hφ.tendsto_atTop)
      (hrat_cn.comp hφ.tendsto_atTop) hsum (fun r ↦ hZ (φ r)) hlam
  obtain ⟨c₀, G, hc₀, _, hGc, _, hG_on, _⟩ := exists_wishart_quadratic_floor
    (fun r ↦ hd_pos (φ r)) (hd_top.comp hφ.tendsto_atTop) hψ (hrat_nd.comp hφ.tendsto_atTop)
    (fun r ↦ hZ (φ r))
  set μ := ρ * c₀; have hμ : 0 < μ := mul_pos hρ0 hc₀
  have hlim1 : TendstoInMeasure P (fun r ω ↦ ((A r ω)⁻¹).trace) atTop (fun _ ↦ u⁻¹) := by
    refine tendstoInMeasure_of_le_goodEvent fun δ hδ ↦ ?_
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (mp_v_nhdsGT hk hρ0 hψ) (δ / 2) (half_pos hδ)
    set lam := min (δ₁ / 2) (μ ^ 2 * δ / 2); have hlam : 0 < lam := by positivity
    set vlam := realCompanionMPStieltjes ψ (bagWeightMeasure k ρ) lam
    have hv_close : |vlam - u⁻¹| ≤ δ / 2 := (hδ₁_spec hlam (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))).le
    have hlam_mu : lam / μ ^ 2 ≤ δ / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hμ)]; nlinarith [min_le_right (δ₁ / 2) (μ ^ 2 * δ / 2)]
    refine ⟨G, fun r ω ↦ Rlam lam r ω - vlam, hGc, by
      have h0 := tendstoInMeasure_sub (hreg' lam hlam) (tendstoInMeasure_const_fn vlam)
      rwa [sub_self] at h0,
      Eventually.of_forall fun r ω hω ↦ ?_⟩
    obtain ⟨hB_herm, hB_fl, htr_eq, -⟩ := diagWeight_floor_props
      (c₁ := c₁ (φ r)) (hd_pos (φ r)) hρ0 hρ1 hc₀ (Z (φ r) ω) (hG_on r ω hω).2
    have hstep : |((A r ω)⁻¹).trace - Rlam lam r ω| ≤ lam / μ ^ 2 := by
      simpa [Rlam, ← htr_eq] using (tr_inv_bounds hB_herm hμ hB_fl hlam).1
    linarith [abs_sub_le ((A r ω)⁻¹).trace (Rlam lam r ω) u⁻¹, abs_sub_le (Rlam lam r ω) vlam u⁻¹]
  refine ⟨hlim1, tendstoInMeasure_of_le_goodEvent fun δ hδ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (mp_vSlope_nhdsGT hk hρ0 hψ) (δ / 2) (half_pos hδ)
  set lam := min (δ₁ / 2) (μ ^ 3 * δ / 2); have hlam : 0 < lam := by positivity
  set vlam := realCompanionMPStieltjes ψ (bagWeightMeasure k ρ) lam
  have hslope_close : |(u⁻¹ - vlam) / lam - D| ≤ δ / 2 := (hδ₁_spec hlam (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))).le
  have hlam_mu : lam / μ ^ 3 ≤ δ / 2 := by
    rw [div_le_iff₀ (pow_pos hμ 3)]; nlinarith [min_le_right (δ₁ / 2) (μ ^ 3 * δ / 2)]
  let e : ℕ → Ω → ℝ := fun r ω ↦ lam⁻¹ * (((A r ω)⁻¹).trace - u⁻¹) + lam⁻¹ * (vlam - Rlam lam r ω)
  have he_conv : TendstoInMeasure P e atTop (fun _ ↦ (0 : ℝ)) := by
    have h1 := tendstoInMeasure_const_mul lam⁻¹
      (tendstoInMeasure_sub hlim1 (tendstoInMeasure_const_fn u⁻¹))
    have h2 := tendstoInMeasure_const_mul lam⁻¹
      (tendstoInMeasure_sub (tendstoInMeasure_const_fn vlam) (hreg' lam hlam))
    rw [sub_self, mul_zero] at h1 h2; have h0 := tendstoInMeasure_add h1 h2; rwa [add_zero] at h0
  refine ⟨G, e, hGc, he_conv, Eventually.of_forall fun r ω hω ↦ ?_⟩
  obtain ⟨hB_herm, hB_fl, htr1_eq, htr2_eq, -⟩ := diagWeight_floor_props
    (c₁ := c₁ (φ r)) (hd_pos (φ r)) hρ0 hρ1 hc₀ (Z (φ r) ω) (hG_on r ω hω).2
  have hstep := (tr_inv_bounds hB_herm hμ hB_fl hlam).2
  set q1 := (((A r ω)⁻¹).trace - Rlam lam r ω) / lam; set q2 := (u⁻¹ - vlam) / lam
  set tr2 := (d (φ r) : ℝ) * ((A r ω)⁻¹ * (A r ω)⁻¹).trace
  have hstep' : |q1 - tr2| ≤ lam / μ ^ 3 := by
    dsimp [q1, tr2, Rlam]; rwa [← htr1_eq, ← htr2_eq] at hstep
  have htri1 := abs_sub_le tr2 q1 D; have htri2 := abs_sub_le q1 q2 D
  rw [abs_sub_comm tr2 q1] at htri1
  rw [show q1 - q2 = e r ω by dsimp [q1, q2, e]; ring] at htri2; linarith

private lemma tendstoInMeasure_trace_inv_quadWeight_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k) (hX : ∀ r, HasLaw (X r) (stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹).trace)
      atTop (fun _ ↦ (varFixedPointU ψ k ρ)⁻¹) ∧
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ) *
        (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
          ((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹).trace)
      atTop (fun _ ↦ (k : ℝ) * (1 + varFixedPointU ψ k ρ) ^ 2 /
        (varFixedPointU ψ k ρ ^ 2 * ψ * varFixedPointV ψ k ρ)) := by
  choose Q hQ using fun r ↦ exists_orthogonal_bagBlockBasis (hB r) hk
  let Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ := fun r ω ↦ (Q r)ᵀ * X r ω
  have hrat_mn := rat_bags_div_samples hk
    (fun r ↦ Nat.pos_of_mul_pos_right ((hB r).sample_eq_mul ▸ hn_pos r)) hB
  have heq : ∀ r ω, (X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω =
      (Z r ω)ᵀ * blockWeightDiag (m r) (n r) ρ * Z r ω := fun r ω ↦ by
    rw [← (hQ r).2.2.2.1 ρ]; simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    congr 1; conv_lhs => rw [← Matrix.one_mul (interpWeightMatrix (B r) k ρ), ← (hQ r).2.1,
      ← Matrix.one_mul (X r ω), ← (hQ r).2.1]; simp only [Matrix.mul_assoc]
  simpa only [heq] using tendstoInMeasure_trace_inv_diagWeight hk hρ0 hρ1 hψ hd_pos hd_top hn_pos
    (fun r ↦ (hB r).bags_le_samples hk) hrat hrat_mn
    (fun r ↦ hasLaw_mul_orthogonal_stdGaussianMatrix (hX r) (hQ r).1)

/-- Convergence in probability of the normalized resolvent trace
$\mathrm{tr}((X_r^\top E_r X_r)^{-1}) \xrightarrow{P} u_*^{-1}$ when $0 < \rho \le 1$ and
$\psi > 1$. -/
theorem tendstoInMeasure_trace_inv_quadWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹).trace)
      atTop (fun _ ↦ (varFixedPointU ψ k ρ)⁻¹) :=
  (tendstoInMeasure_trace_inv_quadWeight_pair hk hρ0 hρ1 hψ hd_pos hd_top hn_pos hrat hB hX).1

/-- Convergence in probability of the normalized squared-resolvent trace
$d_r \mathrm{tr}((X_r^\top E_r X_r)^{-2}) \xrightarrow{P}
\frac{k (1 + u_*)^2}{u_*^2 \psi v_*}$ when $0 < \rho \le 1$ and $\psi > 1$. -/
theorem tendstoInMeasure_mul_trace_sq_inv_quadWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))} {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ) *
        (((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹ *
          ((X r ω)ᵀ * interpWeightMatrix (B r) k ρ * X r ω)⁻¹).trace)
      atTop (fun _ ↦ (k : ℝ) * (1 + varFixedPointU ψ k ρ) ^ 2 /
        (varFixedPointU ψ k ρ ^ 2 * ψ * varFixedPointV ψ k ρ)) :=
  (tendstoInMeasure_trace_inv_quadWeight_pair hk hρ0 hρ1 hψ hd_pos hd_top hn_pos hrat hB hX).2


private lemma diagWeight_row0_limits_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n c₁ : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop)
    (hn2 : ∀ r, 2 ≤ n r) (hc1 : ∀ r, 1 ≤ c₁ r) (hc₁_le : ∀ r, c₁ r ≤ n r)
    (hrat_nd : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hrat_cn : Tendsto (fun r ↦ (c₁ r : ℝ) / (n r : ℝ)) atTop (𝓝 (k : ℝ)⁻¹))
    {Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hZ : ∀ r, HasLaw (Z r) (stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P (fun r ω ↦ (n r : ℝ) * ‖WithLp.toLp 2
        (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹ *ᵥ
          Z r ω ⟨0, Nat.zero_lt_of_lt (hn2 r)⟩)‖ ^ 2)
      atTop (fun _ ↦ (k : ℝ) / varFixedPointV ψ k ρ) ∧
    TendstoInMeasure P (fun r ω ↦ Z r ω ⟨0, Nat.zero_lt_of_lt (hn2 r)⟩ ⬝ᵥ
        (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹ *ᵥ
          Z r ω ⟨0, Nat.zero_lt_of_lt (hn2 r)⟩))
      atTop (fun _ ↦ (1 + varFixedPointU ψ k ρ)⁻¹) := by
  classical
  have hψ_pos : 0 < ψ := zero_lt_one.trans hψ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : ∀ r, 0 < n r := fun r ↦ Nat.zero_lt_of_lt (hn2 r)
  let m' := fun r ↦ n r - 1; let b' := fun r ↦ c₁ r - 1
  have hm_pos : ∀ r, 0 < m' r := fun r ↦ Nat.sub_pos_of_lt (hn2 r)
  have h1m : ∀ r, 1 + m' r = n r := fun r ↦ Nat.add_sub_of_le (le_trans one_le_two (hn2 r))
  have h1b : ∀ r, 1 + b' r = c₁ r := fun r ↦ Nat.add_sub_of_le (hc1 r)
  have hn_top : Tendsto n atTop atTop := (tendsto_natCast_atTop_iff (R := ℝ)).mp <|
    (hrat_nd.pos_mul_atTop hψ_pos (tendsto_natCast_atTop_atTop.comp hd_top)).congr fun r ↦ by
      dsimp; field_simp [(Nat.cast_pos.mpr (hd_pos r)).ne']
  have hinv_d : Tendsto (fun r ↦ (d r : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd_top)
  have hrat_md : Tendsto (fun r ↦ (m' r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ) :=
    (by simpa using hrat_nd.sub hinv_d :
        Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ) - (d r : ℝ)⁻¹) atTop (𝓝 ψ)).congr fun r ↦ by
      dsimp only [m']; rw [Nat.cast_sub (le_trans one_le_two (hn2 r)), Nat.cast_one]
      field_simp [(Nat.cast_pos.mpr (hd_pos r)).ne']
  have hinv_n : Tendsto (fun r ↦ (n r : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top)
  have hrat_bm : Tendsto (fun r ↦ (b' r : ℝ) / (m' r : ℝ)) atTop (𝓝 (k : ℝ)⁻¹) := by
    have hq := (by simpa using hrat_cn.sub hinv_n :
        Tendsto (fun r ↦ (c₁ r : ℝ) / (n r : ℝ) - (n r : ℝ)⁻¹) atTop (𝓝 (k : ℝ)⁻¹)).div
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_n :
        Tendsto (fun r ↦ 1 - (n r : ℝ)⁻¹) atTop (𝓝 1)) one_ne_zero
    rw [div_one] at hq; refine hq.congr fun r ↦ ?_; dsimp only [b', m']
    have hn' : (n r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn_pos r)).ne'
    rw [Nat.cast_sub (hc1 r), Nat.cast_sub (le_trans one_le_two (hn2 r)), Nat.cast_one]
    simp only [Pi.div_apply]; field_simp [hn', (Nat.cast_pos.mpr (hm_pos r)).ne']
  let Zm := fun r ↦ (hZ r).aemeasurable.mk (Z r)
  have hZm_m := fun r ↦ (hZ r).aemeasurable.measurable_mk
  have hZm_ae := fun r ↦ (hZ r).aemeasurable.ae_eq_mk
  let P_cast : ∀ r, Matrix (Fin (n r)) (Fin (1 + m' r)) ℝ :=
    fun r ↦ Matrix.of fun i j ↦ if i = finCongr (h1m r) j then 1 else 0
  have hPtP : ∀ r, (P_cast r)ᵀ * P_cast r = 1 := fun r ↦ by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (finCongr (h1m r) j₂)
      (fun _ _ hi ↦ by
        simp only [P_cast, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases h : j₁ = j₂ <;> simp [P_cast, h, eq_comm]
  let Zc := fun r ω ↦ (P_cast r)ᵀ * Zm r ω
  have hZc_m : ∀ r, Measurable (Zc r) := fun r ↦
    ((continuous_const (y := (P_cast r)ᵀ)).matrix_mul continuous_id).measurable.comp (hZm_m r)
  have hZc_law := fun r ↦
    hasLaw_mul_orthogonal_stdGaussianMatrix ((hZ r).congr (hZm_ae r).symm) (hPtP r)
  have hZc_entry : ∀ r ω j l, Zc r ω j l = Zm r ω (finCongr (h1m r) j) l := fun r ω j l ↦ by
    simp only [Zc, Matrix.mul_apply, Matrix.transpose_apply, P_cast, Matrix.of_apply]
    rw [Finset.sum_eq_single (finCongr (h1m r) j) (fun _ _ hi ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  let top := fun r ω ↦ (Zc r ω).submatrix (Fin.castAdd (m' r)) id
  let bot := fun r ω ↦ (Zc r ω).submatrix (Fin.natAdd 1) id
  let g₀ : ∀ r, Ω → Fin (d r) → ℝ := fun r ω j ↦ top r ω 0 j
  have hbot_m : ∀ r, Measurable (bot r) := fun r ↦ measurable_matrix_of_eval fun i j ↦
    (Matrix.measurable_apply (i := Fin.natAdd 1 i) (j := j)).comp (hZc_m r)
  have hbot_law : ∀ r, HasLaw (bot r) (stdGaussianMatrix (m' r) (d r)) P := fun r ↦
    (measurePreserving_snd.comp (measurePreserving_splitRows_stdGaussianMatrix 1 (m' r)
      (d r))).fun_comp_hasLaw (hZc_law r)
  have hIndep_bt : ∀ r, IndepFun (bot r) (top r) P := fun r ↦
    indepFun_comp_law (hZc_m r) (hZc_law r).map_eq
      (measurable_matrix_of_eval fun i j ↦ Matrix.measurable_apply (i := Fin.natAdd 1 i) (j := j))
      (measurable_matrix_of_eval fun i j ↦
        Matrix.measurable_apply (i := Fin.castAdd (m' r) i) (j := j))
      (indepFun_splitRows_stdGaussianMatrix 1 (m' r) (d r)).symm
  have hg₀_law : ∀ r, HasLaw (fun ω ↦ Matrix.of fun (_ : Fin 1) j ↦ g₀ r ω j)
      (stdGaussianMatrix 1 (d r)) P := fun r ↦ by
    rw [show (fun ω ↦ Matrix.of fun (_ : Fin 1) j ↦ g₀ r ω j) = top r by
      ext ω i j; rw [Fin.eq_zero i]; rfl]
    exact (measurePreserving_fst.comp (measurePreserving_splitRows_stdGaussianMatrix 1 (m' r)
      (d r))).fun_comp_hasLaw (hZc_law r)
  obtain ⟨c₀, _, hc₀, _, hGtmp_c, _, _, hGtmp_ae⟩ :=
    exists_wishart_quadratic_floor hd_pos hd_top hψ hrat_md hbot_law
  let G : ℕ → Set Ω := fun r ↦ bot r ⁻¹' wishartFloorSet (m' r) (d r) c₀
  have hG_c : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) :=
    hGtmp_c.congr fun r ↦ measure_congr ((hGtmp_ae r).mono fun _ h ↦ not_congr h)
  let Hmat : ∀ r, Matrix (Fin (m' r)) (Fin (d r)) ℝ → Matrix (Fin (d r)) (Fin (d r)) ℝ :=
    fun r B ↦ Bᵀ * blockWeightDiag (b' r) (m' r) ρ * B
  let H : ∀ r, Ω → Matrix (Fin (d r)) (Fin (d r)) ℝ := fun r ω ↦ Hmat r (bot r ω)
  have hHmat_m : ∀ r, Measurable (Hmat r) := fun r ↦
    (((Continuous.matrix_transpose continuous_id).matrix_mul continuous_const).matrix_mul
      continuous_id).measurable
  set μ := ρ * c₀; have hμ_pos : 0 < μ := mul_pos hρ0 hc₀
  have hquad_conc : ∀ (sc : ℕ → ℝ) (q : ℕ), 0 < q → (∀ r, 0 ≤ sc r) →
      Tendsto (fun r ↦ sc r ^ 2 / ((d r : ℝ) ^ (2 * q - 1) * μ ^ (2 * q))) atTop (𝓝 0) →
      TendstoInMeasure P (fun r ω ↦ g₀ r ω ⬝ᵥ
          ((G r).indicator (fun ω ↦ sc r • ((H r ω)⁻¹ ^ q)) ω *ᵥ g₀ r ω) -
          ((G r).indicator (fun ω ↦ sc r • ((H r ω)⁻¹ ^ q)) ω).trace)
        atTop (fun _ ↦ (0 : ℝ)) := fun sc q hq hsc_nn hsc_tend ↦ by
    let φ : ∀ r, Matrix (Fin (m' r)) (Fin (d r)) ℝ → Matrix (Fin (d r)) (Fin (d r)) ℝ :=
      fun r ↦ (wishartFloorSet (m' r) (d r) c₀).indicator fun B ↦ sc r • ((Hmat r B)⁻¹ ^ q)
    let C : ℕ → ℝ := fun r ↦ sc r ^ 2 / ((d r : ℝ) ^ (2 * q - 1) * μ ^ (2 * q))
    have hFrob : ∀ r, ∀ᵐ ω ∂P, ((φ r (bot r ω))ᵀ * φ r (bot r ω)).trace ≤ C r := fun r ↦
      ae_of_all P fun ω ↦ by
        by_cases hmem : bot r ω ∈ wishartFloorSet (m' r) (d r) c₀
        · obtain ⟨-, -, -, -, hH_pd, hH_pow⟩ := diagWeight_floor_props (c₁ := b' r)
            (hd_pos r) hρ0 hρ1 hc₀ (bot r ω) (mem_wishartFloorSet_iff.mp hmem).2
          have hsymm : ((Hmat r (bot r ω))⁻¹)ᵀ = (Hmat r (bot r ω))⁻¹ := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH_pd.inv.isHermitian.eq
          dsimp only [φ]; rw [Set.indicator_of_mem hmem, Matrix.transpose_smul,
            Matrix.transpose_pow, hsymm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
            ← pow_add, ← two_mul, Matrix.trace_smul, smul_eq_mul]
          have hdr : (0 : ℝ) < d r := Nat.cast_pos.mpr (hd_pos r)
          refine (mul_le_mul_of_nonneg_left (hH_pow (2 * q)) (sq_nonneg _)).trans_eq ?_
          dsimp only [C, μ]; rw [inv_pow, mul_pow, show (d r : ℝ) ^ (2 * q) =
            (d r : ℝ) * (d r : ℝ) ^ (2 * q - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
          field_simp [hdr.ne', hρ0.ne', hc₀.ne']
        · dsimp only [φ, C]; rw [Set.indicator_of_notMem hmem, Matrix.transpose_zero,
            Matrix.mul_zero, Matrix.trace_zero]; positivity
    have hφ_m : ∀ r, Measurable (φ r) := fun r ↦ (((continuous_pow q).measurable.comp
      (TauCeti.measurable_matrix_inv.comp (hHmat_m r))).const_smul (sc r)).indicator
      (measurableSet_wishartFloorSet (m' r) (d r) c₀)
    refine (tendstoInMeasure_dotProduct_mulVec_sub_trace (fun r ↦ by positivity) hsc_tend hg₀_law
      (fun r ↦ ((hφ_m r).comp (hbot_m r)).aemeasurable)
      (fun r ↦ (hIndep_bt r).comp (hφ_m r)
        (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply))
      hFrob).congr_left fun r ↦ ae_of_all P fun ω ↦ by
        dsimp only [φ, H, Function.comp_apply]; by_cases hω : ω ∈ G r
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hω : bot r ω ∈ _)]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (hω : bot r ω ∉ _),
            Matrix.zero_mulVec, dotProduct_zero, Matrix.trace_zero, sub_zero]
  have hC_tend : ∀ m : ℕ, Tendsto (fun r ↦ ((d r : ℝ) * μ ^ m)⁻¹) atTop (𝓝 0) := fun m ↦ by
    have h := (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd_top)).mul_const (μ ^ m)⁻¹
    rw [zero_mul] at h; exact h.congr fun r ↦ by simp [mul_comm]
  have hq₁ := hquad_conc (fun _ ↦ 1) 1 Nat.one_pos (fun _ ↦ zero_le_one) (by simpa using hC_tend 2)
  simp only [pow_one, one_smul] at hq₁
  have hq₂ := hquad_conc (fun r ↦ (d r : ℝ)) 2 two_pos (fun r ↦ Nat.cast_nonneg _)
    ((hC_tend 4).congr fun r ↦ by
      norm_num; field_simp [(Nat.cast_pos.mpr (hd_pos r)).ne', hμ_pos.ne'])
  simp only [sq] at hq₂
  obtain ⟨htr₁, htr₂⟩ := tendstoInMeasure_trace_inv_diagWeight hk hρ0 hρ1 hψ hd_pos hd_top hm_pos
    (fun r ↦ Nat.sub_le_sub_right (hc₁_le r) 1) hrat_md hrat_bm hbot_law
  set u := varFixedPointU ψ k ρ; set v := varFixedPointV ψ k ρ
  set D := (k : ℝ) * (1 + u) ^ 2 / (u ^ 2 * ψ * v)
  have hu_pos := varFixedPointU_pos hk (Or.inl ⟨hρ0, hψ⟩)
  have hv_pos := varFixedPointV_pos hk (Or.inl ⟨hρ0, hψ⟩)
  have hs_lim : TendstoInMeasure P (fun r ω ↦ g₀ r ω ⬝ᵥ ((H r ω)⁻¹ *ᵥ g₀ r ω))
      atTop (fun _ ↦ u⁻¹) := by
    have hsum1 := tendstoInMeasure_add hq₁ htr₁; rw [zero_add] at hsum1
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hG_c hsum1 fun r ↦ ae_of_all P fun ω hω ↦ ?_
    dsimp only [H, Hmat]; rw [Set.indicator_of_mem hω]; ring
  have hd_lim : TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ) * (g₀ r ω ⬝ᵥ (((H r ω)⁻¹ * (H r ω)⁻¹) *ᵥ g₀ r ω)))
      atTop (fun _ ↦ D) := by
    have hsum2 := tendstoInMeasure_add hq₂ htr₂; rw [zero_add] at hsum2
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hG_c hsum2 fun r ↦ ae_of_all P fun ω hω ↦ ?_
    dsimp only [H, Hmat]; rw [Set.indicator_of_mem hω, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  have hgood_rel : ∀ r, ∀ᵐ ω ∂P, ω ∈ G r →
      (Zm r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Zm r ω =
        H r ω + Matrix.vecMulVec (g₀ r ω) (g₀ r ω) ∧
      Z r ω ⟨0, hn_pos r⟩ = g₀ r ω ∧ Z r ω = Zm r ω := fun r ↦ by
    filter_upwards [hZm_ae r] with ω hZeq _
    have hMat : (Zm r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Zm r ω =
        (Zc r ω)ᵀ * blockWeightDiag (1 + b' r) (1 + m' r) ρ * Zc r ω := by
      ext i j; rw [blockWeightDiag_def, transpose_mul_diagonal_mul_apply, blockWeightDiag_def,
        transpose_mul_diagonal_mul_apply, ← (finCongr (h1m r)).sum_comp]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [hZc_entry, h1b]
    have hSplit : (Zc r ω)ᵀ * blockWeightDiag (1 + b' r) (1 + m' r) ρ * Zc r ω =
        H r ω + Matrix.vecMulVec (g₀ r ω) (g₀ r ω) := by
      ext i j; dsimp only [H, Hmat, g₀, top, Matrix.submatrix_apply, id_eq]
      rw [blockWeightDiag_def, transpose_mul_diagonal_mul_apply, Matrix.add_apply,
        blockWeightDiag_def, transpose_mul_diagonal_mul_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [Fin.val_natAdd, add_lt_add_iff_left, bot, Matrix.submatrix_apply, id_eq]
      rw [show (Fin.castAdd (m' r) (0 : Fin 1) : Fin (1 + m' r)) = 0 from rfl, Fin.val_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.add_pos_left Nat.one_pos (b' r)) h, mul_one]
      ring
    have hg0_eq : Zm r ω ⟨0, hn_pos r⟩ = g₀ r ω := funext fun j ↦ by
      dsimp only [g₀, top, Matrix.submatrix_apply, id_eq]; rw [hZc_entry]; rfl
    exact ⟨hMat.trans hSplit, by rw [hZeq]; exact hg0_eq, hZeq⟩
  have hlim_norm : TendstoInMeasure P (fun r ω ↦ (n r : ℝ) * ‖WithLp.toLp 2
      (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹ *ᵥ Z r ω ⟨0, hn_pos r⟩)‖ ^ 2)
      atTop (fun _ ↦ (k : ℝ) / v) := by
    have h3 := tendstoInMeasure_mul (tendstoInMeasure_seq hrat_nd)
      (tendstoInMeasure_mul (tendstoInMeasure_comp (φ := fun x : ℝ ↦ (1 + x)⁻¹ ^ 2)
        (((continuousAt_const.add continuousAt_id).inv₀
          (add_pos one_pos (inv_pos.mpr hu_pos)).ne').pow 2) hs_lim) hd_lim)
    rw [show ψ * ((1 + u⁻¹)⁻¹ ^ 2 * D) = (k : ℝ) / v by
      dsimp [D]; field_simp [u, v, hu_pos.ne', hv_pos.ne', hψ_pos.ne', hk_pos.ne']; ring] at h3
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hG_c h3 fun r ↦ by
      filter_upwards [hgood_rel r] with ω hrel hω
      obtain ⟨hA_eq, hg_eq, hZ_eq⟩ := hrel hω
      have hH_pd := (diagWeight_floor_props (c₁ := b' r) (hd_pos r)
        hρ0 hρ1 hc₀ (bot r ω) (mem_wishartFloorSet_iff.mp hω).2).2.2.2.2.1
      rw [hZ_eq, hA_eq, ← hZ_eq, hg_eq, (sherman_morrison_rankOne hH_pd (g₀ r ω)).2.2.2]
      dsimp only [Function.comp_apply, H, Hmat]; field_simp [(Nat.cast_pos.mpr (hd_pos r)).ne']
  have hlim_dot : TendstoInMeasure P (fun r ω ↦ Z r ω ⟨0, hn_pos r⟩ ⬝ᵥ
      (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹ *ᵥ Z r ω ⟨0, hn_pos r⟩))
      atTop (fun _ ↦ (1 + u)⁻¹) := by
    have hfrac := tendstoInMeasure_div hs_lim
      (tendstoInMeasure_add (tendstoInMeasure_const_fn 1) hs_lim)
      (add_pos one_pos (inv_pos.mpr hu_pos)).ne'
    rw [show u⁻¹ / (1 + u⁻¹) = (1 + u)⁻¹ by
      have hu0 : u ≠ 0 := hu_pos.ne'; field_simp [hu0]; ring] at hfrac
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hG_c hfrac fun r ↦ by
      filter_upwards [hgood_rel r] with ω hrel hω
      obtain ⟨hA_eq, hg_eq, hZ_eq⟩ := hrel hω
      have hH_pd := (diagWeight_floor_props (c₁ := b' r) (hd_pos r)
        hρ0 hρ1 hc₀ (bot r ω) (mem_wishartFloorSet_iff.mp hω).2).2.2.2.2.1
      rw [hZ_eq, hA_eq, ← hZ_eq, hg_eq, (sherman_morrison_rankOne hH_pd (g₀ r ω)).2.2.1]
  exact ⟨hlim_norm, hlim_dot⟩

/-- Row-0 resolvent quadratic and $\ell_2$-norm limits for the diagonal block-weight Wishart
resolvent $(Z_r^\top \mathrm{diag}(1_{c_1}, \rho_{n-c_1}) Z_r)^{-1}$. -/
theorem diagWeight_row0_limits {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n c₁ : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    (hk : 0 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd_pos : ∀ r, 0 < d r) (hd_top : Tendsto d atTop atTop)
    (hn_pos : ∀ r, 0 < n r) (hc₁_le : ∀ r, c₁ r ≤ n r)
    (hrat_nd : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hrat_cn : Tendsto (fun r ↦ (c₁ r : ℝ) / (n r : ℝ)) atTop (𝓝 (k : ℝ)⁻¹))
    {Z : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hZ : ∀ r, HasLaw (Z r) (stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (n r : ℝ) * ‖WithLp.toLp 2
        (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹ *ᵥ Z r ω ⟨0, hn_pos r⟩)‖ ^ 2)
      atTop (fun _ ↦ (k : ℝ) / varFixedPointV ψ k ρ) ∧
    TendstoInMeasure P
      (fun r ω ↦ Z r ω ⟨0, hn_pos r⟩ ⬝ᵥ
        (((Z r ω)ᵀ * blockWeightDiag (c₁ r) (n r) ρ * Z r ω)⁻¹ *ᵥ Z r ω ⟨0, hn_pos r⟩))
      atTop (fun _ ↦ (1 + varFixedPointU ψ k ρ)⁻¹) := by
  have hψ_pos : 0 < ψ := zero_lt_one.trans hψ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_top : Tendsto n atTop atTop := (tendsto_natCast_atTop_iff (R := ℝ)).mp <|
    (hrat_nd.pos_mul_atTop hψ_pos (tendsto_natCast_atTop_atTop.comp hd_top)).congr fun r ↦ by
      dsimp; field_simp [(Nat.cast_pos.mpr (hd_pos r)).ne']
  have hc₁_top : Tendsto c₁ atTop atTop := (tendsto_natCast_atTop_iff (R := ℝ)).mp <|
    (hrat_cn.pos_mul_atTop (inv_pos.mpr hk_pos)
      (tendsto_natCast_atTop_atTop.comp hn_top)).congr fun r ↦ by
        dsimp; field_simp [(Nat.cast_pos.mpr (hn_pos r)).ne']
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((hn_top.eventually (eventually_ge_atTop 2)).and (hc₁_top.eventually (eventually_ge_atTop 1)))
  have hge := diagWeight_row0_limits_ge hk hρ0 hρ1 hψ (fun r ↦ hd_pos (r + R₀))
    (hd_top.comp (tendsto_add_atTop_nat R₀)) (fun r ↦ (hR₀ _ (Nat.le_add_left R₀ r)).1)
    (fun r ↦ (hR₀ _ (Nat.le_add_left R₀ r)).2) (fun r ↦ hc₁_le (r + R₀))
    (hrat_nd.comp (tendsto_add_atTop_nat R₀)) (hrat_cn.comp (tendsto_add_atTop_nat R₀))
    (fun r ↦ hZ (r + R₀))
  exact ⟨tendstoInMeasure_shift R₀ hge.1, tendstoInMeasure_shift R₀ hge.2⟩


end ResolventTraceLimitsSection

end Papers.arxiv_2401_11081
