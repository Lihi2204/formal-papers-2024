module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Sadr, Peyman Mohajerin Esfahani,
   Hossein Gorji, "Optimal Transportation by Orthogonal Coupling Dynamics", arXiv:2410.08060,
   https://arxiv.org/abs/2410.08060, DOI: https://doi.org/10.1137/25m1734555. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_08060.CondExp
public import Papers.arxiv_2410_08060.Defs
public import Papers.arxiv_2410_08060.GaussianCondExp
public import Papers.arxiv_2410_08060.MatrixDiag
public import Papers.arxiv_2410_08060.MeasureTest

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Gaussian Orthogonal Coupling Dynamics, Riccati Flow, and Exponential Convergence

This module formalizes the Gaussian `L²`-OCD Riccati analysis and convergence theorems from
Section 4 of Mohsen Sadr, Peyman Mohajerin Esfahani, and Hossein Gorji, *Optimal Transportation
by Orthogonal Coupling Dynamics* (`arXiv:2410.08060`), using only standard Lean axioms:

* Derivation and uniqueness of the Gaussian cross-correlation matrix Riccati ODE
  (`IsRiccatiSolution`, `gaussian_l2ocd_riccati`, `riccatiExplicit`,
  `isRiccatiSolution_riccatiExplicit`, `eq_of_isRiccatiSolution`).
* Proposition 4.1 (`prop_ocd_gaussian`, `prop_ocd_gaussian_process`): convergence of the
  Gaussian `L²`-OCD cross-correlation to `gaussianJOT Sμ Sν` for commuting positive definite
  covariances.
* Theorem 4.2 (`thm_expon_gauss_explicit`, `thm_expon_gauss`, `thm_expon_gauss_process`):
  explicit exponential convergence in spectral (`L²`-operator) norm with rate `2 κ ≥ 4`.
-/

public section

namespace Papers.arxiv_2410_08060

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ## Matrix Riccati ODE (`eq:riccati`) and Uniqueness -/

/-- A solution `J : ℝ → ℝ^{n × n}` of the Gaussian `L²`-OCD matrix Riccati ODE:
`J_0 = 0` and `J̇_t = Σ_μ + Σ_ν - J_tᵀ Σ_μ⁻¹ J_t - J_t Σ_ν⁻¹ J_tᵀ` for `t > 0`. -/
def IsRiccatiSolution {n : ℕ} (Sμ Sν : Matrix (Fin n) (Fin n) ℝ)
    (J : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn J (Set.Ici 0) ∧ J 0 = 0 ∧
    ∀ t > 0, HasDerivAt J (Sμ + Sν - (J t)ᵀ * Sμ⁻¹ * J t - J t * Sν⁻¹ * (J t)ᵀ) t

lemma isRiccatiSolution_iff {n : ℕ} (Sμ Sν : Matrix (Fin n) (Fin n) ℝ)
    (J : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiSolution Sμ Sν J ↔
      ContinuousOn J (Set.Ici 0) ∧ J 0 = 0 ∧
        ∀ t > 0, HasDerivAt J (Sμ + Sν - (J t)ᵀ * Sμ⁻¹ * J t - J t * Sν⁻¹ * (J t)ᵀ) t := by
  rfl

private lemma continuousOn_sum_finset {ι α E' : Type*} [TopologicalSpace α]
    [AddCommMonoid E'] [TopologicalSpace E'] [ContinuousAdd E']
    (s : Finset ι) {f : ι → α → E'} {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1

private lemma tendsto_sum_finset {ι α E' : Type*} [AddCommMonoid E'] [TopologicalSpace E']
    [ContinuousAdd E'] (s : Finset ι) {f : ι → α → E'} {L : ι → E'} {l : Filter α}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (L i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (fun ω => f a ω + ∑ i ∈ s, f i ω) μ :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact h1

private lemma integral_sum_finset {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma matrix_eq_sum_smul_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ext r c; simp [Matrix.single_apply]

private lemma continuousOn_matrix_of_entries {n : ℕ} {J : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : Set ℝ} (h : ∀ i j, ContinuousOn (fun t => J t i j) s) :
    ContinuousOn J s := by
  have heq : J = fun t => ∑ i : Fin n, ∑ j : Fin n, J t i j • Matrix.single i j (1 : ℝ) :=
    funext fun t => matrix_eq_sum_smul_single (J t)
  rw [heq]
  exact continuousOn_sum_finset _ fun i _ =>
    continuousOn_sum_finset _ fun j _ => (h i j).smul continuousOn_const

private lemma hasDerivAt_matrix_of_entries {n : ℕ} {J : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => J s i j) (D i j) t) :
    HasDerivAt J D t := by
  have heq : J = fun s => ∑ i : Fin n, ∑ j : Fin n, J s i j • Matrix.single i j (1 : ℝ) :=
    funext fun s => matrix_eq_sum_smul_single (J s)
  rw [heq, matrix_eq_sum_smul_single D]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma tendsto_matrix_of_entries {n : ℕ} {J : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} {l : Filter ℝ}
    (h : ∀ i j, Filter.Tendsto (fun t => J t i j) l (nhds (L i j))) :
    Filter.Tendsto J l (nhds L) := by
  have heq : J = fun t => ∑ i : Fin n, ∑ j : Fin n, J t i j • Matrix.single i j (1 : ℝ) :=
    funext fun t => matrix_eq_sum_smul_single (J t)
  rw [heq, matrix_eq_sum_smul_single L]
  exact tendsto_sum_finset _ fun i _ => tendsto_sum_finset _ fun j _ =>
    (h i j).smul_const (Matrix.single i j (1 : ℝ))

/-- Derivation of the Gaussian `L²`-OCD matrix Riccati ODE for any jointly centered Gaussian
`L²`-OCD trajectory initialized at the independent coupling. -/
theorem gaussian_l2ocd_riccati {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμ : Sμ.PosDef) (hν : Sν.PosDef)
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n}
    (hsol : IsL2OCDSolution P (multivariateGaussian 0 Sμ) (multivariateGaussian 0 Sν) X Y v₁ v₂)
    (hinit : jointLaw P X Y 0 = (multivariateGaussian 0 Sμ).prod (multivariateGaussian 0 Sν))
    (hgauss : ∀ t ≥ 0, IsJointCenteredGaussian P (X t) (Y t) Sμ Sν (crossCorr P (X t) (Y t)))
    (hpsd : ∀ t ≥ 0,
      (Matrix.fromBlocks Sμ (crossCorr P (X t) (Y t))
        (crossCorr P (X t) (Y t))ᵀ Sν).PosSemidef) :
    IsRiccatiSolution Sμ Sν (fun t => crossCorr P (X t) (Y t)) := by
  have hmX : ∀ t ≥ 0, ∫ ω, X t ω ∂P = 0 := fun t ht =>
    integral_X_of_isJointCenteredGaussian (hsol.reg.measurable_X t ht) (hsol.reg.measurable_Y t ht)
      (hgauss t ht) (hpsd t ht)
  have hmY : ∀ t ≥ 0, ∫ ω, Y t ω ∂P = 0 := fun t ht =>
    integral_Y_of_isJointCenteredGaussian (hsol.reg.measurable_X t ht) (hsol.reg.measurable_Y t ht)
      (hgauss t ht) (hpsd t ht)
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_matrix_of_entries fun i j =>
      continuousOn_crossCorr_entry hsol.reg hmX hmY i j
  · ext i j
    dsimp only
    rw [crossCorr_apply, hmX 0 le_rfl, hmY 0 le_rfl]
    simp only [PiLp.zero_apply, sub_zero, Matrix.zero_apply]
    have hZ0 := (hsol.reg.measurable_X 0 le_rfl).prodMk (hsol.reg.measurable_Y 0 le_rfl)
    have hcont : Continuous fun z : E n × E n => z.1 i * z.2 j :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)
    have hmap := integral_map (μ := P) hZ0.aemeasurable hcont.aestronglyMeasurable
    rw [← jointLaw_def, hinit,
      integral_prod_mul (f := fun x : E n => x i) (g := fun y : E n => y j)] at hmap
    rw [← hmap, integral_eval_multivariateGaussian_zero Sμ i, zero_mul]
  · intro t ht
    let Jt := crossCorr P (X t) (Y t)
    have hXt := hsol.reg.measurable_X t ht.le
    have hYt := hsol.reg.measurable_Y t ht.le
    have hZt : Measurable fun ω => (X t ω, Y t ω) := hXt.prodMk hYt
    set p := P.map fun ω => (X t ω, Y t ω)
    have hp_eq : jointLaw P X Y t = p := jointLaw_def P X Y t
    have : IsProbabilityMeasure p :=
      (Measure.isProbabilityMeasure_map_iff hZt.aemeasurable).mpr inferInstance
    have hfst_lp : MemLp (Prod.fst : E n × E n → E n) 2 p :=
      (memLp_map_measure_iff continuous_fst.aestronglyMeasurable hZt.aemeasurable).mpr
        (hsol.reg.memLp_X t ht.le)
    have hsnd_lp : MemLp (Prod.snd : E n × E n → E n) 2 p :=
      (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hZt.aemeasurable).mpr
        (hsol.reg.memLp_Y t ht.le)
    have hvel1_p : v₁ t =ᵐ[p] orthX p Prod.snd := by
      have hv := hsol.vel₁_eq t ht.le; rw [hp_eq] at hv
      exact hv.trans (l2Cost_ocd_vel₁_ae_eq hfst_lp hsnd_lp)
    have hvel2_p : v₂ t =ᵐ[p] orthY p Prod.fst := by
      have hv := hsol.vel₂_eq t ht.le; rw [hp_eq] at hv
      exact hv.trans (l2Cost_ocd_vel₂_ae_eq hfst_lp hsnd_lp)
    have hvel1_pull := ae_of_ae_map hZt.aemeasurable hvel1_p
    have hvel2_pull := ae_of_ae_map hZt.aemeasurable hvel2_p
    have hprojX := condExp_comp_prodMk_ae_eq_projX hXt hYt (hsnd_lp.integrable one_le_two)
    have hprojY := condExp_comp_prodMk_ae_eq_projY hXt hYt (hfst_lp.integrable one_le_two)
    have hcondY := gaussian_condExp_Y_given_X hXt hYt (hgauss t ht.le) (hpsd t ht.le) hμ
    have hcondX := gaussian_condExp_X_given_Y hXt hYt (hgauss t ht.le) (hpsd t ht.le) hν
    let A : Matrix (Fin n) (Fin n) ℝ := Jtᵀ * Sμ⁻¹
    let B : Matrix (Fin n) (Fin n) ℝ := Jt * Sν⁻¹
    have hv1_ae : (fun ω => v₁ t (X t ω, Y t ω)) =ᵐ[P]
        fun ω => Y t ω - A.toEuclideanLin (X t ω) := by
      filter_upwards [hvel1_pull, hprojX, hcondY] with ω h1 h2 h3
      simp only [h1, orthX_apply]
      rw [h2, h3]
    have hv2_ae : (fun ω => v₂ t (X t ω, Y t ω)) =ᵐ[P]
        fun ω => X t ω - B.toEuclideanLin (Y t ω) := by
      filter_upwards [hvel2_pull, hprojY, hcondX] with ω h1 h2 h3
      simp only [h1, orthY_apply]
      rw [h2, h3]
    obtain ⟨_, hSνinvT, _, _⟩ := symm_inv_of_posDef hν
    refine hasDerivAt_matrix_of_entries fun i j => ?_
    refine (hasDerivAt_crossCorr_entry hsol.reg hmX hmY i j ht).congr_deriv ?_
    have hcongr : (fun ω => v₁ t (X t ω, Y t ω) i * (Y t ω j - (0 : E n) j) +
        (X t ω i - (0 : E n) i) * v₂ t (X t ω, Y t ω) j) =ᵐ[P]
        fun ω => (Y t ω i * Y t ω j - (∑ k : Fin n, A i k * (X t ω k * Y t ω j))) +
          (X t ω i * X t ω j - (∑ k : Fin n, B j k * (X t ω i * Y t ω k))) := by
      filter_upwards [hv1_ae, hv2_ae] with ω h1 h2
      have hAx : (A.toEuclideanLin (X t ω)) i = (A *ᵥ (X t ω).ofLp) i := by
        simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]
      have hBy : (B.toEuclideanLin (Y t ω)) j = (B *ᵥ (Y t ω).ofLp) j := by
        simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]
      simp only [PiLp.zero_apply, sub_zero, h1, h2, PiLp.sub_apply, hAx, hBy,
        Matrix.mulVec, dotProduct]
      rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      · congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    rw [integral_congr_ae hcongr]
    have hXlp : ∀ k : Fin n, MemLp (fun ω => X t ω k) 2 P := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (hsol.reg.memLp_X t ht.le)
    have hYlp : ∀ k : Fin n, MemLp (fun ω => Y t ω k) 2 P := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (hsol.reg.memLp_Y t ht.le)
    have hYY_int : Integrable (fun ω => Y t ω i * Y t ω j) P := (hYlp i).integrable_mul (hYlp j)
    have hXX_int : Integrable (fun ω => X t ω i * X t ω j) P := (hXlp i).integrable_mul (hXlp j)
    have hXY_int : ∀ a b : Fin n, Integrable (fun ω => X t ω a * Y t ω b) P := fun a b =>
      (hXlp a).integrable_mul (hYlp b)
    have hsum1_int := integrable_sum_finset Finset.univ fun k _ => (hXY_int k j).const_mul (A i k)
    have hsum2_int := integrable_sum_finset Finset.univ fun k _ => (hXY_int i k).const_mul (B j k)
    have hsub1_int : Integrable
        (fun ω => Y t ω i * Y t ω j - ∑ k : Fin n, A i k * (X t ω k * Y t ω j)) P :=
      hYY_int.sub hsum1_int
    have hsub2_int : Integrable
        (fun ω => X t ω i * X t ω j - ∑ k : Fin n, B j k * (X t ω i * Y t ω k)) P :=
      hXX_int.sub hsum2_int
    rw [integral_add hsub1_int hsub2_int,
      integral_sub hYY_int hsum1_int, integral_sub hXX_int hsum2_int,
      integral_sum_finset _ fun k _ => (hXY_int k j).const_mul (A i k),
      integral_sum_finset _ fun k _ => (hXY_int i k).const_mul (B j k)]
    have hcov := integral_coord_mul_of_isJointCenteredGaussian hXt hYt (hgauss t ht.le)
      (hpsd t ht.le)
    have hsum1_eq : ∑ k : Fin n, ∫ ω, A i k * (X t ω k * Y t ω j) ∂P =
        (Jtᵀ * Sμ⁻¹ * Jt) i j := by
      simp_rw [integral_const_mul, fun k => (hcov k j).2.2]
      rw [Matrix.mul_apply]
    have hsum2_eq : ∑ k : Fin n, ∫ ω, B j k * (X t ω i * Y t ω k) ∂P =
        (Jt * Sν⁻¹ * Jtᵀ) i j := by
      simp_rw [integral_const_mul, fun k => (hcov i k).2.2]
      have hBT : Bᵀ = Sν⁻¹ * Jtᵀ := by simp [B, Matrix.transpose_mul, hSνinvT]
      calc ∑ k : Fin n, B j k * Jt i k
          = ∑ k : Fin n, Jt i k * Bᵀ k j := Finset.sum_congr rfl fun k _ => by simp [mul_comm]
        _ = (Jt * Bᵀ) i j := by rw [Matrix.mul_apply]
        _ = (Jt * Sν⁻¹ * Jtᵀ) i j := by rw [hBT, Matrix.mul_assoc]
    rw [(hcov i j).1, (hcov i j).2.1, hsum1_eq, hsum2_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply]; ring

/-- Explicit closed-form solution of the matrix Riccati ODE in a common orthogonal eigenbasis. -/
noncomputable def riccatiExplicit {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (σμ σν : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Q : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i =>
      Real.sqrt (σμ i * σν i) *
        Real.tanh ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t)) *
    (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ

lemma riccatiExplicit_def {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (σμ σν : Fin n → ℝ) (t : ℝ) :
    riccatiExplicit Q σμ σν t =
      (Q : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i =>
          Real.sqrt (σμ i * σν i) *
            Real.tanh ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t)) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rfl

private lemma conj_diagonal_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (i j : Fin n) :
    (Q * Matrix.diagonal d * Qᵀ) i j = ∑ k : Fin n, Q i k * d k * Q j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma scalar_riccati_hasDerivAt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    let γ := Real.sqrt (a * b)
    let ω := Real.sqrt (b / a) + Real.sqrt (a / b)
    let y : ℝ → ℝ := fun s => γ * Real.tanh (ω * s)
    HasDerivAt y (a + b - y t ^ 2 * a⁻¹ - y t ^ 2 * b⁻¹) t := by
  intro γ ω y
  have hch : Real.cosh (ω * t) ≠ 0 := (Real.cosh_pos (ω * t)).ne'
  have h1sub : 1 - Real.tanh (ω * t) ^ 2 = (Real.cosh (ω * t) ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
    nlinarith [Real.cosh_sq_sub_sinh_sq (ω * t)]
  have htanh : HasDerivAt (fun s => Real.tanh (ω * s)) (ω * (1 - Real.tanh (ω * t) ^ 2)) t := by
    refine ((Real.hasDerivAt_tanh (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv ?_
    rw [h1sub]; field_simp [hch]
  refine (htanh.const_mul γ).congr_deriv ?_
  have hγω : γ * ω = a + b := by
    dsimp [γ, ω]
    rw [mul_add, ← Real.sqrt_mul (mul_nonneg ha.le hb.le),
      ← Real.sqrt_mul (mul_nonneg ha.le hb.le)]
    have h1 : a * b * (b / a) = b ^ 2 := by field_simp [ha.ne']
    have h2 : a * b * (a / b) = a ^ 2 := by field_simp [hb.ne']
    rw [h1, h2, Real.sqrt_sq hb.le, Real.sqrt_sq ha.le, add_comm]
  have hγinv : γ ^ 2 * a⁻¹ + γ ^ 2 * b⁻¹ = a + b := by
    rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]; field_simp [ha.ne', hb.ne']; ring
  dsimp [y]
  calc γ * (ω * (1 - Real.tanh (ω * t) ^ 2))
      = (γ * ω) * (1 - Real.tanh (ω * t) ^ 2) := by ring
    _ = (a + b) - (a + b) * Real.tanh (ω * t) ^ 2 := by rw [hγω]; ring
    _ = (a + b) - (γ ^ 2 * a⁻¹ + γ ^ 2 * b⁻¹) * Real.tanh (ω * t) ^ 2 := by rw [hγinv]
    _ = a + b - (γ * Real.tanh (ω * t)) ^ 2 * a⁻¹ - (γ * Real.tanh (ω * t)) ^ 2 * b⁻¹ := by ring

/-- `riccatiExplicit Q σμ σν` solves `IsRiccatiSolution Sμ Sν` when `Sμ` and `Sν` are
simultaneously orthogonally diagonalized by `Q` with positive eigenvalues `σμ, σν`. -/
theorem isRiccatiSolution_riccatiExplicit {n : ℕ}
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {σμ σν : Fin n → ℝ}
    (hQμ : Sμ = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σμ *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hQν : Sν = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σν *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hσμ : ∀ i, 0 < σμ i) (hσν : ∀ i, 0 < σν i) :
    IsRiccatiSolution Sμ Sν (riccatiExplicit Q σμ σν) := by
  let y : Fin n → ℝ → ℝ := fun i t =>
    Real.sqrt (σμ i * σν i) *
      Real.tanh ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t)
  let Qm : Matrix (Fin n) (Fin n) ℝ := (Q : Matrix (Fin n) (Fin n) ℝ)
  have hQtQ : Qmᵀ * Qm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  have hinvμ : Sμ⁻¹ = Qm * Matrix.diagonal (fun i => (σμ i)⁻¹) * Qmᵀ := by
    rw [hQμ]; exact inv_conj_diagonal Q fun i => (hσμ i).ne'
  have hinvν : Sν⁻¹ = Qm * Matrix.diagonal (fun i => (σν i)⁻¹) * Qmᵀ := by
    rw [hQν]; exact inv_conj_diagonal Q fun i => (hσν i).ne'
  refine ⟨?_, ?_, ?_⟩
  · refine continuousOn_matrix_of_entries fun i j => ?_
    have heq : (fun t => riccatiExplicit Q σμ σν t i j) =
        fun t => ∑ k : Fin n, Qm i k * y k t * Qm j k := funext fun t => by
      rw [riccatiExplicit_def]; exact conj_diagonal_apply Qm (fun k => y k t) i j
    rw [heq]
    refine continuousOn_sum_finset _ fun k _ => ?_
    have hy : Continuous (y k) :=
      continuous_const.mul (Real.continuous_tanh.comp (continuous_const.mul continuous_id))
    exact ((continuous_const.mul hy).mul continuous_const).continuousOn
  · rw [riccatiExplicit_def]
    have hd0 : (fun i => Real.sqrt (σμ i * σν i) *
        Real.tanh ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * 0)) = fun _ => 0 := by
      funext i; simp
    rw [hd0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  · intro t _
    let rhsDiag : Fin n → ℝ := fun k =>
      σμ k + σν k - y k t ^ 2 * (σμ k)⁻¹ - y k t ^ 2 * (σν k)⁻¹
    have hJT : (riccatiExplicit Q σμ σν t)ᵀ = riccatiExplicit Q σμ σν t := by
      rw [riccatiExplicit_def]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hconj_mul : ∀ d₁ d₂ d₃ : Fin n → ℝ,
        (Qm * Matrix.diagonal d₁ * Qmᵀ) * (Qm * Matrix.diagonal d₂ * Qmᵀ) *
          (Qm * Matrix.diagonal d₃ * Qmᵀ) =
        Qm * Matrix.diagonal (fun k => d₁ k * d₂ k * d₃ k) * Qmᵀ := fun d₁ d₂ d₃ => by
      calc (Qm * Matrix.diagonal d₁ * Qmᵀ) * (Qm * Matrix.diagonal d₂ * Qmᵀ) *
            (Qm * Matrix.diagonal d₃ * Qmᵀ)
          = Qm * Matrix.diagonal d₁ * (Qmᵀ * Qm) * Matrix.diagonal d₂ * (Qmᵀ * Qm) *
              Matrix.diagonal d₃ * Qmᵀ := by simp only [Matrix.mul_assoc]
        _ = Qm * (Matrix.diagonal d₁ * Matrix.diagonal d₂ * Matrix.diagonal d₃) * Qmᵀ := by
            rw [hQtQ, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Qm * Matrix.diagonal (fun k => d₁ k * d₂ k * d₃ k) * Qmᵀ := by
            simp only [Matrix.diagonal_mul_diagonal]
    have hRHS_eq : Sμ + Sν - (riccatiExplicit Q σμ σν t)ᵀ * Sμ⁻¹ * riccatiExplicit Q σμ σν t -
        riccatiExplicit Q σμ σν t * Sν⁻¹ * (riccatiExplicit Q σμ σν t)ᵀ =
        Qm * Matrix.diagonal rhsDiag * Qmᵀ := by
      rw [hJT, riccatiExplicit_def, hinvμ, hinvν, hQμ, hQν]
      change Qm * Matrix.diagonal σμ * Qmᵀ + Qm * Matrix.diagonal σν * Qmᵀ -
        (Qm * Matrix.diagonal (fun k => y k t) * Qmᵀ) *
          (Qm * Matrix.diagonal (fun k => (σμ k)⁻¹) * Qmᵀ) *
          (Qm * Matrix.diagonal (fun k => y k t) * Qmᵀ) -
        (Qm * Matrix.diagonal (fun k => y k t) * Qmᵀ) *
          (Qm * Matrix.diagonal (fun k => (σν k)⁻¹) * Qmᵀ) *
          (Qm * Matrix.diagonal (fun k => y k t) * Qmᵀ) =
        Qm * Matrix.diagonal rhsDiag * Qmᵀ
      rw [hconj_mul, hconj_mul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, conj_diagonal_apply, rhsDiag,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hRHS_eq]
    refine hasDerivAt_matrix_of_entries fun i j => ?_
    have heq : (fun s => riccatiExplicit Q σμ σν s i j) =
        fun s => ∑ k : Fin n, Qm i k * y k s * Qm j k := funext fun s => by
      rw [riccatiExplicit_def]; exact conj_diagonal_apply Qm (fun k => y k s) i j
    rw [heq, conj_diagonal_apply]
    exact HasDerivAt.fun_sum fun k _ =>
      ((scalar_riccati_hasDerivAt (hσμ k) (hσν k) t).const_mul (Qm i k)).mul_const (Qm j k)

/-- Uniqueness of solutions to the Gaussian `L²`-OCD matrix Riccati ODE on `[0, ∞)`, proved via
Gronwall's inequality. -/
theorem eq_of_isRiccatiSolution {n : ℕ} {Sμ Sν : Matrix (Fin n) (Fin n) ℝ}
    {J₁ J₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsRiccatiSolution Sμ Sν J₁) (h₂ : IsRiccatiSolution Sμ Sν J₂) :
    ∀ t ≥ 0, J₁ t = J₂ t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [h₁.2.1, h₂.2.1]
  have h1_cont : ContinuousOn J₁ (Set.Icc 0 t) := h₁.1.mono Set.Icc_subset_Ici_self
  have h2_cont : ContinuousOn J₂ (Set.Icc 0 t) := h₂.1.mono Set.Icc_subset_Ici_self
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h1_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2_cont
  set M : ℝ := max (max M₁ M₂) 0
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖J₁ s‖ ≤ M ∧ ‖J₂ s‖ ≤ M := fun s hs =>
    ⟨(hM₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hM₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  let D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => J₁ s - J₂ s
  let D' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    (Sμ + Sν - (J₁ s)ᵀ * Sμ⁻¹ * J₁ s - J₁ s * Sν⁻¹ * (J₁ s)ᵀ) -
      (Sμ + Sν - (J₂ s)ᵀ * Sμ⁻¹ * J₂ s - J₂ s * Sν⁻¹ * (J₂ s)ᵀ)
  set K : ℝ := 2 * M * (‖Sμ⁻¹‖ + ‖Sν⁻¹‖)
  have hD'_bound : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖D' s‖ ≤ K * ‖D s‖ := by
    intro s hs
    obtain ⟨h1s, h2s⟩ := hbound s ⟨hs.1.le, hs.2⟩
    have hsplit : D' s =
        -(D s)ᵀ * Sμ⁻¹ * J₁ s - (J₂ s)ᵀ * Sμ⁻¹ * D s -
          D s * Sν⁻¹ * (J₁ s)ᵀ - J₂ s * Sν⁻¹ * (D s)ᵀ := by
      dsimp only [D', D]
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul]
      abel
    have hT : ∀ A : Matrix (Fin n) (Fin n) ℝ, ‖Aᵀ‖ = ‖A‖ := fun A => by
      have hH : Aᴴ = Aᵀ := Matrix.conjTranspose_eq_transpose_of_trivial A
      rw [← hH, Matrix.l2_opNorm_conjTranspose]
    have hmul3 : ∀ A B C : Matrix (Fin n) (Fin n) ℝ, ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
      fun A B C => (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    have ht1 : ‖-(D s)ᵀ * Sμ⁻¹ * J₁ s‖ ≤ ‖D s‖ * ‖Sμ⁻¹‖ * M := by
      have h := hmul3 (-(D s)ᵀ) Sμ⁻¹ (J₁ s); rw [norm_neg, hT] at h
      exact h.trans (mul_le_mul_of_nonneg_left h1s (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have ht2 : ‖(J₂ s)ᵀ * Sμ⁻¹ * D s‖ ≤ M * ‖Sμ⁻¹‖ * ‖D s‖ := by
      have h := hmul3 (J₂ s)ᵀ Sμ⁻¹ (D s); rw [hT] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2s (norm_nonneg _)) (norm_nonneg _))
    have ht3 : ‖D s * Sν⁻¹ * (J₁ s)ᵀ‖ ≤ ‖D s‖ * ‖Sν⁻¹‖ * M := by
      have h := hmul3 (D s) Sν⁻¹ (J₁ s)ᵀ; rw [hT] at h
      exact h.trans (mul_le_mul_of_nonneg_left h1s (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have ht4 : ‖J₂ s * Sν⁻¹ * (D s)ᵀ‖ ≤ M * ‖Sν⁻¹‖ * ‖D s‖ := by
      have h := hmul3 (J₂ s) Sν⁻¹ (D s)ᵀ; rw [hT] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2s (norm_nonneg _)) (norm_nonneg _))
    rw [hsplit]
    have htri1 := norm_sub_le
      (-(D s)ᵀ * Sμ⁻¹ * J₁ s - (J₂ s)ᵀ * Sμ⁻¹ * D s - D s * Sν⁻¹ * (J₁ s)ᵀ)
      (J₂ s * Sν⁻¹ * (D s)ᵀ)
    have htri2 := norm_sub_le (-(D s)ᵀ * Sμ⁻¹ * J₁ s - (J₂ s)ᵀ * Sμ⁻¹ * D s)
      (D s * Sν⁻¹ * (J₁ s)ᵀ)
    have htri3 := norm_sub_le (-(D s)ᵀ * Sμ⁻¹ * J₁ s) ((J₂ s)ᵀ * Sμ⁻¹ * D s)
    have hK : K * ‖D s‖ = ‖D s‖ * ‖Sμ⁻¹‖ * M + M * ‖Sμ⁻¹‖ * ‖D s‖ +
        ‖D s‖ * ‖Sν⁻¹‖ * M + M * ‖Sν⁻¹‖ * ‖D s‖ := by simp only [K]; ring
    linarith
  have hgron : ∀ k : ℕ,
      ‖D t‖ ≤ ‖D (t / ((k : ℝ) + 2))‖ * Real.exp (K * (t - t / ((k : ℝ) + 2))) := fun k => by
    let ε : ℝ := t / ((k : ℝ) + 2)
    have hε_pos : 0 < ε := div_pos ht_pos (by positivity)
    have hε_le : ε ≤ t := div_le_self ht_pos.le (by linarith)
    have hb := norm_le_gronwallBound_of_norm_deriv_right_le
      ((h1_cont.sub h2_cont).mono (Set.Icc_subset_Icc hε_pos.le le_rfl))
      (fun s hs => ((h₁.2.2 s (lt_of_lt_of_le hε_pos hs.1)).sub
        (h₂.2.2 s (lt_of_lt_of_le hε_pos hs.1))).hasDerivWithinAt)
      le_rfl
      (fun s hs => by rw [add_zero]; exact hD'_bound s ⟨lt_of_lt_of_le hε_pos hs.1, hs.2.le⟩)
      t ⟨hε_le, le_rfl⟩
    simpa [gronwallBound_ε0] using hb
  have hseq_tend : Filter.Tendsto (fun k : ℕ => t / ((k : ℝ) + 2)) Filter.atTop (𝓝[≥] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k => div_nonneg ht_pos.le (by positivity)⟩
    have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp [one_div]; ring
    simpa [div_eq_mul_inv] using h1.const_mul t
  have hD_tend : Filter.Tendsto (fun k : ℕ => ‖D (t / ((k : ℝ) + 2))‖) Filter.atTop (nhds 0) := by
    have hDc : ContinuousWithinAt D (Set.Ici 0) 0 := (h₁.1.sub h₂.1) 0 le_rfl
    have hD0 : D 0 = 0 := by simp [D, h₁.2.1, h₂.2.1]
    simpa [hD0] using (hDc.tendsto.comp hseq_tend).norm
  have hexp_tend : Filter.Tendsto
      (fun k : ℕ => Real.exp (K * (t - t / ((k : ℝ) + 2)))) Filter.atTop
      (nhds (Real.exp (K * t))) := by
    have h0 := tendsto_nhds_of_tendsto_nhdsWithin hseq_tend
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.sub h0).const_mul K)
  have hrhs_tend : Filter.Tendsto
      (fun k : ℕ => ‖D (t / ((k : ℝ) + 2))‖ * Real.exp (K * (t - t / ((k : ℝ) + 2))))
      Filter.atTop (nhds 0) := by
    simpa using hD_tend.mul hexp_tend
  have hnorm_le : ‖D t‖ ≤ 0 := ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall hgron)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _)))

/-! ## Asymptotic and Exponential Convergence (Proposition 4.1 and Theorem 4.2) -/

private lemma one_sub_tanh_le_two_exp {u : ℝ} :
    1 - Real.tanh u ≤ 2 * Real.exp (-2 * u) := by
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  have h1 : 1 - Real.tanh u = Real.exp (-u) / Real.cosh u := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h2 : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    field_simp [hch_pos.ne', h2]; ring
  have hcosh_ge : Real.exp u / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  rw [h1]
  have hdiv : Real.exp (-u) / Real.cosh u ≤ Real.exp (-u) / (Real.exp u / 2) :=
    div_le_div_of_nonneg_left (Real.exp_pos (-u)).le (by positivity) hcosh_ge
  refine hdiv.trans_eq ?_
  rw [div_div_eq_mul_div, mul_comm (Real.exp (-u)) 2, mul_div_assoc, ← Real.exp_sub]
  ring_nf

private lemma two_le_sqrt_div_add_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 ≤ Real.sqrt (b / a) + Real.sqrt (a / b) := by
  have hprod : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hb.le ha.le)]
    have : (b / a) * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
    rw [this, Real.sqrt_one]
  nlinarith [sq_nonneg (Real.sqrt (b / a) - Real.sqrt (a / b)),
    Real.sqrt_nonneg (b / a), Real.sqrt_nonneg (a / b)]

/-- For commuting positive definite covariances `Sμ, Sν`, any solution `J` of the Gaussian
`L²`-OCD matrix Riccati ODE converges to `gaussianJOT Sμ Sν` as `t → ∞`. -/
theorem prop_ocd_gaussian {n : ℕ}
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμ : Sμ.PosDef) (hν : Sν.PosDef)
    (hcomm : Sμ * Sν = Sν * Sμ) {J : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsRiccatiSolution Sμ Sν J) :
    Filter.Tendsto J Filter.atTop (nhds (gaussianJOT Sμ Sν)) := by
  obtain ⟨Q, σμ, σν, hQμ, hQν⟩ :=
    exists_simultaneous_orthogonal_diag hμ.isHermitian hν.isHermitian hcomm
  have hσμ := pos_of_posDef_eq_conj_diagonal hμ hQμ
  have hσν := pos_of_posDef_eq_conj_diagonal hν hQν
  have hEq := eq_of_isRiccatiSolution hJ (isRiccatiSolution_riccatiExplicit Q hQμ hQν hσμ hσν)
  refine Filter.Tendsto.congr' (f₁ := riccatiExplicit Q σμ σν) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; exact (hEq t ht).symm
  · rw [gaussianJOT_eq_conj_diagonal hμ hν Q hQμ hQν]
    let Qm : Matrix (Fin n) (Fin n) ℝ := (Q : Matrix (Fin n) (Fin n) ℝ)
    refine tendsto_matrix_of_entries fun i j => ?_
    have hlhs : (fun t => riccatiExplicit Q σμ σν t i j) =
        fun t => ∑ k : Fin n, Qm i k *
          (Real.sqrt (σμ k * σν k) *
            Real.tanh ((Real.sqrt (σν k / σμ k) + Real.sqrt (σμ k / σν k)) * t)) * Qm j k :=
      funext fun t => by rw [riccatiExplicit_def]; exact conj_diagonal_apply Qm _ i j
    rw [hlhs, conj_diagonal_apply]
    refine tendsto_sum_finset _ fun k _ => ?_
    have hω_pos : 0 < Real.sqrt (σν k / σμ k) + Real.sqrt (σμ k / σν k) := by
      linarith [two_le_sqrt_div_add_sqrt_div (hσμ k) (hσν k)]
    have htanh_one : Filter.Tendsto
        (fun t => Real.tanh ((Real.sqrt (σν k / σμ k) + Real.sqrt (σμ k / σν k)) * t))
        Filter.atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlin : Filter.Tendsto
          (fun t : ℝ => -2 * ((Real.sqrt (σν k / σμ k) + Real.sqrt (σμ k / σν k)) * t))
          Filter.atTop Filter.atBot := by
        have hpos : 0 < 2 * (Real.sqrt (σν k / σμ k) + Real.sqrt (σμ k / σν k)) := by positivity
        refine (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hpos tendsto_id)).congr fun t => ?_
        dsimp; ring
      have hexp0 : Filter.Tendsto
          (fun t => 2 * Real.exp (-2 * ((Real.sqrt (σν k / σμ k) +
            Real.sqrt (σμ k / σν k)) * t))) Filter.atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hexp0) ε hε
      refine ⟨T, fun t ht => ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.tanh_lt_one _))]
      have h2 := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      linarith [one_sub_tanh_le_two_exp
        (u := (Real.sqrt (σν k / σμ k) + Real.sqrt (σμ k / σν k)) * t)]
    simpa using ((htanh_one.const_mul (Real.sqrt (σμ k * σν k))).const_mul (Qm i k)).mul_const
      (Qm j k)

/-- Process-level convergence for jointly centered Gaussian `L²`-OCD trajectories between
commuting positive definite covariances initialized independently: `J_t → gaussianJOT Sμ Sν`. -/
theorem prop_ocd_gaussian_process {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμ : Sμ.PosDef) (hν : Sν.PosDef)
    (hcomm : Sμ * Sν = Sν * Sμ)
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n}
    (hsol : IsL2OCDSolution P (multivariateGaussian 0 Sμ) (multivariateGaussian 0 Sν) X Y v₁ v₂)
    (hinit : jointLaw P X Y 0 = (multivariateGaussian 0 Sμ).prod (multivariateGaussian 0 Sν))
    (hgauss : ∀ t ≥ 0, IsJointCenteredGaussian P (X t) (Y t) Sμ Sν (crossCorr P (X t) (Y t)))
    (hpsd : ∀ t ≥ 0,
      (Matrix.fromBlocks Sμ (crossCorr P (X t) (Y t))
        (crossCorr P (X t) (Y t))ᵀ Sν).PosSemidef) :
    Filter.Tendsto (fun t => crossCorr P (X t) (Y t)) Filter.atTop (nhds (gaussianJOT Sμ Sν)) :=
  prop_ocd_gaussian hμ hν hcomm (gaussian_l2ocd_riccati hμ hν hsol hinit hgauss hpsd)

/-- Explicit spectral-norm exponential convergence bound in a common orthogonal eigenbasis for
positive definite `Sμ, Sν`: `‖J t - gaussianJOT Sμ Sν‖ ≤ C * exp (-2 κ t)` with
`κ = min_i (√(σν_i / σμ_i) + √(σμ_i / σν_i)) ≥ 2` and `C = 2 * max_i √(σμ_i σν_i) > 0`. -/
theorem thm_expon_gauss_explicit {n : ℕ} [Nonempty (Fin n)]
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμ : Sμ.PosDef) (hν : Sν.PosDef)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {σμ σν : Fin n → ℝ}
    (hQμ : Sμ = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σμ *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hQν : Sν = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σν *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    {J : ℝ → Matrix (Fin n) (Fin n) ℝ} (hJ : IsRiccatiSolution Sμ Sν J) :
    let κ := Finset.inf' Finset.univ Finset.univ_nonempty
      (fun i => Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i))
    let C := 2 * Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i => Real.sqrt (σμ i * σν i))
    0 < C ∧ 2 ≤ κ ∧ ∀ t ≥ 0, ‖J t - gaussianJOT Sμ Sν‖ ≤ C * Real.exp (-2 * κ * t) := by
  intro κ C
  have hσμ := pos_of_posDef_eq_conj_diagonal hμ hQμ
  have hσν := pos_of_posDef_eq_conj_diagonal hν hQν
  have hC_pos : 0 < C := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
    have hi₀ := Real.sqrt_pos.mpr (mul_pos (hσμ i₀) (hσν i₀))
    have hle := Finset.le_sup' (fun i => Real.sqrt (σμ i * σν i)) (Finset.mem_univ i₀)
    dsimp [C]; linarith
  have hκ_ge : 2 ≤ κ :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ =>
      two_le_sqrt_div_add_sqrt_div (hσμ i) (hσν i)
  refine ⟨hC_pos, hκ_ge, fun t ht => ?_⟩
  have hJt := eq_of_isRiccatiSolution hJ (isRiccatiSolution_riccatiExplicit Q hQμ hQν hσμ hσν) t ht
  have hJOT := gaussianJOT_eq_conj_diagonal hμ hν Q hQμ hQν
  let d : Fin n → ℝ := fun i =>
    Real.sqrt (σμ i * σν i) *
      (Real.tanh ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t) - 1)
  have hdiff : J t - gaussianJOT Sμ Sν =
      (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hJt, riccatiExplicit_def, hJOT, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, d]; ring
  rw [hdiff]
  refine l2OpNorm_conj_diagonal_le Q d (mul_nonneg hC_pos.le (Real.exp_pos _).le) fun i => ?_
  have hsqrt_nn : 0 ≤ Real.sqrt (σμ i * σν i) := Real.sqrt_nonneg _
  have hκ_le : κ ≤ Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i) :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hsup : Real.sqrt (σμ i * σν i) ≤
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j => Real.sqrt (σμ j * σν j)) :=
    Finset.le_sup' (fun j => Real.sqrt (σμ j * σν j)) (Finset.mem_univ i)
  have h1 : |d i| = Real.sqrt (σμ i * σν i) *
      (1 - Real.tanh ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t)) := by
    dsimp [d]
    rw [abs_mul, abs_of_nonneg hsqrt_nn, abs_sub_comm,
      abs_of_pos (sub_pos.mpr (Real.tanh_lt_one _))]
  have hexp_le : Real.exp (-2 * ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t)) ≤
      Real.exp (-2 * κ * t) := Real.exp_le_exp.mpr (by nlinarith)
  rw [h1]
  calc Real.sqrt (σμ i * σν i) *
        (1 - Real.tanh ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t))
      ≤ Real.sqrt (σμ i * σν i) *
          (2 * Real.exp (-2 * ((Real.sqrt (σν i / σμ i) + Real.sqrt (σμ i / σν i)) * t))) :=
        mul_le_mul_of_nonneg_left one_sub_tanh_le_two_exp hsqrt_nn
    _ ≤ Real.sqrt (σμ i * σν i) * (2 * Real.exp (-2 * κ * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hsqrt_nn
    _ = (2 * Real.sqrt (σμ i * σν i)) * Real.exp (-2 * κ * t) := by ring
    _ ≤ C * Real.exp (-2 * κ * t) := by
        dsimp [C]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- For commuting positive definite covariances `Sμ, Sν`, any solution `J` of the Gaussian
`L²`-OCD Riccati ODE converges exponentially to `gaussianJOT Sμ Sν` in spectral norm with
rate `2 κ ≥ 4`. -/
theorem thm_expon_gauss {n : ℕ} [Nonempty (Fin n)]
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμ : Sμ.PosDef) (hν : Sν.PosDef)
    (hcomm : Sμ * Sν = Sν * Sμ) {J : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsRiccatiSolution Sμ Sν J) :
    ∃ C > 0, ∃ κ ≥ 2, ∀ t ≥ 0, ‖J t - gaussianJOT Sμ Sν‖ ≤ C * Real.exp (-2 * κ * t) := by
  obtain ⟨Q, σμ, σν, hQμ, hQν⟩ :=
    exists_simultaneous_orthogonal_diag hμ.isHermitian hν.isHermitian hcomm
  obtain ⟨hC, hκ, hbound⟩ := thm_expon_gauss_explicit hμ hν Q hQμ hQν hJ
  exact ⟨_, hC, _, hκ, hbound⟩

/-- Process-level exponential convergence: for any jointly centered Gaussian `L²`-OCD trajectory
between commuting positive definite covariances initialized independently, `crossCorr P (X t) (Y t)`
converges exponentially to `gaussianJOT Sμ Sν` in spectral norm. -/
theorem thm_expon_gauss_process {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [Nonempty (Fin n)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμ : Sμ.PosDef) (hν : Sν.PosDef)
    (hcomm : Sμ * Sν = Sν * Sμ)
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n}
    (hsol : IsL2OCDSolution P (multivariateGaussian 0 Sμ) (multivariateGaussian 0 Sν) X Y v₁ v₂)
    (hinit : jointLaw P X Y 0 = (multivariateGaussian 0 Sμ).prod (multivariateGaussian 0 Sν))
    (hgauss : ∀ t ≥ 0, IsJointCenteredGaussian P (X t) (Y t) Sμ Sν (crossCorr P (X t) (Y t)))
    (hpsd : ∀ t ≥ 0,
      (Matrix.fromBlocks Sμ (crossCorr P (X t) (Y t))
        (crossCorr P (X t) (Y t))ᵀ Sν).PosSemidef) :
    ∃ C > 0, ∃ κ ≥ 2, ∀ t ≥ 0,
      ‖crossCorr P (X t) (Y t) - gaussianJOT Sμ Sν‖ ≤ C * Real.exp (-2 * κ * t) :=
  thm_expon_gauss hμ hν hcomm (gaussian_l2ocd_riccati hμ hν hsol hinit hgauss hpsd)

end Papers.arxiv_2410_08060
