module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.QuasiperiodicOU

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quasiperiodic Stationary Covariance Series and Lyapunov BVP

This module formalizes the second part of Section 3.1.2 of Ahsan, Dankowicz, and Kuehn
(`arXiv:2404.13429v1`) under standard Lean axioms:

- **Proposition 3.9 (`\label{eq:C0explicittorus}`) & Corollary 3.10**: transversal exponential
  stability `IsTransversallyStable`, uniformly convergent infinite-series stationary initial
  covariance `torusStationaryInitCov` for arbitrary constant `B`, quasiperiodic evolution, and
  asymptotic convergence as `τ → ∞`.
- **Proposition 3.11 (`\label{prop: qp_covar_bv}`) & Point-Transversality Propagation**:
  quasiperiodic Lyapunov PDE `torusLyapunovRHS`, necessity `A = 0` via `torusIntegral`, uniqueness
  of `quasiperiodicCov`, and propagation of `Ω(0)ᵀ C(0, 0) Ω(0) = 0` to all `φ` under
  `UnitAddTorus.IsNonResonantModZ o.ρ`.

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.1.2 (lines 955–1015 of `AhsanDankowiczKuehn.tex`):
  Proposition 3.9 (`\label{eq:C0explicittorus}`, `(977–978)`), Corollary 3.10, Proposition 3.11
  (`\label{prop: qp_covar_bv}`, `(990)`, `(997)`), and `(1008)–(1015)`.

## Formalization notes

None in Section 3.1.2 (`arXiv:2404.13429v1`).
-/

public section

open Filter Set MeasureTheory ProbabilityTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology NNReal ENNReal ContDiff

namespace Papers.arxiv_2404_13429

section Helpers

private noncomputable def matrixPiCLECov (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def matrixEntryCLMCov (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ) i)).comp
    (matrixPiCLECov a b).toContinuousLinearMap

private theorem continuous_matrix_iff_cov {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} :
    Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (matrixEntryCLMCov a b i j).continuous.comp hM,
    fun h ↦ (matrixPiCLECov a b).symm.continuous.comp (continuous_pi fun i ↦ continuous_pi (h i))⟩

private theorem continuous_matrix_mul_cov {X : Type*} [TopologicalSpace X] {a b c : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} {B : X → Matrix (Fin b) (Fin c) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x ↦ A x * B x) := by
  rw [continuous_matrix_iff_cov]; intro i k; simp only [Matrix.mul_apply]
  have := fun j : Fin b ↦
    (continuous_matrix_iff_cov.mp hA i j).mul (continuous_matrix_iff_cov.mp hB j k)
  fun_prop

private theorem continuous_matrix_transpose_cov {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {A : X → Matrix (Fin a) (Fin b) ℝ} (hA : Continuous A) : Continuous (fun x ↦ (A x)ᵀ) :=
  continuous_matrix_iff_cov.mpr fun i j ↦ continuous_matrix_iff_cov.mp hA j i

private theorem intervalIntegral_matrix_apply_cov {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (u v : ℝ) (i : Fin a) (k : Fin b) :
    (∫ s in u..v, φ s) i k = ∫ s in u..v, φ s i k :=
  ((matrixEntryCLMCov a b i k).intervalIntegral_comp_comm (hφ.intervalIntegrable u v)).symm

private theorem hasDerivAt_integral_matrix_cov {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (t : ℝ) : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, φ u) (φ t) t := by
  have hc := (matrixPiCLECov a b).continuous.comp hφ
  have hpi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  refine (((matrixPiCLECov a b).symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv
    ((matrixPiCLECov a b).symm_apply_apply (φ t))).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_def]; ext i j; rw [intervalIntegral_matrix_apply_cov hφ 0 s i j]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ)
      i)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 s)

private theorem hasDerivAt_transpose_rect {a b : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {M' : Matrix (Fin a) (Fin b) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s)ᵀ) M'ᵀ t := by
  let trCLE : Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] Matrix (Fin b) (Fin a) ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := Matrix.transpose, invFun := Matrix.transpose,
        map_add' := fun _ _ ↦ Matrix.transpose_add _ _,
        map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _,
        left_inv := Matrix.transpose_transpose, right_inv := Matrix.transpose_transpose }
  exact trCLE.hasFDerivAt.comp_hasDerivAt t hM

private theorem hasDerivAt_matrix_mul_cov {a b c : ℕ}
    {A : ℝ → Matrix (Fin a) (Fin b) ℝ} {B : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {A' : Matrix (Fin a) (Fin b) ℝ} {B' : Matrix (Fin b) (Fin c) ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  have ha_ij : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := fun i j ↦
    (_root_.hasDerivAt_pi.mp
      ((_root_.hasDerivAt_pi.mp ((matrixPiCLECov a b).hasFDerivAt.comp_hasDerivAt t hA)) i)) j
  have hb_jk : ∀ j k, HasDerivAt (fun s ↦ B s j k) (B' j k) t := fun j k ↦
    (_root_.hasDerivAt_pi.mp
      ((_root_.hasDerivAt_pi.mp ((matrixPiCLECov b c).hasFDerivAt.comp_hasDerivAt t hB)) j)) k
  have hpi : HasDerivAt (fun s (i : Fin a) (k : Fin c) ↦ (A s * B s) i k)
      (fun i k ↦ (A' * B t + A t * B') i k) t :=
    _root_.hasDerivAt_pi.mpr fun i ↦ _root_.hasDerivAt_pi.mpr fun k ↦ by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (ha_ij i j).mul (hb_jk j k)).congr_of_eventuallyEq (.of_forall fun s ↦ by simp)
  exact ((matrixPiCLECov a c).symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv rfl

private theorem norm_transpose_le (a : ℕ) {b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖Mᵀ‖ ≤ (a : ℝ) * ‖M‖ := by
  have hnn : ‖Mᵀ‖₊ ≤ a • ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]; refine Finset.sup_le fun i _ ↦ ?_
    exact (Finset.sum_le_sum fun j _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm M j i).trans_eq
      (by simp)
  simpa [nsmul_eq_mul] using NNReal.coe_le_coe.mpr hnn

private theorem conj_mul {n : ℕ} (A B M : Matrix (Fin n) (Fin n) ℝ) :
    A * (B * M * Bᵀ) * Aᵀ = (A * B) * M * (A * B)ᵀ := by
  simp only [Matrix.transpose_mul, mul_assoc]

private theorem norm_conj_le (n : ℕ) (A M : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * M * Aᵀ‖ ≤ (n : ℝ) * ‖A‖ ^ 2 * ‖M‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_transpose_le n A) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

private theorem exists_torus_norm_bound {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {g : (Fin m → ℝ) → E} (hg_cont : Continuous g) (hg_per : IsZPeriodic g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, ‖g φ‖ ≤ B := by
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_bound_of_continuousOn
    hg_cont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun φ ↦ ?_⟩
  let k : Fin m → ℤ := fun i ↦ ⌊φ i⌋
  have hmem : (φ - fun i ↦ (k i : ℝ)) ∈ K :=
    fun i _ ↦ ⟨Int.fract_nonneg (φ i), (Int.fract_lt_one (φ i)).le⟩
  exact ((congrArg norm (hg_per.sub_int k φ)).symm.trans_le (hB₀ _ hmem)).trans (le_max_left _ _)

private theorem exists_torus_Icc_norm_bound {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {g : (Fin m → ℝ) → ℝ → E} (hg_cont : Continuous (Function.uncurry g))
    (hg_per : ∀ t, IsZPeriodic (fun φ ↦ g φ t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : Fin m → ℝ) (s : ℝ), s ∈ Set.Icc 0 1 → ‖g φ s‖ ≤ B := by
  let K : Set ((Fin m → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1
  obtain ⟨B₀, hB₀⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    isCompact_Icc).exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun φ s hs ↦ ?_⟩
  let k : Fin m → ℤ := fun i ↦ ⌊φ i⌋
  have hmem : (φ - fun i ↦ (k i : ℝ), s) ∈ K :=
    ⟨fun i _ ↦ ⟨Int.fract_nonneg (φ i), (Int.fract_lt_one (φ i)).le⟩, hs⟩
  exact ((congrArg norm ((hg_per s).sub_int k φ).symm).trans_le (hB₀ _ hmem)).trans
    (le_max_left _ _)

end Helpers

/-! ### Part 1: Proposition 3.9 & Corollary 3.10 — Stationary Series and Convergence -/

namespace NormallyHyperbolicTorus

variable {n m p : ℕ} (o : NormallyHyperbolicTorus n m)

/-- Transversal exponential stability `(957)–(959)` of a normally hyperbolic quasiperiodic torus. -/
def IsTransversallyStable : Prop :=
  ∃ M > 0, ∃ τ_tr > 0, ∀ (ψ : Fin m → ℝ) (k : ℕ),
    ‖o.fundMat ψ k - o.nablaMat (ψ + (k : ℝ) • o.ρ) 0 * (o.omegaMat ψ)ᵀ‖ ≤
      M * Real.exp (-(k : ℝ) / τ_tr)

/-- Explicit definition of `NormallyHyperbolicTorus.IsTransversallyStable`. -/
theorem isTransversallyStable_def :
    o.IsTransversallyStable ↔ ∃ M > 0, ∃ τ_tr > 0, ∀ (ψ : Fin m → ℝ) (k : ℕ),
      ‖o.fundMat ψ k - o.nablaMat (ψ + (k : ℝ) • o.ρ) 0 * (o.omegaMat ψ)ᵀ‖ ≤
        M * Real.exp (-(k : ℝ) / τ_tr) := by rfl

/-- Multi-period projected fundamental matrix identity
`Q(ψ + k • ρ, 0) X(ψ, k) = X(ψ, k) - ∇(ψ + k • ρ, 0) Ω(ψ)ᵀ`. -/
theorem projZero_add_mul_fundMat_natCast (ψ : Fin m → ℝ) (k : ℕ) :
    o.projZero (ψ + (k : ℝ) • o.ρ) * o.fundMat ψ k =
      o.fundMat ψ k - o.nablaMat (ψ + (k : ℝ) • o.ρ) 0 * (o.omegaMat ψ)ᵀ := by
  have hnabla : o.fundMat ψ k * o.nablaMat ψ 0 = o.nablaMat (ψ + (k : ℝ) • o.ρ) 0 := by
    rw [o.fundMat_mul_nablaMat_zero]
    induction k generalizing ψ with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, o.nablaMat_add_one, ih (ψ + o.ρ)]
      congr 1; ext j; simp [add_smul]; ring
  have hQ : o.projZero (ψ + (k : ℝ) • o.ρ) = o.proj ψ k := by
    simpa using (o.proj_natCast_add ψ k 0).symm
  rw [hQ, ← o.fundMat_mul_projZero ψ k, o.projZero_def, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, hnabla]

private noncomputable def statTerm (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) *
    o.torusNoiseGram F (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) *
    (o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ))ᵀ * (o.projZero ψ)ᵀ

private theorem norm_statTerm_le (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F) :
    ∃ (C_0 r : ℝ), 0 ≤ C_0 ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (k : ℕ) (ψ : Fin m → ℝ), ‖o.statTerm F ψ k‖ ≤ C_0 * r ^ k := by
  obtain ⟨M, _, τ_tr, hτ, hbd⟩ := hst
  obtain ⟨M_I, hMI, hI⟩ := exists_torus_norm_bound
    (o.continuous_torusNoiseGram hF) (o.isZPeriodic_torusNoiseGram F)
  let r : ℝ := Real.exp (-2 / τ_tr)
  refine ⟨(n : ℝ) * M ^ 2 * M_I * r, r, by positivity, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (a := (-2 : ℝ)) (by norm_num) hτ), fun k ψ ↦ ?_⟩
  let φ := ψ - ((k + 1 : ℕ) : ℝ) • o.ρ
  have hφ : φ + ((k + 1 : ℕ) : ℝ) • o.ρ = ψ := sub_add_cancel _ _
  let QXk := o.projZero ψ * o.fundMat φ (k + 1 : ℕ)
  have hQXk : ‖QXk‖ ≤ M * Real.exp (-((k + 1 : ℕ) : ℝ) / τ_tr) := by
    have h1 := hbd φ (k + 1)
    rwa [← o.projZero_add_mul_fundMat_natCast, hφ] at h1
  have hexp : (Real.exp (-((k + 1 : ℕ) : ℝ) / τ_tr)) ^ 2 = r * r ^ k := by
    rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [show o.statTerm F ψ k = QXk * o.torusNoiseGram F φ * QXkᵀ by
    simp only [statTerm, QXk, φ, Matrix.transpose_mul, mul_assoc]]
  exact (norm_conj_le n QXk (o.torusNoiseGram F φ)).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQXk 2)
      (Nat.cast_nonneg n)) (hI φ) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [mul_pow, hexp]; ring))

/-- Summability of the infinite series in `\label{eq:C0explicittorus}` under
`IsTransversallyStable`. -/
theorem summable_torusStationarySeries (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (ψ : Fin m → ℝ) :
    Summable fun k : ℕ ↦
      o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) *
        o.torusNoiseGram F (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) *
        (o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ))ᵀ * (o.projZero ψ)ᵀ := by
  obtain ⟨C_0, r, _, hr0, hr1, hbd⟩ := o.norm_statTerm_le hst hF
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C_0) (hbd · ψ)

/-- Explicit stationary initial covariance `\label{eq:C0explicittorus}` (`(968)–(969)`). -/
noncomputable def torusStationaryInitCov
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.T • (∑' k : ℕ,
      o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) *
        o.torusNoiseGram F (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) *
        (o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ))ᵀ * (o.projZero ψ)ᵀ) +
    o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ

/-- Explicit definition of `NormallyHyperbolicTorus.torusStationaryInitCov`. -/
theorem torusStationaryInitCov_def
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) :
    o.torusStationaryInitCov F B ψ =
      o.T • (∑' k : ℕ,
          o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) *
            o.torusNoiseGram F (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) *
            (o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ))ᵀ * (o.projZero ψ)ᵀ) +
        o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ := by rfl

private theorem continuous_nablaMat_zero : Continuous (fun ψ : Fin m → ℝ ↦ o.nablaMat ψ 0) := by
  refine continuous_matrix_iff_cov.mpr fun r idx ↦ Fin.cases ?_ ?_ idx
  · simp only [o.nablaMat_apply, o.tangentVec_zero]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).continuous.comp
      (o.contDiff_derivTime_uncurry.continuous.comp (continuous_id.prodMk continuous_const))
  · intro i
    simp only [o.nablaMat_apply, o.tangentVec_succ]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) r).continuous.comp
      ((o.contDiff_derivPhase_uncurry i).continuous.comp
        (continuous_id.prodMk continuous_const))

/-- Continuity of `o.torusStationaryInitCov F B` on `Fin m → ℝ` under `IsTransversallyStable`. -/
theorem continuous_torusStationaryInitCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Continuous (o.torusStationaryInitCov F B) := by
  obtain ⟨C_0, r, _, hr0, hr1, hbd⟩ := o.norm_statTerm_le hst hF
  have hQ_c : Continuous o.projZero := o.contDiff_projZero.continuous
  have hI_c : Continuous (o.torusNoiseGram F) := o.continuous_torusNoiseGram hF
  have hterm_c : ∀ k : ℕ, Continuous (fun ψ ↦ o.statTerm F ψ k) := fun k ↦ by
    have hshift : Continuous fun ψ : Fin m → ℝ ↦ ψ - ((k + 1 : ℕ) : ℝ) • o.ρ :=
      continuous_id.sub continuous_const
    have hX : Continuous fun ψ : Fin m → ℝ ↦
        o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) :=
      o.contDiff_fundMat_uncurry.continuous.comp (hshift.prodMk continuous_const)
    exact continuous_matrix_mul_cov
      (continuous_matrix_mul_cov
        (continuous_matrix_mul_cov (continuous_matrix_mul_cov hQ_c hX) (hI_c.comp hshift))
        (continuous_matrix_transpose_cov hX))
      (continuous_matrix_transpose_cov hQ_c)
  have hsum_c : Continuous (fun ψ ↦ ∑' k : ℕ, o.statTerm F ψ k) :=
    continuous_tsum hterm_c ((summable_geometric_of_lt_one hr0 hr1).mul_left C_0) hbd
  change Continuous (fun ψ ↦ o.T • (∑' k : ℕ, o.statTerm F ψ k) +
    o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ)
  exact (hsum_c.const_smul o.T).add (continuous_matrix_mul_cov
    (continuous_matrix_mul_cov o.continuous_nablaMat_zero continuous_const)
    (continuous_matrix_transpose_cov o.continuous_nablaMat_zero))

/-- `ℤ^m`-periodicity of `o.torusStationaryInitCov F B`. -/
theorem isZPeriodic_torusStationaryInitCov
    (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsZPeriodic (o.torusStationaryInitCov F B) := fun z ψ ↦ by
  simp only [torusStationaryInitCov_def, o.isZPeriodic_projZero z ψ, o.isZPeriodic_nablaMat 0 z ψ]
  congr 2; refine tsum_congr fun k ↦ ?_
  have hsh : ψ + (fun i ↦ (z i : ℝ)) - ((k + 1 : ℕ) : ℝ) • o.ρ =
      (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) + fun i ↦ (z i : ℝ) := by ext i; simp; ring
  have hX := o.isZPeriodic_fundMat ((k + 1 : ℕ) : ℝ) z (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ)
  have hI := o.isZPeriodic_torusNoiseGram F z (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ)
  dsimp at hX hI; rw [hsh, hX, hI]

/-- Transversality projection constraint `Ω(ψ)ᵀ C(ψ, 0) Ω(ψ) = B` (Proposition 3.9). -/
theorem omegaMat_transpose_mul_torusStationaryInitCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) :
    (o.omegaMat ψ)ᵀ * o.torusStationaryInitCov F B ψ * o.omegaMat ψ = B := by
  have hΩQ : (o.omegaMat ψ)ᵀ * o.projZero ψ = 0 := by
    rw [o.projZero_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      o.omegaMat_transpose_mul_nablaMat_zero, Matrix.one_mul, sub_self]
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (o.omegaMat ψ)ᵀ * M * o.omegaMat ψ
        map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul],
        map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hsum : Summable (o.statTerm F ψ) := o.summable_torusStationarySeries hst hF ψ
  have htsum : L (∑' k : ℕ, o.statTerm F ψ k) = 0 := by
    rw [← (L.hasSum hsum.hasSum).tsum_eq]
    have h0 (k : ℕ) : L (o.statTerm F ψ k) = 0 := by
      dsimp [L, statTerm]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (o.omegaMat ψ)ᵀ, hΩQ, Matrix.zero_mul]
    simp only [h0, tsum_zero]
  change L (o.T • (∑' k : ℕ, o.statTerm F ψ k) + o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ) = B
  rw [map_add, map_smul, htsum, smul_zero, zero_add]
  change (o.omegaMat ψ)ᵀ * (o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ) * o.omegaMat ψ = B
  have hnablat : (o.nablaMat ψ 0)ᵀ * o.omegaMat ψ = 1 := by
    have h := congrArg Matrix.transpose (o.omegaMat_transpose_mul_nablaMat_zero ψ)
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  calc (o.omegaMat ψ)ᵀ * (o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ) * o.omegaMat ψ
      = ((o.omegaMat ψ)ᵀ * o.nablaMat ψ 0) * B * ((o.nablaMat ψ 0)ᵀ * o.omegaMat ψ) := by
        simp only [Matrix.mul_assoc]
    _ = B := by rw [o.omegaMat_transpose_mul_nablaMat_zero, hnablat, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation shift identity `(977)–(978)` for `torusStationaryInitCov`:
`X(ψ, 1) C(ψ, 0) X(ψ, 1)ᵀ = C(ψ + ρ, 0) - T Q(ψ + ρ, 0) X(ψ, 1) 𝓘(ψ) X(ψ, 1)ᵀ Q(ψ + ρ, 0)ᵀ`. -/
theorem fundMat_one_mul_torusStationaryInitCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) :
    o.fundMat ψ 1 * o.torusStationaryInitCov F B ψ * (o.fundMat ψ 1)ᵀ =
      o.torusStationaryInitCov F B (ψ + o.ρ) -
        o.T • (o.projZero (ψ + o.ρ) * o.fundMat ψ 1 * o.torusNoiseGram F ψ *
          (o.fundMat ψ 1)ᵀ * (o.projZero (ψ + o.ρ))ᵀ) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ o.fundMat ψ 1 * M * (o.fundMat ψ 1)ᵀ
        map_add' := fun _ _ ↦ by simp [mul_add, add_mul],
        map_smul' := fun r M ↦ by simp }
  have hXQ : o.fundMat ψ 1 * o.projZero ψ = o.projZero (ψ + o.ρ) * o.fundMat ψ 1 := by
    simpa [add_sub_cancel_right] using o.fundMat_sub_mul_projZero (ψ + o.ρ)
  have hXnabla : o.fundMat ψ 1 * o.nablaMat ψ 0 = o.nablaMat (ψ + o.ρ) 0 := by
    rw [o.fundMat_mul_nablaMat_zero, show (1 : ℝ) = 0 + 1 by ring, o.nablaMat_add_one]
  have hB_term : L (o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ) =
      o.nablaMat (ψ + o.ρ) 0 * B * (o.nablaMat (ψ + o.ρ) 0)ᵀ := by
    change o.fundMat ψ 1 * (o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ) * (o.fundMat ψ 1)ᵀ = _
    calc o.fundMat ψ 1 * (o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ) * (o.fundMat ψ 1)ᵀ
        = (o.fundMat ψ 1 * o.nablaMat ψ 0) * B * (o.fundMat ψ 1 * o.nablaMat ψ 0)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hXnabla]
  have hterm (k : ℕ) : L (o.statTerm F ψ k) = o.statTerm F (ψ + o.ρ) (k + 1) := by
    have hsh : ψ - ((k + 1 : ℕ) : ℝ) • o.ρ = (ψ + o.ρ) - ((k + 2 : ℕ) : ℝ) • o.ρ := by
      ext i; simp [add_smul]; ring
    have hcoc : o.fundMat ψ 1 * o.fundMat ((ψ + o.ρ) - ((k + 2 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) =
        o.fundMat ((ψ + o.ρ) - ((k + 2 : ℕ) : ℝ) • o.ρ) (k + 2 : ℕ) := by
      let φ := (ψ + o.ρ) - ((k + 2 : ℕ) : ℝ) • o.ρ
      have hφ : φ + ((k + 1 : ℕ) : ℝ) • o.ρ = ψ := by dsimp [φ]; rw [← hsh, sub_add_cancel]
      have h1 := o.fundMat_natCast_add φ (k + 1) 1
      rw [hφ, show ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) by push_cast; ring] at h1
      exact h1.symm
    have hprod : o.fundMat ψ 1 *
          (o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ)) =
        o.projZero (ψ + o.ρ) * o.fundMat ((ψ + o.ρ) - ((k + 2 : ℕ) : ℝ) • o.ρ) (k + 2 : ℕ) := by
      rw [← Matrix.mul_assoc, hXQ, Matrix.mul_assoc, hsh, hcoc]
    change o.fundMat ψ 1 * (o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) *
      o.torusNoiseGram F (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) *
      (o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ))ᵀ * (o.projZero ψ)ᵀ) *
      (o.fundMat ψ 1)ᵀ = o.statTerm F (ψ + o.ρ) (k + 1)
    rw [show o.fundMat ψ 1 * (o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ) *
          o.torusNoiseGram F (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) *
          (o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ))ᵀ * (o.projZero ψ)ᵀ) *
          (o.fundMat ψ 1)ᵀ =
        (o.fundMat ψ 1 * (o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ))) *
          o.torusNoiseGram F (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) *
          (o.fundMat ψ 1 * (o.projZero ψ * o.fundMat (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (k + 1 : ℕ)))ᵀ by
        simp only [Matrix.transpose_mul, mul_assoc], hprod, hsh]
    simp only [statTerm, Matrix.transpose_mul, mul_assoc]
  have hsum : Summable (o.statTerm F ψ) := o.summable_torusStationarySeries hst hF ψ
  have hsum_ρ : Summable (o.statTerm F (ψ + o.ρ)) :=
    o.summable_torusStationarySeries hst hF (ψ + o.ρ)
  have hk0 : o.statTerm F (ψ + o.ρ) 0 =
      o.projZero (ψ + o.ρ) * o.fundMat ψ 1 * o.torusNoiseGram F ψ *
        (o.fundMat ψ 1)ᵀ * (o.projZero (ψ + o.ρ))ᵀ := by simp [statTerm]
  change L (o.T • (∑' k : ℕ, o.statTerm F ψ k) + o.nablaMat ψ 0 * B * (o.nablaMat ψ 0)ᵀ) =
    o.T • (∑' k : ℕ, o.statTerm F (ψ + o.ρ) k) +
      o.nablaMat (ψ + o.ρ) 0 * B * (o.nablaMat (ψ + o.ρ) 0)ᵀ -
      o.T • (o.projZero (ψ + o.ρ) * o.fundMat ψ 1 * o.torusNoiseGram F ψ *
        (o.fundMat ψ 1)ᵀ * (o.projZero (ψ + o.ρ))ᵀ)
  rw [map_add, map_smul, hB_term, ← (L.hasSum hsum.hasSum).tsum_eq]
  simp_rw [hterm]
  rw [hsum_ρ.tsum_eq_zero_add, hk0, smul_add]
  abel

/-- Unit-time shift `C(ψ, 1) = C(ψ + ρ, 0)` for `torusStationaryInitCov`. -/
theorem torusCovEvol_torusStationaryInitCov_one (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) :
    o.torusCovEvol F (o.torusStationaryInitCov F B) ψ 1 =
      o.torusStationaryInitCov F B (ψ + o.ρ) := by
  have h1 := o.torusCovEvol_natCast_succ hF (o.torusStationaryInitCov F B) ψ 0
  simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, zero_smul, add_zero, torusCovEvol_zero]
    at h1
  have hQ1 : o.proj ψ 1 = o.projZero (ψ + o.ρ) := by simpa using o.proj_add_one ψ 0
  rw [h1, hQ1, o.fundMat_one_mul_torusStationaryInitCov hst hF B ψ, sub_add_cancel]

/-- Quasiperiodicity `C(ψ, τ + 1) = C(ψ + ρ, τ)` for `torusCovEvol` initialized at
`torusStationaryInitCov`. -/
theorem torusCovEvol_torusStationaryInitCov_add_one (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) (τ : ℝ) :
    o.torusCovEvol F (o.torusStationaryInitCov F B) ψ (τ + 1) =
      o.torusCovEvol F (o.torusStationaryInitCov F B) (ψ + o.ρ) τ := by
  have h1 := o.torusCovEvol_add_one hF (o.torusStationaryInitCov F B) ψ τ
  have h1' : o.torusCovEvol F (o.torusStationaryInitCov F B) ψ 1 =
      o.torusStationaryInitCov F B (ψ + o.ρ) :=
    o.torusCovEvol_torusStationaryInitCov_one hst hF B ψ
  rw [h1]; nth_rw 1 [torusCovEvol_def]; rw [h1', ← torusCovEvol_def]

/-- Discrete quasiperiodicity `C(ψ, k) = C(ψ + k • ρ, 0)` for all `k : ℕ` (Proposition 3.9). -/
theorem torusCovEvol_torusStationaryInitCov_natCast (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) (k : ℕ) :
    o.torusCovEvol F (o.torusStationaryInitCov F B) ψ (k : ℕ) =
      o.torusStationaryInitCov F B (ψ + (k : ℝ) • o.ρ) := by
  induction k generalizing ψ with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, o.torusCovEvol_torusStationaryInitCov_add_one hst hF B ψ k, ih (ψ + o.ρ)]
    congr 1; ext j; simp [add_smul]; ring

/-- **Proposition 3.9 (`\label{eq:C0explicittorus}`, line 962)**: for any constant matrix `B`,
there exists a continuous `ℤ^m`-periodic initial covariance `C₀` with `Ω(ψ)ᵀ C₀(ψ) Ω(ψ) = B` such
that `C(ψ, k) = C₀(ψ + k • ρ)` for all `k : ℕ` and `C(ψ, τ + 1) = C(ψ + ρ, τ)` for all `τ`. -/
theorem exists_torus_stationary_initCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∃ C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      Continuous C₀ ∧ IsZPeriodic C₀ ∧
        (∀ ψ, (o.omegaMat ψ)ᵀ * C₀ ψ * o.omegaMat ψ = B) ∧
        (∀ (ψ : Fin m → ℝ) (k : ℕ), o.torusCovEvol F C₀ ψ k = C₀ (ψ + (k : ℝ) • o.ρ)) ∧
        ∀ (ψ : Fin m → ℝ) (τ : ℝ),
          o.torusCovEvol F C₀ ψ (τ + 1) = o.torusCovEvol F C₀ (ψ + o.ρ) τ :=
  ⟨o.torusStationaryInitCov F B, o.continuous_torusStationaryInitCov hst hF B,
    o.isZPeriodic_torusStationaryInitCov F B,
    o.omegaMat_transpose_mul_torusStationaryInitCov hst hF B,
    o.torusCovEvol_torusStationaryInitCov_natCast hst hF B,
    o.torusCovEvol_torusStationaryInitCov_add_one hst hF B⟩

private theorem norm_fundMat_conj_le_of_omegaMat_eq_zero (hst : o.IsTransversallyStable)
    {B_Δ : ℝ} (hB_Δ : 0 ≤ B_Δ) :
    ∃ (C_tot τ_tr : ℝ), 0 ≤ C_tot ∧ 0 < τ_tr ∧
      ∀ (φ : Fin m → ℝ) (Δ : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ),
        0 ≤ τ → ‖Δ‖ ≤ B_Δ → (o.omegaMat φ)ᵀ * Δ * o.omegaMat φ = 0 →
        ‖o.fundMat φ τ * Δ * (o.fundMat φ τ)ᵀ‖ ≤ C_tot * Real.exp (-(⌊τ⌋₊ : ℝ) / τ_tr) := by
  obtain ⟨M, _, τ_tr, hτ, hbd⟩ := hst
  obtain ⟨B_X, hBX, hX_le⟩ :=
    exists_torus_Icc_norm_bound o.contDiff_fundMat_uncurry.continuous o.isZPeriodic_fundMat
  obtain ⟨B_nabla, hBnabla, hnabla_le⟩ :=
    exists_torus_norm_bound o.continuous_nablaMat_zero (o.isZPeriodic_nablaMat 0)
  obtain ⟨B_Ω, hBΩ, hΩ_le⟩ :=
    exists_torus_norm_bound o.contDiff_omegaMat.continuous o.isZPeriodic_omegaMat
  let B_P : ℝ := (n : ℝ) * B_nabla * B_Ω
  have hBP_nonneg : 0 ≤ B_P := by positivity
  let C_1 : ℝ := (n : ℝ) * M ^ 2 * B_Δ + M * ((n : ℝ) * B_P + (n : ℝ) * B_P) * B_Δ
  refine ⟨(n : ℝ) * B_X ^ 2 * C_1, τ_tr, by positivity, hτ, fun φ Δ τ hτ0 hΔ_le hΔ0 ↦ ?_⟩
  let k : ℕ := ⌊τ⌋₊; let s : ℝ := τ - k
  have hXs : ‖o.fundMat (φ + (k : ℝ) • o.ρ) s‖ ≤ B_X := hX_le _ s
    ⟨sub_nonneg.mpr (Nat.floor_le hτ0), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one τ).le⟩
  let P_k := o.nablaMat (φ + (k : ℝ) • o.ρ) 0 * (o.omegaMat φ)ᵀ
  let R_k := o.fundMat φ k - P_k
  have hRk : ‖R_k‖ ≤ M * Real.exp (-(k : ℝ) / τ_tr) := hbd φ k
  have hRkt : ‖R_kᵀ‖ ≤ (n : ℝ) * (M * Real.exp (-(k : ℝ) / τ_tr)) :=
    (norm_transpose_le n R_k).trans (mul_le_mul_of_nonneg_left hRk (Nat.cast_nonneg n))
  have hPk : ‖P_k‖ ≤ B_P := by
    have h1 := hnabla_le (φ + (k : ℝ) • o.ρ)
    have h2 : ‖(o.omegaMat φ)ᵀ‖ ≤ (n : ℝ) * B_Ω :=
      (norm_transpose_le n (o.omegaMat φ)).trans
        (mul_le_mul_of_nonneg_left (hΩ_le φ) (Nat.cast_nonneg _))
    exact (Matrix.linfty_opNorm_mul (o.nablaMat (φ + (k : ℝ) • o.ρ) 0) (o.omegaMat φ)ᵀ).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) hBnabla).trans_eq (by dsimp [B_P]; ring))
  have hPkt : ‖P_kᵀ‖ ≤ (n : ℝ) * B_P :=
    (norm_transpose_le n P_k).trans (mul_le_mul_of_nonneg_left hPk (Nat.cast_nonneg n))
  have hPk_zero : P_k * Δ * P_kᵀ = 0 := by
    dsimp [P_k]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc o.nablaMat (φ + (k : ℝ) • o.ρ) 0 * (o.omegaMat φ)ᵀ * Δ *
            (o.omegaMat φ * (o.nablaMat (φ + (k : ℝ) • o.ρ) 0)ᵀ)
        = o.nablaMat (φ + (k : ℝ) • o.ρ) 0 * ((o.omegaMat φ)ᵀ * Δ * o.omegaMat φ) *
            (o.nablaMat (φ + (k : ℝ) • o.ρ) 0)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hΔ0, Matrix.mul_zero, Matrix.zero_mul]
  have hexp_le : Real.exp (-(k : ℝ) / τ_tr) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k))
      hτ.le)
  have hconj_k : ‖o.fundMat φ k * Δ * (o.fundMat φ k)ᵀ‖ ≤ C_1 * Real.exp (-(k : ℝ) / τ_tr) := by
    rw [show o.fundMat φ k * Δ * (o.fundMat φ k)ᵀ =
        (R_k * Δ * R_kᵀ + R_k * Δ * P_kᵀ) + P_k * Δ * R_kᵀ
      by rw [show o.fundMat φ k = R_k + P_k from (sub_add_cancel _ _).symm, Matrix.transpose_add]
         simp only [add_mul, mul_add, hPk_zero, add_zero]; abel]
    have h1 : ‖R_k * Δ * R_kᵀ‖ ≤ (n : ℝ) * M ^ 2 * B_Δ * Real.exp (-(k : ℝ) / τ_tr) := by
      have hsq_le : Real.exp (-(k : ℝ) / τ_tr) ^ 2 ≤ Real.exp (-(k : ℝ) / τ_tr) := by
        rw [sq]; simpa using mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      calc ‖R_k * Δ * R_kᵀ‖
          ≤ (n : ℝ) * ‖R_k‖ ^ 2 * ‖Δ‖ := norm_conj_le n R_k Δ
        _ ≤ (n : ℝ) * (M * Real.exp (-(k : ℝ) / τ_tr)) ^ 2 * B_Δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hRk 2)
              (Nat.cast_nonneg n)) hΔ_le (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * M ^ 2 * B_Δ * Real.exp (-(k : ℝ) / τ_tr) ^ 2 := by ring
        _ ≤ (n : ℝ) * M ^ 2 * B_Δ * Real.exp (-(k : ℝ) / τ_tr) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h2 : ‖R_k * Δ * P_kᵀ‖ ≤ M * ((n : ℝ) * B_P) * B_Δ * Real.exp (-(k : ℝ) / τ_tr) :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        ((mul_le_mul (mul_le_mul hRk hΔ_le (norm_nonneg _) (by positivity)) hPkt
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h3 : ‖P_k * Δ * R_kᵀ‖ ≤ M * ((n : ℝ) * B_P) * B_Δ * Real.exp (-(k : ℝ) / τ_tr) :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        ((mul_le_mul (mul_le_mul hPk hΔ_le (norm_nonneg _) hBP_nonneg) hRkt
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [C_1]; ring))
  rw [show o.fundMat φ τ * Δ * (o.fundMat φ τ)ᵀ =
      o.fundMat (φ + (k : ℝ) • o.ρ) s * (o.fundMat φ k * Δ * (o.fundMat φ k)ᵀ) *
        (o.fundMat (φ + (k : ℝ) • o.ρ) s)ᵀ by
    rw [show τ = (k : ℝ) + s from (add_sub_cancel (k : ℝ) τ).symm, o.fundMat_natCast_add, conj_mul]]
  exact (norm_conj_le n (o.fundMat (φ + (k : ℝ) • o.ρ) s) _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXs 2)
      (Nat.cast_nonneg n)) hconj_k (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- **Corollary 3.10** (lines 982–984): if `Ω(ψ)ᵀ C₀(ψ) Ω(ψ) = B`, then
`torusCovEvol F C₀ ψ τ - torusCovEvol F (torusStationaryInitCov F B) ψ τ → 0` as `τ → ∞`. -/
theorem tendsto_torusCovEvol_sub_stationaryInitCov (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    {C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {ψ : Fin m → ℝ}
    (hB : (o.omegaMat ψ)ᵀ * C₀ ψ * o.omegaMat ψ = B) :
    Tendsto (fun τ : ℝ ↦
        o.torusCovEvol F C₀ ψ τ - o.torusCovEvol F (o.torusStationaryInitCov F B) ψ τ)
      atTop (𝓝 0) := by
  let Δ := C₀ ψ - o.torusStationaryInitCov F B ψ
  have hΔ0 : (o.omegaMat ψ)ᵀ * Δ * o.omegaMat ψ = 0 := by
    dsimp [Δ]; rw [Matrix.mul_sub, Matrix.sub_mul, hB,
      o.omegaMat_transpose_mul_torusStationaryInitCov hst hF B ψ, sub_self]
  obtain ⟨C_tot, τ_tr, _, hτ, hbd⟩ :=
    o.norm_fundMat_conj_le_of_omegaMat_eq_zero hst (norm_nonneg Δ)
  have hexp_lim : Tendsto (fun τ : ℝ ↦ C_tot * Real.exp (-(⌊τ⌋₊ : ℝ) / τ_tr)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (one_div_pos.mpr hτ)) tendsto_natCast_atTop_atTop)).comp
      (tendsto_nat_floor_atTop (α := ℝ))).const_mul C_tot
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm] using h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ hexp_lim)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with τ hτ0
  rw [Real.norm_of_nonneg (norm_nonneg _),
    show o.torusCovEvol F C₀ ψ τ - o.torusCovEvol F (o.torusStationaryInitCov F B) ψ τ =
      o.fundMat ψ τ * Δ * (o.fundMat ψ τ)ᵀ by
      simp only [Δ, torusCovEvol_def, mul_sub, sub_mul]; abel]
  exact hbd ψ Δ τ hτ0 le_rfl hΔ0

/-! ### Part 2: Proposition 3.11 & Point-Transversality Propagation (`(986)–(1015)`) -/

/-- Unique quasiperiodic covariance `C_qper` (Proposition 3.11, line 988). -/
noncomputable def quasiperiodicCov (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.torusCovEvol F (o.torusStationaryInitCov F 0) ψ τ

/-- Explicit definition of `NormallyHyperbolicTorus.quasiperiodicCov`. -/
theorem quasiperiodicCov_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (ψ : Fin m → ℝ) (τ : ℝ) :
    o.quasiperiodicCov F ψ τ = o.torusCovEvol F (o.torusStationaryInitCov F 0) ψ τ := by rfl

/-- Quasiperiodicity `C_qper(ψ, τ + 1) = C_qper(ψ + ρ, τ)`. -/
theorem quasiperiodicCov_add_one (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (ψ : Fin m → ℝ) (τ : ℝ) :
    o.quasiperiodicCov F ψ (τ + 1) = o.quasiperiodicCov F (ψ + o.ρ) τ :=
  o.torusCovEvol_torusStationaryInitCov_add_one hst hF 0 ψ τ

/-- Transversality `Ω(ψ)ᵀ C_qper(ψ, 0) Ω(ψ) = 0`. -/
theorem omegaMat_transpose_mul_quasiperiodicCov_zero (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    (ψ : Fin m → ℝ) :
    (o.omegaMat ψ)ᵀ * o.quasiperiodicCov F ψ 0 * o.omegaMat ψ = 0 := by
  rw [quasiperiodicCov_def, torusCovEvol_zero]
  exact o.omegaMat_transpose_mul_torusStationaryInitCov hst hF 0 ψ

/-- Right-hand side of the quasiperiodic Lyapunov differential equation `(990)`. -/
noncomputable def torusLyapunovRHS (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) (t : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  o.varCoeff ψ t * C + C * (o.varCoeff ψ t)ᵀ +
    o.T • (o.proj ψ t * F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ +
      o.nablaMat ψ t * A * (o.nablaMat ψ t)ᵀ)

/-- Explicit definition of `NormallyHyperbolicTorus.torusLyapunovRHS`. -/
theorem torusLyapunovRHS_def (F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ψ : Fin m → ℝ) (t : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    o.torusLyapunovRHS F A ψ t C =
      o.varCoeff ψ t * C + C * (o.varCoeff ψ t)ᵀ +
        o.T • (o.proj ψ t * F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ +
          o.nablaMat ψ t * A * (o.nablaMat ψ t)ᵀ) := by rfl

/-- Time derivative of `o.torusCovEvol F C₀ ψ` solves the `A = 0` quasiperiodic Lyapunov ODE. -/
theorem hasDerivAt_torusCovEvol {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    (hF : Continuous F) (C₀ : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ψ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.torusCovEvol F C₀ ψ)
      (o.torusLyapunovRHS F 0 ψ t (o.torusCovEvol F C₀ ψ t)) t := by
  let g (s : ℝ) := o.torusNoiseG F ψ s * (o.torusNoiseG F ψ s)ᵀ
  have hg : Continuous g := continuous_matrix_mul_cov (o.continuous_torusNoiseG hF ψ)
    (continuous_matrix_transpose_cov (o.continuous_torusNoiseG hF ψ))
  let Ct (s : ℝ) := C₀ ψ + o.T • (o.projZero ψ * (∫ u in (0 : ℝ)..s, g u) * (o.projZero ψ)ᵀ)
  have hcov_eq : o.torusCovEvol F C₀ ψ = fun s ↦ (o.fundMat ψ s * Ct s) * (o.fundMat ψ s)ᵀ := by
    ext s i j
    have hQX := o.fundMat_mul_projZero ψ s
    have hQXt : (o.fundMat ψ s)ᵀ * (o.proj ψ s)ᵀ = (o.projZero ψ)ᵀ * (o.fundMat ψ s)ᵀ := by
      rw [← Matrix.transpose_mul, ← hQX, Matrix.transpose_mul]
    have hmat : o.torusCovEvol F C₀ ψ s = (o.fundMat ψ s * Ct s) * (o.fundMat ψ s)ᵀ := by
      rw [torusCovEvol_def, ← hQX,
        show (o.fundMat ψ s * o.projZero ψ * ∫ (u : ℝ) in 0..s, g u) *
            (o.fundMat ψ s)ᵀ * (o.proj ψ s)ᵀ =
          o.fundMat ψ s * (o.projZero ψ * (∫ (u : ℝ) in 0..s, g u) *
            ((o.fundMat ψ s)ᵀ * (o.proj ψ s)ᵀ)) by simp only [g, mul_assoc], hQXt]
      simp only [Ct, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    exact congrFun (congrFun hmat i) j
  have hCt_d : HasDerivAt Ct (o.T • (o.projZero ψ * g t * (o.projZero ψ)ᵀ)) t :=
    ((((hasDerivAt_integral_matrix_cov hg t).const_mul (o.projZero ψ)).mul_const
      (o.projZero ψ)ᵀ).const_smul o.T).const_add (C₀ ψ)
  rw [hcov_eq]
  refine (((o.hasDerivAt_fundMat ψ t).mul hCt_d).mul
    (hasDerivAt_transpose_mat (o.hasDerivAt_fundMat ψ t))).congr_deriv ?_
  have hXG : o.fundMat ψ t * o.torusNoiseG F ψ t = F (o.γ ψ t) := by
    rw [o.torusNoiseG_def, ← Matrix.mul_assoc, o.fundMat_mul_inv, Matrix.one_mul]
  have hnoise : o.fundMat ψ t * (o.T • (o.projZero ψ * g t * (o.projZero ψ)ᵀ)) *
      (o.fundMat ψ t)ᵀ =
      o.T • (o.proj ψ t * F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    calc o.fundMat ψ t * (o.projZero ψ * g t * (o.projZero ψ)ᵀ) * (o.fundMat ψ t)ᵀ
        = ((o.fundMat ψ t * o.projZero ψ) * o.torusNoiseG F ψ t) *
            ((o.fundMat ψ t * o.projZero ψ) * o.torusNoiseG F ψ t)ᵀ := by
          dsimp only [g]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [o.fundMat_mul_projZero ψ t, Matrix.mul_assoc (o.proj ψ t), hXG]
        simp [Matrix.mul_assoc]
  rw [torusLyapunovRHS_def, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← hnoise]
  simp only [Pi.mul_apply, Matrix.transpose_mul, add_mul, Matrix.mul_assoc]; abel

/-- Adjoint quadratic rate identity `(997)`:
`d/dt (Λ(ψ, t)ᵀ C(ψ, t) Λ(ψ, t)) = T • A` for any solution `C` of `(990)`. -/
theorem hasDerivAt_lambdaMat_transpose_mul_of_torusLyapunov
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {ψ : Fin m → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hC : HasDerivAt C (o.torusLyapunovRHS F A ψ t (C t)) t) :
    HasDerivAt (fun s ↦ (o.lambdaMat ψ s)ᵀ * C s * o.lambdaMat ψ s) (o.T • A) t := by
  have hΛ : HasDerivAt (fun s ↦ o.lambdaMat ψ s) (-(o.varCoeff ψ t)ᵀ * o.lambdaMat ψ t) t :=
    o.hasDerivAt_lambdaMat ψ t
  have hΛt : HasDerivAt (fun s ↦ (o.lambdaMat ψ s)ᵀ) (-(o.lambdaMat ψ t)ᵀ * o.varCoeff ψ t) t := by
    refine (hasDerivAt_transpose_rect hΛ).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.neg_mul]
  refine (hasDerivAt_matrix_mul_cov (hasDerivAt_matrix_mul_cov hΛt hC) hΛ).congr_deriv ?_
  have hQ : (o.lambdaMat ψ t)ᵀ * o.proj ψ t = 0 := o.lambdaMat_transpose_mul_proj ψ t
  have hnabla : (o.lambdaMat ψ t)ᵀ * o.nablaMat ψ t = 1 := o.lambdaMat_transpose_mul_nablaMat ψ t
  have hnablat : (o.nablaMat ψ t)ᵀ * o.lambdaMat ψ t = 1 := by
    have h := congrArg Matrix.transpose hnabla
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  rw [torusLyapunovRHS_def]
  have hcancel : (-(o.lambdaMat ψ t)ᵀ * o.varCoeff ψ t * C t +
      (o.lambdaMat ψ t)ᵀ * (o.varCoeff ψ t * C t + C t * (o.varCoeff ψ t)ᵀ)) * o.lambdaMat ψ t +
      (o.lambdaMat ψ t)ᵀ * C t * (-(o.varCoeff ψ t)ᵀ * o.lambdaMat ψ t) = 0 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hnoise0 : (o.lambdaMat ψ t)ᵀ *
      (o.proj ψ t * F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ) * o.lambdaMat ψ t = 0 := by
    calc (o.lambdaMat ψ t)ᵀ *
          (o.proj ψ t * F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ) * o.lambdaMat ψ t
        = ((o.lambdaMat ψ t)ᵀ * o.proj ψ t) *
            (F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ * o.lambdaMat ψ t) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ, Matrix.zero_mul]
  have hA_term :
      (o.lambdaMat ψ t)ᵀ * (o.nablaMat ψ t * A * (o.nablaMat ψ t)ᵀ) * o.lambdaMat ψ t = A := by
    calc (o.lambdaMat ψ t)ᵀ * (o.nablaMat ψ t * A * (o.nablaMat ψ t)ᵀ) * o.lambdaMat ψ t
        = ((o.lambdaMat ψ t)ᵀ * o.nablaMat ψ t) * A * ((o.nablaMat ψ t)ᵀ * o.lambdaMat ψ t) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hnabla, hnablat, Matrix.one_mul, Matrix.mul_one]
  rw [show (-(o.lambdaMat ψ t)ᵀ * o.varCoeff ψ t * C t +
      (o.lambdaMat ψ t)ᵀ * (o.varCoeff ψ t * C t + C t * (o.varCoeff ψ t)ᵀ +
        o.T • (o.proj ψ t * F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ +
          o.nablaMat ψ t * A * (o.nablaMat ψ t)ᵀ))) * o.lambdaMat ψ t +
      (o.lambdaMat ψ t)ᵀ * C t * (-(o.varCoeff ψ t)ᵀ * o.lambdaMat ψ t) =
      ((-(o.lambdaMat ψ t)ᵀ * o.varCoeff ψ t * C t +
        (o.lambdaMat ψ t)ᵀ * (o.varCoeff ψ t * C t + C t * (o.varCoeff ψ t)ᵀ)) * o.lambdaMat ψ t +
        (o.lambdaMat ψ t)ᵀ * C t * (-(o.varCoeff ψ t)ᵀ * o.lambdaMat ψ t)) +
      o.T • ((o.lambdaMat ψ t)ᵀ *
        (o.proj ψ t * F (o.γ ψ t) * (F (o.γ ψ t))ᵀ * (o.proj ψ t)ᵀ) * o.lambdaMat ψ t +
        (o.lambdaMat ψ t)ᵀ * (o.nablaMat ψ t * A * (o.nablaMat ψ t)ᵀ) * o.lambdaMat ψ t) by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]; abel,
    hcancel, hnoise0, hA_term, zero_add, zero_add]

/-- **Proposition 3.11(i)** (necessity `A = 0`, line 999): if a continuous-in-`φ` `ℤ^m`-periodic
quasiperiodic solution `C` of `(990)` exists, then `A = 0`. -/
theorem eq_zero_of_quasiperiodic_torusLyapunov
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {C : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC_cont : Continuous (fun ψ ↦ C ψ 0)) (hC_per : IsZPeriodic (fun ψ ↦ C ψ 0))
    (hC_ode : ∀ ψ t, HasDerivAt (C ψ) (o.torusLyapunovRHS F A ψ t (C ψ t)) t)
    (hC_qper : ∀ ψ, C ψ 1 = C (ψ + o.ρ) 0) :
    A = 0 := by
  let g (ψ : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (o.omegaMat ψ)ᵀ * C ψ 0 * o.omegaMat ψ
  have hg_cont : Continuous g := continuous_matrix_mul_cov
    (continuous_matrix_mul_cov (continuous_matrix_transpose_cov o.contDiff_omegaMat.continuous)
      hC_cont) o.contDiff_omegaMat.continuous
  have hg_per : IsZPeriodic g := fun k ψ ↦ by
    dsimp [g]; rw [o.isZPeriodic_omegaMat k ψ]; congr 2; exact hC_per k ψ
  have hstep : ∀ ψ : Fin m → ℝ, g (ψ + o.ρ) = g ψ + o.T • A := fun ψ ↦ by
    let φ_t (s : ℝ) := (o.lambdaMat ψ s)ᵀ * C ψ s * o.lambdaMat ψ s
    have hd : ∀ t, HasDerivAt (fun s ↦ φ_t s - s • (o.T • A)) 0 t := fun t ↦
      ((o.hasDerivAt_lambdaMat_transpose_mul_of_torusLyapunov (hC_ode ψ t)).sub
        (((hasDerivAt_id t).smul_const (o.T • A)).congr_deriv (one_smul _ _))).congr_deriv
        (sub_self _)
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) 1 0
    have hφ1 : φ_t 1 = g (ψ + o.ρ) := by
      dsimp [φ_t, g]
      have hΛ1 : o.lambdaMat ψ 1 = o.omegaMat (ψ + o.ρ) := by simpa using o.lambdaMat_add_one ψ 0
      rw [hΛ1, hC_qper ψ]
    have hφ0 : φ_t 0 = g ψ := by simp [φ_t, g]
    rw [hφ1, hφ0, one_smul, zero_smul, sub_zero] at hconst
    exact sub_eq_iff_eq_add.mp hconst
  have hint_shift := torusIntegral_add_right hg_cont hg_per o.ρ
  simp_rw [hstep] at hint_shift
  rw [torusIntegral_add hg_cont continuous_const, torusIntegral_const] at hint_shift
  have hTA : o.T • A = 0 := by
    ext i j
    have hij : (torusIntegral g + o.T • A) i j = (torusIntegral g) i j :=
      congrFun (congrFun hint_shift i) j
    rw [Matrix.add_apply] at hij
    change (o.T • A) i j = (0 : ℝ)
    linarith
  exact (smul_eq_zero.mp hTA).resolve_left o.hT.ne'

/-- Variation-of-constants representation `(1000)–(1003)` when `A = 0`. -/
theorem eq_torusCovEvol_of_torusLyapunov_zero
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F)
    {C : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC_ode : ∀ ψ t, HasDerivAt (C ψ) (o.torusLyapunovRHS F 0 ψ t (C ψ t)) t)
    (ψ : Fin m → ℝ) (t : ℝ) :
    C ψ t = o.torusCovEvol F (fun φ ↦ C φ 0) ψ t := by
  let D (s : ℝ) := C ψ s - o.torusCovEvol F (fun φ ↦ C φ 0) ψ s
  let Z (s : ℝ) := (o.fundMatInv ψ s * D s) * (o.fundMatInv ψ s)ᵀ
  have hZ_d (s : ℝ) : HasDerivAt Z 0 s := by
    have hD_d : HasDerivAt D (o.varCoeff ψ s * D s + D s * (o.varCoeff ψ s)ᵀ) s :=
      ((hC_ode ψ s).sub (o.hasDerivAt_torusCovEvol hF (fun φ ↦ C φ 0) ψ s)).congr_deriv
        (by simp only [D, torusLyapunovRHS_def, mul_sub, sub_mul]; abel)
    refine (((o.hasDerivAt_fundMatInv ψ s).mul hD_d).mul
      (hasDerivAt_transpose_mat (o.hasDerivAt_fundMatInv ψ s))).congr_deriv ?_
    change ((-(o.fundMatInv ψ s * o.varCoeff ψ s) * D s +
        o.fundMatInv ψ s * (o.varCoeff ψ s * D s + D s * (o.varCoeff ψ s)ᵀ)) *
          (o.fundMatInv ψ s)ᵀ +
      (o.fundMatInv ψ s * D s) * (-(o.fundMatInv ψ s * o.varCoeff ψ s))ᵀ) = 0
    rw [Matrix.transpose_neg, Matrix.transpose_mul]
    simp only [neg_mul, mul_neg, mul_add, add_mul, mul_assoc]; abel
  have hZ_zero (s : ℝ) : Z s = 0 := by
    simpa [Z, D] using is_const_of_deriv_eq_zero (fun u ↦ (hZ_d u).differentiableAt)
      (fun u ↦ (hZ_d u).deriv) s 0
  have hDt : D t = 0 := by
    calc D t = (o.fundMat ψ t * o.fundMatInv ψ t) * D t * (o.fundMat ψ t * o.fundMatInv ψ t)ᵀ := by
          simp [o.fundMat_mul_inv]
      _ = o.fundMat ψ t * Z t * (o.fundMat ψ t)ᵀ := by
          simp only [Z, Matrix.transpose_mul, mul_assoc]
      _ = 0 := by rw [hZ_zero t, mul_zero, zero_mul]
  exact sub_eq_zero.mp hDt

/-- **Proposition 3.11(ii) (`\label{prop: qp_covar_bv}`, lines 988–992)**: under
`IsTransversallyStable`, `o.quasiperiodicCov F` is the unique quasiperiodic solution of the
`A = 0` quasiperiodic Lyapunov equation `(990)` satisfying `Ω(ψ)ᵀ C(ψ, 0) Ω(ψ) = 0` for all `ψ`. -/
theorem existsUnique_quasiperiodic_torusLyapunov_zero (hst : o.IsTransversallyStable)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F) :
    ∃! C : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ,
      Continuous (fun ψ ↦ C ψ 0) ∧ IsZPeriodic (fun ψ ↦ C ψ 0) ∧
        (∀ ψ t, HasDerivAt (C ψ) (o.torusLyapunovRHS F 0 ψ t (C ψ t)) t) ∧
        (∀ ψ t, C ψ (t + 1) = C (ψ + o.ρ) t) ∧
        ∀ ψ, (o.omegaMat ψ)ᵀ * C ψ 0 * o.omegaMat ψ = 0 := by
  refine ⟨o.quasiperiodicCov F,
    ⟨by simpa [quasiperiodicCov_def] using o.continuous_torusStationaryInitCov hst hF 0,
      by simpa [quasiperiodicCov_def] using o.isZPeriodic_torusStationaryInitCov F 0,
      fun ψ t ↦ o.hasDerivAt_torusCovEvol hF (o.torusStationaryInitCov F 0) ψ t,
      o.quasiperiodicCov_add_one hst hF,
      o.omegaMat_transpose_mul_quasiperiodicCov_zero hst hF⟩, ?_⟩
  rintro C ⟨hC_cont, hC_per, hC_ode, hC_qper, hC_orth⟩
  let Δ (φ : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ := C φ 0 - o.quasiperiodicCov F φ 0
  have hΔ_cont : Continuous Δ :=
    hC_cont.sub (by simpa [quasiperiodicCov_def] using o.continuous_torusStationaryInitCov hst hF 0)
  have hΔ_per : IsZPeriodic Δ := fun k φ ↦
    congrArg₂ (· - ·) (hC_per k φ)
      (by simpa [quasiperiodicCov_def] using o.isZPeriodic_torusStationaryInitCov F 0 k φ)
  obtain ⟨B_Δ, hBΔ, hΔ_le⟩ := exists_torus_norm_bound hΔ_cont hΔ_per
  obtain ⟨C_tot, τ_tr, _, hτ, hbd⟩ := o.norm_fundMat_conj_le_of_omegaMat_eq_zero hst hBΔ
  have hΔ_orth : ∀ φ, (o.omegaMat φ)ᵀ * Δ φ * o.omegaMat φ = 0 := fun φ ↦ by
    dsimp [Δ]; rw [Matrix.mul_sub, Matrix.sub_mul, hC_orth φ,
      o.omegaMat_transpose_mul_quasiperiodicCov_zero hst hF φ, sub_self]
  have hdiff_qper : ∀ (φ : Fin m → ℝ) (s : ℝ),
      C φ (s + 1) - o.quasiperiodicCov F φ (s + 1) =
        C (φ + o.ρ) s - o.quasiperiodicCov F (φ + o.ρ) s := fun φ s ↦ by
    rw [hC_qper φ s, o.quasiperiodicCov_add_one hst hF φ s]
  have hback : ∀ (k : ℕ) (ψ : Fin m → ℝ) (t : ℝ),
      C ψ t - o.quasiperiodicCov F ψ t =
        C (ψ - (k : ℝ) • o.ρ) (t + (k : ℝ)) -
          o.quasiperiodicCov F (ψ - (k : ℝ) • o.ρ) (t + (k : ℝ)) := by
    intro k
    induction k with
    | zero => intro ψ t; simp
    | succ k ih =>
      intro ψ t
      have h1 := hdiff_qper (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) (t + (k : ℝ))
      have hsh : (ψ - ((k + 1 : ℕ) : ℝ) • o.ρ) + o.ρ = ψ - (k : ℝ) • o.ρ := by
        ext i; simp [add_smul]; ring
      rw [hsh] at h1
      rw [ih ψ t, ← h1]
      congr 2 <;> (push_cast; ring)
  ext ψ t i j
  have hrep : ∀ (φ : Fin m → ℝ) (s : ℝ),
      C φ s - o.quasiperiodicCov F φ s = o.fundMat φ s * Δ φ * (o.fundMat φ s)ᵀ := fun φ s ↦ by
    rw [o.eq_torusCovEvol_of_torusLyapunov_zero hF hC_ode φ s, quasiperiodicCov_def,
      torusCovEvol_def, torusCovEvol_def, ← torusCovEvol_zero (o := o) (F := F)
        (C₀ := o.torusStationaryInitCov F 0) (ψ := φ), ← quasiperiodicCov_def]
    simp only [Δ, mul_sub, sub_mul]; abel
  let k₀ : ℕ := ⌈max (-t) 0⌉₊
  have hk₀_le : -t ≤ (k₀ : ℝ) := (le_max_left (-t) 0).trans (Nat.le_ceil _)
  have hseq : Tendsto (fun k : ℕ ↦ C_tot * Real.exp (-(⌊t + ((k + k₀ : ℕ) : ℝ)⌋₊ : ℝ) / τ_tr))
      atTop (𝓝 0) := by
    have hfl : Tendsto (fun k : ℕ ↦ ⌊t + ((k + k₀ : ℕ) : ℝ)⌋₊) atTop atTop :=
      (tendsto_nat_floor_atTop (α := ℝ)).comp
        (tendsto_atTop_add_const_left atTop t
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k₀)))
    have h1 := ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (one_div_pos.mpr hτ)) (tendsto_natCast_atTop_atTop.comp hfl)))).const_mul
      C_tot
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm] using h1
  have hnorm0 : ‖C ψ t - o.quasiperiodicCov F ψ t‖ = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hseq
      (Filter.Eventually.of_forall fun k ↦ ?_)) (norm_nonneg _)
    rw [hback (k + k₀) ψ t, hrep]
    have ht_nonneg : 0 ≤ t + ((k + k₀ : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hbd _ _ _ ht_nonneg (hΔ_le _) (hΔ_orth _)
  have hmat0 : C ψ t - o.quasiperiodicCov F ψ t = 0 := norm_eq_zero.mp hnorm0
  exact sub_eq_zero.mp (congrFun (congrFun hmat0 i) j)

/-- Orbit propagation `(1008)–(1012)`: if `C` solves `(990)` with `A = 0` and is quasiperiodic,
then `Ω(0)ᵀ C(0, 0) Ω(0) = 0 → Ω(k • ρ)ᵀ C(k • ρ, 0) Ω(k • ρ) = 0` for all `k : ℕ`. -/
theorem omegaMat_transpose_mul_natCast_smul_eq_zero
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {C : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC_ode : ∀ ψ t, HasDerivAt (C ψ) (o.torusLyapunovRHS F 0 ψ t (C ψ t)) t)
    (hC_qper : ∀ ψ t, C ψ (t + 1) = C (ψ + o.ρ) t)
    (h0 : (o.omegaMat 0)ᵀ * C 0 0 * o.omegaMat 0 = 0) (k : ℕ) :
    (o.omegaMat ((k : ℝ) • o.ρ))ᵀ * C ((k : ℝ) • o.ρ) 0 * o.omegaMat ((k : ℝ) • o.ρ) = 0 := by
  have hd : ∀ t, HasDerivAt (fun s ↦ (o.lambdaMat 0 s)ᵀ * C 0 s * o.lambdaMat 0 s) 0 t := fun t ↦ by
    simpa using o.hasDerivAt_lambdaMat_transpose_mul_of_torusLyapunov (hC_ode 0 t)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) (k : ℝ) 0
  have hq : ∀ (j : ℕ) (φ : Fin m → ℝ), C φ (j : ℝ) = C (φ + (j : ℝ) • o.ρ) 0 := by
    intro j
    induction j with
    | zero => intro φ; simp
    | succ j ih =>
      intro φ
      rw [Nat.cast_succ, hC_qper, ih (φ + o.ρ)]
      congr 1; ext i; simp [add_smul]; ring
  have hC_nat : C 0 (k : ℝ) = C ((k : ℝ) • o.ρ) 0 := by simpa using hq k 0
  have hΛ_nat : o.lambdaMat 0 (k : ℝ) = o.omegaMat ((k : ℝ) • o.ρ) := by
    simpa using o.lambdaMat_natCast_add 0 k 0
  rw [hΛ_nat, hC_nat] at hconst
  simpa [h0] using hconst

/-- **Point-transversality propagation (`(1008)–(1015)`)**: under
`UnitAddTorus.IsNonResonantModZ o.ρ`, if `C` is a continuous-in-`φ` `ℤ^m`-periodic quasiperiodic
solution of `(990)` with `A = 0`, then `Ω(0)ᵀ C(0, 0) Ω(0) = 0 → Ω(φ)ᵀ C(φ, 0) Ω(φ) = 0` for all
`φ : Fin m → ℝ`. -/
theorem omegaMat_transpose_mul_eq_zero_of_isNonResonantModZ
    (hρ : UnitAddTorus.IsNonResonantModZ o.ρ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {C : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hC_cont : Continuous (fun φ ↦ C φ 0)) (hC_per : IsZPeriodic (fun φ ↦ C φ 0))
    (hC_ode : ∀ ψ t, HasDerivAt (C ψ) (o.torusLyapunovRHS F 0 ψ t (C ψ t)) t)
    (hC_qper : ∀ ψ t, C ψ (t + 1) = C (ψ + o.ρ) t)
    (h0 : (o.omegaMat 0)ᵀ * C 0 0 * o.omegaMat 0 = 0) (φ : Fin m → ℝ) :
    (o.omegaMat φ)ᵀ * C φ 0 * o.omegaMat φ = 0 := by
  let g (ψ : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (o.omegaMat ψ)ᵀ * C ψ 0 * o.omegaMat ψ
  have hg_cont : Continuous g := continuous_matrix_mul_cov
    (continuous_matrix_mul_cov (continuous_matrix_transpose_cov o.contDiff_omegaMat.continuous)
      hC_cont) o.contDiff_omegaMat.continuous
  have hg_per : IsZPeriodic g := fun k ψ ↦ by
    dsimp [g]; rw [o.isZPeriodic_omegaMat k ψ]; congr 2; exact hC_per k ψ
  have horb : ∀ k : ℕ, g ((k : ℝ) • o.ρ) = g 0 := fun k ↦
    (o.omegaMat_transpose_mul_natCast_smul_eq_zero hC_ode hC_qper h0 k).trans h0.symm
  exact (eq_apply_zero_of_nat_smul_eq_of_isNonResonantModZ hg_cont hg_per hρ horb φ).trans h0

/-- **Proposition 3.11 with single-point transversality condition (`(988)–(992)` +
`(1008)–(1015)`)**: under `IsTransversallyStable` and `UnitAddTorus.IsNonResonantModZ o.ρ`,
`o.quasiperiodicCov F` is the unique quasiperiodic solution of `(990)` (with `A = 0`) satisfying
the single-point condition `Ω(0)ᵀ C(0, 0) Ω(0) = 0`. -/
theorem existsUnique_quasiperiodic_torusLyapunov_zero_at_zero
    (hst : o.IsTransversallyStable) (hρ : UnitAddTorus.IsNonResonantModZ o.ρ)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ} (hF : Continuous F) :
    ∃! C : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ,
      Continuous (fun ψ ↦ C ψ 0) ∧ IsZPeriodic (fun ψ ↦ C ψ 0) ∧
        (∀ ψ t, HasDerivAt (C ψ) (o.torusLyapunovRHS F 0 ψ t (C ψ t)) t) ∧
        (∀ ψ t, C ψ (t + 1) = C (ψ + o.ρ) t) ∧
        (o.omegaMat 0)ᵀ * C 0 0 * o.omegaMat 0 = 0 := by
  refine ⟨o.quasiperiodicCov F,
    ⟨by simpa [quasiperiodicCov_def] using o.continuous_torusStationaryInitCov hst hF 0,
      by simpa [quasiperiodicCov_def] using o.isZPeriodic_torusStationaryInitCov F 0,
      fun ψ t ↦ o.hasDerivAt_torusCovEvol hF (o.torusStationaryInitCov F 0) ψ t,
      o.quasiperiodicCov_add_one hst hF,
      o.omegaMat_transpose_mul_quasiperiodicCov_zero hst hF 0⟩, ?_⟩
  rintro C ⟨hC_cont, hC_per, hC_ode, hC_qper, h0⟩
  exact (o.existsUnique_quasiperiodic_torusLyapunov_zero hst hF).unique
    ⟨hC_cont, hC_per, hC_ode, hC_qper,
      o.omegaMat_transpose_mul_eq_zero_of_isNonResonantModZ hρ hC_cont hC_per hC_ode hC_qper h0⟩
    ⟨by simpa [quasiperiodicCov_def] using o.continuous_torusStationaryInitCov hst hF 0,
      by simpa [quasiperiodicCov_def] using o.isZPeriodic_torusStationaryInitCov F 0,
      fun ψ t ↦ o.hasDerivAt_torusCovEvol hF (o.torusStationaryInitCov F 0) ψ t,
      o.quasiperiodicCov_add_one hst hF,
      o.omegaMat_transpose_mul_quasiperiodicCov_zero hst hF⟩

end NormallyHyperbolicTorus

end Papers.arxiv_2404_13429
