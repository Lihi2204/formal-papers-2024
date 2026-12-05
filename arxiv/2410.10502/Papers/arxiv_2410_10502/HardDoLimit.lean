module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.InterventionalEquivalence
public import PaperLib.LinearAlgebra.Matrix.SchurComplement

import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Hard `do(X^{(i₀)} = α)` Limit of Single-Coordinate Forcing Interventions

Formalizes the forcing-to-hard-`do` asymptotic theorem (`04-interventions.tex`, line 143) of
`arXiv:2410.10502v1`:

1. `singleForcing`: single-coordinate forcing intervention toward target `α` with intensity `c`.
2. `doSingleLimitMean`, `doSingleLimitGain`, `forcingMatrix`, `forcingMean`, `forcingCov`, and
   `forcingSCMSol`: explicit hard-`do` Schur limit parameters and forcing SCM solutions.
3. `hasLaw_gaussian_varSCM_doSingle`: exact Gaussian equilibrium law of
   `(V.varSCM.toCausalEquations.doSingle i₀ α)`.
4. `tendsto_singleForcing_scm_doSingle`: Schur-complement proof over `c : ℝ≥0` that as `c → +∞`,
   the forced SCM solutions (via `ForcingIntervention.hasLaw_gaussian_toIntervenedCausalEquations`)
   and Gaussian equilibrium laws converge weakly to the exact `doSingle` law.
5. `tendsto_singleForcing_var_doSingle` and
   `tendsto_singleForcing_var_doSingle_of_lowerTriangular_le_two`: dynamical `VAR` / `T`-transform
   equilibration combined with the `c → +∞` hard-`do` limit under large-`c` stability (and
   automatically discharged for `p ≤ 2` lower-triangular `VAR`s).

## Source correspondence

- `Sections/04-interventions.tex`: Section 4.2 (line 143).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix NNReal ENNReal

namespace Papers.arxiv_2410_10502

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma tendsto_finset_sum_local {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {l : Filter α} {f : ι → α → M} {a : ι → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_matrix_mul {ι m n : Type*} [Fintype m] {α : Type*} {l : Filter α}
    {A : α → Matrix ι m ℝ} {B : α → Matrix m n ℝ} {A₀ : Matrix ι m ℝ} {B₀ : Matrix m n ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun x ↦ A x * B x) l (𝓝 (A₀ * B₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum_local Finset.univ fun k _ ↦
    (((continuous_apply k).comp (continuous_apply i) |>.tendsto _).comp hA).mul
      (((continuous_apply j).comp (continuous_apply k) |>.tendsto _).comp hB)

private lemma tendsto_matrix_transpose {m n : Type*} {α : Type*} {l : Filter α}
    {A : α → Matrix m n ℝ} {A₀ : Matrix m n ℝ} (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun x ↦ (A x)ᵀ) l (𝓝 A₀ᵀ) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  exact ((continuous_apply i).comp (continuous_apply j) |>.tendsto _).comp hA

section HardDoLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-coordinate forcing intervention on `i₀` toward `α` with intensity `c ≥ 0`. -/
def singleForcing (i₀ : ι) (c : ℝ) (hc : 0 ≤ c) (α : ℝ) : ForcingIntervention ι where
  startTime := 0
  force := WithLp.toLp 2 (Pi.single i₀ c)
  target := WithLp.toLp 2 (Pi.single i₀ α)
  force_nonneg i := by by_cases h : i = i₀ <;> simp [h, hc]

/-- Limiting mean vector `μ_do` of the hard `do(X^{(i₀)} = α)` intervention on `V.varSCM`. -/
def doSingleLimitMean {p : ℕ} (V : VectorAR ι p) (i₀ : ι) (α : ℝ) : EuclideanSpace ℝ ι :=
  let e := Equiv.sumCompl (· ≠ i₀)
  let M_do_sub : Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
    V.lagOne.submatrix Subtype.val Subtype.val
  let μ_do_block : EuclideanSpace ℝ ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀}) :=
    WithLp.toLp 2 (Sum.elim
      (M_do_sub⁻¹.toEuclideanLin (WithLp.toLp 2 fun j ↦
        V.intercept j.1 - V.lagOne j.1 i₀ * α))
      (fun _ ↦ α))
  WithLp.toLp 2 fun i ↦ μ_do_block (e.symm i)

/-- Limiting noise-gain matrix `K_do` of the hard `do(X^{(i₀)} = α)` intervention on `V.varSCM`.
-/
def doSingleLimitGain {p : ℕ} (V : VectorAR ι p) (i₀ : ι) : Matrix ι ι ℝ :=
  let e := Equiv.sumCompl (· ≠ i₀)
  let M_do_sub : Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
    V.lagOne.submatrix Subtype.val Subtype.val
  let K_do_block : Matrix ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀})
      ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀}) ℝ :=
    Matrix.fromBlocks M_do_sub⁻¹ 0 0 0
  K_do_block.submatrix e.symm e.symm

/-- Linear SCM matrix `K_I = I - A_M + F_diag` for a forcing intervention `I` on `V.varSCM`. -/
def forcingMatrix {p : ℕ} (V : VectorAR ι p) (I : ForcingIntervention ι) : Matrix ι ι ℝ :=
  1 - V.varSCM.coef + Matrix.diagonal I.force.ofLp

/-- Exact Gaussian mean `μ_I = K_I⁻¹ (ν + F ⊙ x̂)` for a forcing-intervened `V.varSCM`. -/
def forcingMean {p : ℕ} (V : VectorAR ι p) (I : ForcingIntervention ι) : EuclideanSpace ℝ ι :=
  (forcingMatrix V I)⁻¹.toEuclideanLin (V.varSCM.shift + I.force ⊙ I.target)

/-- Exact Gaussian covariance `Σ_I = K_I⁻¹ Σ_u (K_I⁻¹)ᵀ` for a forcing-intervened `V.varSCM`. -/
def forcingCov {p : ℕ} (V : VectorAR ι p) (I : ForcingIntervention ι) (covU : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (forcingMatrix V I)⁻¹ * covU * ((forcingMatrix V I)⁻¹)ᵀ

/-- Closed-form solution `X̃_I(ω) = K_I⁻¹ (ν + F ⊙ x̂ + ũ(ω))` of the forcing-intervened
`V.varSCM`. -/
def forcingSCMSol {p : ℕ} (V : VectorAR ι p) (I : ForcingIntervention ι)
    {Ω' : Type*} (utilde : Ω' → EuclideanSpace ℝ ι) (ω : Ω') : EuclideanSpace ℝ ι :=
  (forcingMatrix V I)⁻¹.toEuclideanLin (V.varSCM.shift + I.force ⊙ I.target + utilde ω)

private lemma inv_fromBlocks_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {C : Matrix n m ℝ} {D : Matrix n n ℝ} (hD : IsUnit D.det)
    (hS : IsUnit (A - B * D⁻¹ * C).det) :
    IsUnit (Matrix.fromBlocks A B C D).det ∧
      (Matrix.fromBlocks A B C D)⁻¹ = Matrix.fromBlocks
        (A - B * D⁻¹ * C)⁻¹ (-(A - B * D⁻¹ * C)⁻¹ * B * D⁻¹)
        (-D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹)
        (D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹) := by
  let H := D⁻¹
  let S := A - B * H * C
  have hDH : D * H = 1 := Matrix.mul_nonsing_inv D hD
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hC : D * H * C = C := by rw [hDH, Matrix.one_mul]
  have hdet : (Matrix.fromBlocks A B C D).det = D.det * S.det :=
    Matrix.det_fromBlocks_of_mul_eq_right₂₂ A B hC
  refine ⟨by rw [hdet]; exact hD.mul hS, ?_⟩
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc A * S⁻¹ + B * (-H * C * S⁻¹) = (A - B * H * C) * S⁻¹ := by
          simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = 1 := hSS
  · calc A * (-S⁻¹ * B * H) + B * (H + H * C * S⁻¹ * B * H)
        = (-(A - B * H * C) * S⁻¹ + 1) * (B * H) := by
          simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul,
            Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [Matrix.neg_mul, hSS, neg_add_cancel, Matrix.zero_mul]
  · calc C * S⁻¹ + D * (-H * C * S⁻¹) = C * S⁻¹ - (D * H) * (C * S⁻¹) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hDH, Matrix.one_mul, sub_self]
  · calc C * (-S⁻¹ * B * H) + D * (H + H * C * S⁻¹ * B * H)
        = -(C * S⁻¹ * B * H) + (D * H) + (D * H) * (C * S⁻¹ * B * H) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc,
            add_assoc]
      _ = 1 := by rw [hDH, Matrix.one_mul]; abel

private lemma tendsto_matrix_inv_of_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {M : ℝ → Matrix m m ℝ} {M₀ : Matrix m m ℝ}
    (hlim : Tendsto M atTop (𝓝 M₀)) (hdet : M₀.det ≠ 0) :
    Tendsto (fun c ↦ (M c)⁻¹) atTop (𝓝 M₀⁻¹) := by
  have hcont_det : Continuous (Matrix.det : Matrix m m ℝ → ℝ) := continuous_id.matrix_det
  have hinv_cont : ContinuousOn (Inv.inv : Matrix m m ℝ → Matrix m m ℝ)
      {A : Matrix m m ℝ | A.det ≠ 0} := fun A hA ↦ by
    have hsm : (fun X : Matrix m m ℝ ↦ X.det⁻¹ • X.adjugate) =ᶠ[𝓝 A]
        (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) := by
      have hne : ∀ᶠ X in 𝓝 A, X.det ≠ 0 := (hcont_det.tendsto A).eventually_ne hA
      exact hne.mono fun X hX ↦ (Matrix.inv_eq_left_inv (by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hX, one_smul])).symm
    exact ((hcont_det.continuousAt.inv₀ hA).smul
      continuous_id.matrix_adjugate.continuousAt).congr hsm |>.continuousWithinAt
  exact (hinv_cont.continuousAt ((isOpen_ne.preimage hcont_det).mem_nhds hdet)).tendsto.comp hlim

/-- Exact Gaussian law of the hard intervention `(V.varSCM.toCausalEquations.doSingle i₀ α)`
driven by `utilde ~ N(0, covU)`. -/
theorem hasLaw_gaussian_varSCM_doSingle {p : ℕ} (V : VectorAR ι p) (i₀ : ι) (α : ℝ)
    (hSub : IsUnit (V.lagOne.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).det)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {X_do utilde : Ω' → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hcov : covU.PosSemidef)
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    (hsol : (V.varSCM.toCausalEquations.doSingle i₀ α).IsSolution P' X_do utilde) :
    HasLaw X_do (multivariateGaussian (doSingleLimitMean V i₀ α)
      (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)) P' := by
  let e := Equiv.sumCompl (· ≠ i₀)
  let M_do_sub : Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
    V.lagOne.submatrix Subtype.val Subtype.val
  let μ_do_block : EuclideanSpace ℝ ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀}) :=
    WithLp.toLp 2 (Sum.elim
      (M_do_sub⁻¹.toEuclideanLin (WithLp.toLp 2 fun j ↦
        V.intercept j.1 - V.lagOne j.1 i₀ * α))
      (fun _ ↦ α))
  let μ_do : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ μ_do_block (e.symm i)
  let K_do_block : Matrix ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀})
      ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀}) ℝ :=
    Matrix.fromBlocks M_do_sub⁻¹ 0 0 0
  let K_do : Matrix ι ι ℝ := K_do_block.submatrix e.symm e.symm
  change HasLaw X_do (multivariateGaussian μ_do (K_do * covU * K_doᵀ)) P'
  have hsol_ae : X_do =ᵐ[P'] fun ω ↦ K_do.toEuclideanLin (utilde ω) + μ_do := by
    filter_upwards [hsol] with ω hω
    have hcoord (i : ι) : X_do ω i =
        if i = i₀ then α else (V.lagSum.toEuclideanLin (X_do ω) + V.intercept + utilde ω) i := by
      have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hω
      rw [CausalEquations.eval_apply] at hi
      by_cases h : i = i₀
      · subst h
        rw [CausalEquations.doSingle_mech_self] at hi
        simpa using hi
      · rw [CausalEquations.doSingle_mech_of_ne _ h] at hi
        have heval : V.varSCM.toCausalEquations.mech i (X_do ω) (utilde ω) =
            (V.lagSum.toEuclideanLin (X_do ω) + V.intercept + utilde ω) i := by
          rw [← CausalEquations.eval_apply, LinearSCM.toCausalEquations_eval]
          simp [VectorAR.varSCM_coef, VectorAR.varSCM_shift]
        simpa [h, heval] using hi
    have hi0 : X_do ω i₀ = α := by simpa using hcoord i₀
    have hsub_vec : M_do_sub.toEuclideanLin (WithLp.toLp 2 fun j : {i : ι // i ≠ i₀} ↦ X_do ω j.1) =
        WithLp.toLp 2 fun j : {i : ι // i ≠ i₀} ↦
          (V.intercept j.1 - V.lagOne j.1 i₀ * α) + utilde ω j.1 := by
      ext ⟨j, hj⟩
      have hj_eq := hcoord j
      simp only [hj, ↓reduceIte, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        at hj_eq
      have hsplit : (∑ k : ι, V.lagSum j k * X_do ω k) =
          (∑ k : {i : ι // i ≠ i₀}, V.lagSum j k.1 * X_do ω k.1) + V.lagSum j i₀ * α := by
        rw [← (Equiv.sumCompl (· ≠ i₀)).sum_comp, Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) rfl ?_
        refine (Finset.sum_eq_single ⟨i₀, not_not.2 rfl⟩ (fun k _ hk ↦ ?_)
          (fun hn ↦ absurd (Finset.mem_univ _) hn)).trans ?_
        · exact absurd (Subtype.ext (not_not.1 k.2)) hk
        · simp [Equiv.sumCompl, hi0]
      have hdiff : (∑ k : {i : ι // i ≠ i₀}, V.lagOne j k.1 * X_do ω k.1) =
          (WithLp.toLp 2 fun m : {i : ι // i ≠ i₀} ↦
            (V.intercept m.1 - V.lagOne m.1 i₀ * α) + utilde ω m.1) ⟨j, hj⟩ := by
        have h1 : ∀ k : {i : ι // i ≠ i₀},
            V.lagOne j k.1 = (if j = k.1 then 1 else 0) - V.lagSum j k.1 := fun k ↦
          V.lagOne_apply j k.1
        simp_rw [h1, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
        have hself : (∑ k : {i : ι // i ≠ i₀}, if j = k.1 then X_do ω k.1 else 0) = X_do ω j := by
          rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk ↦ by
            exact ite_eq_right fun h ↦ absurd (Subtype.ext h.symm) hk)
            (fun hn ↦ absurd (Finset.mem_univ _) hn), ite_eq_left rfl]
        rw [hself]
        rw [hsplit] at hj_eq
        rw [V.lagOne_apply j i₀, ite_eq_right hj]
        linarith
      simpa [M_do_sub, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hdiff
    have hinv_sub : (WithLp.toLp 2 fun j : {i : ι // i ≠ i₀} ↦ X_do ω j.1) =
        M_do_sub⁻¹.toEuclideanLin (WithLp.toLp 2 fun j : {i : ι // i ≠ i₀} ↦
          (V.intercept j.1 - V.lagOne j.1 i₀ * α) + utilde ω j.1) := by
      calc (WithLp.toLp 2 fun j : {i : ι // i ≠ i₀} ↦ X_do ω j.1)
          = (M_do_sub⁻¹ * M_do_sub).toEuclideanLin _ := by
            rw [Matrix.nonsing_inv_mul _ hSub, toEuclideanLin_one_apply]
        _ = M_do_sub⁻¹.toEuclideanLin (M_do_sub.toEuclideanLin _) := toEuclideanLin_mul_apply _ _ _
        _ = _ := by rw [hsub_vec]
    ext i
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, K_do, μ_do,
      Matrix.submatrix_apply]
    cases hsi : e.symm i with
    | inl i₁ =>
      have hi1_eq : i = i₁.1 := by simpa [e] using (e.symm_apply_eq.1 hsi)
      have hcoord_x : X_do ω i = M_do_sub⁻¹.toEuclideanLin
          (WithLp.toLp 2 fun j : {i : ι // i ≠ i₀} ↦
            (V.intercept j.1 - V.lagOne j.1 i₀ * α) + utilde ω j.1) i₁ := by
        simpa [hi1_eq] using congrArg (fun v : EuclideanSpace ℝ {i : ι // i ≠ i₀} ↦ v i₁) hinv_sub
      have hsum_k : (∑ j : ι, K_do_block (Sum.inl i₁) (e.symm j) * utilde ω j) =
          ∑ j₁ : {i : ι // i ≠ i₀}, M_do_sub⁻¹ i₁ j₁ * utilde ω j₁.1 := by
        rw [← e.sum_comp]; simp [K_do_block, e]
      have hvec_add : (WithLp.toLp 2 fun j : {i : ι // i ≠ i₀} ↦
            (V.intercept j.1 - V.lagOne j.1 i₀ * α) + utilde ω j.1) =
          (WithLp.toLp 2 fun j ↦ V.intercept j.1 - V.lagOne j.1 i₀ * α) +
            (WithLp.toLp 2 fun j ↦ utilde ω j.1) := rfl
      rw [hcoord_x, hvec_add, map_add, PiLp.add_apply, hsum_k, add_comm]
      refine congrArg₂ (· + ·) rfl ?_
      simp only [μ_do_block, WithLp.ofLp_toLp, Sum.elim_inl, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    | inr i₂ =>
      have hi_eq : i = i₀ := by
        have h : i = i₂.1 := by simpa [e] using (e.symm_apply_eq.1 hsi)
        exact h.trans (not_not.1 i₂.2)
      have hsum0 : (∑ j : ι, K_do_block (Sum.inr i₂) (e.symm j) * utilde ω j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by cases e.symm j <;> simp [K_do_block]
      rw [hi_eq, hi0, hsum0, zero_add]
      dsimp [μ_do_block]
  have haff : Measurable fun z : EuclideanSpace ℝ ι ↦ K_do.toEuclideanLin z + μ_do :=
    (K_do.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have hlaw : HasLaw (fun ω ↦ K_do.toEuclideanLin (utilde ω) + μ_do)
      (multivariateGaussian μ_do (K_do * covU * K_doᵀ)) P' := by
    refine ⟨haff.comp_aemeasurable hutilde.aemeasurable, ?_⟩
    have hcomp : P'.map (fun ω ↦ K_do.toEuclideanLin (utilde ω) + μ_do) =
        P'.map ((fun z : EuclideanSpace ℝ ι ↦ K_do.toEuclideanLin z + μ_do) ∘ utilde) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable haff.aemeasurable hutilde.aemeasurable,
      hutilde.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hcov K_do μ_do]
    simp
  exact hlaw.congr hsol_ae

private lemma tendsto_singleForcing_params_real {p : ℕ} (V : VectorAR ι p) (i₀ : ι) (α : ℝ)
    (covU : Matrix ι ι ℝ) (hcov : covU.PosSemidef)
    (hSub : IsUnit (V.lagOne.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).det) :
    let K_c := fun c : ℝ ↦ V.lagOne + Matrix.diagonal (Pi.single i₀ c)
    let μ_c := fun c : ℝ ↦ (K_c c)⁻¹.toEuclideanLin
      (V.intercept + (WithLp.toLp 2 (Pi.single i₀ c)) ⊙ (WithLp.toLp 2 (Pi.single i₀ α)))
    let cov_c := fun c : ℝ ↦ (K_c c)⁻¹ * covU * ((K_c c)⁻¹)ᵀ
    (∀ᶠ c : ℝ in atTop, IsUnit (K_c c).det) ∧
      Tendsto μ_c atTop (𝓝 (doSingleLimitMean V i₀ α)) ∧
      Tendsto cov_c atTop
        (𝓝 (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)) ∧
      Tendsto (fun c : ℝ ↦ (multivariateGaussian (μ_c c) (cov_c c)).toProbabilityMeasure)
        atTop (𝓝 (multivariateGaussian (doSingleLimitMean V i₀ α)
          (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)).toProbabilityMeasure) := by
  intro K_c μ_c cov_c
  let e := Equiv.sumCompl (· ≠ i₀)
  let M_do_sub : Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
    V.lagOne.submatrix Subtype.val Subtype.val
  let μ_do_block : EuclideanSpace ℝ ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀}) :=
    WithLp.toLp 2 (Sum.elim
      (M_do_sub⁻¹.toEuclideanLin (WithLp.toLp 2 fun j ↦
        V.intercept j.1 - V.lagOne j.1 i₀ * α))
      (fun _ ↦ α))
  let μ_do : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ μ_do_block (e.symm i)
  let K_do_block : Matrix ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀})
      ({i : ι // i ≠ i₀} ⊕ {i : ι // ¬ i ≠ i₀}) ℝ :=
    Matrix.fromBlocks M_do_sub⁻¹ 0 0 0
  let K_do : Matrix ι ι ℝ := K_do_block.submatrix e.symm e.symm
  let m₁ := {i : ι // i ≠ i₀}
  let m₂ := {i : ι // ¬ i ≠ i₀}
  let pt : m₂ := ⟨i₀, not_not.2 rfl⟩
  have hu_m2 : ∀ x : m₂, x = pt := fun ⟨j, hj⟩ ↦ Subtype.ext (not_not.1 hj)
  let A : Matrix m₁ m₁ ℝ := V.lagOne.submatrix Subtype.val Subtype.val
  let B : Matrix m₁ m₂ ℝ := V.lagOne.submatrix Subtype.val Subtype.val
  let C : Matrix m₂ m₁ ℝ := V.lagOne.submatrix Subtype.val Subtype.val
  let d₀ := V.lagOne i₀ i₀
  let D_c : ℝ → Matrix m₂ m₂ ℝ := fun c _ _ ↦ d₀ + c
  let H_c : ℝ → Matrix m₂ m₂ ℝ := fun c _ _ ↦ (d₀ + c)⁻¹
  let S_c : ℝ → Matrix m₁ m₁ ℝ := fun c ↦ A - B * H_c c * C
  have hKc_block (c : ℝ) : (K_c c).submatrix e e = Matrix.fromBlocks A B C (D_c c) := by
    ext x y
    rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases y with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [K_c, e, A, Matrix.diagonal_apply, Pi.single_eq_of_ne hi]
    · have hne : i ≠ j := by intro h; exact hi (h ▸ not_not.1 hj)
      simp [K_c, e, B, hne]
    · have hne : i ≠ j := by intro h; exact hj (h ▸ not_not.1 hi)
      simp [K_c, e, C, hne]
    · have hi0 : i = i₀ := not_not.1 hi
      have hj0 : j = i₀ := not_not.1 hj
      rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      simp [K_c, e, hi0, hj0, D_c, d₀]
  have hH_tendsto : Tendsto H_c atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun _ ↦ tendsto_pi_nhds.mpr fun _ ↦ ?_
    exact tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left atTop d₀ tendsto_id)
  have hcH_tendsto : Tendsto (fun c : ℝ ↦ c • H_c c) atTop (𝓝 (1 : Matrix m₂ m₂ ℝ)) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    rw [hu_m2 a, hu_m2 b]
    have h1 : Tendsto (fun c : ℝ ↦ c * (d₀ + c)⁻¹) atTop (𝓝 1) := by
      have hdiv : (fun c : ℝ ↦ c * (d₀ + c)⁻¹) =ᶠ[atTop] fun c ↦ (d₀ * c⁻¹ + 1)⁻¹ :=
        (eventually_gt_atTop 0).mono fun c hc ↦ by field_simp [hc.ne']
      refine Tendsto.congr' hdiv.symm ?_
      have hden : Tendsto (fun c : ℝ ↦ d₀ * c⁻¹ + 1) atTop (𝓝 (d₀ * 0 + 1)) :=
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds
      simpa using hden.inv₀ (by norm_num)
    rw [Matrix.one_apply_eq]
    exact h1
  have hS_tendsto : Tendsto S_c atTop (𝓝 A) := by
    have hmul : Tendsto (fun c ↦ B * H_c c * C) atTop (𝓝 0) := by
      simpa [Matrix.mul_zero, Matrix.zero_mul] using
        tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hH_tendsto) tendsto_const_nhds
    simpa [S_c] using tendsto_const_nhds.sub hmul
  have hS_inv : Tendsto (fun c ↦ (S_c c)⁻¹) atTop (𝓝 A⁻¹) :=
    tendsto_matrix_inv_of_det_ne_zero hS_tendsto hSub.ne_zero
  have hDc_det_eq (c : ℝ) : (D_c c).det = d₀ + c := by
    have : Unique m₂ := ⟨⟨pt⟩, hu_m2⟩
    rw [Matrix.det_unique]
  have hsum_m2 : ∀ f : m₂ → ℝ, ∑ z : m₂, f z = f pt := fun f ↦
    Finset.sum_eq_single pt (fun z _ hz ↦ absurd (hu_m2 z) hz)
      (fun h ↦ absurd (Finset.mem_univ pt) h)
  have hD_ev : ∀ᶠ c in atTop, IsUnit (D_c c).det :=
    (eventually_gt_atTop (-d₀)).mono fun c hc ↦ by
      rw [hDc_det_eq]; exact Ne.isUnit (by linarith)
  have hS_ev : ∀ᶠ c in atTop, IsUnit (S_c c).det :=
    ((continuous_id.matrix_det.tendsto A).comp hS_tendsto).eventually_ne hSub.ne_zero |>.mono
      fun c hc ↦ Ne.isUnit hc
  have hunit_block : ∀ᶠ c in atTop, IsUnit (K_c c).det :=
    (hD_ev.and hS_ev).mono fun c ⟨hDc, hSc⟩ ↦ by
      have hDc_det : (Matrix.fromBlocks A B C (D_c c)).det = (D_c c).det * (S_c c).det :=
        Matrix.det_fromBlocks_of_mul_eq_right₂₂ A B (by
          have hDH : D_c c * H_c c = 1 := by
            ext x y; rw [hu_m2 x, hu_m2 y, Matrix.mul_apply, hsum_m2, Matrix.one_apply_eq]
            have hne : d₀ + c ≠ 0 := by simpa [hDc_det_eq c] using hDc.ne_zero
            exact mul_inv_cancel₀ hne
          rw [hDH, Matrix.one_mul])
      have hsub_det : ((K_c c).submatrix e e).det = (K_c c).det :=
        Matrix.det_submatrix_equiv_self e _
      rw [← hsub_det, hKc_block c, hDc_det]
      exact hDc.mul hSc
  have hKc_inv_ev : (fun c ↦ (K_c c)⁻¹) =ᶠ[atTop] fun c ↦
      (Matrix.fromBlocks (S_c c)⁻¹ (-(S_c c)⁻¹ * B * H_c c) (-H_c c * C * (S_c c)⁻¹)
        (H_c c + H_c c * C * (S_c c)⁻¹ * B * H_c c)).submatrix e.symm e.symm :=
    (hD_ev.and hS_ev).mono fun c ⟨hDc, hSc⟩ ↦ by
      have hDc_inv : (D_c c)⁻¹ = H_c c := Matrix.inv_eq_right_inv (by
        ext x y; rw [hu_m2 x, hu_m2 y, Matrix.mul_apply, hsum_m2, Matrix.one_apply_eq]
        have hne : d₀ + c ≠ 0 := by simpa [hDc_det_eq c] using hDc.ne_zero
        exact mul_inv_cancel₀ hne)
      have hSc' : IsUnit (A - B * (D_c c)⁻¹ * C).det := by dsimp [S_c] at hSc; rwa [hDc_inv]
      have hinv := (inv_fromBlocks_of_isUnit hDc hSc').2
      rw [hDc_inv] at hinv
      have heq_mat : K_c c = (Matrix.fromBlocks A B C (D_c c)).submatrix e.symm e.symm := by
        rw [← hKc_block c]; ext i j; simp
      dsimp only
      rw [heq_mat, Matrix.inv_submatrix_equiv (Matrix.fromBlocks A B C (D_c c)) e.symm e.symm,
        hinv]
  have hKc_inv_lim : Tendsto (fun c ↦ (K_c c)⁻¹) atTop (𝓝 K_do) := by
    have hcont_sub : Continuous fun M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ ↦ M.submatrix e.symm e.symm :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
    have hblock_lim : Tendsto (fun c ↦ Matrix.fromBlocks (S_c c)⁻¹ (-(S_c c)⁻¹ * B * H_c c)
        (-H_c c * C * (S_c c)⁻¹) (H_c c + H_c c * C * (S_c c)⁻¹ * B * H_c c))
        atTop (𝓝 (Matrix.fromBlocks A⁻¹ 0 0 0)) := by
      have h12 : Tendsto (fun c ↦ -(S_c c)⁻¹ * B * H_c c) atTop (𝓝 0) := by
        simpa [Matrix.mul_zero] using
          tendsto_matrix_mul (tendsto_matrix_mul hS_inv.neg tendsto_const_nhds) hH_tendsto
      have h21 : Tendsto (fun c ↦ -H_c c * C * (S_c c)⁻¹) atTop (𝓝 0) := by
        simpa [Matrix.zero_mul] using
          tendsto_matrix_mul (tendsto_matrix_mul hH_tendsto.neg tendsto_const_nhds) hS_inv
      have h22 : Tendsto (fun c ↦ H_c c + H_c c * C * (S_c c)⁻¹ * B * H_c c) atTop (𝓝 0) := by
        simpa [Matrix.zero_mul, Matrix.mul_zero] using hH_tendsto.add
          (tendsto_matrix_mul
            (tendsto_matrix_mul
              (tendsto_matrix_mul (tendsto_matrix_mul hH_tendsto tendsto_const_nhds) hS_inv)
              tendsto_const_nhds) hH_tendsto)
      refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
      rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
      · exact ((continuous_apply y₁).comp (continuous_apply x₁) |>.tendsto _).comp hS_inv
      · exact ((continuous_apply y₂).comp (continuous_apply x₁) |>.tendsto _).comp h12
      · exact ((continuous_apply y₁).comp (continuous_apply x₂) |>.tendsto _).comp h21
      · exact ((continuous_apply y₂).comp (continuous_apply x₂) |>.tendsto _).comp h22
    exact ((hcont_sub.tendsto K_do_block).comp hblock_lim).congr' hKc_inv_ev.symm
  have hsplit_c (c : ℝ) : μ_c c = (K_c c)⁻¹.toEuclideanLin V.intercept +
      (c * α) • ((K_c c)⁻¹.toEuclideanLin (WithLp.toLp 2 (Pi.single i₀ 1))) := by
    have hhad : (WithLp.toLp 2 (Pi.single i₀ c)) ⊙ (WithLp.toLp 2 (Pi.single i₀ α)) =
        (c * α) • WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)) := by
      ext i; by_cases h : i = i₀ <;> simp [h]
    simp only [μ_c, hhad, map_add, map_smul]
  have hfirst : Tendsto (fun c ↦ (K_c c)⁻¹.toEuclideanLin V.intercept) atTop
      (𝓝 (K_do.toEuclideanLin V.intercept)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto _ |>.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    change Tendsto (fun c ↦ ∑ j : ι, (K_c c)⁻¹ i j * V.intercept.ofLp j) atTop
      (𝓝 (∑ j : ι, K_do i j * V.intercept.ofLp j))
    exact tendsto_finset_sum_local Finset.univ fun j _ ↦
      (((continuous_apply j).comp (continuous_apply i) |>.tendsto _).comp
        hKc_inv_lim).mul_const _
  have hsecond_ev : (fun c : ℝ ↦ (c * α) • ((K_c c)⁻¹.toEuclideanLin
        (WithLp.toLp 2 (Pi.single i₀ 1)))) =ᶠ[atTop]
      fun c : ℝ ↦ WithLp.toLp 2 fun i : ι ↦ match e.symm i with
        | Sum.inl i₁ => (-((S_c c)⁻¹ * B * (c • H_c c)) i₁ pt) * α
        | Sum.inr _ => ((c • H_c c + c • H_c c * C * (S_c c)⁻¹ * B * H_c c) pt pt) * α :=
    hKc_inv_ev.mono fun c hc ↦ by
      ext i; dsimp only at hc ⊢; rw [hc]
      rw [PiLp.smul_apply, smul_eq_mul]
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply]
      have hsum : (∑ j : ι, (Matrix.fromBlocks (S_c c)⁻¹ (-(S_c c)⁻¹ * B * H_c c)
            (-H_c c * C * (S_c c)⁻¹) (H_c c + H_c c * C * (S_c c)⁻¹ * B * H_c c))
            (e.symm i) (e.symm j) * (Pi.single i₀ (1 : ℝ) : ι → ℝ) j) =
          (Matrix.fromBlocks (S_c c)⁻¹ (-(S_c c)⁻¹ * B * H_c c)
            (-H_c c * C * (S_c c)⁻¹) (H_c c + H_c c * C * (S_c c)⁻¹ * B * H_c c))
            (e.symm i) (Sum.inr pt) := by
        rw [Finset.sum_eq_single i₀]
        · have hsymm : e.symm i₀ = Sum.inr pt := by
            rw [Equiv.symm_apply_eq]; rfl
          simp [hsymm]
        · intro j _ hj; simp [hj]
        · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
      rw [hsum]
      cases hsi : e.symm i with
      | inl i₁ =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_mul, Matrix.neg_apply,
          Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        ring
      | inr i₂ =>
        rw [hu_m2 i₂]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_mul,
          Matrix.smul_apply, smul_eq_mul]
        ring
  have hsecond_lim : Tendsto (fun c : ℝ ↦ (c * α) • ((K_c c)⁻¹.toEuclideanLin
        (WithLp.toLp 2 (Pi.single i₀ 1)))) atTop
      (𝓝 (WithLp.toLp 2 fun i : ι ↦ match e.symm i with
        | Sum.inl i₁ => (-(A⁻¹ * B * (1 : Matrix m₂ m₂ ℝ)) i₁ pt) * α
        | Sum.inr _ => α)) := by
    refine Tendsto.congr' hsecond_ev.symm ?_
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto _ |>.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    cases hsi : e.symm i with
    | inl i₁ =>
      have hm1 : Tendsto (fun c : ℝ ↦ -((S_c c)⁻¹ * B * (c • H_c c))) atTop
          (𝓝 (-(A⁻¹ * B * (1 : Matrix m₂ m₂ ℝ)))) :=
        (tendsto_matrix_mul (tendsto_matrix_mul hS_inv tendsto_const_nhds) hcH_tendsto).neg
      exact (((continuous_apply pt).comp (continuous_apply i₁) |>.tendsto _).comp
        hm1).mul_const α
    | inr i₂ =>
      have hm2 : Tendsto (fun c : ℝ ↦ c • H_c c + c • H_c c * C * (S_c c)⁻¹ * B * H_c c)
          atTop (𝓝 (1 : Matrix m₂ m₂ ℝ)) := by
        simpa [Matrix.mul_zero] using hcH_tendsto.add
          (tendsto_matrix_mul
            (tendsto_matrix_mul
              (tendsto_matrix_mul (tendsto_matrix_mul hcH_tendsto tendsto_const_nhds) hS_inv)
              tendsto_const_nhds) hH_tendsto)
      have h1 := (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hm2) pt) pt).mul_const α
      simpa only [Matrix.one_apply_eq, one_mul] using h1
  have hμ_eq : K_do.toEuclideanLin V.intercept +
      (WithLp.toLp 2 fun i : ι ↦ match e.symm i with
        | Sum.inl i₁ => (-(A⁻¹ * B * (1 : Matrix m₂ m₂ ℝ)) i₁ pt) * α
        | Sum.inr _ => α) = μ_do := by
    ext i
    simp only [μ_do, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      K_do, Matrix.submatrix_apply]
    cases hsi : e.symm i with
    | inl i₁ =>
      have hsum1 : (∑ j : ι, K_do_block (Sum.inl i₁) (e.symm j) * V.intercept j) =
          ∑ j₁ : m₁, M_do_sub⁻¹ i₁ j₁ * V.intercept j₁.1 := by
        rw [← e.sum_comp]; simp only [K_do_block, e, Fintype.sum_sum_type, Equiv.sumCompl_apply_inl,
          Equiv.sumCompl_apply_inr, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        convert rfl
      have hsum2 : (∑ j₁ : m₁, M_do_sub⁻¹ i₁ j₁ * (V.intercept j₁.1 - V.lagOne j₁.1 i₀ * α)) =
          (∑ j₁ : m₁, M_do_sub⁻¹ i₁ j₁ * V.intercept j₁.1) -
            ((A⁻¹ * B * (1 : Matrix m₂ m₂ ℝ)) i₁ pt) * α := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        refine congrArg₂ (· - ·) rfl ?_
        rw [Matrix.mul_one, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        change M_do_sub⁻¹ i₁ j₁ * (V.lagOne j₁.1 i₀ * α) = (A⁻¹ i₁ j₁ * B j₁ pt) * α
        rw [mul_assoc]; rfl
      dsimp [μ_do_block]
      simp only [Matrix.mulVec, dotProduct]
      rw [hsum1, hsum2, sub_eq_add_neg]; ring
    | inr i₂ =>
      have hsum0 : (∑ j : ι, K_do_block (Sum.inr i₂) (e.symm j) * V.intercept j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by cases e.symm j <;> simp [K_do_block]
      rw [hsum0, zero_add]
      dsimp [μ_do_block]
  have hμ_lim : Tendsto μ_c atTop (𝓝 μ_do) := by
    rw [← hμ_eq]
    exact (hfirst.add hsecond_lim).congr fun c ↦ (hsplit_c c).symm
  have hcov_lim : Tendsto cov_c atTop (𝓝 (K_do * covU * K_doᵀ)) :=
    tendsto_matrix_mul (tendsto_matrix_mul hKc_inv_lim tendsto_const_nhds)
      (tendsto_matrix_transpose hKc_inv_lim)
  have hPSD_c (c : ℝ) : (cov_c c).PosSemidef := by
    simpa [cov_c, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hcov.mul_mul_conjTranspose_same (K_c c)⁻¹
  have hPSD_do : (K_do * covU * K_doᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hcov.mul_mul_conjTranspose_same K_do
  let p_pair : ℝ → EuclideanSpace ℝ ι × {S : Matrix ι ι ℝ // S.PosSemidef} :=
    fun c ↦ (μ_c c, ⟨cov_c c, hPSD_c c⟩)
  have hp : Tendsto p_pair atTop (𝓝 (μ_do, ⟨K_do * covU * K_doᵀ, hPSD_do⟩)) :=
    hμ_lim.prodMk_nhds (tendsto_subtype_rng.mpr hcov_lim)
  exact ⟨hunit_block, hμ_lim, hcov_lim,
    (TauCeti.Probability.continuous_multivariateGaussian.tendsto _).comp hp⟩

private lemma isSolution_toIntervenedCausalEquations_of_inv {p : ℕ} (V : VectorAR ι p)
    (I : ForcingIntervention ι)
    (hK : IsUnit (1 - V.varSCM.coef + Matrix.diagonal I.force.ofLp).det)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {utilde : Ω' → EuclideanSpace ℝ ι} :
    let K := 1 - V.varSCM.coef + Matrix.diagonal I.force.ofLp
    let Xtilde : Ω' → EuclideanSpace ℝ ι := fun ω ↦
      K⁻¹.toEuclideanLin (V.varSCM.shift + I.force ⊙ I.target + utilde ω)
    (I.toIntervenedCausalEquations V.varSCM).IsSolution P' Xtilde utilde := by
  intro K Xtilde
  refine Eventually.of_forall fun ω ↦ ?_
  have hmul : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK
  have hKx : K.toEuclideanLin (Xtilde ω) = V.varSCM.shift + I.force ⊙ I.target + utilde ω := by
    dsimp only [Xtilde]
    rw [← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]
  have hK_eval (x : EuclideanSpace ℝ ι) :
      K.toEuclideanLin x = x - V.varSCM.coef.toEuclideanLin x + I.force ⊙ x := by
    ext i
    simp only [K, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, PiLp.add_apply, PiLp.sub_apply,
      hadamard_apply]
    have hsum : (∑ j : ι, ((if i = j then (1 : ℝ) else 0) - V.varSCM.coef i j +
          (if i = j then I.force i else 0)) * x j) =
        (∑ j : ι, if i = j then x j else 0) - (∑ j : ι, V.varSCM.coef i j * x j) +
          (∑ j : ι, if i = j then I.force i * x j else 0) := by
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul]
    rw [hsum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrel := hKx
  rw [hK_eval (Xtilde ω)] at hrel
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hrel
  simp only [CausalEquations.eval_apply, ForcingIntervention.toIntervenedCausalEquations_mech,
    PiLp.add_apply, PiLp.sub_apply, hadamard_apply] at hi ⊢
  linarith

/-- Hard `do(X^{(i₀)} = α)` limit of a single-coordinate forcing intervention `singleForcing`
over `c : ℝ≥0` (`04-interventions.tex`, line 143): connects `singleForcing` SCM solutions via
`ForcingIntervention.hasLaw_gaussian_toIntervenedCausalEquations` and proves convergence to the
hard intervention `CausalEquations.IsHardIntervention` law from `hasLaw_gaussian_varSCM_doSingle`.
-/
theorem tendsto_singleForcing_scm_doSingle {p : ℕ} (V : VectorAR ι p) (i₀ : ι) (α : ℝ)
    (hSub : IsUnit (V.lagOne.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).det)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X_do utilde : Ω' → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hcov : covU.PosSemidef)
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    {M_do : CausalEquations ι ι} (hHard : V.varSCM.toCausalEquations.IsHardIntervention M_do i₀ α)
    (hsol_do : M_do.IsSolution P' X_do utilde) :
    HasLaw X_do (multivariateGaussian (doSingleLimitMean V i₀ α)
      (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)) P' ∧
      (∀ᶠ c : ℝ≥0 in atTop,
        IsUnit (forcingMatrix V (singleForcing i₀ (c : ℝ) c.2 α)).det) ∧
      (∀ᶠ c : ℝ≥0 in atTop,
        ((singleForcing i₀ (c : ℝ) c.2 α).toIntervenedCausalEquations V.varSCM).IsSolution P'
            (forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde) utilde ∧
          HasLaw (forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde)
            (multivariateGaussian (forcingMean V (singleForcing i₀ (c : ℝ) c.2 α))
              (forcingCov V (singleForcing i₀ (c : ℝ) c.2 α) covU)) P') ∧
      Tendsto (fun c : ℝ≥0 ↦ forcingMean V (singleForcing i₀ (c : ℝ) c.2 α)) atTop
        (𝓝 (doSingleLimitMean V i₀ α)) ∧
      Tendsto (fun c : ℝ≥0 ↦ forcingCov V (singleForcing i₀ (c : ℝ) c.2 α) covU) atTop
        (𝓝 (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)) ∧
      TendstoInDistribution (fun c : ℝ≥0 ↦ forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde)
        atTop X_do (fun _ ↦ P') P' ∧
      Tendsto (fun c : ℝ≥0 ↦
          (multivariateGaussian (forcingMean V (singleForcing i₀ (c : ℝ) c.2 α))
            (forcingCov V (singleForcing i₀ (c : ℝ) c.2 α) covU)).toProbabilityMeasure)
        atTop (𝓝 (multivariateGaussian (doSingleLimitMean V i₀ α)
          (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)).toProbabilityMeasure) := by
  let I_c := fun c : ℝ≥0 ↦ singleForcing i₀ (c : ℝ) c.2 α
  let K_c := fun c : ℝ≥0 ↦ forcingMatrix V (I_c c)
  let μ_c := fun c : ℝ≥0 ↦ forcingMean V (I_c c)
  let cov_c := fun c : ℝ≥0 ↦ forcingCov V (I_c c) covU
  let Xtilde_c : ℝ≥0 → Ω' → EuclideanSpace ℝ ι := fun c ↦ forcingSCMSol V (I_c c) utilde
  subst hHard
  have hdo_law := hasLaw_gaussian_varSCM_doSingle V i₀ α hSub hcov hutilde hsol_do
  obtain ⟨hunit_r, hμ_r, hcov_r, hp_r⟩ := tendsto_singleForcing_params_real V i₀ α covU hcov hSub
  have hcoe : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 0, le_max_right b 0⟩,
      fun c hc ↦ (le_max_left b 0).trans hc⟩
  have hunit_nn : ∀ᶠ c : ℝ≥0 in atTop, IsUnit (K_c c).det :=
    hcoe.eventually hunit_r
  have hsol_law_nn : ∀ᶠ c : ℝ≥0 in atTop,
      ((I_c c).toIntervenedCausalEquations V.varSCM).IsSolution P' (Xtilde_c c) utilde ∧
        HasLaw (Xtilde_c c) (multivariateGaussian (μ_c c) (cov_c c)) P' :=
    hunit_nn.mono fun c hc ↦ by
      have hsol := isSolution_toIntervenedCausalEquations_of_inv V (I_c c) hc (P' := P')
        (utilde := utilde)
      exact ⟨hsol, (I_c c).hasLaw_gaussian_toIntervenedCausalEquations V.varSCM hc hcov
        hutilde hsol⟩
  have hμ_nn : Tendsto μ_c atTop (𝓝 (doSingleLimitMean V i₀ α)) := hμ_r.comp hcoe
  have hcov_nn : Tendsto cov_c atTop
      (𝓝 (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)) := hcov_r.comp hcoe
  have hp_nn :
      Tendsto (fun c : ℝ≥0 ↦ (multivariateGaussian (μ_c c) (cov_c c)).toProbabilityMeasure)
        atTop (𝓝 (multivariateGaussian (doSingleLimitMean V i₀ α)
          (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)).toProbabilityMeasure) :=
    hp_r.comp hcoe
  have hmeas_c (c : ℝ≥0) : AEMeasurable (Xtilde_c c) P' := by
    have hcont : Continuous fun z : EuclideanSpace ℝ ι ↦
        (K_c c)⁻¹.toEuclideanLin (V.varSCM.shift + (I_c c).force ⊙ (I_c c).target + z) :=
      (K_c c)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_const.add continuous_id)
    exact hcont.measurable.comp_aemeasurable hutilde.aemeasurable
  have hdist : TendstoInDistribution Xtilde_c atTop X_do (fun _ ↦ P') P' := by
    refine ⟨hmeas_c, hdo_law.aemeasurable, ?_⟩
    have hev_pm : (fun c : ℝ≥0 ↦ (⟨P'.map (Xtilde_c c),
          (Measure.isProbabilityMeasure_map_iff (hmeas_c c)).2 inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι))) =ᶠ[atTop]
        fun c ↦ (multivariateGaussian (μ_c c) (cov_c c)).toProbabilityMeasure :=
      hsol_law_nn.mono fun c ⟨_, hc_law⟩ ↦ ProbabilityMeasure.toMeasure_injective hc_law.map_eq
    have hdo_pm : (⟨P'.map X_do,
          (Measure.isProbabilityMeasure_map_iff hdo_law.aemeasurable).2 inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)) =
        (multivariateGaussian (doSingleLimitMean V i₀ α)
          (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective hdo_law.map_eq
    rw [hdo_pm]
    exact hp_nn.congr' hev_pm.symm
  exact ⟨hdo_law, hunit_nn, hsol_law_nn, hμ_nn, hcov_nn, hdist, hp_nn⟩

/-- Dynamical `VAR` / `T`-transform hard-`do` limit (`04-interventions.tex`, line 143):
under eventual stability `hStab` of the forced `VAR`s `(singleForcing i₀ c c.2 α).toIntervenedVAR V`
and submatrix invertibility `hSub`, for all sufficiently large forcing intensities `c : ℝ≥0` the
`T`-transformed forced `VAR` trajectories `tTransform (forcingMean ...) (X_c c)` equilibrate in
distribution to the forced SCM solution `forcingSCMSol`, which in turn converges in distribution as
`c → +∞` to the exact hard-`do` solution `X_do` of `hasLaw_gaussian_varSCM_doSingle`. -/
theorem tendsto_singleForcing_var_doSingle {p : ℕ} (V : VectorAR ι p) (i₀ : ι) (α : ℝ)
    (hSub : IsUnit (V.lagOne.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).det)
    (hStab : ∀ᶠ c : ℝ≥0 in atTop,
      ((singleForcing i₀ (c : ℝ) c.2 α).toIntervenedVAR V).IsStable)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    {X_c : ℝ≥0 → ℤ → Ω → EuclideanSpace ℝ ι}
    (hX_sol : ∀ᶠ c : ℝ≥0 in atTop,
      (singleForcing i₀ (c : ℝ) c.2 α).IsIntervenedSolution V P (X_c c) u)
    (hX_bound : ∀ᶠ c : ℝ≥0 in atTop,
      ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X_c c t) 2 P ≤ ENNReal.ofReal C)
    (hX_meas : ∀ᶠ c : ℝ≥0 in atTop, ∀ t : ℤ, AEMeasurable (X_c c t) P)
    {X_do utilde : Ω' → EuclideanSpace ℝ ι}
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    (hsol_do : (V.varSCM.toCausalEquations.doSingle i₀ α).IsSolution P' X_do utilde) :
    HasLaw X_do (multivariateGaussian (doSingleLimitMean V i₀ α)
      (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)) P' ∧
      (∀ᶠ c : ℝ≥0 in atTop,
        TendstoInDistribution
          (tTransform (forcingMean V (singleForcing i₀ (c : ℝ) c.2 α)) (X_c c)) atTop
          (forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde) (fun _ ↦ P) P') ∧
      TendstoInDistribution (fun c : ℝ≥0 ↦ forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde)
        atTop X_do (fun _ ↦ P') P' ∧
      Tendsto (fun c : ℝ≥0 ↦
          (multivariateGaussian (forcingMean V (singleForcing i₀ (c : ℝ) c.2 α))
            (forcingCov V (singleForcing i₀ (c : ℝ) c.2 α) covU)).toProbabilityMeasure)
        atTop (𝓝 (multivariateGaussian (doSingleLimitMean V i₀ α)
          (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)).toProbabilityMeasure) := by
  have hcov : covU.PosSemidef := hu.2.2.2.2 ▸ ProbabilityTheory.posSemidef_covMatrix_map hu.2.2.1
  obtain ⟨hdo_law, _, hsol_law_nn, _, _, hdist_nn, hp_nn⟩ :=
    tendsto_singleForcing_scm_doSingle V i₀ α hSub hcov hutilde
      (V.varSCM.toCausalEquations.doSingle_isHardIntervention i₀ α) hsol_do
  have hvar_ev : ∀ᶠ c : ℝ≥0 in atTop,
      TendstoInDistribution
        (tTransform (forcingMean V (singleForcing i₀ (c : ℝ) c.2 α)) (X_c c)) atTop
        (forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde) (fun _ ↦ P) P' := by
    filter_upwards [hStab, hX_sol, hX_bound, hX_meas, hsol_law_nn] with
      c hcf hc_sol hc_bd hc_meas ⟨hc_scm, _⟩
    exact (thm_var_to_scm_forcing V (singleForcing i₀ (c : ℝ) c.2 α) hcf hu hc_sol hc_bd hc_meas
      hutilde hc_scm).2.2
  exact ⟨hdo_law, hvar_ev, hdist_nn, hp_nn⟩

/-- Lower-triangular `p ≤ 2` specialization of `tendsto_singleForcing_var_doSingle`: both the
submatrix invertibility `hSub` and eventual large-`c` stability `hStab` hold automatically. -/
theorem tendsto_singleForcing_var_doSingle_of_lowerTriangular_le_two [LinearOrder ι] {p : ℕ}
    (V : VectorAR ι p) (hlow : ∀ k : Fin p, ∀ i j : ι, i < j → V.lag k i j = 0)
    (hV : V.IsStable) (hp : p ≤ 2) (i₀ : ι) (α : ℝ)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    {X_c : ℝ≥0 → ℤ → Ω → EuclideanSpace ℝ ι}
    (hX_sol : ∀ᶠ c : ℝ≥0 in atTop,
      (singleForcing i₀ (c : ℝ) c.2 α).IsIntervenedSolution V P (X_c c) u)
    (hX_bound : ∀ᶠ c : ℝ≥0 in atTop,
      ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X_c c t) 2 P ≤ ENNReal.ofReal C)
    (hX_meas : ∀ᶠ c : ℝ≥0 in atTop, ∀ t : ℤ, AEMeasurable (X_c c t) P)
    {X_do utilde : Ω' → EuclideanSpace ℝ ι}
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    (hsol_do : (V.varSCM.toCausalEquations.doSingle i₀ α).IsSolution P' X_do utilde) :
    HasLaw X_do (multivariateGaussian (doSingleLimitMean V i₀ α)
      (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)) P' ∧
      (∀ᶠ c : ℝ≥0 in atTop,
        TendstoInDistribution
          (tTransform (forcingMean V (singleForcing i₀ (c : ℝ) c.2 α)) (X_c c)) atTop
          (forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde) (fun _ ↦ P) P') ∧
      TendstoInDistribution (fun c : ℝ≥0 ↦ forcingSCMSol V (singleForcing i₀ (c : ℝ) c.2 α) utilde)
        atTop X_do (fun _ ↦ P') P' ∧
      Tendsto (fun c : ℝ≥0 ↦
          (multivariateGaussian (forcingMean V (singleForcing i₀ (c : ℝ) c.2 α))
            (forcingCov V (singleForcing i₀ (c : ℝ) c.2 α) covU)).toProbabilityMeasure)
        atTop (𝓝 (multivariateGaussian (doSingleLimitMean V i₀ α)
          (doSingleLimitGain V i₀ * covU * (doSingleLimitGain V i₀)ᵀ)).toProbabilityMeasure) := by
  have hlt : V.lagOne.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    rw [VectorAR.lagOne_apply, ite_eq_right hij'.ne, VectorAR.lagSum_apply, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun k _ ↦ hlow k i j hij'
  have hdet_ne : V.lagOne.det ≠ 0 := hV.isUnit_det_lagOne.ne_zero
  rw [Matrix.det_of_isLowerTriangular _ hlt, Finset.prod_ne_zero_iff] at hdet_ne
  have hlt_sub : (V.lagOne.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι)
      Subtype.val).IsLowerTriangular := fun i j hij ↦ hlt hij
  have hSub : IsUnit (V.lagOne.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι)
      Subtype.val).det := by
    rw [Matrix.det_of_isLowerTriangular _ hlt_sub]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdet_ne i.1 (Finset.mem_univ _))
  have hStab : ∀ᶠ c : ℝ≥0 in atTop,
      ((singleForcing i₀ (c : ℝ) c.2 α).toIntervenedVAR V).IsStable :=
    Eventually.of_forall fun c ↦
      (singleForcing i₀ (c : ℝ) c.2 α).isStable_toIntervenedVAR_of_lowerTriangular_le_two
        V hlow hV hp
  exact tendsto_singleForcing_var_doSingle V i₀ α hSub hStab hu hX_sol hX_bound hX_meas hutilde
    hsol_do

end HardDoLimit

end Papers.arxiv_2410_10502
