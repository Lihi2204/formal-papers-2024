module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2406_16787.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# First-Order Perturbation Theory for Simple Matrix Eigenvalues

Smooth implicit-function branch construction and first-order perturbation theory for simple real
eigenvalues of real square matrices under affine perturbation $M_0 + \beta \Delta M$, together
with Taylor remainder estimates and shared continuous-linear-endomorphism infrastructure used by
`Papers.arxiv_2406_16787.FloquetPerturbation`.

## Main declarations

* `endCLM`, `endCLM_apply`, `endCLM_apply_single`, `endCLM_map_exp`, `opNorm_endCLM`:
  $\mathbb{R}$-algebra equivalence between `Matrix ι ι ℝ` and continuous linear endomorphisms of
  `ι → ℝ`, together with entry extraction, matrix exponential, and operator-norm compatibility.
* `contDiffAt_two_sub_linear_isBigO`, `contDiffAt_two_sub_linear_isBigO_real`: second-order Taylor
  remainder $f(\beta) = f(0) + \beta f'(0) + O(\beta^2)$ for $C^2$ functions at $0$.
* `exists_smooth_eigBranch_of_simple`, `simpleEigenvalue_span_and_dot_ne_zero`: local $C^2$
  eigenpair branch and simplicity/biorthogonality properties via the inverse function theorem.
* `simpleEigenvalue_perturbation`, `perurbation_of_eigenvalue`: first-order expansion and local
  smooth branch of a simple real eigenvalue under affine matrix perturbation $M_0 + \beta \Delta M$.

## Source correspondence

* `manuscript_final.tex` (`arXiv:2406.16787v3`), Section `\label{sec:perturbation}`,
  `\label{perurbation_of_eigenvalue}` (Eqs. `\label{perturb_eigenvalue}`):
  `simpleEigenvalue_perturbation`,
  `perurbation_of_eigenvalue`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2406_16787

/-! ### 1. Continuous-linear-endomorphism representation of real matrices -/

section EndCLM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Algebra equivalence identifying real `ι × ι` matrices with continuous linear endomorphisms of
`ι → ℝ`. -/
noncomputable def endCLM : Matrix ι ι ℝ ≃ₐ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i; change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = T x i
    rw [Matrix.toLin'_toMatrix']; rfl
  map_mul' A B := by
    ext x i; change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]; rfl
  map_add' A B := by
    ext x i; change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℝ (Matrix ι ι ℝ) c) x) i =
      (algebraMap ℝ ((ι → ℝ) →L[ℝ] (ι → ℝ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `endCLM A` on a vector `v` equals matrix-vector multiplication `A *ᵥ v`. -/
@[simp]
theorem endCLM_apply (A : Matrix ι ι ℝ) (v : ι → ℝ) : endCLM A v = A *ᵥ v := by rfl

/-- Applying `endCLM A` to a standard basis vector `Pi.single j 1` extracts the entry `A i j`. -/
theorem endCLM_apply_single (A : Matrix ι ι ℝ) (i j : ι) :
    endCLM A (Pi.single j 1) i = A i j := by
  rw [endCLM_apply, Matrix.mulVec_single_one]; rfl

private lemma endCLM_symm_continuous : Continuous (endCLM (ι := ι)).symm := by
  refine continuous_matrix fun i j ↦ ?_
  have h : (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ (endCLM (ι := ι)).symm T i j) =
      fun T ↦ T (Pi.single j 1) i := funext fun T ↦ by
    rw [← endCLM_apply_single ((endCLM (ι := ι)).symm T) i j, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp
    (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1)).continuous

/-- The algebra equivalence `endCLM` intertwines the matrix exponential and the operator
exponential. -/
theorem endCLM_map_exp (A : Matrix ι ι ℝ) :
    endCLM (NormedSpace.exp A) = NormedSpace.exp (endCLM A) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (endCLM A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (endCLM A)
  have hmat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      ((endCLM (ι := ι)).symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (endCLM A) ^ k)) := by
    simpa [Function.comp_def, map_smul, map_pow] using
      hsum.hasSum.map (endCLM (ι := ι)).symm.toAddMonoidHom endCLM_symm_continuous
  rw [hmat.tsum_eq, AlgEquiv.apply_symm_apply]

/-- The operator norm of `endCLM A` equals the induced `L^∞` operator norm of `A`. -/
theorem opNorm_endCLM (A : Matrix ι ι ℝ) :
    ‖endCLM A‖ = (open scoped Matrix.Norms.Operator in ‖A‖) := by
  have h : endCLM A = (Matrix.toLin' A).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v ↦ endCLM_apply A v
  rw [h]
  open scoped Matrix.Norms.Operator in
  exact (Matrix.linfty_opNorm_eq_opNorm A).symm

end EndCLM

/-! ### 2. Second-order Taylor remainder estimates -/

section TaylorAndSmooth

/-- A `C²` function `f : ℝ → E` at `0` with derivative `d` satisfies
`f β - (f 0 + β • d) = O(β ^ 2)` as `β → 0`. -/
theorem contDiffAt_two_sub_linear_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d : E} (hf : ContDiffAt ℝ 2 f 0) (hf' : HasDerivAt f d 0) :
    (fun β : ℝ ↦ f β - (f 0 + β • d)) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2) := by
  obtain ⟨U, hU_open, h0U, hfU⟩ := hf.contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have hf_ball : ContDiffOn ℝ 2 f (Metric.ball 0 r) :=
    hfU.mono fun _ hx ↦ ⟨Or.inr (Set.mem_univ _), hball hx⟩
  have h_littleO := taylor_isLittleO (convex_ball 0 r) (Metric.mem_ball_self hr) hf_ball
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr)] at h_littleO
  have h1 : iteratedDerivWithin 1 f (Metric.ball 0 r) 0 = d := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (Metric.isOpen_ball.uniqueDiffOn)
      (hf.of_le (by norm_cast)) (Metric.mem_ball_self hr), iteratedDeriv_one, hf'.deriv]
  have h_taylor (β : ℝ) : taylorWithinEval f 2 (Metric.ball 0 r) 0 β =
      (f 0 + β • d) + ((2 : ℝ)⁻¹ * β ^ 2) • iteratedDerivWithin 2 f (Metric.ball 0 r) 0 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
      iteratedDerivWithin_zero, sub_zero, Nat.factorial_one, one_mul, pow_one, h1,
      Nat.factorial_two, Nat.cast_ofNat]
  have hrem : (fun β : ℝ ↦ f β - taylorWithinEval f 2 (Metric.ball 0 r) 0 β) =O[𝓝 (0 : ℝ)]
      (fun β ↦ β ^ 2) := by simpa [sub_zero] using h_littleO.isBigO
  have hquad : (fun β : ℝ ↦
      ((2 : ℝ)⁻¹ * β ^ 2) • iteratedDerivWithin 2 f (Metric.ball 0 r) 0) =O[𝓝 (0 : ℝ)]
        (fun β ↦ β ^ 2) := by
    refine Asymptotics.IsBigO.of_bound
      ((2 : ℝ)⁻¹ * ‖iteratedDerivWithin 2 f (Metric.ball 0 r) 0‖) (Eventually.of_forall fun β ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (sq_nonneg β), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg β)]
    exact le_of_eq (by ring)
  refine (hrem.add hquad).congr' (Eventually.of_forall fun β ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [h_taylor β]; abel

/-- Real-valued specialization of `contDiffAt_two_sub_linear_isBigO`. -/
theorem contDiffAt_two_sub_linear_isBigO_real {f : ℝ → ℝ} {d : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hf' : HasDerivAt f d 0) :
    (fun β : ℝ ↦ f β - (f 0 + β * d)) =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2) := by
  simpa [smul_eq_mul] using contDiffAt_two_sub_linear_isBigO hf hf'

end TaylorAndSmooth

/-! ### 3. Local smooth eigenpair branch via the inverse function theorem -/

section SmoothEigBranch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def eigSystemMap (B : ℝ → Matrix ι ι ℝ) (u₀ v₀ : ι → ℝ) :
    ℝ × ℝ × (ι → ℝ) → ℝ × ℝ × (ι → ℝ) :=
  fun p ↦ (p.1, u₀ ⬝ᵥ p.2.2 - u₀ ⬝ᵥ v₀, B p.1 *ᵥ p.2.2 - p.2.1 • p.2.2)

private noncomputable def eigSystemDeriv (M₀ B' : Matrix ι ι ℝ) (u₀ v₀ : ι → ℝ) (lam₀ : ℝ) :
    ℝ × ℝ × (ι → ℝ) →ₗ[ℝ] ℝ × ℝ × (ι → ℝ) where
  toFun q := (q.1, u₀ ⬝ᵥ q.2.2, M₀ *ᵥ q.2.2 + q.1 • (B' *ᵥ v₀) - (lam₀ • q.2.2 + q.2.1 • v₀))
  map_add' q₁ q₂ := by
    refine Prod.ext rfl (Prod.ext (dotProduct_add u₀ q₁.2.2 q₂.2.2) ?_)
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul, smul_add]; abel
  map_smul' c q := by
    refine Prod.ext rfl (Prod.ext (by simp [dotProduct_smul, smul_eq_mul]) ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_assoc, smul_add, smul_sub,
      RingHom.id_apply]
    rw [smul_comm lam₀ c q.2.2]

private noncomputable def dotLinear (u₀ : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun w := u₀ ⬝ᵥ w
  map_add' := dotProduct_add u₀
  map_smul' c w := by simp [dotProduct_smul, smul_eq_mul]

private lemma contDiffAt_eigSystemMap (B : ℝ → Matrix ι ι ℝ) (u₀ v₀ : ι → ℝ) (lam₀ : ℝ)
    (hB : ContDiffAt ℝ 2 (fun β ↦ endCLM (B β)) 0) :
    ContDiffAt ℝ 2 (eigSystemMap B u₀ v₀) (0, lam₀, v₀) := by
  let p1 : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let p2 : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let pv : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have h1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × (ι → ℝ) ↦ p.1) (0, lam₀, v₀) :=
    p1.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × (ι → ℝ) ↦ u₀ ⬝ᵥ p.2.2 - u₀ ⬝ᵥ v₀) (0, lam₀, v₀) :=
    (((dotLinear u₀).toContinuousLinearMap.comp pv).contDiff.contDiffAt).sub contDiffAt_const
  have heval : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × (ι → ℝ) ↦ B p.1 *ᵥ p.2.2) (0, lam₀, v₀) := by
    change ContDiffAt ℝ 2 (fun p : ℝ × ℝ × (ι → ℝ) ↦ endCLM (B (p1 p)) (pv p)) (0, lam₀, v₀)
    exact (hB.comp (0, lam₀, v₀) p1.contDiff.contDiffAt).clm_apply pv.contDiff.contDiffAt
  have hsmul : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × (ι → ℝ) ↦ p.2.1 • p.2.2) (0, lam₀, v₀) :=
    p2.contDiff.contDiffAt.smul pv.contDiff.contDiffAt
  exact h1.prodMk (h2.prodMk (heval.sub hsmul))

private lemma hasFDerivAt_eigSystemMap (B : ℝ → Matrix ι ι ℝ) (B' : Matrix ι ι ℝ)
    (u₀ v₀ : ι → ℝ) (lam₀ : ℝ)
    (hB : HasDerivAt (fun β ↦ endCLM (B β)) (endCLM B') 0) :
    HasFDerivAt (eigSystemMap B u₀ v₀)
      (eigSystemDeriv (B 0) B' u₀ v₀ lam₀).toContinuousLinearMap (0, lam₀, v₀) := by
  let p1 : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let p2 : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let pv : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let Lu : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ := (dotLinear u₀).toContinuousLinearMap.comp pv
  have hB_fd := hB.hasFDerivAt.comp (0, lam₀, v₀) p1.hasFDerivAt
  have heval := hB_fd.clm_apply pv.hasFDerivAt
  have hsmul := (p2.hasFDerivAt (x := (0, lam₀, v₀))).smul (pv.hasFDerivAt (x := (0, lam₀, v₀)))
  refine (p1.hasFDerivAt.prodMk
    ((Lu.hasFDerivAt.sub_const (u₀ ⬝ᵥ v₀)).prodMk (heval.sub hsmul))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [eigSystemDeriv, Lu, dotLinear, pv]
  · simp [eigSystemDeriv, endCLM_apply, p1, p2, pv]

omit [DecidableEq ι] in
private lemma injective_eigSystemDeriv {M₀ B' : Matrix ι ι ℝ} {u₀ v₀ : ι → ℝ} {lam₀ : ℝ}
    (hu₀ : u₀ ᵥ* M₀ = lam₀ • u₀) (huv : u₀ ⬝ᵥ v₀ ≠ 0)
    (hker : ∀ w : ι → ℝ, M₀ *ᵥ w = lam₀ • w → ∃ c : ℝ, w = c • v₀) :
    Function.Injective (eigSystemDeriv M₀ B' u₀ v₀ lam₀) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨dt, dl, dv⟩ hq
  have hdt : dt = 0 := congrArg Prod.fst hq
  have hnorm : u₀ ⬝ᵥ dv = 0 := congrArg (fun z ↦ z.2.1) hq
  have hvec : M₀ *ᵥ dv + dt • (B' *ᵥ v₀) - (lam₀ • dv + dl • v₀) = 0 :=
    congrArg (fun z ↦ z.2.2) hq
  subst hdt; rw [zero_smul, add_zero, sub_eq_zero] at hvec
  have hdot : u₀ ⬝ᵥ (M₀ *ᵥ dv) = u₀ ⬝ᵥ (lam₀ • dv + dl • v₀) := congrArg (u₀ ⬝ᵥ ·) hvec
  rw [Matrix.dotProduct_mulVec, hu₀, smul_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_smul, hnorm, smul_zero, zero_add, smul_eq_mul] at hdot
  have hdl : dl = 0 := (mul_eq_zero.mp hdot.symm).resolve_right huv
  subst hdl; rw [zero_smul, add_zero] at hvec
  obtain ⟨c, hdv⟩ := hker dv hvec
  have hc : c = 0 := (mul_eq_zero.mp (by
    simpa [hdv, dotProduct_smul, smul_eq_mul] using hnorm)).resolve_right huv
  simp [hdv, hc]

/-- **Local smooth eigenpair branch** for a `C²` matrix family `B`: if `lam₀` is a simple real
eigenvalue of `B 0` with one-dimensional right eigenspace spanned by `v₀` and left eigenvector
`u₀` satisfying `u₀ ⬝ᵥ v₀ ≠ 0`, then on an open interval `(-δ, δ)` there exist `C²` branches
`(lam β, vec β)` of eigenpairs of `B β` normalized by `u₀ ⬝ᵥ vec β = u₀ ⬝ᵥ v₀` with
`deriv lam 0 = (u₀ ⬝ᵥ (B' *ᵥ v₀)) / (u₀ ⬝ᵥ v₀)`. -/
theorem exists_smooth_eigBranch_of_simple
    (B : ℝ → Matrix ι ι ℝ) (B' : Matrix ι ι ℝ) (u₀ v₀ : ι → ℝ) (lam₀ : ℝ)
    (hB_smooth : ContDiffAt ℝ 2 (fun β ↦ endCLM (B β)) 0)
    (hB_deriv : HasDerivAt (fun β ↦ endCLM (B β)) (endCLM B') 0)
    (hu₀ : u₀ ᵥ* B 0 = lam₀ • u₀) (hv₀ : B 0 *ᵥ v₀ = lam₀ • v₀) (huv : u₀ ⬝ᵥ v₀ ≠ 0)
    (hker : ∀ w : ι → ℝ, B 0 *ᵥ w = lam₀ • w → ∃ c : ℝ, w = c • v₀) :
    ∃ δ > (0 : ℝ), ∃ (lam : ℝ → ℝ) (vec : ℝ → (ι → ℝ)),
      lam 0 = lam₀ ∧ vec 0 = v₀ ∧
      (∀ β ∈ Set.Ioo (-δ) δ, B β *ᵥ vec β = lam β • vec β ∧ u₀ ⬝ᵥ vec β = u₀ ⬝ᵥ v₀) ∧
      ContDiffAt ℝ 2 lam 0 ∧ ContDiffAt ℝ 2 vec 0 ∧
      HasDerivAt lam ((u₀ ⬝ᵥ (B' *ᵥ v₀)) / (u₀ ⬝ᵥ v₀)) 0 := by
  let F := eigSystemMap B u₀ v₀
  let DF := eigSystemDeriv (B 0) B' u₀ v₀ lam₀
  let DF_eq : (ℝ × ℝ × (ι → ℝ)) ≃L[ℝ] (ℝ × ℝ × (ι → ℝ)) :=
    (LinearEquiv.ofInjectiveEndo DF (injective_eigSystemDeriv hu₀ huv hker)).toContinuousLinearEquiv
  have hF_smooth : ContDiffAt ℝ 2 F (0, lam₀, v₀) :=
    contDiffAt_eigSystemMap B u₀ v₀ lam₀ hB_smooth
  have hF_fderiv : HasFDerivAt F (DF_eq : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ)))
      (0, lam₀, v₀) :=
    (hasFDerivAt_eigSystemMap B B' u₀ v₀ lam₀ hB_deriv).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hF_strict : HasStrictFDerivAt F (DF_eq : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ)))
      (0, lam₀, v₀) := hF_smooth.hasStrictFDerivAt hF_fderiv (by simp)
  have hF0 : F (0, lam₀, v₀) = (0, 0, 0) := by simp [F, eigSystemMap, hv₀]
  let g := hF_smooth.localInverse hF_fderiv (by simp)
  have hg_smooth : ContDiffAt ℝ 2 g (0, 0, 0) := by
    simpa [hF0] using hF_smooth.to_localInverse hF_fderiv (by simp)
  have hg_right : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ), (0 : ι → ℝ)), F (g q) = q := by
    dsimp only [g, ContDiffAt.localInverse]
    simpa [hF0] using hF_strict.eventually_right_inverse
  have hg_deriv : HasFDerivAt g (DF_eq.symm : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ)))
      (0, 0, 0) := by
    have h := (hF_smooth.hasStrictFDerivAt hF_fderiv (by simp)).to_localInverse.hasFDerivAt
    change HasFDerivAt g (DF_eq.symm : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ)))
      (F (0, lam₀, v₀)) at h
    rwa [hF0] at h
  let lam : ℝ → ℝ := fun β ↦ (g (β, 0, 0)).2.1
  let vec : ℝ → (ι → ℝ) := fun β ↦ (g (β, 0, 0)).2.2
  have hg0 : g (0, 0, 0) = (0, lam₀, v₀) := by
    simpa [hF0] using hF_smooth.localInverse_apply_image hF_fderiv (by simp)
  let line : ℝ → ℝ × ℝ × (ι → ℝ) := fun β ↦ (β, 0, 0)
  have hline_smooth : ContDiffAt ℝ 2 line 0 :=
    contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)
  have hg_line_smooth : ContDiffAt ℝ 2 (fun β ↦ g (line β)) 0 :=
    hg_smooth.comp (f := line) (0 : ℝ) hline_smooth
  let projL : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let projV : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hline_smooth.continuousAt.tendsto.eventually hg_right)
  refine ⟨δ, hδ, lam, vec, by simp [lam, hg0], by simp [vec, hg0], fun β hβ ↦ ?_,
    projL.contDiff.contDiffAt.comp (0 : ℝ) hg_line_smooth,
    projV.contDiff.contDiffAt.comp (0 : ℝ) hg_line_smooth, ?_⟩
  · have hFβ := hball (by simpa [Real.dist_eq, abs_lt] using hβ)
    have hβ1 : (g (line β)).1 = β := congrArg Prod.fst hFβ
    have hvec_eq : B (g (line β)).1 *ᵥ vec β - lam β • vec β = 0 := congrArg (fun z ↦ z.2.2) hFβ
    rw [hβ1, sub_eq_zero] at hvec_eq
    exact ⟨hvec_eq, sub_eq_zero.mp (congrArg (fun z ↦ z.2.1) hFβ)⟩
  · have hline_deriv : HasDerivAt line (1, (0 : ℝ), (0 : ι → ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ι → ℝ)))
    have hg_line_deriv := hg_deriv.comp_hasDerivAt_of_eq (0 : ℝ) hline_deriv rfl
    have hlam_deriv : HasDerivAt lam (projL (DF_eq.symm (1, 0, 0))) 0 :=
      projL.hasFDerivAt.comp_hasDerivAt 0 hg_line_deriv
    have heq : DF (DF_eq.symm (1, 0, 0)) = (1, 0, 0) := DF_eq.apply_symm_apply (1, 0, 0)
    have hdt : (DF_eq.symm (1, 0, 0)).1 = 1 := congrArg Prod.fst heq
    have hv_eq : B 0 *ᵥ (DF_eq.symm (1, 0, 0)).2.2 + (DF_eq.symm (1, 0, 0)).1 • (B' *ᵥ v₀) -
        (lam₀ • (DF_eq.symm (1, 0, 0)).2.2 + (DF_eq.symm (1, 0, 0)).2.1 • v₀) = 0 :=
      congrArg (fun z ↦ z.2.2) heq
    rw [hdt, one_smul, sub_eq_zero] at hv_eq
    have hdot := congrArg (u₀ ⬝ᵥ ·) hv_eq
    rw [dotProduct_add, Matrix.dotProduct_mulVec, hu₀, smul_dotProduct, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
    have hval : projL (DF_eq.symm (1, 0, 0)) = (u₀ ⬝ᵥ (B' *ᵥ v₀)) / (u₀ ⬝ᵥ v₀) :=
      (eq_div_iff huv).mpr (by change (DF_eq.symm (1, 0, 0)).2.1 * (u₀ ⬝ᵥ v₀) = _; linarith)
    rwa [hval] at hlam_deriv

end SmoothEigBranch

/-! ### 4. Simplicity, biorthogonality, and characteristic-polynomial continuity -/

section SimpleLinearAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a simple real eigenvalue `lam₀` of `M₀` with nonzero left eigenvector `u₀` and nonzero
right eigenvector `v₀`, the right eigenspace is spanned by `v₀` and `u₀ ⬝ᵥ v₀ ≠ 0`. -/
theorem simpleEigenvalue_span_and_dot_ne_zero {M₀ : Matrix ι ι ℝ} {lam₀ : ℝ}
    {u₀ v₀ : ι → ℝ} (hsimp : M₀.IsSimpleEigenvalue (lam₀ : ℂ))
    (hu₀ : u₀ ᵥ* M₀ = lam₀ • u₀) (hu₀_ne : u₀ ≠ 0)
    (hv₀ : M₀ *ᵥ v₀ = lam₀ • v₀) (hv₀_ne : v₀ ≠ 0) :
    (∀ w : ι → ℝ, M₀ *ᵥ w = lam₀ • w → ∃ c : ℝ, w = c • v₀) ∧ u₀ ⬝ᵥ v₀ ≠ 0 := by
  have hroot : M₀.charpoly.rootMultiplicity lam₀ = 1 := by
    rwa [Matrix.isSimpleEigenvalue_iff, Matrix.rootMultiplicity_charpoly_ofReal] at hsimp
  have hdim_max : Module.finrank ℝ (Module.End.maxGenEigenspace (Matrix.toLin' M₀) lam₀) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hroot]
  have hv_mem : v₀ ∈ Module.End.eigenspace (Matrix.toLin' M₀) lam₀ := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hv₀]
  have hspan_le : ℝ ∙ v₀ ≤ Module.End.eigenspace (Matrix.toLin' M₀) lam₀ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem
  have hspan_eq_max : ℝ ∙ v₀ = Module.End.maxGenEigenspace (Matrix.toLin' M₀) lam₀ :=
    Submodule.eq_of_le_of_finrank_eq (hspan_le.trans Module.End.eigenspace_le_maxGenEigenspace)
      (by rw [finrank_span_singleton hv₀_ne, hdim_max])
  have hspan_eq_eig : ℝ ∙ v₀ = Module.End.eigenspace (Matrix.toLin' M₀) lam₀ :=
    le_antisymm hspan_le (Module.End.eigenspace_le_maxGenEigenspace.trans hspan_eq_max.symm.le)
  refine ⟨fun w hw ↦ ?_, fun huv0 ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (by rwa [hspan_eq_eig, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply])
    exact ⟨c, rfl⟩
  · let L : Module.End ℝ (ι → ℝ) := Matrix.toLin' M₀ - lam₀ • 1
    have hL (w : ι → ℝ) : L w = M₀ *ᵥ w - lam₀ • w := by simp [L]
    have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
      dsimp only [L]
      rw [← Module.End.eigenspace_def, ← hspan_eq_eig, finrank_span_singleton hv₀_ne]
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hker_dim, Module.finrank_fintype_fun_eq_card] at hrk
    have hrange_le : LinearMap.range L ≤ LinearMap.ker (dotLinear u₀) := by
      rintro _ ⟨w, rfl⟩
      change u₀ ⬝ᵥ L w = 0
      rw [hL, dotProduct_sub, Matrix.dotProduct_mulVec, hu₀, smul_dotProduct, dotProduct_smul,
        sub_self]
    have hdot_surj : Function.Surjective (dotLinear u₀) := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu₀_ne
      refine fun r ↦ ⟨(r / u₀ i₀) • Pi.single i₀ 1, ?_⟩
      change u₀ ⬝ᵥ ((r / u₀ i₀) • Pi.single i₀ 1) = r
      rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, div_mul_cancel₀ _ hi₀]
    have hrk_dot := LinearMap.finrank_range_add_finrank_ker (dotLinear u₀)
    rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_self] at hrk_dot
    have hrange_eq : LinearMap.range L = LinearMap.ker (dotLinear u₀) :=
      Submodule.eq_of_le_of_finrank_eq hrange_le (by omega)
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hrange_eq ▸ (LinearMap.mem_ker.mpr huv0))
    have hw_max : w ∈ Module.End.maxGenEigenspace (Matrix.toLin' M₀) lam₀ := by
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨2, ?_⟩
      change (L ^ 2) w = 0
      rw [pow_two, mul_apply_eq_comp, hw, hL, hv₀, sub_self]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_eq_max ▸ hw_max)
    exact hv₀_ne (by rw [← hw, map_smul, hL, hv₀, sub_self, smul_zero])

private lemma symm_finrank_eigenspace_eq_one_props {M₀ : Matrix ι ι ℝ} (hSymm : M₀.IsSymm)
    {lam₀ : ℝ} (hdim : Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' M₀) lam₀) = 1) :
    M₀.IsSimpleEigenvalue (lam₀ : ℂ) := by
  let L : Module.End ℝ (ι → ℝ) := Matrix.toLin' M₀ - lam₀ • 1
  have hL (w : ι → ℝ) : L w = M₀ *ᵥ w - lam₀ • w := by simp [L]
  have hL_symm (x y : ι → ℝ) : L x ⬝ᵥ y = x ⬝ᵥ L y := by
    rw [hL, hL, sub_dotProduct, dotProduct_sub, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose M₀ x, hSymm.eq, smul_dotProduct, dotProduct_smul]
  have hgen : ∀ (k : ℕ) (w : ι → ℝ), (L ^ k) w = 0 → L w = 0 := by
    intro k; induction k with
    | zero => intro w hw; simp at hw; simp [hw]
    | succ k ih =>
      rcases k with _ | k
      · intro w hw; simpa using hw
      · intro w hw
        have hL2 : L (L w) = 0 := ih (L w) (by simpa [pow_succ, mul_apply_eq_comp] using hw)
        have hdot : L w ⬝ᵥ L w = 0 := by rw [hL_symm w (L w), hL2, dotProduct_zero]
        ext i; exact mul_self_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (L w j)).mp hdot i
            (Finset.mem_univ i))
  have hmax_eq : Module.End.maxGenEigenspace (Matrix.toLin' M₀) lam₀ =
      Module.End.eigenspace (Matrix.toLin' M₀) lam₀ := by
    refine le_antisymm (fun w hw ↦ ?_) Module.End.eigenspace_le_maxGenEigenspace
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hw
    rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
    change L w = 0
    exact hgen k w hk
  rw [Matrix.isSimpleEigenvalue_iff, Matrix.rootMultiplicity_charpoly_ofReal,
    ← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hmax_eq, hdim]

private lemma isSimpleEigenvalue_of_isRoot_derivative_ne_zero {A : Matrix ι ι ℝ} {r : ℝ}
    (hroot : A.charpoly.IsRoot r) (hderiv : (Polynomial.derivative A.charpoly).eval r ≠ 0) :
    A.IsSimpleEigenvalue (r : ℂ) := by
  rw [Matrix.isSimpleEigenvalue_iff, Matrix.rootMultiplicity_charpoly_ofReal]
  have hmon : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hge1 : 1 ≤ A.charpoly.rootMultiplicity r :=
    (Polynomial.rootMultiplicity_pos hmon).mpr hroot
  have hnot_gt : ¬ 1 < A.charpoly.rootMultiplicity r := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hmon]; exact fun h ↦ hderiv h.2
  omega

private lemma continuous_charpoly_coeff (M₀ ΔM : Matrix ι ι ℝ) (k : ℕ) :
    Continuous (fun β : ℝ ↦ (M₀ + β • ΔM).charpoly.coeff k) := by
  have hprod : ∀ (s : Finset ι) (σ : Equiv.Perm ι) (m : ℕ), Continuous (fun β : ℝ ↦
      (∏ i ∈ s, (Matrix.charmatrix (M₀ + β • ΔM)) (σ i) i).coeff m) := by
    intro s σ m; induction s using Finset.induction_on generalizing m with
    | empty => simp only [Finset.prod_empty, Polynomial.coeff_one]; exact continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine continuous_finsetSum _ fun p _ ↦ Continuous.mul ?_ (ih p.2)
      by_cases hσ : σ a = a
      · simp only [hσ, Matrix.charmatrix_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        exact continuous_const.sub (by
          split_ifs; exacts [continuous_const.add (continuous_id.mul continuous_const),
            continuous_const])
      · simp only [Matrix.charmatrix_apply_ne _ _ _ hσ, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Polynomial.coeff_neg, Polynomial.coeff_C]
        split_ifs
        exacts [(continuous_const.add (continuous_id.mul continuous_const)).neg, continuous_const]
  have hchar (β : ℝ) : (M₀ + β • ΔM).charpoly = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ) •
      ∏ i : ι, (Matrix.charmatrix (M₀ + β • ΔM)) (σ i) i := by
    rw [Matrix.charpoly, Matrix.det_apply]
  have hsign (u : ℤˣ) (p : Polynomial ℝ) : (u • p).coeff k = u • p.coeff k := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  simp_rw [hchar, Polynomial.finsetSum_coeff, hsign]
  exact continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul (hprod Finset.univ σ k) _

private lemma continuousAt_eval_derivative_charpoly {M₀ ΔM : Matrix ι ι ℝ} {lam : ℝ → ℝ}
    (hlam : ContinuousAt lam 0) :
    ContinuousAt (fun β : ℝ ↦ (Polynomial.derivative (M₀ + β • ΔM).charpoly).eval (lam β)) 0 := by
  let N := Fintype.card ι
  have hdeg (β : ℝ) : (Polynomial.derivative (M₀ + β • ΔM).charpoly).natDegree < N + 1 := by
    have h1 : (M₀ + β • ΔM).charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim _
    have h2 : (Polynomial.derivative (M₀ + β • ΔM).charpoly).natDegree ≤
        (M₀ + β • ΔM).charpoly.natDegree - 1 := Polynomial.natDegree_derivative_le _
    omega
  have hev (β : ℝ) : (Polynomial.derivative (M₀ + β • ΔM).charpoly).eval (lam β) =
      ∑ k ∈ Finset.range (N + 1),
        ((k + 1 : ℕ) : ℝ) * (M₀ + β • ΔM).charpoly.coeff (k + 1) * (lam β) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (hdeg β)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative]; push_cast; ring
  simp_rw [hev]
  exact tendsto_finsetSum _ fun k _ ↦
    (continuousAt_const.mul (continuous_charpoly_coeff M₀ ΔM (k + 1)).continuousAt).mul (hlam.pow k)

end SimpleLinearAlgebra

/-! ### 5. Perturbation of simple eigenvalues -/

section Theorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Perturbation of a simple eigenvalue** (general non-symmetric version): if a real square matrix
`M₀` has a simple real eigenvalue `lam₀` (`M₀.IsSimpleEigenvalue (lam₀ : ℂ)`) with nonzero left
eigenvector `u` (`u ᵥ* M₀ = lam₀ • u`) and nonzero right eigenvector `v` (`M₀ *ᵥ v = lam₀ • v`),
then for any perturbation matrix `ΔM`, there exists an open interval `(-δ, δ)` supporting a smooth
eigenpair branch `(lam β, vec β)` of `M₀ + β • ΔM` with `lam 0 = lam₀`, `vec 0 = v`, simple
eigenvalue `lam β`, derivative `(u ⬝ᵥ (ΔM *ᵥ v)) / (u ⬝ᵥ v)` at `β = 0`, and quadratic remainder
`O(β ^ 2)`. -/
theorem simpleEigenvalue_perturbation {M₀ : Matrix ι ι ℝ} (ΔM : Matrix ι ι ℝ) {lam₀ : ℝ}
    {u v : ι → ℝ} (hsimp : M₀.IsSimpleEigenvalue (lam₀ : ℂ))
    (hu : u ᵥ* M₀ = lam₀ • u) (hu0 : u ≠ 0) (hv : M₀ *ᵥ v = lam₀ • v) (hv0 : v ≠ 0) :
    ∃ δ > (0 : ℝ), ∃ (lam : ℝ → ℝ) (vec : ℝ → (ι → ℝ)),
      lam 0 = lam₀ ∧ vec 0 = v ∧
      (∀ β ∈ Set.Ioo (-δ) δ,
        (M₀ + β • ΔM) *ᵥ vec β = lam β • vec β ∧ vec β ≠ 0 ∧
        (M₀ + β • ΔM).IsSimpleEigenvalue (lam β : ℂ)) ∧
      HasDerivAt lam ((u ⬝ᵥ (ΔM *ᵥ v)) / (u ⬝ᵥ v)) 0 ∧
      (fun β : ℝ ↦ lam β - (lam₀ + β * ((u ⬝ᵥ (ΔM *ᵥ v)) / (u ⬝ᵥ v)))) =O[𝓝 (0 : ℝ)]
        (fun β ↦ β ^ 2) := by
  obtain ⟨hker, huv⟩ := simpleEigenvalue_span_and_dot_ne_zero hsimp hu hu0 hv hv0
  let B : ℝ → Matrix ι ι ℝ := fun β ↦ M₀ + β • ΔM
  have hfun : (fun β : ℝ ↦ endCLM (B β)) = fun β ↦ endCLM M₀ + β • endCLM ΔM :=
    funext fun β ↦ by simp [B, map_add, map_smul]
  have hB_smooth : ContDiffAt ℝ 2 (fun β ↦ endCLM (B β)) 0 := by
    rw [hfun]; exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hB_deriv : HasDerivAt (fun β ↦ endCLM (B β)) (endCLM ΔM) 0 := by
    rw [hfun]
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (endCLM ΔM)).const_add (endCLM M₀)
    exact h.congr_deriv (one_smul ℝ (endCLM ΔM))
  obtain ⟨δ₁, hδ₁, lam, vec, hlam0, hvec0, hbr, hlam_smooth, _, hlam_deriv⟩ :=
    exists_smooth_eigBranch_of_simple B ΔM u v lam₀ hB_smooth hB_deriv
      (by simpa [B] using hu) (by simpa [B] using hv) huv (by simpa [B] using hker)
  have hder0 : (Polynomial.derivative M₀.charpoly).eval lam₀ ≠ 0 := by
    have hmult : M₀.charpoly.rootMultiplicity lam₀ = 1 := by
      rwa [Matrix.isSimpleEigenvalue_iff, Matrix.rootMultiplicity_charpoly_ofReal] at hsimp
    have hmon : M₀.charpoly ≠ 0 := (Matrix.charpoly_monic M₀).ne_zero
    have hroot0 : M₀.charpoly.IsRoot lam₀ := (Polynomial.rootMultiplicity_pos hmon).mp (by omega)
    intro h0
    have hlt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hmon).mpr ⟨hroot0, h0⟩
    omega
  obtain ⟨δ₂, hδ₂, hder_ball⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_eval_derivative_charpoly hlam_smooth.continuousAt).eventually_ne
      (by simpa [hlam0] using hder0))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lam, vec, hlam0, hvec0, fun β hβ ↦ ?_, hlam_deriv, ?_⟩
  · have hβ₁ : β ∈ Set.Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hβ.1, min_le_left δ₁ δ₂], lt_of_lt_of_le hβ.2 (min_le_left _ _)⟩
    obtain ⟨heig, hdot_eq⟩ := hbr β hβ₁
    have hvec_ne : vec β ≠ 0 := fun h0 ↦ huv (by rw [← hdot_eq, h0, dotProduct_zero])
    have hroot : (M₀ + β • ΔM).charpoly.IsRoot (lam β) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vec β, hvec_ne, heig⟩)
    have hdist : dist β 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hβ.1, min_le_right δ₁ δ₂], lt_of_lt_of_le hβ.2 (min_le_right _ _)⟩
    exact ⟨heig, hvec_ne, isSimpleEigenvalue_of_isRoot_derivative_ne_zero hroot (hder_ball hdist)⟩
  · simpa [hlam0] using contDiffAt_two_sub_linear_isBigO_real hlam_smooth hlam_deriv

/-- **Perturbation of simple eigenvalues** (symmetric case): if `M₀` is real symmetric
(`M₀.IsSymm`) and `lam₀` has geometric multiplicity `1`, with nonzero left and right eigenvectors
`u` and `v`, then for any perturbation `ΔM` the perturbed eigenvalue branch satisfies
`lam β = lam₀ + β * ((u ⬝ᵥ (ΔM *ᵥ v)) / (u ⬝ᵥ v)) + O(β ^ 2)` on an open interval `(-δ, δ)`. -/
theorem perurbation_of_eigenvalue {M₀ : Matrix ι ι ℝ} (ΔM : Matrix ι ι ℝ) {lam₀ : ℝ}
    {u v : ι → ℝ} (hSymm : M₀.IsSymm)
    (hdim : Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' M₀) lam₀) = 1)
    (hu : u ᵥ* M₀ = lam₀ • u) (hu0 : u ≠ 0) (hv : M₀ *ᵥ v = lam₀ • v) (hv0 : v ≠ 0) :
    ∃ δ > (0 : ℝ), ∃ (lam : ℝ → ℝ) (vec : ℝ → (ι → ℝ)),
      lam 0 = lam₀ ∧ vec 0 = v ∧
      (∀ β ∈ Set.Ioo (-δ) δ,
        (M₀ + β • ΔM) *ᵥ vec β = lam β • vec β ∧ vec β ≠ 0 ∧
        (M₀ + β • ΔM).IsSimpleEigenvalue (lam β : ℂ)) ∧
      HasDerivAt lam ((u ⬝ᵥ (ΔM *ᵥ v)) / (u ⬝ᵥ v)) 0 ∧
      (fun β : ℝ ↦ lam β - (lam₀ + β * ((u ⬝ᵥ (ΔM *ᵥ v)) / (u ⬝ᵥ v)))) =O[𝓝 (0 : ℝ)]
        (fun β ↦ β ^ 2) :=
  simpleEigenvalue_perturbation ΔM (symm_finrank_eigenspace_eq_one_props hSymm hdim)
    hu hu0 hv hv0

end Theorem1

end Papers.arxiv_2406_16787
