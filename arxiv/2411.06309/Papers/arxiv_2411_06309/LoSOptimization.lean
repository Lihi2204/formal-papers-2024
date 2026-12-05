module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v1), https://arxiv.org/abs/2411.06309v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2411_06309.ChannelModel

/-!
# Line-of-Sight Channel Gain Optimization and Phase-Shift Repair

This module formalizes the deterministic Line-of-Sight (LoS) multi-RIS channel factorization,
global D-RIS and unitary BD-RIS phase-shift optimization for both the physics-compliant and
widely used channel models, the suboptimal physics-compliant channel gain induced by the widely
used phase solution, and the sharp repair (with a concrete non-degenerate counterexample) of the
phase-shift formula in Nerini–Gradoni–Clerckx (`arXiv:2411.06309v1`), all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2411_06309.outerProd`, `Papers.arxiv_2411_06309.l2_opNorm_outerProd`,
  `Papers.arxiv_2411_06309.l2_opNorm_outerProd_sq`,
  `Papers.arxiv_2411_06309.IsUnitModulusVec`,
  `Papers.arxiv_2411_06309.l2_opNorm_outerProd_sq_of_unitModulus`: unconjugated outer-product
  matrices `a bᵀ`, unit-modulus steering vectors, and exact Euclidean operator-norm formulas.
* `Papers.arxiv_2411_06309.losLinkMatrix`, `Papers.arxiv_2411_06309.totalPathGain`,
  `Papers.arxiv_2411_06309.losVecIn`, `Papers.arxiv_2411_06309.losVecOut`,
  `Papers.arxiv_2411_06309.bilinearForm`: LoS rank-one hop matrices, total multi-hop path gain,
  incoming/outgoing RIS steering vectors, and unconjugated bilinear scalar factors `bᵀ M a`.
* `Papers.arxiv_2411_06309.channelPhysics_los_eq`,
  `Papers.arxiv_2411_06309.channelWidelyUsed_los_eq`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_los_sq`: rank-one outer-product
  factorization and spectral-norm decomposition of multi-RIS LoS channels.
* `Papers.arxiv_2411_06309.losOptPhase`,
  `Papers.arxiv_2411_06309.norm_bilinearForm_sub_one_sq_le`,
  `Papers.arxiv_2411_06309.norm_bilinearForm_diagPhase_losOptPhase_sub_one_sq`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_losOptPhase_sq`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_los_sq_le_of_unitary`: repaired globally
  optimal D-RIS phase shift and tightness against the unitary BD-RIS upper bound.
* `Papers.arxiv_2411_06309.losPaperLiteralPhase`,
  `Papers.arxiv_2411_06309.losPaperLiteralPhase_counterexample`: literal printed phase-shift
  formula and compiling non-degenerate `L = 2` counterexample (`0 ≠ 1024`).
* `Papers.arxiv_2411_06309.losWidelyUsedOptPhase`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelWidelyUsed_losWidelyUsedOptPhase_sq`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_losWidelyUsedOptPhase_sq`: globally optimal
  widely used LoS phase solution and resulting suboptimal physics-compliant channel gain.

## Source correspondence

* `main.tex`: `\label{sec:gain-los}`, and the
  suboptimal LoS channel gain `H^{Sub}` preceding `\label{eq:EGsub}`.

## Formalization Notes

In `\label{eq:TL}`–`\label{eq:Tell}` of `arXiv:2411.06309v1`, the phase shifts maximizing
`|bᵀ (Θ - I) a|^2` are written with leading term `-arg(bᵀ a)`:
`θ_n = -arg(bᵀ a) - arg(b_n) - arg(a_n)`. Because `bᵀ (Θ - I) a = (∑_n b_n a_n e^{j θ_n}) - bᵀ a`,
constructive alignment with `-bᵀ a` requires `b_n a_n e^{j θ_n}` to share the phase of `-(bᵀ a)`
(a `π` shift from `arg(bᵀ a)` rather than negation), namely
`θ_n = arg(-(bᵀ a)) - arg(b_n) - arg(a_n)` (`losOptPhase`). Under the literal printed formula
(`losPaperLiteralPhase`), taking `L = 2`, `N_R = N_T = N_I = 2`, unit path gains, and all-ones
unit-modulus steering vectors yields `‖H‖^2 = 0`, whereas `\label{eq:proof2}` claims `1024` (which
is achieved by `losOptPhase`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_06309

open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-! ### Outer-Product Matrices, Unit-Modulus Steering Vectors, and Spectral Norm -/

section OuterProduct

/-- Unconjugated outer-product matrix `a bᵀ` with `(i, j)` entry `a i * b j`. -/
def outerProd {m n : Type*} (a : m → ℂ) (b : n → ℂ) : Matrix m n ℂ :=
  Matrix.vecMulVec a b

lemma outerProd_def {m n : Type*} (a : m → ℂ) (b : n → ℂ) :
    outerProd a b = Matrix.vecMulVec a b := by
  rfl

@[simp]
lemma outerProd_apply {m n : Type*} (a : m → ℂ) (b : n → ℂ) (i : m) (j : n) :
    outerProd a b i j = a i * b j := by
  rfl

/-- Rank-one contraction `(a bᵀ) T (c dᵀ) = (bᵀ T c) (a dᵀ)`. -/
lemma outerProd_mul_matrix_mul_outerProd {m n p q : Type*} [Fintype n] [Fintype p]
    (a : m → ℂ) (b : n → ℂ) (T : Matrix n p ℂ) (c : p → ℂ) (d : q → ℂ) :
    outerProd a b * T * outerProd c d = (b ⬝ᵥ (T *ᵥ c)) • outerProd a d := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mulVec_outerProd {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) (x : Fin n → ℂ) :
    outerProd a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerProd_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toLp_star_eq_dotProduct {n : ℕ} (b x : Fin n → ℂ) :
    @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (WithLp.toLp 2 (star b)) (WithLp.toLp 2 x) =
      b ⬝ᵥ x := by
  rw [PiLp.inner_apply]
  simp only [Pi.star_apply, RCLike.inner_apply, starRingEnd_apply, star_star, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_star {n : ℕ} (b : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (star b) : EuclideanSpace ℂ (Fin n))‖ =
      ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin n))‖ := by
  have hsq :
      ‖(WithLp.toLp 2 (star b) : EuclideanSpace ℂ (Fin n))‖ ^ 2 =
        ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Euclidean operator (spectral) norm of a complex outer-product matrix `a bᵀ`:
`‖a bᵀ‖ = ‖a‖₂ ‖b‖₂`. -/
theorem l2_opNorm_outerProd {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    ‖outerProd a b‖ =
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin m))‖ *
        ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin n))‖ := by
  let aLp : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 a
  let bLp : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 b
  let bStarLp : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (star b)
  let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin m) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap (outerProd a b)
  have hT_norm : ‖outerProd a b‖ = ‖T‖ := Matrix.l2_opNorm_def (outerProd a b)
  have hT_apply (x : EuclideanSpace ℂ (Fin n)) :
      T x = (@inner ℂ (EuclideanSpace ℂ (Fin n)) _ bStarLp x) • aLp := by
    have h1 : T x = WithLp.toLp 2 (outerProd a b *ᵥ x.ofLp) := rfl
    have h2 : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ bStarLp x = b ⬝ᵥ x.ofLp :=
      inner_toLp_star_eq_dotProduct b x.ofLp
    rw [h1, mulVec_outerProd, h2]
    rfl
  have hbStar_norm : ‖bStarLp‖ = ‖bLp‖ := norm_toLp_star b
  rw [hT_norm]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (mul_nonneg (norm_nonneg aLp) (norm_nonneg bLp)) fun x ↦ ?_
    rw [hT_apply, norm_smul]
    calc
      ‖@inner ℂ (EuclideanSpace ℂ (Fin n)) _ bStarLp x‖ * ‖aLp‖
          ≤ (‖bStarLp‖ * ‖x‖) * ‖aLp‖ := by gcongr; exact norm_inner_le_norm bStarLp x
      _ = (‖aLp‖ * ‖bLp‖) * ‖x‖ := by rw [hbStar_norm]; ring
  · by_cases hb0 : bStarLp = 0
    · have hb_zero : ‖bLp‖ = 0 := by rw [← hbStar_norm, hb0, norm_zero]
      rw [hb_zero, mul_zero]
      exact norm_nonneg T
    · have hb_pos : 0 < ‖bStarLp‖ := norm_pos_iff.mpr hb0
      have hval : ‖T bStarLp‖ = (‖aLp‖ * ‖bLp‖) * ‖bStarLp‖ := by
        rw [hT_apply bStarLp, norm_smul, inner_self_eq_norm_sq_to_K, norm_pow,
          RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), hbStar_norm]
        ring
      have hbound : ‖T bStarLp‖ ≤ ‖T‖ * ‖bStarLp‖ := T.le_opNorm bStarLp
      rw [hval] at hbound
      exact le_of_mul_le_mul_right hbound hb_pos

/-- Squared spectral norm of an outer-product matrix:
`‖a bᵀ‖^2 = (∑_i |a_i|^2) (∑_j |b_j|^2)`. -/
theorem l2_opNorm_outerProd_sq {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    ‖outerProd a b‖ ^ 2 = (∑ i : Fin m, ‖a i‖ ^ 2) * (∑ j : Fin n, ‖b j‖ ^ 2) := by
  rw [l2_opNorm_outerProd, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]

/-- Predicate asserting that every entry of a complex steering vector has unit modulus. -/
def IsUnitModulusVec {n : Type*} (v : n → ℂ) : Prop :=
  ∀ i, ‖v i‖ = 1

@[simp]
lemma isUnitModulusVec_iff {n : Type*} (v : n → ℂ) :
    IsUnitModulusVec v ↔ ∀ i, ‖v i‖ = 1 := by
  rfl

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

/-- Any phase-steering vector `i ↦ exp(j α_i)` has unit-modulus entries. -/
theorem isUnitModulusVec_exp_I_mul {n : Type*} (α : n → ℝ) :
    IsUnitModulusVec (fun i ↦ Complex.exp (Complex.I * (α i : ℂ))) :=
  fun i ↦ norm_exp_I_mul_ofReal (α i)

private lemma exp_I_mul_arg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

/-- A complex vector has unit-modulus entries if and only if it is of the form
`i ↦ exp(j α_i)` for a real phase profile `α`. -/
theorem isUnitModulusVec_iff_exists_phase {n : Type*} (v : n → ℂ) :
    IsUnitModulusVec v ↔ ∃ α : n → ℝ, v = fun i ↦ Complex.exp (Complex.I * (α i : ℂ)) := by
  constructor
  · exact fun hv ↦
      ⟨fun i ↦ Complex.arg (v i), funext fun i ↦ (exp_I_mul_arg_of_norm_eq_one (hv i)).symm⟩
  · rintro ⟨α, rfl⟩
    exact isUnitModulusVec_exp_I_mul α

lemma sum_norm_sq_of_unitModulus {N : ℕ} {v : Fin N → ℂ} (hv : IsUnitModulusVec v) :
    ∑ i : Fin N, ‖v i‖ ^ 2 = (N : ℝ) := by
  simp [hv _]

lemma norm_toLp_sq_of_unitModulus {N : ℕ} {v : Fin N → ℂ} (hv : IsUnitModulusVec v) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_norm_sq_of_unitModulus hv

lemma norm_toLp_of_unitModulus {N : ℕ} {v : Fin N → ℂ} (hv : IsUnitModulusVec v) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ = Real.sqrt (N : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_of_unitModulus hv]

/-- For unit-modulus steering vectors `a : Fin N_R → ℂ` and `b : Fin N_T → ℂ`,
`‖a bᵀ‖^2 = N_R N_T`. -/
theorem l2_opNorm_outerProd_sq_of_unitModulus {N_R N_T : ℕ}
    {a : Fin N_R → ℂ} {b : Fin N_T → ℂ}
    (ha : IsUnitModulusVec a) (hb : IsUnitModulusVec b) :
    ‖outerProd a b‖ ^ 2 = (N_R : ℝ) * (N_T : ℝ) := by
  rw [l2_opNorm_outerProd_sq, sum_norm_sq_of_unitModulus ha, sum_norm_sq_of_unitModulus hb]

end OuterProduct

/-! ### LoS Multi-RIS Channel Factorization -/

section LoSFactorization

variable {L N_R N_T N_I : ℕ}

/-- Line-of-Sight (LoS) rank-one link matrix `Λ a bᵀ = (Λ : ℂ) • outerProd a b`. -/
def losLinkMatrix {m n : Type*} (Λ : ℝ) (a : m → ℂ) (b : n → ℂ) : Matrix m n ℂ :=
  (Λ : ℂ) • outerProd a b

lemma losLinkMatrix_def {m n : Type*} (Λ : ℝ) (a : m → ℂ) (b : n → ℂ) :
    losLinkMatrix Λ a b = (Λ : ℂ) • outerProd a b := by
  rfl

@[simp]
lemma losLinkMatrix_apply {m n : Type*} (Λ : ℝ) (a : m → ℂ) (b : n → ℂ) (i : m) (j : n) :
    losLinkMatrix Λ a b i j = (Λ : ℂ) * (a i * b j) := by
  rfl

/-- Total multi-hop path gain `Λ = Λ_{RI,L} (∏_{p=0}^{L-2} Λ_{p+2,p+1}) Λ_{IT,1}`. -/
def totalPathGain (Λ_RI : ℝ) (Λ_hop : Fin (L - 1) → ℝ) (Λ_IT : ℝ) : ℝ :=
  Λ_RI * (∏ p : Fin (L - 1), Λ_hop p) * Λ_IT

lemma totalPathGain_def (Λ_RI : ℝ) (Λ_hop : Fin (L - 1) → ℝ) (Λ_IT : ℝ) :
    totalPathGain Λ_RI Λ_hop Λ_IT = Λ_RI * (∏ p : Fin (L - 1), Λ_hop p) * Λ_IT := by
  rfl

/-- Incoming LoS steering vector incident on RIS `ℓ : Fin L`: `a_IT` at the first RIS (`ℓ = 0`)
and `a_hop (ℓ - 1)` at subsequent RISs (`ℓ ≥ 1`). -/
def losVecIn (a_IT : Fin N_I → ℂ) (a_hop : Fin (L - 1) → Fin N_I → ℂ)
    (ℓ : Fin L) : Fin N_I → ℂ :=
  if h : ℓ.1 = 0 then a_IT else a_hop ⟨ℓ.1 - 1, by omega⟩

lemma losVecIn_def (a_IT : Fin N_I → ℂ) (a_hop : Fin (L - 1) → Fin N_I → ℂ) :
    losVecIn a_IT a_hop =
      fun ℓ ↦ if h : ℓ.1 = 0 then a_IT else a_hop ⟨ℓ.1 - 1, by omega⟩ := by
  rfl

@[simp]
lemma losVecIn_zero (hL : 1 ≤ L) (a_IT : Fin N_I → ℂ) (a_hop : Fin (L - 1) → Fin N_I → ℂ) :
    losVecIn a_IT a_hop ⟨0, hL⟩ = a_IT := by
  simp [losVecIn]

lemma losVecIn_of_pos (a_IT : Fin N_I → ℂ) (a_hop : Fin (L - 1) → Fin N_I → ℂ)
    {ℓ : Fin L} (hℓ : 0 < ℓ.1) :
    losVecIn a_IT a_hop ℓ = a_hop ⟨ℓ.1 - 1, by omega⟩ := by
  have hne : ℓ.1 ≠ 0 := by omega
  simp [losVecIn, hne]

/-- Outgoing LoS steering vector departing from RIS `ℓ : Fin L`: `b_RI` at the final RIS
(`ℓ = L - 1`) and `b_hop ℓ` at earlier RISs (`ℓ < L - 1`). -/
def losVecOut (b_RI : Fin N_I → ℂ) (b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (ℓ : Fin L) : Fin N_I → ℂ :=
  if h : ℓ.1 = L - 1 then b_RI else b_hop ⟨ℓ.1, by omega⟩

lemma losVecOut_def (b_RI : Fin N_I → ℂ) (b_hop : Fin (L - 1) → Fin N_I → ℂ) :
    losVecOut b_RI b_hop =
      fun ℓ ↦ if h : ℓ.1 = L - 1 then b_RI else b_hop ⟨ℓ.1, by omega⟩ := by
  rfl

@[simp]
lemma losVecOut_last (hL : 1 ≤ L) (b_RI : Fin N_I → ℂ) (b_hop : Fin (L - 1) → Fin N_I → ℂ) :
    losVecOut b_RI b_hop ⟨L - 1, by omega⟩ = b_RI := by
  simp [losVecOut]

lemma losVecOut_of_lt (b_RI : Fin N_I → ℂ) (b_hop : Fin (L - 1) → Fin N_I → ℂ)
    {ℓ : Fin L} (hℓ : ℓ.1 < L - 1) :
    losVecOut b_RI b_hop ℓ = b_hop ⟨ℓ.1, hℓ⟩ := by
  have hne : ℓ.1 ≠ L - 1 := by omega
  simp [losVecOut, hne]

/-- Explicit verification of the three RIS steering-vector pairs `(b_out, a_in)` for `L ≥ 2`:
`(b_{2,1}, a_{IT,1})` at `ℓ = 0`, `(b_{ℓ+1,ℓ}, a_{ℓ,ℓ-1})` for `0 < ℓ < L - 1`, and
`(b_{RI,L}, a_{L,L-1})` at `ℓ = L - 1`. -/
theorem losVecOut_losVecIn_cases (hL2 : 2 ≤ L)
    (a_IT b_RI : Fin N_I → ℂ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ) :
    (losVecOut b_RI b_hop ⟨0, by omega⟩ = b_hop ⟨0, by omega⟩ ∧
      losVecIn a_IT a_hop ⟨0, by omega⟩ = a_IT) ∧
    (∀ (ℓ : Fin L) (hpos : 0 < ℓ.1) (hlt : ℓ.1 < L - 1),
      losVecOut b_RI b_hop ℓ = b_hop ⟨ℓ.1, hlt⟩ ∧
      losVecIn a_IT a_hop ℓ = a_hop ⟨ℓ.1 - 1, by omega⟩) ∧
    (losVecOut b_RI b_hop ⟨L - 1, by omega⟩ = b_RI ∧
      losVecIn a_IT a_hop ⟨L - 1, by omega⟩ = a_hop ⟨L - 2, by omega⟩) := by
  have h0_lt : (⟨0, by omega⟩ : Fin L).1 < L - 1 := by simp; omega
  have hlast_pos : 0 < (⟨L - 1, by omega⟩ : Fin L).1 := by simp; omega
  refine ⟨⟨losVecOut_of_lt b_RI b_hop h0_lt, losVecIn_zero (by omega) a_IT a_hop⟩,
    fun ℓ hpos hlt ↦ ⟨losVecOut_of_lt b_RI b_hop hlt, losVecIn_of_pos a_IT a_hop hpos⟩,
    ⟨losVecOut_last (by omega) b_RI b_hop, ?_⟩⟩
  rw [losVecIn_of_pos a_IT a_hop hlast_pos]
  exact congrArg a_hop (Fin.ext (by simp; omega))

lemma isUnitModulusVec_losVecIn {a_IT : Fin N_I → ℂ} {a_hop : Fin (L - 1) → Fin N_I → ℂ}
    (ha_IT : IsUnitModulusVec a_IT) (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (ℓ : Fin L) :
    IsUnitModulusVec (losVecIn a_IT a_hop ℓ) := by
  by_cases h0 : ℓ.1 = 0
  · have hℓ : ℓ = ⟨0, by omega⟩ := Fin.ext h0
    rw [hℓ, losVecIn_zero (by omega)]
    exact ha_IT
  · rw [losVecIn_of_pos a_IT a_hop (by omega)]
    exact ha_hop _

lemma isUnitModulusVec_losVecOut {b_RI : Fin N_I → ℂ} {b_hop : Fin (L - 1) → Fin N_I → ℂ}
    (hb_RI : IsUnitModulusVec b_RI) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p)) (ℓ : Fin L) :
    IsUnitModulusVec (losVecOut b_RI b_hop ℓ) := by
  by_cases hlast : ℓ.1 = L - 1
  · have hℓ : ℓ = ⟨L - 1, by omega⟩ := Fin.ext hlast
    rw [hℓ, losVecOut_last (by omega)]
    exact hb_RI
  · rw [losVecOut_of_lt b_RI b_hop (by omega)]
    exact hb_hop _

/-- Unconjugated complex bilinear form `bᵀ M a = b ⬝ᵥ (M *ᵥ a)`. -/
def bilinearForm {n : ℕ} (b : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) : ℂ :=
  b ⬝ᵥ (M *ᵥ a)

lemma bilinearForm_def {n : ℕ} (b : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) :
    bilinearForm b M a = b ⬝ᵥ (M *ᵥ a) := by
  rfl

lemma bilinearForm_eq_sum {n : ℕ} (b : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → ℂ) :
    bilinearForm b M a = ∑ i : Fin n, ∑ j : Fin n, b i * M i j * a j := by
  simp only [bilinearForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

@[simp]
lemma bilinearForm_one {n : ℕ} (b a : Fin n → ℂ) :
    bilinearForm b 1 a = b ⬝ᵥ a := by
  simp [bilinearForm]

lemma bilinearForm_sub {n : ℕ} (b : Fin n → ℂ) (M N : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → ℂ) :
    bilinearForm b (M - N) a = bilinearForm b M a - bilinearForm b N a := by
  simp [bilinearForm, Matrix.sub_mulVec, dotProduct_sub]

lemma bilinearForm_sub_one {n : ℕ} (b : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → ℂ) :
    bilinearForm b (M - 1) a = bilinearForm b M a - b ⬝ᵥ a := by
  rw [bilinearForm_sub, bilinearForm_one]

lemma bilinearForm_diagonal {n : ℕ} (b d a : Fin n → ℂ) :
    bilinearForm b (Matrix.diagonal d) a = ∑ i : Fin n, b i * d i * a i := by
  simp only [bilinearForm, dotProduct, Matrix.mulVec_diagonal, mul_assoc]

lemma bilinearForm_diagPhase {n : ℕ} (b : Fin n → ℂ) (θ : Fin n → ℝ) (a : Fin n → ℂ) :
    bilinearForm b (diagPhase θ) a =
      ∑ i : Fin n, b i * a i * Complex.exp (Complex.I * (θ i : ℂ)) := by
  rw [diagPhase_def, bilinearForm_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma descProd_los_mul_losLinkMatrix (hL : 1 ≤ L) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (M : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    ∀ m : ℕ, (hm : m ≤ L - 1) →
      descProd (fun p ↦ if hp : p < L - 1 then
          losLinkMatrix (Λ_hop ⟨p, hp⟩) (a_hop ⟨p, hp⟩) (b_hop ⟨p, hp⟩) * M ⟨p, by omega⟩
        else 1) 0 m * losLinkMatrix Λ_IT a_IT b_IT =
      (((∏ q : Fin m, (Λ_hop ⟨q.1, by omega⟩ : ℂ)) * (Λ_IT : ℂ)) *
        ∏ q : Fin m, bilinearForm (losVecOut b_RI b_hop ⟨q.1, by omega⟩) (M ⟨q.1, by omega⟩)
          (losVecIn a_IT a_hop ⟨q.1, by omega⟩)) •
        outerProd (losVecIn a_IT a_hop ⟨m, by omega⟩) b_IT := by
  intro m hm
  induction m with
  | zero => simp [losLinkMatrix_def, losVecIn_zero hL]
  | succ m ih =>
    have hm_lt : m < L - 1 := by omega
    rw [descProd_succ_left, zero_add, Matrix.mul_assoc, ih (by omega)]
    simp only [hm_lt, ↓reduceDIte]
    rw [losLinkMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      outerProd_mul_matrix_mul_outerProd, smul_smul]
    have hout : losVecOut b_RI b_hop ⟨m, by omega⟩ = b_hop ⟨m, hm_lt⟩ :=
      losVecOut_of_lt b_RI b_hop hm_lt
    have hm_pos : 0 < (⟨m + 1, by omega⟩ : Fin L).1 := by simp
    have hin : losVecIn a_IT a_hop ⟨m + 1, by omega⟩ = a_hop ⟨m, hm_lt⟩ := by
      rw [losVecIn_of_pos a_IT a_hop hm_pos]
      rfl
    rw [hin, ← hout, ← bilinearForm_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    ring

/-- Multi-hop LoS factorization for the widely used channel model:
`H' = Λ (∏_{ℓ=0}^{L-1} b_{out,ℓ}ᵀ Θ_ℓ a_{in,ℓ}) a_{RI,L} b_{IT,1}ᵀ`. -/
theorem channelWidelyUsed_los_eq (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelWidelyUsed hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) Θ =
      ((totalPathGain Λ_RI Λ_hop Λ_IT : ℂ) *
        ∏ ℓ : Fin L, bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ) (losVecIn a_IT a_hop ℓ)) •
        outerProd a_RI b_IT := by
  rw [channelWidelyUsed_def, Matrix.mul_assoc _ (descProd _ 0 (L - 1)),
    descProd_los_mul_losLinkMatrix hL b_RI Λ_hop a_hop b_hop Λ_IT a_IT b_IT Θ (L - 1) le_rfl]
  rw [losLinkMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    outerProd_mul_matrix_mul_outerProd, smul_smul, ← bilinearForm_def]
  congr 1
  have hcast1 :
      (∏ q : Fin (L - 1), (Λ_hop ⟨q.1, by omega⟩ : ℂ)) = ∏ p : Fin (L - 1), (Λ_hop p : ℂ) := rfl
  rw [hcast1, totalPathGain_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have hcast2 :
      (∏ q : Fin (k + 1 - 1),
        bilinearForm (losVecOut b_RI b_hop ⟨q.1, by omega⟩) (Θ ⟨q.1, by omega⟩)
          (losVecIn a_IT a_hop ⟨q.1, by omega⟩)) =
      ∏ i : Fin k, bilinearForm (losVecOut b_RI b_hop i.castSucc) (Θ i.castSucc)
        (losVecIn a_IT a_hop i.castSucc) :=
    Finset.prod_bij (fun (q : Fin (k + 1 - 1)) _ ↦ (⟨q.1, by omega⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hcast2, Fin.prod_univ_castSucc
    (f := fun ℓ : Fin (k + 1) ↦
      bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ) (losVecIn a_IT a_hop ℓ))]
  have hlast : (Fin.last k : Fin (k + 1)) = ⟨k + 1 - 1, by omega⟩ := by
    ext; simp
  have hout : losVecOut b_RI b_hop ⟨k + 1 - 1, by omega⟩ = b_RI :=
    losVecOut_last hL b_RI b_hop
  rw [hlast, hout]
  ring

/-- Multi-hop LoS factorization for the physics-compliant channel model:
`H = Λ (∏_{ℓ=0}^{L-1} b_{out,ℓ}ᵀ (Θ_ℓ - I) a_{in,ℓ}) a_{RI,L} b_{IT,1}ᵀ`. -/
theorem channelPhysics_los_eq (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) Θ =
      ((totalPathGain Λ_RI Λ_hop Λ_IT : ℂ) *
        ∏ ℓ : Fin L,
          bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ - 1) (losVecIn a_IT a_hop ℓ)) •
        outerProd a_RI b_IT := by
  rw [channelPhysics_eq_channelWidelyUsed_sub_one]
  exact channelWidelyUsed_los_eq hL Λ_RI a_RI b_RI Λ_hop a_hop b_hop Λ_IT a_IT b_IT
    (fun ℓ ↦ Θ ℓ - 1)

/-- Squared spectral norm of the widely used multi-RIS LoS channel:
`‖H'‖^2 = Λ^2 (∏_ℓ |K'_ℓ|^2) ‖a_{RI,L} b_{IT,1}ᵀ‖^2`. -/
theorem l2_opNorm_channelWidelyUsed_los_sq (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    ‖channelWidelyUsed hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) Θ‖ ^ 2 =
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 *
        (∏ ℓ : Fin L,
          ‖bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ) (losVecIn a_IT a_hop ℓ)‖ ^ 2) *
        ‖outerProd a_RI b_IT‖ ^ 2 := by
  rw [channelWidelyUsed_los_eq, norm_smul, mul_pow, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_prod, ← Finset.prod_pow]

/-- Squared spectral norm of the physics-compliant multi-RIS LoS channel:
`‖H‖^2 = Λ^2 (∏_ℓ |K_ℓ|^2) ‖a_{RI,L} b_{IT,1}ᵀ‖^2`. -/
theorem l2_opNorm_channelPhysics_los_sq (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) Θ‖ ^ 2 =
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 *
        (∏ ℓ : Fin L,
          ‖bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ - 1) (losVecIn a_IT a_hop ℓ)‖ ^ 2) *
        ‖outerProd a_RI b_IT‖ ^ 2 := by
  rw [channelPhysics_eq_channelWidelyUsed_sub_one]
  exact l2_opNorm_channelWidelyUsed_los_sq hL Λ_RI a_RI b_RI Λ_hop a_hop b_hop Λ_IT a_IT b_IT
    (fun ℓ ↦ Θ ℓ - 1)

end LoSFactorization

/-! ### Global Phase Optimization, Phase-Shift Repair, and Counterexample -/

section PhysicsOptimization

variable {L N_R N_T N_I : ℕ}

private lemma star_dotProduct_self_eq_norm_sq {n : ℕ} (y : Fin n → ℂ) :
    star y ⬝ᵥ y = ((∑ i : Fin n, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← starRingEnd_apply]
  exact Complex.mul_conj' (y i)

private lemma norm_toLp_mulVec_of_mem_unitaryGroup {n : ℕ} {Θ : Matrix (Fin n) (Fin n) ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin n) ℂ) (a : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (Θ *ᵥ a) : EuclideanSpace ℂ (Fin n))‖ =
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin n))‖ := by
  have hU : Θᴴ * Θ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΘ
  have hdot : star (Θ *ᵥ a) ⬝ᵥ (Θ *ᵥ a) = star a ⬝ᵥ a := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  rw [star_dotProduct_self_eq_norm_sq, star_dotProduct_self_eq_norm_sq] at hdot
  have hsq :
      ‖(WithLp.toLp 2 (Θ *ᵥ a) : EuclideanSpace ℂ (Fin n))‖ ^ 2 =
        ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Complex.ofReal_injective hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Cauchy–Schwarz bound `|bᵀ Θ a| ≤ ‖b‖₂ ‖a‖₂` for any unitary matrix `Θ`. -/
lemma norm_bilinearForm_le_of_mem_unitaryGroup (b a : Fin N_I → ℂ)
    {Θ : Matrix (Fin N_I) (Fin N_I) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖bilinearForm b Θ a‖ ≤
      ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin N_I))‖ *
        ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin N_I))‖ := by
  rw [bilinearForm_def, ← inner_toLp_star_eq_dotProduct]
  calc
    ‖@inner ℂ (EuclideanSpace ℂ (Fin N_I)) _ (WithLp.toLp 2 (star b))
        (WithLp.toLp 2 (Θ *ᵥ a))‖
        ≤ ‖(WithLp.toLp 2 (star b) : EuclideanSpace ℂ (Fin N_I))‖ *
            ‖(WithLp.toLp 2 (Θ *ᵥ a) : EuclideanSpace ℂ (Fin N_I))‖ :=
          norm_inner_le_norm _ _
    _ = ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin N_I))‖ *
          ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin N_I))‖ := by
        rw [norm_toLp_star, norm_toLp_mulVec_of_mem_unitaryGroup hΘ]

/-- For unit-modulus vectors `b, a : Fin N_I → ℂ` and any unitary matrix `Θ`, `|bᵀ Θ a| ≤ N_I`. -/
lemma norm_bilinearForm_unitary_le_of_unitModulus {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a)
    {Θ : Matrix (Fin N_I) (Fin N_I) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖bilinearForm b Θ a‖ ≤ (N_I : ℝ) := by
  calc
    ‖bilinearForm b Θ a‖
        ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin N_I))‖ *
            ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin N_I))‖ :=
          norm_bilinearForm_le_of_mem_unitaryGroup b a hΘ
    _ = Real.sqrt (N_I : ℝ) * Real.sqrt (N_I : ℝ) := by
          rw [norm_toLp_of_unitModulus hb, norm_toLp_of_unitModulus ha]
    _ = (N_I : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N_I)

lemma norm_bilinearForm_unitary_sub_one_le {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a)
    {Θ : Matrix (Fin N_I) (Fin N_I) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖bilinearForm b (Θ - 1) a‖ ≤ ‖b ⬝ᵥ a‖ + (N_I : ℝ) := by
  rw [bilinearForm_sub_one]
  calc
    ‖bilinearForm b Θ a - b ⬝ᵥ a‖ ≤ ‖bilinearForm b Θ a‖ + ‖b ⬝ᵥ a‖ := norm_sub_le _ _
    _ ≤ (N_I : ℝ) + ‖b ⬝ᵥ a‖ := by
          gcongr; exact norm_bilinearForm_unitary_le_of_unitModulus hb ha hΘ
    _ = ‖b ⬝ᵥ a‖ + (N_I : ℝ) := add_comm _ _

/-- Universal unitary BD-RIS upper bound under unit-modulus LoS steering vectors:
`|bᵀ (Θ - I) a|^2 ≤ (|bᵀ a| + N_I)^2` for every `Θ ∈ Matrix.unitaryGroup (Fin N_I) ℂ`. -/
theorem norm_bilinearForm_unitary_sub_one_sq_le {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a)
    {Θ : Matrix (Fin N_I) (Fin N_I) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖bilinearForm b (Θ - 1) a‖ ^ 2 ≤ (‖b ⬝ᵥ a‖ + (N_I : ℝ)) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_bilinearForm_unitary_sub_one_le hb ha hΘ) 2

/-- Universal D-RIS upper bound under unit-modulus LoS steering vectors:
`|bᵀ (diagPhase θ - I) a|^2 ≤ (|bᵀ a| + N_I)^2` for every phase profile `θ`. -/
theorem norm_bilinearForm_sub_one_sq_le {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a) (θ : Fin N_I → ℝ) :
    ‖bilinearForm b (diagPhase θ - 1) a‖ ^ 2 ≤ (‖b ⬝ᵥ a‖ + (N_I : ℝ)) ^ 2 :=
  norm_bilinearForm_unitary_sub_one_sq_le hb ha (diagPhase_mem_unitaryGroup θ)

/-- Repaired globally optimal D-RIS phase shift for the physics-compliant LoS hop factor
`bᵀ (Θ - I) a`: `θ_n = arg(-(bᵀ a)) - arg(b_n) - arg(a_n)`. -/
noncomputable def losOptPhase (b a : Fin N_I → ℂ) (n : Fin N_I) : ℝ :=
  Complex.arg (-(b ⬝ᵥ a)) - Complex.arg (b n) - Complex.arg (a n)

lemma losOptPhase_def (b a : Fin N_I → ℂ) :
    losOptPhase b a =
      fun n ↦ Complex.arg (-(b ⬝ᵥ a)) - Complex.arg (b n) - Complex.arg (a n) := by
  rfl

@[simp]
lemma losOptPhase_apply (b a : Fin N_I → ℂ) (n : Fin N_I) :
    losOptPhase b a n =
      Complex.arg (-(b ⬝ᵥ a)) - Complex.arg (b n) - Complex.arg (a n) := by
  rfl

/-- Closed-form evaluation of `bᵀ (diagPhase (losOptPhase b a) - I) a` for unit-modulus steering
vectors `b` and `a`. -/
theorem bilinearForm_diagPhase_losOptPhase_sub_one {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a) :
    bilinearForm b (diagPhase (losOptPhase b a) - 1) a =
      ((‖b ⬝ᵥ a‖ + (N_I : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (-(b ⬝ᵥ a)) : ℂ)) := by
  let e : ℂ := Complex.exp (Complex.I * (Complex.arg (-(b ⬝ᵥ a)) : ℂ))
  have hterm (n : Fin N_I) :
      b n * a n * Complex.exp (Complex.I * (losOptPhase b a n : ℂ)) = e := by
    have hb_eq := (exp_I_mul_arg_of_norm_eq_one (hb n)).symm
    have ha_eq := (exp_I_mul_arg_of_norm_eq_one (ha n)).symm
    conv_lhs => rw [hb_eq, ha_eq]
    rw [losOptPhase_apply, ← Complex.exp_add, ← Complex.exp_add]
    dsimp [e]
    congr 1
    push_cast
    ring
  have hneg : -(b ⬝ᵥ a) = (‖b ⬝ᵥ a‖ : ℂ) * e := by
    have h := (Complex.norm_mul_exp_arg_mul_I (-(b ⬝ᵥ a))).symm
    rw [norm_neg, mul_comm (Complex.arg _ : ℂ) Complex.I] at h
    exact h
  calc
    bilinearForm b (diagPhase (losOptPhase b a) - 1) a
        = (∑ n : Fin N_I, b n * a n * Complex.exp (Complex.I * (losOptPhase b a n : ℂ))) +
            (-(b ⬝ᵥ a)) := by
          rw [bilinearForm_sub_one, bilinearForm_diagPhase, sub_eq_add_neg]
    _ = (N_I : ℂ) * e + (‖b ⬝ᵥ a‖ : ℂ) * e := by
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hneg]
    _ = ((‖b ⬝ᵥ a‖ + (N_I : ℝ) : ℝ) : ℂ) * e := by
          rw [Complex.ofReal_add, Complex.ofReal_natCast]; ring

/-- The repaired phase shift `losOptPhase` achieves the exact unitary upper bound
`(|bᵀ a| + N_I)^2` on every LoS hop. -/
theorem norm_bilinearForm_diagPhase_losOptPhase_sub_one_sq {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a) :
    ‖bilinearForm b (diagPhase (losOptPhase b a) - 1) a‖ ^ 2 =
      (‖b ⬝ᵥ a‖ + (N_I : ℝ)) ^ 2 := by
  rw [bilinearForm_diagPhase_losOptPhase_sub_one hb ha, norm_mul,
    norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Optimal multi-RIS LoS channel gain in outer-product form achieved by `losOptPhase`. -/
theorem l2_opNorm_channelPhysics_losOptPhase_sq_outerProd (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) :
    ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 =
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 *
        (∏ ℓ : Fin L,
          (‖losVecOut b_RI b_hop ℓ ⬝ᵥ losVecIn a_IT a_hop ℓ‖ + (N_I : ℝ)) ^ 2) *
        ‖outerProd a_RI b_IT‖ ^ 2 := by
  rw [l2_opNorm_channelPhysics_los_sq]
  congr 2
  exact Finset.prod_congr rfl fun ℓ _ ↦
    norm_bilinearForm_diagPhase_losOptPhase_sub_one_sq
      (isUnitModulusVec_losVecOut hb_RI hb_hop ℓ)
      (isUnitModulusVec_losVecIn ha_IT ha_hop ℓ)

/-- Optimal multi-RIS LoS channel gain achieved by `losOptPhase` under unit-modulus steering
vectors: `‖H‖^2 = Λ^2 (∏_ℓ (|b_{out,ℓ}ᵀ a_{in,ℓ}| + N_I)^2) N_R N_T`. -/
theorem l2_opNorm_channelPhysics_losOptPhase_sq (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (ha_RI : IsUnitModulusVec a_RI) (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) (hb_IT : IsUnitModulusVec b_IT) :
    ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 =
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 *
        (∏ ℓ : Fin L,
          (‖losVecOut b_RI b_hop ℓ ⬝ᵥ losVecIn a_IT a_hop ℓ‖ + (N_I : ℝ)) ^ 2) *
        (N_R : ℝ) * (N_T : ℝ) := by
  rw [l2_opNorm_channelPhysics_losOptPhase_sq_outerProd hL Λ_RI a_RI b_RI Λ_hop a_hop b_hop
    Λ_IT a_IT b_IT hb_RI ha_hop hb_hop ha_IT,
    l2_opNorm_outerProd_sq_of_unitModulus ha_RI hb_IT]
  ring

/-- Global optimality of the D-RIS solution `losOptPhase` over all unitary BD-RIS configurations
`Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ` for the physics-compliant LoS channel. -/
theorem l2_opNorm_channelPhysics_los_sq_le_of_unitary (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT)
    {Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ}
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) Θ‖ ^ 2 ≤
      ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 := by
  rw [l2_opNorm_channelPhysics_los_sq,
    l2_opNorm_channelPhysics_losOptPhase_sq_outerProd hL Λ_RI a_RI b_RI Λ_hop a_hop b_hop
      Λ_IT a_IT b_IT hb_RI ha_hop hb_hop ha_IT]
  have hprod :
      (∏ ℓ : Fin L,
        ‖bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ - 1) (losVecIn a_IT a_hop ℓ)‖ ^ 2) ≤
      ∏ ℓ : Fin L,
        (‖losVecOut b_RI b_hop ℓ ⬝ᵥ losVecIn a_IT a_hop ℓ‖ + (N_I : ℝ)) ^ 2 := by
    gcongr with ℓ
    exact norm_bilinearForm_unitary_sub_one_le
      (isUnitModulusVec_losVecOut hb_RI hb_hop ℓ)
      (isUnitModulusVec_losVecIn ha_IT ha_hop ℓ) (hΘ ℓ)
  gcongr

/-- Global optimality of `losOptPhase` over all D-RIS phase profiles `θ : Fin L → Fin N_I → ℝ`. -/
theorem l2_opNorm_channelPhysics_los_diagPhase_sq_le (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) (θ : Fin L → Fin N_I → ℝ) :
    ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) (fun ℓ ↦ diagPhase (θ ℓ))‖ ^ 2 ≤
      ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 :=
  l2_opNorm_channelPhysics_los_sq_le_of_unitary hL Λ_RI a_RI b_RI Λ_hop a_hop b_hop
    Λ_IT a_IT b_IT hb_RI ha_hop hb_hop ha_IT (fun ℓ ↦ diagPhase_mem_unitaryGroup (θ ℓ))

/-- Literal printed phase-shift formula `θ_n = -arg(bᵀ a) - arg(b_n) - arg(a_n)` from the source
text before applying the `π`-shift repair `arg(-(bᵀ a))`. -/
noncomputable def losPaperLiteralPhase (b a : Fin N_I → ℂ) (n : Fin N_I) : ℝ :=
  -Complex.arg (b ⬝ᵥ a) - Complex.arg (b n) - Complex.arg (a n)

lemma losPaperLiteralPhase_def (b a : Fin N_I → ℂ) :
    losPaperLiteralPhase b a =
      fun n ↦ -Complex.arg (b ⬝ᵥ a) - Complex.arg (b n) - Complex.arg (a n) := by
  rfl

@[simp]
lemma losPaperLiteralPhase_apply (b a : Fin N_I → ℂ) (n : Fin N_I) :
    losPaperLiteralPhase b a n =
      -Complex.arg (b ⬝ᵥ a) - Complex.arg (b n) - Complex.arg (a n) := by
  rfl

/-- Non-degenerate `L = 2, N_R = N_T = N_I = 2` multi-RIS LoS counterexample showing that the
literal phase formula `losPaperLiteralPhase` yields `‖H‖^2 = 0` even when `bᵀ a = 2 ≠ 0` on
every hop, whereas `losOptPhase` achieves the claimed maximum `1024` (`0 ≠ 1024`). -/
theorem losPaperLiteralPhase_counterexample :
    let hL : 1 ≤ 2 := by decide
    let v : Fin 2 → ℂ := fun _ ↦ 1
    let v_hop : Fin (2 - 1) → Fin 2 → ℂ := fun _ _ ↦ 1
    let Λ_hop : Fin (2 - 1) → ℝ := fun _ ↦ 1
    let H_lit := channelPhysics hL (losLinkMatrix 1 v v)
      (fun p ↦ losLinkMatrix (Λ_hop p) (v_hop p) (v_hop p)) (losLinkMatrix 1 v v)
      (fun ℓ ↦ diagPhase (losPaperLiteralPhase (losVecOut v v_hop ℓ) (losVecIn v v_hop ℓ)))
    let H_opt := channelPhysics hL (losLinkMatrix 1 v v)
      (fun p ↦ losLinkMatrix (Λ_hop p) (v_hop p) (v_hop p)) (losLinkMatrix 1 v v)
      (fun ℓ ↦ diagPhase (losOptPhase (losVecOut v v_hop ℓ) (losVecIn v v_hop ℓ)))
    IsUnitModulusVec v ∧
      (∀ ℓ : Fin 2, losVecOut v v_hop ℓ ⬝ᵥ losVecIn v v_hop ℓ = 2) ∧
      ‖H_lit‖ ^ 2 = 0 ∧
      ‖H_opt‖ ^ 2 = 1024 ∧
      ‖H_lit‖ ^ 2 ≠ ‖H_opt‖ ^ 2 := by
  intro hL v v_hop Λ_hop H_lit H_opt
  have hv : IsUnitModulusVec v := fun _ ↦ norm_one
  have hv_hop : ∀ p : Fin (2 - 1), IsUnitModulusVec (v_hop p) := fun _ ↦ hv
  have hdot : ∀ ℓ : Fin 2, losVecOut v v_hop ℓ ⬝ᵥ losVecIn v v_hop ℓ = 2 := by
    intro ℓ; fin_cases ℓ <;> norm_num [v, v_hop, losVecOut, losVecIn, dotProduct, Fin.sum_univ_two]
  have hlit_zero : ‖H_lit‖ ^ 2 = 0 := by
    dsimp only [H_lit]
    rw [l2_opNorm_channelPhysics_los_sq]
    have hK0 :
        bilinearForm (losVecOut v v_hop (0 : Fin 2))
          (diagPhase (losPaperLiteralPhase
            (losVecOut v v_hop (0 : Fin 2)) (losVecIn v v_hop (0 : Fin 2))) - 1)
          (losVecIn v v_hop (0 : Fin 2)) = 0 := by
      have hphase :
          losPaperLiteralPhase
            (losVecOut v v_hop (0 : Fin 2)) (losVecIn v v_hop (0 : Fin 2)) = 0 := by
        ext n
        rw [losPaperLiteralPhase_apply, hdot 0]
        have harg2 : Complex.arg (2 : ℂ) = 0 :=
          Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        have hout1 : losVecOut v v_hop (0 : Fin 2) n = 1 := by simp [v_hop, losVecOut]
        have hin1 : losVecIn v v_hop (0 : Fin 2) n = 1 := by simp [v, losVecIn]
        rw [harg2, hout1, hin1, Complex.arg_one]
        simp
      rw [hphase, bilinearForm_sub_one, bilinearForm_diagPhase, hdot 0]
      norm_num [v, v_hop, losVecOut, losVecIn, Fin.sum_univ_two]
    rw [Fin.prod_univ_two, hK0]
    norm_num
  have hopt_val : ‖H_opt‖ ^ 2 = 1024 := by
    dsimp only [H_opt]
    rw [l2_opNorm_channelPhysics_losOptPhase_sq hL 1 v v Λ_hop v_hop v_hop 1 v v
      hv hv hv_hop hv_hop hv hv]
    simp only [totalPathGain_def, hdot, Fin.prod_univ_two, Λ_hop]
    norm_num
  refine ⟨hv, hdot, hlit_zero, hopt_val, ?_⟩
  rw [hlit_zero, hopt_val]
  norm_num

end PhysicsOptimization

/-! ### Widely Used LoS Optimization and Suboptimal Physics-Compliant Channel Gain -/

section WidelyUsedAndSuboptimal

variable {L N_R N_T N_I : ℕ}

/-- Globally optimal D-RIS phase shift for the widely used LoS hop factor `bᵀ Θ a`:
`θ_n = -arg(b_n) - arg(a_n)`. -/
noncomputable def losWidelyUsedOptPhase (b a : Fin N_I → ℂ) (n : Fin N_I) : ℝ :=
  -Complex.arg (b n) - Complex.arg (a n)

lemma losWidelyUsedOptPhase_def (b a : Fin N_I → ℂ) :
    losWidelyUsedOptPhase b a = fun n ↦ -Complex.arg (b n) - Complex.arg (a n) := by
  rfl

@[simp]
lemma losWidelyUsedOptPhase_apply (b a : Fin N_I → ℂ) (n : Fin N_I) :
    losWidelyUsedOptPhase b a n = -Complex.arg (b n) - Complex.arg (a n) := by
  rfl

/-- For unit-modulus steering vectors `b, a : Fin N_I → ℂ`,
`bᵀ diagPhase (losWidelyUsedOptPhase b a) a = N_I`. -/
theorem bilinearForm_diagPhase_losWidelyUsedOptPhase {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a) :
    bilinearForm b (diagPhase (losWidelyUsedOptPhase b a)) a = (N_I : ℂ) := by
  rw [bilinearForm_diagPhase]
  have hterm (n : Fin N_I) :
      b n * a n * Complex.exp (Complex.I * (losWidelyUsedOptPhase b a n : ℂ)) = 1 := by
    have hb_eq := (exp_I_mul_arg_of_norm_eq_one (hb n)).symm
    have ha_eq := (exp_I_mul_arg_of_norm_eq_one (ha n)).symm
    conv_lhs => rw [hb_eq, ha_eq]
    rw [losWidelyUsedOptPhase_apply, ← Complex.exp_add, ← Complex.exp_add]
    have hzero :
        Complex.I * (Complex.arg (b n) : ℂ) + Complex.I * (Complex.arg (a n) : ℂ) +
          Complex.I * ((-Complex.arg (b n) - Complex.arg (a n) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero]
  simp_rw [hterm]
  simp

/-- Squared modulus of `bᵀ diagPhase (losWidelyUsedOptPhase b a) a` equals `N_I^2`. -/
theorem norm_bilinearForm_diagPhase_losWidelyUsedOptPhase_sq {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a) :
    ‖bilinearForm b (diagPhase (losWidelyUsedOptPhase b a)) a‖ ^ 2 = (N_I : ℝ) ^ 2 := by
  rw [bilinearForm_diagPhase_losWidelyUsedOptPhase hb ha, Complex.norm_natCast]

/-- Universal unitary BD-RIS upper bound `|bᵀ Θ a|^2 ≤ N_I^2` for unit-modulus `b, a`. -/
theorem norm_bilinearForm_unitary_sq_le {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a)
    {Θ : Matrix (Fin N_I) (Fin N_I) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖bilinearForm b Θ a‖ ^ 2 ≤ (N_I : ℝ) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_bilinearForm_unitary_le_of_unitModulus hb ha hΘ) 2

/-- Universal D-RIS upper bound `|bᵀ diagPhase θ a|^2 ≤ N_I^2` for unit-modulus `b, a`. -/
theorem norm_bilinearForm_diagPhase_sq_le {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a) (θ : Fin N_I → ℝ) :
    ‖bilinearForm b (diagPhase θ) a‖ ^ 2 ≤ (N_I : ℝ) ^ 2 :=
  norm_bilinearForm_unitary_sq_le hb ha (diagPhase_mem_unitaryGroup θ)

/-- Maximum LoS channel gain of the widely used model achieved by `losWidelyUsedOptPhase`:
`‖H'‖^2 = Λ^2 N_I^{2 L} N_R N_T`. -/
theorem l2_opNorm_channelWidelyUsed_losWidelyUsedOptPhase_sq (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (ha_RI : IsUnitModulusVec a_RI) (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) (hb_IT : IsUnitModulusVec b_IT) :
    ‖channelWidelyUsed hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losWidelyUsedOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 =
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ) := by
  rw [l2_opNorm_channelWidelyUsed_los_sq, l2_opNorm_outerProd_sq_of_unitModulus ha_RI hb_IT]
  have hconst (ℓ : Fin L) :
      ‖bilinearForm (losVecOut b_RI b_hop ℓ)
        (diagPhase (losWidelyUsedOptPhase (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))
        (losVecIn a_IT a_hop ℓ)‖ ^ 2 = (N_I : ℝ) ^ 2 :=
    norm_bilinearForm_diagPhase_losWidelyUsedOptPhase_sq
      (isUnitModulusVec_losVecOut hb_RI hb_hop ℓ)
      (isUnitModulusVec_losVecIn ha_IT ha_hop ℓ)
  simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  ring

/-- Global optimality of `losWidelyUsedOptPhase` for the widely used LoS channel over all
unitary BD-RIS configurations `Θ`. -/
theorem l2_opNorm_channelWidelyUsed_los_sq_le_of_unitary (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (ha_RI : IsUnitModulusVec a_RI) (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) (hb_IT : IsUnitModulusVec b_IT)
    {Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ}
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖channelWidelyUsed hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) Θ‖ ^ 2 ≤
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ) := by
  rw [l2_opNorm_channelWidelyUsed_los_sq, l2_opNorm_outerProd_sq_of_unitModulus ha_RI hb_IT]
  have hprod :
      (∏ ℓ : Fin L,
        ‖bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ) (losVecIn a_IT a_hop ℓ)‖ ^ 2) ≤
      (N_I : ℝ) ^ (2 * L) := by
    calc
      (∏ ℓ : Fin L,
          ‖bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ) (losVecIn a_IT a_hop ℓ)‖ ^ 2)
          ≤ ∏ _ℓ : Fin L, (N_I : ℝ) ^ 2 := by
            gcongr with ℓ
            exact norm_bilinearForm_unitary_le_of_unitModulus
              (isUnitModulusVec_losVecOut hb_RI hb_hop ℓ)
              (isUnitModulusVec_losVecIn ha_IT ha_hop ℓ) (hΘ ℓ)
      _ = (N_I : ℝ) ^ (2 * L) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  calc
    totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 *
        (∏ ℓ : Fin L,
          ‖bilinearForm (losVecOut b_RI b_hop ℓ) (Θ ℓ) (losVecIn a_IT a_hop ℓ)‖ ^ 2) *
        ((N_R : ℝ) * (N_T : ℝ))
        ≤ totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 * (N_I : ℝ) ^ (2 * L) *
            ((N_R : ℝ) * (N_T : ℝ)) := by gcongr
    _ = totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ) := by
          ring

/-- Global optimality of `losWidelyUsedOptPhase` for the widely used LoS channel over all
D-RIS phase profiles `θ`. -/
theorem l2_opNorm_channelWidelyUsed_los_diagPhase_sq_le (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (ha_RI : IsUnitModulusVec a_RI) (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) (hb_IT : IsUnitModulusVec b_IT)
    (θ : Fin L → Fin N_I → ℝ) :
    ‖channelWidelyUsed hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT) (fun ℓ ↦ diagPhase (θ ℓ))‖ ^ 2 ≤
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ) :=
  l2_opNorm_channelWidelyUsed_los_sq_le_of_unitary hL Λ_RI a_RI b_RI Λ_hop a_hop b_hop
    Λ_IT a_IT b_IT ha_RI hb_RI ha_hop hb_hop ha_IT hb_IT
    (fun ℓ ↦ diagPhase_mem_unitaryGroup (θ ℓ))

/-- Evaluating the physics-compliant hop factor `bᵀ (Θ - I) a` at the widely used optimal phase
`losWidelyUsedOptPhase b a` yields `N_I - bᵀ a`. -/
theorem bilinearForm_diagPhase_losWidelyUsedOptPhase_sub_one {b a : Fin N_I → ℂ}
    (hb : IsUnitModulusVec b) (ha : IsUnitModulusVec a) :
    bilinearForm b (diagPhase (losWidelyUsedOptPhase b a) - 1) a = (N_I : ℂ) - b ⬝ᵥ a := by
  rw [bilinearForm_sub_one, bilinearForm_diagPhase_losWidelyUsedOptPhase hb ha]

/-- Suboptimal physics-compliant LoS channel gain `‖H^{Sub}‖^2` obtained when the RIS phases are
designed via `losWidelyUsedOptPhase`:
`‖H^{Sub}‖^2 = Λ^2 (∏_ℓ |N_I - b_{out,ℓ}ᵀ a_{in,ℓ}|^2) N_R N_T`. -/
theorem l2_opNorm_channelPhysics_losWidelyUsedOptPhase_sq (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (ha_RI : IsUnitModulusVec a_RI) (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) (hb_IT : IsUnitModulusVec b_IT) :
    ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losWidelyUsedOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 =
      totalPathGain Λ_RI Λ_hop Λ_IT ^ 2 *
        (∏ ℓ : Fin L,
          ‖(N_I : ℂ) - (losVecOut b_RI b_hop ℓ ⬝ᵥ losVecIn a_IT a_hop ℓ)‖ ^ 2) *
        (N_R : ℝ) * (N_T : ℝ) := by
  rw [l2_opNorm_channelPhysics_los_sq, l2_opNorm_outerProd_sq_of_unitModulus ha_RI hb_IT]
  have hprod :
      (∏ ℓ : Fin L,
        ‖bilinearForm (losVecOut b_RI b_hop ℓ)
          (diagPhase (losWidelyUsedOptPhase
            (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)) - 1)
          (losVecIn a_IT a_hop ℓ)‖ ^ 2) =
      ∏ ℓ : Fin L,
        ‖(N_I : ℂ) - (losVecOut b_RI b_hop ℓ ⬝ᵥ losVecIn a_IT a_hop ℓ)‖ ^ 2 := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [bilinearForm_diagPhase_losWidelyUsedOptPhase_sub_one
      (isUnitModulusVec_losVecOut hb_RI hb_hop ℓ)
      (isUnitModulusVec_losVecIn ha_IT ha_hop ℓ)]
  rw [hprod]
  ring

/-- Deterministic domination `‖H^{Sub}‖^2 ≤ ‖H^{Opt}‖^2` of the suboptimal physics-compliant LoS
channel gain by the globally optimal gain achieved by `losOptPhase`. -/
theorem l2_opNorm_channelPhysics_losWidelyUsedOptPhase_sq_le_losOptPhase (hL : 1 ≤ L)
    (Λ_RI : ℝ) (a_RI : Fin N_R → ℂ) (b_RI : Fin N_I → ℂ)
    (Λ_hop : Fin (L - 1) → ℝ) (a_hop b_hop : Fin (L - 1) → Fin N_I → ℂ)
    (Λ_IT : ℝ) (a_IT : Fin N_I → ℂ) (b_IT : Fin N_T → ℂ)
    (hb_RI : IsUnitModulusVec b_RI)
    (ha_hop : ∀ p, IsUnitModulusVec (a_hop p)) (hb_hop : ∀ p, IsUnitModulusVec (b_hop p))
    (ha_IT : IsUnitModulusVec a_IT) :
    ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losWidelyUsedOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 ≤
      ‖channelPhysics hL (losLinkMatrix Λ_RI a_RI b_RI)
        (fun p ↦ losLinkMatrix (Λ_hop p) (a_hop p) (b_hop p))
        (losLinkMatrix Λ_IT a_IT b_IT)
        (fun ℓ ↦ diagPhase (losOptPhase
          (losVecOut b_RI b_hop ℓ) (losVecIn a_IT a_hop ℓ)))‖ ^ 2 :=
  l2_opNorm_channelPhysics_los_diagPhase_sq_le hL Λ_RI a_RI b_RI Λ_hop a_hop b_hop
    Λ_IT a_IT b_IT hb_RI ha_hop hb_hop ha_IT _

/-- Algebraic expansion `|N_I - z|^2 = |z|^2 + N_I^2 - 2 N_I Re(z)` for `z : ℂ`. -/
theorem norm_natCast_sub_sq (N_I : ℕ) (z : ℂ) :
    ‖(N_I : ℂ) - z‖ ^ 2 = ‖z‖ ^ 2 + (N_I : ℝ) ^ 2 - 2 * (N_I : ℝ) * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, zero_sub]
  ring

/-- Algebraic expansion `|z + N_I|^2 = |z|^2 + N_I^2 + 2 N_I Re(z)` for `z : ℂ`. -/
theorem norm_add_natCast_sq (z : ℂ) (N_I : ℕ) :
    ‖z + (N_I : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + (N_I : ℝ) ^ 2 + 2 * (N_I : ℝ) * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
  ring

/-- Negation symmetry `|N_I - z|^2 = |(-z) + N_I|^2` linking `N_I - c` and `c + N_I` for
circularly symmetric complex random variables. -/
lemma norm_natCast_sub_sq_eq_norm_neg_add_sq (N_I : ℕ) (z : ℂ) :
    ‖(N_I : ℂ) - z‖ ^ 2 = ‖-z + (N_I : ℂ)‖ ^ 2 := by
  congr 2
  ring

end WidelyUsedAndSuboptimal

end Papers.arxiv_2411_06309
