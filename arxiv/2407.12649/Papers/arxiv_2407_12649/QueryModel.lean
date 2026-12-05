module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.EventBind
public import CslibFrontier.Probability.Product
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2407_12649.Majorana
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Oracle Model, Majorana–Bell Measurement, and Concentration Bounds

This module defines the adaptive unitary-oracle quantum query model used in Sections 2 and 4 of
Cudby and Strelchuk, *Learning Gaussian Operations and the Matchgate Hierarchy*
(`arXiv:2407.12649`), grounded in `Cslib.Quantum.maxEntangled`, `Cslib.Quantum.measure`, and
`Cslib.Probability.PMF.pi`, together with finite-PMF Bernstein, Bernoulli square-root, and
majority-amplification concentration bounds.

## Main definitions

* `Papers.arxiv_2407_12649.majoranaBellVec`: Majorana–Bell orthonormal basis states
  `(γ_S ⊗ I) |Φ_{2^n}⟩`.
* `Papers.arxiv_2407_12649.OracleGate` and `OracleCircuit`: two-register unitary-oracle circuits
  querying `M ⊗ I` and `M† ⊗ I` alongside known fixed `2n`-qubit unitaries.
* `Papers.arxiv_2407_12649.OracleCircuit.bellPMF`: Born-rule outcome distribution for measuring
  `(circ.eval M) |Φ_{2^n}⟩` in the Majorana–Bell basis.
* `Papers.arxiv_2407_12649.QuantumQueryProtocol`: adaptive quantum query protocols with exact
  `run` semantics, `maxQueries` counter, `repeatMeasureBell`, `seqFin`, and `conjugateOracle`.

## Main results

* `orthonormal_majoranaBellVec`: the `4^n` Majorana–Bell states form an orthonormal basis.
* `bellPMF_apply_kronecker`: explicit trace formula `|2^{-n} Tr(γ_S† A Bᵀ)|²` for product circuits.
* `run_repeatMeasureBell` and `run_conjugateOracle`: exact simulation of repeated Bell sampling and
  oracle conjugation `M ↦ M γ_μ M†` at `2×` query overhead (`main.tex:523`).
* `pi_bernstein_le`: finite-PMF Bernstein inequality on `Cslib.Probability.PMF.pi`.
* `bernoulli_sqrt_concentration` and `majority_mode_amplification`: sharp square-root and majority
  amplification bounds.
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped Kronecker ENNReal

/-! ### 1. Majorana–Bell Orthonormal Basis -/

/-- Majorana–Bell basis state `|Φ_S⟩ = (γ_S ⊗ I) |Φ_{2^n}⟩` on `2n` qubits (`main.tex:221-226`). -/
noncomputable def majoranaBellVec {n : ℕ} (S : Finset (Fin (2 * n))) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2
    ((majoranaMonomial S ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
      (maxEntangled (Fin n → Bool)).ofLp)

private theorem star_mulVec_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]

private theorem kronecker_conjTranspose {ι κ : Type*}
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private theorem inner_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι]
    (u v : ι → ℂ) :
    @inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = star u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Inner product of a Majorana–Bell basis state against `(A ⊗ₖ B) |Φ_{2^n}⟩`. -/
theorem inner_majoranaBellVec_kronecker {n : ℕ} (S : Finset (Fin (2 * n)))
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    @inner ℂ _ _ (majoranaBellVec S)
      (WithLp.toLp 2 ((A ⊗ₖ B) *ᵥ (maxEntangled (Fin n → Bool)).ofLp)) =
      (2 ^ n : ℂ)⁻¹ * Matrix.trace ((majoranaMonomial S)ᴴ * A * Bᵀ) := by
  rw [majoranaBellVec, inner_toLp_eq_star_dotProduct, star_mulVec_dotProduct_mulVec,
      kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      one_mul, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace]
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 ^ n : ℂ) := by
    simp [Fintype.card_pi]
  rw [hcard, div_eq_inv_mul]
  congr 1
  calc
    Matrix.trace (((majoranaMonomial S)ᴴ * A)ᵀ * B)
        = Matrix.trace ((((majoranaMonomial S)ᴴ * A)ᵀ * B)ᵀ) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (Bᵀ * ((majoranaMonomial S)ᴴ * A)) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = Matrix.trace (((majoranaMonomial S)ᴴ * A) * Bᵀ) := Matrix.trace_mul_comm _ _

/-- Inner product between two Majorana–Bell basis states: `⟨Φ_S | Φ_T⟩ = δ_{S,T}`. -/
theorem inner_majoranaBellVec {n : ℕ} (S T : Finset (Fin (2 * n))) :
    @inner ℂ _ _ (majoranaBellVec S) (majoranaBellVec T) = if S = T then 1 else 0 := by
  have h := inner_majoranaBellVec_kronecker S (majoranaMonomial T) 1
  rw [Matrix.transpose_one, mul_one, trace_majoranaMonomial_conjTranspose_mul] at h
  change @inner ℂ _ _ (majoranaBellVec S) (majoranaBellVec T) = _ at h
  rw [h]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  · simp

/-- The `4^n` Majorana–Bell states are orthonormal (`main.tex:221-226`). -/
theorem orthonormal_majoranaBellVec (n : ℕ) :
    Orthonormal ℂ (majoranaBellVec (n := n)) := by
  rw [orthonormal_iff_ite]
  exact inner_majoranaBellVec

/-- Any `2n`-qubit unitary preserves the unit norm of `|Φ_{2^n}⟩`. -/
theorem norm_unitary_mulVec_maxEntangled {n : ℕ}
    {U : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ) :
    ‖(WithLp.toLp 2 (U *ᵥ (maxEntangled (Fin n → Bool)).ofLp) :
      EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)))‖ = 1 := by
  have hU' : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hsq : ‖(WithLp.toLp 2 (U *ᵥ (maxEntangled (Fin n → Bool)).ofLp) :
      EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)))‖ ^ 2 = 1 := by
    have hin : @inner ℂ _ _
        (WithLp.toLp 2 (U *ᵥ (maxEntangled (Fin n → Bool)).ofLp) :
          EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)))
        (WithLp.toLp 2 (U *ᵥ (maxEntangled (Fin n → Bool)).ofLp)) = 1 := by
      rw [inner_toLp_eq_star_dotProduct, star_mulVec_dotProduct_mulVec, hU', Matrix.one_mulVec,
          ← inner_toLp_eq_star_dotProduct]
      change @inner ℂ _ _ (maxEntangled (Fin n → Bool)) (maxEntangled (Fin n → Bool)) = 1
      rw [inner_self_eq_norm_sq_to_K, norm_maxEntangled]
      simp
    have hre := congr_arg Complex.re hin
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖(WithLp.toLp 2 (U *ᵥ (maxEntangled (Fin n → Bool)).ofLp) :
      EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)))‖ : ℝ) : ℂ) ^ 2).re = (1 : ℂ).re at hre
    rwa [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ (maxEntangled (Fin n → Bool)).ofLp) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)))]

/-- Coordinates of a `2n`-qubit state `ψ` in the Majorana–Bell orthonormal basis. -/
noncomputable def majoranaBellCoords {n : ℕ}
    (ψ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool))) :
    EuclideanSpace ℂ (Finset (Fin (2 * n))) :=
  WithLp.toLp 2 (fun S => @inner ℂ _ _ (majoranaBellVec S) ψ)

/-- Parseval identity: the Majorana–Bell coordinate map is an isometry. -/
theorem norm_majoranaBellCoords {n : ℕ}
    (ψ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool))) :
    ‖majoranaBellCoords ψ‖ = ‖ψ‖ := by
  have hcard : Fintype.card (Finset (Fin (2 * n))) =
      Module.finrank ℂ (EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool))) := by
    rw [finrank_euclideanSpace, Fintype.card_finset, Fintype.card_fin, Fintype.card_prod,
        Fintype.card_pi]
    simp [← pow_add, two_mul]
  let b := basisOfOrthonormalOfCardEqFinrank (orthonormal_majoranaBellVec n) hcard
  have hb : ∀ S, b S = majoranaBellVec S := fun S =>
    congr_fun (coe_basisOfOrthonormalOfCardEqFinrank (orthonormal_majoranaBellVec n) hcard) S
  have hexp : ψ = ∑ S : Finset (Fin (2 * n)), b.repr ψ S • majoranaBellVec S := by
    conv_lhs => rw [← b.sum_repr ψ]
    refine Finset.sum_congr rfl fun S _ => by rw [hb S]
  have hcoord : ∀ S, b.repr ψ S = @inner ℂ _ _ (majoranaBellVec S) ψ := by
    intro S
    conv_rhs => rw [hexp]
    rw [inner_sum]
    simp only [inner_smul_right, inner_majoranaBellVec]
    rw [Finset.sum_eq_single S (fun T _ hTS => by simp [Ne.symm hTS]) (by simp)]
    simp
  have hsq : ‖majoranaBellCoords ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hin : @inner ℂ _ _ ψ ψ =
        ∑ S : Finset (Fin (2 * n)), ((‖@inner ℂ _ _ (majoranaBellVec S) ψ‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hexp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [inner_smul_left, inner_sum]
      simp only [inner_smul_right, inner_majoranaBellVec]
      rw [Finset.sum_eq_single S (fun T _ hTS => by simp [Ne.symm hTS]) (by simp)]
      simp only [↓reduceIte, mul_one, hcoord S]
      change starRingEnd ℂ (@inner ℂ _ _ (majoranaBellVec S) ψ) *
        @inner ℂ _ _ (majoranaBellVec S) ψ = _
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    have hre := congr_arg Complex.re hin
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖ψ‖ : ℝ) : ℂ) ^ 2).re =
      (∑ S : Finset (Fin (2 * n)), ((‖@inner ℂ _ _ (majoranaBellVec S) ψ‖ ^ 2 : ℝ) : ℂ)).re at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at hre
    simp only [Complex.ofReal_re] at hre
    exact hre.symm
  nlinarith [norm_nonneg (majoranaBellCoords ψ), norm_nonneg ψ]

/-! ### 2. Unitary-Oracle Circuits and Adaptive Quantum Query Protocols -/

/-- An elementary gate in a two-register (`2n`-qubit) unitary-oracle circuit:
an oracle call `M ⊗ I`, an inverse oracle call `M† ⊗ I`, or a fixed known `2n`-qubit unitary `V`. -/
inductive OracleGate (n : ℕ) : Type
  | oracle : OracleGate n
  | oracleAdj : OracleGate n
  | fixed (V : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
      (hV : V ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ) : OracleGate n

/-- A two-register (`2n`-qubit) unitary-oracle circuit, applied in matrix-multiplication order
(right-to-left). -/
abbrev OracleCircuit (n : ℕ) : Type := List (OracleGate n)

/-- Evaluate a single oracle gate on an unknown `n`-qubit unitary `M`. -/
noncomputable def OracleGate.eval {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleGate n → Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ
  | .oracle => M ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | .oracleAdj => Mᴴ ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | .fixed V _ => V

@[simp] theorem OracleGate.eval_oracle {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleGate.eval M .oracle = M ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by rfl

@[simp] theorem OracleGate.eval_oracleAdj {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleGate.eval M .oracleAdj = Mᴴ ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by rfl

@[simp] theorem OracleGate.eval_fixed {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (V : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ) :
    OracleGate.eval M (.fixed V hV) = V := by rfl

/-- Query cost of a single gate (1 for `.oracle`/`.oracleAdj`, 0 for `.fixed`). -/
def OracleGate.queryCount {n : ℕ} : OracleGate n → ℕ
  | .oracle => 1
  | .oracleAdj => 1
  | .fixed _ _ => 0

@[simp] theorem OracleGate.queryCount_oracle {n : ℕ} :
    (OracleGate.oracle : OracleGate n).queryCount = 1 := by rfl

@[simp] theorem OracleGate.queryCount_oracleAdj {n : ℕ} :
    (OracleGate.oracleAdj : OracleGate n).queryCount = 1 := by rfl

@[simp] theorem OracleGate.queryCount_fixed {n : ℕ}
    (V : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ) :
    (OracleGate.fixed V hV).queryCount = 0 := by rfl

/-- Evaluate an oracle circuit on an unknown `n`-qubit unitary `M`. -/
noncomputable def OracleCircuit.eval {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleCircuit n →
      Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ
  | [] => 1
  | g :: gs => g.eval M * OracleCircuit.eval M gs

@[simp] theorem OracleCircuit.eval_nil {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    OracleCircuit.eval M [] = 1 := by rfl

@[simp] theorem OracleCircuit.eval_cons {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (g : OracleGate n) (gs : OracleCircuit n) :
    OracleCircuit.eval M (g :: gs) = g.eval M * OracleCircuit.eval M gs := by rfl

/-- Total number of oracle/inverse-oracle queries made by a single circuit execution. -/
def OracleCircuit.queryCount {n : ℕ} : OracleCircuit n → ℕ
  | [] => 0
  | g :: gs => g.queryCount + OracleCircuit.queryCount gs

@[simp] theorem OracleCircuit.queryCount_nil {n : ℕ} :
    OracleCircuit.queryCount ([] : OracleCircuit n) = 0 := by rfl

@[simp] theorem OracleCircuit.queryCount_cons {n : ℕ}
    (g : OracleGate n) (gs : OracleCircuit n) :
    OracleCircuit.queryCount (g :: gs) = g.queryCount + OracleCircuit.queryCount gs := by rfl

theorem OracleCircuit.eval_append {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (c₁ c₂ : OracleCircuit n) :
    OracleCircuit.eval M (c₁ ++ c₂) = OracleCircuit.eval M c₁ * OracleCircuit.eval M c₂ := by
  induction c₁ with
  | nil => simp [OracleCircuit.eval]
  | cons g gs ih => simp [OracleCircuit.eval, ih, Matrix.mul_assoc]

theorem OracleCircuit.queryCount_append {n : ℕ} (c₁ c₂ : OracleCircuit n) :
    OracleCircuit.queryCount (c₁ ++ c₂) =
      OracleCircuit.queryCount c₁ + OracleCircuit.queryCount c₂ := by
  induction c₁ with
  | nil => simp [OracleCircuit.queryCount]
  | cons g gs ih => simp [OracleCircuit.queryCount, ih, Nat.add_assoc]

/-- Kronecker product of two unitaries is unitary. -/
theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (hB : B ∈ Matrix.unitaryGroup κ ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  have hA' : A * Aᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hA
    rwa [Matrix.star_eq_conjTranspose] at h
  have hB' : B * Bᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hB
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, hA', hB', Matrix.one_kronecker_one]

theorem OracleGate.eval_mem_unitaryGroup {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (g : OracleGate n) :
    g.eval M ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  cases g with
  | oracle => exact kronecker_mem_unitaryGroup hM (one_mem _)
  | oracleAdj =>
    have hM' : Mᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
      have h := Matrix.mem_unitaryGroup_iff'.mp hM
      rwa [Matrix.star_eq_conjTranspose] at h
    exact kronecker_mem_unitaryGroup hM' (one_mem _)
  | fixed V hV => exact hV

theorem OracleCircuit.eval_mem_unitaryGroup {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (circ : OracleCircuit n) :
    OracleCircuit.eval M circ ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  induction circ with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem (g.eval_mem_unitaryGroup hM) ih

/-- Born-rule Majorana–Bell measurement distribution induced by running `circ` on `|Φ_{2^n}⟩`
with oracle `M`, constructed directly via `Cslib.Quantum.measure`. -/
noncomputable def OracleCircuit.bellPMF {n : ℕ} (circ : OracleCircuit n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    PMF (Finset (Fin (2 * n))) :=
  Cslib.Quantum.measure
    (majoranaBellCoords
      (WithLp.toLp 2 (OracleCircuit.eval M circ *ᵥ (maxEntangled (Fin n → Bool)).ofLp)))
    (by
      rw [norm_majoranaBellCoords]
      exact norm_unitary_mulVec_maxEntangled (circ.eval_mem_unitaryGroup hM))

/-- Explicit Born-rule probability when `circ.eval M = A ⊗ₖ B`:
`Pr[S] = |2^{-n} Tr(γ_S† A Bᵀ)|²`. -/
theorem OracleCircuit.bellPMF_apply_kronecker {n : ℕ} (circ : OracleCircuit n)
    {M A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (heval : OracleCircuit.eval M circ = A ⊗ₖ B)
    (S : Finset (Fin (2 * n))) :
    circ.bellPMF M hM S =
      ENNReal.ofReal (‖(2 ^ n : ℂ)⁻¹ * Matrix.trace ((majoranaMonomial S)ᴴ * A * Bᵀ)‖ ^ 2) := by
  rw [OracleCircuit.bellPMF, Cslib.Quantum.measure_apply]
  congr 2
  dsimp only [majoranaBellCoords]
  rw [WithLp.ofLp_toLp, heval, inner_majoranaBellVec_kronecker]

/-- An adaptive quantum query protocol with black-box access to an unknown `n`-qubit unitary `M`:
each step runs a two-register oracle circuit `circ` on `|Φ_{2^n}⟩`, measures in the
Majorana–Bell basis, and branches classically on the observed outcome `S ⊆ [2n]`. -/
inductive QuantumQueryProtocol (n : ℕ) (α : Type*) : Type _
  | pure (a : α) : QuantumQueryProtocol n α
  | measureBell (circ : OracleCircuit n)
      (next : Finset (Fin (2 * n)) → QuantumQueryProtocol n α) : QuantumQueryProtocol n α

/-- Exact output distribution (`PMF α`) produced by executing a `QuantumQueryProtocol` against
an unknown unitary `M ∈ U(2^n)`. -/
noncomputable def QuantumQueryProtocol.run {n : ℕ} {α : Type*}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    QuantumQueryProtocol n α → PMF α
  | .pure a => PMF.pure a
  | .measureBell circ next =>
      (circ.bellPMF M hM).bind fun S => QuantumQueryProtocol.run M hM (next S)

@[simp] theorem QuantumQueryProtocol.run_pure {n : ℕ} {α : Type*}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (a : α) :
    QuantumQueryProtocol.run M hM (.pure a) = PMF.pure a := by rfl

/-- Worst-case total number of queries to `M` and `M†` across all measurement branches. -/
def QuantumQueryProtocol.maxQueries {n : ℕ} {α : Type*} : QuantumQueryProtocol n α → ℕ
  | .pure _ => 0
  | .measureBell circ next =>
      circ.queryCount + Finset.univ.sup (fun S => (next S).maxQueries)

@[simp] theorem QuantumQueryProtocol.maxQueries_pure {n : ℕ} {α : Type*} (a : α) :
    (QuantumQueryProtocol.pure a : QuantumQueryProtocol n α).maxQueries = 0 := by rfl

/-- Sequential monadic composition of adaptive quantum query protocols. -/
def QuantumQueryProtocol.bind {n : ℕ} {α β : Type*} :
    QuantumQueryProtocol n α → (α → QuantumQueryProtocol n β) → QuantumQueryProtocol n β
  | .pure a, f => f a
  | .measureBell circ next, f => .measureBell circ fun S => (next S).bind f

/-- Classical post-processing of a quantum query protocol's output. -/
def QuantumQueryProtocol.map {n : ℕ} {α β : Type*} (f : α → β)
    (P : QuantumQueryProtocol n α) : QuantumQueryProtocol n β :=
  P.bind fun a => .pure (f a)

theorem QuantumQueryProtocol.run_bind {n : ℕ} {α β : Type*}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : QuantumQueryProtocol n α) (f : α → QuantumQueryProtocol n β) :
    (P.bind f).run M hM = (P.run M hM).bind fun a => (f a).run M hM := by
  induction P with
  | pure a => simp [QuantumQueryProtocol.bind, QuantumQueryProtocol.run]
  | measureBell circ next ih =>
    simp only [QuantumQueryProtocol.bind, QuantumQueryProtocol.run, PMF.bind_bind]
    congr 1; funext S; exact ih S

theorem QuantumQueryProtocol.run_map {n : ℕ} {α β : Type*}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (f : α → β) (P : QuantumQueryProtocol n α) :
    (P.map f).run M hM = (P.run M hM).map f := by
  rw [QuantumQueryProtocol.map, QuantumQueryProtocol.run_bind, PMF.map]
  rfl

theorem QuantumQueryProtocol.maxQueries_bind_le {n : ℕ} {α β : Type*}
    (P : QuantumQueryProtocol n α) (f : α → QuantumQueryProtocol n β) (q : ℕ)
    (hf : ∀ a, (f a).maxQueries ≤ q) :
    (P.bind f).maxQueries ≤ P.maxQueries + q := by
  induction P with
  | pure a => simpa [QuantumQueryProtocol.bind, QuantumQueryProtocol.maxQueries] using hf a
  | measureBell circ next ih =>
    simp only [QuantumQueryProtocol.bind, QuantumQueryProtocol.maxQueries]
    rw [Nat.add_assoc]
    refine Nat.add_le_add_left ?_ _
    refine Finset.sup_le fun S _ => ?_
    exact le_trans (ih S)
      (Nat.add_le_add_right (Finset.le_sup (f := fun T => (next T).maxQueries) (Finset.mem_univ S))
        q)

theorem QuantumQueryProtocol.maxQueries_map {n : ℕ} {α β : Type*}
    (f : α → β) (P : QuantumQueryProtocol n α) :
    (P.map f).maxQueries = P.maxQueries := by
  induction P with
  | pure a => rfl
  | measureBell circ next ih =>
    simp only [QuantumQueryProtocol.map, QuantumQueryProtocol.bind,
      QuantumQueryProtocol.maxQueries]
    congr 1
    refine Finset.sup_congr rfl fun S _ => ih S

/-- Perform `m` independent executions of `circ` and collect all `m` Majorana–Bell outcomes. -/
def QuantumQueryProtocol.repeatMeasureBell {n : ℕ} (circ : OracleCircuit n) :
    (m : ℕ) → QuantumQueryProtocol n (Fin m → Finset (Fin (2 * n)))
  | 0 => .pure Fin.elim0
  | m + 1 =>
      .measureBell circ fun first =>
        (repeatMeasureBell circ m).map (Fin.cons first)

/-- `repeatMeasureBell circ m` samples from the `m`-fold i.i.d. product PMF
`Cslib.Probability.PMF.pi (fun _ : Fin m => circ.bellPMF M hM)`. -/
theorem QuantumQueryProtocol.run_repeatMeasureBell {n : ℕ} (circ : OracleCircuit n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∀ m : ℕ, (repeatMeasureBell circ m).run M hM =
      Cslib.Probability.PMF.pi (fun _ : Fin m => circ.bellPMF M hM)
  | 0 => by
    ext f
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [repeatMeasureBell, Cslib.Probability.PMF.pi_apply]
  | m + 1 => by
    rw [repeatMeasureBell, QuantumQueryProtocol.run, Cslib.Probability.PMF.pi_fin_succ]
    congr 1; funext first
    rw [QuantumQueryProtocol.run_map, run_repeatMeasureBell circ M hM m]

theorem QuantumQueryProtocol.maxQueries_repeatMeasureBell {n : ℕ} (circ : OracleCircuit n) :
    ∀ m : ℕ, (repeatMeasureBell circ m).maxQueries = m * circ.queryCount
  | 0 => by simp [repeatMeasureBell]
  | m + 1 => by
    simp only [repeatMeasureBell, QuantumQueryProtocol.maxQueries,
      QuantumQueryProtocol.maxQueries_map, maxQueries_repeatMeasureBell circ m]
    have hsup : Finset.univ.sup (fun _ : Finset (Fin (2 * n)) => m * circ.queryCount) =
        m * circ.queryCount := by
      apply le_antisymm
      · exact Finset.sup_le fun _ _ => le_refl _
      · exact Finset.le_sup (f := fun _ => m * circ.queryCount) (Finset.mem_univ ∅)
    rw [hsup]
    ring

/-- Sequentially execute a family of `k` protocols and collect their `k` outputs. -/
def QuantumQueryProtocol.seqFin {n : ℕ} {α : Type*} :
    ∀ {k : ℕ}, (Fin k → QuantumQueryProtocol n α) → QuantumQueryProtocol n (Fin k → α)
  | 0, _ => .pure Fin.elim0
  | _ + 1, P => (P 0).bind fun a => (seqFin fun i => P i.succ).map (Fin.cons a)

theorem QuantumQueryProtocol.maxQueries_seqFin_le {n : ℕ} {α : Type*} :
    ∀ {k : ℕ} (P : Fin k → QuantumQueryProtocol n α),
      (seqFin P).maxQueries ≤ ∑ i : Fin k, (P i).maxQueries
  | 0, _ => by simp [seqFin]
  | k + 1, P => by
    rw [seqFin, Fin.sum_univ_succ]
    refine QuantumQueryProtocol.maxQueries_bind_le (P 0) _ _ fun _ => ?_
    rw [QuantumQueryProtocol.maxQueries_map]
    exact maxQueries_seqFin_le (fun i => P i.succ)

/-- Union bound for sequential execution `seqFin`: the probability that at least one sub-protocol
fails is at most the sum of the individual failure bounds. -/
theorem QuantumQueryProtocol.toOuterMeasure_run_seqFin_compl_le {n : ℕ} {α : Type*}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∀ {k : ℕ} (P : Fin k → QuantumQueryProtocol n α) (good : Fin k → Set α) (δ : Fin k → ℝ≥0∞),
      (∀ i, ((P i).run M hM).toOuterMeasure (good i)ᶜ ≤ δ i) →
      ((seqFin P).run M hM).toOuterMeasure {f : Fin k → α | ∀ i, f i ∈ good i}ᶜ ≤
        ∑ i : Fin k, δ i
  | 0, _, good, _, _ => by
    have hemp : {f : Fin 0 → α | ∀ i, f i ∈ good i}ᶜ = ∅ := by
      ext f; simp
    rw [hemp]
    simp
  | k + 1, P, good, δ, hδ => by
    rw [seqFin, QuantumQueryProtocol.run_bind, Fin.sum_univ_succ]
    have hstep := toOuterMeasure_bind_failure_le
      ((P 0).run M hM)
      (fun a => ((seqFin fun i => P i.succ).map (Fin.cons a)).run M hM)
      (good 0)
      {f : Fin (k + 1) → α | ∀ i, f i ∈ good i}ᶜ
      (∑ i : Fin k, δ i.succ)
      (by
        intro a _ ha0
        rw [QuantumQueryProtocol.run_map, PMF.toOuterMeasure_map_apply]
        have hsub : (Fin.cons a ⁻¹' {f : Fin (k + 1) → α | ∀ i, f i ∈ good i}ᶜ) ⊆
            {g : Fin k → α | ∀ i, g i ∈ good i.succ}ᶜ := by
          intro g hg hgood
          apply hg
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa using ha0
          · intro j; simpa using hgood j
        exact le_trans (((seqFin fun i => P i.succ).run M hM).toOuterMeasure.mono hsub)
          (toOuterMeasure_run_seqFin_compl_le hM (fun i => P i.succ) (fun i => good i.succ)
            (fun i => δ i.succ) (fun i => hδ i.succ)))
    exact le_trans hstep (add_le_add (hδ 0) (le_refl _))

/-- Oracle conjugation transformer (`main.tex:523`): replaces every query to `M` or `M†` by
`M γ_μ M†` (using Hermiticity of `M γ_μ M†`), doubling query complexity. -/
noncomputable def OracleGate.conjugateOracle {n : ℕ} (μ : Fin (2 * n)) :
    OracleGate n → OracleCircuit n
  | .oracle =>
      [.oracle,
       .fixed (majorana μ ⊗ₖ 1)
         (kronecker_mem_unitaryGroup (majorana_mem_unitaryGroup μ) (one_mem _)),
       .oracleAdj]
  | .oracleAdj =>
      [.oracle,
       .fixed (majorana μ ⊗ₖ 1)
         (kronecker_mem_unitaryGroup (majorana_mem_unitaryGroup μ) (one_mem _)),
       .oracleAdj]
  | .fixed V hV => [.fixed V hV]

/-- Apply `OracleGate.conjugateOracle μ` to every gate in a circuit. -/
noncomputable def OracleCircuit.conjugateOracle {n : ℕ} (μ : Fin (2 * n)) :
    OracleCircuit n → OracleCircuit n
  | [] => []
  | g :: gs => g.conjugateOracle μ ++ OracleCircuit.conjugateOracle μ gs

theorem OracleCircuit.eval_conjugateOracle {n : ℕ} (μ : Fin (2 * n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (circ : OracleCircuit n) :
    OracleCircuit.eval M (circ.conjugateOracle μ) =
      OracleCircuit.eval (M * majorana μ * Mᴴ) circ := by
  induction circ with
  | nil => rfl
  | cons g gs ih =>
    rw [OracleCircuit.conjugateOracle, OracleCircuit.eval_append, ih, OracleCircuit.eval]
    congr 1
    cases g with
    | oracle =>
      simp only [OracleGate.conjugateOracle, OracleCircuit.eval, OracleGate.eval, mul_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
          Matrix.mul_assoc]
    | oracleAdj =>
      have hherm : (M * majorana μ * Mᴴ)ᴴ = M * majorana μ * Mᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            majorana_conjTranspose, Matrix.mul_assoc]
      simp only [OracleGate.conjugateOracle, OracleCircuit.eval, OracleGate.eval, mul_one]
      rw [hherm, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
          Matrix.mul_assoc]
    | fixed V hV =>
      simp [OracleGate.conjugateOracle, OracleCircuit.eval, OracleGate.eval]

theorem OracleCircuit.queryCount_conjugateOracle {n : ℕ} (μ : Fin (2 * n))
    (circ : OracleCircuit n) :
    (circ.conjugateOracle μ).queryCount = 2 * circ.queryCount := by
  induction circ with
  | nil => rfl
  | cons g gs ih =>
    rw [OracleCircuit.conjugateOracle, OracleCircuit.queryCount_append, ih,
        OracleCircuit.queryCount]
    cases g <;> simp [OracleGate.conjugateOracle, OracleCircuit.queryCount, OracleGate.queryCount]
      <;> omega

/-- Lift oracle conjugation `M ↦ M γ_μ M†` to an entire adaptive `QuantumQueryProtocol`. -/
noncomputable def QuantumQueryProtocol.conjugateOracle {n : ℕ} {α : Type*} (μ : Fin (2 * n)) :
    QuantumQueryProtocol n α → QuantumQueryProtocol n α
  | .pure a => .pure a
  | .measureBell circ next =>
      .measureBell (circ.conjugateOracle μ) fun S => (next S).conjugateOracle μ

/-- Exact simulation of `P` on oracle `M γ_μ M†` using only oracle access to `M` and `M†`. -/
theorem QuantumQueryProtocol.run_conjugateOracle {n : ℕ} {α : Type*} (μ : Fin (2 * n))
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hMμ : M * majorana μ * Mᴴ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : QuantumQueryProtocol n α) :
    (P.conjugateOracle μ).run M hM = P.run (M * majorana μ * Mᴴ) hMμ := by
  induction P with
  | pure a => rfl
  | measureBell circ next ih =>
    simp only [QuantumQueryProtocol.conjugateOracle, QuantumQueryProtocol.run]
    have hpmf : (circ.conjugateOracle μ).bellPMF M hM = circ.bellPMF (M * majorana μ * Mᴴ) hMμ := by
      ext S
      simp only [OracleCircuit.bellPMF, Cslib.Quantum.measure_apply,
        OracleCircuit.eval_conjugateOracle]
    rw [hpmf]
    congr 1; funext S
    exact ih S

/-- Oracle conjugation exactly doubles worst-case query complexity (`main.tex:523`). -/
theorem QuantumQueryProtocol.maxQueries_conjugateOracle {n : ℕ} {α : Type*} (μ : Fin (2 * n))
    (P : QuantumQueryProtocol n α) :
    (P.conjugateOracle μ).maxQueries = 2 * P.maxQueries := by
  induction P with
  | pure a => rfl
  | measureBell circ next ih =>
    simp only [QuantumQueryProtocol.conjugateOracle, QuantumQueryProtocol.maxQueries,
      OracleCircuit.queryCount_conjugateOracle, ih, Nat.mul_add]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun S _ => ?_
      exact Nat.mul_le_mul_left 2
        (Finset.le_sup (f := fun T => (next T).maxQueries) (Finset.mem_univ S))
    · have hsup : Finset.univ.sup (fun S => (next S).maxQueries) ≤
          (Finset.univ.sup (fun S => 2 * (next S).maxQueries)) / 2 := by
        refine Finset.sup_le fun S _ => ?_
        have hle : 2 * (next S).maxQueries ≤ Finset.univ.sup (fun T => 2 * (next T).maxQueries) :=
          Finset.le_sup (f := fun T => 2 * (next T).maxQueries) (Finset.mem_univ S)
        omega
      omega

/-! ### 3. Finite-PMF Bernstein, Bernoulli Square-Root, and Majority Amplification -/

private theorem real_exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  by_cases h0 : 0 ≤ u
  · have hb := Real.exp_bound' h0 hu (by norm_num : 0 < 2)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat,
      div_one, zero_add] at hb
    nlinarith [sq_nonneg u]
  · push Not at h0
    have hpos : 0 ≤ -u := by linarith
    have hsum := Real.sum_le_exp_of_nonneg hpos 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat,
      div_one, zero_add] at hsum
    have hden_pos : 0 < 1 + -u + (-u) ^ 2 / 2 := by nlinarith
    have hprod : 1 ≤ (1 + u + u ^ 2) * (1 + -u + (-u) ^ 2 / 2) := by
      have hid : (1 + u + u ^ 2) * (1 + -u + (-u) ^ 2 / 2) - 1 =
          u ^ 2 / 2 * ((u - 1 / 2) ^ 2 + 3 / 4) := by ring
      nlinarith [sq_nonneg u, sq_nonneg (u - 1 / 2)]
    have hmul : 1 ≤ (1 + u + u ^ 2) * Real.exp (-u) :=
      le_trans hprod (mul_le_mul_of_nonneg_left hsum (by nlinarith [sq_nonneg (u + 1 / 2)]))
    have hexp_inv : Real.exp u = (Real.exp (-u))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [hexp_inv]
    have h1 : 1 / Real.exp (-u) ≤ 1 + u + u ^ 2 := (div_le_iff₀ (Real.exp_pos (-u))).mpr hmul
    simpa [one_div] using h1

private theorem sum_pi_prod {m : ℕ} {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    (∑ ω : Fin m → α, (Cslib.Probability.PMF.pi (fun _ : Fin m => p) ω).toReal *
        ∏ j : Fin m, f (ω j)) =
      (∑ a : α, (p a).toReal * f a) ^ m := by
  have h1 : ∀ ω : Fin m → α,
      (Cslib.Probability.PMF.pi (fun _ : Fin m => p) ω).toReal * ∏ j : Fin m, f (ω j) =
      ∏ j : Fin m, ((p (ω j)).toReal * f (ω j)) := by
    intro ω
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin m) a => (p a).toReal * f a)]
  simp

private theorem pi_bernstein_upper {m : ℕ} {α : Type*} [Fintype α]
    (p : PMF α) (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
      {ω : Fin m → α |
        (∑ a : α, (p a).toReal * s a) + ε ≤ (∑ j : Fin m, s (ω j)) / (m : ℝ)} ≤
      ENNReal.ofReal
        (Real.exp (-(m : ℝ) * ε ^ 2 / (4 * (∑ a : α, (p a).toReal * s a ^ 2) + 4 * ε))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, ENNReal.ofReal_one]
    exact toOuterMeasure_le_one _ _
  set μ : ℝ := ∑ a : α, (p a).toReal * s a
  set v : ℝ := ∑ a : α, (p a).toReal * s a ^ 2
  have hp_sum : ∑ a : α, (p a).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    have hne : ∀ a : α, p a ≠ ⊤ := fun a => p.apply_ne_top a
    have hto := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_sum (fun a _ => hne a), ENNReal.toReal_one] at hto
    exact hto
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hμ_le : |μ| ≤ 1 := by
    calc
      |μ| ≤ ∑ a : α, |(p a).toReal * s a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, (p a).toReal * |s a| := by
            refine Finset.sum_congr rfl fun a _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ a : α, (p a).toReal * 1 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hs a) ENNReal.toReal_nonneg
      _ = 1 := by simp [hp_sum]
  let t : ℝ := ε / (2 * v + 2 * ε)
  have hden_pos : 0 < 2 * v + 2 * ε := by linarith
  have ht_nn : 0 ≤ t := div_nonneg (le_of_lt hε) (le_of_lt hden_pos)
  have ht_half : t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmgf_one : ∑ a : α, (p a).toReal * Real.exp (t * (s a - μ)) ≤ Real.exp (t ^ 2 * v) := by
    have hpt : ∀ a : α,
        Real.exp (t * (s a - μ)) ≤ 1 + t * (s a - μ) + t ^ 2 * (s a - μ) ^ 2 := by
      intro a
      have habs : |s a - μ| ≤ 2 := by
        calc
          |s a - μ| ≤ |s a| + |μ| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hs a) hμ_le
          _ = 2 := by norm_num
      have htu : t * (s a - μ) ≤ 1 := by
        have h1 : t * (s a - μ) ≤ t * |s a - μ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht_nn
        nlinarith
      have hb := real_exp_le_one_add_add_sq htu
      rwa [mul_pow] at hb
    have hsum_le :
        ∑ a : α, (p a).toReal * Real.exp (t * (s a - μ)) ≤
        ∑ a : α, (p a).toReal * (1 + t * (s a - μ) + t ^ 2 * (s a - μ) ^ 2) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg
    have hmean0 : ∑ a : α, (p a).toReal * (s a - μ) = 0 := by
      have hterm : ∀ a : α, (p a).toReal * (s a - μ) = (p a).toReal * s a - (p a).toReal * μ :=
        fun a => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      exact sub_self μ
    have hvar : ∑ a : α, (p a).toReal * (s a - μ) ^ 2 = v - μ ^ 2 := by
      have hterm : ∀ a : α, (p a).toReal * (s a - μ) ^ 2 =
          (p a).toReal * s a ^ 2 - 2 * μ * ((p a).toReal * s a) + (p a).toReal * μ ^ 2 :=
        fun a => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hp_sum, one_mul]
      change v - 2 * μ * μ + μ ^ 2 = v - μ ^ 2
      ring
    have hexpand :
        ∑ a : α, (p a).toReal * (1 + t * (s a - μ) + t ^ 2 * (s a - μ) ^ 2) =
        1 + t ^ 2 * (v - μ ^ 2) := by
      have hterm : ∀ a : α,
          (p a).toReal * (1 + t * (s a - μ) + t ^ 2 * (s a - μ) ^ 2) =
          (p a).toReal + t * ((p a).toReal * (s a - μ)) +
            t ^ 2 * ((p a).toReal * (s a - μ) ^ 2) := fun a => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hmean0, hvar]
      ring
    calc
      ∑ a : α, (p a).toReal * Real.exp (t * (s a - μ))
          ≤ 1 + t ^ 2 * (v - μ ^ 2) := by rwa [hexpand] at hsum_le
      _ ≤ 1 + t ^ 2 * v := by nlinarith [sq_nonneg t, sq_nonneg μ]
      _ ≤ Real.exp (t ^ 2 * v) := by linarith [Real.add_one_le_exp (t ^ 2 * v)]
  have hmgf_prod :
      (∑ ω : Fin m → α, (Cslib.Probability.PMF.pi (fun _ : Fin m => p) ω).toReal *
          Real.exp (t * ∑ j : Fin m, (s (ω j) - μ))) ≤
        Real.exp ((m : ℝ) * (t ^ 2 * v)) := by
    have hprod : ∀ ω : Fin m → α,
        Real.exp (t * ∑ j : Fin m, (s (ω j) - μ)) =
        ∏ j : Fin m, Real.exp (t * (s (ω j) - μ)) := fun ω => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [sum_pi_prod (m := m) p (fun a => Real.exp (t * (s a - μ)))]
    have hnn : 0 ≤ ∑ a : α, (p a).toReal * Real.exp (t * (s a - μ)) :=
      Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (le_of_lt (Real.exp_pos _))
    calc
      (∑ a : α, (p a).toReal * Real.exp (t * (s a - μ))) ^ m
          ≤ (Real.exp (t ^ 2 * v)) ^ m := pow_le_pow_left₀ hnn hmgf_one m
      _ = Real.exp ((m : ℝ) * (t ^ 2 * v)) := by rw [← Real.exp_nat_mul]
  let E : Set (Fin m → α) := {ω | μ + ε ≤ (∑ j : Fin m, s (ω j)) / (m : ℝ)}
  have hmarkov :
      ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure E).toReal *
        Real.exp (t * ((m : ℝ) * ε)) ≤ Real.exp ((m : ℝ) * (t ^ 2 * v)) := by
    classical
    rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
    refine le_trans ?_ hmgf_prod
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with hω
    · rw [one_mul]
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_left ?_ ht_nn
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hsum_ge : (μ + ε) * (m : ℝ) ≤ ∑ j : Fin m, s (ω j) :=
        (le_div_iff₀ hm_r).mp hω
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      linarith
    · rw [zero_mul]
      exact le_of_lt (Real.exp_pos _)
  have htoReal :
      ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure E).toReal ≤
        Real.exp (-(m : ℝ) * ε ^ 2 / (4 * v + 4 * ε)) := by
    have h1 : ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure E).toReal ≤
        Real.exp ((m : ℝ) * (t ^ 2 * v) - t * ((m : ℝ) * ε)) := by
      rw [Real.exp_sub]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hmarkov
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hexp_le : t ^ 2 * v - t * ε ≤ -(ε ^ 2 / (4 * v + 4 * ε)) := by
      have htv : t * v ≤ ε / 2 := by
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      have hstep : t * (t * v - ε) ≤ -(t * (ε / 2)) := by nlinarith
      have hteq : t * (ε / 2) = ε ^ 2 / (4 * v + 4 * ε) := by
        dsimp only [t]
        have h4 : (4 * v + 4 * ε : ℝ) = (2 * v + 2 * ε) * 2 := by ring
        rw [h4]
        field_simp [ne_of_gt hden_pos]
      nlinarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul := mul_le_mul_of_nonneg_left hexp_le hm_nn
    have hlhs : (m : ℝ) * (t ^ 2 * v) - t * ((m : ℝ) * ε) = (m : ℝ) * (t ^ 2 * v - t * ε) := by
      ring
    have hrhs : -(m : ℝ) * ε ^ 2 / (4 * v + 4 * ε) = (m : ℝ) * -(ε ^ 2 / (4 * v + 4 * ε)) := by
      ring
    linarith
  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ E)]
  exact ENNReal.ofReal_le_ofReal htoReal

/-- **Finite-PMF Bernstein inequality** on `Cslib.Probability.PMF.pi`:
for `|s a| ≤ 1`, `μ = E[s]`, `v = E[s²]`, and `ε > 0`,
`Pr[|X̄ - μ| ≥ ε] ≤ 2 exp(-m ε² / (4v + 4ε))`. -/
theorem pi_bernstein_le {m : ℕ} {α : Type*} [Fintype α]
    (p : PMF α) (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
      {ω : Fin m → α |
        ε ≤ |(∑ j : Fin m, s (ω j)) / (m : ℝ) - ∑ a : α, (p a).toReal * s a|} ≤
      ENNReal.ofReal
        (2 * Real.exp (-(m : ℝ) * ε ^ 2 / (4 * (∑ a : α, (p a).toReal * s a ^ 2) + 4 * ε))) := by
  have hsplit := toOuterMeasure_abs_sub_ge_le
    (Cslib.Probability.PMF.pi (fun _ : Fin m => p))
    (fun ω : Fin m → α => (∑ j : Fin m, s (ω j)) / (m : ℝ))
    (∑ a : α, (p a).toReal * s a) ε
  have hup := pi_bernstein_upper (m := m) p s hs hε
  have hneg_hs : ∀ a, |(-s a)| ≤ 1 := fun a => by simpa [abs_neg] using hs a
  have hlo_raw := pi_bernstein_upper (m := m) p (fun a => -s a) hneg_hs hε
  have hlo :
      (Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
        {ω : Fin m → α |
          (∑ j : Fin m, s (ω j)) / (m : ℝ) ≤ (∑ a : α, (p a).toReal * s a) - ε} ≤
      ENNReal.ofReal
        (Real.exp (-(m : ℝ) * ε ^ 2 / (4 * (∑ a : α, (p a).toReal * s a ^ 2) + 4 * ε))) := by
    convert hlo_raw using 2
    · ext ω
      simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, neg_div, mul_neg]
      constructor <;> intro h <;> linarith
    · congr 4
      refine Finset.sum_congr rfl fun a _ => by ring
  refine le_trans hsplit (le_trans (add_le_add hup hlo) ?_)
  rw [← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)), two_mul]

/-- **Bernoulli square-root concentration**: estimating `√p` from `m` i.i.d. indicators of an
event `A` achieves `|√p̂ - √p| ≤ 2γ` with failure probability `≤ 2 exp(-m γ² / 4)` uniformly in
`p ∈ [0, 1]` (resolving the `p → 0` singularity of `main.tex:243`). -/
theorem bernoulli_sqrt_concentration {m : ℕ} {α : Type*} [Fintype α]
    (p : PMF α) (A : α → Prop) [DecidablePred A] {γ : ℝ} (hγ : 0 < γ) :
    (Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
      {ω : Fin m → α |
        2 * γ < |Real.sqrt ((∑ j : Fin m, if A (ω j) then (1 : ℝ) else 0) / (m : ℝ)) -
          Real.sqrt (∑ a : α, (p a).toReal * if A a then (1 : ℝ) else 0)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * γ ^ 2 / 4)) := by
  let s : α → ℝ := fun a => if A a then 1 else 0
  have hs : ∀ a, |s a| ≤ 1 := fun a => by dsimp only [s]; split_ifs <;> norm_num
  set μ : ℝ := ∑ a : α, (p a).toReal * s a
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun a _ =>
    mul_nonneg ENNReal.toReal_nonneg (by dsimp only [s]; split_ifs <;> norm_num)
  have hv_eq : ∑ a : α, (p a).toReal * s a ^ 2 = μ := by
    refine Finset.sum_congr rfl fun a _ => by
      dsimp only [s]; split_ifs <;> ring
  let ε : ℝ := γ * Real.sqrt μ + γ ^ 2
  have hε_pos : 0 < ε := by positivity
  have hsub :
      {ω : Fin m → α |
        2 * γ < |Real.sqrt ((∑ j : Fin m, s (ω j)) / (m : ℝ)) - Real.sqrt μ|} ⊆
      {ω : Fin m → α | ε ≤ |(∑ j : Fin m, s (ω j)) / (m : ℝ) - μ|} := by
    intro ω hω
    set pHat : ℝ := (∑ j : Fin m, s (ω j)) / (m : ℝ)
    change 2 * γ < |Real.sqrt pHat - Real.sqrt μ| at hω
    change ε ≤ |pHat - μ|
    have hpHat_nn : 0 ≤ pHat := div_nonneg
      (Finset.sum_nonneg fun j _ => by dsimp only [s]; split_ifs <;> norm_num)
      (Nat.cast_nonneg m)
    have hsq_diff : pHat - μ = (Real.sqrt pHat - Real.sqrt μ) * (Real.sqrt pHat + Real.sqrt μ) := by
      have h1 := Real.sq_sqrt hpHat_nn
      have h2 := Real.sq_sqrt hμ_nn
      nlinarith
    rcases le_or_gt (Real.sqrt μ) (Real.sqrt pHat) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hω
      have hdiff : ε ≤ pHat - μ := by
        dsimp only [ε]
        nlinarith [Real.sqrt_nonneg μ, Real.sqrt_nonneg pHat]
      exact le_trans hdiff (le_abs_self _)
    · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at hω
      have hdiff : ε ≤ μ - pHat := by
        dsimp only [ε]
        nlinarith [Real.sqrt_nonneg μ, Real.sqrt_nonneg pHat]
      have habs : μ - pHat = -(pHat - μ) := by ring
      rw [← abs_neg]
      exact le_trans hdiff (by rw [← habs]; exact le_abs_self _)
  refine le_trans ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure.mono hsub) ?_
  refine le_trans (pi_bernstein_le (m := m) p s hs hε_pos) ?_
  rw [hv_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hden_le : 4 * μ + 4 * ε ≤ 4 * (Real.sqrt μ + γ) ^ 2 := by
    dsimp only [ε]
    have hsq := Real.sq_sqrt hμ_nn
    nlinarith [Real.sqrt_nonneg μ]
  have hden_pos : 0 < 4 * μ + 4 * ε := by linarith
  have hnum_eq : ε ^ 2 = γ ^ 2 * (Real.sqrt μ + γ) ^ 2 := by dsimp only [ε]; ring
  have hsq_pos : 0 < (Real.sqrt μ + γ) ^ 2 := by positivity
  have hfrac : γ ^ 2 / 4 ≤ ε ^ 2 / (4 * μ + 4 * ε) := by
    rw [hnum_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]
    nlinarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmul := mul_le_mul_of_nonneg_left hfrac hm_nn
  have hl : -(m : ℝ) * ε ^ 2 / (4 * μ + 4 * ε) = -((m : ℝ) * (ε ^ 2 / (4 * μ + 4 * ε))) := by ring
  have hr : -(m : ℝ) * γ ^ 2 / 4 = -((m : ℝ) * (γ ^ 2 / 4)) := by ring
  linarith

/-- Empirical majority/mode selector on a finite nonempty type `α`: returns an element maximizing
the empirical count among `m` samples. -/
noncomputable def empiricalMode {m : ℕ} {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (ω : Fin m → α) : α :=
  (Finset.exists_max_image Finset.univ
    (fun a : α => (Finset.univ.filter fun j : Fin m => ω j = a).card)
    Finset.univ_nonempty).choose

/-- **Majority / mode amplification**: if a single outcome `a₀` has probability `≥ 3/4`, then
the empirical mode of `m ≥ 1` i.i.d. samples equals `a₀` with failure probability
`≤ 2 exp(-m / 32)` (built directly on `Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`). -/
theorem majority_mode_amplification {m : ℕ} (hm : 1 ≤ m)
    {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : PMF α) {a₀ : α} (hp : (3 / 4 : ℝ) ≤ (p a₀).toReal) :
    (Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure
      {ω : Fin m → α | empiricalMode ω ≠ a₀} ≤
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ) / 32)) := by
  let s : α → ℝ := fun a => if a = a₀ then 1 else 0
  have hs : ∀ a, |s a| ≤ 1 := fun a => by dsimp only [s]; split_ifs <;> norm_num
  have hmean : ∑ a : α, (p a).toReal * s a = (p a₀).toReal := by
    rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [s, ha]) (by simp)]
    simp [s]
  have hsub :
      {ω : Fin m → α | empiricalMode ω ≠ a₀} ⊆
      {ω : Fin m → α | (1 / 4 : ℝ) ≤ |(∑ j : Fin m, s (ω j)) / (m : ℝ) -
        ∑ a : α, (p a).toReal * s a|} := by
    intro ω hne
    rw [hmean]
    by_contra hlt
    have hlt' : |(∑ j : Fin m, s (ω j)) / (m : ℝ) - (p a₀).toReal| < 1 / 4 := not_le.mp hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt_half : (1 / 2 : ℝ) < (∑ j : Fin m, s (ω j)) / (m : ℝ) := by
      have h1 := (abs_lt.mp hlt').1
      linarith
    have hcard_a0 :
        ((Finset.univ.filter fun j : Fin m => ω j = a₀).card : ℝ) = ∑ j : Fin m, s (ω j) := by
      simp only [s, Finset.sum_boole]
    have hgt_m2 : (m : ℝ) / 2 < ((Finset.univ.filter fun j : Fin m => ω j = a₀).card : ℝ) := by
      rw [hcard_a0]
      have h1 := (lt_div_iff₀ hm_pos).mp hgt_half
      linarith
    have hmax := (Finset.exists_max_image Finset.univ
      (fun a : α => (Finset.univ.filter fun j : Fin m => ω j = a).card)
      Finset.univ_nonempty).choose_spec.2 a₀ (Finset.mem_univ a₀)
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin m => ω j = empiricalMode ω)
        (Finset.univ.filter fun j : Fin m => ω j = a₀) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact hne (h1.symm.trans h2)
    have hsum_card :
        (Finset.univ.filter fun j : Fin m => ω j = empiricalMode ω).card +
        (Finset.univ.filter fun j : Fin m => ω j = a₀).card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hmax_r : ((Finset.univ.filter fun j : Fin m => ω j = a₀).card : ℝ) ≤
        ((Finset.univ.filter fun j : Fin m => ω j = empiricalMode ω).card : ℝ) :=
      Nat.cast_le.mpr hmax
    have hsum_r :
        ((Finset.univ.filter fun j : Fin m => ω j = empiricalMode ω).card : ℝ) +
        ((Finset.univ.filter fun j : Fin m => ω j = a₀).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hsum_card
    linarith
  refine le_trans ((Cslib.Probability.PMF.pi (fun _ : Fin m => p)).toOuterMeasure.mono hsub) ?_
  have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) p s hs
    (γ := (1 / 4 : ℝ)) (by norm_num)
  refine le_trans hhoeff (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  ring_nf
  linarith

end Papers.arxiv_2407_12649
