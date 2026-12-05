module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM
public import Papers.arxiv_2402_18648.EntropyInequalities
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_18648.Communication

/-!
# Analysis of qubit `f`-BB84 (Section 3)

This module formalizes Section 3 of `arXiv:2402.18648` ("Linear gate bounds against natural
functions for position-verification" by Vahid Asadi, Richard Cleve, Eric Culf, and Alex May),
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.bb84Proj`: BB84 basis projector `Π^{q, b} = H^q |b⟩⟨b| H^q`.
* `Papers.arxiv_2402_18648.fbb84SuccessProb` / `FBB84CorrectOn`: Definition `def:qubitfbb84`
  (L580-589).
* `Papers.arxiv_2402_18648.fbb84Set0` / `fbb84Set1`: the 0-set `S^ε_0` and 1-set `S^ε_1` of
  Definition `def:01setBB84` (L736-739).

## Main results

* `Papers.arxiv_2402_18648.fbb84_condEntropy_bounds_zero` and
  `Papers.arxiv_2402_18648.fbb84_condEntropy_bounds_one`: Lemma `lemma:condentropybounds`
  (L744-758) for `ε ∈ [0, 1/2]`.
* `Papers.arxiv_2402_18648.fbb84_condEntropy_bounds_counterexample`: counterexample showing
  Lemma `lemma:condentropybounds` fails for every `ε ∈ (1/2, 1]` because binary entropy decreases
  on `[1/2, 1]`.
* `Papers.arxiv_2402_18648.binaryEntropy_011_lt_half`: exact proof that `h(0.11) < 1 / 2`.
* `Papers.arxiv_2402_18648.fbb84_traceDistance_lower_bound`: quantitative trace-distance
  separation between `S^ε_0` and `S^ε_1` via Theorem 1 (`thm:CIT`) and Theorem 2
  (`eq:condentropycont`).
* `Papers.arxiv_2402_18648.fbb84_disjoint_sets` (`lemma:fBB84emptyintersection`, L780-816):
  for every `ε < 0.11`, `S^ε_0 ∩ S^ε_1 = ∅`.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Kronecker

variable {M M' κ : Type*} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M']
  [Fintype κ] [DecidableEq κ]

/-- BB84 basis projector `Π^{q, b} = H^q |b⟩⟨b| H^q` (Definition `def:qubitfbb84`, L581). -/
@[expose] noncomputable def bb84Proj (q b : Bool) : Matrix Bool Bool ℂ :=
  if q then hadBasisProj b else compBasisProj b

/-- Computational-basis BB84 projector `bb84Proj false b = compBasisProj b`. -/
@[simp] theorem bb84Proj_false (b : Bool) : bb84Proj false b = compBasisProj b := rfl

/-- Hadamard-basis BB84 projector `bb84Proj true b = hadBasisProj b`. -/
@[simp] theorem bb84Proj_true (b : Bool) : bb84Proj true b = hadBasisProj b := rfl

/-- Joint guessing probability `∑_b tr((Π^{q, b}_R ⊗ Λ^b_M ⊗ Λ'^b_{M'}) ρ_{RMM'})`
(Definition `def:qubitfbb84`, L587). -/
@[expose] noncomputable def fbb84SuccessProb
    (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) (q : Bool)
    (ΛM : POVM Bool M) (ΛM' : POVM Bool M') : ℝ :=
  ∑ b : Bool, ((bb84Proj q b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * ρ).trace.re

/-- Expansion of `fbb84SuccessProb` as its sum over `b : Bool`. -/
theorem fbb84SuccessProb_eq_sum
    (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) (q : Bool)
    (ΛM : POVM Bool M) (ΛM' : POVM Bool M') :
    fbb84SuccessProb ρ q ΛM ΛM' =
      ∑ b : Bool, ((bb84Proj q b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * ρ).trace.re := rfl

/-- **Definition (`def:qubitfbb84`, L580-589)**: the post-first-round state `ρ_{RMM'}` completes
the qubit `f`-BB84 task `ε`-correctly in basis `q = f(x, y)`. -/
@[expose] def FBB84CorrectOn (ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) (q : Bool)
    (ε : ℝ) : Prop :=
  ∃ (ΛM : POVM Bool M) (ΛM' : POVM Bool M'), 1 - ε ≤ fbb84SuccessProb ρ q ΛM ΛM'

/-- Single-party guessing probability `∑_b tr((Π^{q, b}_R ⊗ Λ^b_K) τ_{RK})` of measuring `K`
to guess the outcome of measuring `R` in basis `q`. -/
@[expose] noncomputable def bb84GuessProb (τ : Matrix (Bool × κ) (Bool × κ) ℂ) (q : Bool)
    (Λ : POVM Bool κ) : ℝ :=
  ∑ b : Bool, ((bb84Proj q b ⊗ₖ Λ.effect b) * τ).trace.re

/-- **Definition (`def:01setBB84`, L736-739)**: the 0-set `S^ε_0` of density matrices `ρ_{RMM'}`
for which measurements on `M` and on `M'` each guess the computational-basis outcome on `R` with
probability at least `1 - ε`. -/
@[expose] def fbb84Set0 (ε : ℝ) : Set (Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) :=
  { ρ | IsDensityMatrix ρ ∧
    (∃ ΛM : POVM Bool M, 1 - ε ≤ bb84GuessProb (traceOutThird ρ) false ΛM) ∧
    (∃ ΛM' : POVM Bool M', 1 - ε ≤ bb84GuessProb (traceOutSecond ρ) false ΛM') }

/-- **Definition (`def:01setBB84`, L736-739)**: the 1-set `S^ε_1` of density matrices `ρ_{RMM'}`
for which measurements on `M` and on `M'` each guess the Hadamard-basis outcome on `R` with
probability at least `1 - ε`. -/
@[expose] def fbb84Set1 (ε : ℝ) : Set (Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ) :=
  { ρ | IsDensityMatrix ρ ∧
    (∃ ΛM : POVM Bool M, 1 - ε ≤ bb84GuessProb (traceOutThird ρ) true ΛM) ∧
    (∃ ΛM' : POVM Bool M', 1 - ε ≤ bb84GuessProb (traceOutSecond ρ) true ΛM') }

private theorem bb84Proj_posSemidef (q b : Bool) : (bb84Proj q b).PosSemidef := by
  have hcomp : (compBasisProj b).PosSemidef := by
    rw [compBasisProj_eq_single]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext u v; cases b <;> cases u <;> cases v <;> simp
    · simp only [dotProduct, mulVec, Pi.star_apply, Matrix.single_apply, Fintype.sum_bool]
      cases b <;> simp [Complex.conj_mul', Complex.nonneg_iff]
  cases q
  · simpa [bb84Proj] using hcomp
  · simpa [bb84Proj, hadBasisProj_eq] using
      hcomp.mul_mul_conjTranspose_same Cslib.Quantum.Gate.hadamardMatrix

private theorem bb84Proj_sum (q : Bool) : bb84Proj q false + bb84Proj q true = 1 := by
  cases q
  · ext x y; cases x <;> cases y <;> simp [bb84Proj, compBasisProj_apply]
  · have hHH : Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrixᴴ = 1 :=
      (mem_unitaryGroup_iff).mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    have hcomp : compBasisProj false + compBasisProj true = 1 := by
      ext x y; cases x <;> cases y <;> simp [compBasisProj_apply]
    simp only [bb84Proj, ite_true, hadBasisProj_eq]
    rw [← Matrix.add_mul, ← Matrix.mul_add, hcomp, Matrix.mul_one, hHH]

/-- Single-party guessing probability on a density matrix is at most `1`. -/
theorem bb84GuessProb_le_one {τ : Matrix (Bool × κ) (Bool × κ) ℂ} (hτ : IsDensityMatrix τ)
    (q : Bool) (Λ : POVM Bool κ) : bb84GuessProb τ q Λ ≤ 1 := by
  have hle_each (b : Bool) :
      ((bb84Proj q b ⊗ₖ Λ.effect b) * τ).trace.re ≤
        ((bb84Proj q b ⊗ₖ (1 : Matrix κ κ ℂ)) * τ).trace.re := by
    have h1 : (1 - Λ.effect b).PosSemidef := by
      have hs := Λ.sum_effect
      rw [Fintype.sum_bool] at hs
      cases b
      · have hdiff : 1 - Λ.effect false = Λ.effect true := by
          rw [← hs, add_sub_cancel_right]
        rw [hdiff]; exact Λ.posSemidef true
      · have hdiff : 1 - Λ.effect true = Λ.effect false := by
          rw [← hs, add_sub_cancel_left]
        rw [hdiff]; exact Λ.posSemidef false
    have hdiff_psd : (bb84Proj q b ⊗ₖ (1 - Λ.effect b)).PosSemidef :=
      (bb84Proj_posSemidef q b).kronecker h1
    have hge := (Complex.nonneg_iff.mp (posSemidef_mul_trace_nonneg hdiff_psd hτ.posSemidef)).1
    have hsub : bb84Proj q b ⊗ₖ (1 - Λ.effect b) =
        bb84Proj q b ⊗ₖ (1 : Matrix κ κ ℂ) - bb84Proj q b ⊗ₖ Λ.effect b := by
      ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩; simp [mul_sub]
    rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re] at hge
    linarith
  calc
    bb84GuessProb τ q Λ
        ≤ ∑ b : Bool, ((bb84Proj q b ⊗ₖ (1 : Matrix κ κ ℂ)) * τ).trace.re :=
          Finset.sum_le_sum fun b _ => hle_each b
    _ = ((∑ b : Bool, bb84Proj q b ⊗ₖ (1 : Matrix κ κ ℂ)) * τ).trace.re := by
          rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul]
    _ = 1 := by
          have hsum : ∑ b : Bool, bb84Proj q b ⊗ₖ (1 : Matrix κ κ ℂ) = 1 := by
            rw [Fintype.sum_bool, add_comm, ← add_kronecker, bb84Proj_sum, one_kronecker_one]
          rw [hsum, Matrix.one_mul, hτ.trace_eq_one, Complex.one_re]

/-- `FBB84CorrectOn ρ false ε` implies `ρ ∈ S^ε_0` for any density matrix `ρ`. -/
theorem fbb84CorrectOn_mem_fbb84Set0 {ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    (hρ : IsDensityMatrix ρ) {ε : ℝ} (hcorr : FBB84CorrectOn ρ false ε) :
    ρ ∈ fbb84Set0 ε := by
  obtain ⟨ΛM, ΛM', hprob⟩ := hcorr
  refine ⟨hρ, ⟨ΛM, ?_⟩, ⟨ΛM', ?_⟩⟩
  · refine hprob.trans (Finset.sum_le_sum fun b _ => ?_)
    have h1 : (1 - ΛM'.effect b).PosSemidef := by
      have hs := ΛM'.sum_effect
      rw [Fintype.sum_bool] at hs
      cases b
      · rw [show 1 - ΛM'.effect false = ΛM'.effect true by rw [← hs, add_sub_cancel_right]]
        exact ΛM'.posSemidef true
      · rw [show 1 - ΛM'.effect true = ΛM'.effect false by rw [← hs, add_sub_cancel_left]]
        exact ΛM'.posSemidef false
    have hdiff_psd : (bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ (1 - ΛM'.effect b))).PosSemidef :=
      (bb84Proj_posSemidef false b).kronecker ((ΛM.posSemidef b).kronecker h1)
    have hge := (Complex.nonneg_iff.mp (posSemidef_mul_trace_nonneg hdiff_psd hρ.posSemidef)).1
    have hsub : bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ (1 - ΛM'.effect b)) =
        bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ (1 : Matrix M' M' ℂ)) -
        bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b) := by
      ext ⟨a₁, m₁, m'₁⟩ ⟨a₂, m₂, m'₂⟩; simp; ring
    have htr : ((bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ (1 : Matrix M' M' ℂ))) * ρ).trace =
        ((bb84Proj false b ⊗ₖ ΛM.effect b) * traceOutThird ρ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, traceOutThird_apply]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_eq_single m']
      · simp
      · intro m'₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ m') h
    rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re, htr] at hge
    linarith
  · refine hprob.trans (Finset.sum_le_sum fun b _ => ?_)
    have h1 : (1 - ΛM.effect b).PosSemidef := by
      have hs := ΛM.sum_effect
      rw [Fintype.sum_bool] at hs
      cases b
      · rw [show 1 - ΛM.effect false = ΛM.effect true by rw [← hs, add_sub_cancel_right]]
        exact ΛM.posSemidef true
      · rw [show 1 - ΛM.effect true = ΛM.effect false by rw [← hs, add_sub_cancel_left]]
        exact ΛM.posSemidef false
    have hdiff_psd : (bb84Proj false b ⊗ₖ ((1 - ΛM.effect b) ⊗ₖ ΛM'.effect b)).PosSemidef :=
      (bb84Proj_posSemidef false b).kronecker (h1.kronecker (ΛM'.posSemidef b))
    have hge := (Complex.nonneg_iff.mp (posSemidef_mul_trace_nonneg hdiff_psd hρ.posSemidef)).1
    have hsub : bb84Proj false b ⊗ₖ ((1 - ΛM.effect b) ⊗ₖ ΛM'.effect b) =
        bb84Proj false b ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ ΛM'.effect b) -
        bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b) := by
      ext ⟨a₁, m₁, m'₁⟩ ⟨a₂, m₂, m'₂⟩; simp; ring
    have htr : ((bb84Proj false b ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ ΛM'.effect b)) * ρ).trace =
        ((bb84Proj false b ⊗ₖ ΛM'.effect b) * traceOutSecond ρ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, traceOutSecond_apply]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m'₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      trans ∑ m'₂ : M', ∑ m₁ : M, ∑ m₂ : M,
          (bb84Proj false b r₁ r₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) * ΛM'.effect b m'₁ m'₂)) *
            ρ (r₂, (m₂, m'₂)) (r₁, (m₁, m'₁))
      · trans ∑ m₁ : M, ∑ m'₂ : M', ∑ m₂ : M,
            (bb84Proj false b r₁ r₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) * ΛM'.effect b m'₁ m'₂)) *
              ρ (r₂, (m₂, m'₂)) (r₁, (m₁, m'₁))
        · refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun m'₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single m]
        · simp
        · intro m₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ m) h
    rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re, htr] at hge
    linarith

/-- `FBB84CorrectOn ρ true ε` implies `ρ ∈ S^ε_1` for any density matrix `ρ`. -/
theorem fbb84CorrectOn_mem_fbb84Set1 {ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    (hρ : IsDensityMatrix ρ) {ε : ℝ} (hcorr : FBB84CorrectOn ρ true ε) :
    ρ ∈ fbb84Set1 ε := by
  obtain ⟨ΛM, ΛM', hprob⟩ := hcorr
  refine ⟨hρ, ⟨ΛM, ?_⟩, ⟨ΛM', ?_⟩⟩
  · refine hprob.trans (Finset.sum_le_sum fun b _ => ?_)
    have h1 : (1 - ΛM'.effect b).PosSemidef := by
      have hs := ΛM'.sum_effect
      rw [Fintype.sum_bool] at hs
      cases b
      · rw [show 1 - ΛM'.effect false = ΛM'.effect true by rw [← hs, add_sub_cancel_right]]
        exact ΛM'.posSemidef true
      · rw [show 1 - ΛM'.effect true = ΛM'.effect false by rw [← hs, add_sub_cancel_left]]
        exact ΛM'.posSemidef false
    have hdiff_psd : (bb84Proj true b ⊗ₖ (ΛM.effect b ⊗ₖ (1 - ΛM'.effect b))).PosSemidef :=
      (bb84Proj_posSemidef true b).kronecker ((ΛM.posSemidef b).kronecker h1)
    have hge := (Complex.nonneg_iff.mp (posSemidef_mul_trace_nonneg hdiff_psd hρ.posSemidef)).1
    have hsub : bb84Proj true b ⊗ₖ (ΛM.effect b ⊗ₖ (1 - ΛM'.effect b)) =
        bb84Proj true b ⊗ₖ (ΛM.effect b ⊗ₖ (1 : Matrix M' M' ℂ)) -
        bb84Proj true b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b) := by
      ext ⟨a₁, m₁, m'₁⟩ ⟨a₂, m₂, m'₂⟩; simp; ring
    have htr : ((bb84Proj true b ⊗ₖ (ΛM.effect b ⊗ₖ (1 : Matrix M' M' ℂ))) * ρ).trace =
        ((bb84Proj true b ⊗ₖ ΛM.effect b) * traceOutThird ρ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, traceOutThird_apply]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_eq_single m']
      · simp
      · intro m'₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ m') h
    rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re, htr] at hge
    linarith
  · refine hprob.trans (Finset.sum_le_sum fun b _ => ?_)
    have h1 : (1 - ΛM.effect b).PosSemidef := by
      have hs := ΛM.sum_effect
      rw [Fintype.sum_bool] at hs
      cases b
      · rw [show 1 - ΛM.effect false = ΛM.effect true by rw [← hs, add_sub_cancel_right]]
        exact ΛM.posSemidef true
      · rw [show 1 - ΛM.effect true = ΛM.effect false by rw [← hs, add_sub_cancel_left]]
        exact ΛM.posSemidef false
    have hdiff_psd : (bb84Proj true b ⊗ₖ ((1 - ΛM.effect b) ⊗ₖ ΛM'.effect b)).PosSemidef :=
      (bb84Proj_posSemidef true b).kronecker (h1.kronecker (ΛM'.posSemidef b))
    have hge := (Complex.nonneg_iff.mp (posSemidef_mul_trace_nonneg hdiff_psd hρ.posSemidef)).1
    have hsub : bb84Proj true b ⊗ₖ ((1 - ΛM.effect b) ⊗ₖ ΛM'.effect b) =
        bb84Proj true b ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ ΛM'.effect b) -
        bb84Proj true b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b) := by
      ext ⟨a₁, m₁, m'₁⟩ ⟨a₂, m₂, m'₂⟩; simp; ring
    have htr : ((bb84Proj true b ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ ΛM'.effect b)) * ρ).trace =
        ((bb84Proj true b ⊗ₖ ΛM'.effect b) * traceOutSecond ρ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, traceOutSecond_apply]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m'₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      trans ∑ m'₂ : M', ∑ m₁ : M, ∑ m₂ : M,
          (bb84Proj true b r₁ r₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) * ΛM'.effect b m'₁ m'₂)) *
            ρ (r₂, (m₂, m'₂)) (r₁, (m₁, m'₁))
      · trans ∑ m₁ : M, ∑ m'₂ : M', ∑ m₂ : M,
            (bb84Proj true b r₁ r₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) * ΛM'.effect b m'₁ m'₂)) *
              ρ (r₂, (m₂, m'₂)) (r₁, (m₁, m'₁))
        · refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun m'₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single m]
        · simp
        · intro m₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ m) h
    rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re, htr] at hge
    linarith

/-! ### Conditional entropy bounds (`lemma:condentropybounds`, Section 3.1, L744-758) -/

private theorem posSemidef_eq_zero_of_trace_eq_zero {α : Type*} [Fintype α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (htr : A.trace = 0) : A = 0 := by
  classical
  have hH := hA.isHermitian
  have hsum : ∑ i : α, hH.eigenvalues i = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [htr] at ht
    have hc : ((∑ i : α, hH.eigenvalues i : ℝ) : ℂ) = 0 := by push_cast; exact ht.symm
    exact Complex.ofReal_eq_zero.mp hc
  have heig (i : α) : hH.eigenvalues i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hA.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  have hspec := hH.spectral_theorem
  rw [hspec]
  have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues : α → ℂ) = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, heig]
  rw [hdiag, map_zero]

/-- Core Holevo + Fano inequality in the computational basis: if a POVM `Λ` on `κ` guesses
the computational-basis measurement on `Bool` with probability `≥ 1 - ε` (`ε ∈ [0, 1/2]`), then
`H(Z | κ)_{M_Z(τ)} ≤ h(ε)`. -/
private theorem condEntropy_measureCompBasis_le_binaryEntropy
    {τ : Matrix (Bool × κ) (Bool × κ) ℂ} (hτ : IsDensityMatrix τ)
    (Λ : POVM Bool κ) {ε : ℝ} (hε_half : ε ≤ 1 / 2)
    (hguess : 1 - ε ≤ bb84GuessProb τ false Λ) :
    condEntropy (measureCompBasis τ) ≤ binaryEntropy ε := by
  have hκ_ne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have ht : τ.trace = 0 := by simp [Matrix.trace]
    rw [hτ.trace_eq_one] at ht
    exact one_ne_zero ht
  obtain ⟨k₀⟩ := hκ_ne
  let blk (b : Bool) : Matrix κ κ ℂ := τ.submatrix (fun k => (b, k)) (fun k => (b, k))
  have hblk_psd (b : Bool) : (blk b).PosSemidef := hτ.posSemidef.submatrix _
  let pVal (b : Bool) : ℝ := (blk b).trace.re
  have hpVal_nn (b : Bool) : 0 ≤ pVal b := by
    dsimp only [pVal]
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => (Complex.nonneg_iff.mp (hblk_psd b).diag_nonneg).1
  have hpVal_eq (b : Bool) : ((pVal b : ℝ) : ℂ) = (blk b).trace := by
    dsimp only [pVal]
    have him : (blk b).trace.im = 0 := by
      rw [Matrix.trace, Complex.im_sum]
      exact Finset.sum_eq_zero fun k _ => (Complex.nonneg_iff.mp (hblk_psd b).diag_nonneg).2.symm
    exact Complex.ext rfl him.symm
  have hpVal_sum : ∑ b : Bool, pVal b = 1 := by
    have htr : ∑ b : Bool, (blk b).trace = τ.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, blk, submatrix_apply, Fintype.sum_prod_type]
    have hre := congrArg Complex.re htr
    rw [Complex.re_sum, hτ.trace_eq_one, Complex.one_re] at hre
    exact hre
  let p : PMF Bool := ⟨fun b => ENNReal.ofReal (pVal b), by
    rw [← ENNReal.ofReal_one, ← hpVal_sum, ENNReal.ofReal_sum_of_nonneg (fun b _ => hpVal_nn b)]
    exact hasSum_fintype _⟩
  have hp_toReal (b : Bool) : (p b).toReal = pVal b :=
    ENNReal.toReal_ofReal (hpVal_nn b)
  let σ (b : Bool) : Matrix κ κ ℂ :=
    if 0 < pVal b then (pVal b)⁻¹ • blk b else Matrix.single k₀ k₀ 1
  have hσ_dm (b : Bool) : IsDensityMatrix (σ b) := by
    dsimp only [σ]
    split_ifs with hpos
    · refine ⟨(hblk_psd b).smul (inv_nonneg.mpr hpos.le), ?_⟩
      rw [trace_smul, ← hpVal_eq b, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    · refine ⟨?_, ?_⟩
      · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
        · ext u v; by_cases hu : u = k₀ <;> by_cases hv : v = k₀ <;>
            simp [hu, hv, Ne.symm]
        · simp only [dotProduct, mulVec, Pi.star_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single k₀]
          · rw [Finset.sum_eq_single k₀]
            · simp [Complex.conj_mul', Complex.nonneg_iff]
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ k₀) h
          · intro i _ hi; simp [Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ k₀) h
      · simp [Matrix.trace]
  -- `reindex swap (measureCompBasis τ) = classicalQuantumState p σ`.
  have hcq_eq : reindex (Equiv.prodComm Bool κ) (Equiv.prodComm Bool κ) (measureCompBasis τ) =
      classicalQuantumState p σ := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    simp only [reindex_apply, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, measureCompBasis_apply, classicalQuantumState, blockDiagonal_apply,
      hp_toReal]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [ite_true, Matrix.smul_apply, Complex.real_smul, σ]
      split_ifs with hpos
      · simp only [Matrix.smul_apply, Complex.real_smul, blk, submatrix_apply]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
          one_mul]
      · have hp0 : pVal b₁ = 0 := le_antisymm (not_lt.mp hpos) (hpVal_nn b₁)
        have htr0 : (blk b₁).trace = 0 := by rw [← hpVal_eq b₁, hp0, Complex.ofReal_zero]
        have hblk0 : blk b₁ = 0 := posSemidef_eq_zero_of_trace_eq_zero (hblk_psd b₁) htr0
        have hent := congrFun (congrFun hblk0 k₁) k₂
        simp only [blk, submatrix_apply, Matrix.zero_apply] at hent
        rw [hent, hp0, Complex.ofReal_zero, zero_mul]
    · simp [hb]
  have hmarg_eq : partialTraceLeft (measureCompBasis τ) = ∑ b : Bool, (p b).toReal • σ b := by
    rw [← partialTraceRight_classicalQuantumState, ← hcq_eq]
    ext k₁ k₂
    simp [partialTraceLeft_apply, partialTraceRight_apply, reindex_apply]
  have hcond_eq : condEntropy (measureCompBasis τ) = entropy p - holevoInformation p σ := by
    rw [condEntropy_eq_sub]
    unfold holevoInformation
    rw [← vonNeumannEntropy_reindex (Equiv.prodComm Bool κ)
        (isDensityMatrix_measureCompBasis hτ).posSemidef.isHermitian,
      hcq_eq, vonNeumannEntropy_classicalQuantumState p hσ_dm, hmarg_eq]
    ring
  -- Apply Holevo's bound to `Λ`.
  let joint : PMF (Bool × Bool) := p.bind fun z => (Λ.measureDensity (σ z) (hσ_dm z)).map (z, ·)
  have hholevo := mutualInfo_measureDensity_le_holevoInformation p hσ_dm Λ
  let joint' : PMF (Bool × Bool) := joint.map Prod.swap
  have hfst : joint.map Prod.fst = p := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun z => (Λ.measureDensity (σ z) (hσ_dm z)).map (Function.const Bool z)) = p
    simp only [PMF.map_const, PMF.bind_pure]
  have hsnd' : joint'.map Prod.snd = p := by
    rw [show joint'.map Prod.snd = joint.map Prod.fst by
      simp [joint', PMF.map_comp, Function.comp_def]]
    exact hfst
  have hmi_swap : mutualInfo joint' = mutualInfo joint := by
    have hid : (fun ω : Bool × Bool => (ω.1, ω.2)) = id := rfl
    have h1 : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have hm := mutualInfo_map joint Prod.fst Prod.snd
      rwa [hid, PMF.map_id] at hm
    have h2 : mutualInfo joint' =
        entropy (joint'.map Prod.fst) + entropy (joint'.map Prod.snd) - entropy joint' := by
      have hm := mutualInfo_map joint' Prod.fst Prod.snd
      rwa [hid, PMF.map_id] at hm
    have hent : entropy joint' = entropy joint :=
      entropy_map_of_injective joint Prod.swap_injective
    have hf1 : joint'.map Prod.fst = joint.map Prod.snd := by
      simp [joint', PMF.map_comp, Function.comp_def]
    rw [h1, h2, hent, hf1, hsnd', hfst]
    ring
  have hmi_cond := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy joint'
  rw [hsnd', hmi_swap] at hmi_cond
  -- Apply Fano's inequality to `joint'` with predictor `id : Bool → Bool`.
  have hfano := conditionalEntropy_le_binEntropy_add_mul_logb joint' id
  have hcard_bool : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by
    rw [Fintype.card_bool]
    norm_num
  rw [hcard_bool, mul_zero, add_zero] at hfano
  -- Compute error probability `err = Pr[W ≠ Z] = 1 - bb84GuessProb τ false Λ`.
  let err : ℝ := (joint'.toOuterMeasure {z : Bool × Bool | z.1 ≠ z.2}).toReal
  have herr_nn : 0 ≤ err := ENNReal.toReal_nonneg
  have hjoint_apply (z w : Bool) : (joint (z, w)).toReal = pVal z * Λ.densityProb (σ z) w := by
    have h1 : joint (z, w) = p z * Λ.measureDensity (σ z) (hσ_dm z) w := by
      simp only [joint, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single z]
      · congr 1
        rw [tsum_eq_single w]
        · simp
        · intro w' hw'; simp [hw'.symm]
      · intro z' hz'
        convert mul_zero (p z')
        exact tsum_eq_zero_iff.mpr fun a => by simp [hz'.symm]
    rw [h1, ENNReal.toReal_mul, hp_toReal, POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (Λ.densityProb_nonneg (hσ_dm z).posSemidef w)]
  have hguess_eq : bb84GuessProb τ false Λ = ∑ b : Bool, (joint (b, b)).toReal := by
    unfold bb84GuessProb
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hjoint_apply b b]
    have htr_lhs : ((bb84Proj false b ⊗ₖ Λ.effect b) * τ).trace.re =
        (Λ.effect b * blk b).trace.re := by
      congr 1
      rw [bb84Proj_false]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, compBasisProj_apply, blk, submatrix_apply]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun a' _ =>
          Finset.sum_eq_zero fun k₂ _ => ?_
        simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [htr_lhs]
    by_cases hpos : 0 < pVal b
    · unfold POVM.densityProb
      simp only [σ, hpos, ite_true, Matrix.mul_smul, trace_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    · have hp0 : pVal b = 0 := le_antisymm (not_lt.mp hpos) (hpVal_nn b)
      have htr0 : (blk b).trace = 0 := by rw [← hpVal_eq b, hp0, Complex.ofReal_zero]
      have hblk0 : blk b = 0 := posSemidef_eq_zero_of_trace_eq_zero (hblk_psd b) htr0
      rw [hblk0, hp0, Matrix.mul_zero, trace_zero, Complex.zero_re, zero_mul]
  have herr_eq : err = 1 - bb84GuessProb τ false Λ := by
    have houter : joint'.toOuterMeasure {z : Bool × Bool | z.1 ≠ z.2} =
        ∑ z ∈ Finset.univ.filter (fun z : Bool × Bool => z.1 ≠ z.2), joint' z := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_filter]
    have htot : ∑ z : Bool × Bool, (joint' z).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal joint'
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Bool × Bool)))
      (p := fun z : Bool × Bool => z.1 ≠ z.2)
      (f := fun z => (joint' z).toReal)
    have hdiag : ∑ z ∈ Finset.univ.filter (fun z : Bool × Bool => ¬z.1 ≠ z.2), (joint' z).toReal =
        ∑ b : Bool, (joint (b, b)).toReal := by
      have hfilt : Finset.univ.filter (fun z : Bool × Bool => ¬z.1 ≠ z.2) =
          {(false, false), (true, true)} := by decide
      rw [hfilt, Finset.sum_pair (by decide), Fintype.sum_bool, add_comm]
      have hsw (b : Bool) : joint' (b, b) = joint (b, b) := by
        simp only [joint', PMF.map_apply]
        rw [tsum_eq_single (b, b)]
        · simp
        · intro ⟨u, v⟩ hne
          have : (b, b) ≠ (v, u) := fun h => hne (by
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            exact Prod.ext h2.symm h1.symm)
          simp [this]
      rw [hsw false, hsw true]
    have herr_sum : err = ∑ z ∈ Finset.univ.filter (fun z : Bool × Bool => z.1 ≠ z.2),
        (joint' z).toReal := by
      dsimp only [err]
      rw [houter, ENNReal.toReal_sum (fun z _ => joint'.apply_ne_top z)]
    rw [hguess_eq]
    linarith
  have herr_le : err ≤ ε := by linarith
  have hbin_le : binaryEntropy err ≤ binaryEntropy ε :=
    binaryEntropy_mono herr_nn hε_half herr_le
  change conditionalEntropy joint' ≤ binaryEntropy err at hfano
  linarith

/-- Core Holevo + Fano inequality in the Hadamard basis via unitary conjugation by `H ⊗ I`. -/
private theorem condEntropy_measureHadBasis_le_binaryEntropy
    {τ : Matrix (Bool × κ) (Bool × κ) ℂ} (hτ : IsDensityMatrix τ)
    (Λ : POVM Bool κ) {ε : ℝ} (hε_half : ε ≤ 1 / 2)
    (hguess : 1 - ε ≤ bb84GuessProb τ true Λ) :
    condEntropy (measureHadBasis τ) ≤ binaryEntropy ε := by
  let H := Cslib.Quantum.Gate.hadamardMatrix
  have hH_star : Hᴴ = H := by
    simpa only [star_eq_conjTranspose] using Cslib.Quantum.Gate.star_hadamardMatrix
  have hH_sq : H * H = 1 := by
    have h1 : Hᴴ * H = 1 :=
      (mem_unitaryGroup_iff').mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    rwa [hH_star] at h1
  let U : Matrix (Bool × κ) (Bool × κ) ℂ := H ⊗ₖ (1 : Matrix κ κ ℂ)
  have hU_h : Uᴴ = U := by
    simp only [U, conjTranspose_kronecker, conjTranspose_one, hH_star]
  have hU_sq : U * U = 1 := by
    simp only [U, ← mul_kronecker_mul, hH_sq, Matrix.one_mul, one_kronecker_one]
  have hU_isom : Uᴴ * U = 1 := by rwa [hU_h]
  let τ' := U * τ * Uᴴ
  have hτ' : IsDensityMatrix τ' := ⟨hτ.posSemidef.mul_mul_conjTranspose_same U, by
    rw [trace_mul_cycle, hU_isom, Matrix.one_mul, hτ.trace_eq_one]⟩
  have hmeas_eq : measureHadBasis τ = U * measureCompBasis τ' * Uᴴ := by
    rw [measureHadBasis_eq_sum, measureCompBasis_eq_sum]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hleft : U * (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * U =
        hadBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ) := by
      simp only [U, ← mul_kronecker_mul, Matrix.one_mul, hadBasisProj_eq]
      congr 1
      change H * compBasisProj b * H = H * compBasisProj b * Hᴴ
      rw [hH_star]
    calc
      (hadBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * τ * (hadBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ
          = (U * (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * U) * τ *
              (U * (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * U)ᴴ := by rw [hleft]
      _ = U * ((compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * τ' *
            (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) * Uᴴ := by
            simp only [τ', hU_h, conjTranspose_mul, Matrix.mul_assoc]
  have hcond_eq : condEntropy (measureHadBasis τ) = condEntropy (measureCompBasis τ') := by
    rw [condEntropy_eq_sub, condEntropy_eq_sub]
    rw [hmeas_eq, vonNeumannEntropy_conj_isometry hU_isom
        (isDensityMatrix_measureCompBasis hτ').posSemidef.isHermitian,
      ← hmeas_eq, partialTraceLeft_measureHadBasis, partialTraceLeft_measureCompBasis]
    have hmarg : partialTraceLeft τ' = partialTraceLeft τ := by
      have hsum : ∑ _u : Unit, Hᴴ * H = 1 := by simp [hH_star, hH_sq]
      simpa only [τ', U, Finset.univ_unique, Finset.sum_singleton] using
        partialTraceLeft_kraus Finset.univ (fun _ : Unit => H) hsum τ
    rw [hmarg]
  have hguess_eq : bb84GuessProb τ' false Λ = bb84GuessProb τ true Λ := by
    unfold bb84GuessProb
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [bb84Proj, ite_true, τ']
    calc
      ((compBasisProj b ⊗ₖ Λ.effect b) * (U * τ * Uᴴ)).trace
          = (Uᴴ * (compBasisProj b ⊗ₖ Λ.effect b) * U * τ).trace := by
            rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc]
            simp only [Matrix.mul_assoc]
      _ = ((hadBasisProj b ⊗ₖ Λ.effect b) * τ).trace := by
            simp only [U, hU_h, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              hadBasisProj_eq]
            congr 3
            change H * compBasisProj b * H = H * compBasisProj b * Hᴴ
            rw [hH_star]
  rw [hcond_eq]
  exact condEntropy_measureCompBasis_le_binaryEntropy hτ' Λ hε_half (by rwa [hguess_eq])

/-- **Lemma (`lemma:condentropybounds`, Section 3.1, L744-758, computational basis)**:
for any `ρ ∈ S^ε_0` with `ε ≤ 1/2`, letting `ρ^0 = M_Z(ρ)`, we have
`H(Z | M)_{ρ^0} ≤ h(ε)` and `H(Z | M')_{ρ^0} ≤ h(ε)`. -/
theorem fbb84_condEntropy_bounds_zero {ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    {ε : ℝ} (hε_half : ε ≤ 1 / 2) (hmem : ρ ∈ fbb84Set0 ε) :
    condEntropy (traceOutThird (measureCompBasis ρ)) ≤ binaryEntropy ε ∧
    condEntropy (traceOutSecond (measureCompBasis ρ)) ≤ binaryEntropy ε := by
  obtain ⟨hρ, ⟨ΛM, hΛM⟩, ⟨ΛM', hΛM'⟩⟩ := hmem
  refine ⟨?_, ?_⟩
  · rw [traceOutThird_measureCompBasis]
    exact condEntropy_measureCompBasis_le_binaryEntropy (isDensityMatrix_traceOutThird hρ)
      ΛM hε_half hΛM
  · have hcomm : traceOutSecond (measureCompBasis ρ) = measureCompBasis (traceOutSecond ρ) := by
      ext ⟨b₁, m'₁⟩ ⟨b₂, m'₂⟩
      simp only [traceOutSecond_apply, measureCompBasis_apply]
      by_cases hb : b₁ = b₂ <;> simp [hb]
    rw [hcomm]
    exact condEntropy_measureCompBasis_le_binaryEntropy (isDensityMatrix_traceOutSecond hρ)
      ΛM' hε_half hΛM'

/-- **Lemma (`lemma:condentropybounds`, Section 3.1, L744-758, Hadamard basis)**:
for any `ρ ∈ S^ε_1` with `ε ≤ 1/2`, letting `σ^1 = M_X(ρ)`, we have
`H(Z | M)_{σ^1} ≤ h(ε)` and `H(Z | M')_{σ^1} ≤ h(ε)`. -/
theorem fbb84_condEntropy_bounds_one {ρ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    {ε : ℝ} (hε_half : ε ≤ 1 / 2) (hmem : ρ ∈ fbb84Set1 ε) :
    condEntropy (traceOutThird (measureHadBasis ρ)) ≤ binaryEntropy ε ∧
    condEntropy (traceOutSecond (measureHadBasis ρ)) ≤ binaryEntropy ε := by
  obtain ⟨hρ, ⟨ΛM, hΛM⟩, ⟨ΛM', hΛM'⟩⟩ := hmem
  refine ⟨?_, ?_⟩
  · have hcomm : traceOutThird (measureHadBasis ρ) = measureHadBasis (traceOutThird ρ) := by
      ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
      simp only [traceOutThird_apply, measureHadBasis_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hcomm]
    exact condEntropy_measureHadBasis_le_binaryEntropy (isDensityMatrix_traceOutThird hρ)
      ΛM hε_half hΛM
  · rw [traceOutSecond_measureHadBasis]
    exact condEntropy_measureHadBasis_le_binaryEntropy (isDensityMatrix_traceOutSecond hρ)
      ΛM' hε_half hΛM'

/-- **Counterexample to Lemma `lemma:condentropybounds` for `ε ∈ (1/2, 1]`**:
Definition `def:01setBB84` allows `ε ∈ [0, 1]`, but `h(ε)` decreases on `[1/2, 1]`. For every
`ε ∈ (1/2, 1]` and nonempty `M, M'`, the pure product state `|+⟩_R ⊗ |m₀⟩_M ⊗ |m'₀⟩_{M'}` belongs
to `S^ε_0` yet has `H(Z | M) = 1 > h(ε)`. -/
theorem fbb84_condEntropy_bounds_counterexample [Nonempty M] [Nonempty M']
    {ε : ℝ} (hε_gt : 1 / 2 < ε) (hε1 : ε ≤ 1) :
    ∃ ψ : EuclideanSpace ℂ (Bool × (M × M')),
      ‖ψ‖ = 1 ∧
      pureState ψ ∈ fbb84Set0 ε ∧
      binaryEntropy ε < condEntropy (traceOutThird (measureCompBasis (pureState ψ))) := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨m'₀⟩ := ‹Nonempty M'›
  let ψ : EuclideanSpace ℂ (Bool × (M × M')) :=
    WithLp.toLp 2 fun p => if p.2 = (m₀, m'₀) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      simp only [EuclideanSpace.norm_sq_eq, ψ, Fintype.sum_prod_type]
      have hinner (b : Bool) : ∑ m : M, ∑ m' : M',
          ‖if (m, m') = (m₀, m'₀) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1 / 2 := by
        rw [Finset.sum_eq_single m₀]
        · rw [Finset.sum_eq_single m'₀]
          · simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          · intro m' _ hm'; simp [hm']
          · intro h; exact absurd (Finset.mem_univ m'₀) h
        · intro m _ hm
          refine Finset.sum_eq_zero fun m' _ => ?_
          simp [hm]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      rw [Fintype.sum_bool, hinner true]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num)]
  have htr3 : traceOutThird (measureCompBasis (pureState ψ)) =
      ((2⁻¹ : ℝ) : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ Matrix.single m₀ m₀ 1) := by
    ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
    simp only [traceOutThird_apply, measureCompBasis_apply, pureState_apply, ψ,
      Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [ite_true, one_mul]
      by_cases h1 : m₁ = m₀ <;> by_cases h2 : m₂ = m₀
      · subst h1; subst h2
        rw [Finset.sum_eq_single m'₀]
        · simp only [ite_true, and_self, mul_one]; exact hs2
        · intro m' _ hm'; simp [hm']
        · intro h; exact absurd (Finset.mem_univ m'₀) h
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · simp [hb]
  have htr2 : traceOutSecond (measureCompBasis (pureState ψ)) =
      ((2⁻¹ : ℝ) : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ Matrix.single m'₀ m'₀ 1) := by
    ext ⟨b₁, m'₁⟩ ⟨b₂, m'₂⟩
    simp only [traceOutSecond_apply, measureCompBasis_apply, pureState_apply, ψ,
      Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [ite_true, one_mul]
      by_cases h1 : m'₁ = m'₀ <;> by_cases h2 : m'₂ = m'₀
      · subst h1; subst h2
        rw [Finset.sum_eq_single m₀]
        · simp only [ite_true, and_self, mul_one]; exact hs2
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · simp [hb]
  have hmem : pureState ψ ∈ fbb84Set0 ε := by
    refine ⟨isDensityMatrix_pureState hψ_norm, ⟨POVM.const false, ?_⟩, ⟨POVM.const false, ?_⟩⟩
    · have hp : bb84GuessProb (traceOutThird (pureState ψ)) false (POVM.const false) = 1 / 2 := by
        have hcomp_eq : bb84GuessProb (traceOutThird (pureState ψ)) false (POVM.const false) =
            bb84GuessProb (traceOutThird (measureCompBasis (pureState ψ))) false
              (POVM.const false) := by
          unfold bb84GuessProb
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          rw [bb84Proj_false]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, compBasisProj_apply, traceOutThird_apply, measureCompBasis_apply]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun m₁ _ =>
            Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          by_cases h1 : r₁ = b <;> by_cases h2 : r₂ = b <;> simp [h1, h2, Ne.symm]
        rw [hcomp_eq, htr3, bb84GuessProb, Fintype.sum_bool]
        simp only [POVM.const, Bool.true_eq_false, ite_false, ite_true, kronecker_zero,
          Matrix.zero_mul, trace_zero, Complex.zero_re, zero_add]
        have htr : ((bb84Proj false false ⊗ₖ (1 : Matrix M M ℂ)) *
            (((2⁻¹ : ℝ) : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ Matrix.single m₀ m₀ 1))).trace =
            ((2⁻¹ : ℝ) : ℂ) := by
          rw [Matrix.mul_smul, trace_smul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            trace_kronecker]
          simp [bb84Proj_false, compBasisProj_apply, Matrix.trace]
        rw [htr, Complex.ofReal_re]; norm_num
      linarith
    · have hp : bb84GuessProb (traceOutSecond (pureState ψ)) false (POVM.const false) = 1 / 2 := by
        have hcomp_eq : bb84GuessProb (traceOutSecond (pureState ψ)) false (POVM.const false) =
            bb84GuessProb (traceOutSecond (measureCompBasis (pureState ψ))) false
              (POVM.const false) := by
          unfold bb84GuessProb
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          rw [bb84Proj_false]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, compBasisProj_apply, traceOutSecond_apply, measureCompBasis_apply]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun m₁ _ =>
            Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          by_cases h1 : r₁ = b <;> by_cases h2 : r₂ = b <;> simp [h1, h2, Ne.symm]
        rw [hcomp_eq, htr2, bb84GuessProb, Fintype.sum_bool]
        simp only [POVM.const, Bool.true_eq_false, ite_false, ite_true, kronecker_zero,
          Matrix.zero_mul, trace_zero, Complex.zero_re, zero_add]
        have htr : ((bb84Proj false false ⊗ₖ (1 : Matrix M' M' ℂ)) *
            (((2⁻¹ : ℝ) : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ Matrix.single m'₀ m'₀ 1))).trace =
            ((2⁻¹ : ℝ) : ℂ) := by
          rw [Matrix.mul_smul, trace_smul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            trace_kronecker]
          simp [bb84Proj, compBasisProj_apply, Matrix.trace]
        rw [htr, Complex.ofReal_re]; norm_num
      linarith
  have hcond_eq1 : condEntropy (traceOutThird (measureCompBasis (pureState ψ))) = 1 := by
    rw [htr3, condEntropy_eq_sub]
    have hdiag1 : ((2⁻¹ : ℝ) : ℂ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ Matrix.single m₀ m₀ 1) =
        diagonal fun p : Bool × M => ((if p.2 = m₀ then (2⁻¹ : ℝ) else 0 : ℝ) : ℂ) := by
      ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
      by_cases hb : b₁ = b₂ <;> by_cases h1 : m₁ = m₀ <;> by_cases h2 : m₂ = m₀ <;>
        simp [hb, h1, h2, Ne.symm, diagonal_apply]
    have hmarg : partialTraceLeft (((2⁻¹ : ℝ) : ℂ) •
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ Matrix.single m₀ m₀ 1)) =
        diagonal fun m : M => ((if m = m₀ then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      ext m₁ m₂
      simp only [partialTraceLeft_apply, Fintype.sum_bool, Matrix.smul_apply, kroneckerMap_apply,
        Matrix.one_apply, ite_true, one_mul, Matrix.single_apply, smul_eq_mul, diagonal_apply]
      by_cases h1 : m₁ = m₀ <;> by_cases h2 : m₂ = m₀ <;> simp [h1, h2, Ne.symm]; norm_num
    rw [hmarg, hdiag1, vonNeumannEntropy_diagonal, vonNeumannEntropy_diagonal]
    have hs1 : ∑ p : Bool × M, Real.negMulLog (if p.2 = m₀ then (2⁻¹ : ℝ) else 0) =
        Real.log 2 := by
      rw [Fintype.sum_prod_type]
      have hinner (b : Bool) : ∑ m : M, Real.negMulLog (if m = m₀ then (2⁻¹ : ℝ) else 0) =
          Real.negMulLog (2⁻¹ : ℝ) := by
        rw [Finset.sum_eq_single m₀]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      rw [Fintype.sum_bool, hinner true, Real.negMulLog, Real.log_inv]
      ring
    have hs2 : ∑ m : M, Real.negMulLog (if m = m₀ then (1 : ℝ) else 0) = 0 := by
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ m₀) h
    rw [hs1, hs2, zero_div, sub_zero, div_self (Real.log_pos (by norm_num)).ne']
  refine ⟨ψ, hψ_norm, hmem, ?_⟩
  rw [hcond_eq1, ← binaryEntropy_half, ← binaryEntropy_one_sub ε]
  exact binaryEntropy_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)

/-! ### Exact numerical bound `h(0.11) < 1 / 2` and disjointness (`lemma:fBB84emptyintersection`) -/

/-- Exact arithmetic proof that `h(0.11) < 1 / 2` (Section 3.1, L810), via
`100^100 < 2^50 * 11^11 * 89^89`. -/
theorem binaryEntropy_011_lt_half : binaryEntropy (11 / 100) < 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hint : ((100 : ℝ) ^ 100) < (2 : ℝ) ^ 50 * (11 : ℝ) ^ 11 * (89 : ℝ) ^ 89 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hint
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [binaryEntropy_eq_div_log_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  have h1 : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    div_lt_iff₀ hlog2]
  push_cast at hlog
  linarith

/-- **Quantitative trace-distance separation for `f`-BB84** (Section 3.1, proof of
`lemma:fBB84emptyintersection`, L784-816):
for any density matrices `ρ₀ ∈ S^ε_0` and `ρ₁ ∈ S^ε_1` with `ε ∈ [0, 1/2]`, letting
`Δ = D(ρ₀, ρ₁)`, we have
`1 - 2 h(ε) ≤ 2 Δ + (1 + Δ) h(Δ / (1 + Δ)) ≤ 4 Δ + (1 + Δ) h(Δ / (1 + Δ))`. -/
theorem fbb84_traceDistance_lower_bound {ρ₀ ρ₁ : Matrix (Bool × (M × M')) (Bool × (M × M')) ℂ}
    {ε : ℝ} (hε_half : ε ≤ 1 / 2)
    (h0 : ρ₀ ∈ fbb84Set0 ε) (h1 : ρ₁ ∈ fbb84Set1 ε) :
    let Δ := traceDistance ρ₀ ρ₁
    1 - 2 * binaryEntropy ε ≤ 2 * Δ + (1 + Δ) * binaryEntropy (Δ / (1 + Δ)) := by
  have hcit := complementary_information_tradeoff_mixed h0.1
  have hb0 := (fbb84_condEntropy_bounds_zero hε_half h0).1
  have hb1 := (fbb84_condEntropy_bounds_one hε_half h1).2
  have hσ0_dm : IsDensityMatrix (traceOutSecond (measureHadBasis ρ₀)) :=
    isDensityMatrix_traceOutSecond (isDensityMatrix_measureHadBasis h0.1)
  have hσ1_dm : IsDensityMatrix (traceOutSecond (measureHadBasis ρ₁)) :=
    isDensityMatrix_traceOutSecond (isDensityMatrix_measureHadBasis h1.1)
  have hdist : traceDistance (traceOutSecond (measureHadBasis ρ₀))
      (traceOutSecond (measureHadBasis ρ₁)) ≤ traceDistance ρ₀ ρ₁ := by
    calc
      traceDistance (traceOutSecond (measureHadBasis ρ₀))
          (traceOutSecond (measureHadBasis ρ₁))
          ≤ traceDistance (measureHadBasis ρ₀) (measureHadBasis ρ₁) :=
            traceDistance_traceOutSecond_le _ _
      _ ≤ traceDistance ρ₀ ρ₁ := by
            rw [← measureHadChannel_apply, ← measureHadChannel_apply]
            exact (measureHadChannel (M × M')).traceDistance_le ρ₀ ρ₁
  have hcont := condEntropy_continuity hσ0_dm hσ1_dm hdist
  have hlog2 : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
    rw [Fintype.card_bool]
    norm_num
  rw [hlog2, mul_one] at hcont
  have habs := (abs_sub_le_iff.mp hcont).1
  dsimp only
  linarith

/-- **Lemma (`lemma:fBB84emptyintersection`, Section 3.1, L780-816)**:
if `ε < 0.11`, then `S^ε_0 ∩ S^ε_1 = ∅`. -/
theorem fbb84_disjoint_sets {ε : ℝ} (hε : ε < 11 / 100) :
    (fbb84Set0 (M := M) (M' := M') ε) ∩ fbb84Set1 ε = ∅ := by
  ext ρ
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h0 h1
  by_cases hε0 : ε < 0
  · obtain ⟨hρ, ⟨ΛM, hΛM⟩, _⟩ := h0
    have hle := bb84GuessProb_le_one (isDensityMatrix_traceOutThird hρ) false ΛM
    linarith
  · push Not at hε0
    have hsep := fbb84_traceDistance_lower_bound (by linarith) h0 h1
    dsimp only at hsep
    rw [traceDistance_self] at hsep
    norm_num [binaryEntropy_zero] at hsep
    have hlt : binaryEntropy ε < 1 / 2 :=
      (binaryEntropy_strictMonoOn ⟨hε0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hε).trans
        binaryEntropy_011_lt_half
    linarith

end Papers.arxiv_2402_18648
