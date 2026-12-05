module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Katz, Ben Sela, "A Quantum
   "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles",
   arXiv:2401.14319, https://arxiv.org/abs/2401.14319. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14319.Defs
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quantum Computation Preliminaries (`arXiv:2401.14319`, Section 2.1)

This module proves the three quantum computation lemmas of Section 2.1 of Katz and Sela
(`arXiv:2401.14319`, `main.tex:162–232`) unconditionally under standard Lean axioms, building on
`CslibFrontier.Foundations.Quantum`:

## Main results

* `Papers.arxiv_2401_14319.traceDistance_pureState_le` (`lemma:measure`, `main.tex:176–179`):
  for unit states `|φ⟩, |ψ⟩`,
  `traceDistance (pureState φ) (pureState ψ) ≤ ‖φ - ψ‖ * √(1 - ‖φ - ψ‖² / 4) ≤ ‖φ - ψ‖`.
* `Papers.arxiv_2401_14319.swapping_lemma` (repaired `lemma:swapping`, `main.tex:205–211`):
  `‖|φ_f⟩ - |φ_g⟩‖ ≤ 2 * √(Q * ∑_{x : f x ≠ g x} q_x^f)`.
* `Papers.arxiv_2401_14319.swapping_lemma_literal_counterexample`: compiling 1-query witness
  disproving the literal factor-1 bound in `main.tex:209`.
* `Papers.arxiv_2401_14319.reprogramming_lemma` (`lemma:repro1`, `main.tex:216–231`):
  full 3-phase reprogramming distinguishing bound `≤ 2 * Q * √ε`, plus the `QuantumOracleAlg`
  specialization `reprogramming_quantumOracleAlg`.
-/

public section

namespace Papers.arxiv_2401_14319

open Cslib Cslib.Quantum Cslib.Probability Finset
open scoped BigOperators ENNReal MatrixOrder Kronecker

/-! ### Lemma 1: Trace distance vs. Euclidean distance (`lemma:measure`, `main.tex:176–179`) -/

section TraceDistanceBound

/-- Pure-state root fidelity is at least `‖inner ℂ φ ψ‖` (in fact equal). -/
private theorem norm_inner_le_rootFidelity_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ ψ : EuclideanSpace ℂ ι) :
    ‖inner ℂ φ ψ‖ ≤ rootFidelity (pureState φ) (pureState ψ) := by
  let lift (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι × Unit) :=
    WithLp.toLp 2 fun p ↦ u.ofLp p.1
  have hptr (u : EuclideanSpace ℂ ι) : partialTraceRight (pureState (lift u)) = pureState u := by
    ext i j
    simp [partialTraceRight_apply, pureState_apply, lift]
  let z : ℂ := inner ℂ φ ψ
  let c : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    by_cases hz : z = 0
    · simp [c, hz]
    · simp only [c, hz, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)
  have hc_mul : (starRingEnd ℂ c * z).re = ‖z‖ := by
    by_cases hz : z = 0
    · simp [c, hz]
    · have hnorm_pos : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hprod : starRingEnd ℂ c * z = (‖z‖ : ℂ) := by
        simp only [c, hz, ↓reduceIte, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
        exact mul_div_cancel_left₀ (‖z‖ : ℂ) hnorm_pos
      rw [hprod, Complex.ofReal_re]
  let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ c
  have hU : U ∈ Matrix.unitaryGroup Unit ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    simp only [Subsingleton.elim a b, ↓reduceIte, U, Matrix.of_apply]
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hc_norm]
    norm_num
  have hbound := inner_localUnitary_re_le_rootFidelity (lift φ) (lift ψ) U hU
  rw [hptr φ, hptr ψ] at hbound
  have hinner :
      inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U).mulVec (lift φ).ofLp)) (lift ψ) =
        starRingEnd ℂ c * z := by
    have hmul : ∀ i : ι,
        (((1 : Matrix ι ι ℂ) ⊗ₖ U).mulVec (lift φ).ofLp) (i, ()) = c * φ.ofLp i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fintype.sum_unique, U, Matrix.of_apply, lift]
      simp [mul_comm]
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_unique, hmul, lift, z]
    simp only [RCLike.inner_apply', map_mul, mul_assoc, ← Finset.mul_sum]
  rw [hinner, hc_mul] at hbound
  exact hbound

/-- **Lemma 1** (`lemma:measure`, `main.tex:176–179`): if unit quantum states `|φ⟩` and `|ψ⟩`
have Euclidean distance `ε = ‖φ - ψ‖`, then the trace distance between `|φ⟩⟨φ|` and `|ψ⟩⟨ψ|` is
at most `ε * √(1 - ε² / 4) ≤ ε`. -/
theorem traceDistance_pureState_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    traceDistance (pureState φ) (pureState ψ) ≤
        ‖φ - ψ‖ * Real.sqrt (1 - ‖φ - ψ‖ ^ 2 / 4) ∧
      ‖φ - ψ‖ * Real.sqrt (1 - ‖φ - ψ‖ ^ 2 / 4) ≤ ‖φ - ψ‖ := by
  set ε : ℝ := ‖φ - ψ‖
  have hε_nonneg : 0 ≤ ε := norm_nonneg _
  have hε_le_two : ε ≤ 2 := by
    calc
      ε = ‖φ - ψ‖ := rfl
      _ ≤ ‖φ‖ + ‖ψ‖ := norm_sub_le φ ψ
      _ = 2 := by rw [hφ, hψ]; norm_num
  have h1_sub_nonneg : 0 ≤ 1 - ε ^ 2 / 4 := by nlinarith
  have hnorm_sq : ε ^ 2 = 2 - 2 * RCLike.re (inner ℂ φ ψ) := by
    rw [show ε = ‖φ - ψ‖ from rfl, @norm_sub_sq ℂ, hφ, hψ]
    ring
  have hre : RCLike.re (inner ℂ φ ψ) = 1 - ε ^ 2 / 2 := by linarith
  have hre_sq : (1 - ε ^ 2 / 2) ^ 2 ≤ ‖inner ℂ φ ψ‖ ^ 2 := by
    rw [← hre, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_re_le_norm (inner ℂ φ ψ)) 2
  have hfid_ge : ‖inner ℂ φ ψ‖ ≤ rootFidelity (pureState φ) (pureState ψ) :=
    norm_inner_le_rootFidelity_pureState φ ψ
  have hfid_sq : (1 - ε ^ 2 / 2) ^ 2 ≤ rootFidelity (pureState φ) (pureState ψ) ^ 2 :=
    hre_sq.trans (pow_le_pow_left₀ (norm_nonneg _) hfid_ge 2)
  have htd := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_pureState hφ) (isDensityMatrix_pureState hψ)
  constructor
  · calc
      traceDistance (pureState φ) (pureState ψ)
          ≤ Real.sqrt (1 - rootFidelity (pureState φ) (pureState ψ) ^ 2) := htd
      _ ≤ Real.sqrt (1 - (1 - ε ^ 2 / 2) ^ 2) := by
          exact Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (ε ^ 2 * (1 - ε ^ 2 / 4)) := by congr 1; ring
      _ = ε * Real.sqrt (1 - ε ^ 2 / 4) := by
          rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_nonneg]
  · have hsqrt_le : Real.sqrt (1 - ε ^ 2 / 4) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith
    calc
      ε * Real.sqrt (1 - ε ^ 2 / 4) ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le hε_nonneg
      _ = ε := mul_one ε

end TraceDistanceBound

/-! ### Lemma 2: Swapping lemma (`lemma:swapping`, `main.tex:205–211`) -/

section SwappingLemma

/-- One-query Euclidean distance bound between two value oracles `f` and `g` on a state `ψ`. -/
theorem norm_valueOracle_sub_valueOracle_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (f g : ι → α) (ψ : ValueState ι V W) :
    ‖valueOracle step f ψ - valueOracle step g ψ‖ ≤
      2 * Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z ψ‖ ^ 2) := by
  let u := valueOracle step f ψ
  let w := valueOracle step g ψ
  have hsq : ‖u - w‖ ^ 2 ≤ 4 * ∑ z with f z ≠ g z, ‖querySlice z ψ‖ ^ 2 := by
    rw [← sum_sq_norm_querySlice (u - w)]
    have hsplit : ∑ z : ι, ‖querySlice z (u - w)‖ ^ 2 =
        ∑ z with f z ≠ g z, ‖querySlice z (u - w)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ ?_
      have hfg : f z = g z := by simpa using hz
      rw [sq_eq_zero_iff, norm_eq_zero]
      ext ⟨v, w'⟩
      simp [u, w, querySlice_apply, valueOracle_apply, hfg]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hslice : querySlice z (u - w) = querySlice z u - querySlice z w := rfl
    have hle : ‖querySlice z (u - w)‖ ≤ 2 * ‖querySlice z ψ‖ := by
      rw [hslice]
      calc
        ‖querySlice z u - querySlice z w‖ ≤ ‖querySlice z u‖ + ‖querySlice z w‖ :=
          norm_sub_le _ _
        _ = ‖querySlice z ψ‖ + ‖querySlice z ψ‖ := by
          simp [u, w]
        _ = 2 * ‖querySlice z ψ‖ := by ring
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [show (2 * ‖querySlice z ψ‖) ^ 2 = 4 * ‖querySlice z ψ‖ ^ 2 by ring]
  have hnonneg : 0 ≤ ∑ z with f z ≠ g z, ‖querySlice z ψ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_sq : (2 * Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z ψ‖ ^ 2)) ^ 2 =
      4 * ∑ z with f z ≠ g z, ‖querySlice z ψ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    norm_num
  have hpos : 0 ≤ 2 * Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z ψ‖ ^ 2) := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp (hsq.trans_eq hrhs_sq.symm)

/-- General value-query BBBV / swapping lemma (`main.tex:205–211`, repaired with the sharp
factor `2`). -/
theorem norm_runValue_sub_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (f g : ι → α) (Q : ℕ) :
    ‖runValue step U ψ₀ f Q - runValue step U ψ₀ g Q‖ ≤
      2 * Real.sqrt ((Q : ℝ) *
        ∑ z with f z ≠ g z, ∑ t ∈ Finset.range Q, ‖querySlice z (runValue step U ψ₀ f t)‖ ^ 2) := by
  have htel (t : ℕ) :
      ‖runValue step U ψ₀ f t - runValue step U ψ₀ g t‖ ≤
        2 * ∑ s ∈ Finset.range t,
          Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2) := by
    induction t with
    | zero => simp [runValue]
    | succ t ih =>
      rw [runValue, runValue, ← map_sub, LinearIsometry.norm_map, Finset.sum_range_succ, mul_add]
      let uf := runValue step U ψ₀ f t
      let ug := runValue step U ψ₀ g t
      calc
        ‖valueOracle step f uf - valueOracle step g ug‖
            ≤ ‖valueOracle step f uf - valueOracle step g uf‖ +
                ‖valueOracle step g uf - valueOracle step g ug‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖valueOracle step f uf - valueOracle step g uf‖ + ‖uf - ug‖ := by
              rw [← map_sub, LinearIsometryEquiv.norm_map]
        _ ≤ 2 * Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z uf‖ ^ 2) +
              2 * ∑ s ∈ Finset.range t,
                Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2) :=
              add_le_add (norm_valueOracle_sub_valueOracle_le step f g uf) ih
        _ = 2 * ∑ s ∈ Finset.range t,
              Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2) +
              2 * Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z uf‖ ^ 2) := add_comm _ _
  have hcs :
      (∑ s ∈ Finset.range Q,
          Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2)) ≤
        Real.sqrt ((Q : ℝ) *
          ∑ s ∈ Finset.range Q,
            ∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2) := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range Q)
      (f := fun s ↦ Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2))
    simp only [Finset.card_range] at hsq
    have hsq' :
        (∑ s ∈ Finset.range Q,
            Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2)) ^ 2 ≤
          (Q : ℝ) * ∑ s ∈ Finset.range Q,
            ∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2 := by
      refine hsq.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact Real.le_sqrt_of_sq_le hsq'
  have hsum_comm :
      ∑ s ∈ Finset.range Q, ∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2 =
        ∑ z with f z ≠ g z, ∑ s ∈ Finset.range Q, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2 :=
    Finset.sum_comm
  calc
    ‖runValue step U ψ₀ f Q - runValue step U ψ₀ g Q‖
        ≤ 2 * ∑ s ∈ Finset.range Q,
            Real.sqrt (∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2) := htel Q
    _ ≤ 2 * Real.sqrt ((Q : ℝ) *
          ∑ s ∈ Finset.range Q,
            ∑ z with f z ≠ g z, ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 2 * Real.sqrt ((Q : ℝ) *
          ∑ z with f z ≠ g z, ∑ s ∈ Finset.range Q,
            ‖querySlice z (runValue step U ψ₀ f s)‖ ^ 2) := by rw [hsum_comm]

/-- **Lemma 2 (Swapping lemma, repaired)** (`lemma:swapping`, `main.tex:205–211`): for any
`Q`-query quantum oracle algorithm `A` and any two oracles `f, g : {0,1}^n → {0,1}^m`,
`‖|φ_f⟩ - |φ_g⟩‖ ≤ 2 * √(Q * ∑_{z : f z ≠ g z} q_z^f)`.

The factor `2` is mathematically required (see `swapping_lemma_literal_counterexample`). -/
theorem swapping_lemma {n m : ℕ} {In Out W : Type*} [Fintype W]
    (A : QuantumOracleAlg n m In Out W) (f g : Oracle n m) (x : In) :
    ‖A.finalState f x - A.finalState g x‖ ≤
      2 * Real.sqrt ((A.queries : ℝ) * ∑ z with f z ≠ g z, A.queryMag f x z) := by
  simp only [QuantumOracleAlg.finalState_eq_runValue, QuantumOracleAlg.queryMag_eq_sum]
  exact norm_runValue_sub_le addStep (A.unitary x) (A.initState x) f g A.queries

/-- **Counterexample to the literal factor-1 Swapping Lemma (`main.tex:209`)**: there exists a
1-query quantum oracle algorithm `A` and oracles `f, g : {0,1}^1 → {0,1}^1` such that
`‖|φ_f⟩ - |φ_g⟩‖ = √2 > 1 = √(Q * ∑_{z : f z ≠ g z} q_z^f)`. -/
theorem swapping_lemma_literal_counterexample :
    ∃ (A : QuantumOracleAlg 1 1 Unit Unit Unit) (f g : Oracle 1 1),
      Real.sqrt ((A.queries : ℝ) * ∑ z with f z ≠ g z, A.queryMag f () z) <
        ‖A.finalState f () - A.finalState g ()‖ := by
  let x₀ : BitString 1 := 0
  let y₀ : BitString 1 := 0
  let y₁ : BitString 1 := fun _ ↦ true
  let A : QuantumOracleAlg 1 1 Unit Unit Unit :=
    { queries := 1
      initState := fun _ ↦ ket (x₀, y₀, ())
      norm_initState := fun _ ↦ norm_ket _
      unitary := fun _ _ ↦ LinearIsometry.id
      readout := fun _ ↦ () }
  let f : Oracle 1 1 := fun _ ↦ y₀
  let g : Oracle 1 1 := fun _ ↦ y₁
  refine ⟨A, f, g, ?_⟩
  have hfg : ∀ z : BitString 1, f z ≠ g z := fun _ h ↦ by
    have h0 := congrFun h 0
    simp [f, g, y₀, y₁] at h0
  have hfilt : (Finset.univ.filter fun z : BitString 1 ↦ f z ≠ g z) = Finset.univ := by
    ext z
    simp [hfg z]
  have hsum : ∑ z with f z ≠ g z, A.queryMag f () z = 1 := by
    rw [hfilt, A.sum_queryMag]
    simp [A]
  have hfinal_f : A.finalState f () = ket (x₀, y₀, ()) := by
    ext ⟨a, b, w⟩
    rw [A.finalState_eq_runValue]
    simp only [A, runValue, LinearIsometry.id_apply, valueOracle_apply, addStep_apply, ket_apply, f,
      y₀, sub_zero]
  have hfinal_g : A.finalState g () = ket (x₀, y₁, ()) := by
    ext ⟨a, b, w⟩
    rw [A.finalState_eq_runValue]
    simp only [A, runValue, LinearIsometry.id_apply, valueOracle_apply, addStep_apply, ket_apply, g,
      y₀]
    by_cases ha : a = x₀ <;> by_cases hb : b = y₁ <;> simp [ha, hb, sub_eq_zero]
  have hdist_sq : ‖A.finalState f () - A.finalState g ()‖ ^ 2 = 2 := by
    rw [hfinal_f, hfinal_g, EuclideanSpace.norm_sq_eq]
    have hne : (x₀, y₀, ()) ≠ (x₀, y₁, ()) := by
      intro h
      have hy : y₀ = y₁ := congrArg (fun p ↦ p.2.1) h
      have h0 := congrFun hy 0
      simp [y₀, y₁] at h0
    have hterm (p : BitString 1 × BitString 1 × Unit) :
        ‖(ket (x₀, y₀, ()) - ket (x₀, y₁, ())).ofLp p‖ ^ 2 =
          (if p = (x₀, y₀, ()) then (1 : ℝ) else 0) +
            (if p = (x₀, y₁, ()) then (1 : ℝ) else 0) := by
      simp only [PiLp.sub_apply, ket_apply]
      by_cases h1 : p = (x₀, y₀, ())
      · subst h1
        simp [hne]
      · by_cases h2 : p = (x₀, y₁, ())
        · subst h2
          simp [Ne.symm hne]
        · simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hrhs : Real.sqrt ((A.queries : ℝ) * ∑ z with f z ≠ g z, A.queryMag f () z) = 1 := by
    rw [hsum]
    simp [A]
  rw [hrhs]
  have h1lt2 : (1 : ℝ) ^ 2 < ‖A.finalState f () - A.finalState g ()‖ ^ 2 := by
    rw [hdist_sq]; norm_num
  nlinarith [norm_nonneg (A.finalState f () - A.finalState g ())]

end SwappingLemma

/-! ### Lemma 3: Reprogramming lemma (`lemma:repro1`, `main.tex:216–231`) -/

section ReprogrammingLemma

/-- Weighted Jensen inequality for square root on finite probability mass functions:
`∑ r, (p r).toReal * √(X r) ≤ √(∑ r, (p r).toReal * X r)` when `X r ≥ 0`. -/
private theorem sum_pmf_mul_sqrt_le {ρ : Type*} [Fintype ρ] (p : PMF ρ) (X : ρ → ℝ)
    (hX : ∀ r, 0 ≤ X r) :
    ∑ r, (p r).toReal * Real.sqrt (X r) ≤ Real.sqrt (∑ r, (p r).toReal * X r) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ρ)
    (fun r ↦ Real.sqrt (p r).toReal)
    (fun r ↦ Real.sqrt (p r).toReal * Real.sqrt (X r))
  have hL :
      ∑ r : ρ, Real.sqrt (p r).toReal * (Real.sqrt (p r).toReal * Real.sqrt (X r)) =
        ∑ r : ρ, (p r).toReal * Real.sqrt (X r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hR1 : ∑ r : ρ, Real.sqrt (p r).toReal ^ 2 = 1 := by
    calc
      ∑ r : ρ, Real.sqrt (p r).toReal ^ 2 = ∑ r : ρ, (p r).toReal :=
        Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
      _ = 1 := Cslib.Probability.PMF.sum_toReal p
  have hR2 :
      ∑ r : ρ, (Real.sqrt (p r).toReal * Real.sqrt (X r)) ^ 2 =
        ∑ r : ρ, (p r).toReal * X r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hX r)]
  rw [hL, hR1, hR2, Real.sqrt_one, one_mul] at hcs
  exact hcs

/-- **Lemma 3 (Reprogramming lemma)** (`lemma:repro1`, `main.tex:216–231`):
Fix a base oracle `F₀ : {0,1}^n → {0,1}^m` and a randomized reprogramming algorithm sampling
randomness `r ← R_dist` and outputting partial function `R r` whose domain covers any single
point `x` with probability at most `ε`. If a distinguisher makes `Q` quantum queries to either
`F₀` (`b = 0`) or `F₁ = F₀^{(R r)}` (`b = 1`), then loses oracle access, receives `r`, and
performs arbitrary `r`-dependent quantum postprocessing `post r` and measurement `accept r`,
its distinguishing advantage is at most `2 * Q * √ε`. -/
theorem reprogramming_lemma {n m : ℕ} {W ρ κ : Type*}
    [Fintype W] [Fintype ρ] [Fintype κ]
    (F₀ : Oracle n m) (R_dist : PMF ρ) (R : ρ → PartialFunc n m) {ε : ℝ}
    (hε : ∀ x : BitString n,
      (∑ r : ρ, if x ∈ dom (R r) then (R_dist r).toReal else 0) ≤ ε)
    (Q : ℕ)
    (ψ₀ : ValueState (BitString n) (BitString m) W) (hψ₀ : ‖ψ₀‖ = 1)
    (U : ℕ → ValueState (BitString n) (BitString m) W →ₗᵢ[ℂ]
      ValueState (BitString n) (BitString m) W)
    (post : ρ → ValueState (BitString n) (BitString m) W →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (accept : ρ → Finset κ) :
    |(∑ r : ρ, (R_dist r).toReal *
        measureProb (post r (runValue addStep U ψ₀ (reprogram F₀ (R r)) Q)) (accept r)) -
      (∑ r : ρ, (R_dist r).toReal *
        measureProb (post r (runValue addStep U ψ₀ F₀ Q)) (accept r))| ≤
      2 * (Q : ℝ) * Real.sqrt ε := by
  let φ₀ := runValue addStep U ψ₀ F₀ Q
  let φ₁ (r : ρ) := runValue addStep U ψ₀ (reprogram F₀ (R r)) Q
  let q (z : BitString n) : ℝ :=
    ∑ t ∈ Finset.range Q, ‖querySlice z (runValue addStep U ψ₀ F₀ t)‖ ^ 2
  have hq_nonneg (z : BitString n) : 0 ≤ q z :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq_sum : ∑ z : BitString n, q z = Q := by
    simp only [q]
    rw [Finset.sum_comm]
    simp [sum_sq_norm_querySlice, norm_runValue, hψ₀]
  have hε_nonneg : 0 ≤ ε := by
    have h0 := hε (fun _ ↦ false)
    have hnn : 0 ≤ ∑ r : ρ, if (fun _ ↦ false) ∈ dom (R r) then (R_dist r).toReal else 0 :=
      Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    exact hnn.trans h0
  have hper_r (r : ρ) :
      |measureProb (post r (φ₁ r)) (accept r) - measureProb (post r φ₀) (accept r)| ≤
        2 * Real.sqrt ((Q : ℝ) * ∑ z ∈ dom (R r), q z) := by
    have hnorm1 : ‖post r (φ₁ r)‖ = 1 := by
      rw [LinearIsometry.norm_map, norm_runValue, hψ₀]
    have hnorm0 : ‖post r φ₀‖ = 1 := by
      rw [LinearIsometry.norm_map, norm_runValue, hψ₀]
    have hmeas := abs_measureProb_sub_le_norm_sub hnorm1 hnorm0 (accept r)
    rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev] at hmeas
    have hswap := norm_runValue_sub_le addStep U ψ₀ F₀ (reprogram F₀ (R r)) Q
    have hsub : (Finset.univ.filter fun z : BitString n ↦ F₀ z ≠ reprogram F₀ (R r) z) ⊆
        dom (R r) := by
      intro z hz
      exact mem_dom_of_reprogram_ne (Ne.symm (Finset.mem_filter.mp hz).2)
    have hsum_le :
        ∑ z with F₀ z ≠ reprogram F₀ (R r) z, q z ≤ ∑ z ∈ dom (R r), q z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hq_nonneg z
    calc
      |measureProb (post r (φ₁ r)) (accept r) - measureProb (post r φ₀) (accept r)|
          ≤ ‖φ₀ - φ₁ r‖ := hmeas
      _ ≤ 2 * Real.sqrt ((Q : ℝ) * ∑ z with F₀ z ≠ reprogram F₀ (R r) z, q z) := hswap
      _ ≤ 2 * Real.sqrt ((Q : ℝ) * ∑ z ∈ dom (R r), q z) := by
          gcongr
  have hexp_bound :
      ∑ r : ρ, (R_dist r).toReal * ((Q : ℝ) * ∑ z ∈ dom (R r), q z) ≤
        ((Q : ℝ) ^ 2) * ε := by
    have hswap_sum :
        ∑ r : ρ, (R_dist r).toReal * ((Q : ℝ) * ∑ z ∈ dom (R r), q z) =
          (Q : ℝ) * ∑ z : BitString n,
            q z * (∑ r : ρ, if z ∈ dom (R r) then (R_dist r).toReal else 0) := by
      have h1 :
          ∑ r : ρ, (R_dist r).toReal * ((Q : ℝ) * ∑ z ∈ dom (R r), q z) =
            (Q : ℝ) * ∑ r : ρ, ∑ z : BitString n,
              if z ∈ dom (R r) then (R_dist r).toReal * q z else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_assoc, mul_comm (R_dist r).toReal (Q : ℝ), mul_assoc, Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter (s := Finset.univ)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext z
        simp
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    rw [hswap_sum]
    calc
      (Q : ℝ) * ∑ z : BitString n,
          q z * (∑ r : ρ, if z ∈ dom (R r) then (R_dist r).toReal else 0)
          ≤ (Q : ℝ) * ∑ z : BitString n, q z * ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_) (Nat.cast_nonneg Q)
            exact mul_le_mul_of_nonneg_left (hε z) (hq_nonneg z)
      _ = (Q : ℝ) * ((∑ z : BitString n, q z) * ε) := by rw [← Finset.sum_mul]
      _ = ((Q : ℝ) ^ 2) * ε := by rw [hq_sum]; ring
  calc
    |(∑ r : ρ, (R_dist r).toReal * measureProb (post r (φ₁ r)) (accept r)) -
        (∑ r : ρ, (R_dist r).toReal * measureProb (post r φ₀) (accept r))|
        = |∑ r : ρ, (R_dist r).toReal *
            (measureProb (post r (φ₁ r)) (accept r) - measureProb (post r φ₀) (accept r))| := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ ∑ r : ρ, |(R_dist r).toReal *
          (measureProb (post r (φ₁ r)) (accept r) - measureProb (post r φ₀) (accept r))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : ρ, (R_dist r).toReal *
          |measureProb (post r (φ₁ r)) (accept r) - measureProb (post r φ₀) (accept r)| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ r : ρ, (R_dist r).toReal * (2 * Real.sqrt ((Q : ℝ) * ∑ z ∈ dom (R r), q z)) := by
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hper_r r) ENNReal.toReal_nonneg
    _ = 2 * ∑ r : ρ, (R_dist r).toReal * Real.sqrt ((Q : ℝ) * ∑ z ∈ dom (R r), q z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ 2 * Real.sqrt (∑ r : ρ, (R_dist r).toReal * ((Q : ℝ) * ∑ z ∈ dom (R r), q z)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact sum_pmf_mul_sqrt_le R_dist (fun r ↦ (Q : ℝ) * ∑ z ∈ dom (R r), q z)
            fun r ↦ mul_nonneg (Nat.cast_nonneg Q) (Finset.sum_nonneg fun z _ ↦ hq_nonneg z)
    _ ≤ 2 * Real.sqrt (((Q : ℝ) ^ 2) * ε) := by
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp_bound) (by norm_num)
    _ = 2 * (Q : ℝ) * Real.sqrt ε := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg Q), mul_assoc]

/-- Direct specialization of `reprogramming_lemma` to a `QuantumOracleAlg` `A` distinguishing
a base oracle `F₀` from `F₀^{(R)}` where `R ← R_dist` (`main.tex:666–669`). -/
theorem reprogramming_quantumOracleAlg {n m : ℕ} {In W : Type*} [Fintype W]
    (A : QuantumOracleAlg n m In Bool W) (x : In)
    (F₀ : Oracle n m) (R_dist : PMF (PartialFunc n m)) {ε : ℝ}
    (hε : ∀ z : BitString n,
      (∑ R : PartialFunc n m, if z ∈ dom R then (R_dist R).toReal else 0) ≤ ε) :
    |((R_dist.bind fun R ↦ A.run (reprogram F₀ R) x) true).toReal -
      (A.run F₀ x true).toReal| ≤ 2 * (A.queries : ℝ) * Real.sqrt ε := by
  have h1 :
      ((R_dist.bind fun R ↦ A.run (reprogram F₀ R) x) true).toReal =
        ∑ R : PartialFunc n m, (R_dist R).toReal *
          measureProb (A.finalState (reprogram F₀ R) x)
            (Finset.univ.filter fun p ↦ A.readout p = true) := by
    rw [Cslib.Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [A.run_apply_toReal]
  have h2 :
      (A.run F₀ x true).toReal =
        ∑ R : PartialFunc n m, (R_dist R).toReal *
          measureProb (A.finalState F₀ x)
            (Finset.univ.filter fun p ↦ A.readout p = true) := by
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul, A.run_apply_toReal]
  rw [h1, h2]
  simp only [QuantumOracleAlg.finalState_eq_runValue]
  simpa only [LinearIsometry.id_apply, id_eq] using
    reprogramming_lemma F₀ R_dist id hε A.queries (A.initState x) (A.norm_initState x)
      (A.unitary x) (fun _ ↦ LinearIsometry.id)
      (fun _ ↦ Finset.univ.filter fun p ↦ A.readout p = true)

end ReprogrammingLemma

end Papers.arxiv_2401_14319
