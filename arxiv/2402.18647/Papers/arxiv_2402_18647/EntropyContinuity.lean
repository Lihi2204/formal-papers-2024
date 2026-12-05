module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.DiamondNorm
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Analysis.Matrix.StrongSubadditivity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDataProcessing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Conditional entropy, quantum mutual information, and Winter's continuity theorem

Defines the base-2 binary entropy `binaryEntropyBits`, conditional von Neumann entropy
`conditionalEntropy`, and quantum mutual information `quantumMutualInfo` (all in bits, matching
`Cslib.Quantum.vonNeumannEntropy` and `arXiv:2402.18647`), and proves:

* **Theorem 1** (`eq:condentropycont`, Winter 2016 tight continuity of conditional entropy):
  if `traceDistance ρ σ ≤ ε`, then
  `|H(A|B)_ρ - H(A|B)_σ| ≤ 2 ε log₂ |A| + (1 + ε) h(ε / (1 + ε))`.
* **Quantum mutual information properties**: equivalence with quantum relative entropy
  `D(ρ_{AB} ‖ ρ_A ⊗ ρ_B)`, nonnegativity, exact characterization `I(A:B) = 0 ↔ ρ_{AB} = ρ_A ⊗ ρ_B`,
  data processing under local quantum channels `id_A ⊗ Φ`, the tripartite mutual-information
  monogamy bound `I(R:M) + I(R:M') ≤ 2 S(R)` (used in Lemma 3), the subadditivity/Araki–Lieb
  bound `I(Q:AR) ≤ I(Q:A) + 2 S(R)` (used in Appendix A), and the rank bound
  `S(ρ) ≤ log₂ (rank ρ)`.

## Main definitions

* `Papers.arxiv_2402_18647.binaryEntropyBits`: binary entropy `h(x)` in bits.
* `Papers.arxiv_2402_18647.conditionalEntropy`: `H(A|B)_ρ = S(AB)_ρ - S(B)_ρ` in bits.
* `Papers.arxiv_2402_18647.quantumMutualInfo`: `I(A:B)_ρ = S(A)_ρ + S(B)_ρ - S(AB)_ρ` in bits.

## Main results

* `Papers.arxiv_2402_18647.conditionalEntropy_continuity`: Theorem 1 (`eq:condentropycont`),
  Winter's tight uniform continuity bound for conditional von Neumann entropy.
* `Papers.arxiv_2402_18647.quantumMutualInfo_eq_zero_iff`: `I(A:B)_ρ = 0 ↔ ρ = ρ_A ⊗ ρ_B`.
* `Papers.arxiv_2402_18647.quantumMutualInfo_idTensor_le`: data processing for `I(A:B)`.
* `Papers.arxiv_2402_18647.quantumMutualInfo_add_le_two_mul_entropy`:
  `I(R:M) + I(R:M') ≤ 2 S(R)`.
* `Papers.arxiv_2402_18647.quantumMutualInfo_prod_le_add_two_mul_entropy`:
  `I(Q:AR) ≤ I(Q:A) + 2 S(R)`.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Binary entropy in bits and Winter's auxiliary function -/

/-- Binary entropy function `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)` in bits. -/
noncomputable def binaryEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

@[simp] theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits]

@[simp] theorem binaryEntropyBits_one : binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits]

theorem binaryEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

/-- Binary entropy in bits is at most `1` on `[0, 1]`. -/
theorem binaryEntropyBits_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropyBits p ≤ 1 := by
  unfold binaryEntropyBits
  rw [div_le_one (Real.log_pos one_lt_two)]
  by_cases h0 : p = 0
  · subst h0; simp [Real.log_nonneg one_le_two]
  by_cases h1 : p = 1
  · subst h1; simp [Real.log_nonneg one_le_two]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 h1]
  have h2p : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2q : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul two_ne_zero hp_pos.ne'] at h2p
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul two_ne_zero h1p_pos.ne'] at h2q
  have hm1 := mul_le_mul_of_nonneg_left h2p hp0
  have hm2 := mul_le_mul_of_nonneg_left h2q h1p_pos.le
  have hr1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
  have hr2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

/-- The auxiliary function `g(t) = (1 + t) h(t / (1 + t))` appearing in Winter's continuity bound
(Theorem 1 / `eq:condentropycont`). -/
noncomputable def winterAux (t : ℝ) : ℝ :=
  (1 + t) * binaryEntropyBits (t / (1 + t))

theorem winterAux_eq_log {t : ℝ} (ht : 0 ≤ t) :
    winterAux t = ((1 + t) * Real.log (1 + t) - t * Real.log t) / Real.log 2 := by
  unfold winterAux binaryEntropyBits
  by_cases ht0 : t = 0
  · subst ht0; simp
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have h1t : 0 < 1 + t := by linarith
  have hsub : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  rw [← mul_div_assoc]
  congr 1
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    hsub, Real.log_div htp.ne' h1t.ne', Real.log_div one_ne_zero h1t.ne', Real.log_one]
  field_simp
  ring

/-- `winterAux` is monotone increasing on `[0, ∞)`. -/
theorem winterAux_mono : MonotoneOn winterAux (Set.Ici 0) := by
  let f : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t * Real.log t
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    have h1 : Continuous (fun t : ℝ => (1 + t) * Real.log (1 + t)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    exact (h1.sub Real.continuous_mul_log).continuousOn
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f (Real.log (1 + t) - Real.log t) t := by
    intro t ht
    rw [interior_Ici] at ht
    have htp : 0 < t := ht
    have h1t : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      have hid : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using hid.log h1t.ne'
      exact hid.mul hlog
    have hd2 : HasDerivAt (fun x : ℝ => x * Real.log x)
        (1 * Real.log t + t * (1 / t)) t := by
      have hid := hasDerivAt_id t
      have hlog : HasDerivAt Real.log (1 / t) t := by
        simpa using Real.hasDerivAt_log htp.ne'
      exact hid.mul hlog
    have hsub := hd1.sub hd2
    have heq : (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) -
        (1 * Real.log t + t * (1 / t)) = Real.log (1 + t) - Real.log t := by
      field_simp
      ring
    rwa [heq] at hsub
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont ?_ ?_
    · intro t ht
      exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t ht).deriv]
      rw [interior_Ici] at ht
      exact sub_nonneg.mpr (Real.log_le_log ht (by linarith))
  intro a ha b hb hab
  rw [winterAux_eq_log ha, winterAux_eq_log hb]
  exact div_le_div_of_nonneg_right (hf_mono ha hb hab) (Real.log_pos one_lt_two).le

theorem winterAux_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ winterAux t := by
  have h0 : winterAux 0 = 0 := by simp [winterAux]
  rw [← h0]
  exact winterAux_mono (Set.mem_Ici.mpr (le_refl 0)) ht ht

/-! ### Bridges between `Cslib.Quantum` and `TauCeti` matrix entropy -/

section Bridges

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `Cslib.Quantum.vonNeumannEntropy` equals `Matrix.vonNeumannEntropy / Real.log 2` for
Hermitian matrices. -/
private theorem vonNeumannEntropy_eq_tauCeti {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy ρ = Matrix.vonNeumannEntropy ρ / Real.log 2 := by
  unfold Cslib.Quantum.vonNeumannEntropy
  rw [hρ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  rfl

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem partialTraceLeft_eq_matrix (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Cslib.Quantum.partialTraceLeft ρ = Matrix.partialTraceLeft ρ := by
  ext i j
  simp [Cslib.Quantum.partialTraceLeft_apply, Matrix.partialTraceLeft_apply]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem partialTraceRight_eq_matrix (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Cslib.Quantum.partialTraceRight ρ = Matrix.partialTraceRight ρ := by
  ext i j
  simp [Cslib.Quantum.partialTraceRight_apply, Matrix.partialTraceRight_apply]

/-- Reindexing a Hermitian matrix preserves its von Neumann entropy. -/
theorem vonNeumannEntropy_reindex (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy (reindex e e ρ) = Cslib.Quantum.vonNeumannEntropy ρ := by
  let V : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then (1 : ℂ) else 0
  have hV : Vᴴ * V = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (e.injective h.symm)
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hre : reindex e e ρ = V * ρ * Vᴴ := by
    ext k l
    simp only [reindex_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply, V, of_apply]
    rw [Finset.sum_eq_single (e.symm l)]
    · rw [Finset.sum_eq_single (e.symm k)]
      · simp
      · intro i _ hi
        have hne : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro j _ hj
      have hne : e j ≠ l := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hre]
  exact Cslib.Quantum.vonNeumannEntropy_conj_isometry hV hρ

/-- **Rank upper bound on von Neumann entropy**: `S(ρ) ≤ log₂ (rank ρ)` for every density matrix
`ρ`. -/
theorem vonNeumannEntropy_le_logb_rank {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    Cslib.Quantum.vonNeumannEntropy ρ ≤ Real.logb 2 (ρ.rank : ℝ) := by
  obtain ⟨U, ev, hUU, hspec, hev⟩ := exists_spectral_decomp hρ.posSemidef.isHermitian
  have hU_mem : U ∈ unitaryGroup ι ℂ := (Matrix.mem_unitaryGroup_iff').mpr hUU
  have hU_mul : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_mem
  have hS_eq : Cslib.Quantum.vonNeumannEntropy ρ =
      (∑ i, Real.negMulLog (ev i)) / Real.log 2 := by
    rw [hspec, Cslib.Quantum.vonNeumannEntropy_conj_isometry hUU
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)),
      Cslib.Quantum.vonNeumannEntropy_diagonal]
  have hsum_ev : ∑ i, ev i = 1 := by
    have htr := congrArg Complex.re hρ.trace_eq_one
    rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum, Complex.one_re] at htr
    simpa only [Complex.ofReal_re] using htr
  let S : Finset ι := Finset.univ.filter fun i => ev i ≠ 0
  have hS_sum : ∑ i ∈ S, ev i = 1 := by
    rw [← hsum_ev]
    refine Finset.sum_subset (f := ev) (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hS_sum
    norm_num at hS_sum
  have hS_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  -- Show `S.card ≤ ρ.rank` using linear independence of `{U_i : i ∈ S}` inside `range ρ.mulVecLin`.
  have hcard_le : S.card ≤ ρ.rank := by
    let v : ↥S → (ι → ℂ) := fun i k => U k i.1
    have hv_in : ∀ i : ↥S, v i ∈ LinearMap.range ρ.mulVecLin := by
      intro i
      refine ⟨((ev i.1 : ℂ)⁻¹) • v i, ?_⟩
      change ρ *ᵥ (((ev i.1 : ℂ)⁻¹) • v i) = v i
      rw [Matrix.mulVec_smul]
      have hmul : ρ *ᵥ v i = (ev i.1 : ℂ) • v i := by
        rw [hspec]
        ext k
        simp only [mulVec, dotProduct, mul_diagonal_mul_conjTranspose_apply, Pi.smul_apply,
          smul_eq_mul, v]
        calc
          ∑ j, (∑ m, U k m * (ev m : ℂ) * star (U j m)) * U j i.1
              = ∑ m, U k m * (ev m : ℂ) * (Uᴴ * U) m i.1 := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine sum_congr rfl fun m _ => ?_
                rw [Matrix.mul_apply, Finset.mul_sum]
                refine sum_congr rfl fun j _ => by simp [conjTranspose_apply]; ring
          _ = (ev i.1 : ℂ) * U k i.1 := by
                rw [Finset.sum_eq_single i.1]
                · simp [hUU]; ring
                · intro m _ hm; simp [hUU, hm]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hmul, smul_smul]
      have hne : (ev i.1 : ℂ) ≠ 0 := by
        have := (Finset.mem_filter.mp i.2).2
        exact Complex.ofReal_ne_zero.mpr this
      rw [inv_mul_cancel₀ hne, one_smul]
    have hv_li : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hdot : (Uᴴ *ᵥ (∑ j : ↥S, c j • v j)) i.1 = 0 := by rw [hc]; simp
      have hcalc : (Uᴴ *ᵥ (∑ j : ↥S, c j • v j)) i.1 = c i := by
        simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, v, conjTranspose_apply]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single i]
        · have h1 : ∑ k, star (U k i.1) * (c i * U k i.1) = c i * (Uᴴ * U) i.1 i.1 := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine sum_congr rfl fun k _ => by simp [conjTranspose_apply]; ring
          rw [h1, hUU, Matrix.one_apply_eq, mul_one]
        · intro j _ hji
          have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h).symm
          have h0 : ∑ k, star (U k i.1) * (c j * U k j.1) = c j * (Uᴴ * U) i.1 j.1 := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine sum_congr rfl fun k _ => by simp [conjTranspose_apply]; ring
          rw [h0, hUU, Matrix.one_apply_ne hne, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hcalc] at hdot
      exact hdot
    let w : ↥S → LinearMap.range ρ.mulVecLin := fun i => ⟨v i, hv_in i⟩
    have hw_li : LinearIndependent ℂ w := by
      refine LinearIndependent.of_comp (LinearMap.range ρ.mulVecLin).subtype ?_
      exact hv_li
    have hle := hw_li.fintype_card_le_finrank
    simpa only [Fintype.card_coe, Matrix.rank] using hle
  -- Bound `∑ i ∈ S, negMulLog (ev i) ≤ Real.log S.card` via Gibbs' inequality `log x ≤ x - 1`.
  have hgibbs : ∑ i ∈ S, Real.negMulLog (ev i) ≤ Real.log (S.card : ℝ) := by
    have hstep : ∀ i ∈ S,
        ev i * (Real.log ((S.card : ℝ)⁻¹) - Real.log (ev i)) ≤ (S.card : ℝ)⁻¹ - ev i := by
      intro i hi
      have hne : ev i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < ev i := lt_of_le_of_ne (hev hρ.posSemidef i) (Ne.symm hne)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hS_pos) hpos)
      rw [Real.log_div (inv_pos.mpr hS_pos).ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : ev i * ((S.card : ℝ)⁻¹ / ev i - 1) = (S.card : ℝ)⁻¹ - ev i := by
        field_simp
      linarith
    have hsum_le := Finset.sum_le_sum hstep
    have hrhs_sum : ∑ i ∈ S, ((S.card : ℝ)⁻¹ - ev i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hS_pos.ne', hS_sum, sub_self]
    have hlhs_sum : ∑ i ∈ S, ev i * (Real.log ((S.card : ℝ)⁻¹) - Real.log (ev i)) =
        -Real.log (S.card : ℝ) + ∑ i ∈ S, Real.negMulLog (ev i) := by
      have h1 : ∀ i ∈ S, ev i * (Real.log ((S.card : ℝ)⁻¹) - Real.log (ev i)) =
          ev i * (-Real.log (S.card : ℝ)) + Real.negMulLog (ev i) := fun i _ => by
        rw [Real.log_inv, Real.negMulLog]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, hS_sum, one_mul]
    linarith
  have hS_negMul : ∑ i, Real.negMulLog (ev i) = ∑ i ∈ S, Real.negMulLog (ev i) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hS_eq, hS_negMul, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  exact le_trans hgibbs (Real.log_le_log hS_pos (Nat.cast_le.mpr hcard_le))

/-- The von Neumann entropy of a reduced state of a bipartite pure state is at most
`log₂ (schmidtRank ψ)`. -/
theorem vonNeumannEntropy_partialTraceLeft_pureState_le_logb_schmidtRank
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    {ψ : EuclideanSpace ℂ (L × R)} (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (pureState ψ)) ≤
      Real.logb 2 (schmidtRank ψ : ℝ) := by
  classical
  have hdm : IsDensityMatrix (Cslib.Quantum.partialTraceLeft (pureState ψ)) :=
    (isDensityMatrix_pureState hψ).partialTraceLeft
  have hrank : (Cslib.Quantum.partialTraceLeft (pureState ψ)).rank ≤ schmidtRank ψ := by
    have heq : Cslib.Quantum.partialTraceLeft (pureState ψ) =
        (coefficients ψ)ᵀ * ((coefficients ψ)ᵀ)ᴴ := by
      ext r₁ r₂
      simp [Cslib.Quantum.partialTraceLeft_apply, pureState_apply, Matrix.mul_apply,
        conjTranspose_apply, transpose_apply, coefficients]
    rw [heq, schmidtRank_eq_rank_coefficients]
    calc
      ((coefficients ψ)ᵀ * ((coefficients ψ)ᵀ)ᴴ).rank
          ≤ (coefficients ψ)ᵀ.rank := Matrix.rank_mul_le_left _ _
      _ = (coefficients ψ).rank := Matrix.rank_transpose _
  have hpos : 0 < ((Cslib.Quantum.partialTraceLeft (pureState ψ)).rank : ℝ) := by
    have hne : Cslib.Quantum.partialTraceLeft (pureState ψ) ≠ 0 := by
      intro h0
      have htr := hdm.trace_eq_one
      rw [h0, Matrix.trace_zero] at htr
      exact zero_ne_one htr
    have hrank_pos : 0 < (Cslib.Quantum.partialTraceLeft (pureState ψ)).rank := by
      by_contra h0
      push Not at h0
      exact hne (Matrix.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0))
    exact Nat.cast_pos.mpr hrank_pos
  refine le_trans (vonNeumannEntropy_le_logb_rank hdm) ?_
  exact Real.logb_le_logb_of_le one_lt_two hpos (Nat.cast_le.mpr hrank)

end Bridges

/-! ### Conditional entropy and Winter's continuity theorem (Theorem 1) -/

section ConditionalEntropy

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Conditional von Neumann entropy** `H(A|B)_ρ = S(AB)_ρ - S(B)_ρ` in bits. -/
noncomputable def conditionalEntropy (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy ρ -
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ)

/-- Range bound `|H(A|B)_ρ| ≤ log₂ |A|` from subadditivity and Araki–Lieb. -/
theorem abs_conditionalEntropy_le_logb {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    |conditionalEntropy ρ| ≤ Real.logb 2 (Fintype.card A) := by
  have hsub := Cslib.Quantum.vonNeumannEntropy_subadditivity hρ
  have haraki := Cslib.Quantum.vonNeumannEntropy_arakiLieb hρ
  have hcard := Cslib.Quantum.vonNeumannEntropy_le_logb_card hρ.partialTraceRight
  rw [abs_le]
  unfold conditionalEntropy
  constructor <;> linarith

/-- Classical-quantum binary mixture `p ρ₁ ⊕ (1 - p) ρ₂` on `ι × Bool`. -/
private def cqMix {ι : Type*} (p : ℝ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun x y =>
    if x.2 = y.2 then
      if x.2 then ((1 - p : ℝ) : ℂ) * ρ₂ x.1 y.1 else (p : ℂ) * ρ₁ x.1 y.1
    else 0

private theorem cqMix_posSemidef {ι : Type*} [Finite ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (h₁ : ρ₁.PosSemidef) (h₂ : ρ₂.PosSemidef) :
    (cqMix p ρ₁ ρ₂).PosSemidef := by
  classical
  cases nonempty_fintype ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext ⟨i, b₁⟩ ⟨j, b₂⟩
    simp only [cqMix, conjTranspose_apply, of_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true, star_mul', RCLike.star_def,
        Complex.conj_ofReal]
      · have h := congrFun (congrFun h₁.isHermitian.eq i) j
        simp only [conjTranspose_apply, RCLike.star_def] at h
        rw [h]
      · have h := congrFun (congrFun h₂.isHermitian.eq i) j
        simp only [conjTranspose_apply, RCLike.star_def] at h
        rw [h]
    · simp [hb, Ne.symm hb]
  · have hcalc : star x ⬝ᵥ (cqMix p ρ₁ ρ₂ *ᵥ x) =
        (p : ℂ) * (star (fun i => x (i, false)) ⬝ᵥ (ρ₁ *ᵥ fun i => x (i, false))) +
        ((1 - p : ℝ) : ℂ) * (star (fun i => x (i, true)) ⬝ᵥ (ρ₂ *ᵥ fun i => x (i, true))) := by
      simp only [dotProduct, mulVec, Pi.star_apply, cqMix, of_apply, Fintype.sum_prod_type_right,
        Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum]
      rw [add_comm]
      congr 1 <;>
        (refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
    rw [hcalc]
    have hq1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 (fun i => x (i, false))
    have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂).2 (fun i => x (i, true))
    exact add_nonneg (mul_nonneg (Complex.nonneg_iff.mpr ⟨hp0, rfl⟩) hq1)
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨by simp only [Complex.ofReal_re]; linarith, rfl⟩) hq2)

private theorem partialTraceRight_cqMix {ι : Type*} (p : ℝ) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    Cslib.Quantum.partialTraceRight (cqMix p ρ₁ ρ₂) = p • ρ₁ + (1 - p) • ρ₂ := by
  ext i j
  simp [Cslib.Quantum.partialTraceRight_apply, cqMix, Complex.real_smul, add_comm]

private theorem vonNeumannEntropy_cqMix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} {ρ₁ ρ₂ : Matrix ι ι ℂ} (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    Cslib.Quantum.vonNeumannEntropy (cqMix p ρ₁ ρ₂) =
      p * Cslib.Quantum.vonNeumannEntropy ρ₁ +
        (1 - p) * Cslib.Quantum.vonNeumannEntropy ρ₂ + binaryEntropyBits p := by
  obtain ⟨U₁, ev₁, hU₁, hspec₁, hev₁⟩ := exists_spectral_decomp h₁.posSemidef.isHermitian
  obtain ⟨U₂, ev₂, hU₂, hspec₂, hev₂⟩ := exists_spectral_decomp h₂.posSemidef.isHermitian
  let U : Matrix (ι × Bool) (ι × Bool) ℂ := Matrix.of fun x y =>
    if x.2 = y.2 then (if x.2 then U₂ x.1 y.1 else U₁ x.1 y.1) else 0
  have hUU : Uᴴ * U = 1 := by
    ext ⟨i, b₁⟩ ⟨j, b₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply,
      Fintype.sum_prod_type_right, Fintype.sum_bool, Prod.mk.injEq]
    cases b₁ <;> cases b₂ <;> simp
    · simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, RCLike.star_def] using
        congrFun (congrFun hU₁ i) j
    · simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, RCLike.star_def] using
        congrFun (congrFun hU₂ i) j
  let d : ι × Bool → ℝ := fun x => if x.2 then (1 - p) * ev₂ x.1 else p * ev₁ x.1
  have hdiag : cqMix p ρ₁ ρ₂ = U * (diagonal fun x => (d x : ℂ)) * Uᴴ := by
    ext ⟨i, b₁⟩ ⟨j, b₂⟩
    rw [mul_diagonal_mul_conjTranspose_apply]
    simp only [cqMix, U, d, of_apply, Fintype.sum_prod_type_right, Fintype.sum_bool]
    cases b₁ <;> cases b₂
    · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, star_zero, mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [hspec₁, mul_diagonal_mul_conjTranspose_apply, Finset.mul_sum]
      refine sum_congr rfl fun k _ => by simp only [Complex.ofReal_mul]; ring
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_mul, star_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [hspec₂, mul_diagonal_mul_conjTranspose_apply, Finset.mul_sum]
      refine sum_congr rfl fun k _ => by simp only [Complex.ofReal_mul]; ring
  have hsum1 : ∑ i, ev₁ i = 1 := by
    have htr := congrArg Complex.re h₁.trace_eq_one
    rw [hspec₁, Matrix.trace_mul_cycle, hU₁, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum, Complex.one_re] at htr
    simpa only [Complex.ofReal_re] using htr
  have hsum2 : ∑ i, ev₂ i = 1 := by
    have htr := congrArg Complex.re h₂.trace_eq_one
    rw [hspec₂, Matrix.trace_mul_cycle, hU₂, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum, Complex.one_re] at htr
    simpa only [Complex.ofReal_re] using htr
  have hS1 : Cslib.Quantum.vonNeumannEntropy ρ₁ = (∑ i, Real.negMulLog (ev₁ i)) / Real.log 2 := by
    rw [hspec₁, Cslib.Quantum.vonNeumannEntropy_conj_isometry hU₁
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)),
      Cslib.Quantum.vonNeumannEntropy_diagonal]
  have hS2 : Cslib.Quantum.vonNeumannEntropy ρ₂ = (∑ i, Real.negMulLog (ev₂ i)) / Real.log 2 := by
    rw [hspec₂, Cslib.Quantum.vonNeumannEntropy_conj_isometry hU₂
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)),
      Cslib.Quantum.vonNeumannEntropy_diagonal]
  rw [hdiag, Cslib.Quantum.vonNeumannEntropy_conj_isometry hUU
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext x; simp)),
    Cslib.Quantum.vonNeumannEntropy_diagonal, hS1, hS2, binaryEntropyBits,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [d, Fintype.sum_prod_type_right, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hsum1, hsum2, one_mul]
  ring

/-- **Concavity of conditional entropy** (from strong subadditivity):
`p H(A|B)_{ρ₁} + (1 - p) H(A|B)_{ρ₂} ≤ H(A|B)_{p ρ₁ + (1 - p) ρ₂}`. -/
theorem conditionalEntropy_concave {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ₁ ρ₂ : Matrix (A × B) (A × B) ℂ} (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    p * conditionalEntropy ρ₁ + (1 - p) * conditionalEntropy ρ₂ ≤
      conditionalEntropy (p • ρ₁ + (1 - p) • ρ₂) := by
  let ω : Matrix ((A × B) × Bool) ((A × B) × Bool) ℂ := cqMix p ρ₁ ρ₂
  have hω : ω.PosSemidef := cqMix_posSemidef hp0 hp1 h₁.posSemidef h₂.posSemidef
  have hssa := hω.vonNeumannEntropy_strong_subadditivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hssa_bits :
      Cslib.Quantum.vonNeumannEntropy ω +
        Cslib.Quantum.vonNeumannEntropy
          (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight ω)) ≤
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ω) +
        Cslib.Quantum.vonNeumannEntropy
          (Cslib.Quantum.partialTraceLeft
            (reindex (Equiv.prodAssoc A B Bool) (Equiv.prodAssoc A B Bool) ω)) := by
    have h1 := vonNeumannEntropy_eq_tauCeti hω.isHermitian
    have h2 := vonNeumannEntropy_eq_tauCeti
      (posSemidef_partialTraceLeft (posSemidef_partialTraceRight hω)).isHermitian
    have h3 := vonNeumannEntropy_eq_tauCeti (posSemidef_partialTraceRight hω).isHermitian
    have hre_pos :
        (reindex (Equiv.prodAssoc A B Bool) (Equiv.prodAssoc A B Bool) ω).PosSemidef := by
      simpa only [reindex_apply] using hω.submatrix (Equiv.prodAssoc A B Bool).symm
    have h4 := vonNeumannEntropy_eq_tauCeti (posSemidef_partialTraceLeft hre_pos).isHermitian
    rw [h1, h2, h3, h4, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    simpa only [partialTraceLeft_eq_matrix, partialTraceRight_eq_matrix] using hssa
  have hω_right : Cslib.Quantum.partialTraceRight ω = p • ρ₁ + (1 - p) • ρ₂ :=
    partialTraceRight_cqMix p ρ₁ ρ₂
  have hω_BK : Cslib.Quantum.partialTraceLeft
      (reindex (Equiv.prodAssoc A B Bool) (Equiv.prodAssoc A B Bool) ω) =
      cqMix p (Cslib.Quantum.partialTraceLeft ρ₁) (Cslib.Quantum.partialTraceLeft ρ₂) := by
    ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
    simp only [Cslib.Quantum.partialTraceLeft_apply, reindex_apply, submatrix_apply,
      Equiv.prodAssoc_symm_apply, ω, cqMix, of_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      cases k₁ <;> simp [Finset.mul_sum]
    · simp [hk]
  rw [hω_right, hω_BK, vonNeumannEntropy_cqMix h₁ h₂,
    vonNeumannEntropy_cqMix h₁.partialTraceLeft h₂.partialTraceLeft] at hssa_bits
  unfold conditionalEntropy
  linarith

/-- **Upper mixing bound for conditional entropy**:
`H(A|B)_{p ρ₁ + (1 - p) ρ₂} ≤ p H(A|B)_{ρ₁} + (1 - p) H(A|B)_{ρ₂} + h(p)`. -/
theorem conditionalEntropy_mix_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ₁ ρ₂ : Matrix (A × B) (A × B) ℂ} (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    conditionalEntropy (p • ρ₁ + (1 - p) • ρ₂) ≤
      p * conditionalEntropy ρ₁ + (1 - p) * conditionalEntropy ρ₂ + binaryEntropyBits p := by
  let w : Bool → ℝ := fun b => if b then 1 - p else p
  let σ : Bool → Matrix (A × B) (A × B) ℂ := fun b => if b then ρ₂ else ρ₁
  have hw : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ w b := fun b _ => by
    cases b <;> simp only [w, ↓reduceIte, Bool.false_eq_true]
    · exact hp0
    · linarith
  have hw_sum : ∑ b ∈ (Finset.univ : Finset Bool), w b = 1 := by
    simp [w]
  have hσ_psd : ∀ b ∈ (Finset.univ : Finset Bool), (σ b).PosSemidef := fun b _ => by
    cases b <;> [exact h₁.posSemidef; exact h₂.posSemidef]
  have hsum_eq : ∑ b ∈ (Finset.univ : Finset Bool), w b • σ b = p • ρ₁ + (1 - p) • ρ₂ := by
    simp [w, σ, add_comm]
  have hup := Matrix.vonNeumannEntropy_sum_smul_le (Finset.univ : Finset Bool) hw hσ_psd
  rw [hsum_eq, Fintype.sum_bool] at hup
  simp only [w, σ, ↓reduceIte, Bool.false_eq_true, h₁.trace_eq_one, h₂.trace_eq_one,
    RCLike.one_re, mul_one] at hup
  have hσB_psd : ∀ b ∈ (Finset.univ : Finset Bool),
      (Cslib.Quantum.partialTraceLeft (σ b)).PosSemidef := fun b _ => by
    cases b <;> [exact h₁.partialTraceLeft.posSemidef; exact h₂.partialTraceLeft.posSemidef]
  have hlow := Matrix.sum_mul_vonNeumannEntropy_le (Finset.univ : Finset Bool) hw hw_sum hσB_psd
  have hsumB_eq : ∑ b ∈ (Finset.univ : Finset Bool), w b • Cslib.Quantum.partialTraceLeft (σ b) =
      Cslib.Quantum.partialTraceLeft (p • ρ₁ + (1 - p) • ρ₂) := by
    ext b₁ b₂
    simp [Cslib.Quantum.partialTraceLeft_apply, w, σ, Complex.real_smul, Finset.mul_sum,
      Finset.sum_add_distrib, add_comm]
  rw [hsumB_eq, Fintype.sum_bool] at hlow
  simp only [w, σ, ↓reduceIte, Bool.false_eq_true] at hlow
  have hmix_psd : (p • ρ₁ + (1 - p) • ρ₂).PosSemidef :=
    (h₁.posSemidef.smul hp0).add (h₂.posSemidef.smul (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold conditionalEntropy binaryEntropyBits
  rw [vonNeumannEntropy_eq_tauCeti hmix_psd.isHermitian,
    vonNeumannEntropy_eq_tauCeti (posSemidef_partialTraceLeft hmix_psd).isHermitian,
    vonNeumannEntropy_eq_tauCeti h₁.posSemidef.isHermitian,
    vonNeumannEntropy_eq_tauCeti h₁.partialTraceLeft.posSemidef.isHermitian,
    vonNeumannEntropy_eq_tauCeti h₂.posSemidef.isHermitian,
    vonNeumannEntropy_eq_tauCeti h₂.partialTraceLeft.posSemidef.isHermitian,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hdiff :
      (p • ρ₁ + (1 - p) • ρ₂).vonNeumannEntropy -
        (Cslib.Quantum.partialTraceLeft (p • ρ₁ + (1 - p) • ρ₂)).vonNeumannEntropy ≤
      p * (ρ₁.vonNeumannEntropy - (Cslib.Quantum.partialTraceLeft ρ₁).vonNeumannEntropy) +
        (1 - p) * (ρ₂.vonNeumannEntropy - (Cslib.Quantum.partialTraceLeft ρ₂).vonNeumannEntropy) +
        (Real.negMulLog p + Real.negMulLog (1 - p)) := by linarith
  have hdiv := div_le_div_of_nonneg_right hdiff hlog2.le
  have hrhs_eq :
      (p * (ρ₁.vonNeumannEntropy - (Cslib.Quantum.partialTraceLeft ρ₁).vonNeumannEntropy) +
        (1 - p) * (ρ₂.vonNeumannEntropy - (Cslib.Quantum.partialTraceLeft ρ₂).vonNeumannEntropy) +
        (Real.negMulLog p + Real.negMulLog (1 - p))) / Real.log 2 =
      p * (ρ₁.vonNeumannEntropy / Real.log 2 -
        (Cslib.Quantum.partialTraceLeft ρ₁).vonNeumannEntropy / Real.log 2) +
      (1 - p) * (ρ₂.vonNeumannEntropy / Real.log 2 -
        (Cslib.Quantum.partialTraceLeft ρ₂).vonNeumannEntropy / Real.log 2) +
      (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by ring
  have hlhs_eq :
      ((p • ρ₁ + (1 - p) • ρ₂).vonNeumannEntropy -
        (Cslib.Quantum.partialTraceLeft (p • ρ₁ + (1 - p) • ρ₂)).vonNeumannEntropy) / Real.log 2 =
      (p • ρ₁ + (1 - p) • ρ₂).vonNeumannEntropy / Real.log 2 -
        (Cslib.Quantum.partialTraceLeft (p • ρ₁ + (1 - p) • ρ₂)).vonNeumannEntropy /
          Real.log 2 := by ring
  linarith [hdiv, hrhs_eq, hlhs_eq]

private theorem conditionalEntropy_sub_le_winter {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : traceDistance ρ σ ≤ ε) :
    conditionalEntropy ρ - conditionalEntropy σ ≤
      2 * ε * Real.logb 2 (Fintype.card A) + (1 + ε) * binaryEntropyBits (ε / (1 + ε)) := by
  have : Nonempty A := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.trace_eq_one] at htr
    exact one_ne_zero htr
  have hlogA : 0 ≤ Real.logb 2 (Fintype.card A) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos (α := A))
  set δ := traceDistance ρ σ
  have hδ0 : 0 ≤ δ := div_nonneg (traceNorm_nonneg _) (by norm_num)
  by_cases hδ_zero : δ = 0
  · have htn0 : (ρ - σ).traceNorm = 0 := by
      unfold δ traceDistance at hδ_zero; linarith
    have heq : ρ = σ := sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp htn0)
    subst heq
    rw [sub_self]
    exact add_nonneg (by positivity) (winterAux_nonneg hε)
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
  have hH : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have htr0 : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
  obtain ⟨P, Q, hP, hQ, hsub, _, htrPQ⟩ := exists_jordan_decomp hH
  obtain ⟨hPtr, hQtr⟩ := htrPQ htr0
  have hPtr' : P.trace.re = δ := hPtr
  have hQtr' : Q.trace.re = δ := hQtr
  let δPlus : Matrix (A × B) (A × B) ℂ := δ⁻¹ • P
  let δMinus : Matrix (A × B) (A × B) ℂ := δ⁻¹ • Q
  have hδPlus : IsDensityMatrix δPlus := by
    refine ⟨hP.smul (inv_nonneg.mpr hδ0), ?_⟩
    rw [Matrix.trace_smul, Complex.real_smul]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hPtr',
        inv_mul_cancel₀ hδ_pos.ne', Complex.one_re]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        (Complex.nonneg_iff.mp hP.trace_nonneg).2.symm, mul_zero, Complex.one_im]
  have hδMinus : IsDensityMatrix δMinus := by
    refine ⟨hQ.smul (inv_nonneg.mpr hδ0), ?_⟩
    rw [Matrix.trace_smul, Complex.real_smul]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hQtr',
        inv_mul_cancel₀ hδ_pos.ne', Complex.one_re]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        (Complex.nonneg_iff.mp hQ.trace_nonneg).2.symm, mul_zero, Complex.one_im]
  let p : ℝ := δ / (1 + δ)
  have h1δ : 0 < 1 + δ := by linarith
  have hp0 : 0 ≤ p := div_nonneg hδ0 h1δ.le
  have hp1 : p ≤ 1 := (div_le_one h1δ).mpr (by linarith)
  have h1mp : 1 - p = 1 / (1 + δ) := by dsimp only [p]; field_simp; ring
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; positivity
  -- Key identity: `(1 - p) • ρ + p • δMinus = (1 - p) • σ + p • δPlus`!
  have hτ_eq : (1 - p) • ρ + p • δMinus = (1 - p) • σ + p • δPlus := by
    have hcoeff : p * δ⁻¹ = 1 - p := by
      rw [h1mp]; dsimp only [p]; field_simp
    have hP_smul : p • δPlus = (1 - p) • P := by
      dsimp only [δPlus]; rw [smul_smul, hcoeff]
    have hQ_smul : p • δMinus = (1 - p) • Q := by
      dsimp only [δMinus]; rw [smul_smul, hcoeff]
    rw [hP_smul, hQ_smul, ← smul_add, ← smul_add]
    congr 1
    have := congrArg (· + σ + Q) hsub
    abel_nf at this ⊢
    exact this
  have hconc := conditionalEntropy_concave (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1)
    hρ hδMinus
  have hmix := conditionalEntropy_mix_le (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p ≤ 1)
    hσ hδPlus
  simp only [sub_sub_cancel] at hconc hmix
  rw [hτ_eq] at hconc
  have hcomb : (1 - p) * (conditionalEntropy ρ - conditionalEntropy σ) ≤
      p * (conditionalEntropy δPlus - conditionalEntropy δMinus) +
        binaryEntropyBits (1 - p) := by linarith
  have hrange1 := (abs_le.mp (abs_conditionalEntropy_le_logb hδPlus)).2
  have hrange2 := (abs_le.mp (abs_conditionalEntropy_le_logb hδMinus)).1
  have hsymm : binaryEntropyBits (1 - p) = binaryEntropyBits p := by
    simp [binaryEntropyBits]
  rw [hsymm] at hcomb
  have hstep : (1 - p) * (conditionalEntropy ρ - conditionalEntropy σ) ≤
      p * (2 * Real.logb 2 (Fintype.card A)) + binaryEntropyBits p := by
    have hdiff_le : conditionalEntropy δPlus - conditionalEntropy δMinus ≤
        2 * Real.logb 2 (Fintype.card A) := by linarith
    nlinarith
  have hdiv : conditionalEntropy ρ - conditionalEntropy σ ≤
      2 * δ * Real.logb 2 (Fintype.card A) + winterAux δ := by
    have hmul := mul_le_mul_of_nonneg_left hstep h1δ.le
    have hL : (1 + δ) * ((1 - p) * (conditionalEntropy ρ - conditionalEntropy σ)) =
        conditionalEntropy ρ - conditionalEntropy σ := by
      rw [h1mp]; field_simp
    have hR : (1 + δ) * (p * (2 * Real.logb 2 (Fintype.card A)) + binaryEntropyBits p) =
        2 * δ * Real.logb 2 (Fintype.card A) + winterAux δ := by
      unfold winterAux
      dsimp only [p]
      field_simp
    linarith
  have hmono_aux : winterAux δ ≤ winterAux ε := winterAux_mono hδ0 hε hdist
  have hmono_lin : 2 * δ * Real.logb 2 (Fintype.card A) ≤ 2 * ε * Real.logb 2 (Fintype.card A) := by
    nlinarith
  unfold winterAux at hmono_aux hdiv
  linarith

/-- **Theorem 1 (`eq:condentropycont`, Winter 2016 tight uniform continuity of conditional
entropy)**: if `traceDistance ρ σ ≤ ε` for density matrices `ρ, σ` on `A × B`, then
`|H(A|B)_ρ - H(A|B)_σ| ≤ 2 ε log₂ |A| + (1 + ε) h(ε / (1 + ε))`. -/
theorem conditionalEntropy_continuity {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : traceDistance ρ σ ≤ ε) :
    |conditionalEntropy ρ - conditionalEntropy σ| ≤
      2 * ε * Real.logb 2 (Fintype.card A) + (1 + ε) * binaryEntropyBits (ε / (1 + ε)) := by
  rw [abs_le]
  refine ⟨?_, conditionalEntropy_sub_le_winter hρ hσ hε hdist⟩
  have hdist' : traceDistance σ ρ ≤ ε := by
    unfold traceDistance
    rw [traceNorm_sub_comm]
    exact hdist
  have h2 := conditionalEntropy_sub_le_winter hσ hρ hε hdist'
  linarith

end ConditionalEntropy

/-! ### Quantum mutual information, data processing, and tripartite monogamy -/

section MutualInformation

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- **Quantum mutual information** `I(A:B)_ρ = S(A)_ρ + S(B)_ρ - S(AB)_ρ` in bits. -/
noncomputable def quantumMutualInfo (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) +
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) -
    Cslib.Quantum.vonNeumannEntropy ρ

theorem quantumMutualInfo_eq_sub_conditionalEntropy (ρ : Matrix (A × B) (A × B) ℂ) :
    quantumMutualInfo ρ =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) -
        conditionalEntropy ρ := by
  unfold quantumMutualInfo conditionalEntropy
  ring

omit [DecidableEq A] in
private theorem partialTraceRight_conj_kronecker (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUB_mul : UB * UBᴴ = 1) (ρ : Matrix (A × B) (A × B) ℂ) :
    Cslib.Quantum.partialTraceRight ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) =
      UAᴴ * Cslib.Quantum.partialTraceRight ρ * UA := by
  ext a₁ a₂
  simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.mul_apply,
    conjTranspose_apply, kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
  calc
    ∑ b : B, ∑ a' : A, ∑ b' : B,
        (∑ a'' : A, ∑ b'' : B,
          (star (UA a'' a₁) * star (UB b'' b)) * ρ (a'', b'') (a', b')) *
          (UA a' a₂ * UB b' b)
        = ∑ a'' : A, ∑ a' : A, star (UA a'' a₁) * UA a' a₂ *
            ∑ b'' : B, ∑ b' : B, ρ (a'', b'') (a', b') * (UB * UBᴴ) b' b'' := by
          simp_rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
          let e5 : (B × A × B × A × B) ≃ (A × A × B × B × B) :=
            { toFun := fun ⟨b, a', b', a'', b''⟩ => ⟨a'', a', b'', b', b⟩
              invFun := fun ⟨a'', a', b'', b', b⟩ => ⟨b, a', b', a'', b''⟩
              left_inv := fun ⟨_, _, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
          have hsw := e5.sum_comp fun t =>
            star (UA t.1 a₁) * UA t.2.1 a₂ *
              (ρ (t.1, t.2.2.1) (t.2.1, t.2.2.2.1) *
                (UB t.2.2.2.1 t.2.2.2.2 * star (UB t.2.2.1 t.2.2.2.2)))
          simp only [Fintype.sum_prod_type, e5, Equiv.coe_fn_mk] at hsw
          rw [← hsw]
          refine sum_congr rfl fun b _ => sum_congr rfl fun a' _ =>
            sum_congr rfl fun b' _ => sum_congr rfl fun a'' _ =>
            sum_congr rfl fun b'' _ => by ring
    _ = ∑ a' : A, (∑ a'' : A, star (UA a'' a₁) *
          ∑ b : B, ρ (a'', b) (a', b)) * UA a' a₂ := by
          simp only [hUB_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_mul]
          refine sum_congr rfl fun a'' _ => by ring

omit [DecidableEq B] in
private theorem partialTraceLeft_conj_kronecker (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUA_mul : UA * UAᴴ = 1) (ρ : Matrix (A × B) (A × B) ℂ) :
    Cslib.Quantum.partialTraceLeft ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) =
      UBᴴ * Cslib.Quantum.partialTraceLeft ρ * UB := by
  ext b₁ b₂
  simp only [Cslib.Quantum.partialTraceLeft_apply, Matrix.mul_apply,
    conjTranspose_apply, kroneckerMap_apply, Fintype.sum_prod_type, star_mul']
  calc
    ∑ a : A, ∑ a' : A, ∑ b' : B,
        (∑ a'' : A, ∑ b'' : B,
          (star (UA a'' a) * star (UB b'' b₁)) * ρ (a'', b'') (a', b')) *
          (UA a' a * UB b' b₂)
        = ∑ b'' : B, ∑ b' : B, star (UB b'' b₁) * UB b' b₂ *
            ∑ a'' : A, ∑ a' : A, ρ (a'', b'') (a', b') * (UA * UAᴴ) a' a'' := by
          simp_rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
          let e5 : (A × A × B × A × B) ≃ (B × B × A × A × A) :=
            { toFun := fun ⟨a, a', b', a'', b''⟩ => ⟨b'', b', a'', a', a⟩
              invFun := fun ⟨b'', b', a'', a', a⟩ => ⟨a, a', b', a'', b''⟩
              left_inv := fun ⟨_, _, _, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
          have hsw := e5.sum_comp fun t =>
            star (UB t.1 b₁) * UB t.2.1 b₂ *
              (ρ (t.2.2.1, t.1) (t.2.2.2.1, t.2.1) *
                (UA t.2.2.2.1 t.2.2.2.2 * star (UA t.2.2.1 t.2.2.2.2)))
          simp only [Fintype.sum_prod_type, e5, Equiv.coe_fn_mk] at hsw
          rw [← hsw]
          refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ =>
            sum_congr rfl fun b' _ => sum_congr rfl fun a'' _ =>
            sum_congr rfl fun b'' _ => by ring
    _ = ∑ b' : B, (∑ b'' : B, star (UB b'' b₁) *
          ∑ a : A, ρ (a, b'') (a, b')) * UB b' b₂ := by
          simp only [hUA_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_mul]
          refine sum_congr rfl fun b'' _ => by ring

omit [DecidableEq A] [DecidableEq B] in
/-- Support dominance `SupportLE ρ (ρ_A ⊗ₖ ρ_B)` holds for every bipartite density matrix `ρ`. -/
theorem supportLE_partialTrace_kronecker {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    SupportLE ρ (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) := by
  classical
  obtain ⟨UA, evA, hUA, hspecA, hevA⟩ :=
    exists_spectral_decomp hρ.partialTraceRight.posSemidef.isHermitian
  obtain ⟨UB, evB, hUB, hspecB, hevB⟩ :=
    exists_spectral_decomp hρ.partialTraceLeft.posSemidef.isHermitian
  have hUA_mul : UA * UAᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_unitaryGroup_iff').mpr hUA)
  have hUB_mul : UB * UBᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_unitaryGroup_iff').mpr hUB)
  -- Move into the product eigenbasis `UA ⊗ UB`: `σ = (UAᴴ ⊗ UBᴴ) ρ (UA ⊗ UB)`.
  let V : Matrix (A × B) (A × B) ℂ := UA ⊗ₖ UB
  have hVV : Vᴴ * V = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA, hUB, one_kronecker_one]
  have hV_mul : V * Vᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA_mul, hUB_mul, one_kronecker_one]
  let σ : Matrix (A × B) (A × B) ℂ := Vᴴ * ρ * V
  have hσ_psd : σ.PosSemidef := hρ.posSemidef.conjTranspose_mul_mul_same V
  have hσ_ptrR : Cslib.Quantum.partialTraceRight σ = diagonal fun a => (evA a : ℂ) := by
    rw [show Cslib.Quantum.partialTraceRight σ = UAᴴ * Cslib.Quantum.partialTraceRight ρ * UA from
      partialTraceRight_conj_kronecker UA UB hUB_mul ρ, hspecA]
    simp only [← Matrix.mul_assoc, hUA, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUA, Matrix.mul_one]
  have hσ_ptrL : Cslib.Quantum.partialTraceLeft σ = diagonal fun b => (evB b : ℂ) := by
    rw [show Cslib.Quantum.partialTraceLeft σ = UBᴴ * Cslib.Quantum.partialTraceLeft ρ * UB from
      partialTraceLeft_conj_kronecker UA UB hUA_mul ρ, hspecB]
    simp only [← Matrix.mul_assoc, hUB, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUB, Matrix.mul_one]
  -- If `σ (a, b) (a, b) = 0`, then `σ *ᵥ e_{(a, b)} = 0` because `σ` is PSD!
  have hσ_diag_zero : ∀ p : A × B, evA p.1 * evB p.2 = 0 → σ *ᵥ Pi.single p 1 = 0 := by
    intro ⟨a, b⟩ hab
    have hdiag_nonneg : ∀ p : A × B, 0 ≤ (σ p p).re := fun p => by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ_psd).2 (Pi.single p 1)
      have hval : star (Pi.single p (1 : ℂ)) ⬝ᵥ (σ *ᵥ Pi.single p 1) = σ p p := by
        simp [dotProduct, mulVec, Pi.single_apply]
      rw [hval] at h
      exact (Complex.nonneg_iff.mp h).1
    have hσ_ab_re : (σ (a, b) (a, b)).re = 0 := by
      rcases mul_eq_zero.mp hab with ha | hb
      · have hsum : ∑ b' : B, (σ (a, b') (a, b')).re = 0 := by
          have := congrArg Complex.re (congrFun (congrFun hσ_ptrR a) a)
          rw [Cslib.Quantum.partialTraceRight_apply, Complex.re_sum, diagonal_apply_eq,
            Complex.ofReal_re, ha] at this
          exact this
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hdiag_nonneg (a, b')).mp hsum b
          (Finset.mem_univ b)
      · have hsum : ∑ a' : A, (σ (a', b) (a', b)).re = 0 := by
          have := congrArg Complex.re (congrFun (congrFun hσ_ptrL b) b)
          rw [Cslib.Quantum.partialTraceLeft_apply, Complex.re_sum, diagonal_apply_eq,
            Complex.ofReal_re, hb] at this
          exact this
        exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hdiag_nonneg (a', b)).mp hsum a
          (Finset.mem_univ a)
    have hsqrt_zero : CFC.sqrt σ *ᵥ Pi.single (a, b) 1 = 0 := by
      have hSpos : (CFC.sqrt σ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hSsq : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ_psd.nonneg
      have hdot : (WithLp.toLp 2 (CFC.sqrt σ *ᵥ Pi.single (a, b) 1)).ofLp ⬝ᵥ
          star (WithLp.toLp 2 (CFC.sqrt σ *ᵥ Pi.single (a, b) 1)).ofLp = σ (a, b) (a, b) := by
        conv_rhs => rw [← hSsq]
        simp only [dotProduct, mulVec, Pi.star_apply, Pi.single_apply, Matrix.mul_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine sum_congr rfl fun p _ => ?_
        have hsh : star (CFC.sqrt σ p (a, b)) = CFC.sqrt σ (a, b) p := by
          simpa only [conjTranspose_apply] using congrFun (congrFun hSpos.isHermitian.eq (a, b)) p
        rw [hsh, mul_comm]
      have hnorm0 : ‖WithLp.toLp 2 (CFC.sqrt σ *ᵥ Pi.single (a, b) 1)‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct]
        exact hσ_ab_re ▸ congrArg Complex.re hdot
      have hnorm : WithLp.toLp 2 (CFC.sqrt σ *ᵥ Pi.single (a, b) 1) = 0 := by
        rw [← norm_eq_zero]
        nlinarith [norm_nonneg (WithLp.toLp 2 (CFC.sqrt σ *ᵥ Pi.single (a, b) 1))]
      ext p; exact congrArg (fun v : EuclideanSpace ℂ (A × B) => v.ofLp p) hnorm
    have hSsq : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ_psd.nonneg
    rw [← hSsq, ← Matrix.mulVec_mulVec, hsqrt_zero, Matrix.mulVec_zero]
  -- Now verify `SupportLE ρ (ρ_A ⊗ ρ_B)` directly from the definition!
  intro x hx
  have hprod_spec : Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ =
      V * (diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ)) * Vᴴ := by
    rw [hspecA, hspecB]
    have hdiagkr : (diagonal fun a => (evA a : ℂ)) ⊗ₖ (diagonal fun b => (evB b : ℂ)) =
        diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂
      · subst h1; subst h2; simp
      · simp [h2]
      · simp [h1]
      · simp [h1]
    rw [← hdiagkr, conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  let y : A × B → ℂ := Vᴴ *ᵥ x
  have hy_zero : ∀ p : A × B, evA p.1 * evB p.2 ≠ 0 → y p = 0 := by
    intro p hp
    have hVy : (diagonal fun q : A × B => ((evA q.1 * evB q.2 : ℝ) : ℂ)) *ᵥ y = 0 := by
      have h1 : Vᴴ *ᵥ ((Cslib.Quantum.partialTraceRight ρ ⊗ₖ
          Cslib.Quantum.partialTraceLeft ρ) *ᵥ x) = 0 := by rw [hx, Matrix.mulVec_zero]
      rw [hprod_spec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV,
        Matrix.one_mul] at h1
      rw [← Matrix.mulVec_mulVec] at h1
      exact h1
    have hentry := congrFun hVy p
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hentry
    exact hentry.resolve_left (Complex.ofReal_ne_zero.mpr hp)
  have hσy : σ *ᵥ y = 0 := by
    have hy_decomp : y = ∑ p : A × B, y p • Pi.single p (1 : ℂ) := by
      ext q; simp [Pi.single_apply]
    rw [hy_decomp, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.mulVec_smul]
    by_cases hp : evA p.1 * evB p.2 = 0
    · rw [hσ_diag_zero p hp, smul_zero]
    · rw [hy_zero p hp, zero_smul]
  have hρx : ρ *ᵥ x = V *ᵥ (σ *ᵥ y) := by
    simp only [σ, y, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hV_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV_mul, Matrix.mul_one]
  rw [hρx, hσy, Matrix.mulVec_zero]

private theorem cfc_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  classical
  let D : Matrix ι ι ℂ := diagonal fun i => (d i : ℂ)
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  let T : Set ℝ := spectrum ℝ D ∪ Set.range d
  have hT : T.Finite := D.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hc : cfc f D = Polynomial.aeval D P := by
    rw [← cfc_polynomial P D hD.isSelfAdjoint]
    exact cfc_congr fun r hr => (hp r (Or.inl hr)).symm
  have haeval (Q : Polynomial ℝ) :
      Polynomial.aeval D Q = diagonal fun i => ((Q.eval (d i) : ℝ) : ℂ) := by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, ihp, ihq]
      ext i j
      by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, Polynomial.eval_monomial,
          Complex.real_smul]
      · simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, hij]
  rw [hc, haeval P]
  congr 1; funext i
  exact congrArg Complex.ofReal (hp (d i) (Or.inr ⟨i, rfl⟩))

/-- **Mutual information equals quantum relative entropy**:
`Real.log 2 * I(A:B)_ρ = D(ρ_{AB} ‖ ρ_A ⊗ ρ_B)`. -/
theorem quantumMutualInfo_eq_relativeEntropy {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ((Real.log 2 * quantumMutualInfo ρ : ℝ) : WithTop ℝ) =
      Cslib.Quantum.relativeEntropy ρ
        (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) := by
  have hs := supportLE_partialTrace_kronecker hρ
  rw [Cslib.Quantum.relativeEntropy_of_supportLE hs]
  congr 1
  -- Compute `relativeEntropyReal ρ (ρ_A ⊗ ρ_B)` directly in the product eigenbasis `UA ⊗ UB`!
  obtain ⟨UA, evA, hUA, hspecA, hevA⟩ :=
    exists_spectral_decomp hρ.partialTraceRight.posSemidef.isHermitian
  obtain ⟨UB, evB, hUB, hspecB, hevB⟩ :=
    exists_spectral_decomp hρ.partialTraceLeft.posSemidef.isHermitian
  have hUA_mul : UA * UAᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_unitaryGroup_iff').mpr hUA)
  have hUB_mul : UB * UBᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_unitaryGroup_iff').mpr hUB)
  let V : Matrix (A × B) (A × B) ℂ := UA ⊗ₖ UB
  have hVV : Vᴴ * V = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA, hUB, one_kronecker_one]
  have hV_mul : V * Vᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA_mul, hUB_mul, one_kronecker_one]
  let σ : Matrix (A × B) (A × B) ℂ := Vᴴ * ρ * V
  have hσ_dm : IsDensityMatrix σ := by
    have h := hρ.conj_isometry (V := Vᴴ) (by simpa only [conjTranspose_conjTranspose] using hV_mul)
    simpa only [conjTranspose_conjTranspose] using h
  have hprod_spec : Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ =
      V * (diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ)) * Vᴴ := by
    rw [hspecA, hspecB]
    have hdiagkr : (diagonal fun a => (evA a : ℂ)) ⊗ₖ (diagonal fun b => (evB b : ℂ)) =
        diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂
      · subst h1; subst h2; simp
      · simp [h2]
      · simp [h1]
      · simp [h1]
    rw [← hdiagkr, conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  -- Use `relativeEntropy_conj_isometry` to conjugate both `ρ` and `ρ_A ⊗ ρ_B` by `Vᴴ`!
  have hre_inv :
      Cslib.Quantum.relativeEntropy ρ
        (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) =
      Cslib.Quantum.relativeEntropy σ
        (diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ)) := by
    have h1 := Cslib.Quantum.relativeEntropy_conj_isometry (V := Vᴴ)
      (by simpa only [conjTranspose_conjTranspose] using hV_mul)
      hρ.posSemidef
      (hρ.partialTraceRight.posSemidef.kronecker hρ.partialTraceLeft.posSemidef)
    have h2 : Vᴴ * (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) * V =
        diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ) := by
      rw [hprod_spec]
      simp only [← Matrix.mul_assoc, hVV, Matrix.one_mul]
      rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
    simp only [conjTranspose_conjTranspose] at h1
    rw [← h1, h2]
  have hs_σ : SupportLE σ (diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ)) := by
    have htop := hre_inv
    rw [Cslib.Quantum.relativeEntropy_of_supportLE hs] at htop
    by_contra hnot
    rw [Cslib.Quantum.relativeEntropy_of_not_supportLE hnot] at htop
    exact WithTop.coe_ne_top htop
  rw [Cslib.Quantum.relativeEntropy_of_supportLE hs,
    Cslib.Quantum.relativeEntropy_of_supportLE hs_σ] at hre_inv
  have hreal_eq : Cslib.Quantum.relativeEntropyReal ρ
      (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) =
      Cslib.Quantum.relativeEntropyReal σ
        (diagonal fun p : A × B => ((evA p.1 * evB p.2 : ℝ) : ℂ)) :=
    WithTop.coe_inj.mp hre_inv
  rw [hreal_eq]
  -- Now unfold `relativeEntropyReal` on `(σ, diagonal (evA * evB))`!
  unfold Cslib.Quantum.relativeEntropyReal
  rw [cfc_diagonal_real (ι := A × B) Real.log (fun p => evA p.1 * evB p.2)]
  -- Split `-(σ * cfc log σ).trace.re` = `Real.log 2 * S(ρ)`!
  have hSρ : (σ * cfc Real.log σ).trace.re = -Real.log 2 * Cslib.Quantum.vonNeumannEntropy ρ := by
    have hSσ : Cslib.Quantum.vonNeumannEntropy σ = Cslib.Quantum.vonNeumannEntropy ρ := by
      simpa only [σ, conjTranspose_conjTranspose] using
        Cslib.Quantum.vonNeumannEntropy_conj_isometry (V := Vᴴ)
          (by simpa only [conjTranspose_conjTranspose] using hV_mul)
          hρ.posSemidef.isHermitian
    rw [← hSσ]
    unfold Cslib.Quantum.vonNeumannEntropy
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
  -- Compute `(σ * diagonal (log (evA * evB))).trace.re` using the marginals of `σ`!
  have hdiag_nonneg : ∀ p : A × B, 0 ≤ (σ p p).re := fun p => by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ_dm.posSemidef).2 (Pi.single p 1)
    have hval : star (Pi.single p (1 : ℂ)) ⬝ᵥ (σ *ᵥ Pi.single p 1) = σ p p := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hval] at h
    exact (Complex.nonneg_iff.mp h).1
  have hσ_ptrR : ∀ a : A, ∑ b : B, (σ (a, b) (a, b)).re = evA a := by
    intro a
    have h1 : Cslib.Quantum.partialTraceRight σ = diagonal fun a => (evA a : ℂ) := by
      rw [show Cslib.Quantum.partialTraceRight σ = UAᴴ * Cslib.Quantum.partialTraceRight ρ * UA from
        partialTraceRight_conj_kronecker UA UB hUB_mul ρ, hspecA]
      simp only [← Matrix.mul_assoc, hUA, Matrix.one_mul]
      rw [Matrix.mul_assoc, hUA, Matrix.mul_one]
    have h := congrArg Complex.re (congrFun (congrFun h1 a) a)
    simpa only [Cslib.Quantum.partialTraceRight_apply, Complex.re_sum, diagonal_apply_eq,
      Complex.ofReal_re] using h
  have hσ_ptrL : ∀ b : B, ∑ a : A, (σ (a, b) (a, b)).re = evB b := by
    intro b
    have h1 : Cslib.Quantum.partialTraceLeft σ = diagonal fun b => (evB b : ℂ) := by
      rw [show Cslib.Quantum.partialTraceLeft σ = UBᴴ * Cslib.Quantum.partialTraceLeft ρ * UB from
        partialTraceLeft_conj_kronecker UA UB hUA_mul ρ, hspecB]
      simp only [← Matrix.mul_assoc, hUB, Matrix.one_mul]
      rw [Matrix.mul_assoc, hUB, Matrix.mul_one]
    have h := congrArg Complex.re (congrFun (congrFun h1 b) b)
    simpa only [Cslib.Quantum.partialTraceLeft_apply, Complex.re_sum, diagonal_apply_eq,
      Complex.ofReal_re] using h
  have htr_log :
      (σ * diagonal fun p : A × B => (Real.log (evA p.1 * evB p.2) : ℂ)).trace.re =
      -Real.log 2 * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) -
        Real.log 2 * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) := by
    have htr_re :
        (σ * diagonal fun p : A × B => (Real.log (evA p.1 * evB p.2) : ℂ)).trace.re =
        ∑ p : A × B, (σ p p).re * Real.log (evA p.1 * evB p.2) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [htr_re]
    have hterm : ∀ p : A × B,
        (σ p p).re * Real.log (evA p.1 * evB p.2) =
        (σ p p).re * Real.log (evA p.1) + (σ p p).re * Real.log (evB p.2) := by
      intro ⟨a, b⟩
      by_cases ha : evA a = 0
      · have h0 : (σ (a, b) (a, b)).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hdiag_nonneg (a, b')).mp
            (by rw [hσ_ptrR a, ha]) b (Finset.mem_univ b)
        simp [h0]
      · by_cases hb : evB b = 0
        · have h0 : (σ (a, b) (a, b)).re = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hdiag_nonneg (a', b)).mp
              (by rw [hσ_ptrL b, hb]) a (Finset.mem_univ a)
          simp [h0]
        · rw [Real.log_mul ha hb]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hA_sum : ∑ p : A × B, (σ p p).re * Real.log (evA p.1) =
        -Real.log 2 * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, hσ_ptrR]
      rw [hspecA, Cslib.Quantum.vonNeumannEntropy_conj_isometry hUA
        (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext a; simp)),
        Cslib.Quantum.vonNeumannEntropy_diagonal]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun a _ => by rw [Real.negMulLog]; ring
    have hB_sum : ∑ p : A × B, (σ p p).re * Real.log (evB p.2) =
        -Real.log 2 * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) := by
      rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.sum_mul, hσ_ptrL]
      rw [hspecB, Cslib.Quantum.vonNeumannEntropy_conj_isometry hUB
        (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext b; simp)),
        Cslib.Quantum.vonNeumannEntropy_diagonal]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun b _ => by rw [Real.negMulLog]; ring
    rw [hA_sum, hB_sum]
    ring
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hSρ, htr_log]
  unfold quantumMutualInfo
  ring

/-- Quantum mutual information is nonnegative. -/
theorem quantumMutualInfo_nonneg {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ quantumMutualInfo ρ := by
  have hsub := Cslib.Quantum.vonNeumannEntropy_subadditivity hρ
  unfold quantumMutualInfo
  linarith

/-- **Zero quantum mutual information characterizes product states**:
`I(A:B)_ρ = 0 ↔ ρ = ρ_A ⊗ ρ_B`. -/
theorem quantumMutualInfo_eq_zero_iff {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    quantumMutualInfo ρ = 0 ↔
      ρ = Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ := by
  constructor
  · intro h0
    have hre := quantumMutualInfo_eq_relativeEntropy hρ
    rw [h0, mul_zero] at hre
    have hprod_dm : IsDensityMatrix
        (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) :=
      ⟨hρ.partialTraceRight.posSemidef.kronecker hρ.partialTraceLeft.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.partialTraceRight.trace_eq_one,
          hρ.partialTraceLeft.trace_eq_one, mul_one]⟩
    have hfid := Cslib.Quantum.two_mul_one_sub_rootFidelity_le_relativeEntropy hρ hprod_dm
    rw [← hre] at hfid
    have hfid_ge : 1 ≤ rootFidelity ρ
        (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) := by
      have hle : (2 * (1 - rootFidelity ρ
          (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ)) : ℝ) ≤ 0 :=
        WithTop.coe_le_coe.mp hfid
      linarith
    have htd := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hprod_dm
    have hsq : 1 - rootFidelity ρ
        (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) ^ 2 ≤ 0 := by
      nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hsq] at htd
    have htn0 : (ρ - (Cslib.Quantum.partialTraceRight ρ ⊗ₖ
        Cslib.Quantum.partialTraceLeft ρ)).traceNorm = 0 := by
      have hnn := traceNorm_nonneg (ρ - (Cslib.Quantum.partialTraceRight ρ ⊗ₖ
        Cslib.Quantum.partialTraceLeft ρ))
      unfold traceDistance at htd
      linarith
    exact sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp htn0)
  · intro hprod
    unfold quantumMutualInfo
    conv_lhs => arg 2; rw [hprod]
    rw [Cslib.Quantum.vonNeumannEntropy_kronecker hρ.partialTraceRight hρ.partialTraceLeft]
    ring

/-- **Data processing inequality for quantum mutual information**: applying a local quantum
channel `id_A ⊗ Φ` cannot increase `I(A:B)`. -/
theorem quantumMutualInfo_idTensor_le (Φ : QuantumChannel B C)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    quantumMutualInfo ((Φ.idTensor A).apply ρ) ≤ quantumMutualInfo ρ := by
  have hσ : IsDensityMatrix ((Φ.idTensor A).apply ρ) := (Φ.idTensor A).isDensityMatrix_apply hρ
  have hA : Cslib.Quantum.partialTraceRight ((Φ.idTensor A).apply ρ) =
      Cslib.Quantum.partialTraceRight ρ :=
    QuantumChannel.partialTraceRight_apply_idTensor A Φ ρ
  have hB : Cslib.Quantum.partialTraceLeft ((Φ.idTensor A).apply ρ) =
      Φ.apply (Cslib.Quantum.partialTraceLeft ρ) := by
    ext c₁ c₂
    rw [Cslib.Quantum.partialTraceLeft_apply, apply_idTensor_eq, apply_eq]
    simp_rw [Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Cslib.Quantum.partialTraceLeft_apply, Fintype.sum_prod_type]
    have hstep : ∀ a : A,
        (∑ y : A, ∑ b₂ : B, (∑ x : A, ∑ b₁ : B,
          ((if a = x then 1 else 0) * Φ.kraus k c₁ b₁) * ρ (x, b₁) (y, b₂)) *
          star ((if a = y then 1 else 0) * Φ.kraus k c₂ b₂)) =
        ∑ b₂ : B, ∑ b₁ : B, Φ.kraus k c₁ b₁ * ρ (a, b₁) (a, b₂) * star (Φ.kraus k c₂ b₂) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]
        refine sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
        · intro x _ hx; simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro y _ hy; simp [Ne.symm hy]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hstep]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_comm]
  have hprod_map :
      Cslib.Quantum.partialTraceRight ((Φ.idTensor A).apply ρ) ⊗ₖ
        Cslib.Quantum.partialTraceLeft ((Φ.idTensor A).apply ρ) =
      (Φ.idTensor A).apply
        (Cslib.Quantum.partialTraceRight ρ ⊗ₖ Cslib.Quantum.partialTraceLeft ρ) := by
    rw [hA, hB, apply_idTensor_kronecker]
  have hdp := Cslib.Quantum.relativeEntropy_kraus_le Finset.univ (Φ.idTensor A).kraus
    (Φ.idTensor A).tracePreserving hρ.posSemidef
    (hρ.partialTraceRight.posSemidef.kronecker hρ.partialTraceLeft.posSemidef)
  rw [← apply_eq, ← apply_eq] at hdp
  rw [← hprod_map, ← quantumMutualInfo_eq_relativeEntropy hσ,
    ← quantumMutualInfo_eq_relativeEntropy hρ] at hdp
  have hle : Real.log 2 * quantumMutualInfo ((Φ.idTensor A).apply ρ) ≤
      Real.log 2 * quantumMutualInfo ρ := WithTop.coe_le_coe.mp hdp
  exact le_of_mul_le_mul_left hle (Real.log_pos one_lt_two)

/-- Mutual information of the maximally entangled state `Ψ⁺` on `Q × Q` equals `2 log₂ |Q|`. -/
theorem quantumMutualInfo_maxEntangled {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    quantumMutualInfo (pureState (maxEntangled Q)) = 2 * Real.logb 2 (Fintype.card Q) := by
  unfold quantumMutualInfo
  rw [Cslib.Quantum.partialTraceRight_pureState_maxEntangled,
    Cslib.Quantum.partialTraceLeft_pureState_maxEntangled,
    Cslib.Quantum.vonNeumannEntropy_maximallyMixed,
    Cslib.Quantum.vonNeumannEntropy_pureState norm_maxEntangled]
  ring

/-- **Tripartite mutual-information monogamy bound** (used in Lemma 3):
for any density matrix `ρ` on `R × (M × M')`, `I(R : M) + I(R : M') ≤ 2 S(R)`. -/
theorem quantumMutualInfo_add_le_two_mul_entropy {R M M' : Type*}
    [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M']
    {ρ : Matrix (R × (M × M')) (R × (M × M')) ℂ} (hρ : IsDensityMatrix ρ) :
    let ρRM : Matrix (R × M) (R × M) ℂ :=
      Cslib.Quantum.partialTraceRight
        (reindex (Equiv.prodAssoc R M M').symm (Equiv.prodAssoc R M M').symm ρ)
    let ρRM' : Matrix (R × M') (R × M') ℂ :=
      Cslib.Quantum.partialTraceRight
        (reindex (Equiv.prodAssoc R M' M).symm (Equiv.prodAssoc R M' M).symm
          (reindex (Equiv.prodCongr (Equiv.refl R) (Equiv.prodComm M M'))
            (Equiv.prodCongr (Equiv.refl R) (Equiv.prodComm M M')) ρ))
    quantumMutualInfo ρRM + quantumMutualInfo ρRM' ≤
      2 * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) := by
  intro ρRM ρRM'
  -- Purify `ρ` to `Ψ` on `(R × (M × M')) × E` where `E = R × (M × M')`.
  let E := R × (M × M')
  let S : Matrix E E ℂ := CFC.sqrt ρ
  have hSpos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSsq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  let Ψ : EuclideanSpace ℂ (E × E) := WithLp.toLp 2 fun p => S p.1 p.2
  have hΨ_ptr : Cslib.Quantum.partialTraceRight (pureState Ψ) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients, show coefficients Ψ = S from rfl,
      hSpos.isHermitian.eq, hSsq]
  have hΨ_norm : ‖Ψ‖ = 1 := by
    have htr : (pureState Ψ).trace = 1 := by
      rw [← Cslib.Quantum.trace_partialTraceRight, hΨ_ptr, hρ.trace_eq_one]
    rw [trace_pureState] at htr
    have hre : ‖Ψ‖ ^ 2 = 1 := by
      simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re htr
    nlinarith [norm_nonneg Ψ]
  -- Apply SSA to the reduced state `σ` on `(R × M) × E` obtained by tracing out `M'` from `Ψ`!
  let e1 : (E × E) ≃ (((R × M) × E) × M') :=
    { toFun := fun ⟨⟨r, ⟨m, m'⟩⟩, e⟩ => ⟨⟨⟨r, m⟩, e⟩, m'⟩
      invFun := fun ⟨⟨⟨r, m⟩, e⟩, m'⟩ => ⟨⟨r, ⟨m, m'⟩⟩, e⟩
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  let Ψ1 : EuclideanSpace ℂ (((R × M) × E) × M') := WithLp.toLp 2 fun p => Ψ.ofLp (e1.symm p)
  let σ : Matrix ((R × M) × E) ((R × M) × E) ℂ :=
    Cslib.Quantum.partialTraceRight (pureState Ψ1)
  have hσ_psd : σ.PosSemidef := posSemidef_partialTraceRight (posSemidef_pureState Ψ1)
  have hssa := hσ_psd.vonNeumannEntropy_strong_subadditivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Convert SSA to bits: `S(RME) + S(M) ≤ S(RM) + S(ME)`.
  have hssa_bits :
      Cslib.Quantum.vonNeumannEntropy σ +
        Cslib.Quantum.vonNeumannEntropy
          (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight σ)) ≤
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight σ) +
        Cslib.Quantum.vonNeumannEntropy
          (Cslib.Quantum.partialTraceLeft
            (reindex (Equiv.prodAssoc R M E) (Equiv.prodAssoc R M E) σ)) := by
    have hre_pos : (reindex (Equiv.prodAssoc R M E) (Equiv.prodAssoc R M E) σ).PosSemidef := by
      simpa only [reindex_apply] using hσ_psd.submatrix (Equiv.prodAssoc R M E).symm
    rw [vonNeumannEntropy_eq_tauCeti hσ_psd.isHermitian,
      vonNeumannEntropy_eq_tauCeti
        (posSemidef_partialTraceLeft (posSemidef_partialTraceRight hσ_psd)).isHermitian,
      vonNeumannEntropy_eq_tauCeti (posSemidef_partialTraceRight hσ_psd).isHermitian,
      vonNeumannEntropy_eq_tauCeti (posSemidef_partialTraceLeft hre_pos).isHermitian,
      ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    simpa only [partialTraceLeft_eq_matrix, partialTraceRight_eq_matrix] using hssa
  -- Identify the 4 terms of `hssa_bits`:
  -- 1. `S(RME) = S(M')` by purity of `Ψ1`!
  have hterm1 : Cslib.Quantum.vonNeumannEntropy σ =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρRM') := by
    rw [show σ = Cslib.Quantum.partialTraceRight (pureState Ψ1) from rfl,
      Cslib.Quantum.vonNeumannEntropy_partialTrace_pureState_eq Ψ1]
    congr 1
    ext m₁' m₂'
    simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
      reindex_apply, submatrix_apply, pureState_apply, Ψ1, e1, Equiv.coe_fn_symm_mk,
      Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.prodComm_symm, Prod.map_apply, Equiv.refl_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.sum_prod_type, ρRM']
    rw [← hΨ_ptr]
    simp only [Cslib.Quantum.partialTraceRight_apply, pureState_apply]
  -- 2. `partialTraceRight σ = ρRM`!
  have hterm2 : Cslib.Quantum.partialTraceRight σ = ρRM := by
    ext ⟨r₁, m₁⟩ ⟨r₂, m₂⟩
    simp only [σ, ρRM, Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
      pureState_apply, Ψ1, e1, Equiv.coe_fn_symm_mk]
    rw [← hΨ_ptr]
    simp only [Cslib.Quantum.partialTraceRight_apply, pureState_apply]
    exact Finset.sum_comm
  -- 3. `S(ME) = S(RM')` by purity of `Ψ` grouped as `(R × M') × (M × E)`!
  have hterm3 : Cslib.Quantum.vonNeumannEntropy
      (Cslib.Quantum.partialTraceLeft
        (reindex (Equiv.prodAssoc R M E) (Equiv.prodAssoc R M E) σ)) =
      Cslib.Quantum.vonNeumannEntropy ρRM' := by
    let e2 : (E × E) ≃ ((R × M') × (M × E)) :=
      { toFun := fun ⟨⟨r, ⟨m, m'⟩⟩, e⟩ => ⟨⟨r, m'⟩, ⟨m, e⟩⟩
        invFun := fun ⟨⟨r, m'⟩, ⟨m, e⟩⟩ => ⟨⟨r, ⟨m, m'⟩⟩, e⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    let Ψ2 : EuclideanSpace ℂ ((R × M') × (M × E)) := WithLp.toLp 2 fun p => Ψ.ofLp (e2.symm p)
    have hL : Cslib.Quantum.partialTraceLeft
        (reindex (Equiv.prodAssoc R M E) (Equiv.prodAssoc R M E) σ) =
        Cslib.Quantum.partialTraceLeft (pureState Ψ2) := by
      ext ⟨m₁, e₁⟩ ⟨m₂, e₂⟩
      simp only [σ, Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        reindex_apply, submatrix_apply, Equiv.prodAssoc_symm_apply, pureState_apply, Ψ1, Ψ2,
        e1, e2, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    have hR : Cslib.Quantum.partialTraceRight (pureState Ψ2) = ρRM' := by
      ext ⟨r₁, m₁'⟩ ⟨r₂, m₂'⟩
      simp only [ρRM', Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
        Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Equiv.refl_symm, Equiv.prodComm_symm, Prod.map_apply, Equiv.refl_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, pureState_apply, Ψ2, e2, Equiv.coe_fn_symm_mk,
        Fintype.sum_prod_type]
      rw [← hΨ_ptr]
      simp only [Cslib.Quantum.partialTraceRight_apply, pureState_apply]
    rw [hL, ← Cslib.Quantum.vonNeumannEntropy_partialTrace_pureState_eq Ψ2, hR]
  -- 4. Marginals of `ρRM` and `ρRM'` on `R` both equal `partialTraceRight ρ`!
  have hR1 : Cslib.Quantum.partialTraceRight ρRM = Cslib.Quantum.partialTraceRight ρ := by
    ext r₁ r₂
    simp [ρRM, Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
      Fintype.sum_prod_type]
  have hR2 : Cslib.Quantum.partialTraceRight ρRM' = Cslib.Quantum.partialTraceRight ρ := by
    ext r₁ r₂
    simp only [ρRM', Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.prodComm_symm, Prod.map_apply, Equiv.refl_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hterm1, hterm2, hterm3] at hssa_bits
  unfold quantumMutualInfo
  rw [hR1, hR2]
  linarith

end MutualInformation

/-- **Appendix A mutual-information inequality** (`I(Q : A R) ≤ I(Q : A) + 2 S(R)`):
proved directly from subadditivity and Araki–Lieb. -/
theorem quantumMutualInfo_prod_le_add_two_mul_entropy {Q A R : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    {ρ : Matrix (Q × (A × R)) (Q × (A × R)) ℂ} (hρ : IsDensityMatrix ρ) :
    let ρQA : Matrix (Q × A) (Q × A) ℂ :=
      Cslib.Quantum.partialTraceRight
        (reindex (Equiv.prodAssoc Q A R).symm (Equiv.prodAssoc Q A R).symm ρ)
    let ρR : Matrix R R ℂ :=
      Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceLeft ρ)
    quantumMutualInfo ρ ≤ quantumMutualInfo ρQA + 2 * Cslib.Quantum.vonNeumannEntropy ρR := by
  intro ρQA ρR
  have hR_eq : Cslib.Quantum.partialTraceRight ρQA = Cslib.Quantum.partialTraceRight ρ := by
    ext q₁ q₂
    simp [ρQA, Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
      Fintype.sum_prod_type]
  have hA_eq : Cslib.Quantum.partialTraceLeft ρQA =
      Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceLeft ρ) := by
    ext a₁ a₂
    simp only [ρQA, Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
      reindex_apply, submatrix_apply]
    exact Finset.sum_comm
  -- Subadditivity on `A × R`: `S(AR) ≤ S(A) + S(R)`.
  have hsub := Cslib.Quantum.vonNeumannEntropy_subadditivity hρ.partialTraceLeft
  -- Araki–Lieb on `(Q × A) × R`: `S(QA) - S(R) ≤ S(QAR)`.
  let ρ_assoc : Matrix ((Q × A) × R) ((Q × A) × R) ℂ :=
    reindex (Equiv.prodAssoc Q A R).symm (Equiv.prodAssoc Q A R).symm ρ
  have hρ_assoc_dm : IsDensityMatrix ρ_assoc := by
    dsimp only [ρ_assoc]
    rw [← QuantumChannel.apply_ofEquiv (Equiv.prodAssoc Q A R).symm ρ]
    exact (QuantumChannel.ofEquiv _).isDensityMatrix_apply hρ
  have hρ_comm_dm : IsDensityMatrix
      (reindex (Equiv.prodComm (Q × A) R) (Equiv.prodComm (Q × A) R) ρ_assoc) := by
    rw [← QuantumChannel.apply_ofEquiv (Equiv.prodComm (Q × A) R) ρ_assoc]
    exact (QuantumChannel.ofEquiv _).isDensityMatrix_apply hρ_assoc_dm
  have haraki := Cslib.Quantum.vonNeumannEntropy_arakiLieb hρ_comm_dm
  have hS_comm : Cslib.Quantum.vonNeumannEntropy
      (reindex (Equiv.prodComm (Q × A) R) (Equiv.prodComm (Q × A) R) ρ_assoc) =
      Cslib.Quantum.vonNeumannEntropy ρ := by
    rw [vonNeumannEntropy_reindex _ hρ_assoc_dm.posSemidef.isHermitian,
      vonNeumannEntropy_reindex _ hρ.posSemidef.isHermitian]
  have hL_comm : Cslib.Quantum.partialTraceLeft
      (reindex (Equiv.prodComm (Q × A) R) (Equiv.prodComm (Q × A) R) ρ_assoc) = ρQA := by
    ext ⟨q₁, a₁⟩ ⟨q₂, a₂⟩
    simp [ρQA, ρ_assoc, Cslib.Quantum.partialTraceLeft_apply,
      Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply]
  have hR_comm : Cslib.Quantum.partialTraceRight
      (reindex (Equiv.prodComm (Q × A) R) (Equiv.prodComm (Q × A) R) ρ_assoc) = ρR := by
    ext r₁ r₂
    simp only [ρR, ρ_assoc, Cslib.Quantum.partialTraceLeft_apply,
      Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.symm_symm,
      Equiv.prodAssoc_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hS_comm, hL_comm, hR_comm] at haraki
  unfold quantumMutualInfo
  rw [hR_eq, hA_eq]
  change _ ≤ _ + 2 * Cslib.Quantum.vonNeumannEntropy
    (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceLeft ρ))
  linarith

end Papers.arxiv_2402_18647
