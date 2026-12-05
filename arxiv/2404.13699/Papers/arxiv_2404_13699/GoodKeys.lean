module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.Defs
import Papers.arxiv_2404_13699.QuantumGadgets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good-Key Cardinality Bound and Affine Hash Isolation

This module establishes the first half of Section 5 (`sec:exp_IVOWSG_EFI`, `main.tex:1335`):

1. **Lemma 4 (`lem:1`, `main.tex:1340`)**: `goodKeys_card_bound` proves that for a
   `δ`-exponentially-secure IV-OWSG, a polynomial `p` satisfying `2 ≤ p(λ)` eventually, and `r(λ)`
   with `δ(λ) + r(λ) ≥ C · λ` for some `C > 1`, the set
   `G_k = {k' : Pr[⊤ ← Ver(k', φ_k)] ≥ 1 - 1 / p(λ)}` satisfies `k ∈ G_k` and `|G_k| ≤ 2^{r(λ)}`
   with overwhelming probability `1 - negl(λ)`.
2. **Sharpness counterexample**: `goodKeys_card_bound_false_of_p_eq_one` proves that the condition
   `2 ≤ p(λ)` is strictly necessary: when `p(λ) = 1`, the threshold `1 - 1 / p(λ) = 0` holds for
   every key, so `|G_k| = 2^λ` and `Pr[|G_k| ≤ 2^{r(λ)}] = 0` whenever `r(λ) < λ`.
3. **Affine pairwise independent hashing (`main.tex:1415–1425`)**: `flatAffineHash` wraps
   `Cslib.BitString.LinearHash.affineHash` on flat bitstrings, and `flatAffineHash_unique_prob_ge`
   gives the isolation probability lower bound `1 - (|S| - 1) / 2^m`.

## Main definitions

* `Papers.arxiv_2404_13699.IVOWSG.goodKeys`: the set `G_k(λ)` of keys accepted by `Ver(·, φ_k)`
  with probability at least `1 - 1 / p(λ)`.
* `Papers.arxiv_2404_13699.flatAffineHash`: flat-seed wrapper for
  `Cslib.BitString.LinearHash.affineHash`.

## Main results

* `Papers.arxiv_2404_13699.goodKeys_card_bound`: Lemma 4 (`lem:1`, `main.tex:1340`).
* `Papers.arxiv_2404_13699.goodKeys_card_bound_false_of_p_eq_one`: disproof at `p ≡ 1`.
* `Papers.arxiv_2404_13699.flatAffineHash_unique_prob_ge`: collision-free probability lower
  bound `1 - (|S| - 1) / 2^m`.
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder MatrixOrder

/-! ### Lemma 4 (`lem:1`, `main.tex:1340`): Good-Key Set Cardinality Bound -/

/-- Good-key set `G_k(λ) = {k' ∈ {0,1}^λ : Pr[⊤ ← Ver(k', φ_k)] ≥ 1 - 1 / p(λ)}` from Lemma 4
(`lem:1`, `main.tex:1344`). -/
noncomputable def IVOWSG.goodKeys (G : IVOWSG) (p : ℕ → ℕ) (n : ℕ) (k : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  @Finset.filter _ (fun k' => 1 - 1 / (p n : ℝ) ≤ G.verProb n k' k) (Classical.decPred _)
    Finset.univ

theorem IVOWSG.mem_goodKeys_iff (G : IVOWSG) (p : ℕ → ℕ) (n : ℕ) (k k' : Fin n → Bool) :
    k' ∈ G.goodKeys p n k ↔ 1 - 1 / (p n : ℝ) ≤ G.verProb n k' k := by
  simp [IVOWSG.goodKeys]

theorem IVOWSG.verProb_nonneg (G : IVOWSG) (n : ℕ) (k' k : Fin n → Bool) :
    0 ≤ G.verProb n k' k := by
  rw [IVOWSG.verProb_eq]
  exact (G.ver n k').densityProb_nonneg (G.isDensityMatrix_state n k).posSemidef true

theorem IVOWSG.verProb_le_one (G : IVOWSG) (n : ℕ) (k' k : Fin n → Bool) :
    G.verProb n k' k ≤ 1 := by
  have hsum : ∑ b : Bool, (G.ver n k').densityProb (G.state n k) b = 1 := by
    rw [(G.ver n k').sum_densityProb, (G.isDensityMatrix_state n k).trace_eq_one, Complex.one_re]
  have hle := Finset.single_le_sum (f := fun b => (G.ver n k').densityProb (G.state n k) b)
    (fun b _ => (G.ver n k').densityProb_nonneg (G.isDensityMatrix_state n k).posSemidef b)
    (Finset.mem_univ true)
  linarith [G.verProb_eq n k' k]

/-- Trivial `t = 0` non-uniform QPT adversary that ignores its input and outputs a uniformly random
key `k' ← {0,1}^n` via a Hadamard layer on `n` ancilla qubits. -/
private noncomputable abbrev uniformKeyAdversary (G : IVOWSG) :
    NonUniformQPTKeyAdversary (fun n => 0 * G.stateWires n) id where
  adviceWires := fun _ => 0
  ancWires := fun n => n
  adviceWires_poly := PolynomiallyBounded.const 0
  ancWires_poly := PolynomiallyBounded.id
  gates := fun n => hadamardLayer 0 n
  gates_poly := by
    have hpoly : PolynomiallyBounded (fun n => n) := PolynomiallyBounded.id
    exact hpoly.mono (Filter.Eventually.of_forall fun n => by
      change (hadamardLayer 0 n).length ≤ n
      rw [length_hadamardLayer])
  wellFormed := fun n g hg => wellFormed_hadamardLayer (N := 0 * G.stateWires n + (0 + n))
    (by simp) g hg
  advice := fun _ => ket (fun _ => false)
  norm_advice := fun _ => norm_ket _
  out_le := fun n => by simp

private lemma uniformKeyAdversary_outputProb (G : IVOWSG) (n : ℕ) (k k' : Fin n → Bool) :
    (uniformKeyAdversary G).outputProb n (G.tensorState (fun _ => 0) n k) k' = (1 / 2 : ℝ) ^ n := by
  let A := uniformKeyAdversary G
  let ρ := G.tensorState (fun _ => 0) n k
  have hρ_dm : IsDensityMatrix ρ := G.isDensityMatrix_tensorState (fun _ => 0) n k
  have hρ_one : ρ = pureState (ket (fun _ : Fin (0 * G.stateWires n) => false)) := by
    ext x y
    have hx : x = fun _ => false := funext fun i => Fin.elim0 (by simpa using i)
    have hy : y = fun _ => false := funext fun i => Fin.elim0 (by simpa using i)
    subst hx hy
    have htr : ρ.trace = 1 := hρ_dm.trace_eq_one
    have htr' : ρ.trace = ρ (fun _ => false) (fun _ => false) := by
      rw [Matrix.trace, Finset.sum_eq_single (fun _ => false)
        (fun x _ hx => (hx (funext fun i => Fin.elim0 (by simpa using i))).elim) (by simp),
        Matrix.diag_apply]
    rw [← htr', htr, pureState_apply, ket_apply]
    simp
  rw [NonUniformQPTKeyAdversary.outputProb_eq_outputState, NonUniformQPTAdversary.outputState_eq]
  change (measPrefixPOVM _ _ _).densityProb (A.execIsometry n * ρ * (A.execIsometry n)ᴴ) k' = _
  rw [hρ_one]
  have htot : A.totalWires n = n := by
    change 0 * G.stateWires n + (0 + n) = n
    omega
  have hVpure :
      A.execIsometry n * pureState (ket (fun _ : Fin (0 * G.stateWires n) => false)) *
        (A.execIsometry n)ᴴ =
      pureState (QGateCode.eval (A.totalWires n) (A.gates n) (ket (fun _ => false))) := by
    have hmul : WithLp.toLp 2 (A.execIsometry n *ᵥ
          (ket (fun _ : Fin (0 * G.stateWires n) => false)).ofLp) =
        QGateCode.eval (A.totalWires n) (A.gates n) (ket (fun _ => false)) := by
      have hin : WithLp.toLp 2 ((reindexMatrix
          (splitBitsEquiv (0 * G.stateWires n) (A.adviceWires n + A.ancWires n)).symm *
          appendPureIsometry (A.auxState n)) *ᵥ
          (ket (fun _ : Fin (0 * G.stateWires n) => false)).ofLp) =
          ket (fun _ : Fin (A.totalWires n) => false) := by
        ext x
        rw [← Matrix.mulVec_mulVec]
        change (reindexMatrix _ *ᵥ (WithLp.toLp 2 (appendPureIsometry (A.auxState n) *ᵥ
          (ket (fun _ : Fin (0 * G.stateWires n) => false)).ofLp)).ofLp) x = _
        rw [reindexMatrix_mulVec, Equiv.symm_symm, WithLp.ofLp_toLp, appendPureIsometry_mulVec,
          NonUniformQPTAdversary.auxState_apply]
        let p := splitBitsEquiv (0 * G.stateWires n) (A.adviceWires n + A.ancWires n) x
        have hp1 : p.1 = fun _ => false := funext fun i => Fin.elim0 (by simpa using i)
        have hq1 : (splitBitsEquiv (A.adviceWires n) (A.ancWires n) p.2).1 = fun _ => false :=
          funext fun i => Fin.elim0 i
        have hq2_iff : (splitBitsEquiv (A.adviceWires n) (A.ancWires n) p.2).2 = (fun _ => false) ↔
            x = fun _ => false := by
          constructor
          · intro hq2; funext i
            have hi := congrFun hq2 ⟨i.1, Nat.lt_of_lt_of_eq i.2 htot⟩
            rw [splitBitsEquiv_snd] at hi
            dsimp only [p] at hi
            rw [splitBitsEquiv_snd] at hi
            exact (congrArg x (Fin.ext (by
              simp only [Fin.val_natAdd]; dsimp only [A, uniformKeyAdversary]; omega))).trans hi
          · intro hx; subst hx; funext i
            rw [splitBitsEquiv_snd]
            dsimp only [p]
            rw [splitBitsEquiv_snd]
        change (ket (fun _ => false)).ofLp p.1 *
          ((ket (fun _ : Fin 0 => false)).ofLp _ * (ket (fun _ => false)).ofLp _) = _
        rw [ket_apply, ite_eq_left hp1, one_mul, ket_apply, ite_eq_left hq1, one_mul, ket_apply,
          ket_apply]
        by_cases hx : x = fun _ => false
        · rw [ite_eq_left hx, ite_eq_left (hq2_iff.mpr hx)]
        · rw [ite_eq_right hx, ite_eq_right fun h => hx (hq2_iff.mp h)]
      ext x
      rw [NonUniformQPTAdversary.execIsometry_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        QGateCode.eval_eq_unitaryEquiv, unitaryEquiv_apply, ← hin]
    ext x y
    rw [← hmul]
    simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, Matrix.mulVec, dotProduct,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hVpure, measPrefixPOVM_densityProb_pureState]
  have heval : QGateCode.eval (A.totalWires n) (A.gates n) (ket (fun _ => false)) =
      ∑ r : Fin n → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
        ket (r ∘ finCongr htot) := by
    have hhad := eval_hadamardLayer_ket (N := A.totalWires n) (o := 0) (p := n) (by omega)
      (fun _ => false) (fun _ => rfl)
    change QGateCode.eval (A.totalWires n) (hadamardLayer 0 n) (ket fun _ => false) = _
    rw [hhad]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2; funext i
    rw [glue_blockEmb_apply, dite_eq_left (by have := i.2; omega)]
    rfl
  rw [heval]
  let kCast : Fin (A.totalWires n) → Bool := k' ∘ finCongr htot
  rw [Finset.sum_eq_single kCast
    (fun x _ hx => by
      have hne : (fun i : Fin n => x ⟨i.1, by omega⟩) ≠ k' := fun h => by
        apply hx; funext i
        have hi := congrFun h ⟨i.1, by omega⟩
        have hcast : finCongr htot i = ⟨i.1, by omega⟩ := Fin.ext rfl
        have hidx : (⟨i.1, by omega⟩ : Fin (A.totalWires n)) = i := Fin.ext rfl
        simpa [kCast, hcast, hidx] using hi
      exact ite_eq_right hne)
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  have hkk : (fun i : Fin n => kCast ⟨i.1, by omega⟩) = k' :=
    funext fun i => by
      have hcast : finCongr htot ⟨i.1, by omega⟩ = i := Fin.ext rfl
      simp [kCast, hcast]
  rw [ite_eq_left hkk]
  have hval : (∑ r : Fin n → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
      ket (r ∘ finCongr htot)).ofLp kCast = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k'
      (fun r _ hr => by
        rw [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
        have hne : kCast ≠ r ∘ finCongr htot := fun h => by
          apply hr; funext i
          have := congrFun h ⟨i.1, by omega⟩
          simpa [kCast] using this.symm
        simp [hne])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    simp [kCast, ket_apply]
  rw [hval, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), ← pow_mul, mul_comm, pow_mul,
    inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- Lemma 4 (`lem:1`, `main.tex:1340`): for a `δ`-exponentially-secure IV-OWSG `G`, any polynomial
`p` satisfying `2 ≤ p(λ)` eventually, and any `r(λ)` with `δ(λ) + r(λ) ≥ C · λ` for some `C > 1`,
the good-key set `G_k(λ)` satisfies `k ∈ G_k(λ)` and `|G_k(λ)| ≤ 2^{r(λ)}` with overwhelming
probability `1 - negl(λ)`. -/
theorem goodKeys_card_bound (G : IVOWSG) {δ r : ℕ → ℝ} {p : ℕ → ℕ} {C : ℝ}
    (hExp : G.ExpSecure δ) (hp_poly : PolynomiallyBounded p)
    (hp_ge : ∀ᶠ n in atTop, 2 ≤ p n)
    (hC : 1 < C) (hr : ∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ≤ δ n + r n) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ᶠ n in atTop,
        (1 - (ε n : ℝ) ≤
          ∑ k : Fin n → Bool,
            if k ∈ G.goodKeys p n k ∧ ((G.goodKeys p n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
              G.keyProb n k
            else 0) ∧
        (∑ k : Fin n → Bool,
            if k ∈ G.goodKeys p n k ∧ ((G.goodKeys p n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
              G.keyProb n k
            else 0) ≤
          ∑ k : Fin n → Bool,
            if 1 ≤ (G.goodKeys p n k).card ∧ ((G.goodKeys p n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
              G.keyProb n k
            else 0 := by
  classical
  obtain ⟨ε₁, hε₁_neg, hcorr⟩ := G.correctness
  have htriv := hExp (fun _ => 0) (PolynomiallyBounded.const 0) (uniformKeyAdversary G)
  let ratio : ℝ≥0 := ⟨(2 : ℝ) ^ (-(C - 1)), (Real.rpow_pos_of_pos (by norm_num) _).le⟩
  have hratio_lt : ratio < 1 := by
    change (2 : ℝ) ^ (-(C - 1)) < 1
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let ε₂ : ℕ → ℝ≥0 := fun n => 2 * ratio ^ n
  have hε₂_neg : Negligible ε₂ :=
    (negligible_geometric hratio_lt).polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  let ε : ℕ → ℝ≥0 := fun n => (p n : ℝ≥0) * ε₁ n + ε₂ n
  have hε_neg : Negligible ε := (hε₁_neg.polynomiallyBounded_mul hp_poly).add_fun hε₂_neg
  refine ⟨ε, hε_neg, ?_⟩
  filter_upwards [hcorr, htriv, hp_ge, hr] with n hn_corr hn_triv hp2 hCr
  have hle_second :
      (∑ k : Fin n → Bool,
          if k ∈ G.goodKeys p n k ∧ ((G.goodKeys p n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
            G.keyProb n k
          else 0) ≤
        ∑ k : Fin n → Bool,
          if 1 ≤ (G.goodKeys p n k).card ∧ ((G.goodKeys p n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
            G.keyProb n k
          else 0 := by
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨Finset.card_pos.mpr ⟨k, h1.1⟩, h1.2⟩
    · exact G.keyProb_nonneg n k
    · exact le_rfl
  refine ⟨?_, hle_second⟩
  have hp_pos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast (by omega : 0 < p n)
  -- Bound 1: Pr[k ∉ G_k] ≤ p(n) * ε₁(n)
  have hbad1 : (∑ k : Fin n → Bool, if k ∉ G.goodKeys p n k then G.keyProb n k else 0) ≤
      (p n : ℝ) * (ε₁ n : ℝ) := by
    have hstep : (1 / (p n : ℝ)) *
        (∑ k : Fin n → Bool, if k ∉ G.goodKeys p n k then G.keyProb n k else 0) ≤ (ε₁ n : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin n → Bool,
              (1 / (p n : ℝ)) * (if k ∉ G.goodKeys p n k then G.keyProb n k else 0)
          ≤ ∑ k : Fin n → Bool, G.keyProb n k * (1 - G.verProb n k k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : k ∈ G.goodKeys p n k
            · rw [ite_eq_right (not_not.mpr hk), mul_zero]
              exact mul_nonneg (G.keyProb_nonneg n k) (sub_nonneg.mpr (G.verProb_le_one n k k))
            · rw [ite_eq_left hk]
              rw [IVOWSG.mem_goodKeys_iff, not_le] at hk
              have hkp := G.keyProb_nonneg n k
              nlinarith
        _ = 1 - ∑ k : Fin n → Bool, G.keyProb n k * G.verProb n k k := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, G.sum_keyProb]
        _ ≤ (ε₁ n : ℝ) := by
            have : ∑ k : Fin n → Bool, G.keyProb n k * G.verProb n k k =
                ∑ k : Fin n → Bool, G.toStateGeneratorCore.keyProb n k *
                  (G.ver n k).densityProb (G.toStateGeneratorCore.state n k) true :=
              Finset.sum_congr rfl fun k _ => by rw [IVOWSG.verProb_eq]
            linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hp_pos.le
    rw [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at hmul
    exact hmul
  -- Bound 2: Pr[|G_k| > 2^{r(n)}] ≤ 2 * (2^{-(C-1)})^n
  have hbad2 : (∑ k : Fin n → Bool,
      if (2 : ℝ) ^ (r n) < ((G.goodKeys p n k).card : ℝ) then G.keyProb n k else 0) ≤
      (ε₂ n : ℝ) := by
    rw [IVOWSG.winProb_eq] at hn_triv
    simp_rw [uniformKeyAdversary_outputProb] at hn_triv
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 - 1 / (p n : ℝ) := by
      have hp2' : (2 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp2
      have : 1 / (p n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2'
      linarith
    let T := Finset.univ.filter fun k : Fin n → Bool =>
      (2 : ℝ) ^ (r n) < ((G.goodKeys p n k).card : ℝ)
    have hlow : (∑ k ∈ T, G.keyProb n k) * ((2 : ℝ) ^ (r n) * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) ≤
        (2 : ℝ) ^ (-δ n) := by
      rw [Finset.sum_mul]
      calc ∑ k ∈ T, G.keyProb n k * ((2 : ℝ) ^ (r n) * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ))
          ≤ ∑ k ∈ T, G.keyProb n k *
              ∑ k' ∈ G.goodKeys p n k, (1 / 2 : ℝ) ^ n * G.verProb n k' k := by
            refine Finset.sum_le_sum fun k hk => ?_
            refine mul_le_mul_of_nonneg_left ?_ (G.keyProb_nonneg n k)
            have hT : (2 : ℝ) ^ (r n) < ((G.goodKeys p n k).card : ℝ) :=
              (Finset.mem_filter.mp hk).2
            calc (2 : ℝ) ^ (r n) * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)
                ≤ ((G.goodKeys p n k).card : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) := by
                  rw [mul_assoc]; gcongr
              _ = ∑ _k' ∈ G.goodKeys p n k, (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ k' ∈ G.goodKeys p n k, (1 / 2 : ℝ) ^ n * G.verProb n k' k := by
                  refine Finset.sum_le_sum fun k' hk' => ?_
                  rw [IVOWSG.mem_goodKeys_iff] at hk'
                  gcongr; linarith
        _ ≤ ∑ k ∈ T, G.keyProb n k *
              ∑ k' : Fin n → Bool, (1 / 2 : ℝ) ^ n * G.verProb n k' k := by
            refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun k' =>
                mul_nonneg (by positivity) (G.verProb_nonneg n k' k)) (G.keyProb_nonneg n k)
        _ ≤ ∑ k : Fin n → Bool, G.keyProb n k *
              ∑ k' : Fin n → Bool, (1 / 2 : ℝ) ^ n * G.verProb n k' k :=
            Finset.sum_le_univ_sum_of_nonneg fun k =>
              mul_nonneg (G.keyProb_nonneg n k)
                (Finset.sum_nonneg fun k' _ => mul_nonneg (by positivity) (G.verProb_nonneg n k' k))
        _ ≤ (2 : ℝ) ^ (-δ n) := hn_triv
    have hfac_pos : 0 < (2 : ℝ) ^ (r n) * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := by positivity
    have hT_le : (∑ k ∈ T, G.keyProb n k) ≤
        (2 : ℝ) ^ (-δ n) / ((2 : ℝ) ^ (r n) * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) :=
      (le_div_iff₀ hfac_pos).mpr hlow
    have hrhs_eq : (2 : ℝ) ^ (-δ n) / ((2 : ℝ) ^ (r n) * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) =
        2 * (2 : ℝ) ^ ((n : ℝ) - (δ n + r n)) := by
      have hpow : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
      have hfac_pos' : 0 < (2 : ℝ) ^ (r n) * (2 : ℝ) ^ (-(n : ℝ)) * (1 / 2 : ℝ) :=
        hpow ▸ hfac_pos
      rw [hpow, div_eq_iff hfac_pos'.ne']
      calc (2 : ℝ) ^ (-δ n)
          = 2 * (1 / 2 : ℝ) * (2 : ℝ) ^ (-δ n) := by ring
        _ = 2 * (2 : ℝ) ^ ((n : ℝ) - (δ n + r n)) *
              ((2 : ℝ) ^ (r n) * (2 : ℝ) ^ (-(n : ℝ)) * (1 / 2 : ℝ)) := by
            have hadd :
                (2 : ℝ) ^ ((n : ℝ) - (δ n + r n)) * ((2 : ℝ) ^ (r n) * (2 : ℝ) ^ (-(n : ℝ))) =
                  (2 : ℝ) ^ (-δ n) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
            calc 2 * (1 / 2 : ℝ) * (2 : ℝ) ^ (-δ n)
                = 2 * (1 / 2 : ℝ) *
                    ((2 : ℝ) ^ ((n : ℝ) - (δ n + r n)) *
                      ((2 : ℝ) ^ (r n) * (2 : ℝ) ^ (-(n : ℝ)))) := by rw [hadd]
              _ = 2 * (2 : ℝ) ^ ((n : ℝ) - (δ n + r n)) *
                    ((2 : ℝ) ^ (r n) * (2 : ℝ) ^ (-(n : ℝ)) * (1 / 2 : ℝ)) := by ring
    have hε₂_cast : (ε₂ n : ℝ) = 2 * (2 : ℝ) ^ (-(C - 1) * (n : ℝ)) := by
      change (2 : ℝ) * ((2 : ℝ) ^ (-(C - 1))) ^ n = _
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(C - 1))), ← Real.rpow_mul (by norm_num)]
    have hsum_T : (∑ k : Fin n → Bool,
        if (2 : ℝ) ^ (r n) < ((G.goodKeys p n k).card : ℝ) then G.keyProb n k else 0) =
        ∑ k ∈ T, G.keyProb n k := by
      rw [Finset.sum_filter]
    rw [hsum_T, hε₂_cast]
    calc ∑ k ∈ T, G.keyProb n k
        ≤ 2 * (2 : ℝ) ^ ((n : ℝ) - (δ n + r n)) := hrhs_eq ▸ hT_le
      _ ≤ 2 * (2 : ℝ) ^ (-(C - 1) * (n : ℝ)) := by
          gcongr
          · norm_num
          · linarith
  -- Union bound: Pr[good] ≥ 1 - Pr[bad1] - Pr[bad2]
  have hε_cast : (ε n : ℝ) = (p n : ℝ) * (ε₁ n : ℝ) + (ε₂ n : ℝ) := by
    simp [ε]
  have hunion :
      (1 : ℝ) ≤
        (∑ k : Fin n → Bool,
          if k ∈ G.goodKeys p n k ∧ ((G.goodKeys p n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
            G.keyProb n k
          else 0) +
        (∑ k : Fin n → Bool, if k ∉ G.goodKeys p n k then G.keyProb n k else 0) +
        (∑ k : Fin n → Bool,
          if (2 : ℝ) ^ (r n) < ((G.goodKeys p n k).card : ℝ) then G.keyProb n k else 0) := by
    rw [← G.sum_keyProb n, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hkp := G.keyProb_nonneg n k
    by_cases h1 : k ∈ G.goodKeys p n k <;>
      by_cases h2 : ((G.goodKeys p n k).card : ℝ) ≤ (2 : ℝ) ^ (r n)
    · simp only [h1, h2, and_self, ↓reduceIte, not_true_eq_false, not_lt.mpr h2]; linarith
    · have hgt : (2 : ℝ) ^ (r n) < ((G.goodKeys p n k).card : ℝ) := lt_of_not_ge h2
      simp only [h1, h2, and_false, ↓reduceIte, not_true_eq_false, hgt]; linarith
    · simp only [h1, h2, false_and, ↓reduceIte, not_false_eq_true, not_lt.mpr h2]; linarith
    · have hgt : (2 : ℝ) ^ (r n) < ((G.goodKeys p n k).card : ℝ) := lt_of_not_ge h2
      simp only [h1, h2, and_false, ↓reduceIte, not_false_eq_true, hgt]; linarith
  rw [hε_cast]; linarith

/-- Sharpness counterexample for Lemma 4 (`lem:1`, `main.tex:1340`): for the constant polynomial
`p(λ) = 1`, the threshold `1 - 1 / p(λ) = 0` holds for every key `k' ∈ {0,1}^λ`, so `G_k` is all
of `{0,1}^λ` (cardinality `2^λ`). Hence whenever `r(λ) < λ` eventually, the event
`1 ≤ |G_k| ≤ 2^{r(λ)}` has probability `0`, refuting the claimed `≥ 1 - negl(λ)` lower bound
without the hypothesis `2 ≤ p(λ)`. -/
theorem goodKeys_card_bound_false_of_p_eq_one (G : IVOWSG) (r : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, r n < (n : ℝ)) :
    ¬ ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
        ∀ᶠ n in atTop,
          1 - (ε n : ℝ) ≤
            ∑ k : Fin n → Bool,
              if 1 ≤ (G.goodKeys (fun _ => 1) n k).card ∧
                  ((G.goodKeys (fun _ => 1) n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
                G.keyProb n k
              else 0 := by
  rintro ⟨ε, hε_neg, hbound⟩
  have hε_half : ∀ᶠ n in atTop, (ε n : ℝ) ≤ 1 / 2 := by
    have hinv := hε_neg.eventually_le_inv_polynomial (PolynomiallyBounded.const 2)
      (fun _ => by omega)
    filter_upwards [hinv] with n hn
    simpa using hn
  obtain ⟨n, hlt, hbd, hhalf⟩ := (hr.and (hbound.and hε_half)).exists
  have hzero : (∑ k : Fin n → Bool,
      if 1 ≤ (G.goodKeys (fun _ => 1) n k).card ∧
          ((G.goodKeys (fun _ => 1) n k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then
        G.keyProb n k
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have huniv : G.goodKeys (fun _ => 1) n k = Finset.univ := by
      ext k'
      simp only [IVOWSG.mem_goodKeys_iff, Finset.mem_univ, iff_true, Nat.cast_one, div_one,
        sub_self]
      exact G.verProb_nonneg n k' k
    have hcard : ((G.goodKeys (fun _ => 1) n k).card : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hgt : (2 : ℝ) ^ (r n) < ((G.goodKeys (fun _ => 1) n k).card : ℝ) := by
      rw [hcard]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    exact ite_eq_right fun h => not_le.mpr hgt h.2
  linarith

/-! ### Polynomial-Time Division by a Positive Constant -/

private lemma length_filter_range_lt {k n : ℕ} (hk : k ≤ n) :
    ((List.range n).filter fun i => decide (i < k)).length = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkn : k = n + 1
    · subst hkn
      have h1 : ((List.range n).filter fun i => decide (i < n + 1)).length = n := by
        have hsub : (List.range n).filter (fun i => decide (i < n + 1)) = List.range n := by
          rw [List.filter_eq_self]
          intro i hi
          exact decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hi))
        rw [hsub, List.length_range]
      rw [h1]
      simp
    · have hk' : k ≤ n := by omega
      simp [ih hk', show ¬(n < k) by omega]

/-- Unary division `n ↦ n / d` by a fixed positive constant `d > 0` is computable in polynomial
time. -/
theorem computableInPolyTime_divConst {d : ℕ} (hd : 0 < d) :
    ComputableInPolyTime (fun n : ℕ => n / d) encUnary encUnary := by
  have heq : (fun n : ℕ => n / d) = fun n =>
      ((List.range n).filter fun i => ((i + 1) * d - n == 0)).length := by
    funext n
    have hfilt : (List.range n).filter (fun i => ((i + 1) * d - n == 0)) =
        (List.range n).filter (fun i => decide (i < n / d)) := by
      refine List.filter_congr fun i _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Nat.sub_eq_zero_iff_le, decide_eq_true_iff, ← Nat.le_div_iff_mul_le hd]
      omega
    rw [hfilt, length_filter_range_lt (Nat.div_le_self n d)]
  rw [heq]
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => ((p.2 + 1) * d - p.1 == 0))
      (encPair encUnary encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 + 1) * d - p.1)
        (encPair encUnary encUnary) encUnary := by
      fun_prop
    exact ComputableInPolyTime.unary_beq h1 (ComputableInPolyTime.const 0)
  have hlist : ComputableInPolyTime (fun n : ℕ =>
      (List.range n).filter fun i => ((i + 1) * d - n == 0)) encUnary (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) htest
  exact (ComputableInPolyTime.length_list encUnary).comp hlist

/-! ### Flat-Seed Affine Pairwise Independent Hash Family -/

/-- Equivalence unpacking a flat `(m * n + m)`-bit hash seed into an `m × n` Boolean matrix and
an `m`-bit offset vector. -/
def hashSeedEquiv (m n : ℕ) :
    (Fin (m * n + m) → Bool) ≃ (Fin m → Fin n → Bool) × (Fin m → Bool) :=
  (splitBitsEquiv (m * n) m).trans
    (Equiv.prodCongr (tensorBitsEquiv n m) (Equiv.refl _))

/-- Flat-seed affine hash `x ↦ A x + b` over `GF(2)`, wrapping
`Cslib.BitString.LinearHash.affineHash`. -/
def flatAffineHash (n m : ℕ) (h : Fin (m * n + m) → Bool) (k : Fin n → Bool) : Fin m → Bool :=
  Cslib.BitString.LinearHash.affineHash (hashSeedEquiv m n h) k

theorem hashSeedEquiv_fst_apply (m n : ℕ) (h : Fin (m * n + m) → Bool) (i : Fin m) (j : Fin n) :
    (hashSeedEquiv m n h).1 i j =
      h ⟨i.1 * n + j.1, by
        have := j.2; have : (i.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.2
        nlinarith⟩ := by
  simp only [hashSeedEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    tensorBitsEquiv_apply, splitBitsEquiv_fst]
  rfl

theorem hashSeedEquiv_snd_apply (m n : ℕ) (h : Fin (m * n + m) → Bool) (i : Fin m) :
    (hashSeedEquiv m n h).2 i = h ⟨m * n + i.1, by omega⟩ := by
  simp only [hashSeedEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.refl_apply, splitBitsEquiv_snd]
  rfl

theorem flatAffineHash_apply (n m : ℕ) (h : Fin (m * n + m) → Bool) (k : Fin n → Bool)
    (i : Fin m) :
    flatAffineHash n m h k i =
      (((hashSeedEquiv m n h).1 i ⬝ᵥ k) ^^ (hashSeedEquiv m n h).2 i) := by
  simp only [flatAffineHash, Cslib.BitString.LinearHash.affineHash,
    Cslib.BitString.LinearHash.hash, Pi.add_apply, Bool.add_eq_xor]

/-- `flatAffineHash n m` is a pairwise independent hash family. -/
theorem isPairwiseIndependentHash_flatAffineHash (n m : ℕ) :
    PairwiseIndependentHashFamily (flatAffineHash n m) :=
  (Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash m n).comp_seedEquiv
    (hashSeedEquiv m n)

theorem finFoldl_xor_and_eq_dotProduct {kLen : ℕ} (row k : Fin kLen → Bool) (init : Bool) :
    Fin.foldl kLen (fun acc j => acc ^^ (row j && k j)) init =
      ((row ⬝ᵥ k) ^^ init) := by
  induction kLen with
  | zero =>
    simp [Fin.foldl_zero, dotProduct, Bool.zero_eq_false]
  | succ kLen ih =>
    rw [Fin.foldl_succ_last, ih (fun j => row j.castSucc) (fun j => k j.castSucc)]
    have hdot : row ⬝ᵥ k =
        (((fun j : Fin kLen => row j.castSucc) ⬝ᵥ (fun j : Fin kLen => k j.castSucc)) ^^
          (row (Fin.last kLen) && k (Fin.last kLen))) := by
      simp only [dotProduct, Fin.sum_univ_castSucc, Bool.add_eq_xor, Bool.mul_eq_and]
    rw [hdot]
    cases ((fun j : Fin kLen => row j.castSucc) ⬝ᵥ (fun j : Fin kLen => k j.castSucc)) <;>
      cases init <;> cases (row (Fin.last kLen) && k (Fin.last kLen)) <;> rfl

/-- Pairwise independence collision bound (`main.tex:1559–1563`): for any finite set `S ⊆ {0,1}^n`
and `k ∈ S`, a uniform seed `h` isolates `k` inside `S` with probability at least
`1 - (|S| - 1) / 2^m`. -/
theorem flatAffineHash_unique_prob_ge (n m : ℕ) (S : Finset (Fin n → Bool))
    {k : Fin n → Bool} (hk : k ∈ S) :
    1 - ((S.card - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
      (1 / 2 : ℝ) ^ (m * n + m) *
        ((Finset.univ.filter fun h : Fin (m * n + m) → Bool =>
          ∀ k' ∈ S, k' ≠ k → flatAffineHash n m h k' ≠ flatAffineHash n m h k).card : ℝ) := by
  have hpi := isPairwiseIndependentHash_flatAffineHash n m
  let HType := Fin (m * n + m) → Bool
  have hcardH : (Fintype.card HType : ℝ) = (2 : ℝ) ^ (m * n + m) := by
    simp [HType]
  have hcardY : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp
  have hcoll (k' : Fin n → Bool) (hne : k' ≠ k) :
      ((Finset.univ.filter fun h : HType =>
          flatAffineHash n m h k' = flatAffineHash n m h k).card : ℝ) =
        (2 : ℝ) ^ (m * n + m) / (2 : ℝ) ^ m := by
    have hsplit : (Finset.univ.filter fun h : HType =>
          flatAffineHash n m h k' = flatAffineHash n m h k).card =
        ∑ y : Fin m → Bool,
          (Finset.univ.filter fun h : HType =>
            flatAffineHash n m h k' = y ∧ flatAffineHash n m h k = y).card := by
      have hbi : (Finset.univ.filter fun h : HType =>
            flatAffineHash n m h k' = flatAffineHash n m h k) =
          Finset.univ.biUnion fun y : Fin m → Bool =>
            Finset.univ.filter fun h : HType =>
              flatAffineHash n m h k' = y ∧ flatAffineHash n m h k = y := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun heq => ⟨flatAffineHash n m h k, heq, rfl⟩,
          fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
      rw [hbi, Finset.card_biUnion]
      intro y₁ _ y₂ _ hy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro h h1 h2
      exact hy ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hpair (y : Fin m → Bool) :
        ((Finset.univ.filter fun h : HType =>
            flatAffineHash n m h k' = y ∧ flatAffineHash n m h k = y).card : ℝ) =
          (2 : ℝ) ^ (m * n + m) / ((2 : ℝ) ^ m) ^ 2 := by
      have hd := hpi.dens_filter_apply_eq_and_apply_eq hne y y
      rw [Finset.dens_eq_card_div_card] at hd
      have hdR : ((Finset.univ.filter fun h : HType =>
            flatAffineHash n m h k' = y ∧ flatAffineHash n m h k = y).card : ℝ) /
          (2 : ℝ) ^ (m * n + m) = (((2 : ℝ) ^ m) ^ 2)⁻¹ := by
        have := congrArg (fun q : ℚ≥0 => (q : ℝ)) hd
        simpa [HType, NNRat.cast_div, NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast] using this
      rw [div_eq_iff (by positivity)] at hdR
      rw [hdR, div_eq_mul_inv, mul_comm]
    rw [hsplit, Nat.cast_sum]
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardY]
    field_simp
  let goodH := Finset.univ.filter fun h : HType =>
    ∀ k' ∈ S, k' ≠ k → flatAffineHash n m h k' ≠ flatAffineHash n m h k
  let badH := Finset.univ.filter fun h : HType =>
    ∃ k' ∈ S.erase k, flatAffineHash n m h k' = flatAffineHash n m h k
  have hcompl : (goodH.card : ℝ) + (badH.card : ℝ) = (2 : ℝ) ^ (m * n + m) := by
    have hunion : goodH ∪ badH = Finset.univ := by
      ext h
      simp only [goodH, badH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, iff_true]
      by_cases hex : ∃ k' : Fin n → Bool, (k' ≠ k ∧ k' ∈ S) ∧
          flatAffineHash n m h k' = flatAffineHash n m h k
      · exact Or.inr hex
      · push Not at hex
        exact Or.inl fun k' hk' hne => hex k' ⟨hne, hk'⟩
    have hdisj : Disjoint goodH badH := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      obtain ⟨k', hk', heq⟩ := (Finset.mem_filter.mp h2).2
      exact (Finset.mem_filter.mp h1).2 k'
        (Finset.mem_erase.mp hk').2 (Finset.mem_erase.mp hk').1 heq
    have hcard_sum : goodH.card + badH.card = Fintype.card HType := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact_mod_cast hcard_sum.trans (by simp [HType])
  have hbad_le : (badH.card : ℝ) ≤
      ((S.card - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m * n + m) / (2 : ℝ) ^ m) := by
    have hsub : badH ⊆ (S.erase k).biUnion fun k' =>
        Finset.univ.filter fun h : HType => flatAffineHash n m h k' = flatAffineHash n m h k := by
      intro h hh
      obtain ⟨k', hk', heq⟩ := (Finset.mem_filter.mp hh).2
      exact Finset.mem_biUnion.mpr ⟨k', hk', Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    calc (badH.card : ℝ)
        ≤ (((S.erase k).biUnion fun k' =>
            Finset.univ.filter fun h : HType =>
              flatAffineHash n m h k' = flatAffineHash n m h k).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ k' ∈ S.erase k,
            ((Finset.univ.filter fun h : HType =>
              flatAffineHash n m h k' = flatAffineHash n m h k).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ _k' ∈ S.erase k, (2 : ℝ) ^ (m * n + m) / (2 : ℝ) ^ m :=
          Finset.sum_congr rfl fun k' hk' => hcoll k' (Finset.mem_erase.mp hk').1
      _ = ((S.card - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m * n + m) / (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hk]
  have hpow_ne : (2 : ℝ) ^ (m * n + m) ≠ 0 := by positivity
  have hinv_eq : (1 / 2 : ℝ) ^ (m * n + m) * (2 : ℝ) ^ (m * n + m) = 1 := by
    rw [one_div, inv_pow, inv_mul_cancel₀ hpow_ne]
  have hgood_ge : (2 : ℝ) ^ (m * n + m) -
      ((S.card - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m * n + m) / (2 : ℝ) ^ m) ≤ (goodH.card : ℝ) := by
    linarith
  calc 1 - ((S.card - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
      = (1 / 2 : ℝ) ^ (m * n + m) *
          ((2 : ℝ) ^ (m * n + m) -
            ((S.card - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m * n + m) / (2 : ℝ) ^ m)) := by
        rw [mul_sub, hinv_eq]
        congr 1
        have hstep : (1 / 2 : ℝ) ^ (m * n + m) *
            (((S.card - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m * n + m) / (2 : ℝ) ^ m)) =
            ((1 / 2 : ℝ) ^ (m * n + m) * (2 : ℝ) ^ (m * n + m)) *
              (((S.card - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by ring
        rw [hstep, hinv_eq, one_mul]
    _ ≤ (1 / 2 : ℝ) ^ (m * n + m) * (goodH.card : ℝ) := by gcongr

/-! ### Shared Auxiliary Lemmas for Section 5 -/

/-- If `ε` is negligible, then `n ↦ √(ε n)` is negligible. -/
theorem negligible_sqrt {ε : ℕ → ℝ≥0} (hε : Negligible ε) :
    Negligible (fun n => Real.toNNReal (Real.sqrt (ε n : ℝ))) := by
  rw [negligible_iff_eventually_le_inv_pow]
  intro k
  have h2k := (negligible_iff_eventually_le_inv_pow.mp hε) (2 * k)
  filter_upwards [h2k] with n hn
  change (Real.toNNReal (Real.sqrt (ε n : ℝ)) : ℝ) ≤ (1 : ℝ) / ((n : ℝ) ^ k)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  by_cases hn0 : n = 0
  · subst hn0
    rcases k with _ | k
    · simp only [pow_zero, div_one]
      have h1 : (ε 0 : ℝ) ≤ 1 := by simpa using hn
      calc Real.sqrt (ε 0 : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    · have h0 : ε 0 = 0 := by
        simpa [zero_pow (by omega : 2 * (k + 1) ≠ 0)] using hn
      simp [h0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have h1 : (ε n : ℝ) ≤ (1 / (n : ℝ) ^ k) ^ 2 := by
      have hcast : (ε n : ℝ) ≤ 1 / (n : ℝ) ^ (2 * k) := by
        simpa [NNReal.coe_div, NNReal.coe_pow] using (show ((ε n : ℝ≥0) : ℝ) ≤ _ from hn)
      calc (ε n : ℝ) ≤ 1 / (n : ℝ) ^ (2 * k) := hcast
        _ = (1 / (n : ℝ) ^ k) ^ 2 := by
            rw [div_pow, one_pow, ← pow_mul, mul_comm]
    calc Real.sqrt (ε n : ℝ)
        ≤ Real.sqrt ((1 / (n : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / (n : ℝ) ^ k := Real.sqrt_sq (by positivity)

/-- Key-generation probability expanded as a sum over key-generator ancilla strings. -/
theorem keyProb_eq_sum_junk (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    G.keyProb n k =
      ∑ junk : Fin (G.keyAnc n) → Bool,
        ‖(G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk))‖ ^ 2 := by
  rw [StateGeneratorCore.keyProb_eq, measPrefixPOVM_densityProb_pureState,
    ← (splitBitsEquiv n (G.keyAnc n)).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k
    (fun k' _ hk' => Finset.sum_eq_zero fun junk _ => by
      have hne : (fun i : Fin n => (splitBitsEquiv n (G.keyAnc n)).symm (k', junk)
          ⟨i.1, by omega⟩) ≠ k := fun h => by
        apply hk'; funext i
        have hi := congrFun h i
        have hcast : (⟨i.1, by omega⟩ : Fin (n + G.keyAnc n)) = Fin.castAdd (G.keyAnc n) i :=
          Fin.ext rfl
        rw [hcast, splitBitsEquiv_symm_castAdd] at hi
        exact hi
      exact ite_eq_right hne)
    (fun h => (h (Finset.mem_univ _)).elim)]
  refine Finset.sum_congr rfl fun junk _ => ?_
  have heq : (fun i : Fin n => (splitBitsEquiv n (G.keyAnc n)).symm (k, junk)
      ⟨i.1, by omega⟩) = k := by
    funext i
    have hcast : (⟨i.1, by omega⟩ : Fin (n + G.keyAnc n)) = Fin.castAdd (G.keyAnc n) i :=
      Fin.ext rfl
    rw [hcast, splitBitsEquiv_symm_castAdd]
  exact ite_eq_left heq

/-- Every matrix on `Qubits z` admits a unit vector achieving at least half its operator norm. -/
theorem exists_unit_vec_ge_half_opNorm {z : ℕ}
    (M : Matrix (Fin z → Bool) (Fin z → Bool) ℂ) :
    ∃ τ : Qubits z, ‖τ‖ = 1 ∧
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M τ‖ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  by_cases h0 : ‖L‖ = 0
  · refine ⟨ket (fun _ => false), norm_ket _, ?_⟩
    rw [h0, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hex : ∃ x : Qubits z, ((1 / 2 : ℝ) * ‖L‖) * ‖x‖ < ‖L x‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖L‖ ≤ (1 / 2 : ℝ) * ‖L‖ :=
        ContinuousLinearMap.opNorm_le_bound L (by positivity) hall
      linarith
    obtain ⟨x, hx⟩ := hex
    have hx_ne : ‖x‖ ≠ 0 := fun h => by
      have hx0 : x = 0 := norm_eq_zero.mp h
      rw [hx0, map_zero, norm_zero, mul_zero] at hx
      exact lt_irrefl 0 hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx_ne)
    let τ : Qubits z := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    refine ⟨τ, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_ne]
    · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos)]
      rw [inv_mul_eq_div, le_div_iff₀ hx_pos]; exact hx.le

/-- Matrix entries of `G.tensorState t n k` expanded over per-copy state-generator ancillas. -/
theorem tensorState_eq_sum_c2 (G : StateGeneratorCore) (t : ℕ → ℕ) (n : ℕ)
    (k : Fin n → Bool) (r2₁ r2₂ : Fin (t n) → Fin (G.stateWires n) → Bool) :
    G.tensorState t n k ((tensorBitsEquiv (G.stateWires n) (t n)).symm r2₁)
        ((tensorBitsEquiv (G.stateWires n) (t n)).symm r2₂) =
      ∑ c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool,
        (∏ j : Fin (t n),
          (G.stateGenPure n k).ofLp
            ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2₁ j, c2 j))) *
        star (∏ j : Fin (t n),
          (G.stateGenPure n k).ofLp
            ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2₂ j, c2 j))) := by
  rw [StateGeneratorCore.tensorState_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, tensorPowerMatrix_apply]
  calc ∏ j : Fin (t n), G.state n k (r2₁ j) (r2₂ j)
      = ∏ j : Fin (t n),
          ∑ c : Fin (n + G.stateAnc n) → Bool,
            (G.stateGenPure n k).ofLp
              ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2₁ j, c)) *
            star ((G.stateGenPure n k).ofLp
              ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2₂ j, c))) :=
        Finset.prod_congr rfl fun j _ => by
          rw [StateGeneratorCore.state_eq, partialTraceSuffix_apply]
          simp only [pureState_apply]
    _ = ∑ c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool,
          ∏ j : Fin (t n),
            (G.stateGenPure n k).ofLp
              ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2₁ j, c2 j)) *
            star ((G.stateGenPure n k).ofLp
              ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2₂ j, c2 j))) :=
        Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl fun c2 _ => by
        rw [Finset.prod_mul_distrib, star_prod]

end Papers.arxiv_2404_13699
