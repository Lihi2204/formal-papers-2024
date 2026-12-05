module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garazi Muguruza, Florian Speelman,
   "Port-Based State Preparation and Applications", arXiv:2402.18356,
   https://arxiv.org/abs/2402.18356, DOI: https://doi.org/10.22331/q-2024-12-18-1573. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18356.Nayak
public import Papers.arxiv_2402_18356.UPHP

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimality Bounds for UPHP and PBSP

Formalizes Section 5 of Garazi Muguruza and Florian Speelman,
*Port-Based State Preparation and Applications* (`arXiv:2402.18356`), including all four optimality
theorems, the UPQP corollary, sharp counterexample witnesses for omitted domain hypotheses, and
joint non-vacuity witnesses for all main structures.

## Main definitions

* `Papers.arxiv_2402_18356.boolOraclePerm` / `boolOracleUnitary`: the `d`-dimensional
  Boolean-function oracle unitary `U_f : |x, y⟩ ↦ |x, y ⊕ f(x)⟩` (`main.tex:740-742`).
* `Papers.arxiv_2402_18356.bobFailProj`: Bob's non-signalling abort projector
  `M_⊥(ψ) = ⨂_{i=1}^N (I - |ψ⟩⟨ψ|)_{B_i}` (`eq:bob_bot`, `main.tex:891`).

## Main results

* `Papers.arxiv_2402_18356.mixed_uphp_memory_lower_bound`: sharp lower bound
  `m ≥ 2 ^ (⌊d / 2⌋ (1 - h(ε)))` for any `d`-dimensional `ε`-`IsMixedApproxUPHP` (`ε ∈ [0, 1/2]`).
* `Papers.arxiv_2402_18356.uphp_memory_lower_bound`: `m ≥ 2 ^ ((d / 2) (1 - h(ε)))` for even
  `d` and `ε ∈ [0, 1/2]` (`main.tex:127`).
* `Papers.arxiv_2402_18356.uphp_memory_lower_bound_two_eps`: **Theorem 5.1 (`thm:optimal_uphp`,
  `main.tex:730-735`)** — `m ≥ 2 ^ ((d / 2) (1 - h(2ε)))` for even `d` and `ε ∈ [0, 1/4]`.
* `Papers.arxiv_2402_18356.upqp_memory_lower_bound`: UPQP corollary (`main.tex:780`).
* `Papers.arxiv_2402_18356.det_pbsp_fidelity_uphp_bound`: **Theorem 5.2
  (`thm:optimal_fidelity_pbsp`, `main.tex:786-802`)** — `1 - h(√(1 - F)) ≤ 4 N log₂(d) / d` for
  even `d ≥ 2` and `F ∈ [3/4, 1]`.
* `Papers.arxiv_2402_18356.prob_pbsp_epr_optimal`: **Theorem 5.3 (`thm:optimal_prob_pbsp`,
  `main.tex:880-913`)** — non-signalling upper bound `p ≤ 1 - (1 - 1/d)^N` for EPR probabilistic
  PBSP.
* `Papers.arxiv_2402_18356.det_pbsp_epr_optimal`: **Theorem 5.4 (`thm:optimal_fidelity_pbsp_2`,
  `main.tex:917-950`)** — non-signalling upper bound `F_wc ≤ 1 - (1 - 1/d)^N` for EPR deterministic
  PBSP.
-/

public section

namespace Papers.arxiv_2402_18356

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Boolean-Oracle Unitary and Heisenberg-Picture POVM (Section 5.1) -/

/-- Even basis index `2 * x ∈ Fin d` for `x ∈ Fin (d / 2)`. -/
def evenIdx {d : ℕ} (x : Fin (d / 2)) : Fin d :=
  ⟨2 * x.1, by omega⟩

/-- Odd basis index `2 * x + 1 ∈ Fin d` for `x ∈ Fin (d / 2)`. -/
def oddIdx {d : ℕ} (x : Fin (d / 2)) : Fin d :=
  ⟨2 * x.1 + 1, by omega⟩

/-- `evenIdx x ≠ oddIdx x` for every `x : Fin (d / 2)`. -/
theorem evenIdx_ne_oddIdx {d : ℕ} (x : Fin (d / 2)) : evenIdx x ≠ oddIdx x := by
  intro h
  have := congrArg Fin.val h
  simp only [evenIdx, oddIdx] at this
  omega

/-- Underlying involution on `Fin d` flipping `2x ↔ 2x + 1` whenever `f x = true`. -/
private def boolOracleFun (d : ℕ) (f : Fin (d / 2) → Bool) (i : Fin d) : Fin d :=
  if h : i.1 / 2 < d / 2 then
    if f ⟨i.1 / 2, h⟩ then
      if _hm : i.1 % 2 = 0 then ⟨i.1 + 1, by have hi := i.isLt; omega⟩
      else ⟨i.1 - 1, by have hi := i.isLt; omega⟩
    else i
  else i

/-- `boolOracleFun d f` is an involution. -/
private theorem boolOracleFun_invol (d : ℕ) (f : Fin (d / 2) → Bool) (i : Fin d) :
    boolOracleFun d f (boolOracleFun d f i) = i := by
  have hi : i.1 < d := i.isLt
  by_cases h1 : i.1 / 2 < d / 2
  · by_cases h2 : f ⟨i.1 / 2, h1⟩ = true
    · by_cases h3 : i.1 % 2 = 0
      · have hstep : boolOracleFun d f i = ⟨i.1 + 1, by omega⟩ := by
          simp [boolOracleFun, h1, h2, h3]
        rw [hstep]
        have h1' : (i.1 + 1) / 2 < d / 2 := by omega
        have hidx : (⟨(i.1 + 1) / 2, h1'⟩ : Fin (d / 2)) = ⟨i.1 / 2, h1⟩ := by
          ext; dsimp; omega
        have h3' : (i.1 + 1) % 2 ≠ 0 := by omega
        ext
        simp [boolOracleFun, h1', hidx, h2, h3']
      · have hstep : boolOracleFun d f i = ⟨i.1 - 1, by omega⟩ := by
          simp [boolOracleFun, h1, h2, h3]
        rw [hstep]
        have h1' : (i.1 - 1) / 2 < d / 2 := by omega
        have hidx : (⟨(i.1 - 1) / 2, h1'⟩ : Fin (d / 2)) = ⟨i.1 / 2, h1⟩ := by
          ext; dsimp; omega
        have h3' : (i.1 - 1) % 2 = 0 := by omega
        ext
        simp only [boolOracleFun, h1', ↓reduceDIte, hidx, h2, ↓reduceIte, h3']
        omega
    · simp [boolOracleFun, h1, h2]
  · simp [boolOracleFun, h1]

/-- The Boolean-function oracle permutation on `Fin d` sending `|x, y⟩ ↦ |x, y ⊕ f(x)⟩`
(`main.tex:740-742`). -/
def boolOraclePerm (d : ℕ) (f : Fin (d / 2) → Bool) : Equiv.Perm (Fin d) where
  toFun := boolOracleFun d f
  invFun := boolOracleFun d f
  left_inv := boolOracleFun_invol d f
  right_inv := boolOracleFun_invol d f

/-- Evaluation of `boolOraclePerm d f` on `evenIdx x`. -/
theorem boolOraclePerm_evenIdx {d : ℕ} (f : Fin (d / 2) → Bool) (x : Fin (d / 2)) :
    boolOraclePerm d f (evenIdx x) = if f x then oddIdx x else evenIdx x := by
  change boolOracleFun d f (evenIdx x) = _
  unfold boolOracleFun evenIdx oddIdx
  have hdiv : (2 * x.1) / 2 = x.1 := by omega
  have hlt : (2 * x.1) / 2 < d / 2 := by omega
  have hmod : (2 * x.1) % 2 = 0 := by omega
  have hfin : (⟨(2 * x.1) / 2, hlt⟩ : Fin (d / 2)) = x := by ext; exact hdiv
  simp only [hlt, ↓reduceDIte, hfin, hmod]

/-- The Boolean-function oracle unitary `U_f ∈ U(H_d)` (`main.tex:740-742`). -/
def boolOracleUnitary (d : ℕ) (f : Fin (d / 2) → Bool) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.of fun r c ↦ if boolOraclePerm d f c = r then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext c₁ c₂
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (boolOraclePerm d f c₁)]
    · by_cases h : c₁ = c₂
      · subst h; simp
      · have hp : boolOraclePerm d f c₂ ≠ boolOraclePerm d f c₁ :=
          fun h' ↦ h ((boolOraclePerm d f).injective h').symm
        simp [h, hp]
    · intro r _ hr; simp [Ne.symm hr]
    · simp⟩

/-- `boolOracleUnitary d f` maps `|evenIdx x⟩⟨evenIdx x|` to
`|if f x then oddIdx x else evenIdx x⟩⟨·|`. -/
theorem boolOracleUnitary_conj_evenIdx {d : ℕ} (f : Fin (d / 2) → Bool) (x : Fin (d / 2)) :
    (boolOracleUnitary d f : Matrix (Fin d) (Fin d) ℂ) *
        (UnitVec.ket (evenIdx x)).pureState *
        (boolOracleUnitary d f : Matrix (Fin d) (Fin d) ℂ)ᴴ =
      (UnitVec.ket (if f x then oddIdx x else evenIdx x)).pureState := by
  ext r s
  simp only [boolOracleUnitary, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    UnitVec.pureState_apply, UnitVec.ket_val_apply]
  have h1 (j : Fin d) :
      (∑ i : Fin d, (if boolOraclePerm d f i = r then (1 : ℂ) else 0) *
        ((if i = evenIdx x then 1 else 0) * star (if j = evenIdx x then 1 else 0))) =
      (if boolOraclePerm d f (evenIdx x) = r then 1 else 0) *
        star (if j = evenIdx x then (1 : ℂ) else 0) := by
    rw [Finset.sum_eq_single (evenIdx x)]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  simp_rw [h1]
  rw [Finset.sum_eq_single (evenIdx x)]
  · rw [boolOraclePerm_evenIdx]
    by_cases hr : r = (if f x then oddIdx x else evenIdx x) <;>
      by_cases hs : s = (if f x then oddIdx x else evenIdx x) <;>
      simp [hr, hs, Ne.symm]
  · intro j _ hj; simp [hj]
  · simp

/-- Single-basis-vector binary projective POVM `{|q⟩⟨q|, I - |q⟩⟨q|}` on `Fin d`. -/
private noncomputable def basisBinaryPOVM {d : ℕ} (q : Fin d) : POVM Bool (Fin d) where
  effect b := if b then (UnitVec.ket q).pureState else 1 - (UnitVec.ket q).pureState
  posSemidef b := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact posSemidef_one_sub_pureState (UnitVec.ket q)
    · simp only [↓reduceIte]
      exact (UnitVec.ket q).posSemidef_pureState
  sum_effect := by
    rw [Fintype.sum_bool]
    simp

/-- Helper: `basisBinaryPOVM (oddIdx x)` identifies `|if b then oddIdx x else evenIdx x⟩` with
probability `1`. -/
private theorem basisBinaryPOVM_densityProb_even_odd {d : ℕ} (x : Fin (d / 2)) (b : Bool) :
    (basisBinaryPOVM (oddIdx x)).densityProb
        (UnitVec.ket (if b then oddIdx x else evenIdx x)).pureState b = 1 := by
  cases b
  · simp only [POVM.densityProb, basisBinaryPOVM, Bool.false_eq_true, ↓reduceIte, Matrix.sub_mul,
      Matrix.one_mul, trace_sub, (UnitVec.ket (evenIdx x)).isDensityMatrix_pureState.trace_eq_one]
    have horth : (UnitVec.ket (oddIdx x)).pureState * (UnitVec.ket (evenIdx x)).pureState = 0 := by
      ext r s
      simp only [Matrix.mul_apply, UnitVec.pureState_apply, UnitVec.ket_val_apply,
        Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : k = oddIdx x
      · subst h1
        have hne : oddIdx x ≠ evenIdx x := (evenIdx_ne_oddIdx x).symm
        simp [hne]
      · simp [h1]
    rw [horth, trace_zero, sub_zero, Complex.one_re]
  · simp only [POVM.densityProb, basisBinaryPOVM, ↓reduceIte,
      (UnitVec.ket (oddIdx x)).pureState_mul_self,
      (UnitVec.ket (oddIdx x)).isDensityMatrix_pureState.trace_eq_one, Complex.one_re]

/-- Pullback (Heisenberg picture) of `basisBinaryPOVM q` through a quantum channel `Φ`
(`main.tex:750-761`). -/
private noncomputable def channelPullbackPOVM {m d : ℕ}
    (Φ : QuantumChannel (Fin m) (Fin d)) (q : Fin d) : POVM Bool (Fin m) :=
  let K := Classical.choose Φ.exists_kraus
  let hK := (Classical.choose_spec Φ.exists_kraus).1
  { effect := fun b ↦ ∑ a : Fin m × Fin d, (K a)ᴴ * (basisBinaryPOVM q).effect b * K a
    posSemidef := fun b ↦ by
      refine Matrix.posSemidef_sum Finset.univ fun a _ ↦ ?_
      obtain ⟨L, hL⟩ :=
        CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ((basisBinaryPOVM q).posSemidef b).nonneg
      rw [Matrix.star_eq_conjTranspose] at hL
      have hrew : (K a)ᴴ * (basisBinaryPOVM q).effect b * K a = (L * K a)ᴴ * (L * K a) := by
        simp only [hL, conjTranspose_mul, Matrix.mul_assoc]
      rw [hrew]
      exact posSemidef_conjTranspose_mul_self (L * K a)
    sum_effect := by
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      have hterm (a : Fin m × Fin d) :
          (K a)ᴴ * (basisBinaryPOVM q).effect true * K a +
            (K a)ᴴ * (basisBinaryPOVM q).effect false * K a = (K a)ᴴ * K a := by
        have hsum : (basisBinaryPOVM q).effect true + (basisBinaryPOVM q).effect false = 1 := by
          simpa only [Fintype.sum_bool] using (basisBinaryPOVM q).sum_effect
        rw [← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_one]
      simp_rw [hterm]
      exact hK }

/-- Heisenberg–Schrödinger duality `Tr(M^b ρ) = Tr(E^b Φ(ρ))` (`main.tex:756-760`). -/
private theorem channelPullbackPOVM_densityProb {m d : ℕ}
    (Φ : QuantumChannel (Fin m) (Fin d)) (q : Fin d)
    (ρ : Matrix (Fin m) (Fin m) ℂ) (b : Bool) :
    (channelPullbackPOVM Φ q).densityProb ρ b =
      (basisBinaryPOVM q).densityProb (Φ ρ) b := by
  let K := Classical.choose Φ.exists_kraus
  have hrepr : ∀ X, Φ X = ∑ a : Fin m × Fin d, K a * X * (K a)ᴴ :=
    (Classical.choose_spec Φ.exists_kraus).2
  change ((∑ a : Fin m × Fin d, (K a)ᴴ * (basisBinaryPOVM q).effect b * K a) * ρ).trace.re =
    ((basisBinaryPOVM q).effect b * Φ ρ).trace.re
  rw [hrepr ρ, Finset.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc
    ((K a)ᴴ * (basisBinaryPOVM q).effect b * K a * ρ).trace
        = ((K a)ᴴ * ((basisBinaryPOVM q).effect b * K a * ρ)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((basisBinaryPOVM q).effect b * K a * ρ * (K a)ᴴ).trace :=
          trace_mul_comm (K a)ᴴ _
    _ = ((basisBinaryPOVM q).effect b * (K a * ρ * (K a)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]

/-! ### Optimality Lower Bounds for UPHP and UPQP (Theorem 5.1) -/

/-- **Logarithmic memory lower bound for mixed-program `ε`-UPHPs**: for every `d m : ℕ`
and `ε ∈ [0, 1/2]`, any `d`-dimensional `ε`-`IsMixedApproxUPHP` satisfies
`⌊d / 2⌋ (1 - h(ε)) ≤ log₂ m`. -/
theorem mixed_uphp_log_lower_bound {d m : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ (2⁻¹ : ℝ))
    {P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m)}
    (hP : IsMixedApproxUPHP d m ε P) :
    ((d / 2 : ℕ) : ℝ) * (1 - binaryEntropy ε) ≤ Real.logb 2 (m : ℝ) := by
  let enc : (Fin (d / 2) → Bool) → Matrix (Fin m) (Fin m) ℂ :=
    fun f ↦ Classical.choose (hP (boolOracleUnitary d f))
  have henc_dens (f : Fin (d / 2) → Bool) : IsDensityMatrix (enc f) :=
    (Classical.choose_spec (hP (boolOracleUnitary d f))).1
  have henc_err (f : Fin (d / 2) → Bool) (ψ : UnitVec (Fin d)) :
      traceDistance
        (partialTraceRight (P ψ (enc f)))
        ((boolOracleUnitary d f : Matrix (Fin d) (Fin d) ℂ) * ψ.pureState *
          (boolOracleUnitary d f : Matrix (Fin d) (Fin d) ℂ)ᴴ) ≤ ε :=
    (Classical.choose_spec (hP (boolOracleUnitary d f))).2 ψ
  let Φ (x : Fin (d / 2)) : QuantumChannel (Fin m) (Fin d) :=
    QuantumChannel.partialTraceRight.comp (P (UnitVec.ket (evenIdx x)))
  let C : QRAC (d / 2) (Fin m) (1 - ε) :=
    { encode := enc
      isDensity := henc_dens
      measure := fun x ↦ channelPullbackPOVM (Φ x) (oddIdx x)
      success_ge := fun f x ↦ by
        rw [channelPullbackPOVM_densityProb]
        let σ : Matrix (Fin d) (Fin d) ℂ :=
          (UnitVec.ket (if f x then oddIdx x else evenIdx x)).pureState
        have hσ : IsDensityMatrix σ :=
          (UnitVec.ket (if f x then oddIdx x else evenIdx x)).isDensityMatrix_pureState
        have hΦρ : IsDensityMatrix (Φ x (enc f)) := (Φ x).map_isDensityMatrix (henc_dens f)
        have hdist : traceDistance (Φ x (enc f)) σ ≤ ε := by
          have h := henc_err f (UnitVec.ket (evenIdx x))
          rw [boolOracleUnitary_conj_evenIdx f x] at h
          simpa [Φ, σ] using h
        have htv :=
          POVM.abs_sum_densityProb_sub_le_traceDistance (basisBinaryPOVM (oddIdx x)) {f x} hΦρ hσ
        simp only [Finset.sum_singleton, σ, basisBinaryPOVM_densityProb_even_odd x (f x)] at htv
        have habs : |(basisBinaryPOVM (oddIdx x)).densityProb (Φ x (enc f)) (f x) - 1| ≤ ε :=
          htv.trans hdist
        linarith [(abs_le.mp habs).1] }
  have hnayak := nayak_bound_dim (by linarith : (2⁻¹ : ℝ) ≤ 1 - ε) (by linarith : 1 - ε ≤ 1) C
  rw [Fintype.card_fin, binaryEntropy_one_sub ε] at hnayak
  exact hnayak

/-- **Sharp exponential memory lower bound for mixed-program `ε`-UPHPs**:
for every `d : ℕ`, `1 ≤ m`, and `ε ∈ [0, 1/2]`, `m ≥ 2 ^ (⌊d / 2⌋ (1 - h(ε)))`. -/
theorem mixed_uphp_memory_lower_bound {d m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ (2⁻¹ : ℝ))
    {P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m)}
    (hP : IsMixedApproxUPHP d m ε P) :
    (2 : ℝ) ^ (((d / 2 : ℕ) : ℝ) * (1 - binaryEntropy ε)) ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog := mixed_uphp_log_lower_bound hε0 hε_half hP
  calc
    (2 : ℝ) ^ (((d / 2 : ℕ) : ℝ) * (1 - binaryEntropy ε))
        ≤ (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    _ = (m : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hm_pos

/-- **Sharp exponential memory lower bound for pure-program `ε`-UPHPs (`main.tex:127`)**:
for even `d`, `1 ≤ m`, and `ε ∈ [0, 1/2]`, `m ≥ 2 ^ ((d / 2) (1 - h(ε)))`. -/
theorem uphp_memory_lower_bound {d m : ℕ} (hd_even : Even d) (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ (2⁻¹ : ℝ))
    {P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m)}
    (hP : IsApproxUPHP d m ε P) :
    (2 : ℝ) ^ (((d : ℝ) / 2) * (1 - binaryEntropy ε)) ≤ (m : ℝ) := by
  obtain ⟨k, rfl⟩ := hd_even
  have hdiv : ((k + k) / 2 : ℕ) = k := by omega
  have hcast : (((k + k : ℕ) : ℝ) / 2) = (((k + k) / 2 : ℕ) : ℝ) := by
    rw [hdiv]
    push_cast
    ring
  rw [hcast]
  exact mixed_uphp_memory_lower_bound hm hε0 hε_half hP.toMixed

/-- **Theorem 5.1 (`thm:optimal_uphp`, `main.tex:730-735`)**:
for every even dimension `d`, memory dimension `1 ≤ m`, and error `ε ∈ [0, 1/4]`, any
`d`-dimensional `ε`-UPHP satisfies `m ≥ 2 ^ ((d / 2) (1 - h(2ε)))`. -/
theorem uphp_memory_lower_bound_two_eps {d m : ℕ} (hd_even : Even d) (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_quarter : ε ≤ (4⁻¹ : ℝ))
    {P : UnitVec (Fin d) → QuantumChannel (Fin m) (Fin d × Fin m)}
    (hP : IsApproxUPHP d m ε P) :
    (2 : ℝ) ^ (((d : ℝ) / 2) * (1 - binaryEntropy (2 * ε))) ≤ (m : ℝ) := by
  have hmono : binaryEntropy ε ≤ binaryEntropy (2 * ε) :=
    binaryEntropy_strictMonoOn.monotoneOn
      ⟨hε0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hexp : ((d : ℝ) / 2) * (1 - binaryEntropy (2 * ε)) ≤
      ((d : ℝ) / 2) * (1 - binaryEntropy ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans
    (uphp_memory_lower_bound hd_even hm hε0 (by linarith) hP)

/-- **UPQP corollary (`main.tex:780`)**: the UPHP memory lower bound applies identically to every
`d`-dimensional `ε`-UPQP. -/
theorem upqp_memory_lower_bound {d m : ℕ} (hd_even : Even d) (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ (2⁻¹ : ℝ))
    {P : QuantumChannel (Fin d × Fin m) (Fin d × Fin m)}
    (hP : IsApproxUPQP d m ε P) :
    (2 : ℝ) ^ (((d : ℝ) / 2) * (1 - binaryEntropy ε)) ≤ (m : ℝ) :=
  uphp_memory_lower_bound hd_even hm hε0 hε_half hP.toApproxUPHP

/-- **Counterexample A to unrestricted `thm:optimal_uphp` (`main.tex:730-735`)**:
for `d = 2` (even), `m = 1`, and `ε = 1/2`, `maxMixedUPHP 2` is a valid `2`-dimensional
`(1/2)`-UPHP with `m = 1 < 2 = 2 ^ ((2 / 2) (1 - h(2 · 1/2)))`, showing `ε ≤ 1/4` is necessary for
the `h(2ε)` statement. -/
theorem uphp_lower_bound_counterexample_eps_half :
    IsApproxUPHP 2 1 (2⁻¹ : ℝ) (maxMixedUPHP 2 (by norm_num)) ∧
      (1 : ℝ) < (2 : ℝ) ^ (((2 : ℝ) / 2) * (1 - binaryEntropy (2 * (2⁻¹ : ℝ)))) := by
  refine ⟨isApproxUPHP_maxMixedUPHP (by norm_num) (by norm_num), ?_⟩
  have h2 : (2 : ℝ) * (2⁻¹ : ℝ) = 1 := by norm_num
  rw [h2, binaryEntropy_one]
  norm_num

/-- **Counterexample B to unrestricted `thm:optimal_uphp` (`main.tex:730-735`)**:
for `d = 1` (odd), `m = 1`, and `ε = 0`, `maxMixedUPHP 1` is a valid `1`-dimensional `0`-UPHP with
`m = 1 < √2 = 2 ^ ((1 / 2) (1 - h(0)))`, showing `Even d` (or `⌊d / 2⌋`) is necessary. -/
theorem uphp_lower_bound_counterexample_d_one :
    IsApproxUPHP 1 1 0 (maxMixedUPHP 1 (by norm_num)) ∧
      (1 : ℝ) < (2 : ℝ) ^ (((1 : ℝ) / 2) * (1 - binaryEntropy (2 * (0 : ℝ)))) := by
  refine ⟨isApproxUPHP_maxMixedUPHP (by norm_num) (by norm_num), ?_⟩
  simp only [mul_zero, binaryEntropy_zero, sub_zero, mul_one]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-! ### PBSP Fidelity Upper Bound from UPHP (Theorem 5.2) -/

/-- **General-dimension PBSP fidelity upper bound via UPHP**: for all `d ≥ 1`, `N : ℕ`, any
`(d, N)` deterministic PBSP protocol `P`, and any `F ≥ 3/4` with `F ≤ P.worstCaseFidelity`
(which automatically implies `F ≤ 1`), `⌊d / 2⌋ (1 - h(√(1 - F))) ≤ 2 N log₂ d`. -/
theorem det_pbsp_fidelity_uphp_bound_general {d N : ℕ} (hd : 0 < d) (P : DeterministicPBSP d N)
    {F : ℝ} (hF_lo : (3 / 4 : ℝ) ≤ F) (hF : F ≤ P.worstCaseFidelity) :
    ((d / 2 : ℕ) : ℝ) * (1 - binaryEntropy (Real.sqrt (1 - F))) ≤
      2 * (N : ℝ) * Real.logb 2 (d : ℝ) := by
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - F) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (1 - F) ≤ (2⁻¹ : ℝ) := by
    rw [show (2⁻¹ : ℝ) = Real.sqrt ((2⁻¹ : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have huphp := det_pbsp_to_mixed_uphp hd P hF
  have hlog := mixed_uphp_log_lower_bound hsqrt_nn hsqrt_le huphp
  rw [Nat.cast_pow, Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  exact hlog

/-- **Theorem 5.2 (`thm:optimal_fidelity_pbsp`, `main.tex:786-802`)**:
for every even `d ≥ 2`, `N : ℕ`, `(d, N)` deterministic PBSP protocol `P`, and `F ≥ 3/4` with
`F ≤ P.worstCaseFidelity`, `1 - h(√(1 - F)) ≤ 4 N log₂(d) / d`. -/
theorem det_pbsp_fidelity_uphp_bound {d N : ℕ} (hd : 0 < d) (hd_even : Even d)
    (P : DeterministicPBSP d N) {F : ℝ} (hF_lo : (3 / 4 : ℝ) ≤ F)
    (hF : F ≤ P.worstCaseFidelity) :
    1 - binaryEntropy (Real.sqrt (1 - F)) ≤
      4 * (N : ℝ) * Real.logb 2 (d : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgen := det_pbsp_fidelity_uphp_bound_general hd P hF_lo hF
  obtain ⟨k, rfl⟩ := hd_even
  have hdiv : ((k + k) / 2 : ℕ) = k := by omega
  have hcast : (((k + k) / 2 : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) / 2 := by
    rw [hdiv]; push_cast; ring
  rw [hcast] at hgen
  rw [le_div_iff₀ hd_pos]
  linarith

/-- For `N = 1` port, every deterministic PBSP protocol has worst-case fidelity at most `1 / d`. -/
theorem det_pbsp_one_port_fidelity_le {d : ℕ} (hd : 0 < d) (P : DeterministicPBSP d 1) :
    P.worstCaseFidelity ≤ (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let σ : Matrix (Fin d) (Fin d) ℂ := portTraceOut (0 : Fin 1) P.resource
  have hout_eq (ψ : UnitVec (Fin d)) : P.outputState ψ = σ := by
    rw [P.outputState_eq_sum, Fin.sum_univ_one, P.unnormPortState_eq]
    have heff : (P.measure ψ).effect 0 = 1 := by
      simpa only [Fin.sum_univ_one] using (P.measure ψ).sum_effect
    rw [heff, Matrix.one_kronecker_one, Matrix.one_mul]
  have hσ_dens : IsDensityMatrix σ := by
    have h0 := P.isDensityMatrix_outputState (UnitVec.ket ⟨0, hd⟩)
    rwa [hout_eq] at h0
  have hsum_fid : ∑ i : Fin d, fidelity σ (UnitVec.ket i).pureState = 1 := by
    have hterm (i : Fin d) : fidelity σ (UnitVec.ket i).pureState = (σ i i).re := by
      rw [fidelity_pureState_right hσ_dens.posSemidef]
      simp only [dotProduct, mulVec, Pi.star_apply, UnitVec.ket_val_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro k _ hk; simp [hk]
      · simp
    simp_rw [hterm]
    have htr := congrArg Complex.re hσ_dens.trace_eq_one
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using htr
  have hle : (d : ℝ) * P.worstCaseFidelity ≤ 1 := by
    calc
      (d : ℝ) * P.worstCaseFidelity
          = ∑ _i : Fin d, P.worstCaseFidelity := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, fidelity (P.outputState (UnitVec.ket i)) (UnitVec.ket i).pureState :=
            Finset.sum_le_sum fun i _ ↦ P.worstCaseFidelity_le_fidelity (UnitVec.ket i)
      _ = ∑ i : Fin d, fidelity σ (UnitVec.ket i).pureState := by simp_rw [hout_eq]
      _ = 1 := hsum_fid
  rw [← one_div, le_div_iff₀ hd_pos]
  linarith

/-- **Counterexample A to unrestricted `thm:optimal_fidelity_pbsp` (`main.tex:786-802`)**:
at `d = 64` (even) and `N = 1`, the exact global optimal fidelity over ALL `(64, 1)` deterministic
PBSP protocols is `F^* = 1/64` (attained by `eprDetPBSP 64 1`), yet
`4 · 1 · log₂(64) / 64 = 3/8 < 5/8 ≤ 1 - h(√(63/64))`. -/
theorem det_pbsp_fidelity_bound_counterexample_d64 :
    (∀ P : DeterministicPBSP 64 1, P.worstCaseFidelity ≤ (64 : ℝ)⁻¹) ∧
      (eprDetPBSP 64 1 (by norm_num) (by norm_num)).worstCaseFidelity = (64 : ℝ)⁻¹ ∧
      4 * (1 : ℝ) * Real.logb 2 (64 : ℝ) / (64 : ℝ) <
        1 - binaryEntropy (Real.sqrt (1 - (64 : ℝ)⁻¹)) := by
  refine ⟨fun P ↦ det_pbsp_one_port_fidelity_le (by norm_num) P, ?_, ?_⟩
  · have h := (eprDetPBSP 64 1 (by norm_num) (by norm_num)).worstCaseFidelity_eq_of_const
      (by norm_num)
      (fun ψ ↦ eprDetPBSP_fidelity (d := 64) (N := 1) (by norm_num) (by norm_num) ψ)
    norm_num at h
    simpa only [one_div] using h
  · have hlog64 : Real.logb 2 (64 : ℝ) = 6 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog64]
    let t : ℝ := 1 - Real.sqrt (1 - (64 : ℝ)⁻¹)
    have hsq_le : Real.sqrt (1 - (64 : ℝ)⁻¹) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsq_ge : (63 / 64 : ℝ) ≤ Real.sqrt (1 - (64 : ℝ)⁻¹) := by
      rw [show (63 / 64 : ℝ) = Real.sqrt ((63 / 64 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have ht0 : 0 ≤ t := by simp only [t]; linarith
    have ht1 : t ≤ (64 : ℝ)⁻¹ := by simp only [t]; linarith
    have hsqrt_t : Real.sqrt t ≤ (8 : ℝ)⁻¹ := by
      rw [show (8 : ℝ)⁻¹ = Real.sqrt ((8 : ℝ)⁻¹ ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hent : binaryEntropy (Real.sqrt (1 - (64 : ℝ)⁻¹)) ≤ 3 * (8 : ℝ)⁻¹ := by
      rw [← binaryEntropy_one_sub]
      calc
        binaryEntropy t ≤ 3 * Real.sqrt t :=
          binaryEntropy_le_three_mul_sqrt ht0 (by linarith)
        _ ≤ 3 * (8 : ℝ)⁻¹ := by linarith
    linarith

/-- **Counterexample B to unrestricted `thm:optimal_fidelity_pbsp` (`main.tex:786-802`)**:
at `d = 1` (odd) and `N = 1`, `eprDetPBSP 1 1` attains `F^* = 1`, yet
`4 · 1 · log₂(1) / 1 = 0 < 1 = 1 - h(√(1 - 1))`. -/
theorem det_pbsp_fidelity_bound_counterexample_d1 :
    (eprDetPBSP 1 1 (by norm_num) (by norm_num)).worstCaseFidelity = 1 ∧
      4 * (1 : ℝ) * Real.logb 2 (1 : ℝ) / (1 : ℝ) <
        1 - binaryEntropy (Real.sqrt (1 - 1)) := by
  refine ⟨?_, ?_⟩
  · have h := (eprDetPBSP 1 1 (by norm_num) (by norm_num)).worstCaseFidelity_eq_of_const
      (by norm_num)
      (fun ψ ↦ eprDetPBSP_fidelity (d := 1) (N := 1) (by norm_num) (by norm_num) ψ)
    norm_num at h
    exact h
  · simp

/-! ### Non-Signalling Optimality Bounds for EPR PBSP (Theorems 5.3 & 5.4) -/

/-- Bob's non-signalling abort projector `M_⊥(ψ) = ⨂_{i=1}^N (I - |ψ⟩⟨ψ|)_{B_i}`
(`eq:bob_bot`, `main.tex:891`). -/
noncomputable def bobFailProj (d N : ℕ) (ψ : UnitVec (Fin d)) :
    Matrix (PortReg d N) (PortReg d N) ℂ :=
  tensorFamily fun _ : Fin N ↦ 1 - ψ.pureState

/-- Helper: `Re(Tr(A * B)) ≥ 0` whenever `A` and `B` are positive semidefinite. -/
private theorem re_trace_mul_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hL
  have htr : (A * B).trace = (L * B * Lᴴ).trace := by
    rw [hL, Matrix.mul_assoc, trace_mul_comm Lᴴ, Matrix.mul_assoc]
  rw [htr]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same L).trace_nonneg).1

/-- Helper: `M_⊥(ψ)` is positive semidefinite. -/
private theorem posSemidef_bobFailProj {d N : ℕ} (ψ : UnitVec (Fin d)) :
    (bobFailProj d N ψ).PosSemidef :=
  posSemidef_tensorFamily fun _ ↦ posSemidef_one_sub_pureState ψ

/-- Helper: `I - M_⊥(ψ)` is positive semidefinite. -/
private theorem posSemidef_one_sub_bobFailProj {d N : ℕ} (ψ : UnitVec (Fin d)) :
    (1 - bobFailProj d N ψ).PosSemidef := by
  unfold bobFailProj
  rw [← tensorFamily_one]
  refine posSemidef_sub_tensorFamily (fun _ ↦ posSemidef_one_sub_pureState ψ)
    (fun _ ↦ Matrix.PosSemidef.one) fun _ ↦ ?_
  simpa only [sub_sub_cancel] using ψ.posSemidef_pureState

/-- Helper: `M_⊥(ψ) ≤ I_{B_{\bar{x}}} ⊗ (I - |ψ⟩⟨ψ|)_{B_x}` in the Loewner order. -/
private theorem posSemidef_single_sub_bobFailProj {d N : ℕ} (x : Fin N) (ψ : UnitVec (Fin d)) :
    ((tensorFamily fun i : Fin N ↦ if i = x then 1 - ψ.pureState else 1) -
      bobFailProj d N ψ).PosSemidef := by
  unfold bobFailProj
  refine posSemidef_sub_tensorFamily (fun _ ↦ posSemidef_one_sub_pureState ψ)
    (fun i ↦ by
      split_ifs
      · exact posSemidef_one_sub_pureState ψ
      · exact Matrix.PosSemidef.one)
    fun i ↦ ?_
  by_cases h : i = x
  · simp [h, Matrix.PosSemidef.zero]
  · simp only [h, ↓reduceIte, sub_sub_cancel]
    exact ψ.posSemidef_pureState

/-- Helper: `Re(Tr((M ⊗ M_⊥(ψ)) ρ)) ≤ Re(Tr((I - |ψ⟩⟨ψ|) * portTraceOut x ((M ⊗ I) ρ)))`. -/
private theorem trace_effect_bobFailProj_le {d N : ℕ} (x : Fin N) (ψ : UnitVec (Fin d))
    {M : Matrix (PortReg d N) (PortReg d N) ℂ} (hM : M.PosSemidef)
    {ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ} (hρ : ρ.PosSemidef) :
    ((M ⊗ₖ bobFailProj d N ψ) * ρ).trace.re ≤
      ((1 - ψ.pureState) * portTraceOut x ((M ⊗ₖ 1) * ρ)).trace.re := by
  let Ex : Matrix (PortReg d N) (PortReg d N) ℂ :=
    tensorFamily fun i : Fin N ↦ if i = x then 1 - ψ.pureState else 1
  have hdiff_nn : 0 ≤ ((M ⊗ₖ (Ex - bobFailProj d N ψ)) * ρ).trace.re :=
    re_trace_mul_nonneg (hM.kronecker (posSemidef_single_sub_bobFailProj x ψ)) hρ
  have hkr : M ⊗ₖ (Ex - bobFailProj d N ψ) = (M ⊗ₖ Ex) - (M ⊗ₖ bobFailProj d N ψ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [kroneckerMap_apply, mul_sub]
  rw [hkr, Matrix.sub_mul, trace_sub, Complex.sub_re] at hdiff_nn
  have hEx_eq : ((M ⊗ₖ Ex) * ρ).trace =
      ((1 - ψ.pureState) * portTraceOut x ((M ⊗ₖ 1) * ρ)).trace := by
    rw [trace_mul_portTraceOut x (1 - ψ.pureState) ((M ⊗ₖ 1) * ρ), ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← hEx_eq]
  linarith

/-- Helper: `Tr((I_A ⊗ M_⊥(ψ)) Φ_EPR) = (1 - 1 / d) ^ N` (`main.tex:896-898`). -/
private theorem trace_one_kronecker_bobFailProj_epr {d N : ℕ} (hd : 0 < d) (ψ : UnitVec (Fin d)) :
    (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ bobFailProj d N ψ) *
        eprResourceState d N hd).trace =
      (((1 - (d : ℝ)⁻¹) ^ N : ℝ) : ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [bobFailProj, trace_one_kronecker_tensorFamily_eprResourceState hd]
  have htr : (1 - ψ.pureState).trace = (d : ℂ) - 1 := by
    rw [trace_sub, trace_one, Fintype.card_fin, ψ.isDensityMatrix_pureState.trace_eq_one]
  simp only [htr, sub_div, div_self hd_ne, one_div, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  rfl

/-- Helper: left Kronecker product distributes over finite sums. -/
private theorem sum_kronecker_left_opt {α ι κ : Type*}
    (s : Finset α) (f : α → Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, (f a ⊗ₖ B) := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [kroneckerMap_apply, Finset.sum_mul]

/-- **Theorem 5.3 (`thm:optimal_prob_pbsp`, `main.tex:880-913`) — pointwise form**:
any correct `(d, N)` probabilistic PBSP protocol using `N` maximally entangled resource states
has success probability `P.successProb ψ ≤ 1 - (1 - 1/d)^N` on every input state `ψ`. -/
theorem prob_pbsp_epr_optimal_pointwise {d N : ℕ} (hd : 0 < d) (P : ProbabilisticPBSP d N)
    (hres : P.resource = eprResourceState d N hd) (hcorr : P.IsCorrect) (ψ : UnitVec (Fin d)) :
    P.successProb ψ ≤ 1 - (1 - (d : ℝ)⁻¹) ^ N := by
  have hzero (x : Fin N) :
      (((P.measure ψ).effect (some x) ⊗ₖ bobFailProj d N ψ) * P.resource).trace.re = 0 := by
    apply le_antisymm
    · have hle := trace_effect_bobFailProj_le x ψ ((P.measure ψ).posSemidef (some x))
        P.isDensity_resource.posSemidef
      rw [← P.unnormPortState_eq ψ x, hcorr ψ x, Matrix.mul_smul] at hle
      have horth : (1 - ψ.pureState) * ψ.pureState = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, ψ.pureState_mul_self, sub_self]
      rw [horth, smul_zero, trace_zero, Complex.zero_re] at hle
      exact hle
    · exact re_trace_mul_nonneg
        (((P.measure ψ).posSemidef (some x)).kronecker (posSemidef_bobFailProj ψ))
        P.isDensity_resource.posSemidef
  have hsplit_bot :
      (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ bobFailProj d N ψ) * P.resource).trace.re =
      (((P.measure ψ).effect none ⊗ₖ bobFailProj d N ψ) * P.resource).trace.re := by
    have hsum : (P.measure ψ).effect none + ∑ x : Fin N, (P.measure ψ).effect (some x) = 1 := by
      simpa only [Fintype.sum_option] using (P.measure ψ).sum_effect
    rw [← hsum, Matrix.add_kronecker, sum_kronecker_left_opt, Matrix.add_mul, Finset.sum_mul,
      trace_add, trace_sum, Complex.add_re, Complex.re_sum]
    simp_rw [hzero]
    simp
  have hbot_le_none :
      (((P.measure ψ).effect none ⊗ₖ bobFailProj d N ψ) * P.resource).trace.re ≤
      (((P.measure ψ).effect none ⊗ₖ 1) * P.resource).trace.re := by
    have hnn : 0 ≤ (((P.measure ψ).effect none ⊗ₖ (1 - bobFailProj d N ψ)) * P.resource).trace.re :=
      re_trace_mul_nonneg
        (((P.measure ψ).posSemidef none).kronecker (posSemidef_one_sub_bobFailProj ψ))
        P.isDensity_resource.posSemidef
    have hkr : (P.measure ψ).effect none ⊗ₖ (1 - bobFailProj d N ψ) =
        ((P.measure ψ).effect none ⊗ₖ 1) - ((P.measure ψ).effect none ⊗ₖ bobFailProj d N ψ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [kroneckerMap_apply, mul_sub]
    rw [hkr, Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
    linarith
  have hnone_eq :
      (((P.measure ψ).effect none ⊗ₖ 1) * P.resource).trace.re = 1 - P.successProb ψ := by
    have hsum : (P.measure ψ).effect none + ∑ x : Fin N, (P.measure ψ).effect (some x) = 1 := by
      simpa only [Fintype.sum_option] using (P.measure ψ).sum_effect
    have htot :
        (((P.measure ψ).effect none ⊗ₖ 1) * P.resource).trace.re + P.successProb ψ = 1 := by
      rw [P.successProb_eq]
      simp_rw [P.portProb_eq, P.unnormPortState_eq, trace_portTraceOut]
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← sum_kronecker_left_opt,
        ← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.add_kronecker, hsum,
        Matrix.one_kronecker_one, Matrix.one_mul, P.isDensity_resource.trace_eq_one,
        Complex.one_re]
    linarith
  have hepr :
      (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ bobFailProj d N ψ) * P.resource).trace.re =
      (1 - (d : ℝ)⁻¹) ^ N := by
    rw [hres, trace_one_kronecker_bobFailProj_epr hd ψ, Complex.ofReal_re]
  linarith

/-- **Theorem 5.3 (`thm:optimal_prob_pbsp`, `main.tex:880-913`)**:
any `(d, N, p)` probabilistic PBSP protocol with `N` maximally entangled resource states satisfies
`p ≤ 1 - (1 - 1/d)^N`. -/
theorem prob_pbsp_epr_optimal {d N : ℕ} (hd : 0 < d) (P : ProbabilisticPBSP d N)
    (hres : P.resource = eprResourceState d N hd) {p : ℝ} (hp : P.AchievesSuccessProb p) :
    p ≤ 1 - (1 - (d : ℝ)⁻¹) ^ N := by
  let ψ₀ : UnitVec (Fin d) := UnitVec.ket ⟨0, hd⟩
  exact (hp.2 ψ₀).trans (prob_pbsp_epr_optimal_pointwise hd P hres hp.1 ψ₀)

/-- **Theorem 5.4 (`thm:optimal_fidelity_pbsp_2`, `main.tex:917-950`) — pointwise form**:
any `(d, N)` deterministic PBSP protocol with `N` maximally entangled resource states satisfies
`F(Φ(ψ), |ψ⟩⟨ψ|) ≤ 1 - (1 - 1/d)^N` on every input state `ψ`. -/
theorem det_pbsp_epr_optimal_pointwise {d N : ℕ} (hd : 0 < d) (P : DeterministicPBSP d N)
    (hres : P.resource = eprResourceState d N hd) (ψ : UnitVec (Fin d)) :
    fidelity (P.outputState ψ) ψ.pureState ≤ 1 - (1 - (d : ℝ)⁻¹) ^ N := by
  have hepr :
      (1 - (d : ℝ)⁻¹) ^ N =
        (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ bobFailProj d N ψ) *
          P.resource).trace.re := by
    rw [hres, trace_one_kronecker_bobFailProj_epr hd ψ, Complex.ofReal_re]
  have hsum :
      (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ bobFailProj d N ψ) * P.resource).trace.re =
        ∑ x : Fin N, (((P.measure ψ).effect x ⊗ₖ bobFailProj d N ψ) * P.resource).trace.re := by
    rw [← (P.measure ψ).sum_effect, sum_kronecker_left_opt, Finset.sum_mul, trace_sum,
      Complex.re_sum]
  have hle :
      (1 - (d : ℝ)⁻¹) ^ N ≤
        ∑ x : Fin N, ((1 - ψ.pureState) * P.unnormPortState ψ x).trace.re := by
    rw [hepr, hsum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [P.unnormPortState_eq]
    exact trace_effect_bobFailProj_le x ψ ((P.measure ψ).posSemidef x)
      P.isDensity_resource.posSemidef
  have hrhs :
      ∑ x : Fin N, ((1 - ψ.pureState) * P.unnormPortState ψ x).trace.re =
        1 - fidelity (P.outputState ψ) ψ.pureState := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, ← P.outputState_eq_sum, Matrix.sub_mul,
      Matrix.one_mul, trace_sub, Complex.sub_re,
      (P.isDensityMatrix_outputState ψ).trace_eq_one, Complex.one_re, fidelity_comm,
      fidelity_pureState_left_eq_trace ψ (P.isDensityMatrix_outputState ψ).posSemidef]
  linarith

/-- **Theorem 5.4 (`thm:optimal_fidelity_pbsp_2`, `main.tex:917-950`)**:
any `(d, N)` deterministic PBSP protocol using `N` maximally entangled resource states satisfies
`F_wc(P) ≤ 1 - (1 - 1/d)^N`. -/
theorem det_pbsp_epr_optimal {d N : ℕ} (hd : 0 < d) (P : DeterministicPBSP d N)
    (hres : P.resource = eprResourceState d N hd) :
    P.worstCaseFidelity ≤ 1 - (1 - (d : ℝ)⁻¹) ^ N := by
  let ψ₀ : UnitVec (Fin d) := UnitVec.ket ⟨0, hd⟩
  exact (P.worstCaseFidelity_le_fidelity ψ₀).trans
    (det_pbsp_epr_optimal_pointwise hd P hres ψ₀)

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate joint non-vacuity witness for `QubitQRAC` and `nayak_bound` at
`n = 2, m = 1, p = 1/2`. -/
theorem nonvacuity_qrac_2_1 :
    ∃ C : QubitQRAC 2 1 (2⁻¹ : ℝ),
      (2 : ℝ) * (1 - binaryEntropy (2⁻¹ : ℝ)) ≤ (1 : ℝ) ∧
        (C.measure 0).densityProb (C.encode (fun _ ↦ true)) true = (2⁻¹ : ℝ) := by
  let ι := Fin 1 → Bool
  let ρ₀ : Matrix ι ι ℂ := (UnitVec.ket (fun _ : Fin 1 ↦ false)).pureState
  have hρ₀ : IsDensityMatrix ρ₀ := (UnitVec.ket (fun _ : Fin 1 ↦ false)).isDensityMatrix_pureState
  let halfPOVM : POVM Bool ι :=
    { effect := fun _ ↦ (2⁻¹ : ℝ) • (1 : Matrix ι ι ℂ)
      posSemidef := fun _ ↦ Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      sum_effect := by rw [Fintype.sum_bool, ← add_smul]; norm_num }
  let C : QubitQRAC 2 1 (2⁻¹ : ℝ) :=
    { encode := fun _ ↦ ρ₀
      isDensity := fun _ ↦ hρ₀
      measure := fun _ ↦ halfPOVM
      success_ge := fun x i ↦ by
        simp only [POVM.densityProb, halfPOVM, Matrix.smul_mul, Matrix.one_mul, trace_smul,
          hρ₀.trace_eq_one, Complex.real_smul, mul_one, Complex.ofReal_re, le_refl] }
  refine ⟨C, by simpa only [Nat.cast_ofNat, Nat.cast_one] using nayak_bound le_rfl (by norm_num) C,
    ?_⟩
  simp only [C, POVM.densityProb, halfPOVM, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    hρ₀.trace_eq_one, Complex.real_smul, mul_one, Complex.ofReal_re]

/-- Non-degenerate joint non-vacuity witness for `ProbabilisticPBSP`, `DeterministicPBSP`,
`prob_pbsp_epr_optimal`, `det_pbsp_epr_optimal`, and `det_pbsp_fidelity_uphp_bound` at
`d = 2, N = 2` (exact `p = F_wc = 3/4`). -/
theorem nonvacuity_pbsp_2_2 :
    (eprProbPBSP 2 2 (by norm_num)).AchievesSuccessProb (3 / 4 : ℝ) ∧
      (eprDetPBSP 2 2 (by norm_num) (by norm_num)).worstCaseFidelity = (3 / 4 : ℝ) := by
  refine ⟨⟨eprProbPBSP_isCorrect (by norm_num), fun ψ ↦ ?_⟩, ?_⟩
  · rw [eprProbPBSP_successProb (by norm_num) ψ]
    norm_num
  · have h := (eprDetPBSP 2 2 (by norm_num) (by norm_num)).worstCaseFidelity_eq_of_const
      (by norm_num)
      (fun ψ ↦ eprDetPBSP_fidelity (d := 2) (N := 2) (by norm_num) (by norm_num) ψ)
    norm_num at h
    exact h

/-- Non-degenerate joint non-vacuity witness for `IsApproxUPHP`, `uphp_memory_lower_bound`, and
`uphp_memory_lower_bound_two_eps` at `d = 2`, `m = 16`, `ε = 1/4`. -/
theorem nonvacuity_uphp_2_16 :
    IsApproxUPHP 2 16 (4⁻¹ : ℝ)
      (pbspProcessor (eprDetPBSP 2 2 (by norm_num) (by norm_num)) (by norm_num)) := by
  have h := eprDetPBSP_to_uphp (d := 2) (N := 2) (by norm_num) (by norm_num)
  have hval : (1 - ((2 : ℕ) : ℝ)⁻¹) ^ 2 = (4⁻¹ : ℝ) := by norm_num
  rw [hval] at h
  exact h

/-- Non-degenerate non-vacuity witness for `ProbabilisticPBT` and `DeterministicPBT` at
`d = 2, N = 2`. -/
theorem nonvacuity_pbt_2_2 :
    Nonempty (ProbabilisticPBT 2 2) ∧ Nonempty (DeterministicPBT 2 2) := by
  let ι := Fin 2 × PortReg 2 2
  let M_prob : POVM (Option (Fin 2)) ι :=
    { effect := fun o ↦ if o = none then 1 else 0
      posSemidef := fun o ↦ by
        split_ifs
        · exact Matrix.PosSemidef.one
        · exact Matrix.PosSemidef.zero
      sum_effect := by rw [Fintype.sum_option]; simp }
  let M_det : POVM (Fin 2) ι :=
    { effect := fun x ↦ if x = 0 then 1 else 0
      posSemidef := fun x ↦ by
        split_ifs
        · exact Matrix.PosSemidef.one
        · exact Matrix.PosSemidef.zero
      sum_effect := by simp }
  exact ⟨⟨⟨eprResourceState 2 2 (by norm_num),
      isDensityMatrix_eprResourceState 2 2 (by norm_num), M_prob⟩⟩,
    ⟨⟨eprResourceState 2 2 (by norm_num),
      isDensityMatrix_eprResourceState 2 2 (by norm_num), M_det⟩⟩⟩

/-- Non-vacuity witness for `IsUPQP` (exact `d = 1, m = 2`) and `IsApproxUPQP`
(`d = 2, m = 2, ε = 1`). -/
theorem nonvacuity_upqp :
    IsUPQP 1 2 (QuantumChannel.id (Fin 1 × Fin 2)) ∧
      IsApproxUPQP 2 2 1 (QuantumChannel.id (Fin 2 × Fin 2)) := by
  constructor
  · intro U
    refine ⟨UnitVec.ket 0, fun ρ _ ↦ ?_⟩
    simp only [QuantumChannel.id_apply, partialTraceRight_kronecker,
      (UnitVec.ket (0 : Fin 2)).isDensityMatrix_pureState.trace_eq_one, one_smul]
    have hUU : (U : Matrix (Fin 1) (Fin 1) ℂ) * (U : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp U.2
      rwa [Matrix.star_eq_conjTranspose] at h
    ext i j
    fin_cases i; fin_cases j
    have h00 := congrFun (congrFun hUU 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00 ⊢
    calc
      ρ 0 0 = ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (U : Matrix (Fin 1) (Fin 1) ℂ)ᴴ 0 0) * ρ 0 0 :=
        by rw [h00, one_mul]
      _ = (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * ρ 0 0 * (U : Matrix (Fin 1) (Fin 1) ℂ)ᴴ 0 0 := by
        ring
  · intro U
    refine ⟨UnitVec.ket 0, ?_⟩
    have hle := diamondNorm_sub_le_two
      (upqpInducedChannel (QuantumChannel.id (Fin 2 × Fin 2)) (UnitVec.ket 0))
      (QuantumChannel.conjUnitary U)
    linarith

end Papers.arxiv_2402_18356
