module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15540.ProductFormula

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C QAOA Sequence Recovery and Eq. (28) Formalization Note (`arXiv:2403.15540`)

This module formalizes Appendix C (Eqs. C1–C6), recovering an explicit depth-`p = r · 5^{k-1}`
QAOA angle sequence `(γ, β)` whose state matches `S_{2k}(t/r)^r |+⟩^{⊗ n}` up to a unit-modulus
global phase, together with a compiling counterexample (`eq28_literal_angles_counterexample`) for
the transposed angle-recovery formula printed in Eq. (28) (`main.tex:343`).

## Main definitions

- `recoveredQaoaGamma`, `recoveredQaoaBeta`: exact QAOA angles recovered from any `S_2` time
  schedule (Appendix C).

## Main results

- `s2Matrix_list_prod_eq_alternating`: grouping adjacent `exp(c H₂)` factors across `S_2` steps.
- `suzuki_pow_apply_plusState_eq_phase_qaoaState`: exact recovery of a depth-`r Υ_{2k}` QAOA state
  up to a global phase from `S_{2k}(t/r)^r |+⟩^{⊗ n}`.
- `suzuki_pow_overlap_eq_qaoaOverlap`: exact target-overlap equality between the trotterized CTQW
  and the recovered QAOA circuit.
- `eq28_literal_angles_counterexample`: counterexample at `n = 2, p = 1, t₁ = π` for the literal
  Eq. (28) angles.
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset

/-! ### Appendix C: QAOA sequence recovery from trotterized CTQW & Eq. (28) note -/

/-- Exact QAOA `γ` angles recovered from an `S_2` time schedule `ts` (Appendix C):
`γ_j = ts[j]`. -/
def recoveredQaoaGamma (ts : List ℝ) (j : Fin ts.length) : ℝ := ts[j]

/-- Exact QAOA `β` angles recovered from an `S_2` time schedule `ts` with mixer scale `α`
(Appendix C): `β_0 = α · ts[0] / 2` and `β_j = α · (ts[j-1] + ts[j]) / 2` for `j ≥ 1`. -/
noncomputable def recoveredQaoaBeta (α : ℝ) (ts : List ℝ) (j : Fin ts.length) : ℝ :=
  if h : j.val = 0 then α * ts[0] / 2
  else α * (ts[j.val - 1]'(by omega) + ts[j.val]) / 2

/-- Grouping neighboring `exp(c H₂)` factors in a product of `S_2` steps (Appendix C, Eq. C3). -/
theorem s2Matrix_list_prod_eq_alternating {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : Matrix ι ι ℂ) (ts : List ℝ) (hts : ts ≠ []) :
    (ts.map fun s ↦ s2Matrix H₁ H₂ s).prod =
      (List.ofFn fun j : Fin ts.length ↦
        NormedSpace.exp ((((if h : j.val = 0 then ts[0] / 2
            else (ts[j.val - 1]'(by omega) + ts[j.val]) / 2) : ℝ) : ℂ) • H₂) *
          NormedSpace.exp ((ts[j] : ℂ) • H₁)).prod *
        NormedSpace.exp (((ts.getLast hts / 2 : ℝ) : ℂ) • H₂) := by
  induction ts with
  | nil => exact absurd rfl hts
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
        List.length_singleton, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, ↓reduceDIte,
        Fin.getElem_fin, List.getElem_cons_zero, List.getLast_singleton, s2Matrix_eq]
    | cons s' rest' =>
      have hne : s' :: rest' ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne
      rw [List.map_cons, List.prod_cons, hih]
      have hlast : (s :: s' :: rest').getLast hts = (s' :: rest').getLast hne := rfl
      rw [hlast]
      conv_rhs => rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      have hrest_ofFn :
          (List.ofFn fun j : Fin (s' :: rest').length ↦
            NormedSpace.exp ((((if h : j.val = 0 then (s' :: rest')[0] / 2
                else ((s' :: rest')[j.val - 1]'(by omega) + (s' :: rest')[j.val]) / 2) : ℝ) : ℂ) •
                H₂) *
              NormedSpace.exp (((s' :: rest')[j] : ℂ) • H₁)).prod =
          (NormedSpace.exp (((s' / 2 : ℝ) : ℂ) • H₂) * NormedSpace.exp ((s' : ℂ) • H₁)) *
            (List.ofFn fun j : Fin rest'.length ↦
              NormedSpace.exp ((((if h : (j.succ).val = 0 then (s' :: rest')[0] / 2
                  else ((s' :: rest')[(j.succ).val - 1]'(by simp) +
                    (s' :: rest')[(j.succ).val]) / 2) : ℝ) : ℂ) • H₂) *
                NormedSpace.exp (((s' :: rest')[j.succ] : ℂ) • H₁)).prod := by
        rw [List.ofFn_succ, List.prod_cons]
        simp
      rw [hrest_ofFn, s2Matrix_eq]
      have hexp_merge :
          NormedSpace.exp (((s / 2 : ℝ) : ℂ) • H₂) * NormedSpace.exp (((s' / 2 : ℝ) : ℂ) • H₂) =
            NormedSpace.exp ((((s + s') / 2 : ℝ) : ℂ) • H₂) := by
        rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl H₂).smul_left _).smul_right _),
          ← add_smul]
        congr 2; push_cast; ring
      have htail_eq :
          (List.ofFn fun j : Fin rest'.length ↦
            NormedSpace.exp ((((if h : (j.succ).val = 0 then (s' :: rest')[0] / 2
                else ((s' :: rest')[(j.succ).val - 1]'(by simp) +
                  (s' :: rest')[(j.succ).val]) / 2) : ℝ) : ℂ) • H₂) *
              NormedSpace.exp (((s' :: rest')[j.succ] : ℂ) • H₁)) =
          (List.ofFn fun j : Fin rest'.length ↦
            NormedSpace.exp ((((if h : (j.succ.succ).val = 0 then (s :: s' :: rest')[0] / 2
                else ((s :: s' :: rest')[(j.succ.succ).val - 1]'(by simp) +
                  (s :: s' :: rest')[(j.succ.succ).val]) / 2) : ℝ) : ℂ) • H₂) *
              NormedSpace.exp (((s :: s' :: rest')[j.succ.succ] : ℂ) • H₁)) := by
        congr 1
      rw [htail_eq]
      simp only [Fin.val_zero, ↓reduceDIte, Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel, List.getElem_cons_succ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (NormedSpace.exp (((s / 2 : ℝ) : ℂ) • H₂))
        (NormedSpace.exp (((s' / 2 : ℝ) : ℂ) • H₂)), hexp_merge]

/-- Appendix C (Eqs. C5–C6): `S_{2k}(t/r)^r |+⟩^{⊗ n}` equals a depth-`p = r · 5^{k-1}` QAOA
state up to a unit-modulus global phase, so its target overlap equals `qaoaOverlap`. -/
theorem suzuki_pow_apply_plusState_eq_phase_qaoaState (n : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (α t : ℝ) :
    ∃ (γ β : Fin (r * suzukiStages k) → ℝ) (φ : ℂ),
      ‖φ‖ = 1 ∧
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
        ((suzukiMatrix k ((-Complex.I) • zeroProjMatrix n)
          ((-Complex.I * (α : ℂ)) • mixerMatrix n) (t / r)) ^ r) (plusState n) =
        φ • qaoaState n (zeroBitString n) (r * suzukiStages k) γ β := by
  let tsStep : List ℝ := (suzukiTimes k).map (· * (t / (r : ℝ)))
  let ts : List ℝ := (List.replicate r tsStep).flatten
  have hlen : ts.length = r * suzukiStages k := by
    simp [ts, tsStep, List.length_flatten, List.map_replicate, List.sum_replicate,
      suzukiTimes_length hk]
  have hts_ne : ts ≠ [] := by
    intro h
    have h0 := congrArg List.length h
    rw [hlen, List.length_nil] at h0
    have hs : 0 < suzukiStages k := by rw [suzukiStages_eq]; positivity
    have : 0 < r * suzukiStages k := Nat.mul_pos (by omega) hs
    omega
  let H₁ : Matrix (BitString n) (BitString n) ℂ := (-Complex.I) • zeroProjMatrix n
  let H₂ : Matrix (BitString n) (BitString n) ℂ := (-Complex.I * (α : ℂ)) • mixerMatrix n
  have hpow_eq : (suzukiMatrix k H₁ H₂ (t / r)) ^ r = (ts.map fun s ↦ s2Matrix H₁ H₂ s).prod := by
    have hstep : suzukiMatrix k H₁ H₂ (t / r) = (tsStep.map fun s ↦ s2Matrix H₁ H₂ s).prod := by
      rw [suzukiMatrix_eq, List.map_map]
      rfl
    rw [hstep]
    have hrep : ∀ m : ℕ, ((tsStep.map fun s ↦ s2Matrix H₁ H₂ s).prod) ^ m =
        (((List.replicate m tsStep).flatten).map fun s ↦ s2Matrix H₁ H₂ s).prod := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, List.map_append,
          List.prod_append]
    exact hrep r
  let γ : Fin (r * suzukiStages k) → ℝ := fun j ↦ recoveredQaoaGamma ts (j.cast hlen.symm)
  let β : Fin (r * suzukiStages k) → ℝ := fun j ↦ recoveredQaoaBeta α ts (j.cast hlen.symm)
  let φ : ℂ := Complex.exp (-Complex.I * ((α * (ts.getLast hts_ne / 2) : ℝ) : ℂ) * (n : ℂ))
  refine ⟨γ, β, φ, ?_, ?_⟩
  · have harg : -Complex.I * ((α * (ts.getLast hts_ne / 2) : ℝ) : ℂ) * (n : ℂ) =
        ((-(α * (ts.getLast hts_ne / 2) * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [φ]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · rw [hpow_eq, s2Matrix_list_prod_eq_alternating H₁ H₂ ts hts_ne, map_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hphase_act :
        Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          (NormedSpace.exp (((ts.getLast hts_ne / 2 : ℝ) : ℂ) • H₂)) (plusState n) =
          φ • plusState n := by
      have hsm : (((ts.getLast hts_ne / 2 : ℝ) : ℂ) • H₂) =
          (-Complex.I * ((α * (ts.getLast hts_ne / 2) : ℝ) : ℂ)) • mixerMatrix n := by
        simp only [H₂, smul_smul]; congr 1; push_cast; ring
      rw [hsm]
      exact exp_mixer_apply_plusState n (α * (ts.getLast hts_ne / 2))
    rw [hphase_act, map_smul]
    congr 1
    rw [qaoaState_eq, qaoaUnitary_eq]
    congr 1
    have hofFn :
        (List.ofFn fun j : Fin ts.length ↦
          NormedSpace.exp ((((if h : j.val = 0 then ts[0] / 2
              else (ts[j.val - 1]'(by omega) + ts[j.val]) / 2) : ℝ) : ℂ) • H₂) *
            NormedSpace.exp ((ts[j] : ℂ) • H₁)) =
        (List.ofFn fun j : Fin (r * suzukiStages k) ↦
          qaoaLayer n (zeroBitString n) (γ j) (β j)) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro idx h1 h2
        simp only [List.getElem_ofFn, qaoaLayer_eq, H₁, H₂, zeroProjMatrix_eq, γ, β,
          recoveredQaoaGamma, recoveredQaoaBeta, Fin.cast_mk]
        congr 2
        · rw [smul_smul]; congr 1
          split_ifs with h0 <;> (push_cast; ring)
        · rw [smul_smul]; congr 1; ring
    rw [hofFn]

/-- Exact overlap equality between the trotterized CTQW and the recovered QAOA state. -/
theorem suzuki_pow_overlap_eq_qaoaOverlap (n : ℕ) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (α t : ℝ) :
    ∃ γ β : Fin (r * suzukiStages k) → ℝ,
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n))
        (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          ((suzukiMatrix k ((-Complex.I) • zeroProjMatrix n)
            ((-Complex.I * (α : ℂ)) • mixerMatrix n) (t / r)) ^ r) (plusState n))‖ ^ 2 =
        qaoaOverlap n (zeroBitString n) (r * suzukiStages k) γ β := by
  rcases suzuki_pow_apply_plusState_eq_phase_qaoaState n hk hr α t with ⟨γ, β, φ, hφ, hstate⟩
  refine ⟨γ, β, ?_⟩
  rw [hstate, inner_smul_right, norm_mul, hφ, one_mul, qaoaOverlap_eq]

/-! ### Formalization Note: Eq. (28) angle-recovery counterexample (`main.tex:343`) -/

private lemma exp_neg_I_pauliXAt_eq (θ : ℝ) (j : Fin 2) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliXAt 2 j) =
      (Complex.cos θ) • (1 : Matrix (BitString 2) (BitString 2) ℂ) -
        (Complex.I * Complex.sin θ) • pauliXAt 2 j := by
  have hact : ∀ z : BitString 2,
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliXAt 2 j) *ᵥ
          (Cslib.Quantum.ket z).ofLp =
        ((Complex.cos θ) • (1 : Matrix (BitString 2) (BitString 2) ℂ) -
          (Complex.I * Complex.sin θ) • pauliXAt 2 j) *ᵥ (Cslib.Quantum.ket z).ofLp := by
    intro z
    let z' : BitString 2 := Function.update z j (!z j)
    have hz' : Function.update z' j (!z' j) = z := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [z']
      · simp [z', Function.update_of_ne hi]
    have hiff1 : ∀ y : BitString 2, Function.update y j (!y j) = z ↔ y = z' := by
      intro y
      constructor
      · intro h
        funext i
        by_cases hi : i = j
        · subst hi
          have h0 := congrFun h i
          simp only [Function.update_self] at h0
          simp only [z', Function.update_self]
          rw [← h0, Bool.not_not]
        · have h0 := congrFun h i
          simp only [Function.update_of_ne hi] at h0
          simp only [z', Function.update_of_ne hi, h0]
      · intro h; rw [h, hz']
    have hiff2 : ∀ y : BitString 2, Function.update y j (!y j) = z' ↔ y = z := by
      intro y
      constructor
      · intro h
        funext i
        by_cases hi : i = j
        · subst hi
          have h0 := congrFun h i
          simp only [z', Function.update_self] at h0
          simpa using congrArg Bool.not h0
        · have h0 := congrFun h i
          simp only [z', Function.update_of_ne hi] at h0
          exact h0
      · intro h; rw [h]
    let vp : BitString 2 → ℂ := (Cslib.Quantum.ket z).ofLp + (Cslib.Quantum.ket z').ofLp
    let vm : BitString 2 → ℂ := (Cslib.Quantum.ket z).ofLp - (Cslib.Quantum.ket z').ofLp
    have hvp : ((-Complex.I * (θ : ℂ)) • pauliXAt 2 j) *ᵥ vp =
        (-Complex.I * (θ : ℂ)) • vp := by
      funext y
      rw [Matrix.smul_mulVec, Pi.smul_apply, pauliXAt_mulVec]
      simp only [vp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply,
        hiff1 y, hiff2 y]
      ring
    have hvm : ((-Complex.I * (θ : ℂ)) • pauliXAt 2 j) *ᵥ vm =
        (Complex.I * (θ : ℂ)) • vm := by
      funext y
      rw [Matrix.smul_mulVec, Pi.smul_apply, pauliXAt_mulVec]
      simp only [vm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply,
        hiff1 y, hiff2 y]
      ring
    have hkz : (Cslib.Quantum.ket z).ofLp = ((2 : ℂ)⁻¹) • (vp + vm) := by
      funext y
      simp only [vp, vm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hkz, Matrix.mulVec_smul, Matrix.mulVec_add, exp_mulVec_of_eigenvec hvp,
      exp_mulVec_of_eigenvec hvm]
    funext y
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, pauliXAt_mulVec, vp, vm, Pi.add_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, hiff1 y, hiff2 y]
    have hcos : Complex.cos θ =
        (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2 := by
      rw [Complex.cos]; congr 1; ring_nf
    have hsin : Complex.I * Complex.sin θ =
        (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) / 2 := by
      rw [Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; ring_nf; simp [Complex.I_sq]
    rw [hcos, hsin]
    ring
  ext y z
  have := congrFun (hact z) y
  simpa [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using this

/-- Counterexample for Eq. (28) (`main.tex:343`): at `n = 2`, `p = 1`, `t₁ = π`, and
`α = α*(2) = 5 / 16`, the literal Eq. (28) angles (`β₁ = t₁ = π`, `γ₁ = t₁ / 2 = π / 2`) give
overlap `1 / 4`, whereas `S_2(π) |+⟩^{⊗ 2}` gives `(1 + sin(5π / 16)^2) / 4 > 1 / 4`. -/
theorem eq28_literal_angles_counterexample :
    qaoaOverlap 2 (zeroBitString 2) 1 (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi) ≠
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString 2))
        (Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
          (s2Matrix ((-Complex.I) • zeroProjMatrix 2)
            ((-Complex.I * (alphaStar 2 : ℂ)) • mixerMatrix 2) Real.pi) (plusState 2))‖ ^ 2 := by
  -- Step 1: Evaluate the literal Eq. (28) overlap at β₁ = π, γ₁ = π/2: equals 1/4.
  have hlhs : qaoaOverlap 2 (zeroBitString 2) 1
      (fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi) = 1 / 4 := by
    rw [qaoaOverlap_eq, qaoaState_eq, qaoaUnitary_eq]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
      qaoaLayer_eq]
    have hmx : NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • mixerMatrix 2) = 1 := by
      have h1 := exp_mixer_add_int_mul_pi 2 0 1
      simp only [zero_add, Int.cast_one, one_mul, zpow_one, even_two, Even.neg_pow, one_pow,
        one_smul, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero] at h1
      exact h1
    rw [hmx, Matrix.one_mul]
    have hproj : NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
        targetProjMatrix 2 (zeroBitString 2)) *ᵥ (plusState 2).ofLp =
        (plusState 2).ofLp +
          (Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 1) •
            (targetProjMatrix 2 (zeroBitString 2) *ᵥ (plusState 2).ofLp) := by
      have hU_eq : ∀ c : ℂ,
          NormedSpace.exp (c • targetProjMatrix 2 (zeroBitString 2)) =
            1 + (Complex.exp c - 1) • targetProjMatrix 2 (zeroBitString 2) := by
        intro c
        have h1 : ∀ z : BitString 2,
            (NormedSpace.exp (c • targetProjMatrix 2 (zeroBitString 2)) *ᵥ
              (Cslib.Quantum.ket z).ofLp) =
            ((1 + (Complex.exp c - 1) • targetProjMatrix 2 (zeroBitString 2)) *ᵥ
              (Cslib.Quantum.ket z).ofLp) := by
          intro z
          by_cases hz : z = zeroBitString 2
          · subst hz
            have heig : (c • targetProjMatrix 2 (zeroBitString 2)) *ᵥ
                (Cslib.Quantum.ket (zeroBitString 2)).ofLp =
                c • (Cslib.Quantum.ket (zeroBitString 2)).ofLp := by
              funext y
              rw [Matrix.smul_mulVec, Pi.smul_apply, targetProjMatrix_mulVec]
              simp only [Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply, ↓reduceIte]
            rw [exp_mulVec_of_eigenvec heig]
            funext y
            rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
            simp only [Pi.add_apply, Pi.smul_apply, targetProjMatrix_mulVec, smul_eq_mul,
              Cslib.Quantum.ket_apply, ↓reduceIte]
            split_ifs <;> ring
          · have heig : (c • targetProjMatrix 2 (zeroBitString 2)) *ᵥ
                (Cslib.Quantum.ket z).ofLp = (0 : ℂ) • (Cslib.Quantum.ket z).ofLp := by
              funext y
              rw [Matrix.smul_mulVec, Pi.smul_apply, targetProjMatrix_mulVec]
              simp [Cslib.Quantum.ket_apply, Ne.symm hz]
            rw [exp_mulVec_of_eigenvec heig, Complex.exp_zero, one_smul]
            funext y
            rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
            simp only [Pi.add_apply, Pi.smul_apply, targetProjMatrix_mulVec]
            simp [Cslib.Quantum.ket_apply, Ne.symm hz]
        ext y z
        have := congrFun (h1 z) y
        simpa [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using this
      rw [hU_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hinner :
        inner ℂ (Cslib.Quantum.ket (zeroBitString 2))
          (Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
              targetProjMatrix 2 (zeroBitString 2))) (plusState 2)) =
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * ((2 : ℂ)⁻¹) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString 2)]
      · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, RCLike.inner_apply, map_one, mul_one,
          Matrix.ofLp_toEuclideanCLM, hproj, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          targetProjMatrix_mulVec, plusState_apply]
        have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
        rw [hsqrt]
        push_cast; ring
      · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, norm_mul]
    have hnorm_e : ‖Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_e, one_mul]
    norm_num
  -- Step 2: Evaluate S_2(π) overlap at α*(2) = 5/16: equals (1 + sin(5π/16)^2)/4 > 1/4.
  have halpha2 : alphaStar 2 = 5 / 16 := by
    rw [alphaStar_eq]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), binomProb_eq]
    norm_num
  set θ : ℝ := alphaStar 2 * (Real.pi / 2)
  have hθ : θ = 5 * Real.pi / 32 := by simp only [θ, halpha2]; ring
  have hS2_ovl :
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString 2))
        (Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
          (s2Matrix ((-Complex.I) • zeroProjMatrix 2)
            ((-Complex.I * (alphaStar 2 : ℂ)) • mixerMatrix 2) Real.pi) (plusState 2))‖ ^ 2 =
      (1 + Real.sin (2 * θ) ^ 2) / 4 := by
    rw [s2Matrix_eq]
    have hsm1 : (((Real.pi / 2 : ℝ) : ℂ) • ((-Complex.I * (alphaStar 2 : ℂ)) • mixerMatrix 2)) =
        (-Complex.I * (θ : ℂ)) • mixerMatrix 2 := by
      rw [smul_smul]; congr 1; simp only [θ]; push_cast; ring
    have hsm2 : ((Real.pi : ℂ) • ((-Complex.I) • zeroProjMatrix 2)) =
        (-Complex.I * (Real.pi : ℂ)) • zeroProjMatrix 2 := by
      rw [smul_smul]; congr 1; ring
    rw [hsm1, hsm2]
    have hright : Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • mixerMatrix 2)) (plusState 2) =
        Complex.exp (-Complex.I * (θ : ℂ) * (2 : ℂ)) • plusState 2 :=
      exp_mixer_apply_plusState 2 θ
    have hmid :
        Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • zeroProjMatrix 2)) (plusState 2) =
        plusState 2 - Cslib.Quantum.ket (zeroBitString 2) := by
      have hdecomp : plusState 2 =
          ((2 : ℂ)⁻¹) • Cslib.Quantum.ket (zeroBitString 2) +
            (plusState 2 - ((2 : ℂ)⁻¹) • Cslib.Quantum.ket (zeroBitString 2)) := by abel
      have heig1 : ((-Complex.I * (Real.pi : ℂ)) • zeroProjMatrix 2) *ᵥ
          (Cslib.Quantum.ket (zeroBitString 2)).ofLp =
          (-Complex.I * (Real.pi : ℂ)) • (Cslib.Quantum.ket (zeroBitString 2)).ofLp := by
        funext y
        rw [Matrix.smul_mulVec, Pi.smul_apply, zeroProjMatrix_eq, targetProjMatrix_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply, ↓reduceIte]
      have heig2 : ((-Complex.I * (Real.pi : ℂ)) • zeroProjMatrix 2) *ᵥ
          (plusState 2 - ((2 : ℂ)⁻¹) • Cslib.Quantum.ket (zeroBitString 2)).ofLp =
          (0 : ℂ) • (plusState 2 - ((2 : ℂ)⁻¹) • Cslib.Quantum.ket (zeroBitString 2)).ofLp := by
        funext y
        rw [Matrix.smul_mulVec, Pi.smul_apply, zeroProjMatrix_eq, targetProjMatrix_mulVec]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, plusState_apply,
          Cslib.Quantum.ket_apply, ↓reduceIte, zero_smul, Pi.zero_apply]
        have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
        rw [hsqrt]
        split_ifs <;> (push_cast; ring)
      have h1 : Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • zeroProjMatrix 2))
          (Cslib.Quantum.ket (zeroBitString 2)) = -Cslib.Quantum.ket (zeroBitString 2) := by
        ext y
        rw [Matrix.ofLp_toEuclideanCLM, exp_mulVec_of_eigenvec heig1]
        have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
          have : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
          rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
        rw [hexp]
        simp only [PiLp.neg_apply, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
        split_ifs <;> ring
      have h2 : Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • zeroProjMatrix 2))
          (plusState 2 - ((2 : ℂ)⁻¹) • Cslib.Quantum.ket (zeroBitString 2)) =
          plusState 2 - ((2 : ℂ)⁻¹) • Cslib.Quantum.ket (zeroBitString 2) := by
        ext y
        rw [Matrix.ofLp_toEuclideanCLM, exp_mulVec_of_eigenvec heig2, Complex.exp_zero, one_smul]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, h1, h2]
      ext y
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
    have hket0_act :
        inner ℂ (Cslib.Quantum.ket (zeroBitString 2))
          (Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • mixerMatrix 2))
            (Cslib.Quantum.ket (zeroBitString 2))) = (Complex.cos θ) ^ 2 := by
      have hmx2 : mixerMatrix 2 = pauliXAt 2 0 + pauliXAt 2 1 := by
        rw [mixerMatrix_eq, Fin.sum_univ_two]
      have hcomm : Commute ((-Complex.I * (θ : ℂ)) • pauliXAt 2 0)
          ((-Complex.I * (θ : ℂ)) • pauliXAt 2 1) :=
        ((pauliXAt_commute 2 0 1).smul_left _).smul_right _
      have hexp2 : NormedSpace.exp ((-Complex.I * (θ : ℂ)) • mixerMatrix 2) =
          ((Complex.cos θ) • (1 : Matrix (BitString 2) (BitString 2) ℂ) -
            (Complex.I * Complex.sin θ) • pauliXAt 2 0) *
          ((Complex.cos θ) • (1 : Matrix (BitString 2) (BitString 2) ℂ) -
            (Complex.I * Complex.sin θ) • pauliXAt 2 1) := by
        rw [hmx2, smul_add, Matrix.exp_add_of_commute _ _ hcomm,
          exp_neg_I_pauliXAt_eq θ 0, exp_neg_I_pauliXAt_eq θ 1]
      rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString 2)]
      · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, RCLike.inner_apply, map_one, mul_one,
          Matrix.ofLp_toEuclideanCLM, hexp2, ← Matrix.mulVec_mulVec]
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, pauliXAt_mulVec, smul_eq_mul, Cslib.Quantum.ket_apply]
        have hne0 : Function.update (zeroBitString 2) 0 (!zeroBitString 2 0) ≠ zeroBitString 2 := by
          intro h
          have := congrFun h 0
          simp [zeroBitString_apply] at this
        have hne1 : Function.update (zeroBitString 2) 1 (!zeroBitString 2 1) ≠ zeroBitString 2 := by
          intro h
          have := congrFun h 1
          simp [zeroBitString_apply] at this
        have hne01 :
            Function.update (Function.update (zeroBitString 2) 0 (!zeroBitString 2 0)) 1
              (!zeroBitString 2 1) ≠ zeroBitString 2 := by
          intro h
          have := congrFun h 0
          simp [zeroBitString_apply] at this
        simp [hne0, hne1, hne01, sq]
      · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hact_full :
        Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • mixerMatrix 2) *
            NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • zeroProjMatrix 2) *
            NormedSpace.exp ((-Complex.I * (θ : ℂ)) • mixerMatrix 2)) (plusState 2) =
        Complex.exp (-Complex.I * (θ : ℂ) * (2 : ℂ)) •
          (Complex.exp (-Complex.I * (θ : ℂ) * (2 : ℂ)) • plusState 2 -
            Matrix.toEuclideanCLM (n := BitString 2) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • mixerMatrix 2))
              (Cslib.Quantum.ket (zeroBitString 2))) := by
      rw [map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hright, map_smul, hmid, map_smul, map_sub]
      congr 1
      rw [exp_mixer_apply_plusState 2 θ]
      norm_num
    rw [hact_full, inner_smul_right, norm_mul]
    have hnorm_phase : ‖Complex.exp (-Complex.I * (θ : ℂ) * (2 : ℂ))‖ = 1 := by
      have : -Complex.I * (θ : ℂ) * (2 : ℂ) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_phase, one_mul, inner_sub_right, inner_smul_right, hket0_act]
    have h0plus : inner ℂ (Cslib.Quantum.ket (zeroBitString 2)) (plusState 2) = (2 : ℂ)⁻¹ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString 2)]
      · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, RCLike.inner_apply, map_one, mul_one,
          plusState_apply]
        have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
        rw [hsqrt]
        norm_num
      · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0plus]
    have hval :
        Complex.exp (-Complex.I * (θ : ℂ) * (2 : ℂ)) * (2 : ℂ)⁻¹ - (Complex.cos θ) ^ 2 =
          ((-1 / 2 : ℝ) : ℂ) + ((-(Real.sin (2 * θ) / 2) : ℝ) : ℂ) * Complex.I := by
      have hexp : Complex.exp (-Complex.I * (θ : ℂ) * (2 : ℂ)) =
          (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
        have harg : -Complex.I * (θ : ℂ) * (2 : ℂ) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp, ← Complex.ofReal_cos]
      have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      rw [hcos2]
      push_cast; ring
    rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  rw [hlhs, hS2_ovl]
  have hsin_pos : 0 < Real.sin (2 * θ) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · rw [hθ]; positivity
    · rw [hθ]; linarith [Real.pi_pos]
  have hsq_pos : 0 < Real.sin (2 * θ) ^ 2 := sq_pos_of_pos hsin_pos
  linarith

end Papers.arxiv_2403_15540
