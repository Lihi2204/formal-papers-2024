module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14076/README.md.
-/

public import Papers.arxiv_2401_14076.Security
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# Counterexample to Equation (23) in Hybrid 1 (`paper.md:290-294`)

Section 3.8 of Shida Shamsazad, *Quantum Resistant Ciphertext-Policy Attribute-Based Encryption
Scheme with Flexible Access Structure* (`arXiv:2401.14076`, `paper.md:290-294`) stops the security
proof after Hybrid 1 (where `(PK_0, {PK_i}, {SK_u})` are uniform in `R_q`) and asserts in
Equation (23) that `Pr(b = b') = 1/2` identically in Hybrid 1.

This module proves that Equation (23) is false as stated: on the valid parameter set
`n = 1`, `p = 3`, `q = 7`, `U = 1` with the non-degenerate centered binomial noise distribution
`CBD_1` on `{-1, 0, 1} ⊆ ℤ_7` (`P(-1) = 1/4, P(0) = 1/2, P(1) = 1/4`), the 0-query adaptive
adversary `hybrid1Distinguisher` that submits `(leaf 0, 0, 1)` and outputs `decide (ct.cMain ≠ 0)`
wins Hybrid 1 with exact probability `15 / 28 > 1 / 2`.

This explains why the faithful formalization of Theorem 5 in `Papers.arxiv_2401_14076.Security`
introduces the second Ring-LWE hybrid (`ctHopReduction`) over the encryption randomness `r`.

## Main definitions

* `Papers.arxiv_2401_14076.hybrid1CounterexampleParams`: concrete valid `CPABEParams`
  (`n = 1`, `p = 3`, `q = 7`, `U = 1`).
* `Papers.arxiv_2401_14076.cbd1Noise`: centered binomial noise `b₁ - b₂ ∈ {-1, 0, 1} ⊆ ℤ_7`.
* `Papers.arxiv_2401_14076.hybrid1Distinguisher`: 0-query admissible adaptive adversary testing
  `ct.cMain ≠ 0`.

## Main results

* `Papers.arxiv_2401_14076.eq_23_hybrid1_counterexample`: in Hybrid 1
  (`ModuleLWE.randomGame (keyHopReduction ...)`), `hybrid1Distinguisher` wins with exact
  probability `15 / 28`, strictly exceeding `1 / 2`.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Probability

local instance instNeZeroHybrid1ParamsQ (params : CPABEParams) : NeZero params.q :=
  params.neZero_q

/-- Concrete valid CP-ABE parameters (`n = 1`, `p = 3`, `q = 7`, `U = 1`) for the Hybrid 1
counterexample to Equation (23) (`paper.md:290-294`). -/
@[expose]
def hybrid1CounterexampleParams : CPABEParams where
  n := 1
  p := 3
  q := 7
  numAttrs := 1
  hn := by decide
  hp := by decide
  hq := by decide
  hp_gt_two := by decide
  hp_lt_q := by decide
  hU := by decide

/-- Non-degenerate centered binomial noise `CBD_1` on `{-1, 0, 1} ⊆ ℤ_7` (`P(-1) = 1/4`,
`P(0) = 1/2`, `P(1) = 1/4`), sampled as the difference of two independent fair bits. -/
noncomputable def cbd1Noise : ProbComp (Fin 1 → ZMod 7) := do
  let b₁ ← ProbComp.uniform Bool
  let b₂ ← ProbComp.uniform Bool
  return fun _ => (if b₁ then (1 : ZMod 7) else 0) - (if b₂ then (1 : ZMod 7) else 0)

/-- Zero-query admissible adaptive adversary against `hybrid1CounterexampleParams`: submits
`T = leaf 0`, `M_0 = 0`, `M_1 = 1` in Phase 1, and in Phase 2 guesses `b = 1` iff `C ≠ 0`. -/
def hybrid1Distinguisher : AdaptiveAdversary hybrid1CounterexampleParams 0 Unit where
  phase1 _ :=
    pure ({ tree := .leaf ⟨0, by decide⟩
            msg₀ := embedMsg (0 : Rp 1 3)
            msg₁ := embedMsg (1 : Rp 1 3) }, ())
  phase2 _ ct := pure (decide (ct.cMain ≠ 0))

private def rqOneEquiv : Rq 1 7 ≃ ZMod 7 where
  toFun x := x.coeffs 0
  invFun c := Negacyclic.ofCoeffs (fun _ => c)
  left_inv x := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  right_inv _ := rfl

private theorem rqOne_mul_coeffs_zero (a b : Rq 1 7) :
    (a * b).coeffs 0 = a.coeffs 0 * b.coeffs 0 := by
  rw [Negacyclic.coeffs_mul]
  simp [negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]

private theorem rqOne_eq_zero_iff (a : Rq 1 7) : a = 0 ↔ a.coeffs 0 = 0 := by
  constructor
  · intro h; simp [h, Negacyclic.coeffs_zero]
  · intro h
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa [Negacyclic.coeffs_zero] using h

private theorem embedMsg_zero_coeffs_zero :
    (embedMsg (0 : Rp 1 3) : Rq 1 7).coeffs 0 = 0 := by
  simp [embedMsg_coeffs, Negacyclic.coeffs_zero]

private theorem embedMsg_one_coeffs_zero :
    (embedMsg (1 : Rp 1 3) : Rq 1 7).coeffs 0 = 1 := by
  simp only [embedMsg_coeffs, Negacyclic.coeffs_one, Fin.val_eq_zero, ↓reduceIte, ZMod.natCast_val]
  decide

private def hybrid1Pred (pk0 r : ZMod 7) (b₁ b₂ bit : Bool) : Bool :=
  decide (pk0 * r + (3 : ZMod 7) *
    ((if b₁ then (1 : ZMod 7) else 0) - (if b₂ then (1 : ZMod 7) else 0)) +
    (if bit then (1 : ZMod 7) else 0) ≠ 0) == bit

private def hybrid1BoolCount (pk0 r : ZMod 7) : ℕ :=
  (if hybrid1Pred pk0 r false false false then 1 else 0) +
  (if hybrid1Pred pk0 r false false true then 1 else 0) +
  (if hybrid1Pred pk0 r false true false then 1 else 0) +
  (if hybrid1Pred pk0 r false true true then 1 else 0) +
  (if hybrid1Pred pk0 r true false false then 1 else 0) +
  (if hybrid1Pred pk0 r true false true then 1 else 0) +
  (if hybrid1Pred pk0 r true true false then 1 else 0) +
  (if hybrid1Pred pk0 r true true true then 1 else 0)

private theorem hybrid1BoolCount_eq_sum (pk0 r : ZMod 7) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ bit : Bool,
      if true = hybrid1Pred pk0 r b₁ b₂ bit then (1 : ENNReal) else 0) =
      (hybrid1BoolCount pk0 r : ENNReal) := by
  simp only [Fintype.sum_bool, hybrid1BoolCount, Nat.cast_add]
  have hterm : ∀ b₁ b₂ bit : Bool,
      (if true = hybrid1Pred pk0 r b₁ b₂ bit then (1 : ENNReal) else 0) =
        ((if hybrid1Pred pk0 r b₁ b₂ bit = true then (1 : ℕ) else 0) : ENNReal) := by
    intro b₁ b₂ bit
    cases hybrid1Pred pk0 r b₁ b₂ bit <;> simp
  simp only [hterm, apply_ite (Nat.cast : ℕ → ENNReal), Nat.cast_zero]
  ac_rfl

private theorem hybrid1_row_count (pk0 : ZMod 7) :
    (∑ r : ZMod 7, hybrid1BoolCount pk0 r) = if pk0 = 0 then 42 else 28 := by
  fin_cases pk0 <;> decide

private theorem hybrid1_total_count :
    (∑ pk0 : ZMod 7, ∑ r : ZMod 7, hybrid1BoolCount pk0 r) = 210 := by
  simp_rw [hybrid1_row_count]
  decide

private theorem hybrid1_game_eq_reduced :
    ModuleLWE.randomGame
      (keyHopReduction hybrid1CounterexampleParams cbd1Noise 0
        (isLogAdmissible hybrid1CounterexampleParams) hybrid1Distinguisher) =
      (PMF.uniformOfFintype (ZMod 7)).bind fun pk0 =>
      (PMF.uniformOfFintype (ZMod 7)).bind fun r =>
      (PMF.uniformOfFintype Bool).bind fun b₁ =>
      (PMF.uniformOfFintype Bool).bind fun b₂ =>
      (PMF.uniformOfFintype Bool).map fun bit =>
        hybrid1Pred pk0 r b₁ b₂ bit := by
  have hvalid :
      isTreeValid hybrid1CounterexampleParams
        (AccessTree.leaf (⟨0, by decide⟩ : Fin hybrid1CounterexampleParams.numAttrs)) = true := by
    rw [isTreeValid_eq_true_iff]
    exact ⟨AccessTree.isWellFormed_leaf _ _, AccessTree.hasDistinctLeaves_leaf _⟩
  have hadm :
      isLogAdmissible hybrid1CounterexampleParams
        (AccessTree.leaf (⟨0, by decide⟩ : Fin hybrid1CounterexampleParams.numAttrs))
        (fun _ : Fin 0 => (∅ : Finset (Fin hybrid1CounterexampleParams.numAttrs))) = true := by
    rw [isLogAdmissible_eq_true_iff]
    intro id
    exact Fin.elim0 id
  have hrq_unif : PMF.uniformOfFintype (Rq 1 7) =
      (PMF.uniformOfFintype (ZMod 7)).map rqOneEquiv.symm :=
    (PMF.uniformOfFintype_map_equiv rqOneEquiv.symm).symm
  rw [keyHop_randomGame_eq hybrid1CounterexampleParams cbd1Noise 0
    (isLogAdmissible hybrid1CounterexampleParams) hybrid1Distinguisher]
  have hplay := playAfterSetup_eval_of_pure_cMain hybrid1CounterexampleParams cbd1Noise 0
    (isLogAdmissible hybrid1CounterexampleParams)
    (.leaf ⟨0, by decide⟩)
    (embedMsg (0 : Rp hybrid1CounterexampleParams.n hybrid1CounterexampleParams.p))
    (embedMsg (1 : Rp hybrid1CounterexampleParams.n hybrid1CounterexampleParams.p)) ()
    (fun c => decide (c ≠ 0)) hvalid hadm
  change ((PMF.uniformOfFintype
      (Rq hybrid1CounterexampleParams.n hybrid1CounterexampleParams.q)).bind fun a' =>
    (PMF.uniformOfFintype (Rq hybrid1CounterexampleParams.n hybrid1CounterexampleParams.q)).bind
      fun pk0 =>
    (PMF.uniformOfFintype (Fin hybrid1CounterexampleParams.numAttrs →
      Rq hybrid1CounterexampleParams.n hybrid1CounterexampleParams.q)).bind fun pkAttr =>
    (PMF.uniformOfFintype (Fin hybrid1CounterexampleParams.numAttrs →
      Rq hybrid1CounterexampleParams.n hybrid1CounterexampleParams.q)).bind fun aAttr =>
    (PMF.uniformOfFintype (Fin 0 →
      Rq hybrid1CounterexampleParams.n hybrid1CounterexampleParams.q)).bind fun uVec =>
    (PMF.uniformOfFintype (Fin 0 →
      Rq hybrid1CounterexampleParams.n hybrid1CounterexampleParams.q)).bind fun skUVec =>
      ProbComp.eval (playAfterSetup hybrid1CounterexampleParams cbd1Noise 0
        (isLogAdmissible hybrid1CounterexampleParams)
        { phase1 := fun _ =>
            pure ({ tree := .leaf ⟨0, by decide⟩
                    msg₀ := embedMsg (0 : Rp hybrid1CounterexampleParams.n
                      hybrid1CounterexampleParams.p)
                    msg₁ := embedMsg (1 : Rp hybrid1CounterexampleParams.n
                      hybrid1CounterexampleParams.p) }, ())
          phase2 := fun _ ct => pure (decide (ct.cMain ≠ 0)) }
        ⟨a', pk0, pkAttr⟩ aAttr uVec skUVec)) = _
  simp only [hplay, PMF.bind_const]
  change ((PMF.uniformOfFintype (Rq 1 7)).bind fun _ =>
    (PMF.uniformOfFintype (Rq 1 7)).bind fun pk0 =>
    (PMF.uniformOfFintype (Fin 1 → Rq 1 7)).bind fun _ =>
    (PMF.uniformOfFintype Bool).bind fun bit =>
    (PMF.uniformOfFintype (Rq 1 7)).bind fun r =>
    (ProbComp.eval cbd1Noise).map fun e''' =>
      decide (pk0 * r + (if bit then embedMsg (q := 7) (1 : Rp 1 3)
          else embedMsg (q := 7) (0 : Rp 1 3)) +
        ((3 : ℕ) : ZMod 7) • Negacyclic.ofCoeffs e''' ≠ 0) == bit) = _
  simp only [PMF.bind_const]
  simp only [cbd1Noise, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
  rw [hrq_unif]
  simp only [pmf_norm]
  refine congrArg _ (funext fun pk0 => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine congrArg _ (funext fun b₁ => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine congrArg _ (funext fun b₂ => ?_)
  change (PMF.uniformOfFintype Bool).map _ = (PMF.uniformOfFintype Bool).map _
  refine congrArg (fun f => (PMF.uniformOfFintype Bool).map f) (funext fun bit => ?_)
  have hcoeff :
      ((rqOneEquiv.symm pk0 * rqOneEquiv.symm r +
          (if bit = true then embedMsg (q := 7) (1 : Rp 1 3)
            else embedMsg (q := 7) (0 : Rp 1 3)) +
          ((3 : ℕ) : ZMod 7) •
            Negacyclic.ofCoeffs (fun _ : Fin 1 =>
              (if b₁ = true then (1 : ZMod 7) else 0) -
                (if b₂ = true then (1 : ZMod 7) else 0))) = 0) ↔
      (pk0 * r + (3 : ZMod 7) *
          ((if b₁ = true then (1 : ZMod 7) else 0) - (if b₂ = true then (1 : ZMod 7) else 0)) +
          (if bit = true then (1 : ZMod 7) else 0) = 0) := by
    rw [rqOne_eq_zero_iff]
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, rqOne_mul_coeffs_zero, rqOneEquiv, Equiv.coe_fn_symm_mk, Nat.cast_ofNat]
    cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      embedMsg_zero_coeffs_zero, embedMsg_one_coeffs_zero] <;> ring_nf
  have hdec :
      decide (rqOneEquiv.symm pk0 * rqOneEquiv.symm r +
          (if bit = true then embedMsg (q := 7) (1 : Rp 1 3)
            else embedMsg (q := 7) (0 : Rp 1 3)) +
          ((3 : ℕ) : ZMod 7) •
            Negacyclic.ofCoeffs (fun _ : Fin 1 =>
              (if b₁ = true then (1 : ZMod 7) else 0) -
                (if b₂ = true then (1 : ZMod 7) else 0)) ≠ 0) =
      decide (pk0 * r + (3 : ZMod 7) *
          ((if b₁ = true then (1 : ZMod 7) else 0) - (if b₂ = true then (1 : ZMod 7) else 0)) +
          (if bit = true then (1 : ZMod 7) else 0) ≠ 0) := by
    simp only [ne_eq, hcoeff]
  exact congrArg (· == bit) hdec

/-- **Counterexample to Equation (23) in Hybrid 1 (`paper.md:290-294`)**: on
`hybrid1CounterexampleParams` (`n = 1`, `p = 3`, `q = 7`, `U = 1`) with centered binomial noise
`cbd1Noise`, the 0-query admissible adversary `hybrid1Distinguisher` wins Hybrid 1 with exact
probability `15 / 28`, strictly exceeding `1 / 2`. -/
theorem eq_23_hybrid1_counterexample :
    (Game.succProbability
      (ModuleLWE.randomGame
        (keyHopReduction hybrid1CounterexampleParams cbd1Noise 0
          (isLogAdmissible hybrid1CounterexampleParams) hybrid1Distinguisher)) : ℝ) = 15 / 28 ∧
    (1 / 2 : ℝ) <
      (Game.succProbability
        (ModuleLWE.randomGame
          (keyHopReduction hybrid1CounterexampleParams cbd1Noise 0
            (isLogAdmissible hybrid1CounterexampleParams) hybrid1Distinguisher)) : ℝ) := by
  have hprob_enn :
      (ModuleLWE.randomGame
        (keyHopReduction hybrid1CounterexampleParams cbd1Noise 0
          (isLogAdmissible hybrid1CounterexampleParams) hybrid1Distinguisher)) true =
        (210 : ENNReal) / 392 := by
    rw [hybrid1_game_eq_reduced]
    have hmap_bit : ∀ (pk0 r : ZMod 7) (b₁ b₂ : Bool),
        ((PMF.uniformOfFintype Bool).map fun bit => hybrid1Pred pk0 r b₁ b₂ bit) true =
          (2 : ENNReal)⁻¹ *
            ∑ bit : Bool, if true = hybrid1Pred pk0 r b₁ b₂ bit then (1 : ENNReal) else 0 := by
      intro pk0 r b₁ b₂
      rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bit _ => ?_
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
      by_cases h : true = hybrid1Pred pk0 r b₁ b₂ bit <;> simp [h]
    simp_rw [PMF.bind_apply, hmap_bit]
    simp only [tsum_fintype, PMF.uniformOfFintype_apply, ZMod.card, Fintype.card_bool,
      Nat.cast_ofNat]
    simp_rw [← Finset.mul_sum, hybrid1BoolCount_eq_sum]
    have hsum_cast :
        (∑ pk0 : ZMod 7, ∑ r : ZMod 7, (hybrid1BoolCount pk0 r : ENNReal)) = (210 : ENNReal) := by
      simp_rw [← Nat.cast_sum]
      rw [hybrid1_total_count]
      norm_num
    rw [hsum_cast]
    have h392 : (7 : ENNReal)⁻¹ * ((7 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ *
        ((2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹))) = (392 : ENNReal)⁻¹ := by
      have h22 : (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ = (4 : ENNReal)⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
      have h24 : (2 : ENNReal)⁻¹ * (4 : ENNReal)⁻¹ = (8 : ENNReal)⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
      have h78 : (7 : ENNReal)⁻¹ * (8 : ENNReal)⁻¹ = (56 : ENNReal)⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
      have h756 : (7 : ENNReal)⁻¹ * (56 : ENNReal)⁻¹ = (392 : ENNReal)⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
      rw [h22, h24, h78, h756]
    calc (7 : ENNReal)⁻¹ * ((7 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ *
          ((2 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ * 210))))
        = ((7 : ENNReal)⁻¹ * ((7 : ENNReal)⁻¹ * ((2 : ENNReal)⁻¹ *
            ((2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹)))) * 210 := by ring
      _ = (392 : ENNReal)⁻¹ * 210 := by rw [h392]
      _ = 210 / 392 := by rw [div_eq_mul_inv, mul_comm]
  have hval :
      (Game.succProbability
        (ModuleLWE.randomGame
          (keyHopReduction hybrid1CounterexampleParams cbd1Noise 0
            (isLogAdmissible hybrid1CounterexampleParams) hybrid1Distinguisher)) : ℝ) =
        15 / 28 := by
    change (((ModuleLWE.randomGame _ true).toNNReal) : ℝ) = 15 / 28
    rw [hprob_enn]
    change ((210 : ENNReal) / 392).toReal = 15 / 28
    rw [ENNReal.toReal_div]
    norm_num
  exact ⟨hval, by linarith⟩

end Papers.arxiv_2401_14076
