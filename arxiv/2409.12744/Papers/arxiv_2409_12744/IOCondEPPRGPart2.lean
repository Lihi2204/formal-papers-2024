module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.IOCondEPPRGPart1
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Infinitely-Often Conditional Entropy-Preserving PRGs (Part 2)

This module completes the Goldreich–Levin hybrid reduction and entropy preservation proof
for infinitely-often one-way functions, proving `IOOneWay.exists_ioCondEPPRG`:
for every `f` with `IOOneWay f` and every `δ γ : ℕ`, there exist a deterministic polynomial-time
generator `G`, an infinite set `I : Set ℕ`, and an entropy-loss constant `α : ℕ` such that
`IOCondEPPRG G I (fun n => 1 / (n : ℝ) ^ δ) γ α`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Hybrid splice and inner-product correlation inequalities -/

private theorem ioSpliceMatrixWord_eq_ofFn_update {m k : ℕ} (rows : Fin m → BitString k)
    (idx : Fin m) (query : BitString k) :
    ioSpliceMatrixWord k idx.val
        (List.ofFn ((blocksEquiv (m := m) (k := k)).symm rows)) (List.ofFn query) =
      List.ofFn ((blocksEquiv (m := m) (k := k)).symm (Function.update rows idx query)) := by
  have hidx_le : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
  have htake_len : (List.take (idx.val * k) (List.ofFn (blocksEquiv.symm rows))).length =
      idx.val * k := by
    simp only [List.length_take, List.length_ofFn]; rw [Nat.add_mul, one_mul] at hidx_le; omega
  refine List.ext_getElem (by
    simp only [ioSpliceMatrixWord_eq, List.length_append, List.length_take, List.length_drop,
      List.length_ofFn]
    rw [Nat.add_mul, one_mul] at hidx_le ⊢; omega) fun p hp₁ hp₂ => ?_
  rw [List.length_ofFn] at hp₂
  let q := finProdFinEquiv.symm ⟨p, hp₂⟩
  have hp_eq : p = q.1.val * k + q.2.val := by
    have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨p, hp₂⟩)
    simpa only [q, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using this.symm
  simp only [List.getElem_ofFn, blocksEquiv_symm_apply, ioSpliceMatrixWord_eq]
  rcases lt_trichotomy q.1.val idx.val with hlt | heq | hgt
  · have hlt_p : p < idx.val * k := by
      have : (q.1.val + 1) * k ≤ idx.val * k := Nat.mul_le_mul_right k hlt
      rw [Nat.add_mul, one_mul] at this; have := q.2.isLt; omega
    rw [List.getElem_append_left (by simp only [List.length_append, htake_len]; omega),
      List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn,
      blocksEquiv_symm_apply, Function.update_of_ne (Fin.ne_of_val_ne hlt.ne)]
  · rw [List.getElem_append_left (by
        simp only [List.length_append, htake_len, List.length_ofFn, hp_eq, heq]; have := q.2.isLt
        omega),
      List.getElem_append_right (by simp only [htake_len, hp_eq, heq]; exact Nat.le_add_right _ _),
      List.getElem_ofFn, show Function.update rows idx query q.1 = query by
        rw [Fin.ext heq, Function.update_self]]
    refine congrArg query (Fin.ext ?_)
    change p - (List.take (idx.val * k) (List.ofFn (blocksEquiv.symm rows))).length = q.2.val
    rw [htake_len, hp_eq, heq, add_tsub_cancel_left]
  · have hge_p : (idx.val + 1) * k ≤ p :=
      (Nat.mul_le_mul_right k hgt).trans (by rw [hp_eq]; exact Nat.le_add_right _ _)
    have hmid_len :
        (List.take (idx.val * k) (List.ofFn (blocksEquiv.symm rows)) ++ List.ofFn query).length =
          (idx.val + 1) * k := by
      rw [List.length_append, htake_len, List.length_ofFn, Nat.add_mul, one_mul]
    rw [List.getElem_append_right (by rw [hmid_len]; exact hge_p), List.getElem_drop,
      List.getElem_ofFn, blocksEquiv_symm_apply, Function.update_of_ne (Fin.ne_of_val_ne hgt.ne')]
    exact congrArg (fun x : Fin (m * k) =>
      rows (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)
      (Fin.ext (by dsimp only; rw [hmid_len]; exact Nat.add_sub_of_le hge_p))

private theorem ioUpdate_comp_castLE_of_eq {c2 m_pre : ℕ} {α : Type*}
    (rows : Fin c2 → α) (idx : Fin c2) (query : α)
    (hlen : m_pre ≤ c2) (hidx : m_pre = idx.val) :
    Function.update rows idx query ∘ Fin.castLE hlen = rows ∘ Fin.castLE hlen := by
  funext i
  simp only [Function.comp_apply]
  have hne : (Fin.castLE hlen i).val ≠ idx.val := by
    simp only [Fin.val_castLE, ← hidx]; exact ne_of_lt i.isLt
  exact Function.update_of_ne (Fin.ne_of_val_ne hne) _ _

private theorem ioSum_bool_agreement_eq {k : ℕ} (evalBit : BitString k → Bool → Bool)
    (x : BitString k) :
    (∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
      (2 * GoldreichLevin.agreement
        (fun query => if evalBit query r_bit then r_bit else !r_bit) x - 1)) =
    2 * ((((PMF.uniformOfFintype (BitString k)).map
          (fun query => evalBit query (x ⬝ᵥ query))) true).toReal -
        (((PMF.uniformOfFintype (BitString k)).bind fun query =>
          (PMF.uniformOfFintype Bool).map (evalBit query)) true).toReal) := by
  have hsum :
      ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
        GoldreichLevin.agreement (fun query => if evalBit query r_bit then r_bit else !r_bit) x =
      1 / 2 +
        (((PMF.uniformOfFintype (BitString k)).map
          (fun query => evalBit query (x ⬝ᵥ query))) true).toReal -
        (((PMF.uniformOfFintype (BitString k)).bind fun query =>
          (PMF.uniformOfFintype Bool).map (evalBit query)) true).toReal := by
    refine Eq.symm <| (PRG.toReal_bind_guessOfDistinguisher (PMF.uniformOfFintype (BitString k))
      (fun query => x ⬝ᵥ query) (fun query b => PMF.pure (evalBit query b))).symm.trans ?_
    simp only [pmf_norm, GoldreichLevin.agreement_eq_probability, PRG.guessOfDistinguisher,
      PMF.map, beq_eq_decide]
    rw [PMF.bind_comm, PMF.bind_apply_toReal]
  simp_rw [mul_sub, mul_one, mul_left_comm _ (2 : ℝ)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal, hsum]
  ring

private theorem ioCond_xor_eq (b r_bit pol : Bool) :
    ((if b then r_bit else !r_bit) ^^ pol) = (if (b ^^ pol) then r_bit else !r_bit) := by
  cases b <;> cases r_bit <;> cases pol <;> rfl

private theorem ioSum_mul_sum_mul_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (f : α → β → γ → ℝ) :
    (∑ a : α, wa a * ∑ b : β, wb b * ∑ c : γ, wc c * f a b c) =
    ∑ c : γ, wc c * ∑ a : α, wa a * ∑ b : β, wb b * f a b c := by
  simp_rw [Finset.mul_sum]
  trans (∑ a : α, ∑ c : γ, ∑ b : β, wa a * (wb b * (wc c * f a b c)))
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring

private noncomputable def ioFiberErr (deg k m2 fibCard : ℕ) : ℝ :=
  1 / (GoldreichLevin.precision deg k : ℝ) +
    if m2 = 0 then 0 else 2 * Real.sqrt ((2 : ℝ) ^ m2 / fibCard)

private noncomputable def ioStepWordEval {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n d γ_core r_val j : ℕ) (pad h1 z_tail coins : List Bool)
    (hlen : ioL2Val d k r_val + j ≤ ioH2Rows d γ_core k)
    (rows : Fin (ioH2Rows d γ_core k) → BitString k) (x : BitString k) (b : Bool) : Bool :=
  (evaluate (n, pad ++ h1 ++ LinearHash.wordHash (ioL1Val d k r_val) h1 (List.ofFn (f x₀)) ++
    List.ofFn ((blocksEquiv (m := ioH2Rows d γ_core k) (k := k)).symm rows) ++
    List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x) ++ [b] ++ z_tail) coins) ^^ pol

private noncomputable def ioStepGuessHit {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (n d γ_core r_val j deg : ℕ) (pad h1 z_tail coins : List Bool)
    (r_bit pol : Bool) : PMF Bool :=
  (Pseudoentropy.guessInverter f
    (ioStepPredictor evaluate n k imgLen_k d γ_core r_val j pad h1 [r_bit] [pol]
      z_tail coins (f x₀))
    (PMF.uniformOfFintype (Fin (ioH2Rows d γ_core k) → BitString k))
    (GoldreichLevin.precision deg k) (f x₀)).map (fun z => f z == f x₀)

private noncomputable def ioFiberStepDist {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n d γ_core r_val j : ℕ) (pad h1 z_tail coins : List Bool)
    (hidx_lt : ioL2Val d k r_val + j < ioH2Rows d γ_core k) (real : Bool) : PMF Bool :=
  have : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  (PMF.uniformOfFintype (Fin (ioH2Rows d γ_core k) → BitString k)).bind fun rows =>
    (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).bind fun x =>
      let body b := ioStepWordEval f x₀ evaluate pol n d γ_core r_val j pad h1 z_tail coins
        hidx_lt.le rows x.val b
      if real then PMF.pure (body (x.val ⬝ᵥ rows ⟨ioL2Val d k r_val + j, hidx_lt⟩))
      else (PMF.uniformOfFintype Bool).map body

private theorem ioFiber_step_diff_le {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n d γ_core r_val j deg : ℕ)
    (pad h1 z_tail coins : List Bool)
    (hidx_lt : ioL2Val d k r_val + j < ioH2Rows d γ_core k) :
    2 * ((ioFiberStepDist f x₀ evaluate pol n d γ_core r_val j pad h1 z_tail coins hidx_lt true
            true).toReal -
          (ioFiberStepDist f x₀ evaluate pol n d γ_core r_val j pad h1 z_tail coins hidx_lt false
            true).toReal) ≤
      ioFiberErr deg k (ioL2Val d k r_val) (Nat.card {x : BitString k // f x = f x₀}) +
      2 ^ (j + 1) *
        ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
          (ioStepGuessHit f x₀ evaluate n d γ_core r_val j deg pad h1 z_tail coins r_bit pol
            true).toReal := by
  have : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  let hlen : ioL2Val d k r_val + j ≤ ioH2Rows d γ_core k := hidx_lt.le
  let c2 := ioH2Rows d γ_core k
  let idx : Fin c2 := ⟨ioL2Val d k r_val + j, hidx_lt⟩
  let evalBit (rows : Fin c2 → BitString k) (x query : BitString k) (b : Bool) : Bool :=
    (evaluate (n, ioWordChallenge k (ioL1Val d k r_val) (ioL2Val d k r_val + j) pad h1
      (List.ofFn (f x₀)) (List.ofFn ((blocksEquiv (m := c2) (k := k)).symm rows))
      (List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x)) [b] z_tail
      (List.ofFn query)) coins) ^^ pol
  have hupd (rows : Fin c2 → BitString k) (query x : BitString k) (b : Bool) :
      ioStepWordEval f x₀ evaluate pol n d γ_core r_val j pad h1 z_tail coins hlen
        (Function.update rows idx query) x b = evalBit rows x query b := by
    simp only [ioStepWordEval, evalBit, ioWordChallenge_eq,
      (ioSpliceMatrixWord_eq_ofFn_update rows idx query).symm,
      ioUpdate_comp_castLE_of_eq rows idx query hlen rfl]
    rfl
  have hp_real : ioFiberStepDist f x₀ evaluate pol n d γ_core r_val j pad h1 z_tail coins
        hidx_lt true =
      (PMF.uniformOfFintype (Fin c2 → BitString k)).bind fun rows =>
        (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).bind fun x =>
          (PMF.uniformOfFintype (BitString k)).map fun query =>
            evalBit rows x.val query (x.val ⬝ᵥ query) := by
    dsimp only [ioFiberStepDist]; rw [PMF.bind_uniformOfFintype_update idx]
    pmf_swap with rows x query
    simp only [ite_true, hupd]
    exact congrArg (fun v => PMF.pure (evalBit rows x.val query (x.val ⬝ᵥ v)))
      (Function.update_self idx query rows)
  have hp_rand : ioFiberStepDist f x₀ evaluate pol n d γ_core r_val j pad h1 z_tail coins
        hidx_lt false =
      (PMF.uniformOfFintype (Fin c2 → BitString k)).bind fun rows =>
        (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).bind fun x =>
          (PMF.uniformOfFintype (BitString k)).bind fun query =>
            (PMF.uniformOfFintype Bool).map (evalBit rows x.val query) := by
    dsimp only [ioFiberStepDist]; rw [PMF.bind_uniformOfFintype_update idx]
    pmf_swap with rows x query
    simp only [Bool.false_eq_true, ite_false, hupd]
  have hpred_eq (r_bit : Bool) (rows : Fin c2 → BitString k) (x : BitString k) :
      (fun query => if evalBit rows x query r_bit then r_bit else !r_bit) =
      ioStepPredictor evaluate n k imgLen_k d γ_core r_val j pad h1 [r_bit] [pol]
        z_tail coins (f x₀) rows (LinearHash.hash (rows ∘ Fin.castLE hlen) x) :=
    funext fun query => by
      simp only [ioStepPredictor_eq, ioWordStepPredictor_eq, evalBit, ioCond_xor_eq,
        List.headD_cons]
  rw [hp_real, hp_rand, PMF.bind_apply_toReal, PMF.bind_apply_toReal, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (PMF.sum_le_affine (PMF.uniformOfFintype Bool) fun r_bit =>
    Pseudoentropy.matrix_fiber_correlation_le f (f x₀) hlen
      (ioStepPredictor evaluate n k imgLen_k d γ_core r_val j pad h1 [r_bit] [pol] z_tail coins
        (f x₀))
      (GoldreichLevin.precision deg k) (GoldreichLevin.precision_pos deg k))
  refine (Finset.sum_congr rfl fun rows _ => ?_).trans (ioSum_mul_sum_mul_sum_comm _ _ _ _)
  rw [PMF.bind_apply_toReal, PMF.bind_apply_toReal, ← mul_sub, ← Finset.sum_sub_distrib,
    mul_left_comm, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← mul_sub, mul_left_comm, ← ioSum_bool_agreement_eq (evalBit rows x.val) x.val]
  simp_rw [hpred_eq _ rows x.val]

private theorem ioOfFn_hash_castLE_succ {k c2 w : ℕ} (rows : Fin c2 → BitString k) (x : BitString k)
    (hlen : w ≤ c2) (hidx_lt : w < c2) :
    List.ofFn (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt hidx_lt)) x) =
      List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x) ++ [x ⬝ᵥ rows ⟨w, hidx_lt⟩] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  refine congrArg₂ (· ++ ·) rfl ?_
  simp only [LinearHash.hash, Function.comp_apply, dotProduct_comm]
  rfl

private theorem ioUniformList_one_eq :
    BitString.uniformList 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  rw [BitString.uniformList_succ 0, BitString.uniformList_zero]
  simp only [pmf_norm]
  rfl

private theorem ioLe_two_mul_sum_uniformOfFintype_bool (G : Bool → ℝ) (hG : ∀ p, 0 ≤ G p)
    (pol : Bool) :
    G pol ≤ 2 * ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * G p := by
  have hle : (PMF.uniformOfFintype Bool pol).toReal * G pol ≤
      ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * G p :=
    Finset.single_le_sum (fun p _ => mul_nonneg ENNReal.toReal_nonneg (hG p)) (Finset.mem_univ pol)
  rw [ioUniformOfFintype_bool_toReal] at hle
  linarith

private noncomputable def ioFiberHybridAcceptDist {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n d γ_core r_val padLen m coinLen j : ℕ)
    (hlen : ioL2Val d k r_val + j ≤ ioH2Rows d γ_core k) : PMF Bool :=
  have : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  do
    let pad ← BitString.uniformList padLen
    let h1 ← BitString.uniformList (k * imgLen_k)
    let z_tail ← BitString.uniformList (m - j)
    let coins ← BitString.uniformList coinLen
    let rows ← PMF.uniformOfFintype (Fin (ioH2Rows d γ_core k) → BitString k)
    (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).map fun x =>
      (evaluate (n, pad ++ h1 ++
        LinearHash.wordHash (ioL1Val d k r_val) h1 (List.ofFn (f x₀)) ++
        List.ofFn ((blocksEquiv (m := ioH2Rows d γ_core k) (k := k)).symm rows) ++
        List.ofFn (LinearHash.hash (rows ∘ Fin.castLE hlen) x.val) ++ z_tail) coins) ^^ pol

private theorem eval_ioStepAuxInverter_map_eq (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg r_val n_offset j : ℕ) :
    let n := ioCoreSeedLen imgLen d γ_core k + n_offset
    let m := ioMActual d γ k n
    let coinLen := ioCondCoinBudget c_eval d_eval γ n
    let Aux := BitString n_offset × BitString (k * imgLen k) × BitString (m - (j + 1)) ×
      BitString coinLen
    (ProbComp.eval (ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg
      k r_val n_offset j (List.ofFn (f x₀)))).map (fun w => decide (g w = List.ofFn (f x₀))) =
    (PMF.uniformOfFintype Aux).bind fun a =>
      (PMF.uniformOfFintype Bool).bind fun r_bit =>
        (PMF.uniformOfFintype Bool).bind fun p =>
          ioStepGuessHit f x₀ evaluate n d γ_core r_val j deg
            (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) r_bit p := by
  intro n m coinLen Aux
  simp only [ioStepAuxInverter_eq, ProbComp.eval_bind, BitString.eval_sampleList, PMF.map_bind,
    ioUniformList_one_eq, PMF.bind_map, Function.comp_def]
  simp only [Aux, BitString.uniformList, ← PMF.uniformOfFintype_prod, pmf_norm]
  pmf_swap with pad h1 z_tail coins r_bit p
  rw [eval_ioInnerGuessInverter g f hf, PMF.map_comp]
  congr 1; funext z
  simp only [Function.comp_apply, hf z, List.ofFn_inj, beq_eq_decide]

private theorem ioTwo_mul_bind_sub_toReal_le {α : Type*} [Fintype α]
    (μ : PMF α) (p₁ p₂ : α → PMF Bool) (C W : ℝ) (G : α → ℝ)
    (hpoint : ∀ a, μ a ≠ 0 →
      2 * ((p₁ a true).toReal - (p₂ a true).toReal) ≤ C + W * G a) :
    2 * (((μ.bind p₁) true).toReal - ((μ.bind p₂) true).toReal) ≤
      C + W * ∑ a : α, (μ a).toReal * G a := by
  simp only [PMF.bind_apply_toReal, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub,
    mul_left_comm (2 : ℝ)]
  rw [← Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (PMF.sum_affine μ C W G)
  by_cases ha : μ a = 0
  · simp only [ha, ENNReal.toReal_zero, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hpoint a ha) ENNReal.toReal_nonneg

private theorem ioFiberHybrid_step_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg r_val n_offset j : ℕ)
    (hj : j < ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_offset))
    (hlen : ioL2Val d k r_val + j ≤ ioH2Rows d γ_core k)
    (hidx_lt : ioL2Val d k r_val + j < ioH2Rows d γ_core k) :
    let n := ioCoreSeedLen imgLen d γ_core k + n_offset
    let m := ioMActual d γ k n
    let coinLen := ioCondCoinBudget c_eval d_eval γ n
    2 * ((ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen (j + 1)
          (Nat.succ_le_of_lt hidx_lt) true).toReal -
        (ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen j
          hlen true).toReal) ≤
      1 / (GoldreichLevin.precision deg k : ℝ) +
      (if ioL2Val d k r_val = 0 then 0 else
        2 * Real.sqrt ((2 : ℝ) ^ (ioL2Val d k r_val) /
          Nat.card {x : BitString k // f x = f x₀})) +
      2 ^ (j + 2) *
        (((ProbComp.eval (ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg
          k r_val n_offset j (List.ofFn (f x₀)))).map
            (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  intro n m coinLen
  let Aux := BitString n_offset × BitString (k * imgLen k) × BitString (m - (j + 1)) ×
    BitString coinLen
  let stepD (real : Bool) (a : Aux) : PMF Bool :=
    ioFiberStepDist f x₀ evaluate pol n d γ_core r_val j
      (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) hidx_lt real
  let invHit (a : Aux) (r_bit p : Bool) : PMF Bool :=
    ioStepGuessHit f x₀ evaluate n d γ_core r_val j deg
      (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) r_bit p
  have hsucc_eq :
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen (j + 1)
        (Nat.succ_le_of_lt hidx_lt) = (PMF.uniformOfFintype Aux).bind (stepD true) := by
    simp only [pmf_norm, ioFiberHybridAcceptDist, Aux, stepD, ioFiberStepDist, ioStepWordEval,
      ↓reduceIte, ← PMF.uniformOfFintype_prod, BitString.uniformList]
    pmf_swap with pad h1 z_tail coins rows x
    simp only [List.append_assoc]
    exact congrArg (fun s => PMF.pure (evaluate (n, List.ofFn pad ++ (List.ofFn h1 ++
      (LinearHash.wordHash (ioL1Val d k r_val) (List.ofFn h1) (List.ofFn (f x₀)) ++
        (List.ofFn ((blocksEquiv (m := ioH2Rows d γ_core k) (k := k)).symm rows) ++ s))))
      (List.ofFn coins) ^^ pol))
      ((congrArg (· ++ List.ofFn z_tail)
        (ioOfFn_hash_castLE_succ rows x.val hlen hidx_lt)).trans (List.append_assoc _ _ _))
  have hcurr_eq :
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen j hlen =
      (PMF.uniformOfFintype Aux).bind (stepD false) := by
    have hm_sub : m - j = (m - (j + 1)) + 1 := by dsimp [m, n]; omega
    unfold ioFiberHybridAcceptDist
    rw [hm_sub, BitString.uniformList_succ]
    simp only [pmf_norm, Aux, stepD, ioFiberStepDist, ioStepWordEval, Bool.false_eq_true,
      ↓reduceIte,
      ← PMF.uniformOfFintype_prod, BitString.uniformList]
    pmf_swap with pad h1 z_tail coins rows x b
    simp only [List.append_assoc, List.singleton_append]
  rw [hsucc_eq, hcurr_eq]
  let C : ℝ := ioFiberErr deg k (ioL2Val d k r_val) (Nat.card {x : BitString k // f x = f x₀})
  refine (ioTwo_mul_bind_sub_toReal_le (PMF.uniformOfFintype Aux) (stepD true) (stepD false)
    C ((2 : ℝ) ^ (j + 2))
    (fun a => ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
      ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * (invHit a r_bit p true).toReal)
    fun a _ => ?_).trans_eq ?_
  · have hfib := ioFiber_step_diff_le f x₀ evaluate pol n d γ_core r_val j deg
      (List.ofFn a.1) (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2) hidx_lt
    have hsum_le :
        (∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
          (invHit a r_bit pol true).toReal) ≤
        2 * ∑ r_bit : Bool, (PMF.uniformOfFintype Bool r_bit).toReal *
          ∑ p : Bool, (PMF.uniformOfFintype Bool p).toReal * (invHit a r_bit p true).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r_bit _ => ?_
      have hbool := ioLe_two_mul_sum_uniformOfFintype_bool
        (fun p => (invHit a r_bit p true).toReal) (fun _ => ENNReal.toReal_nonneg) pol
      have := mul_le_mul_of_nonneg_left hbool
        (ENNReal.toReal_nonneg : 0 ≤ (PMF.uniformOfFintype Bool r_bit).toReal)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1))
    have hpow : (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ (j + 1) * 2 := by ring
    rw [← mul_assoc, ← hpow] at hmul
    dsimp only [stepD, C, invHit] at hfib hmul ⊢
    linarith
  · rw [eval_ioStepAuxInverter_map_eq g imgLen f hf x₀ evaluate d γ_core γ c_eval d_eval deg
      r_val n_offset j]
    simp only [C, ioFiberErr, invHit, PMF.bind_apply_toReal]
    rfl

private theorem ioSum_le_mul_sampleDyadicIndex {α : Type} (bound : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (dyadicSize bound)) (P : ℕ → ProbComp α) (E : α → Bool) :
    ∑ j ∈ s, (((ProbComp.eval (P j)).map E) true).toReal ≤
      (dyadicSize bound : ℝ) *
        (((ProbComp.eval (do let j ← ProbComp.sampleDyadicIndex bound; P j)).map E)
          true).toReal := by
  have hpos : (0 : ℝ) < dyadicSize bound := Nat.cast_pos.mpr (dyadicSize_pos bound)
  simp only [pmf_norm, ProbComp.eval_sampleDyadicIndex, PMF.bind_apply_toReal,
    PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [Fin.sum_univ_eq_sum_range fun j => (((ProbComp.eval (P j)).map E) true).toReal]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => ENNReal.toReal_nonneg

private theorem ioSingle_le_mul_sampleDyadicIndex {α : Type} (bound i : ℕ) (hi : i ≤ bound)
    (P : ℕ → ProbComp α) (E : α → Bool) :
    (((ProbComp.eval (P i)).map E) true).toReal ≤
      (dyadicSize bound : ℝ) *
        (((ProbComp.eval (do let j ← ProbComp.sampleDyadicIndex bound; P j)).map E)
          true).toReal := by
  simpa only [Finset.sum_singleton] using ioSum_le_mul_sampleDyadicIndex bound {i}
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (lt_of_le_of_lt hi (lt_dyadicSize _))))
    P E

private theorem ioSum_range_le_mul_sampleDyadicIndex {α : Type} (bound : ℕ)
    (P : ℕ → ProbComp α) (E : α → Bool) :
    ∑ j ∈ Finset.range bound, (((ProbComp.eval (P j)).map E) true).toReal ≤
      (dyadicSize bound : ℝ) *
        (((ProbComp.eval (do let j ← ProbComp.sampleDyadicIndex bound; P j)).map E)
          true).toReal :=
  ioSum_le_mul_sampleDyadicIndex bound (Finset.range bound)
    (Finset.range_mono (lt_dyadicSize bound).le) P E

private theorem ioFiberHybrid_total_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg r_val n_offset : ℕ)
    (hr_le : r_val ≤ k + 1)
    (hn_off_le : n_offset ≤ ioCoreSeedLen imgLen d γ_core (k + 1))
    (hm_le : ioL2Val d k r_val + ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_offset) ≤
      ioH2Rows d γ_core k) :
    let n := ioCoreSeedLen imgLen d γ_core k + n_offset
    let m := ioMActual d γ k n
    let coinLen := ioCondCoinBudget c_eval d_eval γ n
    2 * ((ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen m
          hm_le true).toReal -
        (ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen 0
          (by omega) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        (if ioL2Val d k r_val = 0 then 0 else
          2 * Real.sqrt ((2 : ℝ) ^ (ioL2Val d k r_val) /
            Nat.card {x : BitString k // f x = f x₀}))) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize (ioCoreSeedLen imgLen d γ_core (k + 1)) : ℝ) *
        (dyadicSize (k + 1) : ℝ) *
        (((ProbComp.eval (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg
          k (List.ofFn (f x₀)))).map
            (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  intro n m coinLen
  let F (j : ℕ) : ℝ :=
    if hj : ioL2Val d k r_val + j ≤ ioH2Rows d γ_core k then
      (ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen j hj
        true).toReal
    else 0
  let C : ℝ := 1 / (GoldreichLevin.precision deg k : ℝ) +
    (if ioL2Val d k r_val = 0 then 0 else
      2 * Real.sqrt ((2 : ℝ) ^ (ioL2Val d k r_val) / Nat.card {x : BitString k // f x = f x₀}))
  let stepInv (j : ℕ) : ℝ :=
    (((ProbComp.eval (ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg
      k r_val n_offset j (List.ofFn (f x₀)))).map
        (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  have hsum_step : 2 * (F m - F 0) ≤
      (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j := by
    have hm_sum : (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j =
        ∑ j ∈ Finset.range m, (C + (2 : ℝ) ^ (m + 1) * stepInv j) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [← Finset.sum_range_sub, Finset.mul_sum, hm_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_lt' : j < ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_offset) := hj_lt
    have hidx_lt : ioL2Val d k r_val + j < ioH2Rows d γ_core k := by omega
    rw [show F (j + 1) = _ from dite_eq_left (Nat.succ_le_of_lt hidx_lt),
      show F j = _ from dite_eq_left hidx_lt.le]
    have h1 := ioFiberHybrid_step_le g imgLen f hf x₀ evaluate pol d γ_core γ c_eval d_eval deg
      r_val n_offset j hj_lt' hidx_lt.le hidx_lt
    have hmul : (2 : ℝ) ^ (j + 2) * stepInv j ≤ (2 : ℝ) ^ (m + 1) * stepInv j :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by dsimp [m] at hj_lt; omega)) ENNReal.toReal_nonneg
    dsimp only [C, stepInv] at h1 ⊢; linarith
  let E (w : List Bool) := decide (g w = List.ofFn (f x₀))
  let runOff r_v n_off := do
    let j ← ProbComp.sampleDyadicIndex (ioMActual d γ k (ioCoreSeedLen imgLen d γ_core k + n_off))
    ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_v n_off j
      (List.ofFn (f x₀))
  have hdyadic := (ioSum_range_le_mul_sampleDyadicIndex m
    (ioStepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset ·
      (List.ofFn (f x₀))) E).trans <|
    mul_le_mul_of_nonneg_left
      ((ioSingle_le_mul_sampleDyadicIndex (ioCoreSeedLen imgLen d γ_core (k + 1)) n_offset hn_off_le
        (runOff r_val) E).trans <|
        mul_le_mul_of_nonneg_left (ioSingle_le_mul_sampleDyadicIndex (k + 1) r_val hr_le
          (fun r_v => do
            let n_off ← ProbComp.sampleDyadicIndex (ioCoreSeedLen imgLen d γ_core (k + 1))
            runOff r_v n_off) E) (by positivity))
      (by positivity)
  rw [show F m = _ from dite_eq_left hm_le,
    show F 0 = _ from dite_eq_left (by omega)] at hsum_step
  have hmul_inv := mul_le_mul_of_nonneg_left hdyadic (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))
  dsimp only [C, stepInv, E, runOff] at hsum_step hmul_inv ⊢
  simp only [ioCondInverter_eq] at hsum_step hmul_inv ⊢
  linarith

private theorem ioInversionGame_succProbability_eq (g : List Bool → List Bool) {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (adversary : Inverter) :
    (Game.succProbability (ProbComp.eval (inversionGame g adversary k)) : ℝ) =
      ∑ x₀ : BitString k, (PMF.uniformOfFintype (BitString k) x₀).toReal *
        (((ProbComp.eval (adversary k (List.ofFn (f x₀)))).map
          (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  rw [Game.coe_succProbability]
  simp only [pmf_norm, inversionGame, inversionExperiment, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_apply_toReal, beq_eq_decide]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [hf x₀]; rfl

private theorem ioBucketHybrid_total_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    {k : ℕ} (f : BitString k → BitString (imgLen k))
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x))
    (r : Fin (k + 1)) (hS : (regularityBucket f r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket f r).card)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg n_offset n : ℕ)
    (hn_eq : ioCoreSeedLen imgLen d γ_core k + n_offset = n)
    (hgap : r.val + d * Nat.log 2 k ≤ k)
    (hn_off_le : n_offset ≤ ioCoreSeedLen imgLen d γ_core (k + 1))
    (hm_le : ioL2Val d k r.val + ioMActual d γ k n ≤ ioH2Rows d γ_core k) :
    let m := ioMActual d γ k n
    let coinLen := ioCondCoinBudget c_eval d_eval γ n
    let side := PMF.uniformOfFinset (regularityBucket f r) hS
    2 * (((side.bind fun x₀ =>
          ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen m
            hm_le) true).toReal -
        ((side.bind fun x₀ =>
          ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen 0
            (by omega)) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize (ioCoreSeedLen imgLen d γ_core (k + 1)) : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Game.succProbability (ProbComp.eval
          (inversionGame g
            (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg) k)) : ℝ) := by
  subst hn_eq
  intro m coinLen side
  let n := ioCoreSeedLen imgLen d γ_core k + n_offset
  let invX (x₀ : BitString k) : ℝ :=
    (((ProbComp.eval (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg
      k (List.ofFn (f x₀)))).map (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  let W : ℝ := (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
    (dyadicSize (ioCoreSeedLen imgLen d γ_core (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ)
  refine (ioTwo_mul_bind_sub_toReal_le side
    (fun x₀ =>
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen m hm_le)
    (fun x₀ =>
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen 0
        (by omega))
    ((m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
      2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)))) W invX fun x₀ ha => by
    have hx₀ : x₀ ∈ regularityBucket f r := by
      by_contra hnot
      exact ha (by simp only [side, PMF.uniformOfFinset_apply, hnot, ↓reduceIte])
    have htot := ioFiberHybrid_total_le g imgLen f hf x₀ evaluate pol d γ_core γ c_eval d_eval deg
      r.val n_offset r.isLt.le hn_off_le hm_le
    have hfib_err :
        (if ioL2Val d k r.val = 0 then 0 else
          2 * Real.sqrt ((2 : ℝ) ^ (ioL2Val d k r.val) /
            Nat.card {x : BitString k // f x = f x₀})) ≤
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) :=
      ioSqrt_l2Val_fiber_le (by norm_num) hgap
        (by exact_mod_cast (card_fiber_of_mem_regularityBucket f r hx₀).1)
    have hm_err := mul_le_mul_of_nonneg_left
      (add_le_add_left hfib_err (1 / (GoldreichLevin.precision deg k : ℝ)))
      (Nat.cast_nonneg (α := ℝ) m)
    dsimp only [W, invX, m, n, coinLen] at htot hm_err ⊢
    linarith).trans ?_
  have hbucket_le := ioSum_uniformOfFinset_le_mul_uniformOfFintype (regularityBucket f r) hS hdense
    invX (fun _ => ENNReal.toReal_nonneg)
  rw [← ioInversionGame_succProbability_eq g f hf
    (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg)] at hbucket_le
  have hmul_W := mul_le_mul_of_nonneg_left hbucket_le (by positivity : 0 ≤ W)
  dsimp only [W, side] at hmul_W ⊢
  linarith

private theorem ioBind_fiberHybridAcceptDist_eq {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n d γ_core padLen m coinLen j : ℕ)
    (hlen : ioL2Val d k r.val + j ≤ ioH2Rows d γ_core k) :
    ((PMF.uniformOfFinset (regularityBucket f r) hS).bind fun x₀ =>
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val padLen m coinLen j hlen) =
    (PMF.uniformOfFinset (regularityBucket f r) hS).bind fun x =>
      (BitString.uniformList padLen).bind fun pad =>
        (BitString.uniformList (k * imgLen_k)).bind fun h1 =>
          (BitString.uniformList (m - j)).bind fun z_tail =>
            (BitString.uniformList coinLen).bind fun coins =>
              (PMF.uniformOfFintype (BitString (ioH2Rows d γ_core k * k))).map fun h2 =>
                (evaluate (n, pad ++ h1 ++
                  LinearHash.wordHash (ioL1Val d k r.val) h1 (List.ofFn (f x)) ++
                  List.ofFn h2 ++
                  List.ofFn (LinearHash.hash (block h2 ∘ Fin.castLE hlen) x) ++
                  z_tail) coins) ^^ pol := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  conv_rhs => rw [← bind_regularityBucket_fiber_eq f r hS]
  simp only [ioFiberHybridAcceptDist, pmf_norm,
    ← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := ioH2Rows d γ_core k) (k := k))]
  congr 1; funext x₀
  pmf_swap with x pad h1 z_tail coins h2
  rw [x.property, Equiv.symm_apply_apply]
  rfl

private noncomputable def ioEvalCore {k imgLen_k m1 m2 c2 : ℕ}
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n padLen m coinLen : ℕ)
    (c : (BitString (k * imgLen_k) × BitString m1) × (BitString (c2 * k) × BitString m2)) :
    PMF Bool := do
  let pad ← BitString.uniformList padLen
  let z_tail ← BitString.uniformList m
  (BitString.uniformList coinLen).map fun coins =>
    (evaluate (n, pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
      List.ofFn c.2.1 ++ List.ofFn c.2.2 ++ z_tail) coins) ^^ pol

private theorem ioWordHash_ofFn_prefix {k m count : ℕ} (hm : m ≤ count)
    (matrix : BitString (count * k)) (x : BitString k) :
    LinearHash.wordHash m (List.ofFn matrix) (List.ofFn x) =
      List.ofFn (LinearHash.hash (block matrix ∘ Fin.castLE hm) x) := by
  rw [LinearHash.wordHash_eq_ofFn, block_ofList_prefix hm, ofList_ofFn]

private theorem ioBind_fiberHybridAcceptDist_zero_eq {k imgLen_k : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n d γ_core padLen m coinLen : ℕ)
    (hlen0 : ioL2Val d k r.val + 0 ≤ ioH2Rows d γ_core k) :
    ((PMF.uniformOfFinset (regularityBucket f r) hS).bind fun x₀ =>
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val padLen m coinLen 0 hlen0) =
    (ioCoreLHLDist f r hS (ioL1Val_le d k r.val) (ioL2Val_le_ioH2Rows d γ_core k r.val)).bind
      (ioEvalCore evaluate pol n padLen m coinLen) := by
  rw [ioBind_fiberHybridAcceptDist_eq]
  rw [ioCoreLHLDist_eq]
  unfold ioEvalCore
  simp only [pmf_norm, Nat.sub_zero, BitString.uniformList]
  pmf_swap with x h1 h2 pad z_tail coins
  have hw := ioWordHash_ofFn_prefix (ioL1Val_le d k r.val) h1 (f x)
  simp only [Function.comp_def] at hw ⊢
  rw [hw]
  rfl

private theorem ioUnifCoreDist_bind_evalCore_eq (k imgLen_k m1 m2 c2 : ℕ)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (n padLen m coinLen L : ℕ)
    (hL : padLen + k * imgLen_k + m1 + c2 * k + m2 + m = L) :
    (ioUnifCoreDist k imgLen_k m1 m2 c2).bind (ioEvalCore evaluate pol n padLen m coinLen) =
      (BitString.uniformList L).bind fun y =>
        (BitString.uniformList coinLen).map fun coins => (evaluate (n, y) coins) ^^ pol := by
  have hstep :
      (ioUnifCoreDist k imgLen_k m1 m2 c2).bind (ioEvalCore evaluate pol n padLen m coinLen) =
      (((ioUnifCoreDist k imgLen_k m1 m2 c2).bind fun c =>
        (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
          List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
            List.ofFn c.2.1 ++ List.ofFn c.2.2).bind fun prefix_word =>
        (BitString.uniformList m).map fun z_tail => prefix_word ++ z_tail).bind fun y =>
          (BitString.uniformList coinLen).map fun coins => (evaluate (n, y) coins) ^^ pol := by
    unfold ioEvalCore; simp only [BitString.uniformList, pmf_norm]
  rw [hstep, ioUnifCoreDist_bind_pad_append, ← BitString.uniformList_add, hL]

private theorem ioBind_fiberHybridAcceptDist_top_eq (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1))
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    {n k coinLen : ℕ}
    (hk : k = GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (ofList (imgLen k) (g (List.ofFn x))))
    (hS_eq : S k = regularityBucket
      (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hm_le : ioL2Val d k (r k).val + ioMActual d γ k n ≤ ioH2Rows d γ_core k) :
    let f (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
    ((PMF.uniformOfFinset (regularityBucket f (r k)) (hS_eq ▸ hS k)).bind fun x₀ =>
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val
        (n - ioCoreSeedLen imgLen d γ_core k) (ioMActual d γ k n) coinLen (ioMActual d γ k n)
        hm_le) =
    ((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
      (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).bind fun seed =>
        (BitString.uniformList coinLen).map fun coins =>
          (evaluate (n, ioFullGen g imgLen d γ_core γ seed) coins) ^^ pol := by
  subst hk
  set k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  intro f
  rw [ioBind_fiberHybridAcceptDist_eq,
    uniformOfFinset_ioCondSeedSet_map_ofFn imgLen d γ_core S hS r rfl hfits (hS_eq ▸ hS k) hS_eq]
  rw [Nat.sub_self, BitString.uniformList_zero]
  simp only [pmf_norm, BitString.uniformList]
  congr 1; funext x
  pmf_swap with h1 h2 pad coins
  rw [List.append_nil, ioFullGen_ioPackSeedWords g imgLen d γ_core γ n (r k).val
    (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad),
    hf x, ioWordHash_ofFn_prefix hm_le h2 x]
  rfl

private theorem ioPow_le_two_pow_two_mul_log (B : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    k ^ B ≤ 2 ^ (2 * B * Nat.log 2 k) := by
  have hlog : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le Nat.one_lt_two hk
  have hk_le : k ≤ 2 ^ (2 * Nat.log 2 k) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two k).le.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  calc
    k ^ B ≤ (2 ^ (2 * Nat.log 2 k)) ^ B := Nat.pow_le_pow_left hk_le B
    _ = 2 ^ (2 * B * Nat.log 2 k) := by rw [← pow_mul]; ring_nf

private theorem ioLog_le_two_mul_log_of_le_pow {E k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ k ^ E) :
    Nat.log 2 n ≤ 2 * E * Nat.log 2 k := by
  have hle : n ≤ 2 ^ (2 * E * Nat.log 2 k) := hn.trans (ioPow_le_two_pow_two_mul_log E hk)
  exact (Nat.log_mono_right hle).trans_eq (Nat.log_pow Nat.one_lt_two _)

private theorem ioDist_bool_le_of_xor_sub_le (P₁ P₂ : PMF Bool) (B : ℝ)
    (h : ∀ pol : Bool,
      ((P₁.map (fun b => b ^^ pol)) true).toReal -
        ((P₂.map (fun b => b ^^ pol)) true).toReal ≤ B) :
    dist P₁ P₂ ≤ B := by
  have hfalse : (P₁ true).toReal - (P₂ true).toReal ≤ B := by
    simpa only [Bool.xor_false, show (fun b : Bool => b) = id from rfl, PMF.map_id] using h false
  have htrue : (1 - (P₁ true).toReal) - (1 - (P₂ true).toReal) ≤ B := by
    simpa only [Bool.xor_true, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
      Bool.not_true, Bool.not_false, Bool.true_eq_false, reduceIte, add_zero, zero_add,
      PMF.toReal_false_eq_one_sub] using h true
  rw [dist_bool, abs_sub_le_iff]
  exact ⟨hfalse, by linarith⟩

private theorem ioLength_encPair_le_condCoinBudget (c_eval d_eval γ n : ℕ) {w : List Bool}
    (hw : w.length = n + γ * Nat.log 2 n) :
    c_eval * ((encPair encUnary encBits (n, w)).length + 1) ^ d_eval ≤
      ioCondCoinBudget c_eval d_eval γ n := by
  rw [ioCondCoinBudget_eq]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  enc_len [hw]

private theorem dist_ioCondSeedSet_uniform_le (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ c_eval d_eval deg : ℕ)
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1))
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encPair encUnary encBits a).length + 1) ^ d_eval ≤ length →
      ProbComp.eval (adversary a.1 a.2) = (BitString.uniformList length).map (evaluate a))
    {n k : ℕ}
    (hk : k = GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hfits : ioCoreSeedLen imgLen d γ_core k ≤ n)
    (hlt_next : n < ioCoreSeedLen imgLen d γ_core (k + 1))
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hm_le : ioL2Val d k (r k).val + ioMActual d γ k n ≤ ioH2Rows d γ_core k)
    (hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (ofList (imgLen k) (g (List.ofFn x))))
    (hS_eq : S k = regularityBucket
      (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : 2 ^ k ≤ (k + 1) *
      (regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k)).card) :
    let m := ioMActual d γ k n
    (Game.advantage
      ((((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
        (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map
          (ioFullGen g imgLen d γ_core γ)).bind fun y => ProbComp.eval (adversary n y))
      ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => ProbComp.eval (adversary n y)) : ℝ) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
      (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
        (dyadicSize (ioCoreSeedLen imgLen d γ_core (k + 1)) : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Game.succProbability (ProbComp.eval
          (inversionGame g
            (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg) k)) : ℝ) := by
  subst hk
  set k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  intro m
  let f (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
  let hS_reg : (regularityBucket f (r k)).Nonempty := hS_eq ▸ hS k
  let n_offset := n - ioCoreSeedLen imgLen d γ_core k
  let coinLen := ioCondCoinBudget c_eval d_eval γ n
  let P₁ : PMF Bool :=
    ((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
      (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).bind fun seed =>
        (BitString.uniformList coinLen).map (evaluate (n, ioFullGen g imgLen d γ_core γ seed))
  let P₂ : PMF Bool :=
    (BitString.uniformList (n + γ * Nat.log 2 n)).bind fun y =>
      (BitString.uniformList coinLen).map (evaluate (n, y))
  have hreal : ((((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
        (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map
          (ioFullGen g imgLen d γ_core γ)).bind fun y => ProbComp.eval (adversary n y)) = P₁ := by
    simp only [P₁, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun x => hlaw _ coinLen
      (ioLength_encPair_le_condCoinBudget c_eval d_eval γ n
        ((length_ioFullGen _ _ _ _ _ _).trans (by rw [List.length_ofFn]))))
  have hideal : ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => ProbComp.eval (adversary n y)) = P₂ := by
    simp only [P₂, BitString.uniformList, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun y => hlaw _ coinLen
      (ioLength_encPair_le_condCoinBudget c_eval d_eval γ n List.length_ofFn))
  rw [hreal, hideal, Game.advantage_eq_nndist, coe_nndist]
  refine ioDist_bool_le_of_xor_sub_le P₁ P₂ _ fun pol => ?_
  have hP₁ : P₁.map (· ^^ pol) =
      (PMF.uniformOfFinset (regularityBucket f (r k)) hS_reg).bind fun x₀ =>
        ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val n_offset m
          coinLen m hm_le := by
    rw [ioBind_fiberHybridAcceptDist_top_eq g imgLen d γ_core γ S hS r evaluate pol
      rfl hfits hk_2d hf hS_eq hm_le]
    simp only [P₁, pmf_norm]
  have hL : n_offset + k * imgLen k + ioL1Val d k (r k).val + ioH2Rows d γ_core k * k +
      ioL2Val d k (r k).val + m = n + γ * Nat.log 2 n := by
    have h1 := ioLhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d
    have hcs : ioCoreSeedLen imgLen d γ_core k =
        (Nat.log 2 k + 1) + k + k * imgLen k + ioH2Rows d γ_core k * k := rfl
    have h3 := ioLhlPrefixLen_add_ioMActual (γ := γ) (d := d) (k := k) (n := n) (by omega)
    dsimp only [m, n_offset] at h1 h3 ⊢; omega
  have hP₂ : P₂.map (· ^^ pol) =
      (ioUnifCoreDist k (imgLen k) (ioL1Val d k (r k).val) (ioL2Val d k (r k).val)
        (ioH2Rows d γ_core k)).bind (ioEvalCore evaluate pol n n_offset m coinLen) := by
    rw [ioUnifCoreDist_bind_evalCore_eq _ _ _ _ _ _ _ _ _ _ _ _ hL]
    simp only [P₂, pmf_norm]
  have hlen0 : ioL2Val d k (r k).val + 0 ≤ ioH2Rows d γ_core k :=
    (Nat.add_zero _).le.trans (ioL2Val_le_ioH2Rows d γ_core k (r k).val)
  let P₀ : PMF Bool :=
    (PMF.uniformOfFinset (regularityBucket f (r k)) hS_reg).bind fun x₀ =>
      ioFiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val n_offset m coinLen 0 hlen0
  have hdist_core : (P₀ true).toReal - ((P₂.map (· ^^ pol)) true).toReal ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) := by
    refine ((le_abs_self _).trans_eq (dist_bool P₀ _).symm).trans ?_
    rw [show P₀ = (ioCoreLHLDist f (r k) hS_reg (ioL1Val_le d k (r k).val)
        (ioL2Val_le_ioH2Rows d γ_core k (r k).val)).bind
          (ioEvalCore evaluate pol n n_offset m coinLen)
      from ioBind_fiberHybridAcceptDist_zero_eq f (r k) hS_reg evaluate pol n d γ_core n_offset m
        coinLen hlen0, hP₂]
    exact (PMF.dist_bind_le _ _ _).trans
      (dist_ioCoreLHLDist_ioUnifCoreDist_le_of_gap f (r k) hS_reg hdense hgap)
  have hbucket := ioBucketHybrid_total_le g imgLen f hf (r k) hS_reg hdense evaluate pol
    d γ_core γ c_eval d_eval deg n_offset n (Nat.add_sub_of_le hfits) hgap
    (by dsimp [n_offset]; omega) hm_le
  dsimp only [m, coinLen] at hbucket ⊢
  rw [hP₁]
  linarith [show (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
      2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) =
      2 * ((m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
        (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) by ring]

/-! ### Existence of `IOCondEPPRG` from any `IOOneWay` function -/

private theorem ioEventually_coreSeedLen_succ_le_pow {imgLen : ℕ → ℕ} {c_i d_i : ℕ}
    (himg : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i) (d γ_core : ℕ) :
    ∀ᶠ k : ℕ in atTop, ioCoreSeedLen imgLen d γ_core (k + 1) ≤ k ^ (d_i + 4) := by
  filter_upwards [eventually_ge_atTop (max 8 (c_i * 2 ^ d_i + 2 * d + γ_core + 4))] with k hk
  have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : c_i * 2 ^ d_i + 2 * d + γ_core + 4 ≤ k := le_trans (le_max_right _ _) hk
  have hlog : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
  have himg_k1 : imgLen (k + 1) ≤ k ^ (d_i + 1) := calc
    imgLen (k + 1) ≤ c_i * (k + 2) ^ d_i := himg (k + 1)
    _ ≤ c_i * (2 * k) ^ d_i := by gcongr; omega
    _ = c_i * 2 ^ d_i * k ^ d_i := by rw [mul_pow]; ring
    _ ≤ k * k ^ d_i := by gcongr; omega
    _ = k ^ (d_i + 1) := (pow_succ' k d_i).symm
  have hh2 : ioH2Rows d γ_core (k + 1) ≤ 2 * k ^ 2 := by
    have hd := Nat.mul_le_mul_left d hlog
    have hγ := Nat.mul_le_mul_left γ_core hlog
    have hlin : ioH2Rows d γ_core (k + 1) ≤ (2 * d + γ_core + 3) * (k + 1) := by
      rw [show (2 * d + γ_core + 3) * (k + 1) =
        2 * (d * (k + 1)) + γ_core * (k + 1) + 3 * (k + 1) by ring]
      rw [ioH2Rows_eq, ioMMax_eq]; omega
    calc ioH2Rows d γ_core (k + 1) ≤ (2 * d + γ_core + 3) * (k + 1) := hlin
      _ ≤ k * (2 * k) := by gcongr <;> omega
      _ = 2 * k ^ 2 := by ring
  have hpow2 : k ^ (d_i + 2) ≤ k ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow3 : k ^ 3 ≤ k ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : 8 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk8
  have hpow_sq : k ^ 2 ≤ k ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  calc ioCoreSeedLen imgLen d γ_core (k + 1)
      ≤ 2 * k ^ (d_i + 3) + (2 * k) * k ^ (d_i + 1) + (2 * k ^ 2) * (2 * k) := by
        rw [ioCoreSeedLen_eq, ioRegWidth_eq]; gcongr <;> omega
    _ = 2 * k ^ (d_i + 3) + 2 * k ^ (d_i + 2) + 4 * k ^ 3 := by
        rw [show 2 * k * k ^ (d_i + 1) = 2 * k ^ (d_i + 2) by rw [pow_succ']; ring]; ring
    _ ≤ k * k ^ (d_i + 3) := (by omega : _ ≤ 8 * k ^ (d_i + 3)).trans (Nat.mul_le_mul_right _ hk8)
    _ = k ^ (d_i + 4) := (pow_succ' k (d_i + 3)).symm

private theorem ioSqrt_lhl_err_le {E δ k n : ℕ} (hk : 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E) :
    let d := 2 * (E * (2 * δ + 4) + 4)
    Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := by
  intro d
  have hk_sq : 8 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk
  have hnat : 2 * (k + 1) * (16 * n ^ (2 * δ + 4)) ≤ 2 ^ (d * Nat.log 2 k) := calc
    2 * (k + 1) * (16 * n ^ (2 * δ + 4))
      ≤ k ^ 2 * (k ^ 2 * (k ^ E) ^ (2 * δ + 4)) := by gcongr <;> omega
    _ = k ^ (E * (2 * δ + 4) + 4) := by rw [← pow_mul]; simp only [pow_add]; ring
    _ ≤ 2 ^ (d * Nat.log 2 k) := by
        simpa only [d, mul_assoc] using ioPow_le_two_pow_two_mul_log _ (by omega : 2 ≤ k)
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (4 * (n : ℝ) ^ (δ + 2)) ^ 2 = 16 * (n : ℝ) ^ (2 * δ + 4) by ring]
  exact_mod_cast hnat

private theorem ioGl_err_le {E δ k n m : ℕ} (hk : 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E)
    (hm : m ≤ n ^ 2) :
    let deg := E * (δ + 2) + 2
    (m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) ≤ 1 / (4 * (n : ℝ) ^ δ) := by
  intro deg
  have hnat : 4 * n ^ δ * m ≤ 2 * GoldreichLevin.precision deg k := calc
    4 * n ^ δ * m ≤ 4 * n ^ δ * n ^ 2 := by gcongr
    _ = 4 * n ^ (δ + 2) := by rw [pow_add]; ring
    _ ≤ k ^ 2 * (k ^ E) ^ (δ + 2) := by
        gcongr; exact (by omega : 4 ≤ k).trans (Nat.le_self_pow two_ne_zero k)
    _ = k ^ deg := by rw [← pow_mul]; dsimp [deg]; rw [pow_add]; ring
    _ ≤ 2 * (k + 1) ^ deg :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.le_mul_of_pos_left _ two_pos)
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have := GoldreichLevin.precision_pos deg k
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast hnat

private theorem ioInv_term_le {E δ d γ_core k n m cs_succ : ℕ} {succProb : ℝ}
    (hk : 2 * d + γ_core + 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E)
    (hcs : cs_succ ≤ k ^ E) (hm : m ≤ ioMMax d γ_core k) (hsucc_nonneg : 0 ≤ succProb)
    (hsucc : succProb ≤
      1 / ((k + 1 : ℝ) ^ ((2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ))) :
    (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
      (dyadicSize cs_succ : ℝ) * (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) * succProb ≤
      1 / (4 * (n : ℝ) ^ δ) := by
  let D_inv := (2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ
  have hk_sq : 8 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
  have hm' : m ≤ (2 * d + γ_core + 1) * Nat.log 2 k + 1 := by
    rw [show (2 * d + γ_core + 1) * Nat.log 2 k =
      2 * (d * Nat.log 2 k) + γ_core * Nat.log 2 k + Nat.log 2 k by ring]
    rw [ioMMax_eq] at hm; omega
  have h1 : 2 ^ (m + 1) ≤ k ^ (2 * d + γ_core + 2) := calc
    2 ^ (m + 1) ≤ 2 ^ ((2 * d + γ_core + 1) * Nat.log 2 k + 2) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ = 4 * 2 ^ ((2 * d + γ_core + 1) * Nat.log 2 k) := by rw [pow_add]; ring
    _ ≤ k * k ^ (2 * d + γ_core + 1) :=
      Nat.mul_le_mul (by omega) (ioTwo_pow_mul_log_le_pow _ (by omega))
    _ = k ^ (2 * d + γ_core + 2) := (pow_succ' k _).symm
  have h2 : dyadicSize m ≤ k ^ 3 := by
    have := Nat.mul_le_mul_left (2 * d + γ_core + 1) (Nat.log_le_self 2 k)
    calc dyadicSize m ≤ 2 * (m + 1) := dyadicSize_le m
      _ ≤ 2 * ((2 * d + γ_core + 1) * k + 2) := by omega
      _ ≤ 4 * (k * k) := by nlinarith
      _ ≤ k * k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 3 := (pow_succ' k 2).symm
  have h3 : dyadicSize cs_succ ≤ k ^ (E + 1) := by
    have : 1 ≤ k ^ E := Nat.one_le_pow E k (by omega)
    calc dyadicSize cs_succ ≤ 2 * (cs_succ + 1) := dyadicSize_le cs_succ
      _ ≤ 4 * k ^ E := by omega
      _ ≤ k * k ^ E := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ (E + 1) := (pow_succ' k E).symm
  have h4 : dyadicSize (k + 1) ≤ k ^ 2 := (dyadicSize_le _).trans (by omega)
  let P_nat := 2 ^ (m + 1) * dyadicSize m * dyadicSize cs_succ * dyadicSize (k + 1) * (k + 1)
  have hprod_nat : P_nat * (4 * n ^ δ) ≤ (k + 1) ^ D_inv := calc
    P_nat * (4 * n ^ δ)
      = 2 ^ (m + 1) * dyadicSize m * dyadicSize cs_succ * dyadicSize (k + 1) *
          (4 * (k + 1)) * n ^ δ := by dsimp [P_nat]; ring
    _ ≤ k ^ (2 * d + γ_core + 2) * k ^ 3 * k ^ (E + 1) * k ^ 2 * k ^ 2 * (k ^ E) ^ δ := by
        gcongr; omega
    _ = k ^ D_inv := by rw [← pow_mul]; simp only [D_inv, pow_add]
    _ ≤ (k + 1) ^ D_inv := Nat.pow_le_pow_left (by omega) D_inv
  calc (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) * (dyadicSize cs_succ : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) * succProb
      = (1 / 2) * (P_nat : ℝ) * succProb := by dsimp [P_nat]; push_cast; ring
    _ ≤ (P_nat : ℝ) * (1 / (k + 1 : ℝ) ^ D_inv) :=
        (mul_le_mul_of_nonneg_right (by linarith) hsucc_nonneg).trans
          (mul_le_mul_of_nonneg_left hsucc (Nat.cast_nonneg _))
    _ ≤ 1 / (4 * (n : ℝ) ^ δ) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast hprod_nat

private theorem ioCoreSeedLen_parameter_bounds {imgLen : ℕ → ℕ} {d γ_core E n k : ℕ}
    (hk : k = GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hn0 : ioCoreSeedLen imgLen d γ_core 0 ≤ n)
    (hcs_pow : ioCoreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E) :
    ioCoreSeedLen imgLen d γ_core k ≤ n ∧
      n < ioCoreSeedLen imgLen d γ_core (k + 1) ∧
      n ≤ k ^ E ∧
      k < n ∧
      1 ≤ n := by
  subst hk
  have hfits := GeneratorReindex.parameter_fits hn0
  have hlt_next :=
    GeneratorReindex.lt_length_succ_parameter (ioCoreSeedLen_ge_succ imgLen d γ_core) n
  have hk_lt_n : GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((ioCoreSeedLen_ge_succ imgLen d γ_core _).trans hfits)
  exact ⟨hfits, hlt_next, hlt_next.le.trans hcs_pow, hk_lt_n, by omega⟩

private theorem ioFullGen_condSeedSet_advantage_le
    {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core c_eval d_eval : ℕ)
    (hd : d = 2 * (E * (2 * δ + 4) + 4)) (hγ_core : γ_core = γ * (2 * E))
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty) (r : ∀ k, Fin (k + 1))
    (hS_eq : ∀ k,
      S k = regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (S k).card)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encPair encUnary encBits a).length + 1) ^ d_eval ≤ length →
      ProbComp.eval (adversary a.1 a.2) = (BitString.uniformList length).map (evaluate a))
    {n k : ℕ} (hk_eq : k = GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hn0 : ioCoreSeedLen imgLen d γ_core 0 ≤ n)
    (hk_min : 2 * d + γ_core + γ + 8 ≤ k)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hcs_pow : ioCoreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E)
    (hinv_le : (Game.succProbability (ProbComp.eval
      (inversionGame g (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval
        (E * (δ + 2) + 2)) k)) : ℝ) ≤
      1 / ((k + 1 : ℝ) ^ ((2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ))) :
    (Game.advantage
      ((((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
        (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map
          (ioFullGen g imgLen d γ_core γ)).bind fun y => ProbComp.eval (adversary n y))
      ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => ProbComp.eval (adversary n y)) : ℝ) ≤ 1 / (n : ℝ) ^ δ := by
  subst hk_eq
  set k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  obtain ⟨hfits, hlt_next, hn_le_pow, hk_lt_n, hn_pos⟩ :=
    ioCoreSeedLen_parameter_bounds (k := k) rfl hn0 hcs_pow
  have hlog_le := ioLog_le_two_mul_log_of_le_pow (by omega : 2 ≤ k) hn_le_pow
  have hm_le_mMax : ioMActual d γ k n ≤ ioMMax d γ_core k := ioMActual_le_ioMMax (by
    rw [hγ_core, Nat.mul_assoc]; exact Nat.mul_le_mul_left γ hlog_le)
  have hm_le : ioL2Val d k (r k).val + ioMActual d γ k n ≤ ioH2Rows d γ_core k := by
    have := ioL2Val_le d k (r k).val; rw [ioH2Rows_eq]; omega
  have hm_le_n2 : ioMActual d γ k n ≤ n ^ 2 := by
    have hcs : ioCoreSeedLen imgLen d γ_core k =
        (Nat.log 2 k + 1) + k + k * imgLen k + ioH2Rows d γ_core k * k := rfl
    have hγ_log := Nat.mul_le_mul_left γ (Nat.log_le_self 2 n)
    rw [ioMActual_eq]
    calc _ ≤ (γ + 1) * n := by
          rw [show (γ + 1) * n = γ * n + n by ring]; omega
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      _ = n ^ 2 := (sq n).symm
  have hdist := dist_ioCondSeedSet_uniform_le g imgLen d γ_core γ c_eval d_eval (E * (δ + 2) + 2)
    S hS r evaluate adversary hlaw rfl hfits hlt_next hk_2d hgap hm_le
    (fun x => (ioFiniteFn_ofFn himgLen x).symm) (hS_eq k)
    (by rw [← hS_eq k]; exact hdense k)
  have hlhl_err : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := by
    rw [hd]; exact ioSqrt_lhl_err_le (δ := δ) (by omega) hn_pos hn_le_pow
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hterm1 : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := hlhl_err.trans <| one_div_le_one_div_of_le (by positivity) <|
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_right hn_pos (Nat.le_add_right δ 2))
      (by norm_num)
  have hterm2 := ioGl_err_le (δ := δ) (by omega) hn_pos hn_le_pow hm_le_n2
  have hterm3 : (ioMActual d γ k n : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := by
    have hs := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith : (1 : ℝ) ≤ 2 * (k + 1 : ℝ)) (by positivity))).trans hlhl_err
    have hm_r : (ioMActual d γ k n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_le_n2
    refine (mul_le_mul hm_r hs (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add (n : ℝ) δ 2]; field_simp
  have hterm4 :=
    ioInv_term_le (by omega) hn_pos hn_le_pow hcs_pow hm_le_mMax (by positivity) hinv_le
  dsimp only [k] at hdist hterm1 hterm2 hterm3 hterm4
  linarith only [hdist, hterm1, hterm2, hterm3, hterm4,
    show 4 * (1 / (4 * (n : ℝ) ^ δ)) = 1 / (n : ℝ) ^ δ by ring]

private theorem ioFullGen_condSeedSet_entropy_ge
    {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core : ℕ) (hd : d = 2 * (E * (2 * δ + 4) + 4))
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty) (r : ∀ k, Fin (k + 1))
    (hS_eq : ∀ k,
      S k = regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (S k).card)
    {n k : ℕ} (hk_eq : k = GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n)
    (hn0 : ioCoreSeedLen imgLen d γ_core 0 ≤ n) (hlog_n1 : 1 ≤ Nat.log 2 n)
    (hk8 : 8 ≤ k) (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hcs_pow : ioCoreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E) :
    (n : ℝ) - ((2 * d + 4 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset (ioCondSeedSet imgLen d γ_core S r n)
        (ioCondSeedSet_nonempty imgLen d γ_core S hS r n)).map fun x =>
          BitString.ofList (n + γ * Nat.log 2 n)
            (ioFullGen g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk_eq
  set k := GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n
  let f_k (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
  have hS_reg : (regularityBucket f_k (r k)).Nonempty := hS_eq k ▸ hS k
  obtain ⟨hfits, -, hn_le_pow, hk_lt_n, hn_pos⟩ :=
    ioCoreSeedLen_parameter_bounds (k := k) rfl hn0 hcs_pow
  have hcs_def : ioCoreSeedLen imgLen d γ_core k =
      (Nat.log 2 k + 1) + k + k * imgLen k + ioH2Rows d γ_core k * k := rfl
  have hh2_pos : 1 ≤ ioH2Rows d γ_core k * k :=
    Nat.mul_pos (by rw [ioH2Rows_eq, ioMMax_eq]; omega) (by omega)
  have hlhl_pos : 1 ≤ ioLhlPrefixLen d k n := by rw [ioLhlPrefixLen_eq]; omega
  have hlhl_le_n : ioLhlPrefixLen d k n ≤ n := by rw [ioLhlPrefixLen_eq]; omega
  have hdist_core :
      dist (ioCoreLHLDist f_k (r k) hS_reg (ioL1Val_le d k (r k).val)
          (ioL2Val_le_ioH2Rows d γ_core k (r k).val))
        (ioUnifCoreDist k (imgLen k) (ioL1Val d k (r k).val) (ioL2Val d k (r k).val)
          (ioH2Rows d γ_core k)) ≤ 1 / (ioLhlPrefixLen d k n : ℝ) ^ 2 :=
    (dist_ioCoreLHLDist_ioUnifCoreDist_le_of_gap f_k (r k) hS_reg (hS_eq k ▸ hdense k)
        hgap).trans <|
      (hd ▸ ioSqrt_lhl_err_le (δ := δ) hk8 hn_pos hn_le_pow).trans <|
        one_div_le_one_div_of_le (by positivity) <| by
          exact_mod_cast ((Nat.pow_le_pow_left hlhl_le_n 2).trans
            (Nat.pow_le_pow_right hn_pos (Nat.le_add_left 2 δ))).trans (by omega :
              n ^ (δ + 2) ≤ 4 * n ^ (δ + 2))
  have hent := entropy_ioFullGen_ioCondSeedSet_ge g imgLen d γ_core γ S hS r rfl hfits hk_2d
    (fun x => by simp only [himgLen, List.length_ofFn]) (hS_eq k) hdist_core
  have hlog_kn_r : (Nat.log 2 k : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast Nat.log_mono_right hk_lt_n.le
  refine le_trans ?_ hent
  rw [ioLhlPrefixLen_eq]
  rw [Nat.cast_sub (by omega : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 ≤ n)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hlog_kn_r (Nat.cast_nonneg (α := ℝ) d),
    (by exact_mod_cast hlog_n1 : (1 : ℝ) ≤ Nat.log 2 n)]

/-- Every infinitely-often one-way function yields an infinitely-often `(1 / n^δ, γ)`-condEP-PRG
on an infinite set `I ⊆ ℕ` with entropy-loss constant `α`. -/
theorem IOOneWay.exists_ioCondEPPRG {f : List Bool → List Bool} (hf : IOOneWay f) (δ γ : ℕ) :
    ∃ (G : List Bool → List Bool) (I : Set ℕ) (α : ℕ),
      IOCondEPPRG G I (fun n => 1 / (n : ℝ) ^ δ) γ α := by
  obtain ⟨c_0, d_0, hsize⟩ := hf.polyTime.polyBounded_length.exists_le
  obtain ⟨I_k, hI_inf, hhard⟩ := hf.infinite_secure
  let bound (n : ℕ) := c_0 * (n + 1) ^ d_0
  have hbound : ComputableInPolyTime bound encUnary encUnary := by dsimp [bound]; fun_prop
  have hbound_mono : Monotone bound := fun a b hab =>
    Nat.mul_le_mul_left c_0 (Nat.pow_le_pow_left (Nat.succ_le_succ hab) d_0)
  let g := OneWayNormalization.normalize f bound
  let imgLen (n : ℕ) := 2 * bound n + 1
  have himgLen_poly : ComputableInPolyTime imgLen encUnary encUnary := by dsimp [imgLen]; fun_prop
  have himgLen : ∀ input, (g input).length = imgLen input.length :=
    fun input => BitString.length_padWord (hsize input)
  have himg_mono : Monotone imgLen := fun a b hab => by
    dsimp only [imgLen]; have := hbound_mono hab; omega
  have hg : IOOneWayAt g I_k := (IOOneWayAt.normalize ⟨hI_inf, hf.polyTime, hhard⟩ bound hbound)
  obtain ⟨c_i, d_i, himg_raw⟩ := hg.polyTime.polyBounded_length.exists_le
  have himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i := fun k => by
    simpa only [encBits_apply, himgLen, List.length_replicate] using
      himg_raw (List.replicate k false)
  let E := d_i + 4
  let γ_core := γ * (2 * E)
  let d := 2 * (E * (2 * δ + 4) + 4)
  let α := 2 * d + 4
  let deg := E * (δ + 2) + 2
  have hL_strict : StrictMono (ioCoreSeedLen imgLen d γ_core) :=
    strictMono_ioCoreSeedLen himg_mono d γ_core
  let I : Set ℕ := (ioCoreSeedLen imgLen d γ_core) '' I_k
  have hI_set_inf : I.Infinite := hI_inf.image hL_strict.injective.injOn
  have hI_mem : ∀ {n}, n ∈ I →
      GeneratorReindex.parameter (ioCoreSeedLen imgLen d γ_core) n ∈ I_k := by
    rintro n ⟨k, hkI, rfl⟩
    rwa [GeneratorReindex.parameter_apply_of_strictMono hL_strict k]
  let f_fin (k : ℕ) (x : BitString k) : BitString (imgLen k) :=
    ofList (imgLen k) (g (List.ofFn x))
  have hbucket (k : ℕ) := exists_regularity_bucket (f_fin k)
  let r (k : ℕ) : Fin (k + 1) := (hbucket k).choose
  let S (k : ℕ) : Finset (BitString k) := regularityBucket (f_fin k) (r k)
  have hS (k : ℕ) : (S k).Nonempty := (hbucket k).choose_spec.1
  have hdense (k : ℕ) : 2 ^ k ≤ (k + 1) * (S k).card := (hbucket k).choose_spec.2.1
  have hparam_tendsto := GeneratorReindex.parameter_tendsto (ioCoreSeedLen imgLen d γ_core)
  have hev_k_base : ∀ᶠ k : ℕ in atTop,
      k ∈ I_k →
      (2 * d + γ_core + γ + 8 ≤ k) ∧
      (2 * (d * Nat.log 2 k) ≤ k) ∧
      ((r k).val + d * Nat.log 2 k ≤ k) ∧
      (ioCoreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E) := by
    filter_upwards [eventually_ge_atTop (2 * d + γ_core + γ + 8),
      Nat.eventually_add_mul_log_le 0 (2 * d) Nat.one_lt_two,
      ioEventually_regularity_gap hg himgLen r hdense d,
      ioEventually_coreSeedLen_succ_le_pow himg_le d γ_core] with k hk1 hk2 hk3 hk4 hkI
    exact ⟨hk1, by rw [← Nat.mul_assoc]; omega, hk3 hkI, hk4⟩
  refine ⟨ioFullGen g imgLen d γ_core γ, I, α, hI_set_inf,
    computableInPolyTime_ioFullGen hg.polyTime himgLen_poly d γ_core γ,
    length_ioFullGen g imgLen d γ_core γ,
    ioCondSeedSet imgLen d γ_core S r, ioCondSeedSet_nonempty imgLen d γ_core S hS r, ?_, ?_⟩
  · intro adversary hadv
    obtain ⟨c_eval, d_eval, evaluate, hevaluate, -, hlaw⟩ := hadv.exists_total_seeded_evaluator
    let D_inv := (2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ
    have hinv_ppt : IsPPT encBits
        (ioCondInverter g imgLen evaluate d γ_core γ c_eval d_eval deg) :=
      isPPT_ioCondInverter hg.polyTime himgLen_poly hevaluate d γ_core γ c_eval d_eval deg
    have hinv_neg := (hg.hard _ hinv_ppt).eventually_le_inv_polynomial
      (p := fun k => (k + 1) ^ D_inv) (by fun_prop) (fun k => by positivity)
    filter_upwards [eventually_ge_atTop (ioCoreSeedLen imgLen d γ_core 0),
      hparam_tendsto.eventually hev_k_base,
      hparam_tendsto.eventually hinv_neg] with n hn0 hkbase hkinv hnI
    obtain ⟨hk_min, hk_2d, hgap, hcs_pow⟩ := hkbase (hI_mem hnI)
    have hinv_le := hkinv (hI_mem hnI)
    exact ioFullGen_condSeedSet_advantage_le himgLen E δ γ d γ_core c_eval d_eval rfl rfl
      S hS r (fun _ => rfl) hdense evaluate adversary hlaw rfl hn0 hk_min hk_2d hgap hcs_pow
      (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hinv_le)
  · filter_upwards [eventually_ge_atTop (ioCoreSeedLen imgLen d γ_core 0),
      Nat.eventually_le_log 1 Nat.one_lt_two,
      hparam_tendsto.eventually hev_k_base] with n hn0 hlog_n1 hkbase hnI
    obtain ⟨hk_min, hk_2d, hgap, hcs_pow⟩ := hkbase (hI_mem hnI)
    exact ioFullGen_condSeedSet_entropy_ge himgLen E δ γ d γ_core rfl S hS r (fun _ => rfl)
      hdense rfl hn0 hlog_n1 (by omega) hk_2d hgap hcs_pow

end Papers.arxiv_2409_12744
