module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.RoundedMLPTP

import Papers.arxiv_2411_00946.ClassContainments
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Probability.Product
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Query Collapse, Query Equivalence, and Theorem 1 (`prop:QCPCP_equiv`, `thm:1_ext`)

Formalizes `prop:QCPCP_equiv` (`main.tex:753`), its relativization (`rem:relativizing`,
`main.tex:775`), the constant-query hierarchy collapse `QCPCP_Q[O(1)] = QCPCP[O(1)]`, and
`thm:1_ext` (`main.tex:106`):

```
QCPCP_{Q, c, s}[q] ⊆ QCPCP_{1 - δ, 1 / 2 + δ}[3] ⊆ BQ · NP
```

Conditioned on a uniformly random shift `θ ∈ {0, …, K - 1}` and accurate sparse-proof Bernoulli
estimates (`RoundedMLPTP`), the learned `MLPTPInstance` equals a deterministic target
`trueRoundedMLPTP θ` with probability at least `1 - δ' / 4`. Composing with Håstad's 3-query PCP
(`lem_hastad_PCP_encoded`) on `MLPTP ∈ NP` yields a 3-query non-adaptive classical-query `QCPCP`
verifier relative to any external oracle `O`.

## Main results

* `Papers.arxiv_2411_00946.prop_QCPCP_equiv_relativized`: relativized `prop:QCPCP_equiv`
  (`rem:relativizing`), preserving oracle-freeness.
* `Papers.arxiv_2411_00946.prop_QCPCP_equiv`: `QCPCP_{Q, c, s}[q] ⊆ QCPCP_{1-δ, 1/2+δ}[3]`
  (`prop:QCPCP_equiv`, `main.tex:753`).
* `Papers.arxiv_2411_00946.QCPCP_Q_O_subset_QCPCP_O_six`,
  `Papers.arxiv_2411_00946.QCPCP_Q_const_eq_QCPCP_const`,
  `Papers.arxiv_2411_00946.QCPCP_Q_O_const_eq_QCPCP_O_const`: constant-query collapse
  `QCPCP_Q[O(1)] = QCPCP[O(1)]` (unrelativized and relativized).
* `Papers.arxiv_2411_00946.thm_1_ext`: `thm:1_ext` (`main.tex:106`).
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

private theorem length_packSampleBits {M T : ℕ} (bits : Fin M × Fin T → Bool) :
    (packSampleBits bits).length = M * T := by
  simp [packSampleBits_eq_flatMap, List.length_flatMap, List.map_const', List.sum_replicate,
    smul_eq_mul]

/-- Exact average over `F₁.bindPair (ofUniformBits rLen')` when `F₁.outputDist = μ.map g` and
`rLen'` takes a constant value `m` on the encoded support of `g`. -/
private theorem tsum_outputDist_bindPair_uniform {F₁ : UniformDualOracleCircuit}
    {rLen' : ℕ → ℕ} (hrLen' : ComputableInPolyTime rLen' encUnary encUnary)
    (O : Set (List Bool)) (x : List Bool) {α : Type*} [Fintype α] (μ : PMF α)
    (g : α → List Bool) (hF₁ : F₁.outputDist O [] x = μ.map g)
    {m : ℕ} (hr_eq : ∀ a : α, rLen' (encPair encBits encBits (x, g a)).length = m)
    (h : List Bool → ℝ) :
    (∑' r : List Bool,
      ((F₁.bindPair (UniformDualOracleCircuit.ofUniformBits rLen' hrLen')).outputDist
        O [] x r).toReal * h r) =
    ∑ a : α, (μ a).toReal *
      (((2 : ℝ) ^ m)⁻¹ * ((enumList m).map fun u => h (encPair encBits encBits (g a, u))).sum) := by
  classical
  let P := (F₁.bindPair (UniformDualOracleCircuit.ofUniformBits rLen' hrLen')).outputDist O [] x
  let U (a : α) :=
    (UniformDualOracleCircuit.ofUniformBits rLen' hrLen').outputDist O []
      (encPair encBits encBits (x, g a))
  have hU_apply (a : α) (u : List Bool) :
      U a u = if u.length = m then ((2 : ENNReal) ^ m)⁻¹ else 0 := by
    dsimp only [U]
    rw [UniformDualOracleCircuit.outputDist_ofUniformBits, hr_eq a]
  have hP_apply (r : List Bool) :
      P r = ∑ a : α, μ a * ((U a).map fun u => encPair encBits encBits (g a, u)) r := by
    dsimp only [P, U]
    rw [UniformDualOracleCircuit.outputDist_bindPair, hF₁, PMF.bind_map, PMF.bind_apply,
      tsum_fintype]
    rfl
  have hmap_apply (a : α) (r : List Bool) :
      ((U a).map fun u => encPair encBits encBits (g a, u)) r =
        if ∃ u ∈ enumList m, encPair encBits encBits (g a, u) = r then
          ((2 : ENNReal) ^ m)⁻¹
        else 0 := by
    rw [PMF.map_apply]
    by_cases hex : ∃ u ∈ enumList m, encPair encBits encBits (g a, u) = r
    · obtain ⟨u, hu, rfl⟩ := hex
      rw [ite_eq_left ⟨u, hu, rfl⟩, tsum_eq_single u]
      · rw [ite_eq_left rfl, hU_apply a u, ite_eq_left (mem_enumList.mp hu)]
      · intro u' hu'
        have hne : encPair encBits encBits (g a, u) ≠ encPair encBits encBits (g a, u') := fun h =>
          hu' (congrArg Prod.snd ((encPair encBits encBits).injective h)).symm
        exact ite_eq_right hne
    · rw [ite_eq_right hex]
      refine tsum_eq_zero_iff.mpr fun u => ?_
      by_cases heq : r = encPair encBits encBits (g a, u)
      · rw [ite_eq_left heq, hU_apply a u]
        have hlen : u.length ≠ m := fun hl => hex ⟨u, mem_enumList.mpr hl, heq.symm⟩
        exact ite_eq_right hlen
      · exact ite_eq_right heq
  let S_fin : Finset (List Bool) :=
    Finset.univ.biUnion fun a : α =>
      ((enumList m).map fun u => encPair encBits encBits (g a, u)).toFinset
  have hsupp : ∀ r ∉ S_fin, (P r).toReal * h r = 0 := by
    intro r hr
    have hP0 : P r = 0 := by
      rw [hP_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hmap_apply, ite_eq_right, mul_zero]
      rintro ⟨u, hu, rfl⟩
      apply hr
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)⟩
    rw [hP0, ENNReal.toReal_zero, zero_mul]
  rw [tsum_eq_sum hsupp]
  have hP_toReal (r : List Bool) :
      (P r).toReal =
        ∑ a : α, (μ a).toReal *
          (((U a).map fun u => encPair encBits encBits (g a, u)) r).toReal := by
    rw [hP_apply, ENNReal.toReal_sum (fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top _ r))]
    refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  simp_rw [hP_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hnodup : (enumList m).Nodup := by
    rw [enumList_eq_ofFn]
    exact List.nodup_ofFn.mpr fun i j hij => (equivFin m).symm.injective (List.ofFn_injective hij)
  let imgs : List (List Bool) := (enumList m).map fun u => encPair encBits encBits (g a, u)
  have himgs_sub : imgs.toFinset ⊆ S_fin := fun r hr =>
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hr⟩
  have hzero_out : ∀ r ∈ S_fin, r ∉ imgs.toFinset →
      (μ a).toReal * (((U a).map fun u => encPair encBits encBits (g a, u)) r).toReal * h r =
        0 := by
    intro r _ hr
    rw [hmap_apply, ite_eq_right, ENNReal.toReal_zero, mul_zero, zero_mul]
    rintro ⟨u, hu, rfl⟩
    exact hr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
  rw [← Finset.sum_subset himgs_sub hzero_out]
  have himgs_nd : imgs.Nodup :=
    hnodup.map fun u₁ u₂ heq => congrArg Prod.snd ((encPair encBits encBits).injective heq)
  rw [List.sum_toFinset _ himgs_nd, List.map_map]
  have hpow : (((2 : ENNReal) ^ m)⁻¹).toReal = ((2 : ℝ) ^ m)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hterm : (enumList m).map
      ((fun r => (μ a).toReal *
        (((U a).map fun u => encPair encBits encBits (g a, u)) r).toReal * h r) ∘
        fun u => encPair encBits encBits (g a, u)) =
      (enumList m).map fun u =>
        ((μ a).toReal * ((2 : ℝ) ^ m)⁻¹) * h (encPair encBits encBits (g a, u)) := by
    refine List.map_congr_left fun u hu => ?_
    simp only [Function.comp_apply, hmap_apply]
    rw [ite_eq_left ⟨u, hu, rfl⟩, hpow]
  rw [hterm, List.sum_map_mul_left, mul_assoc]

/-! ### `prop:QCPCP_equiv` (Relativized and Unrelativized) -/

/-- **Relativized `prop:QCPCP_equiv` (`main.tex:753` + `rem:relativizing`)**:
for any constant `q`, polynomial proof length `p`, completeness/soundness `c, s` separated by
`1 / (4 * g n)` around a polynomial-time rational midpoint `mNum n / mDen n`, external oracle `O`,
and constant `δ > 0`, every `A ∈ QCPCPQWithOracle (fun n => p.eval n) (fun _ => q) c s O` is
decided by a 3-query non-adaptive classical-query `QCPCP` verifier `W` (oracle-free if the original
`V` is oracle-free) with completeness `1 - δ` and soundness `1 / 2 + δ`. -/
theorem prop_QCPCP_equiv_relativized {q : ℕ} {p : Polynomial ℕ} {c s : ℕ → ℝ} {O : Set (List Bool)}
    {A : PromiseProblem (List Bool)}
    {V : UniformDualOracleCircuit} (hVpq : V.ProofQueryBound (fun _ => q))
    (hVout : ∀ n, 0 < V.outLen n)
    (hyes : ∀ x ∈ A.yes, ∃ y : List Bool, y.length = p.eval x.length ∧
      c x.length ≤ V.acceptProb O y x)
    (hno : ∀ x ∈ A.no, ∀ y : List Bool, y.length = p.eval x.length →
      V.acceptProb O y x ≤ s x.length)
    {g mNum mDen : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary) (hg_pos : ∀ n, 0 < g n)
    (hmNum_pt : ComputableInPolyTime mNum encUnary encNat)
    (hmDen_pt : ComputableInPolyTime mDen encUnary encNat) (hmDen_pos : ∀ n, 0 < mDen n)
    (hmid_lo : ∀ n, s n + 1 / (4 * (g n : ℝ)) ≤ (mNum n : ℝ) / (mDen n : ℝ))
    (hmid_hi : ∀ n, (mNum n : ℝ) / (mDen n : ℝ) ≤ c n - 1 / (4 * (g n : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P_total : Polynomial ℕ)
      (W : NonAdaptiveQCPCPVerifier (fun n => P_total.eval n) (fun _ => 3)),
      (V.IsOracleFree → W.sampler.IsOracleFree ∧ W.verifier.IsOracleFree) ∧
      (∃ verFun : List Bool → Bool, ComputableInPolyTime verFun encBits encBool ∧
        ∀ O' y' w, W.verifier.acceptProb O' y' w = if verFun w then 1 else 0) ∧
      (∀ x ∈ A.yes, ∃ y : List Bool, y.length = P_total.eval x.length ∧
        1 - δ ≤ W.acceptProb O y x) ∧
      (∀ x ∈ A.no, ∀ y : List Bool, y.length = P_total.eval x.length →
        W.acceptProb O y x ≤ 1 / 2 + δ) := by
  classical
  let δ' : ℝ := min δ (1 / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_le4 : δ' ≤ 1 / 4 := min_le_right _ _
  -- Replace `g` with its strictly monotone upper envelope `g' := monoEnvelope g`.
  let g' : ℕ → ℕ := monoEnvelope g
  have hg'_pt : ComputableInPolyTime g' encUnary encUnary := computableInPolyTime_monoEnvelope hg_pt
  have hg'_ge (n : ℕ) : g n ≤ g' n := le_monoEnvelope g n
  have hg'_pos (n : ℕ) : 0 < g' n := (hg_pos n).trans_le (hg'_ge n)
  have hg'_mono : Monotone g' := (strictMono_monoEnvelope g).monotone
  -- Instantiate Håstad's 3-query PCP directly on `MLPTP ∈ NP encMLPTP`.
  obtain ⟨V_H, c_r, p_H, hVH_pt, hVH_coins, hVH_q3, hVH_qlt, hVH_comp, hVH_sound, _⟩ :=
    lem_hastad_PCP_encoded mlptp_mem_NP (δ := δ' / 4) (by positivity)
  -- Polynomial parameters for random-shift rounding.
  let d := 2 * q
  let N (n : ℕ) : ℕ := p.eval n
  have hN_pt : ComputableInPolyTime N encUnary encUnary := ComputableInPolyTime.unary_eval p
  let M (n : ℕ) : ℕ := (subsetsUpTo d (N n)).length
  have hM_pt : ComputableInPolyTime M encUnary encUnary :=
    (ComputableInPolyTime.length_list (encList encUnary)).comp
      ((computableInPolyTime_subsetsUpTo d).comp hN_pt)
  have hM_pos (n : ℕ) : 0 < M n := by
    dsimp only [M]; rw [length_subsetsUpTo]; exact monomialCount_pos _ _
  let C_K : ℕ := ⌈8 / δ'⌉₊ + 1
  have hCK_pos : 0 < C_K := Nat.succ_pos _
  have hinv_CK : 1 / (C_K : ℝ) ≤ δ' / 8 := by
    have h1 : 8 / δ' < (C_K : ℝ) := by
      have := Nat.le_ceil (8 / δ')
      dsimp only [C_K]; push_cast; linarith
    rw [div_lt_iff₀ hδ'_pos] at h1
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hCK_pos) (by norm_num : (0 : ℝ) < 8)]
    linarith
  let k (n : ℕ) : ℕ := Nat.log 2 (C_K * M n + 1) + 1
  have hk_pt : ComputableInPolyTime k encUnary encUnary :=
    computableInPolyTime_log_succ_unary.comp
      (ComputableInPolyTime.unary_mul' (.const C_K) hM_pt)
  let K (n : ℕ) : ℕ := 2 ^ k n
  have hK_gt (n : ℕ) : C_K * M n + 1 < K n := Nat.lt_pow_succ_log_self one_lt_two _
  have hK_le (n : ℕ) : K n ≤ 2 * (C_K * M n + 1) := by
    have h1 : 2 ^ Nat.log 2 (C_K * M n + 1) ≤ C_K * M n + 1 :=
      Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    dsimp only [K, k]; rw [pow_succ']; omega
  have hK_pos (n : ℕ) : 0 < K n := pow_pos (by omega) _
  have hK_pt_u : ComputableInPolyTime K encUnary encUnary :=
    computableInPolyTime_two_pow_unary hk_pt
      (ComputableInPolyTime.unary_mul' (.const 2)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const C_K) hM_pt) (.const 1)))
      hK_le
  have hK_pt_b : ComputableInPolyTime K encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hK_pt_u
  have hM_div_K (n : ℕ) : (M n : ℝ) / (K n : ℝ) ≤ δ' / 8 := by
    have h1 : (C_K : ℝ) * (M n : ℝ) ≤ (K n : ℝ) := by
      have : C_K * M n ≤ K n := by have := hK_gt n; omega
      exact_mod_cast this
    have h2 : (M n : ℝ) / (K n : ℝ) ≤ 1 / (C_K : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hK_pos n)) (Nat.cast_pos.mpr hCK_pos), one_mul]
      linarith
    exact h2.trans hinv_CK
  let B (n : ℕ) : ℕ := 8 * M n * 2 ^ d * g' n + 1
  have hB_pos (n : ℕ) : 0 < B n := Nat.succ_pos _
  have hB_pt_u : ComputableInPolyTime B encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (.const 8) hM_pt) (.const (2 ^ d))) hg'_pt)
      (.const 1)
  have hB_pt_b : ComputableInPolyTime B encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hB_pt_u
  let r_δ : ℕ := Nat.clog 2 (⌈8 / δ'⌉₊ + 1)
  have hinv_2r : (2 : ℝ) ^ (-(r_δ : ℤ)) ≤ δ' / 8 := by
    have h1 : ⌈8 / δ'⌉₊ + 1 ≤ 2 ^ r_δ := Nat.le_pow_clog one_lt_two _
    have h2 : 8 / δ' < (2 : ℝ) ^ r_δ := by
      have hceil := Nat.le_ceil (8 / δ')
      have h1R : ((⌈8 / δ'⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r_δ := by exact_mod_cast h1
      push_cast at h1R
      linarith
    rw [zpow_neg, zpow_natCast, inv_eq_one_div,
      div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r_δ) (by norm_num : (0 : ℝ) < 8)]
    rw [div_lt_iff₀ hδ'_pos] at h2
    linarith
  let T (n : ℕ) : ℕ := (r_δ + M n + 2) * (4 * K n * B n) ^ 2 + 1
  have hT_pos (n : ℕ) : 0 < T n := Nat.succ_pos _
  have hT_pt : ComputableInPolyTime T encUnary encUnary := by
    have hfac := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (.const 4) hK_pt_u) hB_pt_u
    have hsq : ComputableInPolyTime (fun n => (4 * K n * B n) ^ 2) encUnary encUnary :=
      (ComputableInPolyTime.unary_mul' hfac hfac).of_enc_eq fun n =>
        congrArg encUnary (by ring)
    have hlin := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const r_δ) hM_pt) (.const 2)
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hlin hsq) (.const 1)
  -- Post-processor on `((x, z), θ_bits)` and polynomial bound on encoded `MLPTPInstance` length.
  let postInst0 : (List Bool × List Bool) × List Bool → MLPTPInstance := fun q =>
    let n := q.1.1.length
    buildRoundedMLPTP d (N n) (B n) (K n) (T n) (mNum n) (mDen n) (binaryValue q.2) q.1.2
  have hpost0_pt : ComputableInPolyTime postInst0
      (encPair (encPair encBits encBits) encBits) encMLPTP := by
    have hxz : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1)
        (encPair (encPair encBits encBits) encBits) (encPair encBits encBits) :=
      ComputableInPolyTime.fst _ _
    have hxlen : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.1.length)
        (encPair (encPair encBits encBits) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp ((ComputableInPolyTime.fst _ _).comp hxz)
    have hz : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.2)
        (encPair (encPair encBits encBits) encBits) encBits :=
      (ComputableInPolyTime.snd _ _).comp hxz
    have hθ : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => binaryValue q.2)
        (encPair (encPair encBits encBits) encBits) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.snd _ _)
    exact computableInPolyTime_buildRoundedMLPTP d (hN_pt.comp hxlen) (hB_pt_b.comp hxlen)
      (hK_pt_b.comp hxlen) (hT_pt.comp hxlen) (hmNum_pt.comp hxlen) (hmDen_pt.comp hxlen) hθ hz
  obtain ⟨C_e, D_e, hCe⟩ := hpost0_pt.polyBounded_length.exists_le
  have hin_pt : ComputableInPolyTime
      (fun n => 2 * (2 * n + 1 + M n * T n) + 1 + k n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2)
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul' (.const 2) .id') (.const 1))
              (ComputableInPolyTime.unary_mul' hM_pt hT_pt)))
          (.const 1))
        hk_pt)
      (.const 1)
  obtain ⟨C_in, D_in, hCin⟩ := hin_pt.polyBounded_length.exists_le
  let P_enc : Polynomial ℕ :=
    Polynomial.C C_e * (Polynomial.C C_in * (Polynomial.X + 1) ^ D_in) ^ D_e
  have hPenc_ge (x z θ_bits : List Bool) (hz : z.length = M x.length * T x.length)
      (hθb : θ_bits.length = k x.length) :
      (encMLPTP (postInst0 ((x, z), θ_bits))).length ≤ P_enc.eval x.length := by
    have h1 := hCe ((x, z), θ_bits)
    have h2 := hCin x.length
    simp only [encUnary_apply, List.length_replicate] at h2
    have hlen_pair :
        (encPair (encPair encBits encBits) encBits ((x, z), θ_bits)).length + 1 =
          2 * (2 * x.length + 1 + M x.length * T x.length) + 1 + k x.length + 1 := by
      simp [encPair_apply, encBits_apply, length_frame, hz, hθb]
    rw [hlen_pair] at h1
    have hpow := Nat.pow_le_pow_left h2 D_e
    have h3 : C_e * (2 * (2 * x.length + 1 + M x.length * T x.length) + 1 + k x.length + 1) ^ D_e ≤
        C_e * (C_in * (x.length + 1) ^ D_in) ^ D_e := Nat.mul_le_mul_left C_e hpow
    have hev : P_enc.eval x.length = C_e * (C_in * (x.length + 1) ^ D_in) ^ D_e := by
      simp [P_enc]
    rw [hev]
    exact h1.trans h3
  let P_block : Polynomial ℕ := p_H.comp P_enc
  have hPblock_ge (x z θ_bits : List Bool) (hz : z.length = M x.length * T x.length)
      (hθb : θ_bits.length = k x.length) :
      p_H.eval (encMLPTP (postInst0 ((x, z), θ_bits))).length ≤ P_block.eval x.length := by
    rw [Polynomial.eval_comp]
    exact eval_poly_mono p_H (hPenc_ge x z θ_bits hz hθb)
  let r_H (n : ℕ) : ℕ := c_r * (Nat.log 2 (P_enc.eval n + 1) + 1)
  have hrH_pt : ComputableInPolyTime r_H encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const c_r)
      (computableInPolyTime_log_succ_unary.comp (ComputableInPolyTime.unary_eval P_enc))
  have hrH_ge (x z θ_bits : List Bool) (hz : z.length = M x.length * T x.length)
      (hθb : θ_bits.length = k x.length) :
      V_H.coins (postInst0 ((x, z), θ_bits)) ≤ r_H x.length := by
    rw [hVH_coins]
    dsimp only [r_H]
    exact Nat.mul_le_mul_left c_r (Nat.add_le_add_right
      (Nat.log_mono_right (Nat.add_le_add_right (hPenc_ge x z θ_bits hz hθb) 1)) 1)
  obtain ⟨C_Kbd, D_Kbd, hCKbd⟩ := hK_pt_u.polyBounded_length.exists_le
  let P_total : Polynomial ℕ :=
    Polynomial.C C_Kbd * (Polynomial.X + 1) ^ D_Kbd * P_block
  have hPtotal_ge (n : ℕ) : K n * P_block.eval n ≤ P_total.eval n := by
    have hKbd := hCKbd n
    simp only [encUnary_apply, List.length_replicate] at hKbd
    have hev : P_total.eval n = C_Kbd * (n + 1) ^ D_Kbd * P_block.eval n := by simp [P_total]
    rw [hev]
    exact Nat.mul_le_mul_right _ hKbd
  -- Build the quantum sampler `S = F_sparse.bindPair (ofUniformBits rLen')`.
  let F_sparse := sparseProofSampler V hVout d N hN_pt T hT_pt
  let len2 (n : ℕ) : ℕ := 2 * n + 1 + M n * T n
  have hlen2_pt : ComputableInPolyTime len2 encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) .id') (.const 1))
      (ComputableInPolyTime.unary_mul' hM_pt hT_pt)
  have hM_mono : Monotone M := fun a b hab => by
    dsimp only [M]
    rw [length_subsetsUpTo, length_subsetsUpTo, ← card_filter_card_le_eq_monomialCount,
      ← card_filter_card_le_eq_monomialCount]
    let e : Fin (N a) ↪ Fin (N b) := Fin.castLEEmb (eval_poly_mono p hab)
    refine Finset.card_le_card_of_injOn (fun S => S.map e) ?_ ?_
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
      exact ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact hS.2⟩
    · intro S₁ _ S₂ _ h
      exact Finset.map_injective e h
  have hT_mono : Monotone T := fun a b hab => by
    have hMab := hM_mono hab
    have hkab : k a ≤ k b :=
      Nat.add_le_add_right
        (Nat.log_mono_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hMab) 1)) 1
    have hKab : K a ≤ K b := Nat.pow_le_pow_right (by omega) hkab
    have hBab : B a ≤ B b := by
      dsimp only [B]
      have h1 : 8 * M a * 2 ^ d * g' a ≤ 8 * M b * 2 ^ d * g' b :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMab)) (hg'_mono hab)
      omega
    dsimp only [T]
    have hfac : 4 * K a * B a ≤ 4 * K b * B b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hKab) hBab
    have hsq : (4 * K a * B a) ^ 2 ≤ (4 * K b * B b) ^ 2 := Nat.pow_le_pow_left hfac 2
    have hlin : r_δ + M a + 2 ≤ r_δ + M b + 2 := by omega
    have := Nat.mul_le_mul hlin hsq
    omega
  have hlen2_strict : StrictMono len2 := fun a b hab => by
    have hMT : M a * T a ≤ M b * T b := Nat.mul_le_mul (hM_mono hab.le) (hT_mono hab.le)
    dsimp only [len2]; omega
  have hlen2_ge (n : ℕ) : n ≤ len2 n := by dsimp only [len2]; omega
  let rLen' (n₂ : ℕ) : ℕ :=
    let n := invStrictMono len2 n₂
    k n + r_H n
  have hrLen'_pt : ComputableInPolyTime rLen' encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (hk_pt.comp (computableInPolyTime_invStrictMono hlen2_pt))
      (hrH_pt.comp (computableInPolyTime_invStrictMono hlen2_pt))
  have hrLen'_apply (n : ℕ) : rLen' (len2 n) = k n + r_H n := by
    dsimp only [rLen']
    rw [invStrictMono_apply hlen2_strict hlen2_ge n]
  let S : UniformDualOracleCircuit :=
    F_sparse.bindPair (UniformDualOracleCircuit.ofUniformBits rLen' hrLen'_pt)
  -- Classical index decoder and verdict circuit.
  let decPair (r : List Bool) : List Bool × List Bool :=
    (Decoder.pair Decoder.bits Decoder.bits).decode r
  let instOf (p : List Bool × List Bool) : MLPTPInstance :=
    let zu := decPair p.2
    postInst0 ((p.1, zu.1), zu.2.take (k p.1.length))
  let θOf (p : List Bool × List Bool) : ℕ :=
    binaryValue ((decPair p.2).2.take (k p.1.length))
  let coinsCapped (p : List Bool × List Bool) : ℕ :=
    (List.range (r_H p.1.length + 1)).idxOf (V_H.coins (instOf p))
  let ρOf (p : List Bool × List Bool) : List Bool :=
    ((decPair p.2).2.drop (k p.1.length)).take (coinsCapped p)
  let decIdx (p : List Bool × List Bool) : List ℕ :=
    (V_H.queries (instOf p, ρOf p)).map (· + θOf p * P_block.eval p.1.length)
  have hdecPair_pt : ComputableInPolyTime (fun p : List Bool × List Bool => decPair p.2)
      (encPair encBits encBits) (encPair encBits encBits) :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      (ComputableInPolyTime.snd _ _)
  have hxlen_p : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)
  have hθbits_pt : ComputableInPolyTime
      (fun p : List Bool × List Bool => (decPair p.2).2.take (k p.1.length))
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      ((ComputableInPolyTime.snd _ _).comp hdecPair_pt) (hk_pt.comp hxlen_p)
  have hinst_pt : ComputableInPolyTime instOf (encPair encBits encBits) encMLPTP :=
    hpost0_pt.comp
      (((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.fst _ _).comp hdecPair_pt)).prod hθbits_pt)
  have hθOf_pt : ComputableInPolyTime θOf (encPair encBits encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp hθbits_pt
  have hcoinsCapped_pt : ComputableInPolyTime coinsCapped (encPair encBits encBits) encUnary := by
    have hrg : ComputableInPolyTime
        (fun p : List Bool × List Bool => List.range (r_H p.1.length + 1))
        (encPair encBits encBits) (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_add' (hrH_pt.comp hxlen_p) (.const 1)))).of_enc_eq
            fun p => by simp
    exact ComputableInPolyTime.idxOfWithInput hrg (hVH_pt.coins.comp hinst_pt)
  have hρOf_pt : ComputableInPolyTime ρOf (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput
        ((ComputableInPolyTime.snd _ _).comp hdecPair_pt) (hk_pt.comp hxlen_p))
      hcoinsCapped_pt
  have hdecIdx_pt : ComputableInPolyTime decIdx (encPair encBits encBits) (encList encNat) := by
    have hq_pt := hVH_pt.queries.comp (hinst_pt.prod hρOf_pt)
    have hoff_pt : ComputableInPolyTime
        (fun p : List Bool × List Bool => θOf p * P_block.eval p.1.length)
        (encPair encBits encBits) encNat :=
      ComputableInPolyTime.binary_mul' hθOf_pt
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.unary_eval P_block).comp hxlen_p))
    refine ComputableInPolyTime.mapWithInput hq_pt ?_
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.snd _ _) (hoff_pt.comp (ComputableInPolyTime.fst _ _))
  have hdecIdx_len (x r : List Bool) : (decIdx (x, r)).length ≤ 3 := by
    dsimp only [decIdx]; rw [List.length_map]; exact hVH_q3 _ _
  let verFun (w : List Bool) : Bool :=
    let t := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode w
    V_H.verdict ((instOf t.1, ρOf t.1), t.2)
  have hverFun_pt : ComputableInPolyTime verFun encBits encBool := by
    have ht :=
      (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime
    have ht1 := (ComputableInPolyTime.fst _ _).comp ht
    have ht2 := (ComputableInPolyTime.snd _ _).comp ht
    exact hVH_pt.verdict.comp (((hinst_pt.comp ht1).prod (hρOf_pt.comp ht1)).prod ht2)
  obtain ⟨verCirc, hvo, hvp, hvout, hvacc⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeBool hverFun_pt
  let W : NonAdaptiveQCPCPVerifier (fun n => P_total.eval n) (fun _ => 3) :=
    { sampler := S
      sampler_proofFree := UniformDualOracleCircuit.isProofFree_bindPair
        (isProofFree_sparseProofSampler V hVout d N hN_pt T hT_pt)
        (UniformDualOracleCircuit.isProofFree_ofUniformBits rLen' hrLen'_pt)
      decodeIndices := decIdx
      computableInPolyTime_decodeIndices := hdecIdx_pt
      indices_length_le := hdecIdx_len
      verifier := verCirc
      verifier_proofFree := hvp
      verifier_outLen_pos := fun n => by rw [(hvout n).2]; exact Nat.one_pos }
  have hW_of : V.IsOracleFree → W.sampler.IsOracleFree ∧ W.verifier.IsOracleFree := fun hVof =>
    ⟨UniformDualOracleCircuit.isOracleFree_bindPair
        (isOracleFree_sparseProofSampler hVof hVout d N hN_pt T hT_pt)
        (UniformDualOracleCircuit.isOracleFree_ofUniformBits rLen' hrLen'_pt),
      hvo⟩
  -- Shared evaluation & bad-event bounds for any input `x`.
  have hcoinsCapped_eq (x z θ_bits : List Bool) (hz : z.length = M x.length * T x.length)
      (hθb : θ_bits.length = k x.length) (ρ_full : List Bool) :
      coinsCapped (x, encPair encBits encBits (z, θ_bits ++ ρ_full)) =
        V_H.coins (postInst0 ((x, z), θ_bits)) := by
    dsimp only [coinsCapped, instOf, decPair]
    rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc,
      List.take_append_of_le_length hθb.symm.le, List.take_of_length_le hθb.le]
    have hle := hrH_ge x z θ_bits hz hθb
    have hlt : V_H.coins (postInst0 ((x, z), θ_bits)) < r_H x.length + 1 := by omega
    have hidx := List.Nodup.idxOf_getElem List.nodup_range
      (V_H.coins (postInst0 ((x, z), θ_bits))) (by rw [List.length_range]; exact hlt)
    rw [List.getElem_range] at hidx
    exact hidx
  have hW_eval (x y : List Bool) :
      let n := x.length
      let Slist := subsetsUpTo d (N n)
      let pTrue (i : Fin (M n)) : ℝ :=
        V.acceptProb O (indicatorBits (N n) (Slist[i.1]'i.2)) x
      let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T n) =>
        bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)
      W.acceptProb O y x =
        ∑ bits : Fin (M n) × Fin (T n) → Bool, (μ bits).toReal *
          (((K n : ℝ))⁻¹ *
            ∑ θ : Fin (K n),
              ((2 : ℝ) ^ r_H n)⁻¹ *
                ((enumList (r_H n)).map fun ρ_full =>
                  let r := encPair encBits encBits
                    (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                  if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                      (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum) := by
    intro n Slist pTrue μ
    rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
    have hver (r : List Bool) :
        W.verifier.acceptProb O []
          (encPair (encPair encBits encBits) encBits
            ((x, r), (W.decodeIndices (x, r)).map fun i => y.getD i false)) =
        if V_H.verdict ((instOf (x, r), ρOf (x, r)),
            (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0 := by
      dsimp only [W]
      rw [hvacc]
      have hdec : verFun (encPair (encPair encBits encBits) encBits
            ((x, r), (decIdx (x, r)).map fun i => y.getD i false)) =
          V_H.verdict ((instOf (x, r), ρOf (x, r)),
            (decIdx (x, r)).map fun i => y.getD i false) := by
        dsimp only [verFun]
        rw [(Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode_enc]
      rw [hdec]
    simp_rw [hver]
    have hFdist : F_sparse.outputDist O [] x = μ.map packSampleBits := by
      dsimp only [F_sparse, μ, pTrue, Slist, M, N, n]
      exact outputDist_sparseProofSampler V hVout d N hN_pt T hT_pt O [] x
    have hr_eq (bits : Fin (M n) × Fin (T n) → Bool) :
        rLen' (encPair encBits encBits (x, packSampleBits bits)).length = k n + r_H n := by
      have hlen : (encPair encBits encBits (x, packSampleBits bits)).length = len2 n := by
        simp [encPair_apply, encBits_apply, length_frame, length_packSampleBits, len2, n]
      rw [hlen, hrLen'_apply n]
    rw [tsum_outputDist_bindPair_uniform hrLen'_pt O x μ packSampleBits hFdist hr_eq]
    refine Finset.sum_congr rfl fun bits _ => ?_
    congr 1
    rw [sum_enumList_add, pow_add, mul_inv, mul_assoc, ← List.sum_map_mul_left,
      sum_enumList_eq_sum_fin]
    have hKR : ((K n : ℕ) : ℝ) = (2 : ℝ) ^ k n := by dsimp only [K]; push_cast; rfl
    rw [hKR]
  have hbad_bounds (x : List Bool) :
      let n := x.length
      let Slist := subsetsUpTo d (N n)
      let pTrue (i : Fin (M n)) : ℝ :=
        V.acceptProb O (indicatorBits (N n) (Slist[i.1]'i.2)) x
      let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T n) =>
        bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)
      let ε₀ : ℝ := 1 / (4 * (K n : ℝ) * (B n : ℝ))
      let BadBits : Set (Fin (M n) × Fin (T n) → Bool) :=
        {bits | ∃ i : Fin (M n),
          ε₀ ≤ |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i|}
      let BadShift : Finset (Fin (K n)) :=
        Finset.univ.filter fun θ : Fin (K n) =>
          ∃ i : Fin (M n), ∃ z : ℤ,
            |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤ 1 / (4 * (K n : ℝ))
      (∑ bits ∈ Finset.univ.filter (fun bits => bits ∈ BadBits), (μ bits).toReal) ≤ δ' / 8 ∧
      (BadShift.card : ℝ) / (K n : ℝ) ≤ δ' / 8 := by
    intro n Slist pTrue μ ε₀ BadBits BadShift
    have hε₀_pos : 0 < ε₀ := by positivity
    constructor
    · have hmeas : (∑ bits ∈ Finset.univ.filter (fun bits => bits ∈ BadBits), (μ bits).toReal) =
          (μ.toOuterMeasure BadBits).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum (fun b _ => ne_top_of_le_ne_top (PMF.apply_ne_top μ b)
            (Set.indicator_le_self _ _ _)),
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ BadBits <;> simp [Set.indicator, hb]
      rw [hmeas]
      refine (bernoulli_matrix_hoeffding_union (hT_pos n) pTrue
        (fun i => V.acceptProb_nonneg O _ x) (fun i => V.acceptProb_le_one O _ x)
        hε₀_pos.le).trans ?_
      rw [show -2 * (T n : ℝ) * ε₀ ^ 2 = -(2 * (T n : ℝ) * ε₀ ^ 2) by ring]
      refine (two_mul_exp_le_inv_two_pow r_δ (M n) ?_).trans hinv_2r
      have hTeq : ((r_δ + M n + 2 : ℕ) : ℝ) * (4 * (K n : ℝ) * (B n : ℝ)) ^ 2 ≤ (T n : ℝ) := by
        dsimp only [T]; push_cast; linarith
      have hden_pos : 0 < (4 * (K n : ℝ) * (B n : ℝ)) ^ 2 := by positivity
      have hmul : 2 * (T n : ℝ) * ε₀ ^ 2 ≥ 2 * ((r_δ : ℝ) + M n + 2) := by
        dsimp only [ε₀]
        rw [div_pow, one_pow, mul_div_assoc', mul_one, ge_iff_le, le_div_iff₀ hden_pos]
        push_cast at hTeq
        linarith
      linarith
    · have hsub : BadShift ⊆ Finset.univ.biUnion fun i : Fin (M n) =>
          Finset.univ.filter fun θ : Fin (K n) =>
            ∃ z : ℤ, |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤
              1 / (4 * (K n : ℝ)) := by
        intro θ hθ
        obtain ⟨i, hz⟩ := (Finset.mem_filter.mp hθ).2
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
      have hcard : BadShift.card ≤ M n :=
        calc BadShift.card
            ≤ (Finset.univ.biUnion fun i : Fin (M n) =>
                Finset.univ.filter fun θ : Fin (K n) =>
                  ∃ z : ℤ, |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤
                    1 / (4 * (K n : ℝ))).card := Finset.card_le_card hsub
          _ ≤ ∑ i : Fin (M n),
                (Finset.univ.filter fun θ : Fin (K n) =>
                  ∃ z : ℤ, |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤
                    1 / (4 * (K n : ℝ))).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin (M n), 1 := Finset.sum_le_sum fun i _ => card_badShift_le_one (hK_pos n) _
          _ = M n := by simp
      have hcardR : (BadShift.card : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hcard
      exact (div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)).trans (hM_div_K n)
  have hsum_μ (x : List Bool) :
      let n := x.length
      let Slist := subsetsUpTo d (N n)
      let pTrue (i : Fin (M n)) : ℝ :=
        V.acceptProb O (indicatorBits (N n) (Slist[i.1]'i.2)) x
      let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T n) =>
        bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)
      (∑ bits : Fin (M n) × Fin (T n) → Bool, (μ bits).toReal) = 1 := by
    intro n Slist pTrue μ
    rw [← ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top μ b)]
    have hts := μ.tsum_coe
    rw [tsum_fintype] at hts
    rw [hts, ENNReal.toReal_one]
  refine ⟨P_total, W, hW_of, ⟨verFun, hverFun_pt, hvacc⟩, ?_, ?_⟩
  · -- Completeness: `x ∈ A.yes`.
    intro x hx
    let n := x.length
    let Slist := subsetsUpTo d (N n)
    let pTrue (i : Fin (M n)) : ℝ :=
      V.acceptProb O (indicatorBits (N n) (Slist[i.1]'i.2)) x
    let trueInst (θ : Fin (K n)) : MLPTPInstance :=
      trueRoundedMLPTP d (N n) (B n) (K n) (mNum n) (mDen n) θ.1 pTrue
    have htrue_yes (θ : Fin (K n)) : trueInst θ ∈ MLPTP := by
      rw [mem_MLPTP_iff]
      obtain ⟨y₀, hy₀len, hy₀acc⟩ := hyes x hx
      let yFn : Fin (N n) → Bool := fun i => y₀[i.1]'(by rw [hy₀len]; exact i.2)
      have hy₀_eq : List.ofFn yFn = y₀ :=
        List.ext_getElem (by simp [hy₀len, N, n]) fun i _ _ => by simp [yFn]
      have herr := abs_evalReal_trueRoundedMLPTP_sub_le hVpq O (N n) (B n) (K n) (mNum n) (mDen n)
        (hK_pos n) (hB_pos n) (hmDen_pos n) x θ yFn
      rw [hy₀_eq] at herr
      have hlo := (abs_le.mp herr).1
      have hgR : (0 : ℝ) < g n := Nat.cast_pos.mpr (hg_pos n)
      have herr_lt : (M n : ℝ) * (2 : ℝ) ^ d / (B n : ℝ) ≤ 1 / (8 * (g n : ℝ)) := by
        have hB_ge : 8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ) ≤ (B n : ℝ) := by
          have h1 : 8 * M n * 2 ^ d * g n ≤ B n := by
            dsimp only [B]
            have := Nat.mul_le_mul_left (8 * M n * 2 ^ d) (hg'_ge n)
            omega
          exact_mod_cast h1
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hB_pos n)) (by positivity)]
        linarith
      have hthresh : ((trueInst θ).thresholdNum : ℝ) / ((trueInst θ).gridDenom : ℝ) =
          (mNum n : ℝ) / (mDen n : ℝ) := by
        dsimp only [trueInst]
        rw [trueRoundedMLPTP_thresholdNum, trueRoundedMLPTP_gridDenom]
        push_cast
        exact mul_div_mul_left _ _ (Nat.cast_pos.mpr (hB_pos n)).ne'
      have hgd : 0 < (trueInst θ).gridDenom := by
        dsimp only [trueInst]
        rw [trueRoundedMLPTP_gridDenom]
        exact Nat.mul_pos (hB_pos n) (hmDen_pos n)
      have hnv : y₀.length = (trueInst θ).numVars := by
        dsimp only [trueInst]
        rw [trueRoundedMLPTP_numVars]
        exact hy₀len
      refine ⟨hgd, y₀, hnv, ?_⟩
      rw [hthresh]
      have h8 : 1 / (8 * (g n : ℝ)) ≤ 1 / (4 * (g n : ℝ)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        linarith
      linarith [hmid_hi n]
    have hπ_ex (θ : Fin (K n)) : ∃ π : List Bool,
        π.length = p_H.eval (encMLPTP (trueInst θ)).length ∧
        1 - δ' / 4 ≤ V_H.acceptProb (trueInst θ) π :=
      hVH_comp (trueInst θ) (htrue_yes θ)
    choose π hπ_len hπ_acc using hπ_ex
    let blk (θ : Fin (K n)) : List Bool :=
      (π θ ++ List.replicate (P_block.eval n) false).take (P_block.eval n)
    have hblk_len (θ : Fin (K n)) : (blk θ).length = P_block.eval n := by simp [blk]
    let padLen := P_total.eval n - K n * P_block.eval n
    let y : List Bool := ((List.finRange (K n)).flatMap blk) ++ List.replicate padLen false
    have hy_len : y.length = P_total.eval n := by
      dsimp only [y, padLen]
      rw [List.length_append, List.length_flatMap, List.length_replicate]
      have hmap : ((List.finRange (K n)).map fun θ => (blk θ).length) =
          List.replicate (K n) (P_block.eval n) := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂; simp [hblk_len]
      rw [hmap, List.sum_replicate, smul_eq_mul]
      have := hPtotal_ge n
      omega
    refine ⟨y, hy_len, ?_⟩
    rw [hW_eval x y]
    let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T n) =>
      bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)
    let ε₀ : ℝ := 1 / (4 * (K n : ℝ) * (B n : ℝ))
    let BadBits : Set (Fin (M n) × Fin (T n) → Bool) :=
      {bits | ∃ i : Fin (M n),
        ε₀ ≤ |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i|}
    let BadShift : Finset (Fin (K n)) :=
      Finset.univ.filter fun θ : Fin (K n) =>
        ∃ i : Fin (M n), ∃ z : ℤ,
          |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤ 1 / (4 * (K n : ℝ))
    obtain ⟨hbadB, hbadS⟩ := hbad_bounds x
    have hinner_nonneg (bits : Fin (M n) × Fin (T n) → Bool) (θ : Fin (K n)) :
        0 ≤ ((2 : ℝ) ^ r_H n)⁻¹ *
          ((enumList (r_H n)).map fun ρ_full =>
            let r := encPair encBits encBits
              (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
            if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum := by
      refine mul_nonneg (by positivity) (List.sum_nonneg ?_)
      intro v hv
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      dsimp only
      split_ifs <;> norm_num
    have hgood_bits (bits : Fin (M n) × Fin (T n) → Bool) (hbits : bits ∉ BadBits) :
        (1 - δ' / 8) * (1 - δ' / 4) ≤
          ((K n : ℝ))⁻¹ *
            ∑ θ : Fin (K n),
              ((2 : ℝ) ^ r_H n)⁻¹ *
                ((enumList (r_H n)).map fun ρ_full =>
                  let r := encPair encBits encBits
                    (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                  if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                      (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum := by
      have hbits' : ∀ i : Fin (M n),
          |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| ≤
            1 / (4 * (K n : ℝ) * (B n : ℝ)) := fun i => by
        have hnot : ¬ ε₀ ≤
            |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| :=
          fun h => hbits ⟨i, h⟩
        linarith
      have hθ_good (θ : Fin (K n)) (hθnot : θ ∉ BadShift) :
          1 - δ' / 4 ≤
            ((2 : ℝ) ^ r_H n)⁻¹ *
              ((enumList (r_H n)).map fun ρ_full =>
                let r := encPair encBits encBits
                  (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                    (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum := by
        let θ_bits := binaryWord (k n) θ.1
        have hθlen : θ_bits.length = k n := length_binaryWord θ.2
        have hθval : binaryValue θ_bits = θ.1 := binaryValue_binaryWord (k n) θ.1
        have hshift_good : ∀ i : Fin (M n), ∀ z : ℤ,
            1 / (4 * (K n : ℝ)) < |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| := by
          intro i z; by_contra hle
          exact hθnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, z, not_lt.mp hle⟩)
        have hinst_eq : postInst0 ((x, packSampleBits bits), θ_bits) = trueInst θ := by
          dsimp only [postInst0, trueInst]
          rw [hθval]
          exact buildRoundedMLPTP_eq_trueRoundedMLPTP (hK_pos n) (hB_pos n) (hT_pos n)
            pTrue (fun i => V.acceptProb_nonneg O _ x) θ hshift_good bits hbits'
        have hzlen : (packSampleBits bits).length = M n * T n := length_packSampleBits bits
        have hc_le : V_H.coins (trueInst θ) ≤ r_H n := by
          rw [← hinst_eq]; exact hrH_ge x (packSampleBits bits) θ_bits hzlen hθlen
        have hp_le : p_H.eval (encMLPTP (trueInst θ)).length ≤ P_block.eval n := by
          rw [← hinst_eq]; exact hPblock_ge x (packSampleBits bits) θ_bits hzlen hθlen
        have hmap_eq :
            ((enumList (r_H n)).map fun ρ_full =>
              let r := encPair encBits encBits (packSampleBits bits, θ_bits ++ ρ_full)
              if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                  (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0) =
            (enumList (r_H n)).map fun ρ_full =>
              if V_H.accepts (trueInst θ) (π θ) (ρ_full.take (V_H.coins (trueInst θ))) then
                1 else 0 := by
          refine List.map_congr_left fun ρ_full _ => ?_
          let r := encPair encBits encBits (packSampleBits bits, θ_bits ++ ρ_full)
          have hinst_r : instOf (x, r) = trueInst θ := by
            dsimp only [instOf, r, decPair]
            rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              List.take_append_of_le_length hθlen.symm.le, List.take_of_length_le hθlen.le]
            exact hinst_eq
          have hρ_r : ρOf (x, r) = ρ_full.take (V_H.coins (trueInst θ)) := by
            dsimp only [ρOf, r, decPair]
            rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              List.drop_append, hθlen, Nat.sub_self, List.drop_zero,
              List.drop_eq_nil_of_le (by rw [hθlen]), List.nil_append,
              hcoinsCapped_eq x (packSampleBits bits) θ_bits hzlen hθlen ρ_full, hinst_eq]
          have hθ_r : θOf (x, r) = θ.1 := by
            dsimp only [θOf, r, decPair]
            rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              List.take_append_of_le_length hθlen.symm.le, List.take_of_length_le hθlen.le, hθval]
          have hans_r : (decIdx (x, r)).map (fun i => y.getD i false) =
              PCPVerifier.answers (π θ)
                (V_H.queries (trueInst θ, ρ_full.take (V_H.coins (trueInst θ)))) := by
            dsimp only [decIdx, PCPVerifier.answers]
            rw [hinst_r, hρ_r, hθ_r, List.map_map]
            refine List.map_congr_left fun i hi => ?_
            have hi_lt_pH : i < p_H.eval (encMLPTP (trueInst θ)).length := hVH_qlt _ _ i hi
            have hi_lt_B : i < P_block.eval n := hi_lt_pH.trans_le hp_le
            dsimp only [Function.comp_apply, y]
            rw [getD_concat_blocks blk hblk_len _ θ hi_lt_B]
            dsimp only [blk]
            rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi_lt_B,
              List.getElem?_append_left (by rw [hπ_len θ]; exact hi_lt_pH),
              ← List.getD_eq_getElem?_getD]
          dsimp only [r]
          rw [hinst_r, hρ_r, hans_r]
          rfl
        rw [hmap_eq, avg_enumList_take hc_le
          (fun ρ => if V_H.accepts (trueInst θ) (π θ) ρ then (1 : ℝ) else 0),
          avg_enumList_accepts]
        exact hπ_acc θ
      have hcard_good : ((Finset.univ \ BadShift).card : ℝ) / (K n : ℝ) ≥ 1 - δ' / 8 := by
        have hdiff : (Finset.univ \ BadShift).card = K n - BadShift.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        have hleK : BadShift.card ≤ K n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        have hcast : ((Finset.univ \ BadShift).card : ℝ) = (K n : ℝ) - (BadShift.card : ℝ) := by
          rw [hdiff, Nat.cast_sub hleK]
        rw [hcast, sub_div, div_self (Nat.cast_pos.mpr (hK_pos n)).ne']
        linarith
      calc (1 - δ' / 8) * (1 - δ' / 4)
          ≤ (((Finset.univ \ BadShift).card : ℝ) / (K n : ℝ)) * (1 - δ' / 4) :=
            mul_le_mul_of_nonneg_right hcard_good (by linarith)
        _ = ((K n : ℝ))⁻¹ * ∑ _θ ∈ Finset.univ \ BadShift, (1 - δ' / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]; ring
        _ ≤ ((K n : ℝ))⁻¹ * ∑ θ ∈ Finset.univ \ BadShift,
              ((2 : ℝ) ^ r_H n)⁻¹ *
                ((enumList (r_H n)).map fun ρ_full =>
                  let r := encPair encBits encBits
                    (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                  if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                      (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ hθ => ?_) (by positivity)
            exact hθ_good θ (Finset.mem_sdiff.mp hθ).2
        _ ≤ ((K n : ℝ))⁻¹ * ∑ θ : Fin (K n),
              ((2 : ℝ) ^ r_H n)⁻¹ *
                ((enumList (r_H n)).map fun ρ_full =>
                  let r := encPair encBits encBits
                    (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                  if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                      (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun θ _ _ => hinner_nonneg bits θ
    have hgood_weight : 1 - δ' / 8 ≤
        ∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits), (μ bits).toReal := by
      have hpart : (∑ bits ∈ Finset.univ.filter (fun bits => bits ∈ BadBits), (μ bits).toReal) +
          (∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits), (μ bits).toReal) = 1 := by
        rw [Finset.sum_filter_add_sum_filter_not]
        exact hsum_μ x
      linarith
    have hstep1 : 1 - δ' / 2 ≤ (1 - δ' / 8) * (1 - δ' / 4) := by nlinarith
    have hstep2 : 1 - δ' ≤ (1 - δ' / 8) * ((1 - δ' / 8) * (1 - δ' / 4)) := by
      have : 1 - δ' ≤ (1 - δ' / 8) * (1 - δ' / 2) := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hstep1 (by linarith))
    calc 1 - δ
        ≤ 1 - δ' := by linarith
      _ ≤ (1 - δ' / 8) * ((1 - δ' / 8) * (1 - δ' / 4)) := hstep2
      _ ≤ (∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits), (μ bits).toReal) *
            ((1 - δ' / 8) * (1 - δ' / 4)) :=
          mul_le_mul_of_nonneg_right hgood_weight (by nlinarith)
      _ = ∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits),
            (μ bits).toReal * ((1 - δ' / 8) * (1 - δ' / 4)) := Finset.sum_mul ..
      _ ≤ ∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits),
            (μ bits).toReal *
              (((K n : ℝ))⁻¹ *
                ∑ θ : Fin (K n),
                  ((2 : ℝ) ^ r_H n)⁻¹ *
                    ((enumList (r_H n)).map fun ρ_full =>
                      let r := encPair encBits encBits
                        (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                      if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                          (decIdx (x, r)).map fun i => y.getD i false) then
                            (1 : ℝ) else 0).sum) := by
          refine Finset.sum_le_sum fun bits hbits => ?_
          exact mul_le_mul_of_nonneg_left (hgood_bits bits (Finset.mem_filter.mp hbits).2)
            ENNReal.toReal_nonneg
      _ ≤ ∑ bits : Fin (M n) × Fin (T n) → Bool,
            (μ bits).toReal *
              (((K n : ℝ))⁻¹ *
                ∑ θ : Fin (K n),
                  ((2 : ℝ) ^ r_H n)⁻¹ *
                    ((enumList (r_H n)).map fun ρ_full =>
                      let r := encPair encBits encBits
                        (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                      if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                          (decIdx (x, r)).map fun i => y.getD i false) then
                            (1 : ℝ) else 0).sum) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun bits _ _ => ?_
          exact mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ => hinner_nonneg bits θ))
  · -- Soundness: `x ∈ A.no`.
    intro x hx y _
    let n := x.length
    let Slist := subsetsUpTo d (N n)
    let pTrue (i : Fin (M n)) : ℝ :=
      V.acceptProb O (indicatorBits (N n) (Slist[i.1]'i.2)) x
    let trueInst (θ : Fin (K n)) : MLPTPInstance :=
      trueRoundedMLPTP d (N n) (B n) (K n) (mNum n) (mDen n) θ.1 pTrue
    have htrue_no (θ : Fin (K n)) : trueInst θ ∉ MLPTP := by
      rw [mem_MLPTP_iff]
      rintro ⟨_, y₀, hy₀len, hge⟩
      have hy₀len' : y₀.length = N n := by
        dsimp only [trueInst] at hy₀len
        rwa [trueRoundedMLPTP_numVars] at hy₀len
      let yFn : Fin (N n) → Bool := fun i => y₀[i.1]'(by omega)
      have hy₀_eq : List.ofFn yFn = y₀ :=
        List.ext_getElem (by simp [hy₀len']) fun i _ _ => by simp [yFn]
      have herr := abs_evalReal_trueRoundedMLPTP_sub_le hVpq O (N n) (B n) (K n) (mNum n) (mDen n)
        (hK_pos n) (hB_pos n) (hmDen_pos n) x θ yFn
      rw [hy₀_eq] at herr
      have hhi := (abs_le.mp herr).2
      have hVacc := hno x hx y₀ (by simpa [N, n] using hy₀len')
      have hgR : (0 : ℝ) < g n := Nat.cast_pos.mpr (hg_pos n)
      have herr_lt : (M n : ℝ) * (2 : ℝ) ^ d / (B n : ℝ) < 1 / (8 * (g n : ℝ)) := by
        have hB_gt : 8 * (M n : ℝ) * (2 : ℝ) ^ d * (g n : ℝ) < (B n : ℝ) := by
          have h1 : 8 * M n * 2 ^ d * g n < B n := by
            dsimp only [B]
            have := Nat.mul_le_mul_left (8 * M n * 2 ^ d) (hg'_ge n)
            omega
          exact_mod_cast h1
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (hB_pos n)) (by positivity)]
        linarith
      have hthresh : ((trueInst θ).thresholdNum : ℝ) / ((trueInst θ).gridDenom : ℝ) =
          (mNum n : ℝ) / (mDen n : ℝ) := by
        dsimp only [trueInst]
        rw [trueRoundedMLPTP_thresholdNum, trueRoundedMLPTP_gridDenom]
        push_cast
        exact mul_div_mul_left _ _ (Nat.cast_pos.mpr (hB_pos n)).ne'
      rw [hthresh] at hge
      have h8 : 1 / (8 * (g n : ℝ)) ≤ 1 / (4 * (g n : ℝ)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        linarith
      linarith [hmid_lo n]
    rw [hW_eval x y]
    let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T n) =>
      bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg O _ x) (V.acceptProb_le_one O _ x)
    let ε₀ : ℝ := 1 / (4 * (K n : ℝ) * (B n : ℝ))
    let BadBits : Set (Fin (M n) × Fin (T n) → Bool) :=
      {bits | ∃ i : Fin (M n),
        ε₀ ≤ |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i|}
    let BadShift : Finset (Fin (K n)) :=
      Finset.univ.filter fun θ : Fin (K n) =>
        ∃ i : Fin (M n), ∃ z : ℤ,
          |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤ 1 / (4 * (K n : ℝ))
    obtain ⟨hbadB, hbadS⟩ := hbad_bounds x
    have hinner_le1 (bits : Fin (M n) × Fin (T n) → Bool) (θ : Fin (K n)) :
        ((2 : ℝ) ^ r_H n)⁻¹ *
          ((enumList (r_H n)).map fun ρ_full =>
            let r := encPair encBits encBits
              (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
            if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum ≤ 1 := by
      have hsum_le : ((enumList (r_H n)).map fun ρ_full =>
            let r := encPair encBits encBits
              (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
            if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum ≤
          (2 : ℝ) ^ r_H n := by
        have h1 : ∀ v ∈ ((enumList (r_H n)).map fun ρ_full =>
            let r := encPair encBits encBits
              (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
            if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0), v ≤ (1 : ℝ) := by
          intro v hv; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; dsimp only; split_ifs <;> norm_num
        have h2 := List.sum_le_length_nsmul _ (1 : ℝ) h1
        rw [List.length_map, length_enumList, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat] at h2
        exact h2
      calc ((2 : ℝ) ^ r_H n)⁻¹ * _ ≤ ((2 : ℝ) ^ r_H n)⁻¹ * (2 : ℝ) ^ r_H n :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have houter_le1 (bits : Fin (M n) × Fin (T n) → Bool) :
        ((K n : ℝ))⁻¹ *
          ∑ θ : Fin (K n),
            ((2 : ℝ) ^ r_H n)⁻¹ *
              ((enumList (r_H n)).map fun ρ_full =>
                let r := encPair encBits encBits
                  (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                    (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum ≤ 1 := by
      calc ((K n : ℝ))⁻¹ * ∑ θ : Fin (K n), _
          ≤ ((K n : ℝ))⁻¹ * ∑ _θ : Fin (K n), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun θ _ => hinner_le1 bits θ) (by positivity)
        _ = ((K n : ℝ))⁻¹ * (K n : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ (Nat.cast_pos.mpr (hK_pos n)).ne'
    have hgood_bits (bits : Fin (M n) × Fin (T n) → Bool) (hbits : bits ∉ BadBits) :
        ((K n : ℝ))⁻¹ *
          ∑ θ : Fin (K n),
            ((2 : ℝ) ^ r_H n)⁻¹ *
              ((enumList (r_H n)).map fun ρ_full =>
                let r := encPair encBits encBits
                  (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                    (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum ≤
          1 / 2 + 3 * δ' / 8 := by
      have hbits' : ∀ i : Fin (M n),
          |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| ≤
            1 / (4 * (K n : ℝ) * (B n : ℝ)) := fun i => by
        have hnot : ¬ ε₀ ≤
            |(∑ r : Fin (T n), if bits (i, r) then (1 : ℝ) else 0) / (T n : ℝ) - pTrue i| :=
          fun h => hbits ⟨i, h⟩
        linarith
      have hθ_good (θ : Fin (K n)) (hθnot : θ ∉ BadShift) :
          ((2 : ℝ) ^ r_H n)⁻¹ *
            ((enumList (r_H n)).map fun ρ_full =>
              let r := encPair encBits encBits
                (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
              if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                  (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum ≤
            1 / 2 + δ' / 4 := by
        let θ_bits := binaryWord (k n) θ.1
        have hθlen : θ_bits.length = k n := length_binaryWord θ.2
        have hθval : binaryValue θ_bits = θ.1 := binaryValue_binaryWord (k n) θ.1
        have hshift_good : ∀ i : Fin (M n), ∀ z : ℤ,
            1 / (4 * (K n : ℝ)) < |(B n : ℝ) * pTrue i + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| := by
          intro i z; by_contra hle
          exact hθnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, z, not_lt.mp hle⟩)
        have hinst_eq : postInst0 ((x, packSampleBits bits), θ_bits) = trueInst θ := by
          dsimp only [postInst0, trueInst]
          rw [hθval]
          exact buildRoundedMLPTP_eq_trueRoundedMLPTP (hK_pos n) (hB_pos n) (hT_pos n)
            pTrue (fun i => V.acceptProb_nonneg O _ x) θ hshift_good bits hbits'
        have hzlen : (packSampleBits bits).length = M n * T n := length_packSampleBits bits
        have hc_le : V_H.coins (trueInst θ) ≤ r_H n := by
          rw [← hinst_eq]; exact hrH_ge x (packSampleBits bits) θ_bits hzlen hθlen
        have hp_le : p_H.eval (encMLPTP (trueInst θ)).length ≤ P_block.eval n := by
          rw [← hinst_eq]; exact hPblock_ge x (packSampleBits bits) θ_bits hzlen hθlen
        let π_θ : List Bool := (y.drop (θ.1 * P_block.eval n)).take (P_block.eval n)
        have hmap_eq :
            ((enumList (r_H n)).map fun ρ_full =>
              let r := encPair encBits encBits (packSampleBits bits, θ_bits ++ ρ_full)
              if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                  (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0) =
            (enumList (r_H n)).map fun ρ_full =>
              if V_H.accepts (trueInst θ) π_θ (ρ_full.take (V_H.coins (trueInst θ))) then
                1 else 0 := by
          refine List.map_congr_left fun ρ_full _ => ?_
          let r := encPair encBits encBits (packSampleBits bits, θ_bits ++ ρ_full)
          have hinst_r : instOf (x, r) = trueInst θ := by
            dsimp only [instOf, r, decPair]
            rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              List.take_append_of_le_length hθlen.symm.le, List.take_of_length_le hθlen.le]
            exact hinst_eq
          have hρ_r : ρOf (x, r) = ρ_full.take (V_H.coins (trueInst θ)) := by
            dsimp only [ρOf, r, decPair]
            rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              List.drop_append, hθlen, Nat.sub_self, List.drop_zero,
              List.drop_eq_nil_of_le (by rw [hθlen]), List.nil_append,
              hcoinsCapped_eq x (packSampleBits bits) θ_bits hzlen hθlen ρ_full, hinst_eq]
          have hθ_r : θOf (x, r) = θ.1 := by
            dsimp only [θOf, r, decPair]
            rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              List.take_append_of_le_length hθlen.symm.le, List.take_of_length_le hθlen.le, hθval]
          have hans_r : (decIdx (x, r)).map (fun i => y.getD i false) =
              PCPVerifier.answers π_θ
                (V_H.queries (trueInst θ, ρ_full.take (V_H.coins (trueInst θ)))) := by
            dsimp only [decIdx, PCPVerifier.answers]
            rw [hinst_r, hρ_r, hθ_r, List.map_map]
            refine List.map_congr_left fun i hi => ?_
            have hi_lt_B : i < P_block.eval n := (hVH_qlt _ _ i hi).trans_le hp_le
            exact (getD_drop_take_block y θ.1 (P_block.eval n) i hi_lt_B).symm
          dsimp only [r]
          rw [hinst_r, hρ_r, hans_r]
          rfl
        rw [hmap_eq, avg_enumList_take hc_le
          (fun ρ => if V_H.accepts (trueInst θ) π_θ ρ then (1 : ℝ) else 0),
          avg_enumList_accepts]
        exact hVH_sound (trueInst θ) (htrue_no θ) π_θ
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun θ : Fin (K n) => θ ∈ BadShift)]
      have h1 : ∑ θ ∈ Finset.univ.filter (fun θ : Fin (K n) => θ ∈ BadShift),
            ((2 : ℝ) ^ r_H n)⁻¹ *
              ((enumList (r_H n)).map fun ρ_full =>
                let r := encPair encBits encBits
                  (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                    (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum ≤
          (BadShift.card : ℝ) := by
        calc _ ≤ ∑ _θ ∈ Finset.univ.filter (fun θ : Fin (K n) => θ ∈ BadShift), (1 : ℝ) :=
              Finset.sum_le_sum fun θ _ => hinner_le1 bits θ
          _ = (BadShift.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2; ext θ; simp
      have h2 : ∑ θ ∈ Finset.univ.filter (fun θ : Fin (K n) => θ ∉ BadShift),
            ((2 : ℝ) ^ r_H n)⁻¹ *
              ((enumList (r_H n)).map fun ρ_full =>
                let r := encPair encBits encBits
                  (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                    (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum ≤
          (K n : ℝ) * (1 / 2 + δ' / 4) := by
        calc _ ≤ ∑ _θ ∈ Finset.univ.filter (fun θ : Fin (K n) => θ ∉ BadShift), (1 / 2 + δ' / 4) :=
              Finset.sum_le_sum fun θ hθ => hθ_good θ (Finset.mem_filter.mp hθ).2
          _ = ((Finset.univ.filter (fun θ : Fin (K n) => θ ∉ BadShift)).card : ℝ) *
                (1 / 2 + δ' / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K n : ℝ) * (1 / 2 + δ' / 4) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : (Finset.univ.filter (fun θ : Fin (K n) => θ ∉ BadShift)).card ≤ K n :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
              exact_mod_cast this
      calc ((K n : ℝ))⁻¹ * (_ + _)
          ≤ ((K n : ℝ))⁻¹ * ((BadShift.card : ℝ) + (K n : ℝ) * (1 / 2 + δ' / 4)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
        _ = (BadShift.card : ℝ) / (K n : ℝ) + (1 / 2 + δ' / 4) := by
            have hK0 : (K n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK_pos n)).ne'
            field_simp
        _ ≤ δ' / 8 + (1 / 2 + δ' / 4) := by linarith
        _ = 1 / 2 + 3 * δ' / 8 := by ring
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun bits => bits ∈ BadBits)]
    have hbad_part : ∑ bits ∈ Finset.univ.filter (fun bits => bits ∈ BadBits),
          (μ bits).toReal *
            (((K n : ℝ))⁻¹ *
              ∑ θ : Fin (K n),
                ((2 : ℝ) ^ r_H n)⁻¹ *
                  ((enumList (r_H n)).map fun ρ_full =>
                    let r := encPair encBits encBits
                      (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                    if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                        (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum) ≤
        δ' / 8 := by
      calc _ ≤ ∑ bits ∈ Finset.univ.filter (fun bits => bits ∈ BadBits), (μ bits).toReal * 1 :=
            Finset.sum_le_sum fun bits _ =>
              mul_le_mul_of_nonneg_left (houter_le1 bits) ENNReal.toReal_nonneg
        _ = ∑ bits ∈ Finset.univ.filter (fun bits => bits ∈ BadBits), (μ bits).toReal := by simp
        _ ≤ δ' / 8 := hbadB
    have hgood_part : ∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits),
          (μ bits).toReal *
            (((K n : ℝ))⁻¹ *
              ∑ θ : Fin (K n),
                ((2 : ℝ) ^ r_H n)⁻¹ *
                  ((enumList (r_H n)).map fun ρ_full =>
                    let r := encPair encBits encBits
                      (packSampleBits bits, binaryWord (k n) θ.1 ++ ρ_full)
                    if V_H.verdict ((instOf (x, r), ρOf (x, r)),
                        (decIdx (x, r)).map fun i => y.getD i false) then (1 : ℝ) else 0).sum) ≤
        1 / 2 + 3 * δ' / 8 := by
      calc _ ≤ ∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits),
              (μ bits).toReal * (1 / 2 + 3 * δ' / 8) :=
            Finset.sum_le_sum fun bits hbits =>
              mul_le_mul_of_nonneg_left (hgood_bits bits (Finset.mem_filter.mp hbits).2)
                ENNReal.toReal_nonneg
        _ = (∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits), (μ bits).toReal) *
              (1 / 2 + 3 * δ' / 8) := (Finset.sum_mul ..).symm
        _ ≤ 1 * (1 / 2 + 3 * δ' / 8) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ∑ bits ∈ Finset.univ.filter (fun bits => bits ∉ BadBits), (μ bits).toReal
                ≤ ∑ bits : Fin (M n) × Fin (T n) → Bool, (μ bits).toReal :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => ENNReal.toReal_nonneg
              _ = 1 := hsum_μ x
        _ = 1 / 2 + 3 * δ' / 8 := one_mul _
    linarith

/-- **`prop:QCPCP_equiv`** (`main.tex:753`): for any constant `q : ℕ`, any completeness/soundness
functions `c, s` separated by `1 / poly(n)` around a polynomial-time rational midpoint, and any
constant `δ > 0`, `QCPCP_{Q, c, s}[q] ⊆ QCPCP_{1 - δ, 1 / 2 + δ}[3]`. -/
theorem prop_QCPCP_equiv (q : ℕ) {c s : ℕ → ℝ} {g mNum mDen : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary) (hg_pos : ∀ n, 0 < g n)
    (hmNum_pt : ComputableInPolyTime mNum encUnary encNat)
    (hmDen_pt : ComputableInPolyTime mDen encUnary encNat) (hmDen_pos : ∀ n, 0 < mDen n)
    (hmid_lo : ∀ n, s n + 1 / (4 * (g n : ℝ)) ≤ (mNum n : ℝ) / (mDen n : ℝ))
    (hmid_hi : ∀ n, (mNum n : ℝ) / (mDen n : ℝ) ≤ c n - 1 / (4 * (g n : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    QCPCP_Q (fun _ => q) c s ⊆ QCPCP (fun _ => 3) (fun _ => 1 - δ) (fun _ => 1 / 2 + δ) := by
  rintro A hA
  obtain ⟨_, ⟨p, rfl⟩, V, hVo, hVpq, hVout, hyes, hno⟩ := hA
  obtain ⟨P_total, W, hWof, _, hWyes, hWno⟩ :=
    prop_QCPCP_equiv_relativized hVpq hVout hyes hno hg_pt hg_pos hmNum_pt hmDen_pt hmDen_pos
      hmid_lo hmid_hi hδ
  obtain ⟨hSo, hVero⟩ := hWof hVo
  exact Set.mem_iUnion.mpr ⟨P_total, W, hSo, hVero, hWyes, hWno⟩

/-- **Constant-gap specialization of `prop:QCPCP_equiv`**: for any constant `q` and constant
`0 ≤ s < c`, `QCPCP_{Q, c, s}[q] ⊆ QCPCP_{1 - δ, 1 / 2 + δ}[3]` for every `δ > 0`. -/
theorem prop_QCPCP_equiv_const (q : ℕ) {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s < c)
    {δ : ℝ} (hδ : 0 < δ) :
    QCPCP_Q (fun _ => q) (fun _ => c) (fun _ => s) ⊆
      QCPCP (fun _ => 3) (fun _ => 1 - δ) (fun _ => 1 / 2 + δ) := by
  obtain ⟨m, hsm, hmc⟩ := exists_rat_btwn hsc
  have hgap : 0 < min (c - m) (m - s) := lt_min (sub_pos.mpr hmc) (sub_pos.mpr hsm)
  obtain ⟨g₀, hg₀⟩ := exists_nat_gt (1 / (4 * min (c - m) (m - s)))
  have hm_nonneg : 0 ≤ (m : ℝ) := hs0.trans hsm.le
  have hm_num_nonneg : 0 ≤ m.num := Rat.num_nonneg.mpr (by exact_mod_cast hm_nonneg)
  let mNum := m.num.toNat
  let mDen := m.den
  have hm_eq : (mNum : ℝ) / (mDen : ℝ) = (m : ℝ) := by
    rw [Rat.cast_def]
    have : (mNum : ℤ) = m.num := Int.toNat_of_nonneg hm_num_nonneg
    rw [← this, Int.cast_natCast]
  have h4g : 1 / (4 * ((g₀ + 1 : ℕ) : ℝ)) ≤ min (c - m) (m - s) := by
    have h1 : (1 : ℝ) / (4 * min (c - m) (m - s)) < ((g₀ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact prop_QCPCP_equiv q
    (g := fun _ => g₀ + 1) (.const _) (fun _ => Nat.succ_pos g₀)
    (mNum := fun _ => mNum) (.const _)
    (mDen := fun _ => mDen) (.const _) (fun _ => m.den_pos)
    (fun _ => by rw [hm_eq]; linarith [h4g.trans (min_le_right _ _)])
    (fun _ => by rw [hm_eq]; linarith [h4g.trans (min_le_left _ _)]) hδ

/-- **Relativized constant-query collapse (`rem:relativizing`)**: for every constant `q` and every
oracle `O`, `QCPCP_Q[q]^O ⊆ QCPCP[6]^O` (via two independent repetitions of the 3-query verifier
from `prop_QCPCP_equiv_relativized` at `δ = 1 / 20`). -/
theorem QCPCP_Q_O_subset_QCPCP_O_six (q : ℕ) (O : Set (List Bool)) :
    QCPCP_Q_O (fun _ => q) O ⊆ QCPCP_O (fun _ => 6) O := by
  rintro A hA
  obtain ⟨_, ⟨p, rfl⟩, V, hVpq, hVout, hyes, hno⟩ := hA
  obtain ⟨P_total, W, _, ⟨verFun, hver_pt, hvacc⟩, hWyes, hWno⟩ :=
    prop_QCPCP_equiv_relativized (c := fun _ => 2 / 3) (s := fun _ => 1 / 3)
      hVpq hVout hyes hno
      (g := fun _ => 2) (.const 2) (fun _ => by omega)
      (mNum := fun _ => 1) (.const 1)
      (mDen := fun _ => 2) (.const 2) (fun _ => by omega)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (δ := 1 / 20) (by norm_num)
  obtain ⟨W₂, _, hW2_sq⟩ := nonAdaptiveQCPCP_and2 W hver_pt hvacc
  refine Set.mem_iUnion.mpr ⟨P_total, W₂, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hylen, hacc⟩ := hWyes x hx
    refine ⟨y, hylen, ?_⟩
    rw [hW2_sq O y x]
    have h1 : (19 / 20 : ℝ) ≤ W.acceptProb O y x := by linarith
    nlinarith
  · intro x hx y hylen
    rw [hW2_sq O y x]
    have h0 : 0 ≤ W.acceptProb O y x := by
      rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
      exact tsum_nonneg fun r =>
        mul_nonneg ENNReal.toReal_nonneg (W.verifier.acceptProb_nonneg O [] _)
    have h1 : W.acceptProb O y x ≤ 11 / 20 := by linarith [hWno x hx y hylen]
    nlinarith

/-- Unrelativized constant-query collapse: `QCPCP_Q[q] ⊆ QCPCP[6]` for every constant `q`. -/
theorem QCPCP_Q_subset_QCPCP_six (q : ℕ) :
    QCPCP_Q (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3) ⊆
      QCPCP (fun _ => 6) (fun _ => 2 / 3) (fun _ => 1 / 3) := by
  rintro A hA
  obtain ⟨_, ⟨p, rfl⟩, V, hVo, hVpq, hVout, hyes, hno⟩ := hA
  obtain ⟨P_total, W, hWof, ⟨verFun, hver_pt, hvacc⟩, hWyes, hWno⟩ :=
    prop_QCPCP_equiv_relativized (c := fun _ => 2 / 3) (s := fun _ => 1 / 3)
      hVpq hVout hyes hno
      (g := fun _ => 2) (.const 2) (fun _ => by omega)
      (mNum := fun _ => 1) (.const 1)
      (mDen := fun _ => 2) (.const 2) (fun _ => by omega)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (δ := 1 / 20) (by norm_num)
  obtain ⟨W₂, hW2of, hW2_sq⟩ := nonAdaptiveQCPCP_and2 W hver_pt hvacc
  obtain ⟨hSo, hVero⟩ := hW2of (hWof hVo).1
  refine Set.mem_iUnion.mpr ⟨P_total, W₂, hSo, hVero, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hylen, hacc⟩ := hWyes x hx
    refine ⟨y, hylen, ?_⟩
    rw [hW2_sq ∅ y x]
    have h1 : (19 / 20 : ℝ) ≤ W.acceptProb ∅ y x := by linarith
    nlinarith
  · intro x hx y hylen
    rw [hW2_sq ∅ y x]
    have h0 : 0 ≤ W.acceptProb ∅ y x := by
      rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
      exact tsum_nonneg fun r =>
        mul_nonneg ENNReal.toReal_nonneg (W.verifier.acceptProb_nonneg ∅ [] _)
    have h1 : W.acceptProb ∅ y x ≤ 11 / 20 := by linarith [hWno x hx y hylen]
    nlinarith

/-- **Constant-query hierarchy collapse (relativized)**:
`QCPCP_Q[O(1)]^O = QCPCP[O(1)]^O` for every oracle `O`. -/
theorem QCPCP_Q_O_const_eq_QCPCP_O_const (O : Set (List Bool)) :
    (⋃ q : ℕ, QCPCP_Q_O (fun _ => q) O) = ⋃ q : ℕ, QCPCP_O (fun _ => q) O := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion_subset fun q => (QCPCP_Q_O_subset_QCPCP_O_six q O).trans ?_
    exact Set.subset_iUnion (fun q => QCPCP_O (fun _ => q) O) 6
  · refine Set.iUnion_subset fun q => (QCPCP_O_subset_QCPCP_Q_O (.const q) O).trans ?_
    exact Set.subset_iUnion (fun q => QCPCP_Q_O (fun _ => q) O) q

/-- **Constant-query hierarchy collapse (unrelativized)**:
`QCPCP_Q[O(1)] = QCPCP[O(1)]`. -/
theorem QCPCP_Q_const_eq_QCPCP_const :
    (⋃ q : ℕ, QCPCP_Q (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)) =
      ⋃ q : ℕ, QCPCP (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion_subset fun q => (QCPCP_Q_subset_QCPCP_six q).trans ?_
    exact Set.subset_iUnion (fun q => QCPCP (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)) 6
  · refine Set.iUnion_subset fun q =>
      (QCPCP_subset_QCPCP_Q (.const q) (fun _ => 2 / 3) (fun _ => 1 / 3)).trans ?_
    exact Set.subset_iUnion (fun q => QCPCP_Q (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)) q

/-- **`thm:1_ext`** (`main.tex:106`): for any constant `q : ℕ`, any completeness/soundness
functions `c, s` separated by `1 / poly(n)` around a polynomial-time rational midpoint, and any
constant `δ` with `0 < δ < 1 / 4`,
```
QCPCP_{Q, c, s}[q] ⊆ QCPCP_{1 - δ, 1 / 2 + δ}[3] ⊆ BQ · NP.
``` -/
theorem thm_1_ext (q : ℕ) {c s : ℕ → ℝ} {g mNum mDen : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary) (hg_pos : ∀ n, 0 < g n)
    (hmNum_pt : ComputableInPolyTime mNum encUnary encNat)
    (hmDen_pt : ComputableInPolyTime mDen encUnary encNat) (hmDen_pos : ∀ n, 0 < mDen n)
    (hmid_lo : ∀ n, s n + 1 / (4 * (g n : ℝ)) ≤ (mNum n : ℝ) / (mDen n : ℝ))
    (hmid_hi : ∀ n, (mNum n : ℝ) / (mDen n : ℝ) ≤ c n - 1 / (4 * (g n : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    QCPCP_Q (fun _ => q) c s ⊆ QCPCP (fun _ => 3) (fun _ => 1 - δ) (fun _ => 1 / 2 + δ) ∧
    QCPCP (fun _ => 3) (fun _ => 1 - δ) (fun _ => 1 / 2 + δ) ⊆
      BQOp (promiseClass (NP encBits)) := by
  refine ⟨prop_QCPCP_equiv q hg_pt hg_pos hmNum_pt hmDen_pt hmDen_pos hmid_lo hmid_hi hδ, ?_⟩
  exact (QCPCP_subset_QCPCP_Q (.const 3) (fun _ => 1 - δ) (fun _ => 1 / 2 + δ)).trans
    (cor_containment_BQNP_of_lt 3 (by linarith))

end Papers.arxiv_2411_00946
