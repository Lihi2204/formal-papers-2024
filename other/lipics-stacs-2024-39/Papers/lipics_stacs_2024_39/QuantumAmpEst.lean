module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.LowerBounds

import CslibFrontier.Computability.Communication.Protocol
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.DiffCoordSample
import Papers.lipics_stacs_2024_39.QuantumAmplify
import Papers.lipics_stacs_2024_39.QuantumSwap

/-!
# Quantum Upper Bound for Set-Inclusion via Amplitude Estimation (Lemma 21)

This module proves **Lemma 21** (`lemma21_setInc_quantum` and its bounded-error `1/3` corollary
`lemma21_setInc_one_third`): for every feasible parameter tuple `(n, a, b, c, g)` of
`SetInc_{a,b,c,g}^n`, there is an unentangled public-coin quantum protocol solving
`SetInc_{a,b,c,g}^n` with error at most `1 / (6 * log₂ (max 2 n))` and communication cost
`O((√(n₁ n₂) / g) · log n · log log n)`.

* **Core Case A** (`lemma21_caseA_one_sixth`): `n₁ = c`, `n₂ = a - c`, via uniform coordinate
  sampling and `qaeGapSampleProto_solves`.
* **Core Case B** (`lemma21_caseB_one_sixth`): `n₁ = c`, `n₂ = n - a - b + c`, via padded
  different-coordinate sampling (`diffCoordSampleProto`) and `qaeGapSampleProto_solves`.
* **Symmetry dispatch** (`lemma21_setInc_quantum`, `lemma21_setInc_one_third`): reduces all 12
  `(n₁, n₂)` configurations via unentanglement-preserving `comap`, `flipOutput`, and
  `publicCoinQuantum_swapPlayers`, then amplifies via `publicCoinQuantum_seq_amplify`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Cslib.Quantum Finset Real

/-! ### Core Case A (`n₁ = c`, `n₂ = a - c`) and Case B (`n₁ = c`, `n₂ = n - a - b + c`) -/

private noncomputable def qCaseASampleProto (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Protocol (BitString n) (BitString n) Bool :=
  let dIdx := Nat.clog 2 n
  Protocol.aliceSend dIdx (fun x ↦
    let z₀ : BitString n := fun _ ↦ false
    if hx : x ≠ z₀ then natToBits dIdx (permFirstDiffCoord x z₀ hx σ).val
    else fun _ ↦ false) fun bits ↦
      let k := bitsToNat bits
      if hk : k < n then Protocol.bob (fun y ↦ y ⟨k, hk⟩) (Protocol.output false)
        (Protocol.output true)
      else Protocol.output false

private theorem depth_qCaseASampleProto_le (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (qCaseASampleProto n σ).depth ≤ Nat.clog 2 n + 1 := by
  rw [qCaseASampleProto]
  refine (Protocol.depth_aliceSend_le (d := 1) fun _ ↦ ?_).trans (by omega)
  dsimp only
  split_ifs <;> simp [Protocol.depth_bob]

private theorem run_qCaseASampleProto {n a : ℕ} (_ha_pos : 0 < a) (σ : Equiv.Perm (Fin n))
    {x y : BitString n} (hx : weight x = a) :
    have hne : x ≠ (fun _ ↦ false) := by
      intro heq
      have hz : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
      rw [heq, hz] at hx; omega
    (qCaseASampleProto n σ).run x y = y (permFirstDiffCoord x (fun _ ↦ false) hne σ) := by
  intro hne
  have hi_lt : (permFirstDiffCoord x (fun _ ↦ false) hne σ).val < 2 ^ Nat.clog 2 n :=
    lt_of_lt_of_le (permFirstDiffCoord x (fun _ ↦ false) hne σ).isLt
      (Nat.le_pow_clog (by omega : 1 < 2) n)
  have hbits : bitsToNat
      (natToBits (Nat.clog 2 n) (permFirstDiffCoord x (fun _ ↦ false) hne σ).val) =
      (permFirstDiffCoord x (fun _ ↦ false) hne σ).val :=
    bitsToNat_natToBits _ _ hi_lt
  dsimp only [qCaseASampleProto]
  rw [Protocol.run_aliceSend]
  have hbits_eq :
      (if hx : x ≠ (fun _ : Fin n ↦ false) then
        natToBits (Nat.clog 2 n) (permFirstDiffCoord x (fun _ ↦ false) hx σ).val
      else fun _ ↦ false) =
        natToBits (Nat.clog 2 n) (permFirstDiffCoord x (fun _ ↦ false) hne σ).val := by
    simp [hne]
  have hk_lt : bitsToNat (natToBits (Nat.clog 2 n)
      (permFirstDiffCoord x (fun _ ↦ false) hne σ).val) < n := by
    rw [hbits]
    exact (permFirstDiffCoord x (fun _ ↦ false) hne σ).isLt
  rw [hbits_eq]
  simp only [hk_lt, ↓reduceDIte]
  have hidx : (⟨bitsToNat (natToBits (Nat.clog 2 n)
      (permFirstDiffCoord x (fun _ ↦ false) hne σ).val), hk_lt⟩ : Fin n) =
      permFirstDiffCoord x (fun _ ↦ false) hne σ := Fin.ext hbits
  cases hy : y (permFirstDiffCoord x (fun _ ↦ false) hne σ) <;>
    simp [Protocol.run_bob, hidx, hy]

private theorem two_pow_mK_le {q : ℝ} (hq : 1 ≤ q) :
    ((2 ^ max 1 (Nat.clog 2 (Nat.ceil (2049 * q))) : ℕ) : ℝ) ≤
      4100 * (Nat.ceil q : ℝ) := by
  let k : ℕ := Nat.ceil (2049 * q)
  have hk_ge2 : 1 < k := by
    have h : (1 : ℝ) < 2049 * q := by linarith only [hq]
    exact_mod_cast h.trans_le (Nat.le_ceil _)
  have hclog_pos : 1 ≤ Nat.clog 2 k := Nat.clog_pos one_lt_two hk_ge2
  have hlt : Nat.clog 2 k - 1 < Nat.clog 2 k := Nat.sub_lt hclog_pos zero_lt_one
  have hpow_lt : 2 ^ (Nat.clog 2 k - 1) < k := (Nat.lt_clog_iff_pow_lt one_lt_two).mp hlt
  have hpow_le : 2 ^ max 1 (Nat.clog 2 k) ≤ 2 * k := by
    rw [max_eq_right hclog_pos]
    have hsucc : Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 := by omega
    calc 2 ^ Nat.clog 2 k = 2 ^ ((Nat.clog 2 k - 1) + 1) := by nth_rw 1 [hsucc]
      _ = 2 * 2 ^ (Nat.clog 2 k - 1) := by rw [pow_succ']
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hpow_lt.le
  have hceil_lt : (k : ℝ) < 2049 * q + 1 := Nat.ceil_lt_add_one (by linarith only [hq])
  have hq_le : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil q
  have hceil_ge1 : (1 : ℝ) ≤ Nat.ceil q := hq.trans hq_le
  calc ((2 ^ max 1 (Nat.clog 2 k) : ℕ) : ℝ)
      ≤ 2 * (k : ℝ) := by exact_mod_cast hpow_le
    _ ≤ 2 * (2049 * q + 1) := by linarith only [hceil_lt]
    _ ≤ 4100 * (Nat.ceil q : ℝ) := by linarith only [hq_le, hceil_ge1]

private theorem clog_le_mul_of_le_pow_mul {K L M : ℕ} (hL : 1 ≤ L) (hK : M ≤ K * 2 ^ (2 * L))
    (cLog : ℕ) (hc : K ≤ 2 ^ cLog) :
    Nat.clog 2 (max 2 M) ≤ (cLog + 2) * L := by
  have h1 : max 2 M ≤ 2 ^ (cLog + 2 * L) := by
    rw [max_le_iff]
    refine ⟨?_, hK.trans ?_⟩
    · exact Nat.pow_le_pow_right two_pos (by omega : 1 ≤ cLog + 2 * L)
    · rw [pow_add]
      exact Nat.mul_le_mul_right _ hc
  have h2 : Nat.clog 2 (max 2 M) ≤ cLog + 2 * L := Nat.clog_le_of_le_pow h1
  nlinarith

private theorem lemma21_caseA_one_sixth {n a b : ℕ} {c g : ℝ}
    (hfeas : ESetIncFeasible n a b c g) (hn1 : n1Val n a b c = c)
    (hn2 : n2Val n a b c = (a : ℝ) - c) :
    ∃ μ : PublicCoinQuantum (BitString n) (BitString n),
      μ.IsUnentangled ∧
        (∀ P ∈ μ.support, P.cost ≤ 30000000 *
          Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * Nat.clog 2 (max 2 n)) ∧
        μ.Solves (1 / 6) (setInc n a b c g) := by
  classical
  obtain ⟨l, u, hlu, hl, hu, han, _hbn, hua, _hub, _hab⟩ := hfeas
  have hg_ge_half : (1 / 2 : ℝ) ≤ g := by
    have h1 : (1 : ℕ) ≤ u - l := Nat.sub_pos_of_lt hlu
    have h1r : (1 : ℝ) ≤ ((u - l : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hlu.le] at h1r
    linarith only [h1r, hl, hu]
  have hg_pos : 0 < g := by linarith only [hg_ge_half]
  have hc_ge : g ≤ c := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith only [this, hl]
  have ha_ge_u : (u : ℝ) ≤ a := by exact_mod_cast hua
  have ha_pos : 0 < a := by omega
  have ha_real_pos : (0 : ℝ) < a := by exact_mod_cast ha_pos
  have hn_pos : 0 < n := by omega
  set β : ℝ := c / (a : ℝ)
  set ε : ℝ := g / (a : ℝ)
  have hε_pos : 0 < ε := div_pos hg_pos ha_real_pos
  have hεβ : ε ≤ β := div_le_div_of_nonneg_right hc_ge ha_real_pos.le
  have hβ1 : β + ε ≤ 1 := by
    have : β + ε = (u : ℝ) / a := by dsimp [β, ε]; rw [← add_div, hu]
    rw [this, div_le_one ha_real_pos]
    exact ha_ge_u
  have hgap : ∀ x y : BitString n,
      let p : ℝ := (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (qCaseASampleProto n σ).run x y = true) : ℝ) / Fintype.card (Equiv.Perm (Fin n))
      (setInc n a b c g x y = some true → p ≤ β - ε) ∧
        (setInc n a b c g x y = some false → β + ε ≤ p) := by
    intro x y p
    have hprob_eq : ∀ (hx : weight x = a), p = (weight (bitAnd x y) : ℝ) / (a : ℝ) := by
      intro hx
      have hne : x ≠ (fun _ ↦ false) := by
        intro heq
        have hz : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
        rw [heq, hz] at hx; omega
      let S_diff := univ.filter fun i : Fin n ↦ x i ≠ (fun _ : Fin n ↦ false) i
      have hS_eq : S_diff = univ.filter fun i : Fin n ↦ x i = true := by
        ext i; simp [S_diff]
      have hS_card : #S_diff = a := by rw [hS_eq]; exact hx
      let G := univ.filter fun i : Fin n ↦ x i = true ∧ y i = true
      have hG_card : #G = weight (bitAnd x y) := by
        rw [show weight (bitAnd x y) = #(univ.filter fun i : Fin n ↦ bitAnd x y i = true) from rfl]
        refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
        simp [G, bitAnd_apply]
      have hfilt_perm : (univ.filter fun σ : Equiv.Perm (Fin n) ↦
            (qCaseASampleProto n σ).run x y = true) =
          G.biUnion fun i ↦ univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x (fun _ ↦ false) hne σ = i := by
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, G,
          run_qCaseASampleProto ha_pos σ hx]
        constructor
        · intro hy
          have hmem := permFirstDiffCoord_mem x (fun _ ↦ false) hne σ
          simp only [ne_eq, Bool.not_eq_false] at hmem
          exact ⟨permFirstDiffCoord x (fun _ ↦ false) hne σ, ⟨hmem, hy⟩, rfl⟩
        · rintro ⟨i, ⟨_, hy⟩, rfl⟩; exact hy
      have hcard_perm : #(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            (qCaseASampleProto n σ).run x y = true) =
          ∑ i ∈ G, #(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x (fun _ ↦ false) hne σ = i) := by
        rw [hfilt_perm]
        refine Finset.card_biUnion fun i₁ _ i₂ _ hne12 ↦ ?_
        rw [Function.onFun, Finset.disjoint_left]
        intro σ h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact hne12 (h1.symm.trans h2)
      have hperm_unif := card_filter_perm_firstDiffCoord_eq x (fun _ ↦ false) hne
      have hterm : ∀ i ∈ G,
          (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x (fun _ ↦ false) hne σ = i) : ℝ) /
              Fintype.card (Equiv.Perm (Fin n)) = 1 / (a : ℝ) := by
        intro i hi
        have hi_diff : i ∈ S_diff := by
          rw [hS_eq]; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
        have heq := hperm_unif i hi_diff
        rw [hS_card] at heq
        exact heq
      dsimp only [p]
      rw [hcard_perm, Nat.cast_sum, Finset.sum_div, Finset.sum_congr rfl hterm,
        Finset.sum_const, nsmul_eq_mul, hG_card, mul_one_div]
    constructor
    · intro htrue
      rw [setInc_apply] at htrue
      split_ifs at htrue with hxy hlo _
      · rw [hprob_eq hxy.1, show β - ε = (c - g) / (a : ℝ) by dsimp [β, ε]; ring]
        exact div_le_div_of_nonneg_right hlo ha_real_pos.le
      · cases htrue
    · intro hfalse
      rw [setInc_apply] at hfalse
      split_ifs at hfalse with hxy hlo hhi
      · cases hfalse
      · rw [hprob_eq hxy.1, show β + ε = (c + g) / (a : ℝ) by dsimp [β, ε]; ring]
        exact div_le_div_of_nonneg_right hhi ha_real_pos.le
  set qMeas := Real.sqrt (n1Val n a b c * n2Val n a b c) / g
  set mK : ℕ := max 1 (Nat.clog 2 (Nat.ceil (2049 * qMeas)))
  have hmK : 1 ≤ mK := le_max_left _ _
  have hn12 : n1Val n a b c ≤ n2Val n a b c := n1Val_le_n2Val n a b c
  have hq_ge1 : 1 ≤ qMeas := by
    have hn1_ge : g ≤ n1Val n a b c := by rw [hn1]; exact hc_ge
    have hn2_ge : g ≤ n2Val n a b c := hn1_ge.trans hn12
    have hsq : g ^ 2 ≤ n1Val n a b c * n2Val n a b c :=
      calc g ^ 2 = g * g := sq g
        _ ≤ n1Val n a b c * n2Val n a b c :=
          mul_le_mul hn1_ge hn2_ge hg_pos.le (hg_pos.le.trans hn1_ge)
    have hsqrt : g ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := by
      calc g = Real.sqrt (g ^ 2) := (Real.sqrt_sq hg_pos.le).symm
        _ ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := Real.sqrt_le_sqrt hsq
    dsimp [qMeas]
    rwa [le_div_iff₀ hg_pos, one_mul]
  have h2mK_ge : 2049 * qMeas ≤ ((2 ^ mK : ℕ) : ℝ) := by
    have h1 : Nat.ceil (2049 * qMeas) ≤ 2 ^ mK :=
      (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hgap_sqrt : 32 / ((2 ^ mK : ℕ) : ℝ) <
      (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) / 2 := by
    have hsum_pos : 0 < Real.sqrt (β + ε / 2) + Real.sqrt (β - ε / 2) := by
      have h1 : 0 < β + ε / 2 := by linarith only [hε_pos, hεβ]
      have h2 : 0 ≤ Real.sqrt (β - ε / 2) := Real.sqrt_nonneg _
      linarith only [Real.sqrt_pos.mpr h1, h2]
    have hdiff_mul : (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) *
        (Real.sqrt (β + ε / 2) + Real.sqrt (β - ε / 2)) = ε := by
      have hsq1 : Real.sqrt (β + ε / 2) ^ 2 = β + ε / 2 :=
        Real.sq_sqrt (by linarith only [hε_pos, hεβ])
      have hsq2 : Real.sqrt (β - ε / 2) ^ 2 = β - ε / 2 :=
        Real.sq_sqrt (by linarith only [hε_pos, hεβ])
      have hid : (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) *
          (Real.sqrt (β + ε / 2) + Real.sqrt (β - ε / 2)) =
          Real.sqrt (β + ε / 2) ^ 2 - Real.sqrt (β - ε / 2) ^ 2 := by ring
      linarith only [hid, hsq1, hsq2]
    have hdiff_eq : (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) / 2 =
        (ε / 2) / (Real.sqrt (β + ε / 2) + Real.sqrt (β - ε / 2)) := by
      rw [eq_div_iff hsum_pos.ne']; linarith only [hdiff_mul]
    have hsum_le : Real.sqrt (β + ε / 2) + Real.sqrt (β - ε / 2) ≤
        2 * Real.sqrt (2 * n1Val n a b c / a) := by
      have h1 : β + ε / 2 ≤ 2 * n1Val n a b c / a := by
        dsimp [β, ε]
        have hadd : c / (a : ℝ) + g / (a : ℝ) / 2 = (c + g / 2) / (a : ℝ) := by ring
        rw [hadd, hn1]
        exact div_le_div_of_nonneg_right (by linarith only [hc_ge, hg_pos]) ha_real_pos.le
      have h2 : β - ε / 2 ≤ 2 * n1Val n a b c / a := by linarith only [h1, hε_pos]
      linarith only [Real.sqrt_le_sqrt h1, Real.sqrt_le_sqrt h2]
    have hn1_pos : 0 < n1Val n a b c := lt_of_lt_of_le hg_pos (by rw [hn1]; exact hc_ge)
    have hn2_pos : 0 < n2Val n a b c := hn1_pos.trans_le hn12
    have hsqrt_prod_pos : 0 < Real.sqrt (n1Val n a b c * n2Val n a b c) :=
      Real.sqrt_pos.mpr (mul_pos hn1_pos hn2_pos)
    have ha_le : (a : ℝ) ≤ 2 * n2Val n a b c := by
      have : (a : ℝ) = n1Val n a b c + n2Val n a b c := by rw [hn1, hn2]; ring
      linarith only [this, hn12]
    have hsqrt_le : Real.sqrt (2 * n1Val n a b c * (a : ℝ)) ≤
        2 * Real.sqrt (n1Val n a b c * n2Val n a b c) := by
      calc Real.sqrt (2 * n1Val n a b c * (a : ℝ))
          ≤ Real.sqrt (2 ^ 2 * (n1Val n a b c * n2Val n a b c)) := by
            apply Real.sqrt_le_sqrt
            have hm := mul_le_mul_of_nonneg_left ha_le (by linarith only [hn1_pos] :
              0 ≤ 2 * n1Val n a b c)
            linarith only [hm]
        _ = 2 * Real.sqrt (n1Val n a b c * n2Val n a b c) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq_a : Real.sqrt (2 * n1Val n a b c / a) =
        Real.sqrt (2 * n1Val n a b c * (a : ℝ)) / (a : ℝ) := by
      rw [show (2 * n1Val n a b c / a) = (2 * n1Val n a b c * a) / a ^ 2 by
        field_simp [ha_real_pos.ne']]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq ha_real_pos.le]
    have hlow : g / (8 * Real.sqrt (n1Val n a b c * n2Val n a b c)) ≤
        (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) / 2 := by
      rw [hdiff_eq]
      calc g / (8 * Real.sqrt (n1Val n a b c * n2Val n a b c))
          = (g / a / 2) / (2 * (2 * Real.sqrt (n1Val n a b c * n2Val n a b c) / a)) := by
            field_simp [ha_real_pos.ne', hsqrt_prod_pos.ne']; ring
        _ ≤ (ε / 2) / (2 * Real.sqrt (2 * n1Val n a b c / a)) := by
            dsimp [ε]
            rw [hsq_a]
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hsqrt_le ha_real_pos.le) zero_le_two
        _ ≤ (ε / 2) / (Real.sqrt (β + ε / 2) + Real.sqrt (β - ε / 2)) :=
            div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
    have h32_lt : 32 / ((2 ^ mK : ℕ) : ℝ) <
        g / (8 * Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
      have h1 : 32 / ((2 ^ mK : ℕ) : ℝ) ≤ 32 / (2049 * qMeas) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2mK_ge
      have h2 : 32 / (2049 * qMeas) =
          (32 / 2049 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
        dsimp [qMeas]; field_simp [hg_pos.ne', hsqrt_prod_pos.ne']
      have hg_sq : 0 < g / Real.sqrt (n1Val n a b c * n2Val n a b c) := by positivity
      have h3 : (32 / 2049 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) <
          (1 / 8 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
        nlinarith only [hg_sq]
      have h4 : (1 / 8 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) =
          g / (8 * Real.sqrt (n1Val n a b c * n2Val n a b c)) := by ring
      linarith only [h1, h2, h3, h4]
    exact h32_lt.trans_le hlow
  obtain ⟨μ, hmu, hcost, hsol⟩ := qaeGapSampleProto_solves (qCaseASampleProto n)
    (fun σ ↦ depth_qCaseASampleProto_le n σ) (setInc n a b c g) hε_pos hεβ hβ1 hgap mK hmK
    hgap_sqrt
  refine ⟨μ, hmu, fun P hP ↦ (hcost P hP).trans ?_, hsol⟩
  set L := Nat.clog 2 (max 2 n)
  have hL : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
  set M := Nat.ceil (144 * β / ε ^ 2)
  have hM_le : M ≤ 577 * (max 2 n) ^ 2 := by
    have hc_le_a : c ≤ (a : ℝ) := by linarith only [hu, ha_ge_u, hg_pos]
    have ha_le_n : (a : ℝ) ≤ n := by exact_mod_cast han
    have hc_le_n : c ≤ (n : ℝ) := hc_le_a.trans ha_le_n
    have hc_nn : 0 ≤ c := hg_pos.le.trans hc_ge
    have hg_sq_ge : (1 / 2 : ℝ) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by norm_num) hg_ge_half 2
    have hval : 144 * β / ε ^ 2 ≤ 576 * ((max 2 n : ℕ) : ℝ) ^ 2 := by
      have heq : 144 * β / ε ^ 2 = 144 * c * (a : ℝ) / g ^ 2 := by
        dsimp [β, ε]; field_simp [ha_real_pos.ne', hg_pos.ne']
      have hnum : 144 * c * (a : ℝ) ≤ 144 * (n : ℝ) * (n : ℝ) := by
        have hca := mul_le_mul hc_le_n ha_le_n ha_real_pos.le (by exact_mod_cast hn_pos.le)
        linarith only [hca]
      have h1 : 144 * c * (a : ℝ) / g ^ 2 ≤ 144 * (n : ℝ) * (n : ℝ) / (1 / 2 : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by norm_num) hg_sq_ge
      have h2 : (n : ℝ) ≤ ((max 2 n : ℕ) : ℝ) := by exact_mod_cast (le_max_right 2 n)
      have h2sq : (n : ℝ) ^ 2 ≤ ((max 2 n : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by exact_mod_cast hn_pos.le) h2 2
      have hid : 144 * (n : ℝ) * (n : ℝ) / (1 / 2 : ℝ) ^ 2 = 576 * (n : ℝ) ^ 2 := by ring
      linarith only [heq, h1, hid, h2sq]
    have hβ_nn : 0 ≤ 144 * β / ε ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (div_nonneg hc_nn ha_real_pos.le)) (sq_nonneg _)
    have hceil : (M : ℝ) < 144 * β / ε ^ 2 + 1 := Nat.ceil_lt_add_one hβ_nn
    have hge1 : (1 : ℝ) ≤ ((max 2 n : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ ((max 2 n : ℕ) : ℝ) := by exact_mod_cast (le_max_left 2 n)
      have hsq : (2 : ℝ) ^ 2 ≤ ((max 2 n : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
      linarith only [hsq]
    have hbound : (M : ℝ) ≤ ((577 * (max 2 n) ^ 2 : ℕ) : ℝ) := by
      calc (M : ℝ) ≤ 144 * β / ε ^ 2 + 1 := hceil.le
        _ ≤ 576 * ((max 2 n : ℕ) : ℝ) ^ 2 + 1 := by linarith only [hval]
        _ ≤ 576 * ((max 2 n : ℕ) : ℝ) ^ 2 + ((max 2 n : ℕ) : ℝ) ^ 2 := by linarith only [hge1]
        _ = ((577 * (max 2 n) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hbound
  have hmM_le : Nat.clog 2 (max 2 M) ≤ 12 * L := by
    have hmax_pow : max 2 n ≤ 2 ^ L := Nat.le_pow_clog one_lt_two _
    have hsq_pow : (max 2 n) ^ 2 ≤ 2 ^ (2 * L) := by
      calc (max 2 n) ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hmax_pow 2
        _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
    exact clog_le_mul_of_le_pow_mul hL (hM_le.trans (Nat.mul_le_mul_left 577 hsq_pow)) 10
      (by norm_num)
  have hD_le : Nat.clog 2 n + 1 ≤ 2 * L := by
    have h1 : Nat.clog 2 n ≤ L := Nat.clog_mono_right 2 (le_max_right 2 n)
    omega
  have h2mK_nat : 2 ^ mK ≤ 4100 * Nat.ceil qMeas := by
    exact_mod_cast two_pow_mK_le hq_ge1
  have hmK_le : mK ≤ 2 ^ mK := Nat.le_of_lt Nat.lt_two_pow_self
  calc 2 ^ mK * (4 * Nat.clog 2 (max 2 M) + 6 * (Nat.clog 2 n + 1) + 7) + 1 + 2 * mK
      ≤ 2 ^ mK * (4 * (12 * L) + 6 * (2 * L) + 7) + 3 * 2 ^ mK := by
        have : 1 + 2 * mK ≤ 3 * 2 ^ mK := by omega
        rw [add_assoc (2 ^ mK * _)]
        gcongr
    _ = 2 ^ mK * (60 * L + 10) := by ring
    _ ≤ (4100 * Nat.ceil qMeas) * (70 * L) := by gcongr; omega
    _ = 287000 * Nat.ceil qMeas * L := by ring
    _ ≤ 30000000 * Nat.ceil qMeas * L := by gcongr; omega

private def padZeroBS (n P : ℕ) (x : BitString n) : BitString (n + P) :=
  fun i ↦ if h : i.val < n then x ⟨i.val, h⟩ else false

private theorem weight_padZeroBS (n P : ℕ) (x : BitString n) :
    weight (padZeroBS n P x) = weight x := by
  classical
  change #(univ.filter fun i : Fin (n + P) ↦ padZeroBS n P x i = true) =
    #(univ.filter fun i : Fin n ↦ x i = true)
  refine card_bij (fun i hi ↦ ⟨i.val, by
    have h := (mem_filter.mp hi).2; by_contra hnot; simp [padZeroBS, hnot] at h⟩) ?_ ?_ ?_
  · intro i hi
    have h := (mem_filter.mp hi).2
    have hlt : i.val < n := by by_contra hnot; simp [padZeroBS, hnot] at h
    simp only [mem_filter, mem_univ, true_and]
    simpa [padZeroBS, hlt] using h
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simp [padZeroBS, j.isLt, hj]

private theorem bitAnd_padZeroBS (n P : ℕ) (x y : BitString n) :
    bitAnd (padZeroBS n P x) (padZeroBS n P y) = padZeroBS n P (bitAnd x y) := by
  ext i; by_cases hi : i.val < n <;> simp [padZeroBS, bitAnd_apply, hi]

private theorem weight_bitNotBS {n : ℕ} (x : BitString n) : weight (bitNot x) = n - weight x := by
  classical
  have h : (univ.filter fun i : Fin n ↦ bitNot x i = true) =
      (univ.filter fun i : Fin n ↦ x i = true)ᶜ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_compl, bitNot_apply, Bool.not_eq_true']
    cases x i <;> simp
  change (univ.filter fun i : Fin n ↦ bitNot x i = true).card =
    n - (univ.filter fun i : Fin n ↦ x i = true).card
  rw [h, card_compl, Fintype.card_fin]

private theorem weight_bitAnd_bitNotBS {n : ℕ} (x y : BitString n) :
    weight (bitAnd x (bitNot y)) = weight x - weight (bitAnd x y) := by
  classical
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ bitAnd x y i = true)
      (univ.filter fun i : Fin n ↦ bitAnd x (bitNot y) i = true) := by
    rw [disjoint_filter]; intro i _ h1 h2
    simp only [bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    exact Bool.false_ne_true (h2.2.symm.trans h1.2)
  have hunion : (univ.filter fun i : Fin n ↦ bitAnd x y i = true) ∪
      (univ.filter fun i : Fin n ↦ bitAnd x (bitNot y) i = true) =
      univ.filter fun i : Fin n ↦ x i = true := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, bitAnd_apply, bitNot_apply,
      Bool.and_eq_true, Bool.not_eq_true']
    cases x i <;> cases y i <;> simp
  have hu := card_union_of_disjoint hdisj
  rw [hunion] at hu
  change weight x = weight (bitAnd x y) + weight (bitAnd x (bitNot y)) at hu
  omega

private noncomputable def qCaseBSampleProto (n P : ℕ) (r : DiffSampleCoin (n + P)) :
    Protocol (BitString n) (BitString n) Bool :=
  ((diffCoordSampleProto (n + P) r).bind fun res ↦
    match res with
    | some i => Protocol.bob (fun y' ↦ y' i) (Protocol.output false) (Protocol.output true)
    | none => Protocol.output false).comap
    (fun x ↦ bitNot (padZeroBS n P x)) (padZeroBS n P)

private theorem depth_qCaseBSampleProto_le (n P : ℕ) (r : DiffSampleCoin (n + P)) :
    (qCaseBSampleProto n P r).depth ≤ (5 * diffSampleDepth (n + P) + 20) * 32 + 1 := by
  rw [qCaseBSampleProto, Protocol.depth_comap]
  refine (Protocol.depth_bind_le (d := 1) fun res ↦ by
    cases res <;> simp [Protocol.depth_bob]).trans
    (Nat.add_le_add_right (depth_diffCoordSampleProto_le (n + P) r) 1)

private theorem run_qCaseBSampleProto (n P : ℕ) (r : DiffSampleCoin (n + P)) (x y : BitString n) :
    (qCaseBSampleProto n P r).run x y =
      match (diffCoordSampleProto (n + P) r).run (bitNot (padZeroBS n P x)) (padZeroBS n P y) with
      | some i => padZeroBS n P y i
      | none => false := by
  rw [qCaseBSampleProto, Protocol.run_comap, Protocol.run_bind]
  cases (diffCoordSampleProto (n + P) r).run (bitNot (padZeroBS n P x)) (padZeroBS n P y) with
  | none => rfl
  | some i => cases hy : padZeroBS n P y i <;> simp [Protocol.run_bob, hy]

private theorem qDiv_add_two_mul_mono {D z₁ z₂ : ℝ} (hD : 0 < D) (hz1 : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    z₁ / (D + 2 * z₁) ≤ z₂ / (D + 2 * z₂) := by
  have hd1 : 0 < D + 2 * z₁ := by linarith only [hD, hz1]
  have hd2 : 0 < D + 2 * z₂ := by linarith only [hD, hz1, hle]
  rw [div_le_div_iff₀ hd1 hd2]
  have hm := mul_le_mul_of_nonneg_left hle hD.le
  linarith only [hm]

private theorem lemma21_caseB_one_sixth {n a b : ℕ} {c g : ℝ}
    (hfeas : ESetIncFeasible n a b c g) (hn1 : n1Val n a b c = c)
    (hn2 : n2Val n a b c = (n : ℝ) - a - b + c) :
    ∃ μ : PublicCoinQuantum (BitString n) (BitString n),
      μ.IsUnentangled ∧
        (∀ P ∈ μ.support, P.cost ≤ 30000000 *
          Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * Nat.clog 2 (max 2 n)) ∧
        μ.Solves (1 / 6) (setInc n a b c g) := by
  classical
  obtain ⟨l, u, hlu, hl, hu, han, hbn, hua, hub, hab⟩ := hfeas
  have hg_ge_half : (1 / 2 : ℝ) ≤ g := by
    have h1 : (1 : ℕ) ≤ u - l := Nat.sub_pos_of_lt hlu
    have h1r : (1 : ℝ) ≤ ((u - l : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hlu.le] at h1r
    linarith only [h1r, hl, hu]
  have hg_pos : 0 < g := by linarith only [hg_ge_half]
  have hc_ge : g ≤ c := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith only [this, hl]
  have hn12 : n1Val n a b c ≤ n2Val n a b c := n1Val_le_n2Val n a b c
  have hn2_ge_c : c ≤ n2Val n a b c := by linarith only [hn1, hn12]
  have hn2_ge_g : g ≤ n2Val n a b c := hc_ge.trans hn2_ge_c
  have hn2_ge_half : (1 / 2 : ℝ) ≤ n2Val n a b c := hg_ge_half.trans hn2_ge_g
  have hc_le_a : c ≤ (a : ℝ) := by
    have : (u : ℝ) ≤ a := by exact_mod_cast hua
    linarith only [this, hu, hg_pos]
  have ha_pos : 0 < a := by omega
  have hn_pos : 0 < n := by omega
  have hn2_le_n : n2Val n a b c ≤ (n : ℝ) := by
    rw [hn2]
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith only [hc_le_a, hb0]
  set P : ℕ := Nat.ceil (2 * n2Val n a b c)
  set n' : ℕ := n + P
  have hP_ge : 2 * n2Val n a b c ≤ (P : ℝ) := Nat.le_ceil _
  have hP_lt : (P : ℝ) < 2 * n2Val n a b c + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hg_pos, hn2_ge_g])
  have hP_le_4n2 : (P : ℝ) ≤ 4 * n2Val n a b c := by linarith only [hP_lt, hn2_ge_half]
  have hn'_le_4n : n' ≤ 4 * n := by
    have hP_le_3n : (P : ℝ) ≤ 3 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      linarith only [hP_lt, hn2_le_n, this]
    have hP_nat : P ≤ 3 * n := by exact_mod_cast hP_le_3n
    change n + P ≤ 4 * n
    omega
  set D : ℝ := (n' : ℝ) - a - b
  set m' : ℝ := D + 2 * c
  have hD_eq : D = n2Val n a b c - c + P := by
    dsimp [D, n']; rw [Nat.cast_add, hn2]; ring
  have hm'_eq : m' = P + n1Val n a b c + n2Val n a b c := by
    dsimp [m']; rw [hD_eq, hn1]; ring
  have hD_ge_P : (P : ℝ) ≤ D := by linarith only [hD_eq, hn2_ge_c]
  have hD_ge_2n2 : 2 * n2Val n a b c ≤ D := hP_ge.trans hD_ge_P
  have hD_pos : 0 < D := by linarith only [hD_ge_2n2, hg_pos, hn2_ge_g]
  have hm'_le_6n2 : m' ≤ 6 * n2Val n a b c := by
    rw [hm'_eq, hn1]; linarith only [hP_le_4n2, hn2_ge_c]
  have hm'_ge_D : D ≤ m' := by linarith only [hc_ge, hg_pos]
  have hm'_half : m' / 2 ≤ m' - 2 * g := by
    have : 2 * (m' - 2 * g) - m' = (n2Val n a b c - c) + ((P : ℝ) - 2 * n2Val n a b c) +
        2 * (n2Val n a b c - g) + 2 * (c - g) := by
      rw [hm'_eq, hn1]; ring
    linarith only [this, hn2_ge_c, hP_ge, hn2_ge_g, hc_ge]
  have hm'_sub_pos : 0 < m' - 2 * g := by linarith only [hD_pos, hm'_ge_D, hm'_half]
  have hm'_add_pos : 0 < m' + 2 * g := by linarith only [hD_pos, hm'_ge_D, hg_pos]
  set p₀ : ℝ := (c - g) / (m' - 2 * g)
  set p₁ : ℝ := (c + g) / (m' + 2 * g)
  set β : ℝ := (p₀ + p₁) / 2
  set ε : ℝ := (p₁ - p₀) / 2
  set ε_3q : ℝ := 3 * ε / 4
  have hp₀_nonneg : 0 ≤ p₀ := div_nonneg (by linarith only [hc_ge]) hm'_sub_pos.le
  have hp₁_lt_one : p₁ < 1 := by
    rw [div_lt_one hm'_add_pos]
    linarith only [hm'_eq, hP_ge, hn2_ge_c, hn1, hg_pos, hc_ge]
  have hm'_sq_diff_pos : 0 < m' ^ 2 - 4 * g ^ 2 := by
    have hdiff_eq : (m' + 2 * g) * (m' - 2 * g) = m' ^ 2 - 4 * g ^ 2 := by ring
    rw [← hdiff_eq]; exact mul_pos hm'_add_pos hm'_sub_pos
  have hε_eq : ε = g * D / (m' ^ 2 - 4 * g ^ 2) := by
    dsimp [ε, p₀, p₁]
    rw [div_sub_div _ _ hm'_add_pos.ne' hm'_sub_pos.ne']
    have hnum_eq : (c + g) * (m' - 2 * g) - (m' + 2 * g) * (c - g) = 2 * g * D := by
      have hm'_sub : m' - 2 * c = D := by dsimp [m']; ring
      linarith only [hm'_sub,
        show (c + g) * (m' - 2 * g) - (m' + 2 * g) * (c - g) = 2 * g * (m' - 2 * c) by ring]
    have hden_eq : (m' + 2 * g) * (m' - 2 * g) = m' ^ 2 - 4 * g ^ 2 := by ring
    rw [hnum_eq, hden_eq, div_div, mul_comm (m' ^ 2 - 4 * g ^ 2) 2, ← div_div]
    have : 2 * g * D / 2 = g * D := by ring
    rw [this]
  have hε_pos : 0 < ε := by rw [hε_eq]; exact div_pos (mul_pos hg_pos hD_pos) hm'_sq_diff_pos
  have hε3q_pos : 0 < ε_3q := by dsimp [ε_3q]; positivity
  have hε3q_le_β : ε_3q ≤ β := by
    have hle : ε ≤ β := by dsimp [ε, β]; linarith only [hp₀_nonneg]
    dsimp [ε_3q]; linarith only [hle, hε_pos]
  have hβ_add_ε3q : β + ε_3q ≤ 1 := by
    have hsum : β + ε = p₁ := by dsimp [β, ε]; ring
    dsimp [ε_3q]; linarith only [hsum, hp₁_lt_one, hε_pos]
  have hε_ge_inv_n : 1 / (36 * (n : ℝ)) ≤ ε := by
    have h1 : g * D / m' ^ 2 ≤ ε := by
      rw [hε_eq]
      refine div_le_div_of_nonneg_left (mul_pos hg_pos hD_pos).le hm'_sq_diff_pos ?_
      have hg2 : 0 ≤ 4 * g ^ 2 := by positivity
      linarith only [hg2]
    have hnum : n2Val n a b c ≤ g * D := by
      have : (1 / 2 : ℝ) * (2 * n2Val n a b c) ≤ g * D :=
        mul_le_mul hg_ge_half hD_ge_2n2 (by positivity) hg_pos.le
      linarith only [this]
    have hm'_nn : 0 ≤ m' := by linarith only [hD_pos, hm'_ge_D]
    have hden : m' ^ 2 ≤ 36 * (n2Val n a b c) ^ 2 := by
      have hsq : m' ^ 2 ≤ (6 * n2Val n a b c) ^ 2 := pow_le_pow_left₀ hm'_nn hm'_le_6n2 2
      linarith only [hsq]
    have hm'_pos : 0 < m' := by linarith only [hD_pos, hm'_ge_D]
    have hn2_pos : 0 < n2Val n a b c := by linarith only [hg_pos, hn2_ge_g]
    have h2 : 1 / (36 * n2Val n a b c) ≤ g * D / m' ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * m' ^ 2 = m' ^ 2 := one_mul _
        _ ≤ 36 * (n2Val n a b c) ^ 2 := hden
        _ = (36 * n2Val n a b c) * n2Val n a b c := by ring
        _ ≤ (36 * n2Val n a b c) * (g * D) := mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = (g * D) * (36 * n2Val n a b c) := mul_comm _ _
    have h3 : 1 / (36 * (n : ℝ)) ≤ 1 / (36 * n2Val n a b c) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hn2_le_n])
    exact h3.trans (h2.trans h1)
  have hfact23_err_le : (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) ≤ ε / 4 := by
    have hn_le_n' : n ≤ n' := Nat.le_add_right n P
    have hn'_le_pow : n' ≤ 2 ^ diffSampleDepth n' :=
      (Nat.le_pow_clog (by omega : 1 < 2) n').trans
        (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))
    have hn_le_pow : (n : ℝ) ≤ (2 ^ diffSampleDepth n' : ℝ) := by
      exact_mod_cast hn_le_n'.trans hn'_le_pow
    have hpow_le : (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) ≤
        (1 / 2 : ℝ) ^ (diffSampleDepth n' + 10) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_eq : (1 / 2 : ℝ) ^ (diffSampleDepth n' + 10) =
        1 / (1024 * (2 ^ diffSampleDepth n' : ℝ)) := by
      rw [pow_add, one_div_pow]; norm_num [mul_comm]
    have hinv_le : 1 / (1024 * (2 ^ diffSampleDepth n' : ℝ)) ≤ 1 / (144 * (n : ℝ)) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
      nlinarith only [hn_le_pow, hn_pos_r]
    have h144 : 1 / (144 * (n : ℝ)) ≤ ε / 4 := by
      have : 1 / (144 * (n : ℝ)) = (1 / (36 * (n : ℝ))) / 4 := by ring
      linarith only [this, hε_ge_inv_n]
    exact (hpow_le.trans_eq hpow_eq).trans (hinv_le.trans h144)
  have hgap : ∀ x y : BitString n,
      let p : ℝ := (#(univ.filter fun r : DiffSampleCoin n' ↦
        (qCaseBSampleProto n P r).run x y = true) : ℝ) / Fintype.card (DiffSampleCoin n')
      (setInc n a b c g x y = some true → p ≤ β - ε_3q) ∧
        (setInc n a b c g x y = some false → β + ε_3q ≤ p) := by
    intro x y p
    let x' : BitString n' := bitNot (padZeroBS n P x)
    let y' : BitString n' := padZeroBS n P y
    let S_diff := univ.filter fun i : Fin n' ↦ x' i ≠ y' i
    let pIdeal : ℝ := (#(S_diff.filter fun i ↦ y' i = true) : ℝ) / (#S_diff : ℝ)
    have hclose : ∀ (hx : weight x = a) (hy : weight y = b),
        |p - pIdeal| ≤ (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) ∧
          pIdeal = (weight (bitAnd x y) : ℝ) / (D + 2 * (weight (bitAnd x y) : ℝ)) := by
      intro hx hy
      have hwx' : weight x' = n' - a := by
        dsimp [x']; rw [weight_bitNotBS, weight_padZeroBS, hx]
      have hwy' : weight y' = b := by dsimp [y']; rw [weight_padZeroBS, hy]
      have hne' : x' ≠ y' := by
        intro heq
        have hw_eq := congrArg weight heq
        rw [hwx', hwy'] at hw_eq
        have hD_ge1 : (1 : ℝ) ≤ D :=
          (by linarith only [hn2_ge_half] : (1 : ℝ) ≤ 2 * n2Val n a b c).trans hD_ge_2n2
        have hsub : (n' : ℝ) - a = b := by
          have ha_n' : a ≤ n' := han.trans (Nat.le_add_right n P)
          rw [← Nat.cast_sub ha_n']; exact_mod_cast hw_eq
        linarith only [hD_ge1, hsub]
      have hfilt_eq : (univ.filter fun r : DiffSampleCoin n' ↦
            (qCaseBSampleProto n P r).run x y = true) =
          (univ.filter fun r : DiffSampleCoin n' ↦
            (match (diffCoordSampleProto n' r).run x' y' with
              | some i => y' i | none => false) = true) := by
        ext r; simp only [mem_filter, mem_univ, true_and, run_qCaseBSampleProto]
        dsimp only [n', x', y']
        cases (diffCoordSampleProto (n + P) r).run (bitNot (padZeroBS n P x)) (padZeroBS n P y) <;>
          rfl
      have hfact := fact23_diff_coord_sample hne' y'
      change |(#(univ.filter fun r : DiffSampleCoin n' ↦
            (match (diffCoordSampleProto n' r).run x' y' with
              | some i => y' i | none => false) = true) : ℝ) /
          Fintype.card (DiffSampleCoin n') - pIdeal| ≤
        (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) at hfact
      rw [← hfilt_eq] at hfact
      have hw_and : weight (bitAnd (padZeroBS n P x) y') = weight (bitAnd x y) := by
        dsimp [y']; rw [bitAnd_padZeroBS, weight_padZeroBS]
      have hG_eq : #(S_diff.filter fun i ↦ y' i = true) = weight (bitAnd x y) := by
        rw [← hw_and]
        change #(S_diff.filter fun i ↦ y' i = true) =
          #(univ.filter fun i : Fin n' ↦ bitAnd (padZeroBS n P x) y' i = true)
        congr 1; ext i
        simp only [S_diff, mem_filter, mem_univ, true_and, x', bitNot_apply, bitAnd_apply,
          Bool.and_eq_true]
        cases hpx : padZeroBS n P x i <;> cases hy' : y' i <;> simp [hpx, hy']
      have hS_disj : Disjoint (univ.filter fun i : Fin n' ↦ bitAnd (padZeroBS n P x) y' i = true)
          (univ.filter fun i : Fin n' ↦ bitAnd x' (bitNot y') i = true) := by
        rw [disjoint_filter]; intro i _ h1 h2
        simp only [x', bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        exact Bool.false_ne_true (h2.2.symm.trans h1.2)
      have hS_union : S_diff =
          (univ.filter fun i : Fin n' ↦ bitAnd (padZeroBS n P x) y' i = true) ∪
          (univ.filter fun i : Fin n' ↦ bitAnd x' (bitNot y') i = true) := by
        ext i
        simp only [S_diff, mem_filter, mem_univ, true_and, mem_union, x', bitAnd_apply,
          bitNot_apply, Bool.and_eq_true, Bool.not_eq_true']
        cases hpx : padZeroBS n P x i <;> cases hy' : y' i <;> simp [hpx, hy']
      have hcomp_and : weight (bitAnd x' (bitNot y')) =
          (n' - a) - (b - weight (bitAnd x y)) := by
        rw [weight_bitAnd_bitNotBS, hwx']
        have hsum_xy : weight (bitAnd x' y') + weight (bitAnd (padZeroBS n P x) y') = b := by
          have hdisj' : Disjoint (univ.filter fun i : Fin n' ↦ bitAnd x' y' i = true)
              (univ.filter fun i : Fin n' ↦ bitAnd (padZeroBS n P x) y' i = true) := by
            rw [disjoint_filter]; intro i _ h1 h2
            simp only [x', bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true']
              at h1 h2
            exact Bool.false_ne_true (h1.1.symm.trans h2.1)
          have hunion' : (univ.filter fun i : Fin n' ↦ bitAnd x' y' i = true) ∪
              (univ.filter fun i : Fin n' ↦ bitAnd (padZeroBS n P x) y' i = true) =
              univ.filter fun i : Fin n' ↦ y' i = true := by
            ext i; simp only [mem_union, mem_filter, mem_univ, true_and, x', bitAnd_apply,
              bitNot_apply, Bool.and_eq_true, Bool.not_eq_true']
            cases padZeroBS n P x i <;> cases y' i <;> simp
          have hu' := card_union_of_disjoint hdisj'
          rw [hunion'] at hu'
          change weight y' = weight (bitAnd x' y') + weight (bitAnd (padZeroBS n P x) y') at hu'
          omega
        rw [hw_and] at hsum_xy
        omega
      have hS_card : (#S_diff : ℝ) = D + 2 * (weight (bitAnd x y) : ℝ) := by
        have hnat : #S_diff = weight (bitAnd x y) + ((n' - a) - (b - weight (bitAnd x y))) := by
          rw [hS_union, card_union_of_disjoint hS_disj]
          change weight (bitAnd (padZeroBS n P x) y') + weight (bitAnd x' (bitNot y')) = _
          rw [hw_and, hcomp_and]
        have hle_b : weight (bitAnd x y) ≤ b := by
          rw [← hy]; refine card_le_card fun i hi ↦ ?_
          simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
          exact hi.2
        have hsub_le : b - weight (bitAnd x y) ≤ n' - a := by
          have hDeq : (n' : ℝ) - a - b = D := rfl
          have : a + b ≤ n' + weight (bitAnd x y) := by
            have hd_ge : (0 : ℝ) ≤ D := hD_pos.le
            have : (a : ℝ) + b ≤ n' := by linarith only [hDeq, hd_ge]
            have : a + b ≤ n' := by exact_mod_cast this
            omega
          omega
        have ha_le_n' : a ≤ n' := han.trans (Nat.le_add_right n P)
        have hnat_r : (#S_diff : ℝ) =
            (weight (bitAnd x y) : ℝ) +
              (((n' : ℝ) - a) - ((b : ℝ) - (weight (bitAnd x y) : ℝ))) := by
          rw [hnat, Nat.cast_add, Nat.cast_sub hsub_le, Nat.cast_sub ha_le_n', Nat.cast_sub hle_b]
        dsimp [D]; linarith only [hnat_r]
      refine ⟨hfact, ?_⟩
      dsimp only [pIdeal]
      rw [hG_eq, hS_card]
    constructor
    · intro htrue
      rw [setInc_apply] at htrue
      split_ifs at htrue with hxy hlo _
      · obtain ⟨hc, hid⟩ := hclose hxy.1 hxy.2
        have hp_err : |p - pIdeal| ≤ ε / 4 := hc.trans hfact23_err_le
        have hid_le : pIdeal ≤ p₀ := by
          rw [hid]
          have h1 := qDiv_add_two_mul_mono hD_pos (Nat.cast_nonneg _) hlo
          have hm'_sub : D + 2 * (c - g) = m' - 2 * g := by dsimp [m']; ring
          rwa [hm'_sub] at h1
        have hp₀_eq : p₀ = β - ε := by dsimp [β, ε]; ring
        have hp_le : p ≤ pIdeal + ε / 4 := by linarith only [(abs_sub_le_iff.mp hp_err).1]
        dsimp [ε_3q]
        linarith only [hp_le, hid_le, hp₀_eq]
      · cases htrue
    · intro hfalse
      rw [setInc_apply] at hfalse
      split_ifs at hfalse with hxy hlo hhi
      · cases hfalse
      · obtain ⟨hc, hid⟩ := hclose hxy.1 hxy.2
        have hp_err : |p - pIdeal| ≤ ε / 4 := hc.trans hfact23_err_le
        have hid_ge : p₁ ≤ pIdeal := by
          rw [hid]
          have hc_g_nonneg : 0 ≤ c + g := by linarith only [hc_ge, hg_pos]
          have h1 := qDiv_add_two_mul_mono hD_pos hc_g_nonneg hhi
          have hm'_add : D + 2 * (c + g) = m' + 2 * g := by dsimp [m']; ring
          rwa [hm'_add] at h1
        have hp₁_eq : p₁ = β + ε := by dsimp [β, ε]; ring
        have hp_ge : pIdeal - ε / 4 ≤ p := by linarith only [(abs_sub_le_iff.mp hp_err).2]
        dsimp [ε_3q]
        linarith only [hp_ge, hid_ge, hp₁_eq]
  set qMeas := Real.sqrt (n1Val n a b c * n2Val n a b c) / g
  set mK : ℕ := max 1 (Nat.clog 2 (Nat.ceil (2049 * qMeas)))
  have hmK : 1 ≤ mK := le_max_left _ _
  have hm'_pos : 0 < m' := by linarith only [hD_pos, hm'_ge_D]
  have hn1_pos : 0 < n1Val n a b c := by rw [hn1]; linarith only [hc_ge, hg_pos]
  have hn2_pos : 0 < n2Val n a b c := by linarith only [hg_pos, hn2_ge_g]
  have hq_ge1 : 1 ≤ qMeas := by
    have hn1_ge : g ≤ n1Val n a b c := by rw [hn1]; exact hc_ge
    have hsq : g ^ 2 ≤ n1Val n a b c * n2Val n a b c :=
      calc g ^ 2 = g * g := sq g
        _ ≤ n1Val n a b c * n2Val n a b c :=
          mul_le_mul hn1_ge hn2_ge_g hg_pos.le (hg_pos.le.trans hn1_ge)
    have hsqrt : g ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := by
      calc g = Real.sqrt (g ^ 2) := (Real.sqrt_sq hg_pos.le).symm
        _ ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := Real.sqrt_le_sqrt hsq
    dsimp [qMeas]
    rwa [le_div_iff₀ hg_pos, one_mul]
  have h2mK_ge : 2049 * qMeas ≤ ((2 ^ mK : ℕ) : ℝ) := by
    have h1 : Nat.ceil (2049 * qMeas) ≤ 2 ^ mK :=
      (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hε_low : g * D / m' ^ 2 ≤ ε := by
    rw [hε_eq]
    refine div_le_div_of_nonneg_left (mul_pos hg_pos hD_pos).le hm'_sq_diff_pos ?_
    have hg2 : 0 ≤ 4 * g ^ 2 := by positivity
    linarith only [hg2]
  have hratio_le : m' / D ≤ 3 := by
    rw [div_le_iff₀ hD_pos]
    have : m' ≤ 3 * D := by linarith only [hm'_le_6n2, hD_ge_2n2]
    linarith only [this]
  have hβ_le : β + ε_3q ≤ 2 * n1Val n a b c / m' := by
    have hsum : β + ε = p₁ := by dsimp [β, ε]; ring
    have hp1_le : p₁ ≤ (c + g) / m' :=
      div_le_div_of_nonneg_left (by linarith only [hc_ge, hg_pos]) hm'_pos
        (by linarith only [hg_pos])
    have hcg_le : (c + g) / m' ≤ 2 * n1Val n a b c / m' := by
      apply div_le_div_of_nonneg_right _ hm'_pos.le
      rw [hn1]; linarith only [hc_ge]
    have h3q : β + ε_3q ≤ β + ε := by dsimp [ε_3q]; linarith only [hε_pos]
    exact h3q.trans (hsum.symm ▸ (hp1_le.trans hcg_le))
  have hgap_sqrt : 32 / ((2 ^ mK : ℕ) : ℝ) <
      (Real.sqrt (β + ε_3q / 2) - Real.sqrt (β - ε_3q / 2)) / 2 := by
    have hsum_pos : 0 < Real.sqrt (β + ε_3q / 2) + Real.sqrt (β - ε_3q / 2) := by
      have h1 : 0 < β + ε_3q / 2 := by linarith only [hε3q_pos, hε3q_le_β]
      have h2 : 0 ≤ Real.sqrt (β - ε_3q / 2) := Real.sqrt_nonneg _
      linarith only [Real.sqrt_pos.mpr h1, h2]
    have hdiff_mul : (Real.sqrt (β + ε_3q / 2) - Real.sqrt (β - ε_3q / 2)) *
        (Real.sqrt (β + ε_3q / 2) + Real.sqrt (β - ε_3q / 2)) = ε_3q := by
      have hsq1 : Real.sqrt (β + ε_3q / 2) ^ 2 = β + ε_3q / 2 :=
        Real.sq_sqrt (by linarith only [hε3q_pos, hε3q_le_β])
      have hsq2 : Real.sqrt (β - ε_3q / 2) ^ 2 = β - ε_3q / 2 :=
        Real.sq_sqrt (by linarith only [hε3q_pos, hε3q_le_β])
      have hid : (Real.sqrt (β + ε_3q / 2) - Real.sqrt (β - ε_3q / 2)) *
          (Real.sqrt (β + ε_3q / 2) + Real.sqrt (β - ε_3q / 2)) =
          Real.sqrt (β + ε_3q / 2) ^ 2 - Real.sqrt (β - ε_3q / 2) ^ 2 := by ring
      linarith only [hid, hsq1, hsq2]
    have hdiff_eq : (Real.sqrt (β + ε_3q / 2) - Real.sqrt (β - ε_3q / 2)) / 2 =
        (ε_3q / 2) / (Real.sqrt (β + ε_3q / 2) + Real.sqrt (β - ε_3q / 2)) := by
      rw [eq_div_iff hsum_pos.ne']; linarith only [hdiff_mul]
    have hsum_le : Real.sqrt (β + ε_3q / 2) + Real.sqrt (β - ε_3q / 2) ≤
        2 * Real.sqrt (2 * n1Val n a b c / m') := by
      have h1 : β + ε_3q / 2 ≤ 2 * n1Val n a b c / m' := by linarith only [hβ_le, hε3q_pos]
      have h2 : β - ε_3q / 2 ≤ 2 * n1Val n a b c / m' := by linarith only [hβ_le, hε3q_pos]
      linarith only [Real.sqrt_le_sqrt h1, Real.sqrt_le_sqrt h2]
    have hsqrt_prod_pos : 0 < Real.sqrt (n1Val n a b c * n2Val n a b c) :=
      Real.sqrt_pos.mpr (mul_pos hn1_pos hn2_pos)
    have hsqrt_le : Real.sqrt (2 * n1Val n a b c * m') ≤
        4 * Real.sqrt (n1Val n a b c * n2Val n a b c) := by
      calc Real.sqrt (2 * n1Val n a b c * m')
          ≤ Real.sqrt (4 ^ 2 * (n1Val n a b c * n2Val n a b c)) := by
            apply Real.sqrt_le_sqrt
            have h12m : 2 * n1Val n a b c * m' ≤ 2 * n1Val n a b c * (6 * n2Val n a b c) :=
              mul_le_mul_of_nonneg_left hm'_le_6n2 (by linarith only [hn1_pos])
            linarith only [h12m, mul_pos hn1_pos hn2_pos]
        _ = 4 * Real.sqrt (n1Val n a b c * n2Val n a b c) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq_m : Real.sqrt (2 * n1Val n a b c / m') =
        Real.sqrt (2 * n1Val n a b c * m') / m' := by
      rw [show 2 * n1Val n a b c / m' = (2 * n1Val n a b c * m') / m' ^ 2 by
        field_simp [hm'_pos.ne']]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hm'_pos.le]
    have hε3q_low : 3 * (g * D / m' ^ 2) / 8 ≤ ε_3q / 2 := by
      dsimp [ε_3q]; linarith only [hε_low]
    have hlow : g / (64 * Real.sqrt (n1Val n a b c * n2Val n a b c)) ≤
        (Real.sqrt (β + ε_3q / 2) - Real.sqrt (β - ε_3q / 2)) / 2 := by
      rw [hdiff_eq]
      have hstep1 : (3 * (g * D / m' ^ 2) / 8) /
            (2 * (4 * Real.sqrt (n1Val n a b c * n2Val n a b c) / m')) ≤
          (ε_3q / 2) / (Real.sqrt (β + ε_3q / 2) + Real.sqrt (β - ε_3q / 2)) := by
        apply div_le_div₀ (by positivity) hε3q_low hsum_pos
        refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        rw [hsq_m]
        exact div_le_div_of_nonneg_right hsqrt_le hm'_pos.le
      have hstep2 : (3 * (g * D / m' ^ 2) / 8) /
            (2 * (4 * Real.sqrt (n1Val n a b c * n2Val n a b c) / m')) =
          (3 / 64 : ℝ) * (D / m') * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
        field_simp [hm'_pos.ne', hD_pos.ne', hsqrt_prod_pos.ne']; ring
      have hD_over_m : 1 / 3 ≤ D / m' := by
        rw [le_div_iff₀ hm'_pos]
        have : m' ≤ 3 * D := by linarith only [hm'_le_6n2, hD_ge_2n2]
        linarith only [this]
      have hstep3 : g / (64 * Real.sqrt (n1Val n a b c * n2Val n a b c)) ≤
          (3 / 64 : ℝ) * (D / m') * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
        have h4 : (1 / 64 : ℝ) ≤ (3 / 64 : ℝ) * (D / m') := by linarith only [hD_over_m]
        calc g / (64 * Real.sqrt (n1Val n a b c * n2Val n a b c))
            = (1 / 64 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) := by ring
          _ ≤ (3 / 64 : ℝ) * (D / m') * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
      exact hstep3.trans (hstep2 ▸ hstep1)
    have h32_lt : 32 / ((2 ^ mK : ℕ) : ℝ) <
        g / (64 * Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
      have h1 : 32 / ((2 ^ mK : ℕ) : ℝ) ≤ 32 / (2049 * qMeas) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2mK_ge
      have h2 : 32 / (2049 * qMeas) =
          (32 / 2049 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
        dsimp [qMeas]; field_simp [hg_pos.ne', hsqrt_prod_pos.ne']
      have hg_sq : 0 < g / Real.sqrt (n1Val n a b c * n2Val n a b c) := by positivity
      have h3 : (32 / 2049 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) <
          (1 / 64 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) := by
        nlinarith only [hg_sq]
      have h4 : (1 / 64 : ℝ) * (g / Real.sqrt (n1Val n a b c * n2Val n a b c)) =
          g / (64 * Real.sqrt (n1Val n a b c * n2Val n a b c)) := by ring
      linarith only [h1, h2, h3, h4]
    exact h32_lt.trans_le hlow
  obtain ⟨μ, hmu, hcost, hsol⟩ := qaeGapSampleProto_solves (qCaseBSampleProto n P)
    (fun r ↦ depth_qCaseBSampleProto_le n P r) (setInc n a b c g) hε3q_pos hε3q_le_β hβ_add_ε3q
    hgap mK hmK hgap_sqrt
  refine ⟨μ, hmu, fun Q hQ ↦ (hcost Q hQ).trans ?_, hsol⟩
  set L := Nat.clog 2 (max 2 n)
  have hL : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
  set M := Nat.ceil (144 * β / ε_3q ^ 2)
  have hβ_le_2n1 : β ≤ 2 * n1Val n a b c / m' := by
    have hdiff_p : p₁ - p₀ = 2 * ε := by dsimp [ε]; ring
    have hp0_le_p1 : p₀ ≤ p₁ := by linarith only [hdiff_p, hε_pos]
    have hβ_le_p1 : β ≤ p₁ := by dsimp [β]; linarith only [hp0_le_p1]
    have hp1_le : p₁ ≤ (c + g) / m' :=
      div_le_div_of_nonneg_left (by linarith only [hc_ge, hg_pos]) hm'_pos
        (by linarith only [hg_pos])
    have hcg_le : (c + g) / m' ≤ 2 * n1Val n a b c / m' := by
      apply div_le_div_of_nonneg_right _ hm'_pos.le
      rw [hn1]; linarith only [hc_ge]
    exact hβ_le_p1.trans (hp1_le.trans hcg_le)
  have hM_le : M ≤ 124417 * (max 2 n) ^ 2 := by
    have hval1 : 12 * β / (ε / 2) ^ 2 ≤ 5184 * (n1Val n a b c * n2Val n a b c / g ^ 2) := by
      have hm'_div_pos : 0 < g * D / (2 * m' ^ 2) := by positivity
      have hε_half_ge : g * D / (2 * m' ^ 2) ≤ ε / 2 := by
        have := div_le_div_of_nonneg_right hε_low zero_le_two
        simpa [div_div, mul_comm] using this
      calc 12 * β / (ε / 2) ^ 2
          ≤ 12 * (2 * n1Val n a b c / m') / (g * D / (2 * m' ^ 2)) ^ 2 := by
            apply div_le_div₀ (by positivity) (by linarith only [hβ_le_2n1]) (by positivity)
            exact pow_le_pow_left₀ hm'_div_pos.le hε_half_ge 2
        _ = 96 * (n1Val n a b c / g ^ 2) * (m' / D) ^ 2 * m' := by
            field_simp [hm'_pos.ne', hD_pos.ne', hg_pos.ne']; ring
        _ ≤ 96 * (n1Val n a b c / g ^ 2) * 3 ^ 2 * (6 * n2Val n a b c) := by
            have hmD_nn : 0 ≤ m' / D := div_nonneg hm'_pos.le hD_pos.le
            have hsq : (m' / D) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hmD_nn hratio_le 2
            have ha1 : 96 * (n1Val n a b c / g ^ 2) * (m' / D) ^ 2 ≤
                96 * (n1Val n a b c / g ^ 2) * 3 ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            have ha2 : 96 * (n1Val n a b c / g ^ 2) * (m' / D) ^ 2 * m' ≤
                96 * (n1Val n a b c / g ^ 2) * 3 ^ 2 * m' :=
              mul_le_mul_of_nonneg_right ha1 hm'_pos.le
            exact ha2.trans (mul_le_mul_of_nonneg_left hm'_le_6n2 (by positivity))
        _ = 5184 * (n1Val n a b c * n2Val n a b c / g ^ 2) := by ring
    have hval2 : 144 * β / ε_3q ^ 2 ≤ 31104 * (n1Val n a b c * n2Val n a b c / g ^ 2) := by
      have heq : 144 * β / ε_3q ^ 2 = (16 / 3 : ℝ) * (12 * β / (ε / 2) ^ 2) := by
        dsimp only [ε_3q]; field_simp; ring
      have h1 : (16 / 3 : ℝ) * (12 * β / (ε / 2) ^ 2) ≤
          (16 / 3 : ℝ) * (5184 * (n1Val n a b c * n2Val n a b c / g ^ 2)) :=
        mul_le_mul_of_nonneg_left hval1 (by norm_num)
      have hx_nn : 0 ≤ n1Val n a b c * n2Val n a b c / g ^ 2 := by positivity
      linarith only [heq, h1, hx_nn]
    have hn1_le_n : n1Val n a b c ≤ (n : ℝ) := hn12.trans hn2_le_n
    have hval3 : 144 * β / ε_3q ^ 2 ≤ 124416 * ((max 2 n : ℕ) : ℝ) ^ 2 := by
      have hg_sq_ge : (1 / 2 : ℝ) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by norm_num) hg_ge_half 2
      have h1 : n1Val n a b c * n2Val n a b c / g ^ 2 ≤ (n : ℝ) * (n : ℝ) / (1 / 2 : ℝ) ^ 2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul hn1_le_n hn2_le_n hn2_pos.le (by exact_mod_cast hn_pos.le))
          (by norm_num) hg_sq_ge
      have h2 : (n : ℝ) ≤ ((max 2 n : ℕ) : ℝ) := by exact_mod_cast (le_max_right 2 n)
      have h2sq : (n : ℝ) ^ 2 ≤ ((max 2 n : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by exact_mod_cast hn_pos.le) h2 2
      have hid : 31104 * ((n : ℝ) * (n : ℝ) / (1 / 2 : ℝ) ^ 2) = 124416 * (n : ℝ) ^ 2 := by ring
      have h1' : 31104 * (n1Val n a b c * n2Val n a b c / g ^ 2) ≤ 124416 * (n : ℝ) ^ 2 := by
        linarith only [h1, hid]
      linarith only [hval2, h1', h2sq]
    have hβ_nn : 0 ≤ β := by
      dsimp only [β, ε] at hε_pos ⊢
      linarith only [hp₀_nonneg, hε_pos]
    have hceil : (M : ℝ) < 144 * β / ε_3q ^ 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hβ_nn) (sq_nonneg _))
    have hge1 : (1 : ℝ) ≤ ((max 2 n : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ ((max 2 n : ℕ) : ℝ) := by exact_mod_cast (le_max_left 2 n)
      have hsq : (2 : ℝ) ^ 2 ≤ ((max 2 n : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
      linarith only [hsq]
    have hbound : (M : ℝ) ≤ ((124417 * (max 2 n) ^ 2 : ℕ) : ℝ) := by
      calc (M : ℝ) ≤ 144 * β / ε_3q ^ 2 + 1 := hceil.le
        _ ≤ 124416 * ((max 2 n : ℕ) : ℝ) ^ 2 + 1 := by linarith only [hval3]
        _ ≤ 124416 * ((max 2 n : ℕ) : ℝ) ^ 2 + ((max 2 n : ℕ) : ℝ) ^ 2 := by linarith only [hge1]
        _ = ((124417 * (max 2 n) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hbound
  have hmM_le : Nat.clog 2 (max 2 M) ≤ 19 * L := by
    have hmax_pow : max 2 n ≤ 2 ^ L := Nat.le_pow_clog one_lt_two _
    have hsq_pow : (max 2 n) ^ 2 ≤ 2 ^ (2 * L) := by
      calc (max 2 n) ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hmax_pow 2
        _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
    exact clog_le_mul_of_le_pow_mul hL (hM_le.trans (Nat.mul_le_mul_left 124417 hsq_pow)) 17
      (by norm_num)
  have hdepth_step : (5 * diffSampleDepth n' + 20) * 32 + 1 ≤ 1200 * L := by
    have hclog_n' : Nat.clog 2 n' ≤ L + 2 := by
      have h1 : n' ≤ 4 * max 2 n := hn'_le_4n.trans (Nat.mul_le_mul_left 4 (le_max_right 2 n))
      have h2 : Nat.clog 2 n' ≤ Nat.clog 2 (4 * max 2 n) := Nat.clog_mono_right 2 h1
      have h3 : 4 * max 2 n ≤ 2 ^ (L + 2) := by
        rw [pow_add, show 2 ^ 2 = 4 by norm_num, mul_comm]
        exact Nat.mul_le_mul_right 4 (Nat.le_pow_clog one_lt_two (max 2 n))
      exact h2.trans (Nat.clog_le_of_le_pow h3)
    have hds : diffSampleDepth n' = max 1 (Nat.clog 2 n') := by
      have hds_eq : diffSampleDepth n' = max 1 (Nat.clog 2 n') := rfl
      exact hds_eq
    omega
  have h2mK_nat : 2 ^ mK ≤ 4100 * Nat.ceil qMeas := by
    exact_mod_cast two_pow_mK_le hq_ge1
  have hmK_le : mK ≤ 2 ^ mK := Nat.le_of_lt Nat.lt_two_pow_self
  calc 2 ^ mK * (4 * Nat.clog 2 (max 2 M) + 6 * ((5 * diffSampleDepth n' + 20) * 32 + 1) + 7) +
        1 + 2 * mK
      ≤ 2 ^ mK * (4 * (19 * L) + 6 * (1200 * L) + 7) + 3 * 2 ^ mK := by
        have : 1 + 2 * mK ≤ 3 * 2 ^ mK := by omega
        rw [add_assoc (2 ^ mK * _)]
        gcongr
    _ = 2 ^ mK * (7276 * L + 10) := by ring
    _ ≤ (4100 * Nat.ceil qMeas) * (7286 * L) := by gcongr; omega
    _ = 29872600 * Nat.ceil qMeas * L := by ring
    _ ≤ 30000000 * Nat.ceil qMeas * L := by gcongr; omega

/-! ### Symmetry Dispatch and Lemma 21 -/

private theorem esetIncFeasible_swap_q {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) : ESetIncFeasible n b a c g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, _⟩ := h
  exact ⟨l, u, hlu, hl, hu, hb, ha, hub, hua, by omega⟩

private theorem esetIncFeasible_flip_right_q {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) : ESetIncFeasible n a (n - b) ((a : ℝ) - c) g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, hab⟩ := h
  refine ⟨a - u, a - l, by omega, ?_, ?_, ha, Nat.sub_le n b, by omega, by omega, by omega⟩
  · rw [Nat.cast_sub hua]; linarith
  · rw [Nat.cast_sub (by omega : l ≤ a)]; linarith

private theorem esetIncFeasible_flip_left_q {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) : ESetIncFeasible n (n - a) b ((b : ℝ) - c) g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, hab⟩ := h
  refine ⟨b - u, b - l, by omega, ?_, ?_, Nat.sub_le n a, hb, by omega, by omega, by omega⟩
  · rw [Nat.cast_sub hub]; linarith
  · rw [Nat.cast_sub (by omega : l ≤ b)]; linarith

private theorem esetIncFeasible_flip_both_q {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) :
    ESetIncFeasible n (n - a) (n - b) ((n : ℝ) - a - b + c) g := by
  have hb : b ≤ n := h.choose_spec.choose_spec.2.2.2.2.1
  have h1 := esetIncFeasible_flip_left_q (esetIncFeasible_flip_right_q h)
  have hb' : (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) = (n : ℝ) - a - b + c := by
    rw [Nat.cast_sub hb]; ring
  rwa [hb'] at h1

private theorem qSecondMin_reduce_b {a b c d : ℝ} (h : min (min a b) (min c d) = b) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min c d) a := by
  have hba : b ≤ a := h ▸ min_le_of_left_le (min_le_left _ _)
  have hbc : b ≤ min c d := h ▸ min_le_right _ _
  rw [min_eq_right hba, max_eq_left hba, max_eq_right hbc]
  have hcm : min c d ≤ max c d := (min_le_left c d).trans (le_max_left c d)
  rw [min_comm a (max c d), ← min_assoc, min_eq_left hcm]

private theorem qSecondMin_reduce_a {a b c d : ℝ} (h : min (min a b) (min c d) = a) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min c d) b := by
  rw [min_comm a b] at h
  rw [min_comm a b, max_comm a b]
  exact qSecondMin_reduce_b h

private theorem qSecondMin_reduce_c {a b c d : ℝ} (h : min (min a b) (min c d) = c) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min a b) d := by
  have hc1 : min (min c d) (min a b) = c := by rw [min_comm]; exact h
  rw [max_comm (min a b) (min c d), min_comm (max a b) (max c d)]
  exact qSecondMin_reduce_a hc1

private theorem qSecondMin_reduce_d {a b c d : ℝ} (h : min (min a b) (min c d) = d) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min a b) c := by
  have hd1 : min (min c d) (min a b) = d := by rw [min_comm]; exact h
  rw [max_comm (min a b) (min c d), min_comm (max a b) (max c d)]
  exact qSecondMin_reduce_b hd1

private theorem n1Val_n2Val_swap_q {n a b : ℕ} (c : ℝ) :
    n1Val n b a c = n1Val n a b c ∧ n2Val n b a c = n2Val n a b c := by
  have e1 : (n : ℝ) - b - a + c = (n : ℝ) - a - b + c := by ring
  constructor
  · change min (min ((b : ℝ) - c) c) (min ((a : ℝ) - c) ((n : ℝ) - b - a + c)) =
      min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    rw [e1]; simp only [min_comm, min_left_comm, min_assoc]
  · change min (max (min ((b : ℝ) - c) c) (min ((a : ℝ) - c) ((n : ℝ) - b - a + c)))
        (min (max ((b : ℝ) - c) c) (max ((a : ℝ) - c) ((n : ℝ) - b - a + c))) =
      min (max (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
        (min (max ((a : ℝ) - c) c) (max ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
    rw [e1]
    set x₁ := (a : ℝ) - c
    set x₂ := c
    set x₃ := (b : ℝ) - c
    set x₄ := (n : ℝ) - a - b + c
    have hperm : min (min x₃ x₂) (min x₁ x₄) = min (min x₁ x₂) (min x₃ x₄) := by ac_rfl
    rcases min_choice (min x₁ x₂) (min x₃ x₄) with hm | hm
    · rcases min_choice x₁ x₂ with h1 | h1
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₁ := hm.trans h1
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₁ := hperm.trans hR
        rw [qSecondMin_reduce_a hR, qSecondMin_reduce_c hL]; ac_rfl
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₂ := hm.trans h1
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₂ := hperm.trans hR
        rw [qSecondMin_reduce_b hR, qSecondMin_reduce_b hL]; ac_rfl
    · rcases min_choice x₃ x₄ with h2 | h2
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₃ := hm.trans h2
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₃ := hperm.trans hR
        rw [qSecondMin_reduce_c hR, qSecondMin_reduce_a hL]; ac_rfl
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₄ := hm.trans h2
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₄ := hperm.trans hR
        rw [qSecondMin_reduce_d hR, qSecondMin_reduce_d hL]; ac_rfl

private theorem n1Val_n2Val_flip_right_q {n a b : ℕ} (hb : b ≤ n) (c : ℝ) :
    n1Val n a (n - b) ((a : ℝ) - c) = n1Val n a b c ∧
      n2Val n a (n - b) ((a : ℝ) - c) = n2Val n a b c := by
  have hb_cast : ((n - b : ℕ) : ℝ) = (n : ℝ) - b := Nat.cast_sub hb
  have e1 : (a : ℝ) - ((a : ℝ) - c) = c := by ring
  have e2 : (n : ℝ) - (b : ℝ) - ((a : ℝ) - c) = (n : ℝ) - a - b + c := by ring
  have e3 : (n : ℝ) - a - ((n : ℝ) - (b : ℝ)) + ((a : ℝ) - c) = (b : ℝ) - c := by ring
  constructor
  · change min (min ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
        (min (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
          ((a : ℝ) - c))) =
      min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    rw [hb_cast, e1, e2, e3, min_comm c ((a : ℝ) - c),
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c)]
  · change min (max (min ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
          (min (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
            ((a : ℝ) - c))))
        (min (max ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
          (max (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
            ((a : ℝ) - c)))) =
      min (max (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
        (min (max ((a : ℝ) - c) c) (max ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
    rw [hb_cast, e1, e2, e3, min_comm c ((a : ℝ) - c), max_comm c ((a : ℝ) - c),
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c),
      max_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c)]

private theorem n1Val_n2Val_flip_left_q {n a b : ℕ} (ha : a ≤ n) (c : ℝ) :
    n1Val n (n - a) b ((b : ℝ) - c) = n1Val n a b c ∧
      n2Val n (n - a) b ((b : ℝ) - c) = n2Val n a b c := by
  have h1 := n1Val_n2Val_swap_q (n := n) (a := n - a) (b := b) ((b : ℝ) - c)
  have h2 := n1Val_n2Val_flip_right_q (n := n) (a := b) (b := a) ha c
  have h3 := n1Val_n2Val_swap_q (n := n) (a := b) (b := a) c
  exact ⟨h1.1.symm.trans (h2.1.trans h3.1.symm), h1.2.symm.trans (h2.2.trans h3.2.symm)⟩

private theorem n1Val_n2Val_flip_both_q {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (c : ℝ) :
    n1Val n (n - a) (n - b) ((n : ℝ) - a - b + c) = n1Val n a b c ∧
      n2Val n (n - a) (n - b) ((n : ℝ) - a - b + c) = n2Val n a b c := by
  have heq : (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) = (n : ℝ) - a - b + c := by
    rw [Nat.cast_sub hb]; ring
  have h1 := n1Val_n2Val_flip_left_q (n := n) (a := a) (b := n - b) ha ((a : ℝ) - c)
  have h2 := n1Val_n2Val_flip_right_q (n := n) (a := a) (b := b) hb c
  rw [heq] at h1
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem qSecondMin_of_min_eq {a b c d : ℝ} (h : min (min a b) (min c d) = b) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = a ∨
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = c ∨
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = d := by
  have hba : b ≤ a := h ▸ min_le_of_left_le (min_le_left _ _)
  have hbc : b ≤ min c d := h ▸ min_le_right _ _
  rw [min_eq_right hba, max_eq_left hba, max_eq_right hbc]
  have hcm : min c d ≤ max c d := (min_le_left c d).trans (le_max_left c d)
  rw [min_comm a (max c d), ← min_assoc, min_eq_left hcm]
  rcases min_choice (min c d) a with h1 | h1
  · rw [h1]
    rcases min_choice c d with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · exact Or.inl h1

private theorem setInc_swap_q (n a b : ℕ) (c g : ℝ) (x y : BitString n) :
    setInc n a b c g x y = setInc n b a c g y x := by
  have hcomm : bitAnd x y = bitAnd y x := by ext i; exact Bool.and_comm _ _
  simp only [setInc_apply, hcomm, and_comm]

private theorem setInc_flipBob_q {n a b : ℕ} (hb : b ≤ n) {c g : ℝ} (hg : 0 < g)
    (x y : BitString n) :
    setInc n a b c g x y = (setInc n a (n - b) ((a : ℝ) - c) g x (bitNot y)).map Bool.not := by
  have hwy : weight (bitNot y) = n - weight y := weight_bitNotBS y
  have hwand : weight (bitAnd x (bitNot y)) = weight x - weight (bitAnd x y) :=
    weight_bitAnd_bitNotBS x y
  have hw_le : weight (bitAnd x y) ≤ weight x := by
    classical
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
    exact hi.1
  simp only [setInc_apply, hwy, hwand]
  by_cases hx : weight x = a
  · have hy_iff : n - weight y = n - b ↔ weight y = b := by
      have hy_le : weight y ≤ n := weight_le_length y
      omega
    by_cases hy : weight y = b
    · have hy' : n - weight y = n - b := hy_iff.mpr hy
      have hw_a : weight (bitAnd x y) ≤ a := hx ▸ hw_le
      have hcast : ((a - weight (bitAnd x y) : ℕ) : ℝ) = (a : ℝ) - (weight (bitAnd x y) : ℝ) :=
        Nat.cast_sub hw_a
      simp only [hx, hy, and_self, ↓reduceIte, hcast]
      by_cases h1 : (weight (bitAnd x y) : ℝ) ≤ c - g
      · have h3 : ¬ ((a : ℝ) - weight (bitAnd x y) ≤ (a : ℝ) - c - g) := by linarith
        have h4 : (a : ℝ) - c + g ≤ (a : ℝ) - weight (bitAnd x y) := by linarith
        simp [h1, h3, h4]
      · by_cases h2 : c + g ≤ (weight (bitAnd x y) : ℝ)
        · have h3 : (a : ℝ) - weight (bitAnd x y) ≤ (a : ℝ) - c - g := by linarith
          simp [h1, h2, h3]
        · have h3 : ¬ ((a : ℝ) - weight (bitAnd x y) ≤ (a : ℝ) - c - g) := by linarith
          have h4 : ¬ ((a : ℝ) - c + g ≤ (a : ℝ) - weight (bitAnd x y)) := by linarith
          simp [h1, h2, h3, h4]
    · have hy' : ¬ (n - weight y = n - b) := fun h ↦ hy (hy_iff.mp h)
      simp [hx, hy, hy']
  · simp [hx]

private theorem setInc_flipAlice_q {n a b : ℕ} (ha : a ≤ n) {c g : ℝ} (hg : 0 < g)
    (x y : BitString n) :
    setInc n a b c g x y = (setInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y).map Bool.not := by
  rw [setInc_swap_q n a b c g x y, setInc_swap_q n (n - a) b ((b : ℝ) - c) g (bitNot x) y]
  exact setInc_flipBob_q ha hg y x

private theorem setInc_flipBoth_q {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {c g : ℝ} (hg : 0 < g)
    (x y : BitString n) :
    setInc n a b c g x y =
      setInc n (n - a) (n - b) ((n : ℝ) - a - b + c) g (bitNot x) (bitNot y) := by
  rw [setInc_flipBob_q hb hg x y, setInc_flipAlice_q ha hg x (bitNot y)]
  have heq : (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) = (n : ℝ) - a - b + c := by
    rw [Nat.cast_sub hb]; ring
  rw [heq]
  cases setInc n (n - a) (n - b) ((n : ℝ) - a - b + c) g (bitNot x) (bitNot y) <;> simp

private theorem esetIncFeasible_bounds_q {n a b : ℕ} {c g : ℝ} (h : ESetIncFeasible n a b c g) :
    0 < g ∧ g ≤ n1Val n a b c ∧ n1Val n a b c ≤ n2Val n a b c := by
  obtain ⟨l, u, hlu, hl, hu, _, _, hua, hub, hab⟩ := h
  have hg : 0 < g := by
    have : (l : ℝ) < u := by exact_mod_cast hlu
    linarith
  have hn1 : g ≤ n1Val n a b c := by
    change g ≤ min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (u : ℝ) ≤ a := by exact_mod_cast hua
      linarith
    · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      linarith
    · have : (u : ℝ) ≤ b := by exact_mod_cast hub
      linarith
    · have : (a : ℝ) + b ≤ n + l := by exact_mod_cast hab
      linarith
  exact ⟨hg, hn1, n1Val_le_n2Val n a b c⟩

private theorem lemma21_when_c_eq_n1 {n a b : ℕ} {c g : ℝ}
    (hfeas : ESetIncFeasible n a b c g) (hn1 : n1Val n a b c = c) :
    ∃ μ : PublicCoinQuantum (BitString n) (BitString n),
      μ.IsUnentangled ∧
        (∀ P ∈ μ.support, P.cost ≤ 30000010 *
          Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * Nat.clog 2 (max 2 n)) ∧
        μ.Solves (1 / 6) (setInc n a b c g) := by
  have ⟨l, u, hlu, _, _, han, hbn, _, _, _⟩ := hfeas
  have hn_pos : 0 < n := by
    have : (l : ℝ) < u := by exact_mod_cast hlu
    omega
  have hL : 1 ≤ Nat.clog 2 (max 2 n) := Nat.clog_pos one_lt_two (by omega)
  have hq_ge1 : 1 ≤ Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) := by
    have ⟨hg, hn1', hn2'⟩ := esetIncFeasible_bounds_q hfeas
    have hsq : g ^ 2 ≤ n1Val n a b c * n2Val n a b c := by nlinarith
    have hsqrt : g ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := by
      calc g = Real.sqrt (g ^ 2) := (Real.sqrt_sq hg.le).symm
        _ ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := Real.sqrt_le_sqrt hsq
    have hdiv : 1 ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) / g :=
      (one_le_div hg).mpr hsqrt
    exact Nat.ceil_pos.mpr (by linarith)
  rcases qSecondMin_of_min_eq hn1 with hn2 | hn2 | hn2
  · obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_caseA_one_sixth hfeas hn1 hn2
    exact ⟨μ, hu, fun P hP ↦ (hcost P hP).trans (by gcongr; omega), hsol⟩
  · have hfeas' := esetIncFeasible_swap_q hfeas
    obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_swap_q (n := n) (a := a) (b := b) c
    obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_caseA_one_sixth hfeas' (hn1'.trans hn1) (hn2'.trans hn2)
    have hsol' : μ.Solves (1 / 6) (fun y x ↦ setInc n a b c g x y) := by
      have heq : (fun y x ↦ setInc n a b c g x y) = setInc n b a c g := by
        funext y x; exact setInc_swap_q n a b c g x y
      rw [heq]; exact hsol
    obtain ⟨ν, hnu, hncost, hnsol⟩ := publicCoinQuantum_swapPlayers hu hcost hsol'
    refine ⟨ν, hnu, fun P hP ↦ (hncost P hP).trans ?_, hnsol⟩
    rw [hn1', hn2']
    nlinarith [hq_ge1, hL]
  · obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_caseB_one_sixth hfeas hn1 hn2
    exact ⟨μ, hu, fun P hP ↦ (hcost P hP).trans (by gcongr; omega), hsol⟩

private theorem lemma21_one_sixth {n a b : ℕ} {c g : ℝ} (hfeas : ESetIncFeasible n a b c g) :
    ∃ μ : PublicCoinQuantum (BitString n) (BitString n),
      μ.IsUnentangled ∧
        (∀ P ∈ μ.support, P.cost ≤ 30000010 *
          Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * Nat.clog 2 (max 2 n)) ∧
        μ.Solves (1 / 6) (setInc n a b c g) := by
  have ⟨l, u, hlu, hl, hu_eq, ha, hb, _, _, _⟩ := hfeas
  have hg_pos : 0 < g := by
    have : (l : ℝ) < u := by exact_mod_cast hlu
    linarith
  have hmem : n1Val n a b c = c ∨ n1Val n a b c = (a : ℝ) - c ∨
      n1Val n a b c = (b : ℝ) - c ∨ n1Val n a b c = (n : ℝ) - a - b + c := by
    change min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)) = _ ∨ _
    rcases min_choice (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
        with hm | hm
    · rcases min_choice ((a : ℝ) - c) c with h1 | h1
      · right; left; exact hm.trans h1
      · left; exact hm.trans h1
    · rcases min_choice ((b : ℝ) - c) ((n : ℝ) - a - b + c) with h2 | h2
      · right; right; left; exact hm.trans h2
      · right; right; right; exact hm.trans h2
  rcases hmem with hc | hc | hc | hc
  · exact lemma21_when_c_eq_n1 hfeas hc
  · obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_flip_right_q hb c
    obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_when_c_eq_n1 (esetIncFeasible_flip_right_q hfeas)
      (hn1'.trans hc)
    obtain ⟨μ₁, hu₁, hcost₁, hsol₁⟩ :=
      publicCoinQuantum_comap_solves id bitNot (setInc n a (n - b) ((a : ℝ) - c) g) hu hcost hsol
    obtain ⟨μ₂, hu₂, hcost₂, hsol₂⟩ :=
      publicCoinQuantum_flipOutput_solves
        (fun x y ↦ setInc n a (n - b) ((a : ℝ) - c) g x (bitNot y))
        hu₁ hcost₁ hsol₁
    refine ⟨μ₂, hu₂, fun P hP ↦ ?_, fun x y ↦ ?_⟩
    · have hp := hcost₂ P hP
      rwa [hn1', hn2'] at hp
    · have hp := hsol₂ x y
      have heq : (fun x y ↦ (setInc n a (n - b) ((a : ℝ) - c) g x (bitNot y)).map Bool.not) =
          setInc n a b c g := by
        funext x' y'; exact (setInc_flipBob_q hb hg_pos x' y').symm
      rwa [heq] at hp
  · obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_flip_left_q ha c
    obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_when_c_eq_n1 (esetIncFeasible_flip_left_q hfeas)
      (hn1'.trans hc)
    obtain ⟨μ₁, hu₁, hcost₁, hsol₁⟩ :=
      publicCoinQuantum_comap_solves bitNot id (setInc n (n - a) b ((b : ℝ) - c) g) hu hcost hsol
    obtain ⟨μ₂, hu₂, hcost₂, hsol₂⟩ :=
      publicCoinQuantum_flipOutput_solves
        (fun x y ↦ setInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y)
        hu₁ hcost₁ hsol₁
    refine ⟨μ₂, hu₂, fun P hP ↦ ?_, fun x y ↦ ?_⟩
    · have hp := hcost₂ P hP
      rwa [hn1', hn2'] at hp
    · have hp := hsol₂ x y
      have heq : (fun x y ↦ (setInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y).map Bool.not) =
          setInc n a b c g := by
        funext x' y'; exact (setInc_flipAlice_q ha hg_pos x' y').symm
      rwa [heq] at hp
  · obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_flip_both_q ha hb c
    obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_when_c_eq_n1 (esetIncFeasible_flip_both_q hfeas)
      (hn1'.trans hc)
    obtain ⟨μ₁, hu₁, hcost₁, hsol₁⟩ :=
      publicCoinQuantum_comap_solves bitNot bitNot
        (setInc n (n - a) (n - b) ((n : ℝ) - a - b + c) g) hu hcost hsol
    refine ⟨μ₁, hu₁, fun P hP ↦ ?_, fun x y ↦ ?_⟩
    · have hp := hcost₁ P hP
      rwa [hn1', hn2'] at hp
    · have hp := hsol₁ x y
      have heq : (fun x' y' ↦ setInc n (n - a) (n - b) ((n : ℝ) - a - b + c) g
            (bitNot x') (bitNot y')) = setInc n a b c g := by
        funext x' y'; exact (setInc_flipBoth_q ha hb hg_pos x' y').symm
      rwa [heq] at hp

/-- **Lemma 21 (Quantum Upper Bound, bounded-error `1/3`)**:
`Q(SetInc_{a,b,c,g}^n) ≤ O((√(n₁ n₂) / g) · log n)`. -/
theorem lemma21_setInc_one_third {n a b : ℕ} {c g : ℝ} (hfeas : ESetIncFeasible n a b c g) :
    PublicCoinQuantum.Q (setInc n a b c g) ≤
      ((30000010 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) *
        Nat.clog 2 (max 2 n)) : ℕ∞) := by
  obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_one_sixth hfeas
  have hsol' : μ.Solves (1 / 3) (setInc n a b c g) := fun x y ↦ (hsol x y).trans (by norm_num)
  rw [PublicCoinQuantum.Q_eq_complexity]
  exact (PublicCoinQuantum.complexity_le_cost hu hsol').trans
    (publicCoinQuantum_cost_le_of_support μ hcost)

/-- **Lemma 21 (Quantum Upper Bound, amplified for Theorem 14)**: for every feasible
`SetInc_{a,b,c,g}^n` instance, there exists an unentangled public-coin quantum protocol solving
`SetInc_{a,b,c,g}^n` with error at most `1 / (6 * log₂ (max 2 n))` and communication complexity at
most `C * ⌈√(n₁ n₂) / g⌉ * ⌈log₂ (max 2 n)⌉ * ⌈log₂ (max 4 ⌈log₂ (max 2 n)⌉)⌉`. -/
theorem lemma21_setInc_quantum {n a b : ℕ} {c g : ℝ} (hfeas : ESetIncFeasible n a b c g) :
    PublicCoinQuantum.complexity (1 / (6 * Real.logb 2 (max 2 n))) (setInc n a b c g) ≤
      ((360000200 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) *
        Nat.clog 2 (max 2 n) * Nat.clog 2 (max 4 (Nat.clog 2 (max 2 n)))) : ℕ∞) := by
  obtain ⟨μ, hu, hcost, hsol⟩ := lemma21_one_sixth hfeas
  let L := Nat.clog 2 (max 2 n)
  let K := 6 * L
  let r := 2 * Nat.clog 2 K
  let C := 30000010 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * L
  have hL_ge1 : 1 ≤ L := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < max 2 n)
  have hK_ge1 : 1 ≤ K := by omega
  obtain ⟨ν, hnu, hncost, hnsol⟩ :=
    publicCoinQuantum_seq_amplify (setInc n a b c g) μ C hcost hu hsol r
  have herr_le : (5 / 9 : ℝ) ^ r ≤ 1 / (6 * Real.logb 2 (max 2 n)) := by
    have hpow1 : (5 / 9 : ℝ) ^ r = (25 / 81 : ℝ) ^ (Nat.clog 2 K) := by
      dsimp [r]; rw [pow_mul]; norm_num
    have hpow2 : (25 / 81 : ℝ) ^ (Nat.clog 2 K) ≤ (1 / 2 : ℝ) ^ (Nat.clog 2 K) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpow3 : (1 / 2 : ℝ) ^ (Nat.clog 2 K) = 1 / ((2 ^ Nat.clog 2 K : ℕ) : ℝ) := by
      rw [one_div_pow]; push_cast; rfl
    have hK_le : (K : ℝ) ≤ (2 ^ Nat.clog 2 K : ℕ) := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) K
    have hpow4 : 1 / ((2 ^ Nat.clog 2 K : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hK_ge1) hK_le
    have hmax_gt1 : (1 : ℝ) < max 2 (n : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlog_le_L : Real.logb 2 (max 2 (n : ℝ)) ≤ (L : ℝ) := by
      have hpow_max : max (2 : ℝ) (n : ℝ) ≤ (2 : ℝ) ^ L := by
        have hnat : ((max 2 n : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
          exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (max 2 n)
        simpa only [Nat.cast_max, Nat.cast_ofNat] using hnat
      have hlog_pow := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by linarith only [hmax_gt1]) hpow_max
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_pow
    have hpow5 : 1 / (K : ℝ) ≤ 1 / (6 * Real.logb 2 (max 2 (n : ℝ))) := by
      apply div_le_div_of_nonneg_left zero_le_one
      · have : 0 < Real.logb 2 (max 2 (n : ℝ)) := Real.logb_pos (by norm_num) hmax_gt1
        positivity
      · dsimp [K]; push_cast; linarith only [hlog_le_L]
    exact hpow1.le.trans (hpow2.trans (hpow3.le.trans (hpow4.trans hpow5)))
  have hsol_final : ν.Solves (1 / (6 * Real.logb 2 (max 2 n))) (setInc n a b c g) :=
    fun x y ↦ (hnsol x y).trans herr_le
  have hr_le : 2 * r ≤ 12 * Nat.clog 2 (max 4 L) := by
    have hclog_4L : 2 ≤ Nat.clog 2 (max 4 L) := by
      have h4 : Nat.clog 2 4 ≤ Nat.clog 2 (max 4 L) := Nat.clog_mono_right 2 (le_max_left 4 L)
      have h4eq : Nat.clog 2 4 = 2 := by decide
      omega
    have hK_le_pow : K ≤ 2 ^ (Nat.clog 2 (max 4 L) + 3) := by
      have h1 : 8 * max 4 L ≤ 8 * 2 ^ Nat.clog 2 (max 4 L) :=
        Nat.mul_le_mul_left 8 (Nat.le_pow_clog (by omega : 1 < 2) (max 4 L))
      have hK_8 : K ≤ 8 * max 4 L := by
        have : L ≤ max 4 L := le_max_right 4 L
        omega
      calc K ≤ 8 * max 4 L := hK_8
        _ ≤ 8 * 2 ^ Nat.clog 2 (max 4 L) := h1
        _ = 2 ^ (Nat.clog 2 (max 4 L) + 3) := by rw [pow_add]; ring
    have hclog_K : Nat.clog 2 K ≤ Nat.clog 2 (max 4 L) + 3 := Nat.clog_le_of_le_pow hK_le_pow
    have : 2 * r = 4 * Nat.clog 2 K := by dsimp [r]; ring
    omega
  have hq_ge1 : 1 ≤ Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) := by
    obtain ⟨hg, hn1', hn2'⟩ := esetIncFeasible_bounds_q hfeas
    have hsq : g ^ 2 ≤ n1Val n a b c * n2Val n a b c := by nlinarith
    have hsqrt : g ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := by
      calc g = Real.sqrt (g ^ 2) := (Real.sqrt_sq hg.le).symm
        _ ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) := Real.sqrt_le_sqrt hsq
    have hdiv : 1 ≤ Real.sqrt (n1Val n a b c * n2Val n a b c) / g := (one_le_div hg).mpr hsqrt
    exact Nat.ceil_pos.mpr (by linarith)
  have hmul : 2 * r * (C + 4) ≤
      360000200 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * L *
        Nat.clog 2 (max 4 L) := by
    have hC4 : C + 4 ≤ 30000014 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * L := by
      dsimp [C]
      nlinarith [hq_ge1, hL_ge1]
    calc 2 * r * (C + 4)
        ≤ (12 * Nat.clog 2 (max 4 L)) *
            (30000014 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * L) :=
          Nat.mul_le_mul hr_le hC4
      _ = 360000168 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * L *
            Nat.clog 2 (max 4 L) := by ring
      _ ≤ 360000200 * Nat.ceil (Real.sqrt (n1Val n a b c * n2Val n a b c) / g) * L *
            Nat.clog 2 (max 4 L) := by gcongr; omega
  exact (PublicCoinQuantum.complexity_le_cost hnu hsol_final).trans
    (hncost.trans (by exact_mod_cast hmul))

end Papers.lipics_stacs_2024_39
