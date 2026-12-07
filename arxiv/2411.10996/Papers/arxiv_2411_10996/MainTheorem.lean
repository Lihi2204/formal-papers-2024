module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Mao, Guangxu Yang, Jiapeng Zhang,
   "Gadgetless Lifting Beats Round Elimination: Improved Lower Bounds for Pointer Chasing",
   arXiv:2411.10996 (v1), https://arxiv.org/abs/2411.10996. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10996.AccuracyFixedSize
public import Papers.arxiv_2411_10996.FixedSizeBound

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Distributional and Randomized Pointer Chasing Lower Bounds

Formalization of Theorem 1.2 / Theorem 3.1 (`thm:main:distributional`, `Introduction.tex:48-55`,
`Proof.tex:2-8, 329-346`) and Corollary 1.3 (`thm:main`, `Introduction.tex:57-62`) from Mao, Yang,
and Zhang (`arXiv:2411.10996`), together with exact-vs-at-most round complexity analysis and
intended-domain joint non-vacuity witnesses:

1. **Exact-round and padded lower bounds (`cc_ge_of_exactRounds_accuracy`,
   `cc_add_rounds_ge_of_roundComplexity_le`)**: for all `n ≥ 16, k ≥ 2`, any Alice-first protocol
   with `roundComplexity Π ≤ k - 1` and uniform accuracy `≥ 2 / 3` satisfies
   `(1 / 640) * (n / (k - 1)) ≤ commComplexity Π + (k - 1)`.
2. **Theorem 1.2 / Theorem 3.1 (`thm_main_distributional`)**: for all `n ≥ 1, k ≥ 2` and any
   deterministic Alice-first protocol `Π` with `roundComplexity Π = k - 1` and uniform accuracy
   `≥ 2 / 3` on `pointerChase k`, `(1 / 2560) * (n / k + k) ≤ commComplexity Π`.
3. **Corollary 1.3 (`thm_main_randomized_publicCoin`, `thm_main_randomized_privateCoin`)**: via
   Yao's minimax principle (`Cslib.Communication.PublicCoin.Solves.exists_distributionalError_le`),
   any `(k - 1)`-round public-coin or private-coin randomized protocol solving `pointerChase k`
   with worst-case error `≤ 1 / 3` has communication cost `≥ (1 / 2560) * (n / k + k)`.
4. **Two-round upper bound & joint non-vacuity witnesses (`twoRoundChaseProtocol`,
   `exists_two_round_protocol_cc_independent_of_k`, `nonvacuity_thm_main_distributional`,
   `nonvacuity_thm_main_randomized`)**: explicit `2`-round zero-error protocol of depth
   `n * max (Nat.clog 2 n) 1 + 1` witnessing both why `roundComplexity Π ≤ k - 1` omits `+ k` when
   `k ≫ n log n` and that all hypotheses of Theorem 1.2 and Corollary 1.3 are jointly satisfiable
   on `n = 16, k = 3` (and every `n ≥ 2, k ≥ 3`).
-/

public section

namespace Papers.arxiv_2411_10996

open Cslib.Communication Finset PaperLib

/-! ### 1. Exact-Round and Padded Distributional Lower Bounds (`n ≥ 16, k ≥ 2`) -/

/-- Core lower bound (`Proof.tex:330-344`): for `n ≥ 16, k ≥ 2`, any Alice-first deterministic
protocol `Π` satisfying `HasExactRoundsEveryPath (k - 1) true Π` with `protocolAccuracy k Π ≥ 2 / 3`
has `commComplexity Π ≥ (1 / 640) * (n / (k - 1))`. -/
theorem cc_ge_of_exactRounds_accuracy {n : ℕ} [NeZero n] (hn : 16 ≤ n) {k : ℕ} (hk : 2 ≤ k)
    {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot)
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (k - 1) true prot)
    (hacc : 2 / 3 ≤ protocolAccuracy k prot) :
    (1 / 640 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (commComplexity prot : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hlem_acc := lem_accuracy hn2 hk1 hA hex
  have hlem_fs := (rem_fixed_size_gammaParam hn2 prot).2
  have hneg := rpow_neg_gammaParam_le hn2
  -- Bound the parity term `⌊(n + 1) / 2⌋ * n ^ (-gammaParam n) ≤ 243 / 400` for `n ≥ 16`:
  have hhalf_le : (((n + 1) / 2 : ℕ) : ℝ) ≤ (9 / 16 : ℝ) * n := by
    have hnat : 16 * ((n + 1) / 2) ≤ 9 * n := by omega
    have hreal : (16 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hterm1 : (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n) ≤ 243 / 400 := by
    calc (((n + 1) / 2 : ℕ) : ℝ) * (n : ℝ) ^ (-gammaParam n)
        ≤ ((9 / 16 : ℝ) * n) * ((27 / 25 : ℝ) / n) :=
          mul_le_mul hhalf_le hneg (by positivity) (by positivity)
      _ = 243 / 400 := by field_simp; norm_num
  -- Bound the bad-event term:
  have hterm2 : (n : ℝ) ^ (-gammaParam n) * ((k - 1 : ℕ) : ℝ) *
        avgFixedSize (gammaParam n) prot ≤
      (189 / 5 : ℝ) * (((k - 1 : ℕ) : ℝ) / n) * (commComplexity prot : ℝ) := by
    have hfs_nonneg : 0 ≤ avgFixedSize (gammaParam n) prot := by
      rw [avgFixedSize_eq_sum]
      refine div_nonneg (List.sum_nonneg ?_) (by positivity)
      intro x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      positivity
    calc (n : ℝ) ^ (-gammaParam n) * ((k - 1 : ℕ) : ℝ) * avgFixedSize (gammaParam n) prot
        ≤ ((27 / 25 : ℝ) / n) * ((k - 1 : ℕ) : ℝ) * (35 * (commComplexity prot : ℝ)) := by
          have hm1 : (n : ℝ) ^ (-gammaParam n) * ((k - 1 : ℕ) : ℝ) ≤
              ((27 / 25 : ℝ) / n) * ((k - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hneg hk1_pos.le
          exact mul_le_mul hm1 hlem_fs hfs_nonneg (by positivity)
      _ = (189 / 5 : ℝ) * (((k - 1 : ℕ) : ℝ) / n) * (commComplexity prot : ℝ) := by ring
  have hcomb : (71 / 1200 : ℝ) ≤
      (189 / 5 : ℝ) * (((k - 1 : ℕ) : ℝ) / n) * (commComplexity prot : ℝ) := by
    linarith
  -- Multiply both sides by `(5 / 189) * (n / (k - 1)) > 0`:
  have hmult_pos : (0 : ℝ) < (5 / 189 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ)) := by positivity
  have hm := mul_le_mul_of_nonneg_left hcomb hmult_pos.le
  have hrhs : ((5 / 189 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ))) *
      ((189 / 5 : ℝ) * (((k - 1 : ℕ) : ℝ) / n) * (commComplexity prot : ℝ)) =
      (commComplexity prot : ℝ) := by
    field_simp
  rw [hrhs] at hm
  have hlhs : (1 / 640 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
      ((5 / 189 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ))) * (71 / 1200 : ℝ) := by
    have hfrac : (1 / 640 : ℝ) ≤ (5 / 189 : ℝ) * (71 / 1200 : ℝ) := by norm_num
    calc (1 / 640 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ))
        ≤ ((5 / 189 : ℝ) * (71 / 1200 : ℝ)) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = ((5 / 189 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ))) * (71 / 1200 : ℝ) := by ring
  exact hlhs.trans hm

/-- Lower bound for protocols with **at most** `k - 1` rounds (`roundComplexity Π ≤ k - 1`):
for `n ≥ 16, k ≥ 2`, `(1 / 640) * (n / (k - 1)) ≤ commComplexity Π + (k - 1)`. -/
theorem cc_add_rounds_ge_of_roundComplexity_le {n : ℕ} [NeZero n] (hn : 16 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) {prot : Protocol (Func n) (Func n) Bool}
    (hR : roundComplexity prot ≤ k - 1) (hacc : 2 / 3 ≤ protocolAccuracy k prot) :
    (1 / 640 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
      (commComplexity prot : ℝ) + ((k - 1 : ℕ) : ℝ) := by
  let prot₀ := PaperLib.CommunicationComplexity.padToExactRounds (k - 1) true prot
  have hA₀ : StartsWithAlice prot₀ :=
    PaperLib.CommunicationComplexity.startsWithAlice_padToExactRounds (Or.inl (by omega))
  have hex₀ : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath (k - 1) true prot₀ :=
    PaperLib.CommunicationComplexity.hasExactRoundsEveryPath_padToExactRounds hR
  have hacc₀ : protocolAccuracy k prot₀ = protocolAccuracy k prot :=
    protocolAccuracy_congr k fun fA fB ↦
      PaperLib.CommunicationComplexity.run_padToExactRounds hR fA fB
  have hcc₀ := cc_ge_of_exactRounds_accuracy hn hk hA₀ hex₀ (hacc₀.symm ▸ hacc)
  have hdepth : (commComplexity prot₀ : ℝ) ≤ (commComplexity prot : ℝ) + ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast PaperLib.CommunicationComplexity.depth_padToExactRounds_le hR
  exact hcc₀.trans hdepth

/-! ### 2. Theorem 1.2 / Theorem 3.1 (`thm_main_distributional`) and Corollary 1.3 (`thm_main`) -/

/-- **Theorem 1.2 / Theorem 3.1 (`thm:main:distributional`, `Introduction.tex:48-55`,
`Proof.tex:2-8, 329-346`)**: for every `n ≥ 1`, `k ≥ 2`, and deterministic `(k - 1)`-round
Alice-first protocol `Π` achieving uniform accuracy at least `2 / 3` on `pointerChase k`,
`(1 / 2560) * (n / k + k) ≤ commComplexity Π` (i.e. `CC(Π) = Ω(n / k + k)`). -/
theorem thm_main_distributional {n : ℕ} [NeZero n] {k : ℕ} (hk : 2 ≤ k)
    {prot : Protocol (Func n) (Func n) Bool} (hA : StartsWithAlice prot)
    (hR : roundComplexity prot = k - 1) (hacc : 2 / 3 ≤ protocolAccuracy k prot) :
    (1 / 2560 : ℝ) * ((n : ℝ) / (k : ℝ) + (k : ℝ)) ≤ (commComplexity prot : ℝ) := by
  have hcc_ge_r : k - 1 ≤ commComplexity prot :=
    hR ▸ PaperLib.CommunicationComplexity.roundsFrom_le_depth hA
  have hk_bound : (k : ℝ) ≤ 2 * (commComplexity prot : ℝ) := by
    have hnat : k ≤ 2 * commComplexity prot := by omega
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < k := by positivity
  by_cases hn16 : 16 ≤ n
  · let prot₀ := PaperLib.CommunicationComplexity.padToExactRounds (k - 1) true prot
    have hA₀ : StartsWithAlice prot₀ :=
      PaperLib.CommunicationComplexity.startsWithAlice_padToExactRounds (Or.inl (by omega))
    have hex₀ := PaperLib.CommunicationComplexity.hasExactRoundsEveryPath_padToExactRounds hR.le
    have hacc₀ : protocolAccuracy k prot₀ = protocolAccuracy k prot :=
      protocolAccuracy_congr k fun fA fB ↦
        PaperLib.CommunicationComplexity.run_padToExactRounds hR.le fA fB
    have hcc₀ := cc_ge_of_exactRounds_accuracy hn16 hk hA₀ hex₀ (hacc₀.symm ▸ hacc)
    have h2mul : (commComplexity prot₀ : ℝ) ≤ 2 * (commComplexity prot : ℝ) := by
      exact_mod_cast PaperLib.CommunicationComplexity.depth_padToExactRounds_le_two_mul hA hR
    have hdiv_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        have : 0 < k - 1 := by omega
        exact_mod_cast this
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        have : k - 1 ≤ k := by omega
        exact_mod_cast this
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk1_pos hk1_le
    have hnk_bound : (1 / 1280 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (commComplexity prot : ℝ) := by
      have h1 : (1 / 640 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ 2 * (commComplexity prot : ℝ) :=
        (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)).trans (hcc₀.trans h2mul)
      linarith
    linarith
  · have hn15 : (n : ℝ) ≤ 15 := by
      have : n ≤ 15 := by omega
      exact_mod_cast this
    have hcc1 : (1 : ℝ) ≤ (commComplexity prot : ℝ) := by
      have : 1 ≤ commComplexity prot := by omega
      exact_mod_cast this
    have hnk_small : (n : ℝ) / (k : ℝ) ≤ (15 / 2 : ℝ) * (commComplexity prot : ℝ) := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : (n : ℝ) / (k : ℝ) ≤ 15 / 2 :=
        (div_le_div_of_nonneg_right hn15 hk_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk2)
      calc (n : ℝ) / (k : ℝ) ≤ 15 / 2 := h1
        _ ≤ (15 / 2 : ℝ) * (commComplexity prot : ℝ) := by linarith
    linarith

/-- **Corollary 1.3 (`thm:main`, `Introduction.tex:57-62`) — Public-Coin Randomized Protocols**:
for every `n ≥ 1`, `k ≥ 2`, and public-coin randomized protocol `μ` supported on `(k - 1)`-round
Alice-first deterministic protocols that solves `pointerChase k` on all inputs with worst-case
error at most `1 / 3` and tree depth bounded by `c : ℕ`,
`(1 / 2560) * (n / k + k) ≤ c`. -/
theorem thm_main_randomized_publicCoin {n : ℕ} [NeZero n] {k : ℕ} (hk : 2 ≤ k)
    {μ : PublicCoin (Func n) (Func n) Bool}
    (hrounds : ∀ prot ∈ μ.support, StartsWithAlice prot ∧ roundComplexity prot = k - 1)
    (hsolves : μ.Solves (1 / 3 : ℝ) (pointerChaseRel k) Set.univ Set.univ)
    {c : ℕ} (hdepth : μ.depth ≤ c) :
    (1 / 2560 : ℝ) * ((n : ℝ) / (k : ℝ) + (k : ℝ)) ≤ (c : ℝ) := by
  obtain ⟨prot, hprot_supp, herr⟩ :=
    hsolves.exists_distributionalError_le (uniformPairPMF n) (fun _ _ ↦ ⟨trivial, trivial⟩)
  obtain ⟨hA, hR⟩ := hrounds prot hprot_supp
  have hsum := protocolAccuracy_add_distributionalError k prot
  have hacc : 2 / 3 ≤ protocolAccuracy k prot := by linarith
  have hdet := thm_main_distributional hk hA hR hacc
  have hprot_le : (prot.depth : ℕ∞) ≤ c := (PublicCoin.depth_le_depth hprot_supp).trans hdepth
  have hprot_nat : prot.depth ≤ c := WithTop.coe_le_coe.mp hprot_le
  exact hdet.trans (by exact_mod_cast hprot_nat)

/-- `Protocol.comap` preserves `StartsWithAlice`. -/
private theorem startsWithAlice_comap {X' Y' X Y Z : Type*} (f : X' → X) (g : Y' → Y)
    {P : Protocol X Y Z} (hA : StartsWithAlice P) :
    StartsWithAlice (Protocol.comap f g P) := by
  cases P with
  | output _ => trivial
  | alice _ _ _ => trivial
  | bob _ _ _ => exact False.elim hA

/-- **Corollary 1.3 (`thm:main`, `Introduction.tex:57-62`) — Private-Coin Randomized Protocols**:
for every `n ≥ 1`, `k ≥ 2`, `a, b : ℕ`, and private-coin `(k - 1)`-round Alice-first protocol `P`
solving `pointerChase k` on all inputs with worst-case error at most `1 / 3`,
`(1 / 2560) * (n / k + k) ≤ commComplexity P`. -/
theorem thm_main_randomized_privateCoin {n : ℕ} [NeZero n] {k : ℕ} (hk : 2 ≤ k)
    {a b : ℕ} {P : PrivateCoin a b (Func n) (Func n) Bool}
    (hA : StartsWithAlice P) (hR : roundComplexity P = k - 1)
    (hsolves : P.Solves (1 / 3 : ℝ) (pointerChaseRel k) Set.univ Set.univ) :
    (1 / 2560 : ℝ) * ((n : ℝ) / (k : ℝ) + (k : ℝ)) ≤ (commComplexity P : ℝ) := by
  have hsupp : ∀ prot ∈ P.toPublicCoin.support,
      StartsWithAlice prot ∧ roundComplexity prot = k - 1 := by
    intro prot hprot
    dsimp only [PrivateCoin.toPublicCoin] at hprot
    simp only [PMF.mem_support_map_iff] at hprot
    obtain ⟨r, _, rfl⟩ := hprot
    refine ⟨startsWithAlice_comap _ _ hA, ?_⟩
    rw [PrivateCoin.fix, roundComplexity_comap]
    exact hR
  exact thm_main_randomized_publicCoin hk hsupp hsolves.toPublicCoin P.depth_toPublicCoin_le

/-- Public-coin randomized lower bound for protocols with **at most** `k - 1` rounds (`n ≥ 16,
k ≥ 2`): `(1 / 640) * (n / (k - 1)) ≤ c + (k - 1)`. -/
theorem publicCoin_cc_add_rounds_ge_of_roundComplexity_le {n : ℕ} [NeZero n] (hn : 16 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) {μ : PublicCoin (Func n) (Func n) Bool}
    (hrounds : ∀ prot ∈ μ.support, roundComplexity prot ≤ k - 1)
    (hsolves : μ.Solves (1 / 3 : ℝ) (pointerChaseRel k) Set.univ Set.univ)
    {c : ℕ} (hdepth : μ.depth ≤ c) :
    (1 / 640 : ℝ) * ((n : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (c : ℝ) + ((k - 1 : ℕ) : ℝ) := by
  obtain ⟨prot, hprot_supp, herr⟩ :=
    hsolves.exists_distributionalError_le (uniformPairPMF n) (fun _ _ ↦ ⟨trivial, trivial⟩)
  have hR := hrounds prot hprot_supp
  have hsum := protocolAccuracy_add_distributionalError k prot
  have hacc : 2 / 3 ≤ protocolAccuracy k prot := by linarith
  have hdet := cc_add_rounds_ge_of_roundComplexity_le hn hk hR hacc
  have hprot_nat : prot.depth ≤ c :=
    WithTop.coe_le_coe.mp ((PublicCoin.depth_le_depth hprot_supp).trans hdepth)
  have hcast : (commComplexity prot : ℝ) ≤ (c : ℝ) := by exact_mod_cast hprot_nat
  linarith

/-! ### 3. Explicit Two-Round Zero-Error Protocol and Joint Non-Vacuity Witnesses -/

/-- Sends a bounded natural number `val x < 2 ^ B` from Alice to Bob in `B` bits (least
significant bit first) and continues with `cont (val x)`. -/
def aliceSendBits {X Y Z : Type*} :
    (B : ℕ) → (X → ℕ) → (ℕ → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont 0
  | b + 1, val, cont =>
    .alice (fun x ↦ decide (val x % 2 = 1))
      (aliceSendBits b (fun x ↦ val x / 2) (fun acc ↦ cont (2 * acc)))
      (aliceSendBits b (fun x ↦ val x / 2) (fun acc ↦ cont (2 * acc + 1)))

private theorem run_aliceSendBits {X Y Z : Type*} :
    ∀ (B : ℕ) (val : X → ℕ) (cont : ℕ → Protocol X Y Z) (x : X) (y : Y),
      val x < 2 ^ B →
      (aliceSendBits B val cont).run x y = (cont (val x)).run x y
  | 0, val, cont, x, y, hlt => by
    have hv0 : val x = 0 := by rw [pow_zero] at hlt; omega
    rw [hv0]; rfl
  | b + 1, val, cont, x, y, hlt => by
    have hdiv : val x / 2 < 2 ^ b := by
      rw [pow_succ] at hlt; omega
    simp only [aliceSendBits, Protocol.run_alice]
    by_cases hodd : val x % 2 = 1
    · simp only [hodd, decide_true, Bool.cond_true,
        run_aliceSendBits b (fun x' ↦ val x' / 2) _ x y hdiv]
      have heq : 2 * (val x / 2) + 1 = val x := by omega
      rw [heq]
    · simp only [hodd, decide_false, Bool.cond_false,
        run_aliceSendBits b (fun x' ↦ val x' / 2) _ x y hdiv]
      have heq : 2 * (val x / 2) = val x := by omega
      rw [heq]

private theorem depth_aliceSendBits_le {X Y Z : Type*} :
    ∀ (B : ℕ) (val : X → ℕ) (cont : ℕ → Protocol X Y Z) (d : ℕ),
      (∀ acc, (cont acc).depth ≤ d) →
      (aliceSendBits B val cont).depth ≤ B + d
  | 0, _, cont, d, hd => by simpa [aliceSendBits] using hd 0
  | b + 1, val, cont, d, hd => by
    simp only [aliceSendBits, Protocol.depth_alice]
    have h0 := depth_aliceSendBits_le b (fun x ↦ val x / 2) (fun acc ↦ cont (2 * acc)) d
      (fun acc ↦ hd (2 * acc))
    have h1 := depth_aliceSendBits_le b (fun x ↦ val x / 2) (fun acc ↦ cont (2 * acc + 1)) d
      (fun acc ↦ hd (2 * acc + 1))
    omega

private theorem roundsFrom_true_aliceSendBits_eq {X Y Z : Type*} :
    ∀ (B : ℕ) (val : X → ℕ) (cont : ℕ → Protocol X Y Z) (R : ℕ),
      1 ≤ B → (∀ acc, isAliceNode (cont acc) = false ∧
        PaperLib.CommunicationComplexity.roundsFrom false (cont acc) = R ∧ 1 ≤ R) →
      isAliceNode (aliceSendBits B val cont) = true ∧
        PaperLib.CommunicationComplexity.roundsFrom true (aliceSendBits B val cont) = R + 1
  | 0, _, _, _, hB, _ => by omega
  | 1, val, cont, R, _, hcont => by
    refine ⟨rfl, ?_⟩
    change max (max
      (PaperLib.CommunicationComplexity.roundsFrom true (cont 0))
      (PaperLib.CommunicationComplexity.roundsFrom true (cont 1))) 1 = R + 1
    have hr : ∀ acc, PaperLib.CommunicationComplexity.roundsFrom true (cont acc) = R + 1 := by
      intro acc
      obtain ⟨hnonA, hrf, hR1⟩ := hcont acc
      cases hc : cont acc with
      | output _ => rw [hc] at hrf; simp at hrf; omega
      | alice _ _ _ => rw [hc] at hnonA; simp at hnonA
      | bob s q₀ q₁ =>
        rw [hc] at hrf
        change PaperLib.CommunicationComplexity.roundsFrom false (.bob s q₀ q₁) + 1 = R + 1
        rw [hrf]
    rw [hr 0, hr 1]
    omega
  | b + 2, val, cont, R, _, hcont => by
    have ih0 := roundsFrom_true_aliceSendBits_eq (b + 1) (fun x ↦ val x / 2)
      (fun acc ↦ cont (2 * acc)) R (by omega) (fun acc ↦ hcont (2 * acc))
    have ih1 := roundsFrom_true_aliceSendBits_eq (b + 1) (fun x ↦ val x / 2)
      (fun acc ↦ cont (2 * acc + 1)) R (by omega) (fun acc ↦ hcont (2 * acc + 1))
    refine ⟨rfl, ?_⟩
    change max (max
      (PaperLib.CommunicationComplexity.roundsFrom true
        (aliceSendBits (b + 1) (fun x ↦ val x / 2) (fun acc ↦ cont (2 * acc))))
      (PaperLib.CommunicationComplexity.roundsFrom true
        (aliceSendBits (b + 1) (fun x ↦ val x / 2) (fun acc ↦ cont (2 * acc + 1))))) 1 = R + 1
    rw [ih0.2, ih1.2]
    omega

/-- Sends the first `m` values of `f_A : Func n` (each in `B := max (Nat.clog 2 n) 1` bits) and
continues with `cont decoded_table`. -/
def aliceSendPrefix {n : ℕ} [NeZero n] (B : ℕ) :
    (m : ℕ) → m ≤ n → (Func n → Protocol (Func n) (Func n) Bool) →
      Protocol (Func n) (Func n) Bool
  | 0, _, cont => cont (fun _ ↦ 0)
  | m + 1, hm, cont =>
    aliceSendBits B (fun fA ↦ (fA ⟨m, hm⟩).val) fun v ↦
      let vFin : Fin n := if hv : v < n then ⟨v, hv⟩ else 0
      aliceSendPrefix B m (Nat.le_of_succ_le hm) fun tbl ↦
        cont (Function.update tbl ⟨m, hm⟩ vFin)

private theorem run_aliceSendPrefix {n : ℕ} [NeZero n] {B : ℕ} (hBn : n ≤ 2 ^ B) :
    ∀ (m : ℕ) (hm : m ≤ n) (cont : Func n → Protocol (Func n) (Func n) Bool)
      (fA fB : Func n),
      (aliceSendPrefix B m hm cont).run fA fB =
        (cont fun i ↦ if i.val < m then fA i else 0).run fA fB
  | 0, _, cont, fA, fB => by simp [aliceSendPrefix]
  | m + 1, hm, cont, fA, fB => by
    dsimp only [aliceSendPrefix]
    have hlt : (fA ⟨m, hm⟩).val < 2 ^ B := lt_of_lt_of_le (fA ⟨m, hm⟩).isLt hBn
    rw [run_aliceSendBits B _ _ fA fB hlt]
    have hv : (fA ⟨m, hm⟩).val < n := (fA ⟨m, hm⟩).isLt
    simp only [hv, ↓reduceDIte, Fin.eta]
    rw [run_aliceSendPrefix hBn m (Nat.le_of_succ_le hm) _ fA fB]
    congr 2
    ext i
    by_cases him : i.val = m
    · have hi_eq : i = ⟨m, hm⟩ := Fin.ext him
      subst hi_eq
      simp
    · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ him (congrArg Fin.val h)
      by_cases hlt_m : i.val < m
      · have hlt_succ : i.val < m + 1 := by omega
        simp [Function.update, hne, hlt_m, hlt_succ]
      · have hnot_succ : ¬ i.val < m + 1 := by omega
        simp [Function.update, hne, hlt_m, hnot_succ]

private theorem depth_aliceSendPrefix_le {n : ℕ} [NeZero n] (B : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (cont : Func n → Protocol (Func n) (Func n) Bool) (d : ℕ),
      (∀ tbl, (cont tbl).depth ≤ d) →
      (aliceSendPrefix B m hm cont).depth ≤ m * B + d
  | 0, _, cont, d, hd => by simpa [aliceSendPrefix] using hd _
  | m + 1, hm, cont, d, hd => by
    dsimp only [aliceSendPrefix]
    let nextCont (v : ℕ) : Protocol (Func n) (Func n) Bool :=
      let vFin : Fin n := if hv : v < n then ⟨v, hv⟩ else 0
      aliceSendPrefix B m (Nat.le_of_succ_le hm) fun tbl ↦
        cont (Function.update tbl ⟨m, hm⟩ vFin)
    have hstep : (aliceSendBits B (fun fA ↦ (fA ⟨m, hm⟩).val) nextCont).depth ≤
        B + (m * B + d) :=
      depth_aliceSendBits_le B (fun fA ↦ (fA ⟨m, hm⟩).val) nextCont (m * B + d) fun v ↦
        depth_aliceSendPrefix_le B m (Nat.le_of_succ_le hm) _ d fun tbl ↦ hd _
    have hring : B + (m * B + d) = (m + 1) * B + d := by ring
    exact hstep.trans_eq hring

private theorem roundsFrom_aliceSendPrefix {n : ℕ} [NeZero n] {B : ℕ} (hB1 : 1 ≤ B) :
    ∀ (m : ℕ) (hm : m ≤ n), 1 ≤ m →
      ∀ (cont : Func n → Protocol (Func n) (Func n) Bool),
      (∀ tbl, isAliceNode (cont tbl) = false ∧
        PaperLib.CommunicationComplexity.roundsFrom false (cont tbl) = 1) →
      StartsWithAlice (aliceSendPrefix B m hm cont) ∧
        roundComplexity (aliceSendPrefix B m hm cont) = 2
  | 0, _, hm1, _, _ => by omega
  | 1, hm, _, cont, hcont => by
    dsimp only [aliceSendPrefix]
    obtain ⟨_, hr⟩ := roundsFrom_true_aliceSendBits_eq B (fun fA ↦ (fA ⟨0, hm⟩).val)
      (fun v ↦ cont (Function.update (fun _ ↦ 0) ⟨0, hm⟩
        (if hv : v < n then ⟨v, hv⟩ else 0))) 1 hB1
      (fun v ↦ ⟨(hcont _).1, (hcont _).2, le_rfl⟩)
    refine ⟨?_, hr⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    trivial
  | m + 2, hm, _, cont, hcont => by
    have ih : ∀ tbl₀ : Func n → Protocol (Func n) (Func n) Bool,
        (∀ tbl, isAliceNode (tbl₀ tbl) = false ∧
          PaperLib.CommunicationComplexity.roundsFrom false (tbl₀ tbl) = 1) →
        isAliceNode (aliceSendPrefix B (m + 1) (Nat.le_of_succ_le hm) tbl₀) = true ∧
          PaperLib.CommunicationComplexity.roundsFrom true
            (aliceSendPrefix B (m + 1) (Nat.le_of_succ_le hm) tbl₀) = 2 := by
      intro tbl₀ htbl₀
      obtain ⟨_, hr⟩ := roundsFrom_aliceSendPrefix hB1 (m + 1) (Nat.le_of_succ_le hm)
        (by omega) tbl₀ htbl₀
      refine ⟨?_, hr⟩
      obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
      rfl
    have halice_chain : ∀ (c : ℕ) (val : Func n → ℕ)
        (k : ℕ → Protocol (Func n) (Func n) Bool),
        1 ≤ c →
        (∀ acc, isAliceNode (k acc) = true ∧
          PaperLib.CommunicationComplexity.roundsFrom true (k acc) = 2) →
        isAliceNode (aliceSendBits c val k) = true ∧
          PaperLib.CommunicationComplexity.roundsFrom true (aliceSendBits c val k) = 2 := by
      intro c
      induction c with
      | zero => intro _ _ hc; omega
      | succ c ihc =>
        intro val k _ hk
        cases c with
        | zero =>
          refine ⟨rfl, ?_⟩
          change max (max
            (PaperLib.CommunicationComplexity.roundsFrom true (k 0))
            (PaperLib.CommunicationComplexity.roundsFrom true (k 1))) 1 = 2
          rw [(hk 0).2, (hk 1).2]; omega
        | succ c' =>
          have h0 := ihc (fun x ↦ val x / 2) (fun acc ↦ k (2 * acc)) (by omega)
            (fun acc ↦ hk (2 * acc))
          have h1 := ihc (fun x ↦ val x / 2) (fun acc ↦ k (2 * acc + 1)) (by omega)
            (fun acc ↦ hk (2 * acc + 1))
          refine ⟨rfl, ?_⟩
          change max (max
            (PaperLib.CommunicationComplexity.roundsFrom true
              (aliceSendBits (c' + 1) (fun x ↦ val x / 2) (fun acc ↦ k (2 * acc))))
            (PaperLib.CommunicationComplexity.roundsFrom true
              (aliceSendBits (c' + 1) (fun x ↦ val x / 2) (fun acc ↦ k (2 * acc + 1))))) 1 = 2
          rw [h0.2, h1.2]; omega
    let nextCont (v : ℕ) : Protocol (Func n) (Func n) Bool :=
      let vFin : Fin n := if hv : v < n then ⟨v, hv⟩ else 0
      aliceSendPrefix B (m + 1) (Nat.le_of_succ_le hm) fun tbl ↦
        cont (Function.update tbl ⟨m + 1, hm⟩ vFin)
    change StartsWithAlice (aliceSendBits B (fun fA ↦ (fA ⟨m + 1, hm⟩).val) nextCont) ∧
      PaperLib.CommunicationComplexity.roundsFrom true
        (aliceSendBits B (fun fA ↦ (fA ⟨m + 1, hm⟩).val) nextCont) = 2
    obtain ⟨_, hr⟩ := halice_chain B (fun fA ↦ (fA ⟨m + 1, hm⟩).val) nextCont hB1
      (fun v ↦ ih _ fun tbl ↦ hcont _)
    refine ⟨?_, hr⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    trivial

/-- Canonical `2`-round zero-error deterministic protocol for `pointerChase k`: Alice sends her
entire table `f_A : Func n` in `n * max (Nat.clog 2 n) 1` bits in Round 1, and Bob responds with the
single bit `pointerChase k f_A f_B` in Round 2. -/
def twoRoundChaseProtocol (n k : ℕ) [NeZero n] : Protocol (Func n) (Func n) Bool :=
  aliceSendPrefix (max (Nat.clog 2 n) 1) n le_rfl fun tbl ↦
    .bob (fun fB ↦ pointerChase k tbl fB) (.output false) (.output true)

theorem run_twoRoundChaseProtocol {n : ℕ} [NeZero n] (k : ℕ) (fA fB : Func n) :
    (twoRoundChaseProtocol n k).run fA fB = pointerChase k fA fB := by
  dsimp only [twoRoundChaseProtocol]
  have hBn : n ≤ 2 ^ max (Nat.clog 2 n) 1 :=
    (Nat.le_pow_clog one_lt_two n).trans
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  rw [run_aliceSendPrefix hBn n le_rfl _ fA fB]
  have htbl : (fun i : Fin n ↦ if i.val < n then fA i else 0) = fA := by
    ext i; simp [i.isLt]
  rw [htbl]
  simp only [Protocol.run_bob]
  cases pointerChase k fA fB <;> rfl

theorem accuracy_twoRoundChaseProtocol {n : ℕ} [NeZero n] (k : ℕ) :
    protocolAccuracy k (twoRoundChaseProtocol n k) = 1 :=
  protocolAccuracy_eq_one_of_forall k (run_twoRoundChaseProtocol k)

theorem rounds_and_depth_twoRoundChaseProtocol {n : ℕ} [NeZero n] (k : ℕ) :
    StartsWithAlice (twoRoundChaseProtocol n k) ∧
      roundComplexity (twoRoundChaseProtocol n k) = 2 ∧
      commComplexity (twoRoundChaseProtocol n k) ≤ n * max (Nat.clog 2 n) 1 + 1 := by
  have hn1 : 1 ≤ n := NeZero.pos n
  obtain ⟨hA, hR⟩ := roundsFrom_aliceSendPrefix (B := max (Nat.clog 2 n) 1) (le_max_right _ _)
    n le_rfl hn1 (fun tbl ↦ .bob (fun fB ↦ pointerChase k tbl fB) (.output false) (.output true))
    (fun _ ↦ ⟨rfl, rfl⟩)
  have hd := depth_aliceSendPrefix_le (max (Nat.clog 2 n) 1) n le_rfl
    (fun tbl ↦ .bob (fun fB ↦ pointerChase k tbl fB) (.output false) (.output true)) 1
    (fun _ ↦ by simp)
  exact ⟨hA, hR, hd⟩

/-- **Exact-vs-at-most round complexity witness**: for any `n ≥ 1`, there is a `2`-round Alice-first
protocol (`roundComplexity Π = 2 ≤ k - 1` for all `k ≥ 3`) achieving accuracy `1` whose
communication complexity `≤ n * max (Nat.clog 2 n) 1 + 1` is independent of `k`, showing that
Theorem 1.2's `+ k` term requires `Preliminaries.tex:83-85`'s exact `roundComplexity Π = k - 1`
definition rather than `roundComplexity Π ≤ k - 1`. -/
theorem exists_two_round_protocol_cc_independent_of_k (n : ℕ) [NeZero n] :
    ∃ C : ℕ, ∀ k : ℕ, 3 ≤ k →
      ∃ prot : Protocol (Func n) (Func n) Bool,
        StartsWithAlice prot ∧ roundComplexity prot ≤ k - 1 ∧
        protocolAccuracy k prot = 1 ∧ commComplexity prot ≤ C := by
  refine ⟨n * max (Nat.clog 2 n) 1 + 1, fun k hk ↦ ⟨twoRoundChaseProtocol n k, ?_⟩⟩
  obtain ⟨hA, hR, hd⟩ := rounds_and_depth_twoRoundChaseProtocol k (n := n)
  exact ⟨hA, by omega, accuracy_twoRoundChaseProtocol k, hd⟩

/-- Helper: on an active round `HasExactRoundsIn true r turn u`,
`max (roundsFrom turn u) 1 = r + 1`. -/
private theorem max_roundsFrom_eq_of_hasExactRoundsIn {X Y Z : Type*} :
    ∀ (u : Protocol X Y Z) (r : ℕ) (turn : Bool),
      PaperLib.CommunicationComplexity.HasExactRoundsIn true r turn u →
      max (PaperLib.CommunicationComplexity.roundsFrom turn u) 1 = r + 1
  | .output _, 0, _, _ => rfl
  | .output _, _ + 1, _, h => False.elim h
  | .alice _ p₀ p₁, r, true, h => by
    obtain ⟨h₀, h₁⟩ : PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₀ ∧
        PaperLib.CommunicationComplexity.HasExactRoundsIn true r true p₁ := by
      cases r <;> exact h
    have ih₀ := max_roundsFrom_eq_of_hasExactRoundsIn p₀ r true h₀
    have ih₁ := max_roundsFrom_eq_of_hasExactRoundsIn p₁ r true h₁
    change max (max (max (PaperLib.CommunicationComplexity.roundsFrom true p₀)
      (PaperLib.CommunicationComplexity.roundsFrom true p₁)) 1) 1 = r + 1
    omega
  | .alice _ _ _, 0, false, h => False.elim h
  | .alice _ p₀ p₁, m + 1, false, ⟨h₀, h₁⟩ => by
    have ih₀ := max_roundsFrom_eq_of_hasExactRoundsIn p₀ m true h₀
    have ih₁ := max_roundsFrom_eq_of_hasExactRoundsIn p₁ m true h₁
    change max (max (max (PaperLib.CommunicationComplexity.roundsFrom true p₀)
      (PaperLib.CommunicationComplexity.roundsFrom true p₁)) 1 + 1) 1 = m + 1 + 1
    omega
  | .bob _ p₀ p₁, r, false, h => by
    obtain ⟨h₀, h₁⟩ : PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₀ ∧
        PaperLib.CommunicationComplexity.HasExactRoundsIn true r false p₁ := by
      cases r <;> exact h
    have ih₀ := max_roundsFrom_eq_of_hasExactRoundsIn p₀ r false h₀
    have ih₁ := max_roundsFrom_eq_of_hasExactRoundsIn p₁ r false h₁
    change max (max (max (PaperLib.CommunicationComplexity.roundsFrom false p₀)
      (PaperLib.CommunicationComplexity.roundsFrom false p₁)) 1) 1 = r + 1
    omega
  | .bob _ _ _, 0, true, h => False.elim h
  | .bob _ p₀ p₁, m + 1, true, ⟨h₀, h₁⟩ => by
    have ih₀ := max_roundsFrom_eq_of_hasExactRoundsIn p₀ m false h₀
    have ih₁ := max_roundsFrom_eq_of_hasExactRoundsIn p₁ m false h₁
    change max (max (max (PaperLib.CommunicationComplexity.roundsFrom false p₀)
      (PaperLib.CommunicationComplexity.roundsFrom false p₁)) 1 + 1) 1 = m + 1 + 1
    omega

/-- Any protocol satisfying `HasExactRoundsEveryPath R turn u` has exact `roundsFrom turn u = R`. -/
theorem roundsFrom_eq_of_hasExactRoundsEveryPath {X Y Z : Type*} {R : ℕ} {turn : Bool}
    {u : Protocol X Y Z}
    (hex : PaperLib.CommunicationComplexity.HasExactRoundsEveryPath R turn u) :
    PaperLib.CommunicationComplexity.roundsFrom turn u = R := by
  cases R with
  | zero =>
    cases u with
    | output _ => rfl
    | alice _ _ _ => cases hex
    | bob _ _ _ => cases hex
  | succ r =>
    cases turn with
    | true =>
      cases u with
      | output _ => cases hex
      | bob _ _ _ => cases hex
      | alice _ p₀ p₁ =>
        have ih₀ := max_roundsFrom_eq_of_hasExactRoundsIn p₀ r true hex.1
        have ih₁ := max_roundsFrom_eq_of_hasExactRoundsIn p₁ r true hex.2
        change max (max (PaperLib.CommunicationComplexity.roundsFrom true p₀)
          (PaperLib.CommunicationComplexity.roundsFrom true p₁)) 1 = r + 1
        omega
    | false =>
      cases u with
      | output _ => cases hex
      | alice _ _ _ => cases hex
      | bob _ p₀ p₁ =>
        have ih₀ := max_roundsFrom_eq_of_hasExactRoundsIn p₀ r false hex.1
        have ih₁ := max_roundsFrom_eq_of_hasExactRoundsIn p₁ r false hex.2
        change max (max (PaperLib.CommunicationComplexity.roundsFrom false p₀)
          (PaperLib.CommunicationComplexity.roundsFrom false p₁)) 1 = r + 1
        omega

/-- **Unconditional Joint Non-Vacuity for Theorem 1.2 (`thm_main_distributional`)**: on the
intended domain `n = 16, k = 3` (and generally every `n ≥ 2, k ≥ 3`), there exists an explicit
Alice-first deterministic protocol with exact round complexity `k - 1` achieving uniform accuracy
`≥ 2 / 3` (`= 1`) on `pointerChase k`. -/
theorem nonvacuity_thm_main_distributional :
    (∀ (n k : ℕ) [NeZero n], 2 ≤ n → 3 ≤ k →
      ∃ prot : Protocol (Func n) (Func n) Bool,
        StartsWithAlice prot ∧ roundComplexity prot = k - 1 ∧ 2 / 3 ≤ protocolAccuracy k prot) ∧
    (∃ prot : Protocol (Func 16) (Func 16) Bool,
      StartsWithAlice prot ∧ roundComplexity prot = 3 - 1 ∧ 2 / 3 ≤ protocolAccuracy 3 prot) := by
  have hgen : ∀ (n k : ℕ) [NeZero n], 2 ≤ n → 3 ≤ k →
      ∃ prot : Protocol (Func n) (Func n) Bool,
        StartsWithAlice prot ∧ roundComplexity prot = k - 1 ∧ 2 / 3 ≤ protocolAccuracy k prot := by
    intro n k _ _ hk
    obtain ⟨_, hR2, _⟩ := rounds_and_depth_twoRoundChaseProtocol k (n := n)
    have hle : roundComplexity (twoRoundChaseProtocol n k) ≤ k - 1 := by omega
    let prot := PaperLib.CommunicationComplexity.padToExactRounds (k - 1) true
      (twoRoundChaseProtocol n k)
    have hA : StartsWithAlice prot :=
      PaperLib.CommunicationComplexity.startsWithAlice_padToExactRounds (Or.inl (by omega))
    have hex := PaperLib.CommunicationComplexity.hasExactRoundsEveryPath_padToExactRounds hle
    have hR : roundComplexity prot = k - 1 := roundsFrom_eq_of_hasExactRoundsEveryPath hex
    have hacc : protocolAccuracy k prot = 1 :=
      (protocolAccuracy_congr k fun fA fB ↦
        PaperLib.CommunicationComplexity.run_padToExactRounds hle fA fB).trans
        (accuracy_twoRoundChaseProtocol k (n := n))
    exact ⟨prot, hA, hR, by linarith⟩
  exact ⟨hgen, hgen 16 3 (by decide) (by decide)⟩

/-- **Unconditional Joint Non-Vacuity for Corollary 1.3 (`thm_main_randomized_publicCoin` and
`thm_main_randomized_privateCoin`)**: on `n = 16, k = 3`, there exist explicit `(3 - 1)`-round
public-coin and private-coin protocols solving `pointerChase 3` on all inputs with error `0 ≤ 1 / 3`
and finite communication cost. -/
theorem nonvacuity_thm_main_randomized :
    (∃ (μ : PublicCoin (Func 16) (Func 16) Bool) (c : ℕ),
      (∀ prot ∈ μ.support, StartsWithAlice prot ∧ roundComplexity prot = 3 - 1) ∧
      μ.Solves (1 / 3 : ℝ) (pointerChaseRel 3) Set.univ Set.univ ∧
      μ.depth ≤ c) ∧
    (∃ P : PrivateCoin 0 0 (Func 16) (Func 16) Bool,
      StartsWithAlice P ∧ roundComplexity P = 3 - 1 ∧
      P.Solves (1 / 3 : ℝ) (pointerChaseRel 3) Set.univ Set.univ) := by
  let prot := twoRoundChaseProtocol 16 3
  obtain ⟨hA, hR, _⟩ := rounds_and_depth_twoRoundChaseProtocol 3 (n := 16)
  have hsolves_det : prot.Solves (pointerChaseRel 3) Set.univ Set.univ := by
    intro fA _ fB _
    exact (run_twoRoundChaseProtocol 3 fA fB).symm
  refine ⟨⟨PMF.pure prot, prot.depth, ?_, PublicCoin.solves_pure hsolves_det (by norm_num),
    by simp⟩, ⟨prot.comap Prod.fst Prod.fst, startsWithAlice_comap _ _ hA, ?_,
    PrivateCoin.solves_comap hsolves_det (by norm_num)⟩⟩
  · intro Q hQ
    simp only [PMF.mem_support_pure_iff] at hQ
    rw [hQ]
    exact ⟨hA, hR⟩
  · rw [roundComplexity_comap]
    exact hR

end Papers.arxiv_2411_10996
