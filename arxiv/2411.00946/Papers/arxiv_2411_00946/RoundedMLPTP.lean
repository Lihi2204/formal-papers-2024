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

public import Papers.arxiv_2411_00946.HastadPCP
public import Papers.arxiv_2411_00946.QCPCPReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Shift Grid Rounding for Multilinear Polynomial Threshold Instances

Provides random-shift grid rounding (`card_badShift_le_one`, `natDiv_eq_floor_of_goodShift`,
`abs_floor_div_sub_le`), the polynomial-time rounded post-processor `buildRoundedMLPTP`, its
deterministic target `trueRoundedMLPTP`, and uniform enumeration / block-indexing utilities reused
in `QCPCPEquiv` (`prop:QCPCP_equiv`, `thm:1_ext`) and `PCPWithBQP` (`prop:alt_charac`).

## Main definitions

* `Papers.arxiv_2411_00946.buildRoundedMLPTP`: polynomial-time post-processor constructing a
  random-shift rounded `MLPTPInstance` from sparse-proof sample counts.
* `Papers.arxiv_2411_00946.trueRoundedMLPTP`: deterministic target `MLPTPInstance` determined
  solely by `(x, θ)` and the exact acceptance probabilities `pTrue`.

## Main results

* `Papers.arxiv_2411_00946.card_badShift_le_one`: at most one shift `θ ∈ Fin K` lands within
  `1 / (4 K)` of an integer for any real number `α`.
* `Papers.arxiv_2411_00946.natDiv_eq_floor_of_goodShift`: exact recovery of the deterministic
  floor `⌊B * pTrue + θ / K⌋₊` from empirical counts under a good shift `θ`.
* `Papers.arxiv_2411_00946.buildRoundedMLPTP_eq_trueRoundedMLPTP`: equality with the
  deterministic target instance on good shifts and accurate sample frequencies.
* `Papers.arxiv_2411_00946.abs_evalReal_trueRoundedMLPTP_sub_le`: uniform polynomial evaluation
  error `≤ M * 2 ^ (2 * q) / B` across all Boolean proofs.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Random-Shift Grid Rounding Lemmas -/

/-- For any `K > 0` and `α : ℝ`, at most one shift `θ : Fin K` places `α + θ / K` within
`1 / (4 K)` of an integer. -/
theorem card_badShift_le_one {K : ℕ} (hK : 0 < K) (α : ℝ)
    [DecidablePred fun θ : Fin K =>
      ∃ z : ℤ, |α + (θ.1 : ℝ) / (K : ℝ) - (z : ℝ)| ≤ 1 / (4 * (K : ℝ))] :
    (Finset.univ.filter fun θ : Fin K =>
      ∃ z : ℤ, |α + (θ.1 : ℝ) / (K : ℝ) - (z : ℝ)| ≤ 1 / (4 * (K : ℝ))).card ≤ 1 := by
  classical
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine Finset.card_le_one.mpr fun θ₁ h₁ θ₂ h₂ => ?_
  obtain ⟨z₁, hz₁⟩ := (Finset.mem_filter.mp h₁).2
  obtain ⟨z₂, hz₂⟩ := (Finset.mem_filter.mp h₂).2
  have hdiff : |((θ₁.1 : ℝ) - (θ₂.1 : ℝ)) / (K : ℝ) - ((z₁ : ℝ) - (z₂ : ℝ))| ≤
      1 / (2 * (K : ℝ)) := by
    have heq : ((θ₁.1 : ℝ) - (θ₂.1 : ℝ)) / (K : ℝ) - ((z₁ : ℝ) - (z₂ : ℝ)) =
        (α + (θ₁.1 : ℝ) / (K : ℝ) - (z₁ : ℝ)) - (α + (θ₂.1 : ℝ) / (K : ℝ) - (z₂ : ℝ)) := by
      ring
    rw [heq]
    calc |(α + (θ₁.1 : ℝ) / (K : ℝ) - (z₁ : ℝ)) - (α + (θ₂.1 : ℝ) / (K : ℝ) - (z₂ : ℝ))|
        ≤ |α + (θ₁.1 : ℝ) / (K : ℝ) - (z₁ : ℝ)| +
            |α + (θ₂.1 : ℝ) / (K : ℝ) - (z₂ : ℝ)| := abs_sub _ _
      _ ≤ 1 / (4 * (K : ℝ)) + 1 / (4 * (K : ℝ)) := add_le_add hz₁ hz₂
      _ = 1 / (2 * (K : ℝ)) := by ring
  let m : ℤ := (θ₁.1 : ℤ) - (θ₂.1 : ℤ) - (K : ℤ) * (z₁ - z₂)
  have hm_abs : |(m : ℝ)| ≤ 1 / 2 := by
    have hmul : (m : ℝ) =
        (K : ℝ) * (((θ₁.1 : ℝ) - (θ₂.1 : ℝ)) / (K : ℝ) - ((z₁ : ℝ) - (z₂ : ℝ))) := by
      dsimp only [m]
      push_cast
      field_simp
    rw [hmul, abs_mul, abs_of_pos hKR]
    calc (K : ℝ) * |((θ₁.1 : ℝ) - (θ₂.1 : ℝ)) / (K : ℝ) - ((z₁ : ℝ) - (z₂ : ℝ))|
        ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) := mul_le_mul_of_nonneg_left hdiff hKR.le
      _ = 1 / 2 := by field_simp
  have hm0 : m = 0 := by
    by_contra hne
    have hge1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
    have hge1R : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hge1
    linarith
  have heqZ : (θ₁.1 : ℤ) - (θ₂.1 : ℤ) = (K : ℤ) * (z₁ - z₂) := by
    dsimp only [m] at hm0; omega
  have hbd : |(θ₁.1 : ℤ) - (θ₂.1 : ℤ)| < (K : ℤ) := by
    rw [abs_lt]
    have h1 := θ₁.2
    have h2 := θ₂.2
    omega
  have hz0 : z₁ - z₂ = 0 := by
    by_contra hzne
    have habs : (1 : ℤ) ≤ |z₁ - z₂| := Int.one_le_abs hzne
    have hge : (K : ℤ) ≤ |(K : ℤ) * (z₁ - z₂)| := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast hK)]
      nlinarith
    rw [← heqZ] at hge
    omega
  rw [hz0, mul_zero] at heqZ
  exact Fin.ext (by omega)

/-- When `θ` is away from every rounding boundary for `B * pTrue` by more than `1 / (4 K)` and
`|cnt / T - pTrue| ≤ 1 / (4 K B)`, exact integer division `(K * B * cnt + θ * T) / (K * T)`
recovers the deterministic floor `⌊B * pTrue + θ / K⌋₊`. -/
theorem natDiv_eq_floor_of_goodShift {K B T : ℕ} (hK : 0 < K) (hB : 0 < B) (hT : 0 < T)
    {pTrue : ℝ} (hp0 : 0 ≤ pTrue) {θ : Fin K}
    (hgood : ∀ z : ℤ,
      1 / (4 * (K : ℝ)) < |(B : ℝ) * pTrue + (θ.1 : ℝ) / (K : ℝ) - (z : ℝ)|)
    {cnt : ℕ} (hclose : |(cnt : ℝ) / (T : ℝ) - pTrue| ≤ 1 / (4 * (K : ℝ) * (B : ℝ))) :
    (K * B * cnt + θ.1 * T) / (K * T) = ⌊(B : ℝ) * pTrue + (θ.1 : ℝ) / (K : ℝ)⌋₊ := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let x : ℝ := (B : ℝ) * pTrue + (θ.1 : ℝ) / (K : ℝ)
  let y : ℝ := (B : ℝ) * ((cnt : ℝ) / (T : ℝ)) + (θ.1 : ℝ) / (K : ℝ)
  have hx0 : 0 ≤ x := by positivity
  let n : ℕ := ⌊x⌋₊
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlo_gap : 1 / (4 * (K : ℝ)) < x - (n : ℝ) := by
    have h1 := hgood (n : ℤ)
    rw [Int.cast_natCast, abs_of_nonneg (by linarith)] at h1
    exact h1
  have hhi_gap : 1 / (4 * (K : ℝ)) < ((n : ℝ) + 1) - x := by
    have h1 := hgood ((n + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_sub_comm,
      abs_of_pos (by linarith)] at h1
    exact h1
  have hyx : |y - x| ≤ 1 / (4 * (K : ℝ)) := by
    have heq : y - x = (B : ℝ) * ((cnt : ℝ) / (T : ℝ) - pTrue) := by dsimp only [x, y]; ring
    rw [heq, abs_mul, abs_of_pos hBR]
    calc (B : ℝ) * |(cnt : ℝ) / (T : ℝ) - pTrue|
        ≤ (B : ℝ) * (1 / (4 * (K : ℝ) * (B : ℝ))) := mul_le_mul_of_nonneg_left hclose hBR.le
      _ = 1 / (4 * (K : ℝ)) := by field_simp
  have hyl : (n : ℝ) < y := by linarith [(abs_le.mp hyx).1]
  have hyu : y < (n : ℝ) + 1 := by linarith [(abs_le.mp hyx).2]
  have hy_eq : y = ((K * B * cnt + θ.1 * T : ℕ) : ℝ) / ((K * T : ℕ) : ℝ) := by
    dsimp only [y]
    push_cast
    field_simp
  rw [hy_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < ((K * T : ℕ) : ℝ))] at hyl
  rw [hy_eq, div_lt_iff₀ (by positivity : (0 : ℝ) < ((K * T : ℕ) : ℝ))] at hyu
  have hloN : n * (K * T) ≤ K * B * cnt + θ.1 * T := by
    have : ((n * (K * T) : ℕ) : ℝ) < ((K * B * cnt + θ.1 * T : ℕ) : ℝ) := by
      push_cast at hyl ⊢; linarith
    exact (Nat.cast_lt.mp this).le
  have hhiN : K * B * cnt + θ.1 * T < (n + 1) * (K * T) := by
    have : ((K * B * cnt + θ.1 * T : ℕ) : ℝ) < (((n + 1) * (K * T) : ℕ) : ℝ) := by
      push_cast at hyu ⊢; linarith
    exact Nat.cast_lt.mp this
  exact Nat.div_eq_of_lt_le hloN hhiN

/-- Rounding error of `⌊B * pTrue + θ / K⌋₊ / B` is at most `1 / B` for every shift `θ : Fin K`. -/
theorem abs_floor_div_sub_le {K B : ℕ} (hK : 0 < K) (hB : 0 < B) {pTrue : ℝ} (hp0 : 0 ≤ pTrue)
    (θ : Fin K) :
    |(⌊(B : ℝ) * pTrue + (θ.1 : ℝ) / (K : ℝ)⌋₊ : ℝ) / (B : ℝ) - pTrue| ≤ 1 / (B : ℝ) := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hθ0 : (0 : ℝ) ≤ (θ.1 : ℝ) / (K : ℝ) := by positivity
  have hθ1 : (θ.1 : ℝ) / (K : ℝ) < 1 := by
    rw [div_lt_one hKR]; exact_mod_cast θ.2
  have hle := Nat.floor_le (show 0 ≤ (B : ℝ) * pTrue + (θ.1 : ℝ) / (K : ℝ) by positivity)
  have hlt := Nat.lt_floor_add_one ((B : ℝ) * pTrue + (θ.1 : ℝ) / (K : ℝ))
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hBR]
    have : (-(1 / (B : ℝ)) + pTrue) * (B : ℝ) = (B : ℝ) * pTrue - 1 := by field_simp; ring
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hBR]
    have : (1 / (B : ℝ) + pTrue) * (B : ℝ) = (B : ℝ) * pTrue + 1 := by field_simp; ring
    linarith

/-! ### Rounded `MLPTPInstance` Construction and Deterministic Target -/

/-- Random-shift rounded `MLPTPInstance` reconstructed from sparse-proof empirical counts. -/
def buildRoundedMLPTP (d N B K T mNum mDen θ : ℕ) (samples : List Bool) : MLPTPInstance :=
  let Slist := subsetsUpTo d N
  let roundedCounts : List (List ℕ × ℕ) := Slist.zipIdx.map fun p =>
    let cnt := ((samples.drop (p.2 * T)).take T).countP (fun b => b)
    (p.1, (K * B * cnt + θ * T) / (K * T))
  let terms : List (List ℕ × ℤ) := Slist.map fun S =>
    let cHat : ℤ := (roundedCounts.map fun q =>
      if listSubsetBool q.1 S then (-1 : ℤ) ^ (S.length - q.1.length) * (q.2 : ℤ)
      else 0).sum
    (S, (mDen : ℤ) * cHat)
  { numVars := N
    gridDenom := B * mDen
    terms := terms
    thresholdNum := B * mNum }

/-- Deterministic target `MLPTPInstance` for a fixed shift `θ` and exact sparse-proof acceptance
probabilities `pTrue`. -/
noncomputable def trueRoundedMLPTP (d N B K mNum mDen θ : ℕ)
    (pTrue : Fin (subsetsUpTo d N).length → ℝ) : MLPTPInstance :=
  let Slist := subsetsUpTo d N
  let roundedCounts : List (List ℕ × ℕ) := Slist.zipIdx.map fun p =>
    let r : ℕ := if h : p.2 < Slist.length then
        ⌊(B : ℝ) * pTrue ⟨p.2, h⟩ + (θ : ℝ) / (K : ℝ)⌋₊
      else 0
    (p.1, r)
  let terms : List (List ℕ × ℤ) := Slist.map fun S =>
    let cHat : ℤ := (roundedCounts.map fun q =>
      if listSubsetBool q.1 S then (-1 : ℤ) ^ (S.length - q.1.length) * (q.2 : ℤ)
      else 0).sum
    (S, (mDen : ℤ) * cHat)
  { numVars := N
    gridDenom := B * mDen
    terms := terms
    thresholdNum := B * mNum }

theorem trueRoundedMLPTP_numVars (d N B K mNum mDen θ : ℕ)
    (pTrue : Fin (subsetsUpTo d N).length → ℝ) :
    (trueRoundedMLPTP d N B K mNum mDen θ pTrue).numVars = N := by rfl

theorem trueRoundedMLPTP_gridDenom (d N B K mNum mDen θ : ℕ)
    (pTrue : Fin (subsetsUpTo d N).length → ℝ) :
    (trueRoundedMLPTP d N B K mNum mDen θ pTrue).gridDenom = B * mDen := by rfl

theorem trueRoundedMLPTP_thresholdNum (d N B K mNum mDen θ : ℕ)
    (pTrue : Fin (subsetsUpTo d N).length → ℝ) :
    (trueRoundedMLPTP d N B K mNum mDen θ pTrue).thresholdNum = B * mNum := by rfl

/-- Polynomial-time computability of `listSubsetBool` on unary lists (local reuse). -/
private theorem computableInPolyTime_listSubsetBool' :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listSubsetBool p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) encBool := by
  simp_rw [listSubsetBool_eq_all]
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) ?_
  refine ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
  have ha : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary)
      encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary)
      encUnary :=
    ComputableInPolyTime.snd _ _
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' ha hb).prod (ComputableInPolyTime.unary_le' hb ha))

/-- Polynomial-time computability of `buildRoundedMLPTP` for any fixed degree `d`. -/
theorem computableInPolyTime_buildRoundedMLPTP {γ : Type} {encIn : γ ↪ List Bool} (d : ℕ)
    {N B K T mNum mDen θ : γ → ℕ} {samples : γ → List Bool}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hB : ComputableInPolyTime B encIn encNat)
    (hK : ComputableInPolyTime K encIn encNat)
    (hT : ComputableInPolyTime T encIn encUnary)
    (hmNum : ComputableInPolyTime mNum encIn encNat)
    (hmDen : ComputableInPolyTime mDen encIn encNat)
    (hθ : ComputableInPolyTime θ encIn encNat)
    (hsamp : ComputableInPolyTime samples encIn encBits) :
    ComputableInPolyTime
      (fun x => buildRoundedMLPTP d (N x) (B x) (K x) (T x) (mNum x) (mDen x) (θ x) (samples x))
      encIn encMLPTP := by
  have hSlist : ComputableInPolyTime (fun x => subsetsUpTo d (N x))
      encIn (encList (encList encUnary)) :=
    (computableInPolyTime_subsetsUpTo d).comp hN
  have hzip : ComputableInPolyTime (fun x => (subsetsUpTo d (N x)).zipIdx)
      encIn (encList (encPair (encList encUnary) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encUnary)).comp hSlist
  have hTb : ComputableInPolyTime T encIn encNat := ComputableInPolyTime.unary_to_binary.comp hT
  have hcounts : ComputableInPolyTime
      (fun x => (subsetsUpTo d (N x)).zipIdx.map fun p =>
        let cnt := (((samples x).drop (p.2 * T x)).take (T x)).countP (fun b => b)
        (p.1, (K x * B x * cnt + θ x * T x) / (K x * T x)))
      encIn (encList (encPair (encList encUnary) encNat)) := by
    refine ComputableInPolyTime.mapWithInput hzip ?_
    have hx : ComputableInPolyTime (fun q : γ × (List ℕ × ℕ) => q.1)
        (encPair encIn (encPair (encList encUnary) encUnary)) encIn :=
      ComputableInPolyTime.fst _ _
    have hS : ComputableInPolyTime (fun q : γ × (List ℕ × ℕ) => q.2.1)
        (encPair encIn (encPair (encList encUnary) encUnary)) (encList encUnary) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hidx : ComputableInPolyTime (fun q : γ × (List ℕ × ℕ) => q.2.2)
        (encPair encIn (encPair (encList encUnary) encUnary)) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hslice : ComputableInPolyTime
        (fun q : γ × (List ℕ × ℕ) => ((samples q.1).drop (q.2.2 * T q.1)).take (T q.1))
        (encPair encIn (encPair (encList encUnary) encUnary)) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hsamp.comp hx)
          (ComputableInPolyTime.unary_mul' hidx (hT.comp hx)))
        (hT.comp hx)
    have hcnt_u : ComputableInPolyTime
        (fun q : γ × (List ℕ × ℕ) =>
          (((samples q.1).drop (q.2.2 * T q.1)).take (T q.1)).countP (fun b => b))
        (encPair encIn (encPair (encList encUnary) encUnary)) encUnary :=
      ComputableInPolyTime.bitsCountPWithInput hslice (ComputableInPolyTime.snd _ _)
    have hcnt_b : ComputableInPolyTime
        (fun q : γ × (List ℕ × ℕ) =>
          (((samples q.1).drop (q.2.2 * T q.1)).take (T q.1)).countP (fun b => b))
        (encPair encIn (encPair (encList encUnary) encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hcnt_u
    have hnum := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (hK.comp hx) (hB.comp hx)) hcnt_b)
      (ComputableInPolyTime.binary_mul' (hθ.comp hx) (hTb.comp hx))
    have hden := ComputableInPolyTime.binary_mul' (hK.comp hx) (hTb.comp hx)
    exact hS.prod (ComputableInPolyTime.binary_div' hnum hden)
  have hterms : ComputableInPolyTime
      (fun x => (subsetsUpTo d (N x)).map fun S =>
        let roundedCounts := (subsetsUpTo d (N x)).zipIdx.map fun p =>
          let cnt := (((samples x).drop (p.2 * T x)).take (T x)).countP (fun b => b)
          (p.1, (K x * B x * cnt + θ x * T x) / (K x * T x))
        let cHat : ℤ := (roundedCounts.map fun q =>
          if listSubsetBool q.1 S then (-1 : ℤ) ^ (S.length - q.1.length) * (q.2 : ℤ)
          else 0).sum
        (S, (mDen x : ℤ) * cHat))
      encIn (encList (encPair (encList encNat) encIntBin)) := by
    refine ComputableInPolyTime.mapWithInput hSlist ?_
    have hx : ComputableInPolyTime (fun q : γ × List ℕ => q.1)
        (encPair encIn (encList encUnary)) encIn :=
      ComputableInPolyTime.fst _ _
    have hSu : ComputableInPolyTime (fun q : γ × List ℕ => q.2)
        (encPair encIn (encList encUnary)) (encList encUnary) :=
      ComputableInPolyTime.snd _ _
    have hSb : ComputableInPolyTime (fun q : γ × List ℕ => q.2)
        (encPair encIn (encList encUnary)) (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hSu).of_enc_eq fun q =>
        congrArg (encList encNat) (List.map_id q.2).symm
    have hsummands : ComputableInPolyTime
        (fun q : γ × List ℕ =>
          ((subsetsUpTo d (N q.1)).zipIdx.map fun p =>
            let cnt := (((samples q.1).drop (p.2 * T q.1)).take (T q.1)).countP (fun b => b)
            (p.1, (K q.1 * B q.1 * cnt + θ q.1 * T q.1) / (K q.1 * T q.1))).map
            fun r => if listSubsetBool r.1 q.2 then (-1 : ℤ) ^ (q.2.length - r.1.length) * (r.2 : ℤ)
              else 0)
        (encPair encIn (encList encUnary)) (encList encIntBin) := by
      refine ComputableInPolyTime.mapWithInput (hcounts.comp hx) ?_
      have hS2 : ComputableInPolyTime (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.1.2)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encNat))
          (encList encUnary) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hU2 : ComputableInPolyTime (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.2.1)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encNat))
          (encList encUnary) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hcnt2 : ComputableInPolyTime (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.2.2)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encNat))
          encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hcond : ComputableInPolyTime
          (fun w : (γ × List ℕ) × (List ℕ × ℕ) => listSubsetBool w.2.1 w.1.2)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encNat))
          encBool :=
        computableInPolyTime_listSubsetBool'.comp (hU2.prod hS2)
      have hdiff : ComputableInPolyTime
          (fun w : (γ × List ℕ) × (List ℕ × ℕ) => w.1.2.length - w.2.1.length)
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encNat))
          encUnary :=
        ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list encUnary).comp hS2)
          ((ComputableInPolyTime.length_list encUnary).comp hU2)
      have hval : ComputableInPolyTime
          (fun w : (γ × List ℕ) × (List ℕ × ℕ) =>
            (-1 : ℤ) ^ (w.1.2.length - w.2.1.length) * (w.2.2 : ℤ))
          (encPair (encPair encIn (encList encUnary)) (encPair (encList encUnary) encNat))
          encIntBin :=
        ComputableInPolyTime.intBin_mul'
          (ComputableInPolyTime.intBin_pow' (.const (-1 : ℤ)) hdiff)
          (ComputableInPolyTime.intBin_natCast.comp hcnt2)
      exact (hcond.ite' hval (.const 0)).of_enc_eq fun w => by
        cases listSubsetBool w.2.1 w.1.2 <;> rfl
    have hcHat := ComputableInPolyTime.intBin_sum.comp hsummands
    have hcoeff := ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_natCast.comp (hmDen.comp hx)) hcHat
    exact hSb.prod hcoeff
  have hgrid := ComputableInPolyTime.binary_mul' hB hmDen
  have hthresh := ComputableInPolyTime.binary_mul' hB hmNum
  exact encMLPTP_mk_polyTime hN hgrid hterms hthresh

private theorem slice_packSampleBits' {M T : ℕ} (bits : Fin M × Fin T → Bool) (i : Fin M) :
    ((packSampleBits bits).drop (i.1 * T)).take T =
      (List.finRange T).map fun r => bits (i, r) := by
  rw [packSampleBits_eq_flatMap]
  have hsplit : List.finRange M =
      (List.finRange M).take i.1 ++ i :: (List.finRange M).drop (i.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop i.1 (List.finRange M)]
    congr 1; rw [List.drop_eq_getElem_cons (by simp [i.2])]; simp
  have hpre_len : (((List.finRange M).take i.1).flatMap fun j =>
      (List.finRange T).map fun r => bits (j, r)).length = i.1 * T := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange M).take i.1).map fun j =>
        ((List.finRange T).map fun r => bits (j, r)).length) =
        ((List.finRange M).take i.1).map fun _ => T := List.map_congr_left fun _ _ => by simp
    rw [hmap, List.map_const', List.sum_replicate, List.length_take, List.length_finRange,
      Nat.min_eq_left i.2.le, smul_eq_mul]
  have hrow_len : ((List.finRange T).map fun r => bits (i, r)).length = T := by simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.drop_append,
    hpre_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le hpre_len.le, List.nil_append,
    List.take_append_of_le_length hrow_len.symm.le, List.take_of_length_le hrow_len.le]

private theorem countP_slice_packSampleBits' {M T : ℕ} (bits : Fin M × Fin T → Bool) (i : Fin M) :
    ((((packSampleBits bits).drop (i.1 * T)).take T).countP (fun b => b) : ℝ) =
      ∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0 := by
  rw [slice_packSampleBits']
  have haux : ∀ (l : List (Fin T)),
      ((l.map fun r => bits (i, r)).countP (fun b => b) : ℝ) =
        (l.map fun r => if bits (i, r) then (1 : ℝ) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.countP_cons, List.sum_cons]
      cases bits (i, a)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; rw [ih, add_comm]
  rw [haux]
  have hsum : ∀ (L : ℕ) (f : Fin L → ℝ), ((List.finRange L).map f).sum = ∑ j : Fin L, f j := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro f
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map,
        Function.comp_def, ih]
  exact hsum T _

/-- Under a good shift `θ` and `1 / (4 K B)`-accurate sample frequencies `bits`,
`buildRoundedMLPTP` coincides identically with `trueRoundedMLPTP`. -/
theorem buildRoundedMLPTP_eq_trueRoundedMLPTP {d N B K T mNum mDen : ℕ}
    (hK : 0 < K) (hB : 0 < B) (hT : 0 < T)
    (pTrue : Fin (subsetsUpTo d N).length → ℝ) (hp0 : ∀ i, 0 ≤ pTrue i)
    (θ : Fin K)
    (hgoodShift : ∀ i : Fin (subsetsUpTo d N).length, ∀ z : ℤ,
      1 / (4 * (K : ℝ)) < |(B : ℝ) * pTrue i + (θ.1 : ℝ) / (K : ℝ) - (z : ℝ)|)
    (bits : Fin (subsetsUpTo d N).length × Fin T → Bool)
    (hgoodBits : ∀ i : Fin (subsetsUpTo d N).length,
      |(∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0) / (T : ℝ) - pTrue i| ≤
        1 / (4 * (K : ℝ) * (B : ℝ))) :
    buildRoundedMLPTP d N B K T mNum mDen θ.1 (packSampleBits bits) =
      trueRoundedMLPTP d N B K mNum mDen θ.1 pTrue := by
  unfold buildRoundedMLPTP trueRoundedMLPTP
  dsimp only
  congr 1
  have hrc :
      ((subsetsUpTo d N).zipIdx.map fun p =>
        let cnt := (((packSampleBits bits).drop (p.2 * T)).take T).countP (fun b => b)
        (p.1, (K * B * cnt + θ.1 * T) / (K * T))) =
      ((subsetsUpTo d N).zipIdx.map fun p =>
        let r : ℕ := if h : p.2 < (subsetsUpTo d N).length then
            ⌊(B : ℝ) * pTrue ⟨p.2, h⟩ + (θ.1 : ℝ) / (K : ℝ)⌋₊
          else 0
        (p.1, r)) := by
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hidx, _⟩ := List.mem_zipIdx hp
    have hlt : p.2 < (subsetsUpTo d N).length := by omega
    let i : Fin (subsetsUpTo d N).length := ⟨p.2, hlt⟩
    have hcntR : ((((packSampleBits bits).drop (p.2 * T)).take T).countP (fun b => b) : ℝ) =
        ∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0 :=
      countP_slice_packSampleBits' bits i
    have hclose : (|((((packSampleBits bits).drop (p.2 * T)).take T).countP (fun b => b) : ℝ) /
        (T : ℝ) - pTrue i|) ≤ 1 / (4 * (K : ℝ) * (B : ℝ)) := by
      rw [hcntR]; exact hgoodBits i
    dsimp only
    rw [dite_eq_left hlt]
    congr 1
    exact natDiv_eq_floor_of_goodShift hK hB hT (hp0 i) (hgoodShift i) hclose
  rw [hrc]

/-- Uniform approximation error of `trueRoundedMLPTP` on every Boolean proof `y : Fin N → Bool`:
at most `M * 2 ^ (2 * q) / B` for every shift `θ : Fin K`. -/
theorem abs_evalReal_trueRoundedMLPTP_sub_le {V : UniformDualOracleCircuit} {q : ℕ}
    (hq : V.ProofQueryBound (fun _ => q)) (O : Set (List Bool)) (N B K mNum mDen : ℕ)
    (hK : 0 < K) (hB : 0 < B) (hmDen : 0 < mDen) (x : List Bool) (θ : Fin K)
    (y : Fin N → Bool) :
    let pTrue : Fin (subsetsUpTo (2 * q) N).length → ℝ := fun i =>
      V.acceptProb O (indicatorBits N ((subsetsUpTo (2 * q) N)[i.1]'i.2)) x
    |(trueRoundedMLPTP (2 * q) N B K mNum mDen θ.1 pTrue).evalReal (List.ofFn y) -
      V.acceptProb O (List.ofFn y) x| ≤
      ((subsetsUpTo (2 * q) N).length : ℝ) * (2 : ℝ) ^ (2 * q) / (B : ℝ) := by
  classical
  intro pTrue
  let d := 2 * q
  let Slist := subsetsUpTo d N
  let M := Slist.length
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hmDenR : (0 : ℝ) < mDen := Nat.cast_pos.mpr hmDen
  let pExact (U : Finset (Fin N)) : ℝ :=
    V.acceptProb O (List.ofFn fun j : Fin N => decide (j ∈ U)) x
  let pRnd (U : Finset (Fin N)) : ℝ :=
    if hU : #U ≤ d then
      let s := finsetToSortedList U
      have hs : s ∈ Slist := finsetToSortedList_mem_subsetsUpTo hU
      let idx : Fin M := ⟨Slist.idxOf s, List.idxOf_lt_length_iff.mpr hs⟩
      (⌊(B : ℝ) * pTrue idx + (θ.1 : ℝ) / (K : ℝ)⌋₊ : ℝ) / (B : ℝ)
    else 0
  have hp_close (U : Finset (Fin N)) (hU : #U ≤ d) : |pRnd U - pExact U| ≤ 1 / (B : ℝ) := by
    dsimp only [pRnd]
    rw [dite_eq_left hU]
    let s := finsetToSortedList U
    have hs : s ∈ Slist := finsetToSortedList_mem_subsetsUpTo hU
    let idx : Fin M := ⟨Slist.idxOf s, List.idxOf_lt_length_iff.mpr hs⟩
    have hidx_get : Slist[idx.1]'idx.2 = s := List.getElem_idxOf idx.2
    have hind : indicatorBits N (Slist[idx.1]'idx.2) =
        List.ofFn (fun j : Fin N => decide (j ∈ U)) := by
      rw [hidx_get]
      exact indicatorBits_eq_ofFn (mem_finsetToSortedList_fin U)
    have hpTrue_eq : pTrue idx = pExact U := by
      dsimp only [pTrue, pExact]
      rw [hind]
    rw [hpTrue_eq]
    exact abs_floor_div_sub_le hK hB (V.acceptProb_nonneg O _ x) θ
  let β := subsetMobius pExact
  let βRnd := subsetMobius pRnd
  have hV_eq : V.acceptProb O (List.ofFn y) x = multilinearEval d β y :=
    (acceptProb_eq_multilinearEval V hq O N x).1 y
  have hcard_listToFinset (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < N) :
      #(listToFinset N L) = L.length := by
    let emb : Fin L.length ↪ Fin N :=
      ⟨fun k => ⟨L[k.1]'k.2, hlt _ (List.getElem_mem k.2)⟩,
        fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val h))⟩
    have hEq : listToFinset N L = Finset.univ.map emb := by
      ext j
      simp only [mem_listToFinset, Finset.mem_map, Finset.mem_univ, true_and, emb]
      constructor
      · intro hj
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hj
        exact ⟨⟨k, hk⟩, Fin.ext hget⟩
      · rintro ⟨k, hk⟩
        rw [← congrArg Fin.val hk]
        exact List.getElem_mem k.2
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let counts : List (List ℕ × ℕ) := Slist.zipIdx.map fun p =>
    let r : ℕ := if h : p.2 < Slist.length then
        ⌊(B : ℝ) * pTrue ⟨p.2, h⟩ + (θ.1 : ℝ) / (K : ℝ)⌋₊
      else 0
    (p.1, r)
  have hzip_eq : Slist = (List.finRange M).map fun i => Slist[i.1]'i.2 := by
    apply List.ext_getElem (by simp [M, Slist])
    intro i hi₁ hi₂; simp [Slist]
  have hsum_fin : ∀ (L : ℕ) (f : Fin L → ℝ),
      ((List.finRange L).map f).sum = ∑ j : Fin L, f j := by
    intro L; induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro f
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map,
        Function.comp_def, ih]
  have hcHat_eq (S : List ℕ) (hS : S ∈ Slist) :
      (((counts.map fun r =>
          if listSubsetBool r.1 S then (-1 : ℤ) ^ (S.length - r.1.length) * (r.2 : ℤ)
          else 0).sum : ℤ) : ℝ) / (B : ℝ) = βRnd (listToFinset N S) := by
    obtain ⟨hSlen, hSpw, hSlt⟩ := mem_subsetsUpTo_iff.mp hS
    have hTS_card : #(listToFinset N S) = S.length :=
      hcard_listToFinset S (hSpw.imp ne_of_lt) hSlt
    have hzipIdx : Slist.zipIdx = (List.finRange M).map fun i : Fin M => (Slist[i.1]'i.2, i.1) := by
      apply List.ext_getElem (by simp [M])
      intro k hk₁ hk₂; simp
    have hcounts_eq : counts = (List.finRange M).map fun i : Fin M =>
        (Slist[i.1]'i.2, ⌊(B : ℝ) * pTrue i + (θ.1 : ℝ) / (K : ℝ)⌋₊) := by
      dsimp only [counts]
      rw [hzipIdx, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      have hi : i.1 < Slist.length := i.2
      simp only [Function.comp_apply, hi, ↓reduceDIte]
      rfl
    rw [hcounts_eq, List.map_map, Int.cast_list_sum, List.map_map, hsum_fin, Finset.sum_div]
    simp only [βRnd, subsetMobius, zsmul_eq_mul]
    have hsplit_if :
        (∑ j : Fin M,
          ((Int.cast ∘
            (fun r : List ℕ × ℕ =>
              if listSubsetBool r.1 S = true then (-1 : ℤ) ^ (S.length - r.1.length) * (r.2 : ℤ)
              else 0) ∘
            fun i : Fin M =>
              (Slist[i.1]'i.2, ⌊(B : ℝ) * pTrue i + (θ.1 : ℝ) / (K : ℝ)⌋₊)) j) / (B : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => listSubsetBool (Slist[i.1]'i.2) S = true),
          ((((-1 : ℤ) ^ (S.length - (Slist[i.1]'i.2).length) *
            (⌊(B : ℝ) * pTrue i + (θ.1 : ℝ) / (K : ℝ)⌋₊ : ℤ)) : ℤ) : ℝ) / (B : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply]
      split_ifs <;> simp
    rw [hsplit_if]
    refine Finset.sum_bij (fun i _ => listToFinset N (Slist[i.1]'i.2)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_powerset]
      intro j hj
      simp only [mem_listToFinset] at hj ⊢
      exact (listSubsetBool_eq_true_iff _ _).mp hi.2 j.1 hj
    · intro i₁ _ i₂ _ heq
      obtain ⟨_, hpw₁, hlt₁⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₁.2)
      obtain ⟨_, hpw₂, hlt₂⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₂.2)
      have hs_eq : Slist[i₁.1]'i₁.2 = Slist[i₂.1]'i₂.2 := by
        rw [← finsetToSortedList_listToFinset hpw₁ hlt₁,
          ← finsetToSortedList_listToFinset hpw₂ hlt₂, heq]
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_subsetsUpTo d N)).mp hs_eq)
    · intro U hU
      have hUS : U ⊆ listToFinset N S := Finset.mem_powerset.mp hU
      have hUle : #U ≤ d := (Finset.card_le_card hUS).trans (by rw [hTS_card]; exact hSlen)
      have hUmem : finsetToSortedList U ∈ Slist := finsetToSortedList_mem_subsetsUpTo hUle
      let idx : Fin M := ⟨Slist.idxOf (finsetToSortedList U), List.idxOf_lt_length_iff.mpr hUmem⟩
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [List.getElem_idxOf idx.2, listSubsetBool_eq_true_iff]
        intro a ha
        obtain ⟨haN, haU⟩ := (mem_finsetToSortedList U a).mp ha
        have hjS := hUS haU
        simpa using hjS
      · rw [List.getElem_idxOf idx.2, listToFinset_finsetToSortedList]
    · intro i hi
      push_cast
      obtain ⟨hUlen, hUpw, hUlt⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i.2)
      let U := listToFinset N (Slist[i.1]'i.2)
      have hU_sort : finsetToSortedList U = Slist[i.1]'i.2 :=
        finsetToSortedList_listToFinset hUpw hUlt
      have hU_card : #U = (Slist[i.1]'i.2).length :=
        hcard_listToFinset (Slist[i.1]'i.2) (hUpw.imp ne_of_lt) hUlt
      have hU_le : #U ≤ d := by omega
      have hidx_eq : Slist.idxOf (finsetToSortedList U) = i.1 := by
        rw [hU_sort, List.Nodup.idxOf_getElem (nodup_subsetsUpTo d N) i.1 i.2]
      have hpRnd_eq : pRnd U =
          (⌊(B : ℝ) * pTrue i + (θ.1 : ℝ) / (K : ℝ)⌋₊ : ℝ) / (B : ℝ) := by
        dsimp only [pRnd]
        rw [dite_eq_left hU_le]
        have hfin : (⟨Slist.idxOf (finsetToSortedList U),
            List.idxOf_lt_length_iff.mpr (finsetToSortedList_mem_subsetsUpTo hU_le)⟩ : Fin M) =
            i := Fin.ext hidx_eq
        rw [hfin]
      rw [hTS_card, hU_card, hpRnd_eq, mul_div_assoc]
  have heval_eq :
      (trueRoundedMLPTP d N B K mNum mDen θ.1 pTrue).evalReal (List.ofFn y) =
        multilinearEval d βRnd y := by
    rw [MLPTPInstance.evalReal_eq_div, MLPTPInstance.evalNum_eq_sum]
    dsimp only [trueRoundedMLPTP]
    have hmap_list : ∀ (L : List (List ℕ)) (f : List ℕ → ℝ),
        (L.map f).sum = ∑ j : Fin L.length, f (L[j.1]'j.2) := fun L f => by
      have hL : L = (List.finRange L.length).map fun i => L[i.1]'i.2 := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂; simp
      conv_lhs => rw [hL]
      rw [List.map_map, hsum_fin]; rfl
    rw [List.map_map, Int.cast_list_sum, List.map_map, hmap_list (subsetsUpTo d N),
      Nat.cast_mul, Finset.sum_div, multilinearEval_eq_sum]
    refine Finset.sum_bij (fun i _ => listToFinset N (Slist[i.1]'i.2)) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_listToFinset_le (List.getElem_mem i.2)⟩
    · intro i₁ _ i₂ _ heq
      obtain ⟨_, hpw₁, hlt₁⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₁.2)
      obtain ⟨_, hpw₂, hlt₂⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i₂.2)
      have hs_eq : Slist[i₁.1]'i₁.2 = Slist[i₂.1]'i₂.2 := by
        rw [← finsetToSortedList_listToFinset hpw₁ hlt₁,
          ← finsetToSortedList_listToFinset hpw₂ hlt₂, heq]
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_subsetsUpTo d N)).mp hs_eq)
    · intro U hU
      have hmem : finsetToSortedList U ∈ Slist :=
        finsetToSortedList_mem_subsetsUpTo (Finset.mem_filter.mp hU).2
      let idx : Fin M := ⟨Slist.idxOf (finsetToSortedList U), List.idxOf_lt_length_iff.mpr hmem⟩
      refine ⟨idx, Finset.mem_univ _, ?_⟩
      rw [List.getElem_idxOf idx.2, listToFinset_finsetToSortedList]
    · intro i _
      obtain ⟨_, hpw, hlt⟩ := mem_subsetsUpTo_iff.mp (List.getElem_mem i.2)
      simp only [Function.comp_apply]
      have hall_iff : (Slist[i.1]'i.2).all (fun k => (List.ofFn y).getD k false) = true ↔
          ∀ j ∈ listToFinset N (Slist[i.1]'i.2), y j = true := by
        simp only [List.all_eq_true, mem_listToFinset]
        constructor
        · intro h j hj
          have h1 := h j.1 hj
          simpa [List.getD_eq_getElem?_getD, j.2] using h1
        · intro h k hk
          have hkN := hlt k hk
          simpa [List.getD_eq_getElem?_getD, hkN] using h ⟨k, hkN⟩ hk
      rw [monomial_apply]
      by_cases hall : (Slist[i.1]'i.2).all (fun k => (List.ofFn y).getD k false) = true
      · rw [ite_eq_left hall, ite_eq_left (hall_iff.mp hall), mul_one]
        rw [Int.cast_mul, Int.cast_natCast, mul_comm (B : ℝ) (mDen : ℝ),
          mul_div_mul_left _ _ hmDenR.ne']
        exact hcHat_eq (Slist[i.1]'i.2) (List.getElem_mem i.2)
      · rw [ite_eq_right hall, ite_eq_right (fun h => hall (hall_iff.mpr h))]
        simp
  rw [heval_eq, hV_eq, multilinearEval_eq_sum, multilinearEval_eq_sum, ← Finset.sum_sub_distrib]
  calc |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => #S ≤ d),
          (βRnd S * monomial ℝ S y - β S * monomial ℝ S y)|
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => #S ≤ d),
          |βRnd S * monomial ℝ S y - β S * monomial ℝ S y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin N) => #S ≤ d),
          (2 : ℝ) ^ d * (1 / (B : ℝ)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hScard : #S ≤ d := (Finset.mem_filter.mp hS).2
        rw [← sub_mul, abs_mul]
        have hmon : |monomial ℝ S y| ≤ 1 := by
          rw [monomial_apply]; split_ifs <;> norm_num
        have hcoef : |βRnd S - β S| ≤ (2 : ℝ) ^ d * (1 / (B : ℝ)) := by
          have h1 : βRnd S = ∑ U ∈ S.powerset, (-1 : ℝ) ^ (#S - #U) * pRnd U := by
            simp [βRnd, subsetMobius, zsmul_eq_mul]
          have h2 : β S = ∑ U ∈ S.powerset, (-1 : ℝ) ^ (#S - #U) * pExact U := by
            simp [β, subsetMobius, zsmul_eq_mul]
          rw [h1, h2, ← Finset.sum_sub_distrib]
          calc |∑ U ∈ S.powerset, ((-1 : ℝ) ^ (#S - #U) * pRnd U -
                  (-1 : ℝ) ^ (#S - #U) * pExact U)|
              ≤ ∑ U ∈ S.powerset, |(-1 : ℝ) ^ (#S - #U) * (pRnd U - pExact U)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                exact Finset.sum_congr rfl fun _ _ => by ring_nf
            _ ≤ ∑ _U ∈ S.powerset, (1 / (B : ℝ)) := by
                refine Finset.sum_le_sum fun U hU => ?_
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                exact hp_close U ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hScard)
            _ = (2 : ℝ) ^ #S * (1 / (B : ℝ)) := by
                rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
                  Nat.cast_ofNat]
            _ ≤ (2 : ℝ) ^ d * (1 / (B : ℝ)) := by
                have hpow : (2 : ℝ) ^ #S ≤ (2 : ℝ) ^ d :=
                  pow_le_pow_right₀ (by norm_num) hScard
                exact mul_le_mul_of_nonneg_right hpow (by positivity)
        calc |βRnd S - β S| * |monomial ℝ S y|
            ≤ |βRnd S - β S| * 1 := mul_le_mul_of_nonneg_left hmon (abs_nonneg _)
          _ = |βRnd S - β S| := mul_one _
          _ ≤ (2 : ℝ) ^ d * (1 / (B : ℝ)) := hcoef
    _ = ((subsetsUpTo d N).length : ℝ) * (2 : ℝ) ^ d / (B : ℝ) := by
        rw [Finset.sum_const, card_filter_card_le_eq_monomialCount, ← length_subsetsUpTo d N,
          nsmul_eq_mul]
        ring

/-! ### Auxiliary Polynomial-Time and Uniform-Bit-Splitting Lemmas -/

/-- `n ↦ 2 ^ (k n)` is unary polynomial-time computable whenever `k` is unary polynomial-time
computable and `2 ^ (k n) ≤ bound n` for a unary polynomial-time `bound`. -/
theorem computableInPolyTime_two_pow_unary {k bound : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (hle : ∀ n, 2 ^ k n ≤ bound n) :
    ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary := by
  have hfold_eq : ∀ m, (List.range m).foldl (fun (acc : ℕ) (_ : ℕ) => acc + acc) 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      ring
  have hlist : ComputableInPolyTime (fun n => List.range (k n)) encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp hk
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (.fst _ _) (.fst _ _)
  have hfold := ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) hlist (.const 1) hstep
    (B := fun n => bound n + 1)
    (ComputableInPolyTime.unary_add' hbound (.const 1)).polyBounded
    fun n i _ => by
      simp only [encUnary_apply, List.length_replicate]
      have htake : (List.range (k n)).take i = List.range (min i (k n)) := by
        apply List.ext_getElem (by simp)
        intro j hj₁ hj₂; simp
      rw [htake, hfold_eq]
      have hpow : 2 ^ min i (k n) ≤ 2 ^ k n := Nat.pow_le_pow_right (by omega) (min_le_right _ _)
      have := hle n
      omega
  exact hfold.of_enc_eq fun n => congrArg encUnary (hfold_eq (k n)).symm

/-- Splitting a uniform `m₁ + m₂`-bit average into a double average over `m₁`-bit prefixes and
`m₂`-bit suffixes. -/
theorem sum_enumList_add {m₁ m₂ : ℕ} (f : List Bool → ℝ) :
    ((enumList (m₁ + m₂)).map f).sum =
      ((enumList m₁).map fun u₁ => ((enumList m₂).map fun u₂ => f (u₁ ++ u₂)).sum).sum := by
  have hnodup (k : ℕ) : (enumList k).Nodup := by
    rw [enumList_eq_ofFn]
    exact List.nodup_ofFn.mpr fun i j hij => (equivFin k).symm.injective (List.ofFn_injective hij)
  have htoFinset (k : ℕ) (g : List Bool → ℝ) :
      ((enumList k).map g).sum = ∑ u ∈ (enumList k).toFinset, g u :=
    (List.sum_toFinset g (hnodup k)).symm
  rw [htoFinset (m₁ + m₂), htoFinset m₁]
  simp_rw [htoFinset m₂]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun w _ => (w.take m₁, w.drop m₁)) ?_ ?_ ?_ ?_
  · intro w hw
    have hwlen := mem_enumList.mp (List.mem_toFinset.mp hw)
    exact Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (mem_enumList.mpr (by simp [hwlen])),
       List.mem_toFinset.mpr (mem_enumList.mpr (by simp [hwlen]))⟩
  · intro w₁ _ w₂ _ heq
    have h1 : w₁.take m₁ = w₂.take m₁ := congrArg Prod.fst heq
    have h2 : w₁.drop m₁ = w₂.drop m₁ := congrArg Prod.snd heq
    rw [← List.take_append_drop m₁ w₁, ← List.take_append_drop m₁ w₂, h1, h2]
  · rintro ⟨u₁, u₂⟩ hu
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hu
    have h1l := mem_enumList.mp (List.mem_toFinset.mp h1)
    have h2l := mem_enumList.mp (List.mem_toFinset.mp h2)
    refine ⟨u₁ ++ u₂, List.mem_toFinset.mpr (mem_enumList.mpr (by simp [h1l, h2l])), ?_⟩
    simp [h1l]
  · intro w _
    rw [List.take_append_drop]

/-- Averaging a function of `u.take c` over uniform `u ∈ {0, 1}^R` (with `c ≤ R`) equals averaging
over uniform `ρ ∈ {0, 1}^c`. -/
theorem avg_enumList_take {c R : ℕ} (hcR : c ≤ R) (f : List Bool → ℝ) :
    ((2 : ℝ) ^ R)⁻¹ * ((enumList R).map fun u => f (u.take c)).sum =
      ((2 : ℝ) ^ c)⁻¹ * ((enumList c).map f).sum := by
  have hR : R = c + (R - c) := by omega
  conv_lhs => rw [hR]
  rw [sum_enumList_add]
  have hinner (u₁ : List Bool) (hu₁ : u₁ ∈ enumList c) :
      ((enumList (R - c)).map fun u₂ => f ((u₁ ++ u₂).take c)).sum =
        ((2 : ℝ) ^ (R - c)) * f u₁ := by
    have hlen := mem_enumList.mp hu₁
    have hcongr : (enumList (R - c)).map (fun u₂ => f ((u₁ ++ u₂).take c)) =
        (enumList (R - c)).map (fun _ => f u₁) :=
      List.map_congr_left fun u₂ _ => by
        rw [List.take_append_of_le_length hlen.symm.le, List.take_of_length_le hlen.le]
    rw [hcongr, List.map_const', List.sum_replicate, nsmul_eq_mul, length_enumList, Nat.cast_pow,
      Nat.cast_ofNat]
  have houter : ((enumList c).map fun u₁ =>
        ((enumList (R - c)).map fun u₂ => f ((u₁ ++ u₂).take c)).sum) =
      (enumList c).map fun u₁ => ((2 : ℝ) ^ (R - c)) * f u₁ :=
    List.map_congr_left hinner
  rw [houter, List.sum_map_mul_left, pow_add, mul_inv]
  have hne : (2 : ℝ) ^ (R - c) ≠ 0 := by positivity
  field_simp

/-- Exact block lookup in a concatenated `K`-block padded proof: if block `θ` holds `π_θ` padded
to length `B`, then index `i + θ * B` reads `π_θ.getD i false` for all `i < B`. -/
theorem getD_concat_blocks {K B : ℕ} (blocks : Fin K → List Bool)
    (hlen : ∀ θ : Fin K, (blocks θ).length = B) (pad : List Bool) (θ : Fin K) {i : ℕ}
    (hi : i < B) :
    (((List.finRange K).flatMap fun j => blocks j) ++ pad).getD (i + θ.1 * B) false =
      (blocks θ).getD i false := by
  have hfr : List.finRange K =
      (List.finRange K).take θ.1 ++ θ :: (List.finRange K).drop (θ.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop θ.1 (List.finRange K)]
    congr 1; rw [List.drop_eq_getElem_cons (by simp)]; simp
  have hsplit : ((List.finRange K).flatMap fun j => blocks j) ++ pad =
      (((List.finRange K).take θ.1).flatMap fun j => blocks j) ++
        (blocks θ ++ (((List.finRange K).drop (θ.1 + 1)).flatMap (fun j => blocks j) ++ pad)) := by
    conv_lhs => rw [hfr]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hpre : (((List.finRange K).take θ.1).flatMap fun j => blocks j).length = θ.1 * B := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange K).take θ.1).map fun j => (blocks j).length) =
        List.replicate θ.1 B := by
      apply List.ext_getElem (by simp [θ.2.le])
      intro k hk₁ hk₂; simp [hlen]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpre,
    Nat.add_sub_cancel, List.getElem?_append_left (by rw [hlen θ]; exact hi),
    ← List.getD_eq_getElem?_getD]

/-- Exact block lookup for slicing an arbitrary proof `y` into `B`-bit chunks. -/
theorem getD_drop_take_block (y : List Bool) (θ B i : ℕ) (hi : i < B) :
    ((y.drop (θ * B)).take B).getD i false = y.getD (i + θ * B) false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
    List.getElem?_drop, Nat.add_comm]


/-- Summing over `enumList k` equals summing over `θ : Fin (2 ^ k)` via `binaryWord k θ.1`. -/
theorem sum_enumList_eq_sum_fin (k : ℕ) (f : List Bool → ℝ) :
    ((enumList k).map f).sum = ∑ θ : Fin (2 ^ k), f (binaryWord k θ.1) := by
  have hnd : (enumList k).Nodup := by
    rw [enumList_eq_ofFn]
    exact List.nodup_ofFn.mpr fun i j hij => (equivFin k).symm.injective (List.ofFn_injective hij)
  rw [← List.sum_toFinset f hnd]
  symm
  refine Finset.sum_bij (fun θ _ => binaryWord k θ.1) ?_ ?_ ?_ ?_
  · intro θ _
    exact List.mem_toFinset.mpr (mem_enumList.mpr (length_binaryWord θ.2))
  · intro θ₁ _ θ₂ _ heq
    have := congrArg binaryValue heq
    rw [binaryValue_binaryWord k θ₁.1, binaryValue_binaryWord k θ₂.1] at this
    exact Fin.ext this
  · intro w hw
    have hwl := mem_enumList.mp (List.mem_toFinset.mp hw)
    have hlt : binaryValue w < 2 ^ k := by rw [← hwl]; exact binaryValue_lt_two_pow w
    refine ⟨⟨binaryValue w, hlt⟩, Finset.mem_univ _, ?_⟩
    exact binaryValue_injective_of_length_eq ((length_binaryWord hlt).trans hwl.symm)
      (binaryValue_binaryWord k (binaryValue w))
  · intro _ _; rfl

/-- Average of `V.accepts x π ρ` over `enumList (V.coins x)` equals `V.acceptProb x π`. -/
theorem avg_enumList_accepts {α : Type} (V : PCPVerifier α) (x : α) (π : List Bool) :
    ((2 : ℝ) ^ V.coins x)⁻¹ *
      ((enumList (V.coins x)).map fun ρ => if V.accepts x π ρ then (1 : ℝ) else 0).sum =
    V.acceptProb x π := by
  have hsum : ((enumList (V.coins x)).map fun ρ => if V.accepts x π ρ then (1 : ℝ) else 0).sum =
      ((enumList (V.coins x)).countP fun ρ => V.accepts x π ρ : ℕ) := by
    rw [List.countP_eq_length_filter]
    induction (enumList (V.coins x)) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases V.accepts x π a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; rw [ih, add_comm]
  rw [hsum, PCPVerifier.acceptProb, PCPVerifier.acceptCount, Cslib.Complexity.acceptCount]
  dsimp only
  rw [← countP_enumList, div_eq_inv_mul]

/-- Two-fold independent AND repetition of any `NonAdaptiveQCPCPVerifier` whose verdict circuit
computes a polynomial-time Boolean predicate, squaring the acceptance probability while doubling
the query count. -/
theorem nonAdaptiveQCPCP_and2 {p q : ℕ → ℕ} (W : NonAdaptiveQCPCPVerifier p q)
    {verFun : List Bool → Bool} (hverFun : ComputableInPolyTime verFun encBits encBool)
    (hvacc : ∀ O y w, W.verifier.acceptProb O y w = if verFun w then 1 else 0) :
    ∃ W₂ : NonAdaptiveQCPCPVerifier p (fun n => 2 * q n),
      (W.sampler.IsOracleFree → W₂.sampler.IsOracleFree ∧ W₂.verifier.IsOracleFree) ∧
      ∀ O y x, W₂.acceptProb O y x = (W.acceptProb O y x) ^ 2 := by
  classical
  let mS (n : ℕ) := W.sampler.outLen n
  have hmS_pt : ComputableInPolyTime mS encUnary encUnary := W.sampler.computableInPolyTime_outLen
  let decIdx₂ (u : List Bool × List Bool) : List ℕ :=
    let r₁ := u.2.take (mS u.1.length)
    let r₂ := (u.2.drop (mS u.1.length)).take (mS u.1.length)
    W.decodeIndices (u.1, r₁) ++ W.decodeIndices (u.1, r₂)
  have hxlen_p : ComputableInPolyTime (fun u : List Bool × List Bool => u.1.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)
  have hr₁_pt : ComputableInPolyTime (fun u : List Bool × List Bool => u.2.take (mS u.1.length))
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) (hmS_pt.comp hxlen_p)
  have hr₂_pt : ComputableInPolyTime
      (fun u : List Bool × List Bool => (u.2.drop (mS u.1.length)).take (mS u.1.length))
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _) (hmS_pt.comp hxlen_p))
      (hmS_pt.comp hxlen_p)
  have hdecIdx₂_pt : ComputableInPolyTime decIdx₂ (encPair encBits encBits) (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp
      ((W.computableInPolyTime_decodeIndices.comp ((ComputableInPolyTime.fst _ _).prod hr₁_pt)).prod
       (W.computableInPolyTime_decodeIndices.comp ((ComputableInPolyTime.fst _ _).prod hr₂_pt)))
  have hdecIdx₂_len (x r : List Bool) : (decIdx₂ (x, r)).length ≤ 2 * q x.length := by
    dsimp only [decIdx₂]
    rw [List.length_append]
    have h1 := W.indices_length_le x (r.take (mS x.length))
    have h2 := W.indices_length_le x ((r.drop (mS x.length)).take (mS x.length))
    omega
  let mkIn₁ (w : List Bool) : List Bool :=
    let t := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode w
    let r₁ := t.1.2.take (mS t.1.1.length)
    let k₁ := (W.decodeIndices (t.1.1, r₁)).length
    encPair (encPair encBits encBits) encBits ((t.1.1, r₁), t.2.take k₁)
  let mkIn₂ (w : List Bool) : List Bool :=
    let t := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode w
    let r₁ := t.1.2.take (mS t.1.1.length)
    let r₂ := (t.1.2.drop (mS t.1.1.length)).take (mS t.1.1.length)
    let k₁ := (W.decodeIndices (t.1.1, r₁)).length
    encPair (encPair encBits encBits) encBits ((t.1.1, r₂), t.2.drop k₁)
  have ht_pt :=
    (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).computableInPolyTime
  have ht1_pt := (ComputableInPolyTime.fst _ _).comp ht_pt
  have ht2_pt := (ComputableInPolyTime.snd _ _).comp ht_pt
  have hx_pt := (ComputableInPolyTime.fst _ _).comp ht1_pt
  have hr1w_pt := hr₁_pt.comp ht1_pt
  have hr2w_pt := hr₂_pt.comp ht1_pt
  let dec3 := Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits
  have hk1_pt : ComputableInPolyTime
      (fun w => (W.decodeIndices
        ((dec3.decode w).1.1,
         (dec3.decode w).1.2.take (mS (dec3.decode w).1.1.length))).length)
      encBits encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (W.computableInPolyTime_decodeIndices.comp (hx_pt.prod hr1w_pt))
  have hmk1_pt : ComputableInPolyTime mkIn₁ encBits encBits :=
    (ComputableInPolyTime.of_eq
      (f := fun z => encPair (encPair encBits encBits) encBits z)
      (encIn := encPair (encPair encBits encBits) encBits) (encOut := encBits)
      fun _ => rfl).comp
      ((hx_pt.prod hr1w_pt).prod (ComputableInPolyTime.bitsTakeWithInput ht2_pt hk1_pt))
  have hmk2_pt : ComputableInPolyTime mkIn₂ encBits encBits :=
    (ComputableInPolyTime.of_eq
      (f := fun z => encPair (encPair encBits encBits) encBits z)
      (encIn := encPair (encPair encBits encBits) encBits) (encOut := encBits)
      fun _ => rfl).comp
      ((hx_pt.prod hr2w_pt).prod (ComputableInPolyTime.bitsDropWithInput ht2_pt hk1_pt))
  let verFun₂ (w : List Bool) : Bool := verFun (mkIn₁ w) && verFun (mkIn₂ w)
  have hverFun₂_pt : ComputableInPolyTime verFun₂ encBits encBool :=
    ComputableInPolyTime.bool_and.comp ((hverFun.comp hmk1_pt).prod (hverFun.comp hmk2_pt))
  obtain ⟨verCirc₂, hvo₂, hvp₂, hvout₂, hvacc₂⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeBool hverFun₂_pt
  let W₂ : NonAdaptiveQCPCPVerifier p (fun n => 2 * q n) :=
    { sampler := W.sampler.parallel (fun _ => 2) (.const 2)
      sampler_proofFree :=
        UniformDualOracleCircuit.isProofFree_parallel W.sampler W.sampler_proofFree _ _
      decodeIndices := decIdx₂
      computableInPolyTime_decodeIndices := hdecIdx₂_pt
      indices_length_le := hdecIdx₂_len
      verifier := verCirc₂
      verifier_proofFree := hvp₂
      verifier_outLen_pos := fun n => by rw [(hvout₂ n).2]; exact Nat.one_pos }
  refine ⟨W₂, fun hSo =>
      ⟨UniformDualOracleCircuit.isOracleFree_parallel W.sampler hSo _ _, hvo₂⟩, fun O y x => ?_⟩
  let m := mS x.length
  let ν := W.sampler.outputVecDist O [] x
  let g (z : Fin m → Bool) : ℝ :=
    if verFun (encPair (encPair encBits encBits) encBits
      ((x, List.ofFn z), (W.decodeIndices (x, List.ofFn z)).map fun i => y.getD i false))
    then 1 else 0
  have hW_eq : W.acceptProb O y x = ∑ z : Fin m → Bool, (ν z).toReal * g z := by
    rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum,
      UniformDualOracleCircuit.outputDist_eq_map_outputVecDist]
    let img : Finset (List Bool) := Finset.univ.image (fun z : Fin m → Bool => List.ofFn z)
    rw [tsum_eq_sum (s := img) fun r hr => ?_]
    · rw [Finset.sum_image fun z₁ _ z₂ _ h => List.ofFn_injective h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmap : (ν.map List.ofFn) (List.ofFn z) = ν z := by
        rw [PMF.map_apply, tsum_eq_single z]
        · simp
        · intro z' hz'; exact ite_eq_right fun h => hz' (List.ofFn_injective h).symm
      rw [hmap, hvacc]
    · have h0 : (ν.map List.ofFn) r = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun z => ite_eq_right fun h =>
          hr (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, h.symm⟩)
      rw [h0, ENNReal.toReal_zero, zero_mul]
  let cat (zs : Fin 2 → Fin m → Bool) : List Bool :=
    (List.finRange 2).flatMap fun j => List.ofFn (zs j)
  have hcat_eq (zs : Fin 2 → Fin m → Bool) : cat zs = List.ofFn (zs 0) ++ List.ofFn (zs 1) := by
    simp [cat, List.finRange]
  have hcat_inj : Function.Injective cat := by
    intro zs₁ zs₂ heq
    rw [hcat_eq, hcat_eq] at heq
    have h1 := congrArg (List.take m) heq
    have h2 := congrArg (List.drop m) heq
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h1
    rw [List.drop_append, List.length_ofFn, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by simp), List.nil_append,
      List.drop_append, List.length_ofFn, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by simp), List.nil_append] at h2
    funext j
    fin_cases j
    · exact List.ofFn_injective h1
    · exact List.ofFn_injective h2
  have hW2_eq : W₂.acceptProb O y x =
      ∑ zs : Fin 2 → Fin m → Bool,
        ((ν (zs 0)).toReal * (ν (zs 1)).toReal) * (g (zs 0) * g (zs 1)) := by
    rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
    dsimp only [W₂]
    rw [UniformDualOracleCircuit.outputDist_parallel]
    let μ₂ := Cslib.Probability.PMF.pi fun _ : Fin 2 => ν
    let img₂ : Finset (List Bool) := Finset.univ.image cat
    rw [tsum_eq_sum (s := img₂) fun r hr => ?_]
    · rw [Finset.sum_image fun a _ b _ h => hcat_inj h]
      refine Finset.sum_congr rfl fun zs _ => ?_
      have hmap : (μ₂.map cat) (cat zs) = μ₂ zs := by
        rw [PMF.map_apply, tsum_eq_single zs]
        · simp
        · intro zs' hzs'; exact ite_eq_right fun h => hzs' (hcat_inj h).symm
      have hμ₂ : (μ₂ zs).toReal = (ν (zs 0)).toReal * (ν (zs 1)).toReal := by
        dsimp only [μ₂]
        rw [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
      have hver₂ :
          verCirc₂.acceptProb O []
            (encPair (encPair encBits encBits) encBits
              ((x, cat zs), (decIdx₂ (x, cat zs)).map fun i => y.getD i false)) =
          g (zs 0) * g (zs 1) := by
        rw [hvacc₂]
        have htake : (cat zs).take m = List.ofFn (zs 0) := by
          rw [hcat_eq, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hdrop : ((cat zs).drop m).take m = List.ofFn (zs 1) := by
          rw [hcat_eq, List.drop_append, List.length_ofFn, Nat.sub_self, List.drop_zero,
            List.drop_eq_nil_of_le (by simp), List.nil_append, List.take_of_length_le (by simp)]
        have hmk1 : mkIn₁ (encPair (encPair encBits encBits) encBits
            ((x, cat zs), (decIdx₂ (x, cat zs)).map fun i => y.getD i false)) =
            encPair (encPair encBits encBits) encBits
              ((x, List.ofFn (zs 0)),
                (W.decodeIndices (x, List.ofFn (zs 0))).map fun i => y.getD i false) := by
          dsimp only [mkIn₁, decIdx₂]
          rw [(Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode_enc]
          dsimp only
          rw [htake, hdrop, List.map_append,
            List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hmk2 : mkIn₂ (encPair (encPair encBits encBits) encBits
            ((x, cat zs), (decIdx₂ (x, cat zs)).map fun i => y.getD i false)) =
            encPair (encPair encBits encBits) encBits
              ((x, List.ofFn (zs 1)),
                (W.decodeIndices (x, List.ofFn (zs 1))).map fun i => y.getD i false) := by
          dsimp only [mkIn₂, decIdx₂]
          rw [(Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode_enc]
          dsimp only
          rw [htake, hdrop, List.map_append, List.drop_append, List.length_map, Nat.sub_self,
            List.drop_zero, List.drop_eq_nil_of_le (by simp), List.nil_append]
        have hbool :
            verFun₂ (encPair (encPair encBits encBits) encBits
              ((x, cat zs), (decIdx₂ (x, cat zs)).map fun i => y.getD i false)) =
            (verFun (encPair (encPair encBits encBits) encBits
              ((x, List.ofFn (zs 0)),
                (W.decodeIndices (x, List.ofFn (zs 0))).map fun i => y.getD i false)) &&
             verFun (encPair (encPair encBits encBits) encBits
              ((x, List.ofFn (zs 1)),
                (W.decodeIndices (x, List.ofFn (zs 1))).map fun i => y.getD i false))) := by
          dsimp only [verFun₂]; rw [hmk1, hmk2]
        rw [hbool]
        dsimp only [g]
        cases verFun (encPair (encPair encBits encBits) encBits
          ((x, List.ofFn (zs 0)),
            (W.decodeIndices (x, List.ofFn (zs 0))).map fun i => y.getD i false)) <;>
        cases verFun (encPair (encPair encBits encBits) encBits
          ((x, List.ofFn (zs 1)),
            (W.decodeIndices (x, List.ofFn (zs 1))).map fun i => y.getD i false)) <;>
        norm_num
      rw [hmap, hμ₂, hver₂]
    · have h0 : (μ₂.map cat) r = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun zs => ite_eq_right fun h =>
          hr (Finset.mem_image.mpr ⟨zs, Finset.mem_univ _, h.symm⟩)
      rw [h0, ENNReal.toReal_zero, zero_mul]
  rw [hW2_eq, hW_eq, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun zs _ => (zs 0, zs 1)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro a _ b _ heq
    have h0 : a 0 = b 0 := congrArg Prod.fst heq
    have h1 : a 1 = b 1 := congrArg Prod.snd heq
    funext j; fin_cases j <;> assumption
  · rintro ⟨z₀, z₁⟩ _
    refine ⟨Fin.cons z₀ (Fin.cons z₁ finZeroElim), Finset.mem_univ _, by simp⟩
  · intro zs _; ring

end Papers.arxiv_2411_00946
