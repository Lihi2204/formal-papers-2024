module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and Juha
   Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential
   Equations", lipics-mfcs-2024-10, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.ThresholdAlgebras

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carry-Free Iterated Sums in `TC₀` and Equivalences `TC₀ = TCDL = TCDL* = TCDL₁*`

This module proves that `TC₀` is closed under bounded iterated sums (via carry-free packed
multiplication), `ℓ-ODE₂*`, and `ℓ-ODE₁*`, establishing the unconditional algebraic equivalences
`TC₀ = TCDL = TCDL* = TCDL₁*` (Section 3.3 and Corollary 26).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

private theorem sum_range_block_split' (m B : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (m * B), f k =
      ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range B, f (q * B + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- Carry-free multiplication iterated sum in `TC₀`: if `W, M, F ∈ TC₀` and
`F u y < 2^(binLen (M y))` for all `u < binLen (W y)`, then `∑ u < binLen (W y), F u y`
belongs to `TC₀`. -/
theorem inTC0_iterSum_bounded {p : ℕ} (W M : (Fin p → ℕ) → ℕ)
    (F : ℕ → (Fin p → ℕ) → ℕ)
    (hW : InTC0 W) (hM : InTC0 M)
    (hF : InTC0 (fun v : Fin (p + 1) → ℕ ↦ F (binLen (v 0)) (Fin.tail v)))
    (hF_lt : ∀ u y, u < binLen (W y) → F u y < 2 ^ binLen (M y)) :
    InTC0 (fun y : Fin p → ℕ ↦ ∑ u ∈ Finset.range (binLen (W y)), F u y) := by
  let K : (Fin p → ℕ) → ℕ := fun y ↦ binLen (W y)
  let D : (Fin p → ℕ) → ℕ := fun y ↦ binLen (M y)
  let B : (Fin p → ℕ) → ℕ := fun y ↦ D y + K y + K y + 1
  have hK : InTC0 K := inCloteAlg_of_binLen hW
  have hD : InTC0 D := inCloteAlg_of_binLen hM
  have hB : InTC0 B :=
    inCloteAlg_of_add
      (inCloteAlg_of_add (inCloteAlg_of_add hD hK) hK) (inCloteAlg_constOne p)
  let pow2B : (Fin p → ℕ) → ℕ := fun y ↦ 2 ^ B y
  have hPow2B : InTC0 pow2B := by
    have heq : pow2B = fun y ↦ s0 (2 ^ D y * (2 ^ K y * 2 ^ K y)) := by
      funext y; dsimp only [pow2B, B, s0]; rw [pow_add, pow_add, pow_add, pow_one]; ring
    rw [heq]
    exact inCloteAlg_of_s0 (inCloteAlg_of_mul rfl (inCloteAlg_of_twoPowLen hM)
      (inCloteAlg_of_mul rfl (inCloteAlg_of_twoPowLen hW) (inCloteAlg_of_twoPowLen hW)))
  let alphaB : (Fin p → ℕ) → ℕ := fun y ↦ alpha (B y)
  have hAlphaB : InTC0 alphaB := inCloteAlg_of_sub hPow2B (inCloteAlg_constOne p)
  let alphaKB : (Fin p → ℕ) → ℕ := fun y ↦ alpha (K y * B y)
  have hAlphaKB : InTC0 alphaKB := by
    have heq : alphaKB = fun y ↦ smash (W y) (alphaB y) - 1 := by
      funext y; dsimp only [alphaKB, alphaB, K, smash]; rw [binLen_alpha]; rfl
    rw [heq]
    exact inCloteAlg_of_sub (inCloteAlg_of_smash hW hAlphaB) (inCloteAlg_constOne p)
  let alphaKm1B : (Fin p → ℕ) → ℕ := fun y ↦ alpha ((K y - 1) * B y)
  have hAlphaKm1B : InTC0 alphaKm1B := by
    have heq : alphaKm1B = fun y ↦ smash (div2 (W y)) (alphaB y) - 1 := by
      funext y; dsimp only [alphaKm1B, alphaB, K, smash, div2]
      rw [binLen_div_two, binLen_alpha]; rfl
    rw [heq]
    exact inCloteAlg_of_sub
      (inCloteAlg_of_smash (inCloteAlg_of_div2 hW) hAlphaB) (inCloteAlg_constOne p)
  have hleTC0 : InTC0 (fun v : Fin 2 → ℕ ↦ if v 0 ≤ v 1 then 1 else 0) :=
    inCloteAlg_of_inACDL inODEAlg_leNat
  have hmspTC0 : InTC0 (fun v : Fin 2 → ℕ ↦ v 1 / 2 ^ binLen (v 0)) :=
    inCloteAlg_of_inACDL inODEAlg_msp
  -- Pack `A y = ∑ u < K y, F u y * 2^(u * B y)` via Bit-Assembly.
  let P_A : ℕ → (Fin p → ℕ) → ℕ := fun j y ↦
    if ∃ u < K y, sgNat (if u * B y ≤ j ∧ j < (u + 1) * B y ∧
        bitOf (F u y) (j - u * B y) = 1 then 1 else 0) = 1 then 1 else 0
  have hP_A : InTC0 (fun v : Fin (p + 1) → ℕ ↦ P_A (binLen (v 0)) (Fin.tail v)) := by
    let Q : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun u v ↦
      let j := binLen (v 0)
      let y := Fin.tail v
      if u * B y ≤ j ∧ j < (u + 1) * B y ∧ bitOf (F u y) (j - u * B y) = 1 then 1 else 0
    have hQ : InTC0 (fun z : Fin (p + 2) → ℕ ↦ Q (binLen (z 0)) (Fin.tail z)) := by
      let uFn : (Fin (p + 2) → ℕ) → ℕ := fun z ↦ binLen (z 0)
      let jFn : (Fin (p + 2) → ℕ) → ℕ := fun z ↦ binLen (z 1)
      let B2 : (Fin (p + 2) → ℕ) → ℕ := fun z ↦ B (Fin.tail (Fin.tail z))
      let uB : (Fin (p + 2) → ℕ) → ℕ := fun z ↦ uFn z * B2 z
      have huFn : InTC0 uFn := inCloteAlg_of_binLen (.proj (p + 2) 0)
      have hjFn : InTC0 jFn := inCloteAlg_of_binLen (.proj (p + 2) 1)
      have hB2 : InTC0 B2 :=
        InCloteAlg.comp (gs := fun i z ↦ z i.succ.succ) hB (fun i ↦ .proj (p + 2) i.succ.succ)
      have huB : InTC0 uB := inCloteAlg_of_mul rfl huFn hB2
      have hF2 : InTC0 (fun z : Fin (p + 2) → ℕ ↦ F (uFn z) (Fin.tail (Fin.tail z))) := by
        let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
          Fin.cons (fun z ↦ z 0) (fun i z ↦ z i.succ.succ)
        have hgs : ∀ i, InTC0 (gs i) := Fin.cases (.proj (p + 2) 0)
          (fun i ↦ .proj (p + 2) i.succ.succ)
        have hc := InCloteAlg.comp (gs := gs) hF hgs
        have heq_f : (fun z : Fin (p + 2) → ℕ ↦ F (uFn z) (Fin.tail (Fin.tail z))) =
            fun z ↦ F (binLen (gs 0 z)) (Fin.tail fun i ↦ gs i z) := rfl
        rwa [heq_f]
      have hc1 : InTC0 (fun z : Fin (p + 2) → ℕ ↦ if uB z ≤ jFn z then 1 else 0) :=
        inCloteAlg_of_bin (op := fun a b ↦ if a ≤ b then 1 else 0) hleTC0 huB hjFn
      have hc2 : InTC0 (fun z : Fin (p + 2) → ℕ ↦ if jFn z < uB z + B2 z then 1 else 0) :=
        inCloteAlg_of_ltNat hjFn (inCloteAlg_of_add huB hB2)
      have hc3 : InTC0 (fun z : Fin (p + 2) → ℕ ↦
          bitOf (F (uFn z) (Fin.tail (Fin.tail z))) (jFn z - uB z)) :=
        inCloteAlg_of_bitOf hF2 (inCloteAlg_of_sub hjFn huB)
      have heq_Q : (fun z : Fin (p + 2) → ℕ ↦ Q (binLen (z 0)) (Fin.tail z)) = fun z ↦
          if sgNat (if uB z ≤ jFn z then 1 else 0) = 1 ∧
             sgNat (if sgNat (if jFn z < uB z + B2 z then 1 else 0) = 1 ∧
                sgNat (bitOf (F (uFn z) (Fin.tail (Fin.tail z))) (jFn z - uB z)) = 1
              then 1 else 0) = 1
          then 1 else 0 := by
        funext z; dsimp only [Q, uFn, jFn, B2, uB]
        have hz1 : Fin.tail z 0 = z 1 := rfl
        rw [hz1, Nat.succ_mul]
        have hbl := bitOf_le_one (F (binLen (z 0)) (Fin.tail (Fin.tail z)))
          (binLen (z 1) - binLen (z 0) * B (Fin.tail (Fin.tail z)))
        by_cases c1 : binLen (z 0) * B (Fin.tail (Fin.tail z)) ≤ binLen (z 1) <;>
          by_cases c2 : binLen (z 1) <
            binLen (z 0) * B (Fin.tail (Fin.tail z)) + B (Fin.tail (Fin.tail z)) <;>
          interval_cases bitOf (F (binLen (z 0)) (Fin.tail (Fin.tail z)))
            (binLen (z 1) - binLen (z 0) * B (Fin.tail (Fin.tail z))) <;>
          simp [c1, c2, sgNat]
      rw [heq_Q]
      exact inCloteAlg_of_and01 hc1 (inCloteAlg_of_and01 hc2 hc3)
    have hW1 : InTC0 (fun v : Fin (p + 1) → ℕ ↦ W (Fin.tail v)) :=
      InCloteAlg.comp (gs := fun i v ↦ v i.succ) hW (fun i ↦ .proj (p + 1) i.succ)
    exact inCloteAlg_exists_lt_binLen (fun v ↦ W (Fin.tail v)) Q hW1 hQ
      (fun _ _ ↦ by dsimp [Q]; split_ifs <;> omega)
  let A : (Fin p → ℕ) → ℕ := fun y ↦ ∑ j ∈ Finset.range (binLen (alphaKB y)), P_A j y * 2 ^ j
  have hA : InTC0 A :=
    inCloteAlg_bitAssemble alphaKB P_A hAlphaKB hP_A
      (fun _ _ ↦ by dsimp [P_A]; split_ifs <;> omega)
  -- Pack `Ones y = ∑ v < K y, 2^(v * B y)` via Bit-Assembly.
  let P_1 : ℕ → (Fin p → ℕ) → ℕ := fun j y ↦
    if ∃ v < K y, sgNat (if v * B y = j then 1 else 0) = 1 then 1 else 0
  have hP_1 : InTC0 (fun v : Fin (p + 1) → ℕ ↦ P_1 (binLen (v 0)) (Fin.tail v)) := by
    let Q1 : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun u v ↦
      if u * B (Fin.tail v) = binLen (v 0) then 1 else 0
    have hQ1 : InTC0 (fun z : Fin (p + 2) → ℕ ↦ Q1 (binLen (z 0)) (Fin.tail z)) := by
      have hB2 : InTC0 (fun z : Fin (p + 2) → ℕ ↦ B (Fin.tail (Fin.tail z))) :=
        InCloteAlg.comp (gs := fun i z ↦ z i.succ.succ) hB (fun i ↦ .proj (p + 2) i.succ.succ)
      have heq_q1 : (fun z : Fin (p + 2) → ℕ ↦ Q1 (binLen (z 0)) (Fin.tail z)) = fun z ↦
          if binLen (z 0) * B (Fin.tail (Fin.tail z)) = binLen (z 1) then 1 else 0 := rfl
      rw [heq_q1]
      exact inCloteAlg_of_eqNat
        (inCloteAlg_of_mul rfl (inCloteAlg_of_binLen (.proj (p + 2) 0)) hB2)
        (inCloteAlg_of_binLen (.proj (p + 2) 1))
    have hW1 : InTC0 (fun v : Fin (p + 1) → ℕ ↦ W (Fin.tail v)) :=
      InCloteAlg.comp (gs := fun i v ↦ v i.succ) hW (fun i ↦ .proj (p + 1) i.succ)
    exact inCloteAlg_exists_lt_binLen (fun v ↦ W (Fin.tail v)) Q1 hW1 hQ1
      (fun _ _ ↦ by dsimp [Q1]; split_ifs <;> omega)
  let Ones : (Fin p → ℕ) → ℕ := fun y ↦ ∑ j ∈ Finset.range (binLen (alphaKB y)), P_1 j y * 2 ^ j
  have hOnes : InTC0 Ones :=
    inCloteAlg_bitAssemble alphaKB P_1 hAlphaKB hP_1
      (fun _ _ ↦ by dsimp [P_1]; split_ifs <;> omega)
  let P_prod : (Fin p → ℕ) → ℕ := fun y ↦ A y * Ones y
  have hP_prod : InTC0 P_prod := inCloteAlg_of_mul rfl hA hOnes
  let Q_shift : (Fin p → ℕ) → ℕ := fun y ↦ P_prod y / 2 ^ binLen (alphaKm1B y)
  have hQ_shift : InTC0 Q_shift :=
    inCloteAlg_of_bin (op := fun a b ↦ b / 2 ^ binLen a) hmspTC0 hAlphaKm1B hP_prod
  let Res : (Fin p → ℕ) → ℕ := fun y ↦
    Q_shift y - pow2B y * (Q_shift y / 2 ^ binLen (alphaB y))
  have hRes : InTC0 Res :=
    inCloteAlg_of_sub hQ_shift
      (inCloteAlg_of_mul rfl hPow2B
        (inCloteAlg_of_bin (op := fun a b ↦ b / 2 ^ binLen a) hmspTC0 hAlphaB hQ_shift))
  have heq_res : (fun y : Fin p → ℕ ↦ ∑ u ∈ Finset.range (binLen (W y)), F u y) = Res := by
    funext y
    dsimp only [Res, Q_shift, P_prod, pow2B, alphaKm1B, alphaB]
    rw [binLen_alpha, binLen_alpha]
    have hmod_eq : ∀ q m, q - m * (q / m) = q % m := fun q m ↦
      Nat.sub_eq_of_eq_add' (Nat.div_add_mod q m).symm
    rw [hmod_eq]
    set k := K y
    set d := D y
    set b := B y
    have hb_def : b = d + k + k + 1 := rfl
    have hb_pos : 0 < b := by omega
    have hA_eq : A y = ∑ u ∈ Finset.range k, F u y * 2 ^ (u * b) := by
      dsimp only [A, alphaKB]
      rw [binLen_alpha, sum_range_block_split' k b]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huk : u < k := Finset.mem_range.mp hu
      have hterm : ∑ r ∈ Finset.range b, P_A (u * b + r) y * 2 ^ (u * b + r) =
          ∑ r ∈ Finset.range b, bitOf (F u y) r * 2 ^ r * 2 ^ (u * b) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrb : r < b := Finset.mem_range.mp hr
        have hp_eq : P_A (u * b + r) y = bitOf (F u y) r := by
          dsimp only [P_A]
          rw [show B y = b from rfl, show K y = k from rfl]
          have hbl := bitOf_le_one (F u y) r
          interval_cases hbit : bitOf (F u y) r
          · refine ite_eq_right_iff.mpr fun hex ↦ ?_
            rcases hex with ⟨u', _, hsg⟩
            by_cases hc : u' * b ≤ u * b + r ∧ u * b + r < (u' + 1) * b ∧
                bitOf (F u' y) (u * b + r - u' * b) = 1
            · have hu_eq : u' = u := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hlt
                · have : u' + 1 ≤ u := hlt; nlinarith
                · have : u + 1 ≤ u' := hlt; nlinarith
              subst hu_eq
              rw [Nat.add_sub_cancel_left] at hc
              omega
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)] at hsg
              exact absurd hsg (by decide)
          · refine ite_eq_left_iff.mpr fun hno ↦ absurd ?_ hno
            refine ⟨u, huk, ?_⟩
            have h1 : u * b ≤ u * b + r := Nat.le_add_right _ _
            have h2 : u * b + r < (u + 1) * b := by rw [Nat.succ_mul]; omega
            simp only [h1, h2, Nat.add_sub_cancel_left, hbit, and_self, ite_true, sgNat,
              zero_lt_one]
        rw [hp_eq, pow_add]; ring
      rw [hterm, ← Finset.sum_mul]
      congr 1
      have hbl : binLen (F u y) ≤ b := by
        rw [binLen_le_iff]
        exact (hF_lt u y huk).trans_le (Nat.pow_le_pow_right (by omega)
          (show binLen (M y) ≤ b from by change d ≤ b; omega))
      have hsub := Finset.sum_subset (Finset.range_mono hbl)
        (f := fun r ↦ bitOf (F u y) r * 2 ^ r)
        (fun r _ hr_not ↦ by
          rw [Finset.mem_range] at hr_not
          rw [bitOf_eq_zero_of_ge (by omega), zero_mul])
      rw [← hsub, sum_bitOf_mul_two_pow]
    have hOnes_eq : Ones y = ∑ v ∈ Finset.range k, 2 ^ (v * b) := by
      dsimp only [Ones, alphaKB]
      rw [binLen_alpha, sum_range_block_split' k b]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvk : v < k := Finset.mem_range.mp hv
      rw [Finset.sum_eq_single 0]
      · have hyes : P_1 (v * b + 0) y = 1 := by
          dsimp only [P_1]
          rw [show B y = b from rfl, show K y = k from rfl]
          exact ite_eq_left_iff.mpr fun hno ↦ absurd ⟨v, hvk, by simp [sgNat]⟩ hno
        rw [hyes, one_mul, add_zero]
      · intro r hr hr0
        have hrb : r < b := Finset.mem_range.mp hr
        have hno : P_1 (v * b + r) y = 0 := by
          dsimp only [P_1]
          rw [show B y = b from rfl, show K y = k from rfl]
          refine ite_eq_right_iff.mpr fun hex ↦ ?_
          rcases hex with ⟨v', _, hsg⟩
          by_cases he : v' * b = v * b + r
          · rcases lt_or_gt_of_ne (show v' ≠ v by intro h; subst h; omega) with hlt | hlt
            · have : v' + 1 ≤ v := hlt; nlinarith
            · have : v + 1 ≤ v' := hlt; nlinarith
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he)] at hsg
            exact absurd hsg (by decide)
        rw [hno, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr hb_pos) h0
    rw [show binLen (W y) = k from rfl]
    rcases eq_or_ne k 0 with hk0 | hk_ne
    · rw [hA_eq, hOnes_eq, hk0]; simp
    · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
      rw [hA_eq, hOnes_eq]
      have hprod : (∑ u ∈ Finset.range k, F u y * 2 ^ (u * b)) *
          (∑ v ∈ Finset.range k, 2 ^ (v * b)) =
          ∑ p ∈ Finset.range k ×ˢ Finset.range k, F p.1 y * 2 ^ ((p.1 + p.2) * b) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [add_mul, pow_add]; ring
      rw [hprod]
      let S := Finset.range k ×ˢ Finset.range k
      let S_low := S.filter (fun p ↦ p.1 + p.2 < k - 1)
      let S_mid := S.filter (fun p ↦ p.1 + p.2 = k - 1)
      let S_high := S.filter (fun p ↦ k ≤ p.1 + p.2)
      have hpart : S = S_low ∪ S_mid ∪ S_high := by
        ext p; simp only [S_low, S_mid, S_high, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          have htri : p.1 + p.2 < k - 1 ∨ p.1 + p.2 = k - 1 ∨ k ≤ p.1 + p.2 := by omega
          rcases htri with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hp, h1⟩)
          · exact Or.inl (Or.inr ⟨hp, h2⟩)
          · exact Or.inr ⟨hp, h3⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      have hd_lm : Disjoint S_low S_mid := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [S_low, S_mid, Finset.mem_filter] at h1 h2; omega
      have hd_lmh : Disjoint (S_low ∪ S_mid) S_high := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [S_low, S_mid, S_high, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
      rw [show Finset.range k ×ˢ Finset.range k = S from rfl, hpart,
        Finset.sum_union hd_lmh, Finset.sum_union hd_lm]
      have hmid_eq : ∑ p ∈ S_mid, F p.1 y * 2 ^ ((p.1 + p.2) * b) =
          (∑ u ∈ Finset.range k, F u y) * 2 ^ ((k - 1) * b) := by
        rw [Finset.sum_mul]
        refine (Finset.sum_bij (fun u _ ↦ (u, k - 1 - u)) ?_ ?_ ?_ ?_).symm
        · intro u hu; rw [Finset.mem_range] at hu
          simp only [S_mid, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro a _ b' _ hab; exact congrArg Prod.fst hab
        · intro p hp
          simp only [S_mid, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact ⟨p.1, Finset.mem_range.mpr hp.1.1, Prod.ext rfl (by omega)⟩
        · intro u hu; rw [Finset.mem_range] at hu
          simp only [show u + (k - 1 - u) = k - 1 by omega]
      have hhigh_eq : ∑ p ∈ S_high, F p.1 y * 2 ^ ((p.1 + p.2) * b) =
          2 ^ ((k - 1) * b) * (2 ^ b *
            ∑ p ∈ S_high, F p.1 y * 2 ^ ((p.1 + p.2 - k) * b)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [S_high, Finset.mem_filter] at hp
        have hexp : (k - 1) * b + b + (p.1 + p.2 - k) * b = (p.1 + p.2) * b := by
          have : (k - 1) + 1 + (p.1 + p.2 - k) = p.1 + p.2 := by omega
          calc (k - 1) * b + b + (p.1 + p.2 - k) * b
              = ((k - 1) + 1 + (p.1 + p.2 - k)) * b := by ring
            _ = (p.1 + p.2) * b := by rw [this]
        rw [← hexp, pow_add, pow_add]; ring
      have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
      have hkkd : k * k * 2 ^ d < 2 ^ b := by
        have hkk : k * k < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hk_lt_pow hk_lt_pow
        have hp : 2 ^ k * 2 ^ k * 2 ^ d < 2 ^ b := by
          rw [hb_def, pow_add, pow_add, pow_add, pow_one]
          have : 0 < 2 ^ k * 2 ^ k * 2 ^ d := by positivity
          linarith
        calc k * k * 2 ^ d < 2 ^ k * 2 ^ k * 2 ^ d :=
              Nat.mul_lt_mul_of_pos_right hkk (Nat.two_pow_pos d)
          _ < 2 ^ b := hp
      have hmid_lt : ∑ u ∈ Finset.range k, F u y < 2 ^ b := by
        have hle : ∑ u ∈ Finset.range k, F u y ≤ ∑ _u ∈ Finset.range k, 2 ^ d :=
          Finset.sum_le_sum fun u hu ↦ le_of_lt (hF_lt u y (Finset.mem_range.mp hu))
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
        have h1 : k * 2 ^ d ≤ k * k * 2 ^ d :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right k hk_pos)
        omega
      have hlow_lt : ∑ p ∈ S_low, F p.1 y * 2 ^ ((p.1 + p.2) * b) < 2 ^ ((k - 1) * b) := by
        rcases eq_or_ne k 1 with hk1 | hk_ge2
        · have hemp : S_low = ∅ := by
            ext p; simp only [S_low, Finset.mem_filter, Finset.notMem_empty, iff_false]
            omega
          rw [hemp, Finset.sum_empty, hk1]; simp
        · have hk2 : 2 ≤ k := by omega
          have hcard : S_low.card ≤ k * k := by
            calc S_low.card ≤ S.card := Finset.card_filter_le _ _
              _ = k * k := by simp [S]
          have hterm_le : ∀ p ∈ S_low, F p.1 y * 2 ^ ((p.1 + p.2) * b) ≤
              2 ^ d * 2 ^ ((k - 2) * b) := by
            intro p hp
            simp only [S_low, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine Nat.mul_le_mul (le_of_lt (hF_lt p.1 y hp.1.1)) ?_
            exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right b (by omega))
          have hsum_le : ∑ p ∈ S_low, F p.1 y * 2 ^ ((p.1 + p.2) * b) ≤
              k * k * (2 ^ d * 2 ^ ((k - 2) * b)) := by
            calc ∑ p ∈ S_low, F p.1 y * 2 ^ ((p.1 + p.2) * b)
                ≤ ∑ _p ∈ S_low, 2 ^ d * 2 ^ ((k - 2) * b) := Finset.sum_le_sum hterm_le
              _ = S_low.card * (2 ^ d * 2 ^ ((k - 2) * b)) := by simp
              _ ≤ k * k * (2 ^ d * 2 ^ ((k - 2) * b)) := Nat.mul_le_mul_right _ hcard
          have hexp : b + (k - 2) * b = (k - 1) * b := by
            have : 1 + (k - 2) = k - 1 := by omega
            calc b + (k - 2) * b = (1 + (k - 2)) * b := by ring
              _ = (k - 1) * b := by rw [this]
          calc ∑ p ∈ S_low, F p.1 y * 2 ^ ((p.1 + p.2) * b)
              ≤ k * k * 2 ^ d * 2 ^ ((k - 2) * b) := by linarith
            _ < 2 ^ b * 2 ^ ((k - 2) * b) :=
                Nat.mul_lt_mul_of_pos_right hkkd (Nat.two_pow_pos _)
            _ = 2 ^ ((k - 1) * b) := by rw [← pow_add, hexp]
      set Low := ∑ p ∈ S_low, F p.1 y * 2 ^ ((p.1 + p.2) * b)
      set Mid := ∑ u ∈ Finset.range k, F u y
      set High := ∑ p ∈ S_high, F p.1 y * 2 ^ ((p.1 + p.2 - k) * b)
      rw [hmid_eq, hhigh_eq]
      have hcomb : Low + Mid * 2 ^ ((k - 1) * b) + 2 ^ ((k - 1) * b) * (2 ^ b * High) =
          Low + 2 ^ ((k - 1) * b) * (Mid + 2 ^ b * High) := by ring
      rw [hcomb, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow_lt,
        zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid_lt]
  rw [heq_res]
  exact hRes

/-- Binary iterated sum `∑ u < binLen (W y), H (u, y)` for `H ≤ 1` in `TC₀`. -/
theorem inTC0_iterSum_le1 {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (H : (Fin (p + 1) → ℕ) → ℕ) (hW : InTC0 W) (hH : InTC0 H) (hH_le : ∀ v, H v ≤ 1) :
    InTC0 (fun y : Fin p → ℕ ↦ ∑ u ∈ Finset.range (binLen (W y)), H (Fin.cons u y)) := by
  let F : ℕ → (Fin p → ℕ) → ℕ := fun u y ↦ H (Fin.cons u y)
  have hF : InTC0 (fun v : Fin (p + 1) → ℕ ↦ F (binLen (v 0)) (Fin.tail v)) := by
    let gs : Fin (p + 1) → (Fin (p + 1) → ℕ) → ℕ :=
      Fin.cons (fun v ↦ binLen (v 0)) (fun i v ↦ v i.succ)
    have hgs : ∀ i, InTC0 (gs i) :=
      Fin.cases (inCloteAlg_of_binLen (.proj (p + 1) 0)) (fun i ↦ .proj (p + 1) i.succ)
    have hc := InCloteAlg.comp (gs := gs) hH hgs
    convert hc using 1
    funext v; dsimp only [F]; congr 1; funext i
    induction i using Fin.cases with | zero => rfl | succ j => rfl
  exact inTC0_iterSum_bounded W (fun _ ↦ 1) F hW (inCloteAlg_constOne p) hF
    (fun u y _ ↦ by dsimp [F]; have := hH_le (Fin.cons u y); simp only [binLen_one, pow_one]; omega)

/-- Closure of `TC₀` under `ℓ-ODE₂*` (Section 3.3). -/
theorem inTC0_lengthODE2Star {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InTC0 g) (hk : InTC0 k) (hh : InTC0 h) (hb : ∀ v, h v ≤ 1) :
    InTC0 (lengthODE2 g k h) := by
  have hk_tail : InTC0 (fun v : Fin (p + 1) → ℕ ↦ k (Fin.tail v)) :=
    InCloteAlg.comp (gs := fun i v ↦ v i.succ) hk (fun i ↦ .proj (p + 1) i.succ)
  have hg_tail : InTC0 (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) :=
    InCloteAlg.comp (gs := fun i v ↦ v i.succ) hg (fun i ↦ .proj (p + 1) i.succ)
  let hPos : (Fin (p + 1) → ℕ) → ℕ := fun v ↦ if k (Fin.tail v) = 0 then 0 else h v
  have hhPos : InTC0 hPos := inCloteAlg_of_if hk_tail (.constZero (p + 1)) hh
  have hNonzero : InTC0 (lengthODE2 g k hPos) :=
    inCloteAlg_lengthODE2 hg hk hhPos
      (fun v ↦ by dsimp [hPos]; split_ifs <;> [exact Nat.zero_le _; exact hb v])
      (fun x y hne hk0 ↦ by dsimp [hPos] at hne; simp [hk0] at hne)
  have hZero : InTC0 (fun v : Fin (p + 1) → ℕ ↦
      g (Fin.tail v) + ∑ u ∈ Finset.range (binLen (v 0)), h (Fin.cons (alpha u) (Fin.tail v))) := by
    let F : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun u v ↦ h (Fin.cons (alpha u) (Fin.tail v))
    have hF : InTC0 (fun w : Fin (p + 2) → ℕ ↦ F (binLen (w 0)) (Fin.tail w)) := by
      let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
        Fin.cons (fun w ↦ alpha (binLen (w 0))) (fun i w ↦ w i.succ.succ)
      have hgs : ∀ i, InTC0 (gs i) :=
        Fin.cases (inCloteAlg_of_ones (.proj (p + 2) 0)) (fun i ↦ .proj (p + 2) i.succ.succ)
      have hc := InCloteAlg.comp (gs := gs) hh hgs
      convert hc using 1
      funext w; dsimp only [F]; congr 1; funext i
      induction i using Fin.cases with | zero => rfl | succ j => rfl
    have hsum := inTC0_iterSum_bounded (fun v : Fin (p + 1) → ℕ ↦ v 0) (fun _ ↦ 1) F
      (.proj (p + 1) 0) (inCloteAlg_constOne (p + 1)) hF
      (fun u v _ ↦ by dsimp [F]; have := hb (Fin.cons (alpha u) (Fin.tail v))
                      simp only [binLen_one, pow_one]; omega)
    exact inCloteAlg_of_add hg_tail hsum
  have heq : lengthODE2 g k h = fun v ↦
      if k (Fin.tail v) = 0 then
        g (Fin.tail v) + ∑ u ∈ Finset.range (binLen (v 0)), h (Fin.cons (alpha u) (Fin.tail v))
      else lengthODE2 g k hPos v := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE2_eq_sum, lengthODE2_eq_sum]
    simp only [Fin.cons_zero, Fin.tail_cons]
    split_ifs with hk0
    · simp [hk0]
    · congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [hPos]
      simp [hk0]
  rw [heq]
  exact inCloteAlg_of_if hk_tail hZero hNonzero

/-- Closure of `TC₀` under `ℓ-ODE₁*` (Corollary 26). -/
theorem inTC0_lengthODE1Star {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h k : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InTC0 g) (hh : InTC0 h) (hk : InTC0 k)
    (hb : ∀ v, h v ≤ 1) (hkb : ∀ v, k v ≤ 1) :
    InTC0 (lengthODE1Star g h k) := by
  have hbexpTC0 : InTC0 (fun v : Fin 2 → ℕ ↦ bexpFn (v 0) (v 1)) :=
    inCloteAlg_of_inACDL inODEAlg_bexp
  have hg_tail : InTC0 (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) :=
    InCloteAlg.comp (gs := fun i v ↦ v i.succ) hg (fun i ↦ .proj (p + 1) i.succ)
  let kAlpha : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun t v ↦ k (Fin.cons (alpha t) (Fin.tail v))
  have hkAlpha : InTC0 (fun w : Fin (p + 2) → ℕ ↦ kAlpha (binLen (w 0)) (Fin.tail w)) := by
    let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
      Fin.cons (fun w ↦ alpha (binLen (w 0))) (fun i w ↦ w i.succ.succ)
    have hgs : ∀ i, InTC0 (gs i) :=
      Fin.cases (inCloteAlg_of_ones (.proj (p + 2) 0)) (fun i ↦ .proj (p + 2) i.succ.succ)
    have hc := InCloteAlg.comp (gs := gs) hk hgs
    convert hc using 1
    funext w; dsimp only [kAlpha]; congr 1; funext i
    induction i using Fin.cases with | zero => rfl | succ j => rfl
  let E_all : (Fin (p + 1) → ℕ) → ℕ := fun v ↦
    ∑ t ∈ Finset.range (binLen (v 0)), kAlpha t v
  have hE_all : InTC0 E_all :=
    inTC0_iterSum_bounded (fun v : Fin (p + 1) → ℕ ↦ v 0) (fun _ ↦ 1) kAlpha
      (.proj (p + 1) 0) (inCloteAlg_constOne (p + 1)) hkAlpha
      (fun t v _ ↦ by dsimp [kAlpha]; have := hkb (Fin.cons (alpha t) (Fin.tail v))
                      simp only [binLen_one, pow_one]; omega)
  have hFirst : InTC0 (fun v : Fin (p + 1) → ℕ ↦ 2 ^ E_all v * g (Fin.tail v)) := by
    have heq : (fun v : Fin (p + 1) → ℕ ↦ 2 ^ E_all v * g (Fin.tail v)) = fun v ↦
        bexpFn (v 0) (E_all v) * g (Fin.tail v) := by
      funext v
      have hle : E_all v ≤ binLen (v 0) := by
        calc ∑ t ∈ Finset.range (binLen (v 0)), kAlpha t v
            ≤ ∑ _t ∈ Finset.range (binLen (v 0)), 1 :=
              Finset.sum_le_sum fun t _ ↦ hkb (Fin.cons (alpha t) (Fin.tail v))
          _ = binLen (v 0) := by simp
      simp [bexpFn, hle]
    rw [heq]
    exact inCloteAlg_of_mul rfl
      (inCloteAlg_of_bin (op := bexpFn) hbexpTC0 (.proj (p + 1) 0) hE_all) hg_tail
  let kTail : ℕ → (Fin (p + 2) → ℕ) → ℕ := fun t w ↦
    if binLen (w 0) < t then k (Fin.cons (alpha t) (Fin.tail (Fin.tail w))) else 0
  have hkTail : InTC0 (fun z : Fin (p + 3) → ℕ ↦ kTail (binLen (z 0)) (Fin.tail z)) := by
    have hlt : InTC0 (fun z : Fin (p + 3) → ℕ ↦ if binLen (z 1) < binLen (z 0) then 1 else 0) :=
      inCloteAlg_of_ltNat (inCloteAlg_of_binLen (.proj (p + 3) 1))
        (inCloteAlg_of_binLen (.proj (p + 3) 0))
    have hk3 : InTC0 (fun z : Fin (p + 3) → ℕ ↦
        k (Fin.cons (alpha (binLen (z 0))) (Fin.tail (Fin.tail (Fin.tail z))))) := by
      let gs : Fin (p + 1) → (Fin (p + 3) → ℕ) → ℕ :=
        Fin.cons (fun z ↦ alpha (binLen (z 0))) (fun i z ↦ z i.succ.succ.succ)
      have hgs : ∀ i, InTC0 (gs i) :=
        Fin.cases (inCloteAlg_of_ones (.proj (p + 3) 0)) (fun i ↦ .proj (p + 3) i.succ.succ.succ)
      have hc := InCloteAlg.comp (gs := gs) hk hgs
      convert hc using 1
      funext z; congr 1; funext i
      induction i using Fin.cases with | zero => rfl | succ j => rfl
    have heq : (fun z : Fin (p + 3) → ℕ ↦ kTail (binLen (z 0)) (Fin.tail z)) = fun z ↦
        if (if binLen (z 1) < binLen (z 0) then 1 else 0) = 0 then 0
        else k (Fin.cons (alpha (binLen (z 0))) (Fin.tail (Fin.tail (Fin.tail z)))) := by
      funext z; dsimp only [kTail]
      have hz1 : Fin.tail z 0 = z 1 := rfl
      rw [hz1]; split_ifs <;> simp_all
    rw [heq]
    exact inCloteAlg_of_if hlt (.constZero (p + 3)) hk3
  let E_tail : (Fin (p + 2) → ℕ) → ℕ := fun w ↦
    ∑ t ∈ Finset.range (binLen (w 1)), kTail t w
  have hE_tail : InTC0 E_tail :=
    inTC0_iterSum_bounded (fun w : Fin (p + 2) → ℕ ↦ w 1) (fun _ ↦ 1) kTail
      (.proj (p + 2) 1) (inCloteAlg_constOne (p + 2)) hkTail
      (fun t w _ ↦ by
        dsimp [kTail]; split_ifs
        · have := hkb (Fin.cons (alpha t) (Fin.tail (Fin.tail w)))
          simp only [binLen_one, pow_one]; omega
        · simp)
  let termU : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun u v ↦
    2 ^ (∑ t ∈ Finset.Ico (u + 1) (binLen (v 0)), k (Fin.cons (alpha t) (Fin.tail v))) *
      h (Fin.cons (alpha u) (Fin.tail v))
  have htermU : InTC0 (fun w : Fin (p + 2) → ℕ ↦ termU (binLen (w 0)) (Fin.tail w)) := by
    have hh2 : InTC0 (fun w : Fin (p + 2) → ℕ ↦
        h (Fin.cons (alpha (binLen (w 0))) (Fin.tail (Fin.tail w)))) := by
      let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
        Fin.cons (fun w ↦ alpha (binLen (w 0))) (fun i w ↦ w i.succ.succ)
      have hgs : ∀ i, InTC0 (gs i) :=
        Fin.cases (inCloteAlg_of_ones (.proj (p + 2) 0)) (fun i ↦ .proj (p + 2) i.succ.succ)
      have hc := InCloteAlg.comp (gs := gs) hh hgs
      convert hc using 1
      funext w; congr 1; funext i
      induction i using Fin.cases with | zero => rfl | succ j => rfl
    have heq : (fun w : Fin (p + 2) → ℕ ↦ termU (binLen (w 0)) (Fin.tail w)) = fun w ↦
        bexpFn (w 1) (E_tail w) * h (Fin.cons (alpha (binLen (w 0))) (Fin.tail (Fin.tail w))) := by
      funext w
      dsimp only [termU, E_tail, kTail]
      have hw1 : Fin.tail w 0 = w 1 := rfl
      rw [hw1]
      have hsum_eq : ∑ t ∈ Finset.range (binLen (w 1)),
            (if binLen (w 0) < t then k (Fin.cons (alpha t) (Fin.tail (Fin.tail w))) else 0) =
          ∑ t ∈ Finset.Ico (binLen (w 0) + 1) (binLen (w 1)),
            k (Fin.cons (alpha t) (Fin.tail (Fin.tail w))) := by
        rw [← Finset.sum_filter]
        congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      have hle : ∑ t ∈ Finset.Ico (binLen (w 0) + 1) (binLen (w 1)),
          k (Fin.cons (alpha t) (Fin.tail (Fin.tail w))) ≤ binLen (w 1) := by
        calc ∑ t ∈ Finset.Ico (binLen (w 0) + 1) (binLen (w 1)),
              k (Fin.cons (alpha t) (Fin.tail (Fin.tail w)))
            ≤ ∑ _t ∈ Finset.Ico (binLen (w 0) + 1) (binLen (w 1)), 1 :=
              Finset.sum_le_sum fun t _ ↦ hkb _
          _ ≤ binLen (w 1) := by simp
      rw [hsum_eq]; simp [bexpFn, hle]
    rw [heq]
    exact inCloteAlg_of_mul rfl
      (inCloteAlg_of_bin (op := bexpFn) hbexpTC0 (.proj (p + 2) 1) hE_tail) hh2
  have hSecond : InTC0 (fun v : Fin (p + 1) → ℕ ↦
      ∑ u ∈ Finset.range (binLen (v 0)), termU u v) :=
    inTC0_iterSum_bounded (fun v : Fin (p + 1) → ℕ ↦ v 0) (fun v : Fin (p + 1) → ℕ ↦ s1 (v 0))
      termU (.proj (p + 1) 0) (inCloteAlg_of_s1 (.proj (p + 1) 0)) htermU (fun u v _ ↦ by
        dsimp only [termU, s1]
        rw [binLen_s1]
        have hle_exp : ∑ t ∈ Finset.Ico (u + 1) (binLen (v 0)),
            k (Fin.cons (alpha t) (Fin.tail v)) ≤ binLen (v 0) := by
          calc ∑ t ∈ Finset.Ico (u + 1) (binLen (v 0)), k (Fin.cons (alpha t) (Fin.tail v))
              ≤ ∑ _t ∈ Finset.Ico (u + 1) (binLen (v 0)), 1 := Finset.sum_le_sum fun t _ ↦ hkb _
            _ ≤ binLen (v 0) := by simp
        have hh_le := hb (Fin.cons (alpha u) (Fin.tail v))
        calc 2 ^ (∑ t ∈ Finset.Ico (u + 1) (binLen (v 0)),
                k (Fin.cons (alpha t) (Fin.tail v))) * h (Fin.cons (alpha u) (Fin.tail v))
            ≤ 2 ^ binLen (v 0) * 1 :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hle_exp) hh_le
          _ < 2 ^ (binLen (v 0) + 1) := by
              rw [mul_one, pow_succ']; have := Nat.two_pow_pos (binLen (v 0)); omega)
  have heq : lengthODE1Star g h k = fun v ↦
      2 ^ E_all v * g (Fin.tail v) + ∑ u ∈ Finset.range (binLen (v 0)), termU u v := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE1Star_eq_sum g hkb]
    rfl
  rw [heq]
  exact inCloteAlg_of_add hFirst hSecond

/-- `TCDL* ⊆ TC₀` (Section 3.3). -/
theorem inTC0_of_inTCDLStar {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTCDLStar f) : InTC0 f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact inCloteAlg_constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact inCloteAlg_add
  | sub => exact inCloteAlg_sub
  | div2 => exact inCloteAlg_div2
  | sg => exact inCloteAlg_sgNat
  | mul hm => cases hm
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn h => exact False.elim h
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm => cases hm
  | ode2 hm => cases hm
  | ode2Star _ _ _ _ hh ihg ihk ihh => exact inTC0_lengthODE2Star ihg ihk ihh hh
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact inCloteAlg_lengthODE3 ihg

/-- `TCDL₁* ⊆ TC₀` (Corollary 26). -/
theorem inTC0_of_inTCDL1Star {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTCDL1Star f) : InTC0 f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact inCloteAlg_constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact inCloteAlg_add
  | sub => exact inCloteAlg_sub
  | div2 => exact inCloteAlg_div2
  | sg => exact inCloteAlg_sgNat
  | mul hm => cases hm
  | smash _ => exact .smash
  | extraFn h => exact False.elim h
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm => cases hm
  | ode2 hm => cases hm
  | ode2Star hm => cases hm
  | ode1Star _ _ _ _ hh hk ihg ihh ihk => exact inTC0_lengthODE1Star ihg ihh ihk hh hk
  | ode3 _ ihg => exact inCloteAlg_lengthODE3 ihg

/-- Unconditional equivalence `TC₀ = TCDL*` (Section 3.3). -/
theorem inTC0_iff_inTCDLStar {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTC0 f ↔ InTCDLStar f :=
  ⟨inTCDLStar_of_inTC0, inTC0_of_inTCDLStar⟩

/-- Unconditional equivalence `TC₀ = TCDL₁*` (Corollary 26 algebra side). -/
theorem inTC0_iff_inTCDL1Star {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTC0 f ↔ InTCDL1Star f :=
  ⟨inTCDL1Star_of_inTC0, inTC0_of_inTCDL1Star⟩

/-- Unconditional equivalence `TCDL = TCDL*` (Section 3.3). -/
theorem inTCDL_iff_inTCDLStar {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTCDL f ↔ InTCDLStar f :=
  (inTC0_iff_inTCDL f).symm.trans (inTC0_iff_inTCDLStar f)

/-- Unconditional equivalence `TCDL = TCDL₁*` (Corollary 26). -/
theorem inTCDL_iff_inTCDL1Star {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTCDL f ↔ InTCDL1Star f :=
  (inTC0_iff_inTCDL f).symm.trans (inTC0_iff_inTCDL1Star f)

/-- Unconditional equivalence `TCDL* = TCDL₁*` (Corollary 26). -/
theorem inTCDLStar_iff_inTCDL1Star {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTCDLStar f ↔ InTCDL1Star f :=
  (inTC0_iff_inTCDLStar f).symm.trans (inTC0_iff_inTCDL1Star f)

end Papers.lipics_mfcs_2024_10
