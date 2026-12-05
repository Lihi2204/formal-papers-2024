module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.ComplexityVerifier

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Unconditional `NP` Membership of `SCHMIDT-PARTITION`

Proves soundness and completeness of the polynomial-time verifier `spVerify`, establishing
unconditional `InNP encodeSchmidtPartition schmidtPartitionLanguage` under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 529–534
  (`InNP` half of Theorem 9, `\label{thm:Spart}`).
-/

public section

namespace Papers.arxiv_2411_02473

open Computability

/-! ### 1. Soundness and completeness of `spVerify`, and `schmidtPartitionLanguage_inNP` -/

private lemma spVerify_sound_suffix (L w : List Bool) (B : ℕ)
    (hbIdx : ∀ p ≤ B, spU w B 0 p = encBitIdx L p)
    (hstep : ∀ p < B, (L.getD (2 * p) false = true ∨ spInT w B p = true →
        (∀ r < B, spPT w B (p + 1) r = spPT w B p r) ∧
        (∀ r < B, spPF w B (p + 1) r = spPF w B p r)) ∧
      (L.getD (2 * p) false = false → spInT w B p = false →
        let A := if spSide w p then spPT w B p else spPF w B p
        let C := if spSide w p then spPT w B (p + 1) else spPF w B (p + 1)
        (∀ r < B, (if spSide w p then spPF w B (p + 1) else spPT w B (p + 1)) r =
          (if spSide w p then spPF w B p else spPT w B p) r) ∧
        (∀ r < B, ∀ s < B, A r = true → spDigit L (spU w B 0 p) p s = true → r + s < B) ∧
        spU w B (p + 1) 0 = 0 ∧ spU w B (p + 1) B = 0 ∧
        ∀ j < B, spU w B (p + 1) (j + 1) = (spU w B (p + 1) j + spColMul w L B p j) / 2 ∧
          (spU w B (p + 1) j + spColMul w L B p j) % 2 = if C j then 1 else 0)) :
    ∀ (ds : List ℕ) (off : ℕ), let B' := (encodeBinaryNatList ds).length / 2
      off + B' ≤ B →
      (∀ q < B', L.getD (2 * (off + q)) false = (encodeBinaryNatList ds).getD (2 * q) false ∧
        L.getD (2 * (off + q) + 1) false = (encodeBinaryNatList ds).getD (2 * q + 1) false ∧
        encBitIdx L (off + q) = encBitIdx (encodeBinaryNatList ds) q ∧
        spInT w B (off + q) = false) →
      ∃ E : Finset (Fin ds.length),
        bitsVal B (spPT w B (off + B')) = bitsVal B (spPT w B off) * (∏ i ∈ E, ds[i]) ∧
        bitsVal B (spPF w B (off + B')) = bitsVal B (spPF w B off) * (∏ i ∈ Eᶜ, ds[i]) := by
  intro ds; induction ds with
  | nil => intro off B' _ _; exact ⟨∅, by simp [B'], by simp [B']⟩
  | cons d ds ih =>
    intro off B' hle hall
    let m := (encodeBinaryNat d).length; let B'' := (encodeBinaryNatList ds).length / 2
    have hB'eq : B' = m + 1 + B'' := (enc_len_props ds).2 d
    have hstay : ∀ q ≤ m, bitsVal B (spPT w B (off + q)) = bitsVal B (spPT w B off) ∧
        bitsVal B (spPF w B (off + q)) = bitsVal B (spPF w B off) := fun q hq ↦ by
      induction q with | zero => exact ⟨rfl, rfl⟩ | succ q ihq =>
        have hqlt : q < B' := by rw [hB'eq]; omega
        obtain ⟨hPT, hPF⟩ := (hstep (off + q) (by omega)).1
          (Or.inl ((hall q hqlt).1.trans ((getD_enc_cons d ds q).1 (by omega)).1))
        obtain ⟨ih1, ih2⟩ := ihq (by omega)
        rw [show off + (q + 1) = (off + q) + 1 by omega, bitsVal_congr hPT, bitsVal_congr hPF]
        exact ⟨ih1, ih2⟩
    have hm_lt : m < B' := by rw [hB'eq]; omega
    have hdel_f : L.getD (2 * (off + m)) false = false :=
      (hall m hm_lt).1.trans (getD_enc_cons d ds 0).2.1
    have hdel_bIdx : spU w B 0 (off + m) = m := by
      rw [hbIdx (off + m) (by omega), (hall m hm_lt).2.2.1, (encBitIdx_cons d ds).1 m le_rfl]
    have hdig_val : bitsVal B (spDigit L (spU w B 0 (off + m)) (off + m)) = d := by
      rw [hdel_bIdx]
      exact bitsVal_spDigit_block (by omega) fun r hr ↦ by
        have hget := (hall r (by rw [hB'eq]; omega)).2.1
        rwa [((getD_enc_cons d ds r).1 hr).2] at hget
    obtain ⟨hUeq, hNoOv, hk0, hkB, hkStep⟩ :=
      (hstep (off + m) (by omega)).2 hdel_f (hall m hm_lt).2.2.2
    let sd := spSide w (off + m)
    let A := if sd then spPT w B (off + m) else spPF w B (off + m)
    let C := if sd then spPT w B (off + m + 1) else spPF w B (off + m + 1)
    have hmul_step : bitsVal B C = bitsVal B A * d := by
      have hsum := sum_col_eq_bits_add_carry (spColMul w L B (off + m))
        (spU w B (off + m + 1)) B hk0 (fun j hj ↦ (hkStep j hj).1)
      have hbits : (∑ j ∈ Finset.range B,
          ((spU w B (off + m + 1) j + spColMul w L B (off + m) j) % 2) * 2 ^ j) =
          bitsVal B C := by
        rw [bitsVal_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have heq : (spU w B (off + m + 1) j + spColMul w L B (off + m) j) % 2 =
            if C j then 1 else 0 := (hkStep j (Finset.mem_range.mp hj)).2
        rw [heq]; cases C j <;> simp
      rw [show (∑ j ∈ Finset.range B, spColMul w L B (off + m) j * 2 ^ j) =
          ∑ j ∈ Finset.range B,
            colMul A (spDigit L (spU w B 0 (off + m)) (off + m)) B j * 2 ^ j from
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [spColMul_def, colMul_def, A, sd, bool_ite_fun_apply],
        sum_colMul A (spDigit L (spU w B 0 (off + m)) (off + m)) B hNoOv, hdig_val] at hsum
      rw [hbits, hkB, zero_mul, add_zero] at hsum; exact hsum.symm
    obtain ⟨hstayT, hstayF⟩ := hstay m le_rfl
    obtain ⟨E', hET', hEF'⟩ := ih (off + m + 1) (by rw [hB'eq] at hle; omega) fun q hq ↦ by
      have hi := hall (m + 1 + q) (by rw [hB'eq]; omega)
      rw [show off + (m + 1 + q) = off + m + 1 + q by omega] at hi
      exact ⟨hi.1.trans (getD_enc_cons d ds q).2.2.2.1,
        hi.2.1.trans (getD_enc_cons d ds q).2.2.2.2,
        hi.2.2.1.trans ((encBitIdx_cons d ds).2 q), hi.2.2.2⟩
    rw [show off + B' = off + m + 1 + B'' by rw [hB'eq]; omega]
    by_cases hsd : sd = true
    · refine ⟨insert 0 (E'.map (Fin.succEmb ds.length)), ?_, ?_⟩
      · have hA_eq : bitsVal B (spPT w B (off + m + 1)) = bitsVal B (spPT w B off) * d := by
          simpa [sd, A, C, hsd, hstayT] using hmul_step
        rw [hET', hA_eq, Finset.prod_insert (by simp), Finset.prod_map]; simp [mul_assoc]
      · have hEc : (insert 0 (E'.map (Fin.succEmb ds.length)))ᶜ =
            E'ᶜ.map (Fin.succEmb ds.length) := by
          ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
        have hF_eq : bitsVal B (spPF w B (off + m + 1)) = bitsVal B (spPF w B off) :=
          (bitsVal_congr (by simpa [sd, hsd] using hUeq)).trans hstayF
        rw [hEF', hF_eq, hEc, Finset.prod_map]; simp
    · refine ⟨E'.map (Fin.succEmb ds.length), ?_, ?_⟩
      · have hT_eq : bitsVal B (spPT w B (off + m + 1)) = bitsVal B (spPT w B off) :=
          (bitsVal_congr (by simpa [sd, hsd] using hUeq)).trans hstayT
        rw [hET', hT_eq, Finset.prod_map]; simp
      · have hEc : (E'.map (Fin.succEmb ds.length))ᶜ =
            insert 0 (E'ᶜ.map (Fin.succEmb ds.length)) := by
          ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
        have hB_eq : bitsVal B (spPF w B (off + m + 1)) = bitsVal B (spPF w B off) * d := by
          simpa [sd, A, C, hsd, hstayF] using hmul_step
        rw [hEF', hB_eq, hEc, Finset.prod_insert (by simp), Finset.prod_map]; simp [mul_assoc]

private lemma spVerify_sound (I : SchmidtPartitionInstance) (w : List Bool)
    (hw : spVerify (I, w) = true) : I ∈ schmidtPartitionLanguage := by
  let L := encodeSchmidtPartition I; let B := spB I
  have hL_eq : L = encodeBinaryNatList (I.target :: I.dims) := encodeSchmidtPartition_def I
  have hB_def : B = spB I := rfl
  simp only [spVerify_def, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨hL0, hWFpair⟩, ⟨hb0, hbStep⟩⟩, ⟨ht0, htStep⟩⟩, hInit⟩, hStep⟩, hThresh⟩ := hw
  change L.getD 0 false = true at hL0
  change ∀ p < B - 1, L.getD (2 * p) false = true ∨ L.getD (2 * (p + 1)) false = true at hWFpair
  change spU w B 0 0 = 0 at hb0
  change ∀ p < B, spU w B 0 (p + 1) =
    if L.getD (2 * p) false = true then spU w B 0 p + 1 else 0 at hbStep
  change spInT w B 0 = true at ht0
  change ∀ p < B, spInT w B (p + 1) = (spInT w B p && L.getD (2 * p) false) at htStep
  change ∀ r < B, spPT w B 0 r = decide (r = 0) ∧ spPF w B 0 r = decide (r = 0) at hInit
  rw [hB_def, spB_def] at hWFpair
  have hWF : I.IsWellFormed := (isWellFormed_iff_enc I).mpr ⟨hL0, hWFpair⟩
  have hbIdx : ∀ p ≤ B, spU w B 0 p = encBitIdx L p := fun p hp ↦ by
    induction p with | zero => rw [encBitIdx_zero]; exact hb0 | succ p ih =>
      rw [hbStep p (by omega), ih (by omega), encBitIdx_succ]
  let m₀ := (encodeBinaryNat I.target).length
  have hB_eq : B = m₀ + 1 + (encodeBinaryNatList I.dims).length / 2 := by
    rw [hB_def, spB_def, encodeSchmidtPartition_def, (enc_len_props I.dims).2 I.target]
  have hinT_le : ∀ p ≤ m₀, spInT w B p = true := fun p hp ↦ by
    induction p with | zero => exact ht0 | succ p ih =>
      rw [htStep p (by rw [hB_eq]; omega), ih (by omega), hL_eq,
        ((getD_enc_cons I.target I.dims p).1 (by omega)).1]; rfl
  have hinT_gt : ∀ p, m₀ + 1 ≤ p → p ≤ B → spInT w B p = false := fun p hp1 hp2 ↦ by
    obtain ⟨q, rfl⟩ : ∃ q, p = m₀ + 1 + q := ⟨p - (m₀ + 1), by omega⟩
    induction q with
    | zero =>
      rw [htStep m₀ (by rw [hB_eq]; omega), hL_eq, (getD_enc_cons I.target I.dims 0).2.1,
        Bool.and_false]
    | succ q ih => rw [show m₀ + 1 + (q + 1) = m₀ + 1 + q + 1 by omega,
        htStep (m₀ + 1 + q) (by omega), ih (by omega) (by omega), Bool.false_and]
  have hstep' : ∀ p < B, (L.getD (2 * p) false = true ∨ spInT w B p = true →
      (∀ r < B, spPT w B (p + 1) r = spPT w B p r) ∧
      (∀ r < B, spPF w B (p + 1) r = spPF w B p r)) ∧
    (L.getD (2 * p) false = false → spInT w B p = false →
      let A := if spSide w p then spPT w B p else spPF w B p
      let C := if spSide w p then spPT w B (p + 1) else spPF w B (p + 1)
      (∀ r < B, (if spSide w p then spPF w B (p + 1) else spPT w B (p + 1)) r =
        (if spSide w p then spPF w B p else spPT w B p) r) ∧
      (∀ r < B, ∀ s < B, A r = true → spDigit L (spU w B 0 p) p s = true → r + s < B) ∧
      spU w B (p + 1) 0 = 0 ∧ spU w B (p + 1) B = 0 ∧
      ∀ j < B, spU w B (p + 1) (j + 1) = (spU w B (p + 1) j + spColMul w L B p j) / 2 ∧
        (spU w B (p + 1) j + spColMul w L B p j) % 2 = if C j then 1 else 0) := fun p hp ↦ by
    have hsq := hStep p hp
    change (if L.getD (2 * p) false = true ∨ spInT w B p = true then _ else _) = true at hsq
    refine ⟨fun hor ↦ ?_, fun h1 h2 ↦ ?_⟩
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hor hnot] at hsq
      simpa only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] using hsq
    · rw [ite_eq_right_iff.mpr fun hor ↦ by
        rcases hor with h | h <;> [rw [h1] at h; rw [h2] at h] <;> cases h] at hsq
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hsq
      obtain ⟨⟨⟨⟨hU, hOv⟩, hk0⟩, hkB⟩, hkS⟩ := hsq
      exact ⟨hU, fun r hr s hs ha hd ↦ (hOv r hr s hs).resolve_left (by
        dsimp only [B, L] at ha hd; simp [ha, hd]), hk0, hkB, hkS⟩
  have hstay0 : ∀ q ≤ m₀ + 1,
      bitsVal B (spPT w B q) = 1 ∧ bitsVal B (spPF w B q) = 1 := fun q hq ↦ by
    induction q with
    | zero =>
      have hones : bitsVal B (fun r ↦ decide (r = 0)) = 1 := by
        obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by rw [hB_eq]; omega⟩
        rw [hB', bitsVal_def, Finset.sum_range_succ']; simp
      rw [bitsVal_congr (fun r hr ↦ (hInit r hr).1), bitsVal_congr (fun r hr ↦ (hInit r hr).2),
        hones]; exact ⟨rfl, rfl⟩
    | succ q ih =>
      obtain ⟨hT, hF⟩ := (hstep' q (by rw [hB_eq]; omega)).1 (Or.inr (hinT_le q (by omega)))
      rw [bitsVal_congr hT, bitsVal_congr hF]; exact ih (by omega)
  have hK_le : I.target ≤ bitsVal B (spPT w B B) ∧ I.target ≤ bitsVal B (spPF w B B) := by
    have ht := hThresh m₀ (by rw [← hB_def, hB_eq]; omega)
    change (spInT w B m₀ && !(L.getD (2 * m₀) false)) = false ∨
      (spLeBits B (spDigit L (spU w B 0 m₀) m₀) (spPT w B B) = true ∧
       spLeBits B (spDigit L (spU w B 0 m₀) m₀) (spPF w B B) = true) at ht
    rcases ht with hbad | ⟨hT, hF⟩
    · rw [hinT_le m₀ le_rfl, hL_eq, (getD_enc_cons I.target I.dims 0).2.1] at hbad; cases hbad
    · have hdig : bitsVal B (spDigit L (spU w B 0 m₀) m₀) = I.target := by
        rw [hbIdx m₀ (by rw [hB_eq]; omega), hL_eq, (encBitIdx_cons I.target I.dims).1 m₀ le_rfl]
        simpa only [zero_add] using bitsVal_spDigit_block
          (L := encodeBinaryNatList (I.target :: I.dims)) (B := B) (off := 0) (d := I.target)
          (by rw [hB_eq]; omega) fun r hr ↦ by
            rw [zero_add]; exact ((getD_enc_cons I.target I.dims r).1 hr).2
      rw [spLeBits_iff, hdig] at hT hF; exact ⟨hT, hF⟩
  obtain ⟨E, hET, hEF⟩ := spVerify_sound_suffix L w B hbIdx hstep' I.dims (m₀ + 1) (by rw [hB_eq])
    fun q _ ↦ ⟨by rw [hL_eq]; exact (getD_enc_cons I.target I.dims q).2.2.2.1,
      by rw [hL_eq]; exact (getD_enc_cons I.target I.dims q).2.2.2.2,
      by rw [hL_eq]; exact (encBitIdx_cons I.target I.dims).2 q,
      hinT_gt (m₀ + 1 + q) (by omega) (by rw [hB_eq]; omega)⟩
  rw [← hB_eq] at hET hEF; obtain ⟨hPT1, hPF1⟩ := hstay0 (m₀ + 1) le_rfl
  rw [hPT1, one_mul] at hET; rw [hPF1, one_mul] at hEF
  exact (mem_schmidtPartitionLanguage_iff I).mpr ⟨hWF, E, hET ▸ hK_le.1, hEF ▸ hK_le.2⟩

private def bitOf (n r : ℕ) : Bool := decide (n / 2 ^ r % 2 = 1)

private lemma bitsVal_bitOf (B n : ℕ) (hn : n < 2 ^ B) : bitsVal B (bitOf n) = n := by
  induction B generalizing n with | zero => simp [bitsVal_def]; omega | succ k ih =>
    rw [bitsVal_def, Finset.sum_range_succ]
    have hlt2 : n / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [pow_succ'] using hn
    have hrem : bitsVal k (bitOf n) = bitsVal k (bitOf (n % 2 ^ k)) := by
      refine bitsVal_congr fun r hr ↦ ?_
      have hk : 2 ^ k = 2 * 2 ^ (k - r - 1) * 2 ^ r := by
        rw [← pow_succ', ← pow_add, show k - r - 1 + 1 + r = k by omega]
      have hsplit : n = 2 * ((n / 2 ^ k) * 2 ^ (k - r - 1)) * 2 ^ r + n % 2 ^ k := by
        calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
          _ = 2 * ((n / 2 ^ k) * 2 ^ (k - r - 1)) * 2 ^ r + n % 2 ^ k := by rw [hk]; ring
      have hdiv : n / 2 ^ r = 2 * ((n / 2 ^ k) * 2 ^ (k - r - 1)) + (n % 2 ^ k) / 2 ^ r := by
        conv_lhs => rw [hsplit]
        rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), add_comm]
      simp only [bitOf, hdiv, Nat.mul_add_mod]
    rw [← bitsVal_def, hrem, ih (n % 2 ^ k) (Nat.mod_lt n (by positivity))]
    have hdm := Nat.div_add_mod n (2 ^ k)
    rcases hq' : n / 2 ^ k with _ | _ | m
    · rw [hq', mul_zero, zero_add] at hdm; simp [bitOf, hq', hdm]
    · rw [hq'] at hdm; simp [bitOf, hq']; linarith
    · omega

private def spSideAux : List ℕ → List Bool → ℕ → Bool
  | [], _, _ => false
  | _, [], _ => false
  | d :: ds, b :: bs, p =>
    if p < (encodeBinaryNat d).length + 1 then b
    else spSideAux ds bs (p - ((encodeBinaryNat d).length + 1))

private def spInTFn (L : List Bool) : ℕ → Bool
  | 0 => true
  | p + 1 => spInTFn L p && L.getD (2 * p) false

private def spStepProd (L : List Bool) (side : ℕ → Bool) (B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | p + 1 =>
    let prev := spStepProd L side B p
    if L.getD (2 * p) false || spInTFn L p then prev
    else let d := bitsVal B (spDigit L (encBitIdx L p) p)
      if side p then (prev.1 * d, prev.2) else (prev.1, prev.2 * d)

private lemma spStepProd_spec (L : List Bool) (side : ℕ → Bool) (B : ℕ) :
    ∀ (ds : List ℕ) (bs : List Bool) (off : ℕ) (E0 : Finset (Fin ds.length)),
      (∀ x ∈ ds, 1 ≤ x) → bs.length = ds.length →
      (∀ i : Fin ds.length, bs.getD i.1 false = decide (i ∈ E0)) →
      let B' := (encodeBinaryNatList ds).length / 2
      off + B' ≤ B →
      (∀ q < B', L.getD (2 * (off + q)) false = (encodeBinaryNatList ds).getD (2 * q) false ∧
        L.getD (2 * (off + q) + 1) false = (encodeBinaryNatList ds).getD (2 * q + 1) false ∧
        encBitIdx L (off + q) = encBitIdx (encodeBinaryNatList ds) q ∧
        spInTFn L (off + q) = false) →
      (∀ q < B', side (off + q) = spSideAux ds bs q) →
      (∀ q ≤ B', (spStepProd L side B (off + q)).1 ≤
          (spStepProd L side B off).1 * (∏ i ∈ E0, ds[i]) ∧
        (spStepProd L side B (off + q)).2 ≤
          (spStepProd L side B off).2 * (∏ i ∈ E0ᶜ, ds[i])) ∧
      ((spStepProd L side B (off + B')).1 = (spStepProd L side B off).1 * (∏ i ∈ E0, ds[i]) ∧
       (spStepProd L side B (off + B')).2 =
         (spStepProd L side B off).2 * (∏ i ∈ E0ᶜ, ds[i])) := by
  intro ds; induction ds with
  | nil =>
    intro bs off E0 _ _ _ B' _ _ _
    have hB0 : B' = 0 := by simp [B', encodeBinaryNatList_nil]
    have hempty : ∀ S : Finset (Fin ([] : List ℕ).length), S = ∅ := fun S ↦
      Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ absurd x.2 (by simp)
    refine ⟨fun q hq ↦ ?_, by simp [hB0, hempty E0]⟩
    obtain rfl : q = 0 := by omega
    simp [hempty E0]
  | cons d ds ih =>
    intro bs off E0 hpos hbs hmem B' hle hall hside
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      let m := (encodeBinaryNat d).length; let B'' := (encodeBinaryNatList ds).length / 2
      have hB'eq : B' = m + 1 + B'' := (enc_len_props ds).2 d
      have hstay : ∀ q ≤ m,
          spStepProd L side B (off + q) = spStepProd L side B off := fun q hq ↦ by
        induction q with | zero => rfl | succ q ihq =>
          have h1 : L.getD (2 * (off + q)) false = true :=
            (hall q (by rw [hB'eq]; omega)).1.trans ((getD_enc_cons d ds q).1 (by omega)).1
          rw [show off + (q + 1) = off + q + 1 by omega]
          simp only [spStepProd, h1, Bool.true_or, ↓reduceIte, ihq (by omega)]
      have hm_lt : m < B' := by rw [hB'eq]; omega
      have hdel_f : L.getD (2 * (off + m)) false = false :=
        (hall m hm_lt).1.trans (getD_enc_cons d ds 0).2.1
      have hdig : bitsVal B (spDigit L (encBitIdx L (off + m)) (off + m)) = d := by
        rw [(hall m hm_lt).2.2.1, (encBitIdx_cons d ds).1 m le_rfl]
        exact bitsVal_spDigit_block (by omega) fun r hr ↦ by
          have hget := (hall r (by rw [hB'eq]; omega)).2.1
          rwa [((getD_enc_cons d ds r).1 hr).2] at hget
      have hside_m : side (off + m) = b := by rw [hside m hm_lt]; simp [spSideAux, m]
      have hstep_m : spStepProd L side B (off + m + 1) =
          if b then ((spStepProd L side B off).1 * d, (spStepProd L side B off).2)
          else ((spStepProd L side B off).1, (spStepProd L side B off).2 * d) := by
        rw [spStepProd, hdel_f, (hall m hm_lt).2.2.2, Bool.false_or]
        simp only [Bool.false_eq_true, ↓reduceIte, hstay m le_rfl, hdig, hside_m]
      let E' : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ Fin.succ j ∈ E0
      have hb_eq : b = decide (0 ∈ E0) := by simpa using hmem 0
      have hpos' : ∀ x ∈ ds, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
      have hP0 : ∀ S : Finset (Fin (d :: ds).length), 1 ≤ ∏ i ∈ S, (d :: ds)[i] := fun S ↦
        Finset.one_le_prod fun i _ ↦ hpos (d :: ds)[i] (List.getElem_mem _)
      obtain ⟨ih_le, ih_eq⟩ := ih bs (off + m + 1) E' hpos' (by simpa using hbs)
        (fun j ↦ by simpa [E'] using hmem (Fin.succ j)) (by rw [hB'eq] at hle; omega)
        (fun q hq ↦ by
          have hi := hall (m + 1 + q) (by rw [hB'eq]; omega)
          rw [show off + (m + 1 + q) = off + m + 1 + q by omega] at hi
          exact ⟨hi.1.trans (getD_enc_cons d ds q).2.2.2.1,
            hi.2.1.trans (getD_enc_cons d ds q).2.2.2.2,
            hi.2.2.1.trans ((encBitIdx_cons d ds).2 q), hi.2.2.2⟩)
        (fun q hq ↦ by
          have hs := hside (m + 1 + q) (by rw [hB'eq]; omega)
          rw [show off + (m + 1 + q) = off + m + 1 + q by omega] at hs
          rw [hs, spSideAux, ite_eq_right_iff.mpr (fun _ ↦ by omega),
            show m + 1 + q - (m + 1) = q by omega])
      have hPE : (∏ i ∈ E0, (d :: ds)[i]) = (if b then d else 1) * ∏ j ∈ E', ds[j] ∧
          (∏ i ∈ E0ᶜ, (d :: ds)[i]) = (if b then 1 else d) * ∏ j ∈ E'ᶜ, ds[j] := by
        rcases Bool.dichotomy b with rfl | rfl
        · have h0 : (0 : Fin (d :: ds).length) ∉ E0 := fun h ↦ by simp [h] at hb_eq
          have hE : E0 = E'.map (Fin.succEmb ds.length) := by
            ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [h0, E']
          have hEc : E0ᶜ = insert 0 (E'ᶜ.map (Fin.succEmb ds.length)) := by
            ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [h0, E']
          rw [hEc, hE, Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map]; simp
        · have h0 : (0 : Fin (d :: ds).length) ∈ E0 := by by_contra h; simp [h] at hb_eq
          have hE : E0 = insert 0 (E'.map (Fin.succEmb ds.length)) := by
            ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [h0, E']
          have hEc : E0ᶜ = E'ᶜ.map (Fin.succEmb ds.length) := by
            ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [h0, E']
          rw [hEc, hE, Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map]; simp
      have hpt_m : (spStepProd L side B (off + m + 1)).1 =
          (spStepProd L side B off).1 * (if b then d else 1) := by
        cases hb : b <;> simp [hstep_m, hb]
      have hpf_m : (spStepProd L side B (off + m + 1)).2 =
          (spStepProd L side B off).2 * (if b then 1 else d) := by
        cases hb : b <;> simp [hstep_m, hb]
      refine ⟨fun q hq ↦ ?_, ?_⟩
      · rcases le_or_gt q m with hqm | hmq
        · rw [hstay q hqm]
          exact ⟨Nat.le_mul_of_pos_right _ (by have := hP0 E0; omega),
            Nat.le_mul_of_pos_right _ (by have := hP0 E0ᶜ; omega)⟩
        · obtain ⟨q', rfl⟩ : ∃ q', q = m + 1 + q' := ⟨q - (m + 1), by omega⟩
          obtain ⟨ih1, ih2⟩ := ih_le q' (by rw [hB'eq] at hq; omega)
          rw [show off + (m + 1 + q') = off + m + 1 + q' by omega]
          rw [hpt_m, mul_assoc, ← hPE.1] at ih1; rw [hpf_m, mul_assoc, ← hPE.2] at ih2
          exact ⟨ih1, ih2⟩
      · rw [show off + B' = off + m + 1 + B'' by rw [hB'eq]; omega]
        rw [hpt_m, mul_assoc, ← hPE.1] at ih_eq; rw [hpf_m, mul_assoc, ← hPE.2] at ih_eq
        exact ih_eq

/-- Unconditional `InNP` membership of `schmidtPartitionLanguage` under
`encodeSchmidtPartition`. -/
theorem schmidtPartitionLanguage_inNP :
    InNP encodeSchmidtPartition schmidtPartitionLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ 3, spVerify,
    spVerify_computableInPolyTime,
    fun I ↦ ⟨fun hmem ↦ ?_, fun ⟨w, _, hw⟩ ↦ spVerify_sound I w hw⟩⟩
  obtain ⟨hWF, E, hET, hEF⟩ := (mem_schmidtPartitionLanguage_iff I).mp hmem
  have hWF' := (I.isWellFormed_iff).mp hWF
  let L := encodeSchmidtPartition I; let B := spB I; let m₀ := (encodeBinaryNat I.target).length
  have hL_eq : L = encodeBinaryNatList (I.target :: I.dims) := encodeSchmidtPartition_def I
  have hB_eq : B = m₀ + 1 + (encodeBinaryNatList I.dims).length / 2 := by
    rw [show B = spB I from rfl, spB_def, encodeSchmidtPartition_def,
      (enc_len_props I.dims).2 I.target]
  have hBpos : 0 < B := by rw [hB_eq]; omega
  obtain ⟨_, hp_lt⟩ := prod_dims_lt_two_pow I
  have hB_sp' : B = (encodeSchmidtPartition I).length / 2 := by
    rw [show B = spB I from rfl, spB_def]
  have hprod_lt (S : Finset (Fin I.dims.length)) : (∏ i ∈ S, I.dims[i]) < 2 ^ B := by
    rw [hB_sp']
    exact lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S) fun i _ _ ↦
      hWF'.1 I.dims[i] (List.getElem_mem _)) hp_lt
  let mask : List Bool := (List.finRange I.dims.length).map fun i ↦ decide (i ∈ E)
  let side : ℕ → Bool := spSideAux (I.target :: I.dims) (false :: mask)
  let ptVal (p : ℕ) : ℕ := (spStepProd L side B p).1
  let pfVal (p : ℕ) : ℕ := (spStepProd L side B p).2
  have hbit_one : ∀ r < B, bitOf 1 r = decide (r = 0) := fun r _ ↦ by
    cases r with | zero => simp [bitOf] | succ r =>
      have : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
      simp [bitOf, Nat.div_eq_of_lt (by omega : 1 < 2 ^ (r + 1))]
  have hinT_le : ∀ p ≤ m₀, spInTFn L p = true := fun p hp ↦ by
    induction p with | zero => rfl | succ p ih =>
      rw [spInTFn, ih (by omega), hL_eq, ((getD_enc_cons I.target I.dims p).1 (by omega)).1]; rfl
  have hinT_gt : ∀ p, m₀ + 1 ≤ p → spInTFn L p = false := fun p hp ↦ by
    obtain ⟨q, rfl⟩ : ∃ q, p = m₀ + 1 + q := ⟨p - (m₀ + 1), by omega⟩
    induction q with
    | zero => rw [spInTFn, hL_eq, (getD_enc_cons I.target I.dims 0).2.1, Bool.and_false]
    | succ q ih => rw [show m₀ + 1 + (q + 1) = m₀ + 1 + q + 1 by omega, spInTFn, ih (by omega),
        Bool.false_and]
  have hstay0 : ∀ p ≤ m₀ + 1, ptVal p = 1 ∧ pfVal p = 1 := fun p hp ↦ by
    induction p with | zero => exact ⟨rfl, rfl⟩ | succ p ih =>
      have hsp : spStepProd L side B (p + 1) = spStepProd L side B p := by
        rw [spStepProd, hinT_le p (by omega), Bool.or_true]; simp only [↓reduceIte]
      simp [ptVal, pfVal, hsp, ih (by omega)]
  have hmask_mem : ∀ i : Fin I.dims.length, mask.getD i.1 false = decide (i ∈ E) := fun i ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]; simp [mask]
  obtain ⟨hpr_le, hpr_eq⟩ := spStepProd_spec L side B I.dims mask (m₀ + 1) E hWF'.1
    (by simp [mask]) hmask_mem (by rw [hB_eq])
    (fun q _ ↦ ⟨by rw [hL_eq]; exact (getD_enc_cons I.target I.dims q).2.2.2.1,
      by rw [hL_eq]; exact (getD_enc_cons I.target I.dims q).2.2.2.2,
      by rw [hL_eq]; exact (encBitIdx_cons I.target I.dims).2 q, hinT_gt (m₀ + 1 + q) (by omega)⟩)
    (fun q _ ↦ by
      dsimp only [side]; rw [spSideAux, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
      rw [show m₀ + 1 + q - ((encodeBinaryNat I.target).length + 1) = q by omega])
  change (∀ q ≤ _, ptVal (m₀ + 1 + q) ≤ ptVal (m₀ + 1) * _ ∧
    pfVal (m₀ + 1 + q) ≤ pfVal (m₀ + 1) * _) at hpr_le
  change ptVal (m₀ + 1 + _) = ptVal (m₀ + 1) * _ ∧
    pfVal (m₀ + 1 + _) = pfVal (m₀ + 1) * _ at hpr_eq
  rw [← hB_eq] at hpr_eq
  rw [(hstay0 (m₀ + 1) le_rfl).1, (hstay0 (m₀ + 1) le_rfl).2, one_mul, one_mul] at hpr_le hpr_eq
  have hpt_lt : ∀ p ≤ B, ptVal p < 2 ^ B := fun p hp ↦ by
    rcases le_or_gt p (m₀ + 1) with hpm | hmp
    · rw [(hstay0 p hpm).1]; exact Nat.one_lt_pow hBpos.ne' (by decide)
    · obtain ⟨q, rfl⟩ : ∃ q, p = m₀ + 1 + q := ⟨p - (m₀ + 1), by omega⟩
      exact lt_of_le_of_lt (hpr_le q (by rw [hB_eq] at hp; omega)).1 (hprod_lt E)
  have hpf_lt : ∀ p ≤ B, pfVal p < 2 ^ B := fun p hp ↦ by
    rcases le_or_gt p (m₀ + 1) with hpm | hmp
    · rw [(hstay0 p hpm).2]; exact Nat.one_lt_pow hBpos.ne' (by decide)
    · obtain ⟨q, rfl⟩ : ∃ q, p = m₀ + 1 + q := ⟨p - (m₀ + 1), by omega⟩
      exact lt_of_le_of_lt (hpr_le q (by rw [hB_eq] at hp; omega)).2 (hprod_lt Eᶜ)
  let cMul (p j : ℕ) : ℕ :=
    colMul (if side p then bitOf (ptVal p) else bitOf (pfVal p)) (spDigit L (encBitIdx L p) p) B j
  let kFn (slot j : ℕ) : ℕ := if slot = 0 then encBitIdx L j else carryRec (cMul (slot - 1)) j
  have hk_le : ∀ slot ≤ B, ∀ j ≤ B, kFn slot j ≤ B := fun slot _ j hj ↦ by
    by_cases hs0 : slot = 0
    · simp only [kFn, hs0, ↓reduceIte]; exact (encBitIdx_le L j).trans hj
    · simp only [kFn, hs0, ↓reduceIte]
      induction j with | zero => rw [carryRec_zero]; exact Nat.zero_le B | succ j ih =>
        rw [carryRec_succ]
        have hcm : cMul (slot - 1) j ≤ B := by
          dsimp only [cMul]; rw [colMul_def]
          exact (List.length_filter_le _ (List.range B)).trans_eq List.length_range
        have := ih (by omega); omega
  let base := B + 2 * (B + 1) * B + (B + 1); let totLen := base + (B + 1) * (B + 1) * B
  let wFn (idx : ℕ) : Bool :=
    if idx < B then side idx
    else if idx < B + (B + 1) * B then bitOf (ptVal ((idx - B) / B)) ((idx - B) % B)
    else if idx < B + 2 * (B + 1) * B then
      let t := idx - (B + (B + 1) * B); bitOf (pfVal (t / B)) (t % B)
    else if idx < base then spInTFn L (idx - (B + 2 * (B + 1) * B))
    else let t := idx - base; let q := t / B; decide (t % B < kFn (q / (B + 1)) (q % (B + 1)))
  let w : List Bool := (List.range totLen).map wFn
  have hw_getD : ∀ idx < totLen, w.getD idx false = wFn idx := fun idx hidx ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simpa)]; simp
  have hdm (a x b : ℕ) (hx : 0 < x) (hb : b < x) : (a * x + b) / x = a ∧ (a * x + b) % x = b :=
    ⟨by rw [mul_comm, Nat.mul_add_div hx, Nat.div_eq_of_lt hb, add_zero],
     by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]⟩
  have hw_side : ∀ p < B, spSide w p = side p := fun p hp ↦ by
    rw [spSide_def, hw_getD p (by dsimp only [totLen, base]; nlinarith)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  have hw_PT : ∀ p ≤ B, ∀ r < B, spPT w B p r = bitOf (ptVal p) r := fun p hp r hr ↦ by
    have hidx : B + p * B + r < B + (B + 1) * B := by nlinarith
    rw [spPT_def, hw_getD _ (by dsimp only [totLen, base]; nlinarith)]
    simp only [wFn, show ¬ B + p * B + r < B by omega, hidx, ↓reduceIte,
      show B + p * B + r - B = p * B + r by omega, (hdm p B r hBpos hr).1, (hdm p B r hBpos hr).2]
  have hw_PF : ∀ p ≤ B, ∀ r < B, spPF w B p r = bitOf (pfVal p) r := fun p hp r hr ↦ by
    have h3 : B + (B + 1) * B + p * B + r < B + 2 * (B + 1) * B := by nlinarith
    rw [spPF_def, hw_getD _ (by dsimp only [totLen, base]; nlinarith)]
    simp only [wFn, show ¬ B + (B + 1) * B + p * B + r < B by omega,
      show ¬ B + (B + 1) * B + p * B + r < B + (B + 1) * B by omega, h3, ↓reduceIte,
      show B + (B + 1) * B + p * B + r - (B + (B + 1) * B) = p * B + r by omega,
      (hdm p B r hBpos hr).1, (hdm p B r hBpos hr).2]
  have hw_inT : ∀ p ≤ B, spInT w B p = spInTFn L p := fun p hp ↦ by
    have hbase : B + 2 * (B + 1) * B + p < base := by dsimp only [base]; omega
    rw [spInT_def, hw_getD _ (by dsimp only [totLen, base]; nlinarith)]
    simp only [wFn, show ¬ B + 2 * (B + 1) * B + p < B by omega,
      show ¬ B + 2 * (B + 1) * B + p < B + (B + 1) * B by nlinarith,
      show ¬ B + 2 * (B + 1) * B + p < B + 2 * (B + 1) * B by omega,
      hbase, ↓reduceIte, Nat.add_sub_cancel_left]
  have hcnt : ∀ n v, v ≤ n → ((List.range n).filter fun r ↦ decide (r < v)).length = v := by
    intro n; induction n with
    | zero =>
      intro v hv
      have hv0 : v = 0 := by omega
      subst hv0; simp
    | succ n ihn =>
      intro v hv; rcases lt_or_eq_of_le hv with hlt | rfl
      · rw [List.range_succ, List.filter_append, List.length_append]
        have hf : [n].filter (fun r ↦ decide (r < v)) = [] := by simp [show ¬ n < v by omega]
        rw [hf]; exact ihn v (by omega)
      · rw [List.range_succ, List.filter_append, List.length_append]
        have h1 : [n].filter (fun r ↦ decide (r < n + 1)) = [n] := by simp
        have h2 : (List.range n).filter (fun r ↦ decide (r < n + 1)) = List.range n := by
          rw [List.filter_eq_self]; intro r hr
          exact decide_eq_true (by have := List.mem_range.mp hr; omega)
        rw [h1, h2]; simp
  have hw_U : ∀ slot ≤ B, ∀ j ≤ B, spU w B slot j = kFn slot j := fun slot hsl j hj ↦ by
    simp only [spU_def]
    have hle1 : B + (B + 1) * B ≤ base := by dsimp only [base]; rw [Nat.mul_assoc]; omega
    have hle2 : B + 2 * (B + 1) * B ≤ base := by dsimp only [base]; omega
    rw [List.filter_congr (q := fun r ↦ decide (r < kFn slot j)) fun r hr ↦ by
      have hrB := List.mem_range.mp hr
      have hq_lt : slot * (B + 1) + j + 1 ≤ (B + 1) * (B + 1) := by nlinarith
      have hlt_b : (slot * (B + 1) + j) * B + r < (B + 1) * (B + 1) * B := by
        have := Nat.mul_le_mul_right B hq_lt; rw [Nat.add_mul, one_mul] at this; omega
      have htot : base + ((slot * (B + 1) + j) * B + r) < totLen := by dsimp only [totLen]; omega
      rw [show B + 2 * (B + 1) * B + (B + 1) + (slot * (B + 1) + j) * B + r =
          base + ((slot * (B + 1) + j) * B + r) by dsimp only [base]; omega, hw_getD _ htot]
      simp only [wFn, show ¬ base + ((slot * (B + 1) + j) * B + r) < B by omega,
        show ¬ base + ((slot * (B + 1) + j) * B + r) < B + (B + 1) * B by omega,
        show ¬ base + ((slot * (B + 1) + j) * B + r) < B + 2 * (B + 1) * B by omega,
        show ¬ base + ((slot * (B + 1) + j) * B + r) < base by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, (hdm _ B r hBpos hrB).1, (hdm _ B r hBpos hrB).2,
        (hdm slot (B + 1) j (by omega) (by omega)).1,
        (hdm slot (B + 1) j (by omega) (by omega)).2], hcnt B _ (hk_le slot hsl j hj)]
  refine ⟨w, ?_, ?_⟩
  · have hBL : B ≤ L.length := by
      rw [show B = spB I from rfl, spB_def]; exact Nat.div_le_self _ 2
    have hB3 : (B + 1) ^ 3 ≤ (L.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have htot3 : totLen ≤ 4 * (B + 1) ^ 3 := by
      rw [show totLen = B ^ 3 + 4 * B ^ 2 + 5 * B + 1 by dsimp only [totLen, base]; ring,
        show 4 * (B + 1) ^ 3 = 4 * B ^ 3 + 12 * B ^ 2 + 12 * B + 4 by ring]; omega
    simp only [w, List.length_map, List.length_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    exact htot3.trans (Nat.mul_le_mul_left 4 hB3)
  · have hB_sp : spB I = B := rfl; have hL_sp : encodeSchmidtPartition I = L := rfl
    simp only [spVerify_def, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, hB_sp, hL_sp]
    have ⟨hL0, hWFp⟩ := (isWellFormed_iff_enc I).mp hWF
    rw [← spB_def, hB_sp] at hWFp
    refine ⟨⟨⟨⟨⟨⟨hL0, hWFp⟩, ⟨by
        rw [hw_U 0 (Nat.zero_le B) 0 (Nat.zero_le B)]; simp [kFn, encBitIdx_zero],
        fun p hp ↦ by rw [hw_U 0 (Nat.zero_le B) (p + 1) (by omega),
          hw_U 0 (Nat.zero_le B) p (by omega)]; simp [kFn, encBitIdx_succ]⟩⟩,
        ⟨by rw [hw_inT 0 (Nat.zero_le B)]; rfl, fun p hp ↦ by
          rw [hw_inT (p + 1) (by omega), hw_inT p (by omega)]; rfl⟩⟩,
      fun r hr ↦ ⟨by rw [hw_PT 0 (Nat.zero_le B) r hr]; exact hbit_one r hr,
        by rw [hw_PF 0 (Nat.zero_le B) r hr]; exact hbit_one r hr⟩⟩,
      fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
    · by_cases hbr : L.getD (2 * p) false = true ∨ spInTFn L p = true
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by rw [hw_inT p (by omega)]; exact hbr) hnot]
        have hstep_eq : spStepProd L side B (p + 1) = spStepProd L side B p := by
          rcases hbr with h | h <;> rw [spStepProd, h] <;> simp
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
        exact ⟨fun r hr ↦ by
            rw [hw_PT (p + 1) (by omega) r hr, hw_PT p (by omega) r hr]
            dsimp only [ptVal]; rw [hstep_eq],
          fun r hr ↦ by
            rw [hw_PF (p + 1) (by omega) r hr, hw_PF p (by omega) r hr]
            dsimp only [pfVal]; rw [hstep_eq]⟩
      · push Not at hbr
        have hLf : L.getD (2 * p) false = false := Bool.eq_false_iff.mpr hbr.1
        have hTf : spInTFn L p = false := Bool.eq_false_iff.mpr hbr.2
        rw [ite_eq_right_iff.mpr fun hor ↦ by
          rw [hw_inT p (by omega)] at hor
          rcases hor with h | h <;> [rw [hLf] at h; rw [hTf] at h] <;> cases h]
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        let sd := side p; let M := if sd then ptVal (p + 1) else pfVal (p + 1)
        let A := if sd then bitOf (ptVal p) else bitOf (pfVal p)
        let C := if sd then bitOf (ptVal (p + 1)) else bitOf (pfVal (p + 1))
        let A0 := if sd then ptVal p else pfVal p
        let d := bitsVal B (spDigit L (encBitIdx L p) p)
        have hstep_eq : spStepProd L side B (p + 1) =
            if side p then (ptVal p * d, pfVal p) else (ptVal p, pfVal p * d) := by
          simp only [spStepProd, hLf, hTf, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
        have hM_eq : M = A0 * d := by
          by_cases hsd : sd = true <;> simp [M, A0, ptVal, pfVal, hstep_eq, sd, hsd, d]
        have hM_lt : M < 2 ^ B := by by_cases hsd : sd = true <;>
          simp [M, hsd, hpt_lt (p + 1) (by omega), hpf_lt (p + 1) (by omega)]
        have hA_val : bitsVal B A = A0 := by by_cases hsd : sd = true <;> simp [A, A0, hsd,
          bitsVal_bitOf B _ (hpt_lt p (by omega)), bitsVal_bitOf B _ (hpf_lt p (by omega))]
        have hA_eq : ∀ r < B, (if spSide w p then spPT w B p else spPF w B p) r = A r :=
          fun r hr ↦ by rw [hw_side p hp]; by_cases hsd : side p <;>
            simp [A, sd, hsd, hw_PT p (by omega) r hr, hw_PF p (by omega) r hr]
        have hC_eq : ∀ r < B,
            (if spSide w p then spPT w B (p + 1) else spPF w B (p + 1)) r = C r :=
          fun r hr ↦ by rw [hw_side p hp]; by_cases hsd : side p <;>
            simp [C, sd, hsd, hw_PT (p + 1) (by omega) r hr, hw_PF (p + 1) (by omega) r hr]
        have hno : ∀ r < B, ∀ s < B,
            A r = true → spDigit L (encBitIdx L p) p s = true → r + s < B := by
          intro r hr s hs har hds; by_contra hge
          have hpow_le : 2 ^ (r + s) ≤ M := by
            rw [hM_eq, pow_add, ← hA_val]
            exact Nat.mul_le_mul (pow_le_bitsVal hr har) (pow_le_bitsVal hs hds)
          have : 2 ^ B ≤ 2 ^ (r + s) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hcol_eq : ∀ j, spColMul w L B p j = cMul p j := fun j ↦ by
          simp only [spColMul_def, cMul, colMul_def]; congr 1
          refine List.filter_congr fun r hr ↦ ?_
          have hrB := List.mem_range.mp hr
          rw [← bool_ite_fun_apply, hA_eq r hrB, hw_U 0 (Nat.zero_le B) p (by omega)]
          dsimp only [kFn]; simp only [↓reduceIte]; rfl
        have hsum_c : (∑ j ∈ Finset.range B, cMul p j * 2 ^ j) = M := by
          rw [show (∑ j ∈ Finset.range B, cMul p j * 2 ^ j) =
            ∑ j ∈ Finset.range B, colMul A (spDigit L (encBitIdx L p) p) B j * 2 ^ j from rfl,
            sum_colMul A (spDigit L (encBitIdx L p) p) B hno, hA_val, ← hM_eq]
        have hcarry_sum := sum_col_eq_bits_add_carry (cMul p) (carryRec (cMul p)) B
          (carryRec_zero _) (fun j _ ↦ carryRec_succ _ j)
        rw [hsum_c] at hcarry_sum
        have hkB0 : carryRec (cMul p) B = 0 := by
          by_contra hne
          have hle_b : 2 ^ B ≤ carryRec (cMul p) B * 2 ^ B := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hkB0, zero_mul, add_zero] at hcarry_sum
        have hC_val : bitsVal B C = M := by by_cases hsd : sd = true <;> simp [C, M, hsd,
          bitsVal_bitOf B _ (hpt_lt (p + 1) (by omega)),
          bitsVal_bitOf B _ (hpf_lt (p + 1) (by omega))]
        have hbits_eq : ∀ j < B,
            (carryRec (cMul p) j + cMul p j) % 2 = if C j then 1 else 0 := by
          refine (bits_eq_of_sum_eq (fun j ↦ (carryRec (cMul p) j + cMul p j) % 2)
            (fun j ↦ if C j then 1 else 0) B 0 0
            (fun j _ ↦ ⟨Nat.mod_lt _ (by decide), by cases C j <;> decide⟩) ?_).1
          simp only [zero_mul, add_zero]; rw [← hcarry_sum, ← hC_val, bitsVal_def]
          exact Finset.sum_congr rfl fun j _ ↦ by cases C j <;> simp
        refine ⟨⟨⟨⟨fun r hr ↦ ?_, fun r hr s hs ↦ ?_⟩, ?_⟩, ?_⟩, fun j hj ↦ ?_⟩
        · rw [hw_side p hp]; by_cases hsd : side p <;>
            simp [hsd, hw_PT (p + 1) (by omega) r hr, hw_PT p (by omega) r hr,
              hw_PF (p + 1) (by omega) r hr, hw_PF p (by omega) r hr, ptVal, pfVal, hstep_eq]
        · rw [hA_eq r hr, hw_U 0 (Nat.zero_le B) p (by omega)]; dsimp only [kFn]
          simp only [↓reduceIte]
          by_cases hbad : A r = true ∧ spDigit L (encBitIdx L p) p s = true
          · exact Or.inr (hno r hr s hs hbad.1 hbad.2)
          · left; exact Bool.eq_false_iff.mpr (by simpa [Bool.and_eq_true] using hbad)
        · rw [hw_U (p + 1) (by omega) 0 (Nat.zero_le B)]; simp [kFn]
        · rw [hw_U (p + 1) (by omega) B le_rfl]; simp [kFn, hkB0]
        · rw [hw_U (p + 1) (by omega) (j + 1) (by omega), hw_U (p + 1) (by omega) j (by omega),
            hcol_eq j]; simp only [kFn, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, carryRec_succ, true_and]; rw [hbits_eq j hj, hC_eq j hj]
    · rw [hw_inT p (by omega)]
      by_cases hit : spInTFn L p = true ∧ L.getD (2 * p) false = false
      · have hpm : p = m₀ := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := ((getD_enc_cons I.target I.dims p).1 hlt).1
            rw [← hL_eq] at h1; rw [h1] at hit; cases hit.2
          · have h1 := hinT_gt p (by omega); rw [h1] at hit; cases hit.1
        subst hpm
        have hdig : bitsVal B (spDigit L (spU w B 0 m₀) m₀) = I.target := by
          rw [hw_U 0 (Nat.zero_le B) m₀ (by omega)]; dsimp only [kFn]; simp only [↓reduceIte]
          rw [hL_eq, (encBitIdx_cons I.target I.dims).1 m₀ le_rfl]
          simpa only [zero_add] using bitsVal_spDigit_block
            (L := encodeBinaryNatList (I.target :: I.dims)) (B := B) (off := 0) (d := I.target)
            (by rw [hB_eq]; omega) fun r hr ↦ by
              rw [zero_add]; exact ((getD_enc_cons I.target I.dims r).1 hr).2
        right; rw [spLeBits_iff, spLeBits_iff, hdig,
          bitsVal_congr (fun r hr ↦ hw_PT B le_rfl r hr),
          bitsVal_congr (fun r hr ↦ hw_PF B le_rfl r hr),
          bitsVal_bitOf B _ (hpt_lt B le_rfl), bitsVal_bitOf B _ (hpf_lt B le_rfl),
          hpr_eq.1, hpr_eq.2]; exact ⟨hET, hEF⟩
      · left; by_cases h1 : spInTFn L p = true
        · have h2 : L.getD (2 * p) false = true := by
            by_contra hf; exact hit ⟨h1, Bool.eq_false_iff.mpr hf⟩
          rw [h1, h2]; rfl
        · rw [Bool.eq_false_iff.mpr h1]; rfl

end Papers.arxiv_2411_02473
