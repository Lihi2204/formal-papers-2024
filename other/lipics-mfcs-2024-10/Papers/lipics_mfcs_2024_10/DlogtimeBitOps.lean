module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeArithOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Bitwise, Shift, Doubling, and Header-Parsing Subroutines (`DlogtimeBitOps`)

Extends `DlogtimeArithOps` with verified `O(binLen n + 1)` `TMBlock` subroutines needed to compile
`FO(≤, +, ×, BIT)`-uniform circuit families to `Dlogtime`-uniformity:
- Arithmetic width bounds (`add_two_le_two_pow_binLen_succ`, `two_pow_binLen_succ_le_sq`,
  `isBinTape_of_readIdxAddr`).
- `workBitAtBinIdx`: tests `BIT(x, y)` in `O(wx + wy)` amortized steps via binary decrement of `y`.
- `workShiftRight1`: divides a work-tape binary integer by `2` in `O(w)` steps.
- `workUnaryToBin`, `workDoubleUnary`, `workMulPow2Unary`: unary-to-binary conversion and geometric
  doubling `1^h ↦ 1^(h * 2^d)`.
- `clearIdxBlock`: clears `idxTape` back to blank.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Bit-Width Bounds and `IsBinTape` Reconstruction -/

theorem add_two_le_two_pow_binLen_succ (n : ℕ) : n + 2 ≤ 2 ^ (binLen n + 1) := by
  have h1 : n < 2 ^ binLen n := lt_two_pow_binLen n
  have h2 : 1 ≤ 2 ^ binLen n := Nat.one_le_two_pow
  rw [pow_succ']
  omega

theorem two_pow_binLen_succ_le_sq (n : ℕ) : 2 ^ (binLen n + 1) ≤ (n + 2) ^ 2 := by
  cases n with
  | zero => decide
  | succ n' =>
      have hpos : 0 < n' + 1 := Nat.succ_pos n'
      have h1 : 2 ^ (binLen (n' + 1) - 1) ≤ n' + 1 := two_pow_pred_le_of_pos hpos
      have hb : 1 ≤ binLen (n' + 1) := binLen_pos_iff.mpr hpos
      have hpow : 2 ^ (binLen (n' + 1) + 1) = 4 * 2 ^ (binLen (n' + 1) - 1) := by
        have hadd : 2 + (binLen (n' + 1) - 1) = binLen (n' + 1) + 1 := by omega
        rw [← hadd, pow_add]
        norm_num
      rw [hpow]
      nlinarith

theorem isBinTape_of_readIdxAddr {f : ℤ → RATMSym} {w b x : ℕ}
    (hbits : ∀ i : ℕ, i < w → f i = .zero ∨ f i = .one)
    (hout : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → f z = .blank)
    (hwb : w ≤ b) (hread : readIdxAddr b f = x) :
    IsBinTape f w x := by
  let s := ∑ i ∈ Finset.range w, (if f i = .one then 1 else 0) * 2 ^ i
  have hs : IsBinTape f w s := ⟨hbits, hout, rfl⟩
  have hr : readIdxAddr b f = s := readIdxAddr_of_isBinTape hs hwb
  rw [hread] at hr
  exact ⟨hbits, hout, hr.symm⟩

private theorem geom_sum_two_pow (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-! ### Bit Lookup `BIT(x, y)` in `O(wx + wy)` Amortized Steps (`workBitAtBinIdx`) -/

/-- Number of trailing `.zero` cells on `f` starting at `r` (up to `fuel`). -/
@[expose] def trailingZeros (f : ℤ → RATMSym) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r => if f r = .zero then 1 + trailingZeros f fuel (r + 1) else 0

private theorem trailingZeros_add_of_lt {f : ℤ → RATMSym} {w : ℕ}
    (h : IsBinTape f w 0) :
    ∀ m r, r + m = w → trailingZeros f (m + 1) r = m := by
  intro m
  induction m with
  | zero =>
      intro r hr
      have hb : f (r : ℤ) = .blank := h.2.1 r (Or.inr (by omega))
      simp [trailingZeros, hb]
  | succ m ih =>
      intro r hr
      have hrw : r < w := by omega
      have h01 := h.1 r hrw
      have hne1 : f (r : ℕ) ≠ .one := by
        intro h1
        have hsum : ∑ i ∈ Finset.range w, (if f i = .one then 1 else 0) * 2 ^ i = 0 := h.2.2
        have hle : (if f (r : ℕ) = .one then 1 else 0) * 2 ^ r ≤
            ∑ i ∈ Finset.range w, (if f i = .one then 1 else 0) * 2 ^ i :=
          Finset.single_le_sum (f := fun i : ℕ ↦ (if f (i : ℤ) = .one then 1 else 0) * 2 ^ i)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hrw)
        rw [hsum, h1] at hle
        simp only [↓reduceIte, one_mul] at hle
        have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      have hz : f (r : ℕ) = .zero := by
        rcases h01 with hz | h1
        · exact hz
        · exact absurd h1 hne1
      rw [trailingZeros]
      simp only [hz, ↓reduceIte, ih (r + 1) (by omega)]
      ring

private theorem trailingZeros_pos_spec {f : ℤ → RATMSym} {w y : ℕ}
    (hy : IsBinTape f w y) (hpos : 0 < y) :
    let s := trailingZeros f (w + 1) 0
    s < w ∧ (∀ j < s, f j = .zero) ∧ f s = .one := by
  have hex : ∃ j < w, f j = .one := by
    by_contra hnone
    push Not at hnone
    have hsum : ∑ i ∈ Finset.range w, (if f i = .one then 1 else 0) * 2 ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [hnone i (Finset.mem_range.mp hi)]
    rw [hy.2.2] at hsum
    omega
  have hrec : ∀ m r, r + m = w → (∃ j, r ≤ j ∧ j < w ∧ f j = .one) →
      let s := trailingZeros f (m + 1) r
      r + s < w ∧ (∀ j, r ≤ j → j < r + s → f j = .zero) ∧ f (r + s : ℕ) = .one := by
    intro m
    induction m with
    | zero =>
        intro r hr ⟨j, hjr, hjw, _⟩
        omega
    | succ m ih =>
        intro r hr ⟨j, hjr, hjw, hj1⟩
        have hrw : r < w := by omega
        rcases hy.1 r hrw with hzr | h1r
        · have hj_gt : r + 1 ≤ j := by
            rcases Nat.eq_or_lt_of_le hjr with rfl | hlt
            · rw [hzr] at hj1; cases hj1
            · exact hlt
          obtain ⟨h1, h2, h3⟩ := ih (r + 1) (by omega) ⟨j, hj_gt, hjw, hj1⟩
          rw [trailingZeros]
          simp only [hzr, ↓reduceIte]
          refine ⟨by omega, ?_, ?_⟩
          · intro u hur hu
            rcases Nat.eq_or_lt_of_le hur with rfl | hgt
            · exact hzr
            · exact h2 u hgt (by omega)
          · convert h3 using 2; omega
        · have hne0 : f (r : ℤ) ≠ .zero := by rw [h1r]; decide
          rw [trailingZeros]
          simp only [hne0, ↓reduceIte]
          refine ⟨by omega, fun u hu1 hu2 ↦ by omega, by simpa using h1r⟩
  simpa using hrec w 0 (zero_add w) (let ⟨j, hj1, hj2⟩ := hex; ⟨j, Nat.zero_le _, hj1, hj2⟩)

private theorem isBinTape_dec {f f' : ℤ → RATMSym} {w y s : ℕ}
    (hf : IsBinTape f w y) (hsw : s < w)
    (h0 : ∀ i < s, f i = .zero ∧ f' i = .one)
    (hs1 : f s = .one) (hfs' : f' s = .zero)
    (hrest : ∀ z : ℤ, z < 0 ∨ (s + 1 : ℤ) ≤ z → f' z = f z) :
    0 < y ∧ IsBinTape f' w (y - 1) ∧ ∀ u ≤ s, 2 ^ u ∣ y := by
  have hy_ge : 2 ^ s ≤ y := by
    have hle : (if f (s : ℕ) = .one then 1 else 0) * 2 ^ s ≤
        ∑ i ∈ Finset.range w, (if f i = .one then 1 else 0) * 2 ^ i :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (if f (i : ℤ) = .one then 1 else 0) * 2 ^ i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hsw)
    rw [hf.2.2, hs1] at hle
    simpa using hle
  have hpos : 0 < y := lt_of_lt_of_le (Nat.two_pow_pos (w := s)) hy_ge
  have hsplit : ∀ g : ℤ → RATMSym, (∀ i, s < i → i < w → g i = f i) →
      ∑ i ∈ Finset.range w, (if g i = .one then 1 else 0) * 2 ^ i =
        (∑ i ∈ Finset.range s, (if g i = .one then 1 else 0) * 2 ^ i) +
        (if g s = .one then 1 else 0) * 2 ^ s +
        ∑ i ∈ Finset.Ico (s + 1) w, (if f i = .one then 1 else 0) * 2 ^ i := by
    intro g hg
    have hIco : Finset.range w = Finset.range (s + 1) ∪ Finset.Ico (s + 1) w := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ico (s + 1) w) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_union hdisj, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Ico.mp hi with ⟨hsi, hiw⟩
    rw [hg i hsi hiw]
  have hf_sum := hsplit f (fun _ _ _ ↦ rfl)
  have hf'_sum := hsplit f' (fun i hsi _ ↦ hrest i (Or.inr (by omega)))
  have hpref0 : ∑ i ∈ Finset.range s, (if f i = .one then 1 else 0) * 2 ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [(h0 i (Finset.mem_range.mp hi)).1]; simp
  have hpref1 : ∑ i ∈ Finset.range s, (if f' i = .one then 1 else 0) * 2 ^ i = 2 ^ s - 1 := by
    have hones : ∑ i ∈ Finset.range s, (if f' i = .one then 1 else 0) * 2 ^ i =
        ∑ i ∈ Finset.range s, 2 ^ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [(h0 i (Finset.mem_range.mp hi)).2]; simp
    rw [hones]
    have hgeom := geom_sum_two_pow s
    omega
  rw [hf.2.2, hpref0, hs1] at hf_sum
  rw [hpref1, hfs'] at hf'_sum
  have hzero_ite : (if RATMSym.zero = .one then 1 else 0) = 0 := by decide
  rw [hzero_ite, zero_mul] at hf'_sum
  simp only [↓reduceIte, one_mul, zero_add] at hf_sum hf'_sum
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hy_sub : ∑ i ∈ Finset.range w, (if f' i = .one then 1 else 0) * 2 ^ i = y - 1 := by
    omega
  have hbits' : ∀ i : ℕ, i < w → f' i = .zero ∨ f' i = .one := by
    intro i hi
    rcases lt_trichotomy i s with his | rfl | hsi
    · exact Or.inr (h0 i his).2
    · exact Or.inl hfs'
    · rw [hrest i (Or.inr (by omega))]
      exact hf.1 i hi
  have hout' : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → f' z = .blank := by
    intro z hz
    have hz' : z < 0 ∨ (s + 1 : ℤ) ≤ z := by
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    rw [hrest z hz']
    exact hf.2.1 z hz
  have hdvd : ∀ u ≤ s, 2 ^ u ∣ y := by
    intro u hu
    have hdiv_hi : 2 ^ u ∣ ∑ i ∈ Finset.Ico (s + 1) w, (if f i = .one then 1 else 0) * 2 ^ i :=
      Finset.dvd_sum fun i hi ↦ by
        rcases Finset.mem_Ico.mp hi with ⟨hsi, _⟩
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
    have hdiv_s : 2 ^ u ∣ 2 ^ s := Nat.pow_dvd_pow 2 hu
    have hy_eq : y = 2 ^ s + ∑ i ∈ Finset.Ico (s + 1) w, (if f i = .one then 1 else 0) * 2 ^ i :=
      hf_sum
    rw [hy_eq]
    exact Nat.dvd_add hdiv_s hdiv_hi
  exact ⟨hpos, ⟨hbits', hout', hy_sub⟩, hdvd⟩

/-- One step of `workBitAtBinIdx`: scans `yTape` for the least-significant `1`. If found (`y > 0`),
decrements `yTape` by `1` and moves `xTape` right by `1`. If `y = 0`, rewinds `yTape` and records
bit `ws xTape` in `flag 0`. -/
@[expose] def workDecOrReadStep {k : ℕ} (xTape yTape flag : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws yTape = .zero)) (workMoveRight yTape))
    (ifElse (fun _ ws _ ↦ decide (ws yTape = .one))
      (seq (workWrite yTape .zero .left)
        (seq (whileLoop (fun _ ws _ ↦ decide (ws yTape ≠ .blank))
            (workWrite yTape .one .left))
          (seq (workMoveRight yTape) (workMoveRight xTape))))
      (seq (rewindFromEndWork yTape)
        (workAct2 xTape flag
          (fun _ sx _ ↦ ((sx, .stay), (if sx = .one then .one else .zero, .stay))))))

/-- Compute `BIT(x, y)` from LSB-first binary tapes `xTape` and `yTape` into `flag 0`
(`.one` iff `bitOf x y = 1`, `.zero` otherwise) in `O(wx + wy)` amortized steps. -/
@[expose] def workBitAtBinIdx {k : ℕ} (xTape yTape flag : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws flag = .blank) && decide (ws xTape ≠ .blank))
      (workDecOrReadStep xTape yTape flag))
    (seq
      (ifElse (fun _ ws _ ↦ decide (ws flag = .blank))
        (workWrite flag .zero .stay) (noop k))
      (rewindAnyWork xTape))

private theorem haltsWith_scanZerosRight {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym)
    (ts : RATMTapes k) (s : ℕ) (h0 : ∀ j < s, ts.workTapes i j = .zero)
    (hs : ts.workTapes i s ≠ .zero) :
    ∀ m r t₁, r + m = s →
      (whileLoop (fun _ ws _ ↦ decide (ws i = .zero)) (workMoveRight i)).HaltsAt
        inp t₁ (setWorkTape ts i (ts.workTapes i) r) (2 * m + 1)
        (setWorkTape ts i (ts.workTapes i) s) := by
  intro m
  induction m with
  | zero =>
      intro r t₁ hr
      have hrs : r = s := by omega
      subst hrs
      simpa using haltsAt_whileLoop_false
        (A := workMoveRight i) (inp := inp) (t₀ := t₁)
        (ts := setWorkTape ts i (ts.workTapes i) r)
        (by simp [hs])
  | succ m ih =>
      intro r t₁ hr
      have hrs : r < s := by omega
      have hc : decide ((setWorkTape ts i (ts.workTapes i) r).workTapes i
          ((setWorkTape ts i (ts.workTapes i) r).workHeads i) = .zero) = true := by
        simp [h0 r hrs]
      have hmv : (workMoveRight i).HaltsAt inp (t₁ + 1)
          (setWorkTape ts i (ts.workTapes i) r) 1
          (setWorkTape ts i (ts.workTapes i) (r + 1 : ℕ)) := by
        have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .right)) inp (t₁ + 1)
          (setWorkTape ts i (ts.workTapes i) r)
        dsimp only [workMoveRight]; dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = i <;> simp [hl]
        · funext l; by_cases hl : l = i
          · subst hl; simp [TapeMove.delta]
          · simp [hl]
      have hrest := ih (r + 1) (t₁ + 2) (by omega)
      have hstep := haltsAt_whileLoop_step hc hmv (by convert hrest using 2)
      convert hstep using 1; omega

private theorem haltsWith_fillOnesLeft {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym)
    (ts : RATMTapes k) (s : ℕ)
    (hnon : ∀ j : ℕ, j < s → ts.workTapes i j ≠ .blank)
    (hleft : ts.workTapes i (-1) = .blank) :
    ∀ m t₁, m ≤ s →
      let partF : ℕ → ℤ → RATMSym := fun u z ↦
        if (u : ℤ) ≤ z ∧ z < (s : ℤ) then .one else ts.workTapes i z
      (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workWrite i .one .left)).HaltsAt
        inp t₁ (setWorkTape ts i (partF m) ((m : ℤ) - 1)) (2 * m + 1)
        (setWorkTape ts i (partF 0) (-1)) := by
  intro m
  induction m with
  | zero =>
      intro t₁ _
      dsimp only
      let f0' : ℤ → RATMSym := fun z ↦
        if ((0 : ℕ) : ℤ) ≤ z ∧ z < (s : ℤ) then .one else ts.workTapes i z
      have hcond : decide ((setWorkTape ts i f0' (((0 : ℕ) : ℤ) - 1)).workTapes i
          ((setWorkTape ts i f0' (((0 : ℕ) : ℤ) - 1)).workHeads i) ≠ .blank) = false := by
        simp [f0', hleft]
      exact haltsAt_whileLoop_false hcond
  | succ m ih =>
      intro t₁ hm
      dsimp only
      set partF : ℕ → ℤ → RATMSym := fun u z ↦
        if (u : ℤ) ≤ z ∧ z < (s : ℤ) then .one else ts.workTapes i z
      have hm_lt : m < s := by omega
      have hcond : decide ((setWorkTape ts i (partF (m + 1)) (((m + 1 : ℕ) : ℤ) - 1)).workTapes i
          ((setWorkTape ts i (partF (m + 1)) (((m + 1 : ℕ) : ℤ) - 1)).workHeads i) ≠ .blank) =
          true := by
        simp [partF, hnon m hm_lt]
      have hmv : (workWrite i .one .left).HaltsAt inp (t₁ + 1)
          (setWorkTape ts i (partF (m + 1)) (((m + 1 : ℕ) : ℤ) - 1)) 1
          (setWorkTape ts i (partF m) ((m : ℤ) - 1)) := by
        have hact := haltsAt_workAct i (fun _ _ ↦ (.one, .left)) inp (t₁ + 1)
          (setWorkTape ts i (partF (m + 1)) (((m + 1 : ℕ) : ℤ) - 1))
        dsimp only [workWrite]; dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hl : l = i
          · subst hl
            simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self, partF]
            by_cases hzm : z = (m : ℤ)
            · subst hzm; simp [hm_lt]
            · rw [Function.update_of_ne (by simpa using hzm)]
              split_ifs <;> first | rfl | omega
          · simp [hl]
        · funext l; by_cases hl : l = i
          · subst hl; simp [TapeMove.delta]; omega
          · simp [hl]
      have hrest := ih (t₁ + 2) (by omega)
      have hstep := haltsAt_whileLoop_step hcond hmv (by convert hrest using 2)
      convert hstep using 1; omega

/-- Canonical tape after decrementing a non-zero `wy`-bit binary tape by 1. -/
@[expose] def decBinTape (f : ℤ → RATMSym) (wy : ℕ) : ℤ → RATMSym :=
  let s := trailingZeros f (wy + 1) 0
  fun z ↦ if 0 ≤ z ∧ z < (s : ℤ) then .one else if z = (s : ℤ) then .zero else f z

private theorem decBinTape_lt {f : ℤ → RATMSym} {wy i : ℕ}
    (hi : i < trailingZeros f (wy + 1) 0) : decBinTape f wy i = .one := by
  dsimp only [decBinTape]; split_ifs <;> first | omega | rfl

private theorem decBinTape_eq {f : ℤ → RATMSym} {wy : ℕ} :
    decBinTape f wy (trailingZeros f (wy + 1) 0) = .zero := by
  dsimp only [decBinTape]; split_ifs <;> first | omega | rfl

private theorem decBinTape_ge {f : ℤ → RATMSym} {wy : ℕ} {z : ℤ}
    (hz : z < 0 ∨ (trailingZeros f (wy + 1) 0 + 1 : ℤ) ≤ z) : decBinTape f wy z = f z := by
  dsimp only [decBinTape]; split_ifs <;> first | omega | rfl

private theorem haltsWith_decStep_pos {k : ℕ} {xTape yTape flag : Fin k}
    (hxy : xTape ≠ yTape)
    (inp : ℕ → RATMSym) (t₀ wy y r : ℕ) (ts : RATMTapes k)
    (hy : IsBinTape (ts.workTapes yTape) wy y) (hyhd : ts.workHeads yTape = 0)
    (hpos : 0 < y) (hxhd : ts.workHeads xTape = r) :
    let s := trailingZeros (ts.workTapes yTape) (wy + 1) 0
    let f_y' := decBinTape (ts.workTapes yTape) wy
    s < wy ∧
    IsBinTape f_y' wy (y - 1) ∧
    (∀ u ≤ s, 2 ^ u ∣ y) ∧
    (workDecOrReadStep xTape yTape flag).HaltsWith inp t₀ ts (4 * s + 6)
      (setWorkTape (setWorkTape ts yTape f_y' 0) xTape (ts.workTapes xTape) (r + 1 : ℕ)) := by
  intro s f_y'
  obtain ⟨hsw, hs0, hs1⟩ := trailingZeros_pos_spec hy hpos
  have hscan : (whileLoop (fun _ ws _ ↦ decide (ws yTape = .zero))
      (workMoveRight yTape)).HaltsAt inp t₀ ts (2 * s + 1)
      (setWorkTape ts yTape (ts.workTapes yTape) s) := by
    have hr := haltsWith_scanZerosRight yTape inp ts s hs0 (by rw [hs1]; decide) s 0 t₀ (zero_add s)
    convert hr using 2
    exact (setWorkTape_self ts yTape _ rfl _ hyhd.symm).symm
  let f0 := Function.update (ts.workTapes yTape) (s : ℤ) .zero
  let partF : ℕ → ℤ → RATMSym := fun u z ↦
    if (u : ℤ) ≤ z ∧ z < (s : ℤ) then .one else f0 z
  have hf_eq : partF 0 = f_y' := by
    funext z
    change (if ((0 : ℕ) : ℤ) ≤ z ∧ z < (s : ℤ) then RATMSym.one else f0 z) =
      if 0 ≤ z ∧ z < (s : ℤ) then .one else if z = (s : ℤ) then .zero else ts.workTapes yTape z
    dsimp only [f0]
    by_cases hzs : z = (s : ℤ)
    · subst hzs; simp
    · rw [Function.update_of_ne hzs]
      split_ifs <;> first | omega | rfl
  have hwr0 : (workWrite yTape .zero .left).HaltsAt inp (t₀ + (2 * s + 1) + 1)
      (setWorkTape ts yTape (ts.workTapes yTape) s) 1
      (setWorkTape ts yTape (partF s) ((s : ℤ) - 1)) := by
    have hact := haltsAt_workAct yTape (fun _ _ ↦ (.zero, .left)) inp
      (t₀ + (2 * s + 1) + 1) (setWorkTape ts yTape (ts.workTapes yTape) s)
    dsimp only [workWrite]; dsimp only at hact
    convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = yTape
      · subst hl; simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self, partF, f0]
        by_cases hzs : z = (s : ℤ)
        · subst hzs; simp
        · rw [Function.update_of_ne hzs]
          split_ifs <;> first | rfl | omega
      · simp [hl]
    · funext l; by_cases hl : l = yTape
      · subst hl; simp [TapeMove.delta]; omega
      · simp [hl]
  have hfill : (whileLoop (fun _ ws _ ↦ decide (ws yTape ≠ .blank))
      (workWrite yTape .one .left)).HaltsAt inp (t₀ + (2 * s + 1) + 1 + 1)
      (setWorkTape ts yTape (partF s) ((s : ℤ) - 1)) (2 * s + 1)
      (setWorkTape ts yTape f_y' (-1)) := by
    have hnon : ∀ j < s, f0 j ≠ .blank := by
      intro j hj
      dsimp only [f0]
      rw [Function.update_of_ne (by omega : (j : ℤ) ≠ s)]
      simp [hs0 j hj]
    have hleft : f0 (-1) = .blank := by
      dsimp only [f0]
      rw [Function.update_of_ne (by omega : (-1 : ℤ) ≠ s)]
      exact hy.2.1 (-1) (Or.inl (by omega))
    have hr := haltsWith_fillOnesLeft yTape inp (setWorkTape ts yTape f0 0) s
      (fun j hj ↦ by simp [hnon j hj]) (by simp [hleft]) s (t₀ + (2 * s + 1) + 1 + 1) le_rfl
    rw [← hf_eq]
    simpa [partF] using hr
  have hmvY : (workMoveRight yTape).HaltsAt inp (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1))
      (setWorkTape ts yTape f_y' (-1)) 1 (setWorkTape ts yTape f_y' 0) := by
    have hact := haltsAt_workAct yTape (fun _ sym ↦ (sym, .right)) inp
      (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1)) (setWorkTape ts yTape f_y' (-1))
    dsimp only [workMoveRight]; dsimp only at hact
    convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = yTape
      · subst hl; simp
      · simp [hl]
    · funext l; by_cases hl : l = yTape
      · subst hl; simp [TapeMove.delta]
      · simp [hl]
  have hmvX : (workMoveRight xTape).HaltsAt inp
      (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1) + 1)
      (setWorkTape ts yTape f_y' 0) 1
      (setWorkTape (setWorkTape ts yTape f_y' 0) xTape (ts.workTapes xTape) (r + 1 : ℕ)) := by
    have hact := haltsAt_workAct xTape (fun _ sym ↦ (sym, .right)) inp
      (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1) + 1) (setWorkTape ts yTape f_y' 0)
    dsimp only [workMoveRight]; dsimp only at hact
    convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = xTape
      · subst hl; simp [hxy]
      · simp [hl]
    · funext l; by_cases hl : l = xTape
      · subst hl; simp [hxy, hxhd, TapeMove.delta]
      · simp [hl]
  have hif : (ifElse (fun _ ws _ ↦ decide (ws yTape = .one))
      (seq (workWrite yTape .zero .left)
        (seq (whileLoop (fun _ ws _ ↦ decide (ws yTape ≠ .blank))
            (workWrite yTape .one .left))
          (seq (workMoveRight yTape) (workMoveRight xTape))))
      (seq (rewindFromEndWork yTape)
        (workAct2 xTape flag
          (fun _ sx _ ↦ ((sx, .stay), (if sx = .one then .one else .zero, .stay)))))).HaltsAt
      inp (t₀ + (2 * s + 1)) (setWorkTape ts yTape (ts.workTapes yTape) s)
      (1 + (1 + ((2 * s + 1) + (1 + 1))))
      (setWorkTape (setWorkTape ts yTape f_y' 0) xTape (ts.workTapes xTape) (r + 1 : ℕ)) := by
    refine haltsAt_ifElse_true
      (by simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self]; rw [hs1]; decide) ?_
    have hmvYX := haltsAt_seq (by convert hmvY using 2) hmvX
    refine haltsAt_seq hwr0 (haltsAt_seq (by convert hfill using 2) hmvYX)
  have hseq := haltsAt_seq hscan hif
  have hbin' : IsBinTape f_y' wy (y - 1) ∧ ∀ u ≤ s, 2 ^ u ∣ y :=
    (isBinTape_dec hy hsw (fun i hi ↦ ⟨hs0 i hi, decBinTape_lt hi⟩) hs1 decBinTape_eq
      (fun _ hz ↦ decBinTape_ge hz)).2
  exact ⟨hsw, hbin'.1, hbin'.2, ⟨_, by omega, hseq⟩⟩

private theorem haltsWith_decStep_zero {k : ℕ} {xTape yTape flag : Fin k}
    (hxy : xTape ≠ yTape) (hxf : xTape ≠ flag) (hyf : yTape ≠ flag)
    (inp : ℕ → RATMSym) (t₀ wy : ℕ) (ts : RATMTapes k)
    (hy : IsBinTape (ts.workTapes yTape) wy 0) (hyhd : ts.workHeads yTape = 0)
    (hflhd : ts.workHeads flag = 0) :
    (workDecOrReadStep xTape yTape flag).HaltsWith inp t₀ ts (4 * wy + 7)
      (setWorkTape ts flag (Function.update (ts.workTapes flag) 0
        (if ts.workTapes xTape (ts.workHeads xTape) = .one then .one else .zero))
        0) := by
  have h0 : ∀ j < wy, ts.workTapes yTape j = .zero := by
    intro j hj
    rcases hy.1 j hj with hz | h1
    · exact hz
    · have hle : (if ts.workTapes yTape j = .one then 1 else 0) * 2 ^ j ≤
          ∑ i ∈ Finset.range wy, (if ts.workTapes yTape i = .one then 1 else 0) * 2 ^ i :=
        Finset.single_le_sum
          (f := fun i : ℕ ↦ (if ts.workTapes yTape (i : ℤ) = .one then 1 else 0) * 2 ^ i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj)
      rw [hy.2.2, h1] at hle
      simp only [↓reduceIte, one_mul] at hle
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
  have hend : ts.workTapes yTape wy = .blank := hy.2.1 wy (Or.inr le_rfl)
  have hscan : (whileLoop (fun _ ws _ ↦ decide (ws yTape = .zero))
      (workMoveRight yTape)).HaltsAt inp t₀ ts (2 * wy + 1)
      (setWorkTape ts yTape (ts.workTapes yTape) wy) := by
    have hr := haltsWith_scanZerosRight yTape inp ts wy h0 (by rw [hend]; decide) wy 0 t₀
      (zero_add wy)
    convert hr using 2
    exact (setWorkTape_self ts yTape _ rfl _ hyhd.symm).symm
  have hrew : (rewindFromEndWork yTape).HaltsWith inp (t₀ + (2 * wy + 1) + 1)
      (setWorkTape ts yTape (ts.workTapes yTape) wy) (2 * wy + 4) ts := by
    have hr := haltsWith_rewindFromEndWork yTape inp (t₀ + (2 * wy + 1) + 1) wy
      (setWorkTape ts yTape (ts.workTapes yTape) wy)
      (fun j hj ↦ by simp [h0 j hj]) (by simp [hy.2.1 (-1) (Or.inl (by omega))])
      (by simp)
    simpa [setWorkTape_self ts yTape _ rfl 0 hyhd.symm] using hr
  rcases hrew with ⟨sr, hsr, hr_at⟩
  have hact2 : (workAct2 xTape flag
      (fun _ sx _ ↦ ((sx, .stay), (if sx = .one then .one else .zero, .stay)))).HaltsAt
      inp (t₀ + (2 * wy + 1) + 1 + sr) ts 1
      (setWorkTape ts flag (Function.update (ts.workTapes flag) 0
        (if ts.workTapes xTape (ts.workHeads xTape) = .one then .one else .zero)) 0) := by
    have hact := haltsAt_workAct2 hxf
      (fun _ sx _ ↦ ((sx, .stay), (if sx = .one then .one else .zero, .stay)))
      inp (t₀ + (2 * wy + 1) + 1 + sr) ts
    dsimp only at hact
    convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hl : l = flag
      · subst hl; simp [hflhd]
      · by_cases hlx : l = xTape
        · subst hlx; simp [hxf]
        · simp [hl, hlx]
    · funext l
      by_cases hl : l = flag
      · subst hl; simp [hflhd, TapeMove.delta]
      · by_cases hlx : l = xTape
        · subst hlx; simp [hxf, TapeMove.delta]
        · simp [hl, hlx]
  have hif : (ifElse (fun _ ws _ ↦ decide (ws yTape = .one))
      (seq (workWrite yTape .zero .left)
        (seq (whileLoop (fun _ ws _ ↦ decide (ws yTape ≠ .blank))
            (workWrite yTape .one .left))
          (seq (workMoveRight yTape) (workMoveRight xTape))))
      (seq (rewindFromEndWork yTape)
        (workAct2 xTape flag
          (fun _ sx _ ↦ ((sx, .stay), (if sx = .one then .one else .zero, .stay)))))).HaltsAt
      inp (t₀ + (2 * wy + 1)) (setWorkTape ts yTape (ts.workTapes yTape) wy) (1 + (sr + 1))
      (setWorkTape ts flag (Function.update (ts.workTapes flag) 0
        (if ts.workTapes xTape (ts.workHeads xTape) = .one then .one else .zero)) 0) :=
    haltsAt_ifElse_false (by simp [hend]) (haltsAt_seq hr_at hact2)
  exact ⟨_, by omega, haltsAt_seq hscan hif⟩

theorem haltsWith_workBitAtBinIdx {k : ℕ} {xTape yTape flag : Fin k}
    (hxy : xTape ≠ yTape) (hxf : xTape ≠ flag) (hyf : yTape ≠ flag)
    (inp : ℕ → RATMSym) (t₀ wx wy x y : ℕ) (ts : RATMTapes k)
    (hx : IsBinTape (ts.workTapes xTape) wx x) (hxhd : ts.workHeads xTape = 0)
    (hy : IsBinTape (ts.workTapes yTape) wy y) (hyhd : ts.workHeads yTape = 0)
    (hfl : IsBlankTape (ts.workTapes flag)) (hflhd : ts.workHeads flag = 0) :
    ∃ f_y', IsBinTape f_y' wy (y - min y wx) ∧
      (workBitAtBinIdx xTape yTape flag).HaltsWith inp t₀ ts (13 * wx + 8 * wy + 20)
        (setWorkTape
          (setWorkTape ts flag
            (Function.update (ts.workTapes flag) 0 (if bitOf x y = 1 then .one else .zero)) 0)
          yTape f_y' 0) := by
  have hx_non : ∀ j < wx, ts.workTapes xTape j ≠ .blank := fun j hj ↦ by
    rcases hx.1 j hj with h | h <;> simp [h]
  let outSym : RATMSym := if bitOf x y = 1 then .one else .zero
  have hout_eq_x :
      (if ts.workTapes xTape (y : ℕ) = .one then RATMSym.one else .zero) = outSym := by
    dsimp only [outSym]
    rcases lt_or_ge y wx with hyx | hyx
    · rw [bitOf_eq_isBinTape hx hyx]
      by_cases h1 : ts.workTapes xTape y = .one <;> simp [h1]
    · rw [bitOf_ge_isBinTape hx hyx, hx.2.1 y (Or.inr (by omega))]
      simp
  let K := min y wx
  let fSeq : ℕ → (ℤ → RATMSym) := Nat.rec (ts.workTapes yTape) (fun _ f ↦ decBinTape f wy)
  let sSeq : ℕ → ℕ := fun r ↦ trailingZeros (fSeq r) (wy + 1) 0
  have hfSeq_spec : ∀ r ≤ K,
      IsBinTape (fSeq r) wy (y - r) ∧
      (r < K → sSeq r < wy ∧ ∀ u ≤ sSeq r, 2 ^ u ∣ (y - r)) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨by simpa [fSeq] using hy, fun hrK ↦ ?_⟩
        have hpos : 0 < y := by omega
        obtain ⟨hsw, hs0, hs1⟩ := trailingZeros_pos_spec hy hpos
        exact ⟨hsw, (isBinTape_dec hy hsw (fun i hi ↦ ⟨hs0 i hi, decBinTape_lt hi⟩)
          hs1 decBinTape_eq (fun _ hz ↦ decBinTape_ge hz)).2.2⟩
    | succ r ih =>
        intro hr1
        obtain ⟨ihBin, _⟩ := ih (by omega)
        have hry : r < y := by omega
        obtain ⟨hsw, hs0, hs1⟩ := trailingZeros_pos_spec ihBin (by omega : 0 < y - r)
        have hbin_next : IsBinTape (fSeq (r + 1)) wy (y - (r + 1)) := by
          have hdec := (isBinTape_dec ihBin hsw (fun i hi ↦ ⟨hs0 i hi, decBinTape_lt hi⟩)
            hs1 decBinTape_eq (fun _ hz ↦ decBinTape_ge hz)).2.1
          change IsBinTape (decBinTape (fSeq r) wy) wy (y - (r + 1))
          convert hdec using 2
        refine ⟨hbin_next, fun hr1K ↦ ?_⟩
        obtain ⟨hsw', hs0', hs1'⟩ :=
          trailingZeros_pos_spec hbin_next (by omega : 0 < y - (r + 1))
        exact ⟨hsw', (isBinTape_dec hbin_next hsw' (fun i hi ↦ ⟨hs0' i hi, decBinTape_lt hi⟩)
          hs1' decBinTape_eq (fun _ hz ↦ decBinTape_ge hz)).2.2⟩
  have hsSeq_sum : ∑ j ∈ Finset.range K, sSeq j ≤ K + wy := by
    let rRev : ℕ → ℕ := fun j ↦ sSeq (K - 1 - j)
    have hrev_sum : ∑ j ∈ Finset.range K, rRev j = ∑ j ∈ Finset.range K, sSeq j :=
      Finset.sum_range_reflect sSeq K
    rw [← hrev_sum]
    refine sum_trailingOnes_le (x₀ := y - K) (L := K) (B := wy) rRev ?_ ?_
    · intro j hj
      exact Nat.le_of_lt (hfSeq_spec (K - 1 - j) (by omega) |>.2 (by omega)).1
    · intro j hj u hu
      have hdiv := (hfSeq_spec (K - 1 - j) (by omega) |>.2 (by omega)).2 u hu
      convert hdiv using 2; omega
  let mkMid : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape ts xTape (ts.workTapes xTape) r) yTape (fSeq r) 0
  have hmkMid0 : mkMid 0 = ts := by
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hly : l = yTape
      · subst hly; simp [mkMid, fSeq]
      · by_cases hlx : l = xTape
        · subst hlx; simp [mkMid, hly]
        · simp [mkMid, hly, hlx]
    · by_cases hly : l = yTape
      · subst hly; simp [mkMid, hyhd]
      · by_cases hlx : l = xTape
        · subst hlx; simp [mkMid, hxy, hxhd]
        · simp [mkMid, hly, hlx]
  have hx_rew : ∀ r ≤ wx, ∀ f_y' t₁,
      (rewindAnyWork xTape).HaltsWith inp t₁
        (setWorkTape (setWorkTape (setWorkTape ts flag
          (Function.update (ts.workTapes flag) 0 outSym) 0) yTape f_y' 0)
          xTape (ts.workTapes xTape) r)
        (2 * wx + 5)
        (setWorkTape (setWorkTape ts flag
          (Function.update (ts.workTapes flag) 0 outSym) 0) yTape f_y' 0) := by
    intro r hr f_y' t₁
    let tsR := setWorkTape (setWorkTape (setWorkTape ts flag
      (Function.update (ts.workTapes flag) 0 outSym) 0) yTape f_y' 0)
      xTape (ts.workTapes xTape) r
    have hrw := haltsWith_rewindAnyWork xTape inp t₁ wx r hr tsR
      (fun j hj ↦ by simp [tsR, hx_non j hj])
      (by simp [tsR, hx.2.1 (-1) (Or.inl (by omega))])
      (by simp [tsR, hx.2.1 wx (Or.inr le_rfl)])
      (by simp [tsR])
    convert hrw using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hlx : l = xTape
      · subst hlx; simp [tsR, hxy, hxf]
      · by_cases hly : l = yTape
        · subst hly; simp [tsR, hxy.symm]
        · by_cases hlf : l = flag
          · subst hlf; simp [tsR, hxf.symm, hyf.symm]
          · simp [tsR, hlx, hly, hlf]
    · by_cases hlx : l = xTape
      · subst hlx; simp [tsR, hxy, hxf, hxhd]
      · by_cases hly : l = yTape
        · subst hly; simp [tsR, hxy.symm]
        · by_cases hlf : l = flag
          · subst hlf; simp [tsR, hxf.symm, hyf.symm]
          · simp [tsR, hlx, hly, hlf]
  by_cases hyx : y < wx
  · have hK : K = y := min_eq_left (Nat.le_of_lt hyx)
    have hfSeq_y : IsBinTape (fSeq y) wy (y - K) := by
      simpa [hK] using (hfSeq_spec y (by omega)).1
    let tsDone : RATMTapes k :=
      setWorkTape (setWorkTape (setWorkTape ts flag
        (Function.update (ts.workTapes flag) 0 outSym) 0)
        yTape (fSeq y) 0) xTape (ts.workTapes xTape) y
    let bud0 := 4 * (∑ j ∈ Finset.range y, sSeq j) + 7 * y + (4 * wy + 9)
    have hloop := haltsWith_while_budget
      (cond := fun _ ws _ ↦ decide (ws flag = .blank) && decide (ws xTape ≠ .blank))
      (body := workDecOrReadStep xTape yTape flag)
      (inp := inp)
      (inv := fun rem bud _ ts1 ↦
        (if rem = 0 then ts1 = tsDone else ts1 = mkMid (y + 1 - rem)) ∧
        rem ≤ y + 1 ∧
        (if rem = 0 then 0
         else 4 * (∑ j ∈ Finset.Ico (y + 1 - rem) y, sSeq j) +
           7 * (rem - 1) + (4 * wy + 9)) ≤ bud)
      (post := fun ts1 ↦ ts1 = tsDone)
      (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
        simp only [↓reduceIte] at hts1
        subst hts1
        refine ⟨?_, rfl⟩
        have hout_ne : outSym ≠ .blank := by
          dsimp only [outSym]; split_ifs <;> decide
        simp [tsDone, hxf.symm, hyf.symm, hout_ne])
      (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hts1 hbud
        subst hts1
        set r := y - rem
        have hr_le : r ≤ K := by omega
        have hr_eq : y + 1 - (rem + 1) = r := by omega
        rw [hr_eq]
        have hrx : r < wx := by omega
        have hcond : (decide ((mkMid r).workTapes flag ((mkMid r).workHeads flag) = .blank) &&
            decide ((mkMid r).workTapes xTape ((mkMid r).workHeads xTape) ≠ .blank)) = true := by
          simp [mkMid, hxf.symm, hyf.symm, hxy, hfl 0, hflhd, hx_non r hrx]
        rcases Nat.eq_or_lt_of_le (Nat.zero_le rem) with hrem0 | hrem_pos
        · have hrem0' : rem = 0 := hrem0.symm
          subst hrem0'
          have hry : r = y := Nat.sub_zero y
          rw [hry]
          have hzero := haltsWith_decStep_zero hxy hxf hyf inp (t + 1) wy (mkMid y)
            (by simpa [mkMid] using (hfSeq_spec y (by omega)).1) (by simp [mkMid])
            (by simp [mkMid, hxf.symm, hyf.symm, hflhd])
          rcases hzero with ⟨sz, hsz_le, hsz_at⟩
          have hfin_eq :
              setWorkTape (mkMid y) flag (Function.update ((mkMid y).workTapes flag) 0
                (if (mkMid y).workTapes xTape ((mkMid y).workHeads xTape) = .one
                 then .one else .zero)) 0 = tsDone := by
            have hx_sym : (mkMid y).workTapes xTape ((mkMid y).workHeads xTape) =
                ts.workTapes xTape y := by simp [mkMid, hxy]
            rw [hx_sym, hout_eq_x]
            refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
            · by_cases hlf : l = flag
              · subst hlf; simp [mkMid, tsDone, hxf.symm, hyf.symm]
              · by_cases hly : l = yTape
                · subst hly; simp [mkMid, tsDone, hyf, hxy.symm]
                · by_cases hlx : l = xTape
                  · subst hlx; simp [mkMid, tsDone, hxy, hlf]
                  · simp [mkMid, tsDone, hlf, hly, hlx]
            · by_cases hlf : l = flag
              · subst hlf; simp [tsDone, hxf.symm, hyf.symm]
              · by_cases hly : l = yTape
                · subst hly; simp [mkMid, tsDone, hyf, hxy.symm]
                · by_cases hlx : l = xTape
                  · subst hlx; simp [mkMid, tsDone, hxy, hlf]
                  · simp [mkMid, tsDone, hlf, hly, hlx]
          rw [hfin_eq] at hsz_at
          refine ⟨hcond, sz, tsDone, 0, ?_, hsz_at, ?_⟩
          · simp only [Nat.sub_self, mul_zero, zero_add] at hbud
            omega
          · simp
        · have hry : r < y := by omega
          have hdec := haltsWith_decStep_pos (flag := flag) hxy inp (t + 1) wy (y - r) r (mkMid r)
            (by simpa [mkMid] using (hfSeq_spec r hr_le).1)
            (by simp [mkMid]) (by omega) (by simp [mkMid, hxy])
          rcases hdec with ⟨hsw', _, _, sd, hsd_le, hsd_at⟩
          have hmk_next :
              setWorkTape (setWorkTape (mkMid r) yTape
                (decBinTape ((mkMid r).workTapes yTape) wy) 0)
                xTape ((mkMid r).workTapes xTape) (r + 1 : ℕ) = mkMid (r + 1) := by
            refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
            · by_cases hlx : l = xTape
              · subst hlx; simp [mkMid, hxy]
              · by_cases hly : l = yTape
                · subst hly; simp [mkMid, hxy.symm, fSeq]
                · simp [mkMid, hlx, hly]
            · by_cases hlx : l = xTape
              · subst hlx; simp [mkMid, hxy]
              · by_cases hly : l = yTape
                · subst hly; simp [mkMid, hlx]
                · simp [mkMid, hlx, hly]
          rw [hmk_next] at hsd_at
          have hs_eq : trailingZeros ((mkMid r).workTapes yTape) (wy + 1) 0 = sSeq r := by
            simp [mkMid, sSeq]
          rw [hs_eq] at hsd_le
          have hIco : Finset.Ico r y = insert r (Finset.Ico (r + 1) y) := by
            ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hsum_split : ∑ j ∈ Finset.Ico r y, sSeq j =
              sSeq r + ∑ j ∈ Finset.Ico (r + 1) y, sSeq j := by
            rw [hIco, Finset.sum_insert (by simp)]
          have hr1_eq : y + 1 - rem = r + 1 := by omega
          have hif_rem : rem ≠ 0 := by omega
          refine ⟨hcond, sd, mkMid (r + 1),
            4 * (∑ j ∈ Finset.Ico (r + 1) y, sSeq j) + 7 * (rem - 1) + (4 * wy + 9), ?_,
            hsd_at, ?_⟩
          · rw [hr_eq, hsum_split] at hbud
            have h1 : rem + 1 - 1 = rem := by omega
            rw [h1] at hbud
            omega
          · simp only [hif_rem, ↓reduceIte, hr1_eq]
            exact ⟨trivial, by omega, le_rfl⟩)
      (y + 1) bud0 t₀ ts (by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self,
          Nat.add_sub_cancel, Nat.Ico_zero_eq_range]
        exact ⟨hmkMid0.symm, le_rfl, le_rfl⟩)
    rcases hloop with ⟨ts1, rfl, hwloop⟩
    have hif_done : ∀ t₁,
        (ifElse (fun _ ws _ ↦ decide (ws flag = .blank))
          (workWrite flag .zero .stay) (noop k)).HaltsWith inp t₁ tsDone 1 tsDone := by
      intro t₁
      have hout_ne : outSym ≠ .blank := by
        dsimp only [outSym]; split_ifs <;> decide
      exact haltsWith_ifElse_false (by simp [tsDone, hxf.symm, hyf.symm, hout_ne])
        ⟨0, le_rfl, haltsAt_noop inp (t₁ + 1) tsDone⟩
    have hfin := haltsWith_seq_any hwloop (fun t₁ ↦
      haltsWith_seq_any (hif_done t₁) (hx_rew y (Nat.le_of_lt hyx) (fSeq y)))
    refine ⟨fSeq y, hfSeq_y, haltsWith_mono hfin ?_⟩
    dsimp only [bud0]
    rw [hK] at hsSeq_sum
    omega
  · have hxy_le : wx ≤ y := Nat.le_of_not_lt hyx
    have hK : K = wx := min_eq_right hxy_le
    have hfSeq_wx : IsBinTape (fSeq wx) wy (y - K) := by
      simpa [hK] using (hfSeq_spec wx (by omega)).1
    have hout_z : outSym = .zero := by
      dsimp only [outSym]
      rw [bitOf_ge_isBinTape hx hxy_le]
      simp
    let bud0 := 4 * (∑ j ∈ Finset.range wx, sSeq j) + 7 * wx
    have hloop := haltsWith_while_budget
      (cond := fun _ ws _ ↦ decide (ws flag = .blank) && decide (ws xTape ≠ .blank))
      (body := workDecOrReadStep xTape yTape flag)
      (inp := inp)
      (inv := fun rem bud _ ts1 ↦
        ts1 = mkMid (wx - rem) ∧ rem ≤ wx ∧
        4 * (∑ j ∈ Finset.Ico (wx - rem) wx, sSeq j) + 7 * rem ≤ bud)
      (post := fun ts1 ↦ ts1 = mkMid wx)
      (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
        subst hts1
        simp only [Nat.sub_zero]
        exact ⟨by simp [mkMid, hxf.symm, hyf.symm, hxy, hfl 0, hflhd, hx.2.1 wx (Or.inr le_rfl)],
          trivial⟩)
      (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
        subst hts1
        set r := wx - (rem + 1)
        have hr_le : r < K := by omega
        have hrs : r + 1 = wx - rem := by omega
        have hcond : (decide ((mkMid r).workTapes flag ((mkMid r).workHeads flag) = .blank) &&
            decide ((mkMid r).workTapes xTape ((mkMid r).workHeads xTape) ≠ .blank)) = true := by
          simp [mkMid, hxf.symm, hyf.symm, hxy, hfl 0, hflhd, hx_non r (by omega)]
        have hdec := haltsWith_decStep_pos (flag := flag) hxy inp (t + 1) wy (y - r) r (mkMid r)
          (by simpa [mkMid] using (hfSeq_spec r (Nat.le_of_lt hr_le)).1)
          (by simp [mkMid]) (by omega) (by simp [mkMid, hxy])
        rcases hdec with ⟨hsw', _, _, sd, hsd_le, hsd_at⟩
        have hmk_next :
            setWorkTape (setWorkTape (mkMid r) yTape
              (decBinTape ((mkMid r).workTapes yTape) wy) 0)
              xTape ((mkMid r).workTapes xTape) (r + 1 : ℕ) = mkMid (r + 1) := by
          refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
          · by_cases hlx : l = xTape
            · subst hlx; simp [mkMid, hxy]
            · by_cases hly : l = yTape
              · subst hly; simp [mkMid, hxy.symm, fSeq]
              · simp [mkMid, hlx, hly]
          · by_cases hlx : l = xTape
            · subst hlx; simp [mkMid, hxy]
            · by_cases hly : l = yTape
              · subst hly; simp [mkMid, hlx]
              · simp [mkMid, hlx, hly]
        rw [hmk_next] at hsd_at
        have hs_eq : trailingZeros ((mkMid r).workTapes yTape) (wy + 1) 0 = sSeq r := by
          simp [mkMid, sSeq]
        rw [hs_eq] at hsd_le
        have hIco : Finset.Ico r wx = insert r (Finset.Ico (r + 1) wx) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hsum_split : ∑ j ∈ Finset.Ico r wx, sSeq j =
            sSeq r + ∑ j ∈ Finset.Ico (r + 1) wx, sSeq j := by
          rw [hIco, Finset.sum_insert (by simp)]
        refine ⟨hcond, sd, mkMid (r + 1),
          4 * (∑ j ∈ Finset.Ico (r + 1) wx, sSeq j) + 7 * rem,
          by rw [hsum_split] at hbud; omega, hsd_at, ?_⟩
        rw [← hrs]
        exact ⟨rfl, by omega, le_rfl⟩)
      wx bud0 t₀ ts (by
        simp only [Nat.sub_self, Nat.Ico_zero_eq_range]
        exact ⟨hmkMid0.symm, le_rfl, le_rfl⟩)
    rcases hloop with ⟨ts1, rfl, hwloop⟩
    let tsWritten :=
      setWorkTape (setWorkTape (setWorkTape ts flag
        (Function.update (ts.workTapes flag) 0 outSym) 0) yTape (fSeq wx) 0)
        xTape (ts.workTapes xTape) wx
    have hif_done : ∀ t₁,
        (ifElse (fun _ ws _ ↦ decide (ws flag = .blank))
          (workWrite flag .zero .stay) (noop k)).HaltsWith inp t₁ (mkMid wx) 2 tsWritten := by
      intro t₁
      have hc : decide ((mkMid wx).workTapes flag ((mkMid wx).workHeads flag) = .blank) = true := by
        simp [mkMid, hxf.symm, hyf.symm, hfl 0, hflhd]
      have hact := haltsAt_workAct flag (fun _ _ ↦ (.zero, .stay)) inp (t₁ + 1) (mkMid wx)
      dsimp only [workWrite]; dsimp only at hact
      have hweq : setWorkTape (mkMid wx) flag
          (Function.update ((mkMid wx).workTapes flag) ((mkMid wx).workHeads flag) .zero)
          ((mkMid wx).workHeads flag + TapeMove.stay.delta) = tsWritten := by
        refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
        · by_cases hlx : l = xTape
          · subst hlx; simp [mkMid, tsWritten, hxf, hxy]
          · by_cases hly : l = yTape
            · subst hly; simp [mkMid, tsWritten, hyf, hxy.symm]
            · by_cases hlf : l = flag
              · subst hlf; simp [mkMid, tsWritten, hxf.symm, hyf.symm, hflhd, hout_z]
              · simp [mkMid, tsWritten, hlx, hly, hlf]
        · by_cases hlx : l = xTape
          · subst hlx; simp [mkMid, tsWritten, hxf, hxy]
          · by_cases hly : l = yTape
            · subst hly; simp [mkMid, tsWritten, hyf, hxy.symm]
            · by_cases hlf : l = flag
              · subst hlf; simp [mkMid, tsWritten, hxf.symm, hyf.symm, hflhd, TapeMove.delta]
              · simp [mkMid, tsWritten, hlx, hly, hlf]
      rw [hweq] at hact
      exact haltsWith_ifElse_true hc ⟨1, le_rfl, hact⟩
    have hfin := haltsWith_seq_any hwloop (fun t₁ ↦
      haltsWith_seq_any (hif_done t₁) (hx_rew wx le_rfl (fSeq wx)))
    refine ⟨fSeq wx, hfSeq_wx, haltsWith_mono hfin ?_⟩
    dsimp only [bud0]
    rw [hK] at hsSeq_sum
    omega

/-! ### Division by 2 (`workShiftRight1`) -/

private theorem haltsWith_scanRightBlank {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym)
    (w : ℕ) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.workTapes i j ≠ .blank)
    (hend : ts.workTapes i w = .blank) :
    ∀ m r t₁, r + m = w →
      (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveRight i)).HaltsAt
        inp t₁ (setWorkTape ts i (ts.workTapes i) r) (2 * m + 1)
        (setWorkTape ts i (ts.workTapes i) w) := by
  intro m
  induction m with
  | zero =>
      intro r t₁ hr; have hrs : r = w := by omega
      subst hrs
      have hcond : decide ((setWorkTape ts i (ts.workTapes i) (r : ℕ)).workTapes i
          ((setWorkTape ts i (ts.workTapes i) (r : ℕ)).workHeads i) ≠ .blank) = false := by
        simp [hend]
      exact haltsAt_whileLoop_false hcond
  | succ m ih =>
      intro r t₁ hr
      have hc : decide ((setWorkTape ts i (ts.workTapes i) r).workTapes i
          ((setWorkTape ts i (ts.workTapes i) r).workHeads i) ≠ .blank) = true := by
        simp [hnon r (by omega)]
      have hmv : (workMoveRight i).HaltsAt inp (t₁ + 1)
          (setWorkTape ts i (ts.workTapes i) r) 1
          (setWorkTape ts i (ts.workTapes i) (r + 1 : ℕ)) := by
        have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .right)) inp (t₁ + 1)
          (setWorkTape ts i (ts.workTapes i) r)
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext (funext fun l ↦ funext fun _ ↦ ?_) (funext fun l ↦ ?_) rfl rfl
        · by_cases hl : l = i <;> simp [hl]
        · by_cases hl : l = i
          · subst hl; simp [TapeMove.delta]
          · simp [hl]
      have hrest := ih (r + 1) (t₁ + 2) (by omega)
      have hstep := haltsAt_whileLoop_step hc hmv (by convert hrest using 2)
      convert hstep using 1; omega

/-- Divide an LSB-first binary tape `i` by `2` (dropping bit `0`) in `O(w)` steps using blank
scratch tape `scr` (`i ≠ scr`). -/
@[expose] def workShiftRight1 {k : ℕ} (i scr : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveRight i))
    (seq (workMoveLeft i)
      (seq (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank))
          (workAct2 i scr (fun _ si sc ↦ ((sc, .left), (si, .stay)))))
        (seq (workMoveRight i) (workWrite scr .blank .stay))))

theorem haltsWith_workShiftRight1 {k : ℕ} {i scr : Fin k} (hne : i ≠ scr)
    (inp : ℕ → RATMSym) (t₀ w x : ℕ) (ts : RATMTapes k)
    (hi : IsBinTape (ts.workTapes i) w x) (hihd : ts.workHeads i = 0)
    (hscr : IsBlankTape (ts.workTapes scr)) (hschd : ts.workHeads scr = 0) :
    ∃ f_i' f_s', IsBinTape f_i' (w - 1) (x / 2) ∧ IsBlankTape f_s' ∧
      (workShiftRight1 i scr).HaltsWith inp t₀ ts (4 * w + 8)
        (setWorkTape (setWorkTape ts i f_i' 0) scr f_s' 0) := by
  have hi_non : ∀ j < w, ts.workTapes i j ≠ .blank := fun j hj ↦ by
    rcases hi.1 j hj with h | h <;> simp [h]
  have hscan := haltsWith_scanRightBlank i inp w ts hi_non (hi.2.1 w (Or.inr le_rfl)) w 0 t₀
    (zero_add w)
  have hts0 : setWorkTape ts i (ts.workTapes i) ((0 : ℕ) : ℤ) = ts := by
    simpa using setWorkTape_self ts i (ts.workTapes i) rfl 0 hihd.symm
  rw [hts0] at hscan
  let partF : ℕ → ℤ → RATMSym := fun u z ↦
    if (u : ℤ) ≤ z ∧ z < (w : ℤ) then ts.workTapes i (z + 1) else ts.workTapes i z
  have hpartW : partF w = ts.workTapes i := by
    funext z; simp only [partF]; split_ifs with h
    · omega
    · rfl
  let mkBack : ℕ → RATMTapes k := fun u ↦
    setWorkTape (setWorkTape ts i (partF u) ((u : ℤ) - 1)) scr
      (Function.update (ts.workTapes scr) 0 (ts.workTapes i u)) 0
  have hmvL : ∀ t₁, (workMoveLeft i).HaltsWith inp t₁
      (setWorkTape ts i (ts.workTapes i) w) 1 (mkBack w) := by
    intro t₁
    have hact := haltsAt_workAct i (fun _ s ↦ (s, .left)) inp t₁
      (setWorkTape ts i (ts.workTapes i) w)
    dsimp only [workMoveLeft]; dsimp only at hact
    refine ⟨1, le_rfl, ?_⟩; convert hact using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hli : l = i
      · subst hli; simp [mkBack, hpartW, hne]
      · by_cases hls : l = scr
        · subst hls
          simp only [mkBack, workTapes_setWorkTape_self, workTapes_setWorkTape_ne hne.symm]
          have hbw : ts.workTapes i (w : ℤ) = .blank := hi.2.1 w (Or.inr le_rfl)
          rw [hbw]
          by_cases hz0 : z = 0
          · subst hz0; simp [hscr 0]
          · rw [Function.update_of_ne hz0]
        · simp [mkBack, hli, hls]
    · by_cases hli : l = i
      · subst hli; simp [mkBack, hne, TapeMove.delta]; ring
      · by_cases hls : l = scr
        · subst hls; simp [mkBack, hne.symm, hschd]
        · simp [mkBack, hli, hls]
  have hback_loop : ∀ t₁, (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank))
      (workAct2 i scr (fun _ si sc ↦ ((sc, .left), (si, .stay))))).HaltsWith
      inp t₁ (mkBack w) (2 * w + 1) (mkBack 0) := by
    intro t₁
    refine haltsWith_while_budget
      (cond := fun _ ws _ ↦ decide (ws i ≠ .blank))
      (body := workAct2 i scr (fun _ si sc ↦ ((sc, .left), (si, .stay)))) (inp := inp)
      (inv := fun rem bud _ ts1 ↦ ts1 = mkBack rem ∧ rem ≤ w ∧ 2 * rem ≤ bud)
      (post := fun ts1 ↦ ts1 = mkBack 0)
      (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
        subst hts1
        have hneg : partF 0 (-1) = .blank := by
          simp only [partF]; split_ifs with h
          · omega
          · exact hi.2.1 (-1) (Or.inl (by omega))
        refine ⟨?_, rfl⟩
        simp only [mkBack, workTapes_setWorkTape_ne hne, workHeads_setWorkTape_ne hne,
          workTapes_setWorkTape_self, workHeads_setWorkTape_self, Nat.cast_zero, zero_sub, hneg]
        decide)
      (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
        subst hts1; have hrem_lt : rem < w := by omega
        have hcond : decide ((mkBack (rem + 1)).workTapes i
            ((mkBack (rem + 1)).workHeads i) ≠ .blank) = true := by
          have hp : partF (rem + 1) (rem : ℤ) = ts.workTapes i (rem : ℤ) := by
            simp only [partF]; split_ifs with h
            · omega
            · rfl
          simp only [mkBack, workTapes_setWorkTape_ne hne, workHeads_setWorkTape_ne hne,
            workTapes_setWorkTape_self, workHeads_setWorkTape_self, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_right, hp, decide_eq_true_eq]
          exact hi_non rem hrem_lt
        have hbody : (workAct2 i scr (fun _ si sc ↦ ((sc, .left), (si, .stay)))).HaltsAt
            inp (t + 1) (mkBack (rem + 1)) 1 (mkBack rem) := by
          have hact := haltsAt_workAct2 hne
            (fun _ si sc ↦ ((sc, .left), (si, .stay))) inp (t + 1) (mkBack (rem + 1))
          dsimp only at hact; convert hact using 1
          refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
          · by_cases hli : l = i
            · subst hli
              simp only [mkBack, workTapes_setWorkTape_ne hne, workHeads_setWorkTape_ne hne,
                workTapes_setWorkTape_self, workHeads_setWorkTape_self]
              by_cases hzr : z = (rem : ℤ)
              · subst hzr; simp [partF, hrem_lt]
              · rw [Function.update_of_ne (by simpa using hzr)]
                simp only [partF]; split_ifs <;> first | rfl | omega
            · by_cases hls : l = scr
              · subst hls
                simp only [mkBack, workTapes_setWorkTape_self, workHeads_setWorkTape_self,
                  workTapes_setWorkTape_ne hne, workHeads_setWorkTape_ne hne]
                have hpt : partF (rem + 1) (((rem + 1 : ℕ) : ℤ) - 1) = ts.workTapes i rem := by
                  simp [partF]
                rw [hpt]
                by_cases hz0 : z = 0
                · subst hz0; simp
                · simp [hz0]
              · simp [mkBack, hli, hls]
          · by_cases hli : l = i
            · subst hli; simp [mkBack, hne, TapeMove.delta]; omega
            · by_cases hls : l = scr
              · subst hls; simp [mkBack, TapeMove.delta]
              · simp [mkBack, hli, hls]
        exact ⟨hcond, 1, mkBack rem, bud - 2, by omega, hbody, rfl, by omega, by omega⟩)
      w (2 * w) t₁ (mkBack w) ⟨rfl, le_rfl, le_rfl⟩ |> fun ⟨_, rfl, h⟩ ↦ h
  let f_i' := partF 0
  let f_s' := ts.workTapes scr
  have hfin_mv : ∀ t₁, (seq (workMoveRight i) (workWrite scr .blank .stay)).HaltsWith
      inp t₁ (mkBack 0) 2 (setWorkTape (setWorkTape ts i f_i' 0) scr f_s' 0) := by
    intro t₁
    have hm1 : (workMoveRight i).HaltsAt inp t₁ (mkBack 0) 1
        (setWorkTape (setWorkTape ts i f_i' 0) scr
          (Function.update (ts.workTapes scr) 0 (ts.workTapes i 0)) 0) := by
      have hact := haltsAt_workAct i (fun _ s ↦ (s, .right)) inp t₁ (mkBack 0)
      dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
      refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
      · by_cases hli : l = i
        · subst hli; simp [mkBack, hne, f_i']
        · by_cases hls : l = scr
          · subst hls; simp [mkBack, hne.symm]
          · simp [mkBack, hli, hls]
      · by_cases hli : l = i
        · subst hli; simp [mkBack, hne, TapeMove.delta]
        · by_cases hls : l = scr
          · subst hls; simp [mkBack, hne.symm]
          · simp [mkBack, hli, hls]
    have hm2 : (workWrite scr .blank .stay).HaltsAt inp (t₁ + 1)
        (setWorkTape (setWorkTape ts i f_i' 0) scr
          (Function.update (ts.workTapes scr) 0 (ts.workTapes i 0)) 0) 1
        (setWorkTape (setWorkTape ts i f_i' 0) scr f_s' 0) := by
      have hact := haltsAt_workAct scr (fun _ _ ↦ (.blank, .stay)) inp (t₁ + 1)
        (setWorkTape (setWorkTape ts i f_i' 0) scr
          (Function.update (ts.workTapes scr) 0 (ts.workTapes i 0)) 0)
      dsimp only [workWrite]; dsimp only at hact; convert hact using 1
      refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
      · by_cases hls : l = scr
        · subst hls; simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self]
          by_cases hz0 : z = 0
          · subst hz0; simp [f_s', hscr 0]
          · dsimp only [f_s']; rw [Function.update_of_ne hz0, Function.update_of_ne hz0]
        · simp [hls]
      · by_cases hls : l = scr
        · subst hls; simp [TapeMove.delta]
        · simp [hls]
    exact ⟨2, le_rfl, haltsAt_seq hm1 hm2⟩
  have hbin' : IsBinTape f_i' (w - 1) (x / 2) := by
    cases w with
    | zero =>
        have hx0 : x = 0 := by have := isBinTape_lt hi; omega
        subst hx0
        refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun z hz ↦ ?_, by simp⟩
        simp only [f_i', partF]; split_ifs with h
        · omega
        · exact hi.2.1 z (by omega)
    | succ w' =>
        have hbits : ∀ j : ℕ, j < w' → f_i' j = .zero ∨ f_i' j = .one := fun j hj ↦ by
          have : f_i' j = ts.workTapes i (j + 1 : ℕ) := by
            simp only [f_i', partF]; split_ifs with h
            · exact congrArg (ts.workTapes i) (by omega)
            · omega
          rw [this]; exact hi.1 (j + 1) (by omega)
        have hout : ∀ z : ℤ, z < 0 ∨ (w' : ℤ) ≤ z → f_i' z = .blank := fun z hz ↦ by
          simp only [f_i', partF]; split_ifs with h
          · exact hi.2.1 (z + 1) (by omega)
          · exact hi.2.1 z (by omega)
        have hsum : ∑ j ∈ Finset.range w', (if f_i' j = .one then 1 else 0) * 2 ^ j = x / 2 := by
          have hx_eq : x = (if ts.workTapes i 0 = .one then 1 else 0) +
              2 * ∑ j ∈ Finset.range w',
                (if ts.workTapes i (j + 1 : ℕ) = .one then 1 else 0) * 2 ^ j := by
            rw [← hi.2.2, Finset.sum_range_succ']
            simp only [pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
            rw [Finset.mul_sum, add_comm]; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
          have hcongr : ∑ j ∈ Finset.range w', (if f_i' j = .one then 1 else 0) * 2 ^ j =
              ∑ j ∈ Finset.range w',
                (if ts.workTapes i (j + 1 : ℕ) = .one then 1 else 0) * 2 ^ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hf : f_i' j = ts.workTapes i (j + 1 : ℕ) := by
              have hjw := Finset.mem_range.mp hj
              simp only [f_i', partF]; split_ifs with h
              · exact congrArg (ts.workTapes i) (by omega)
              · omega
            rw [hf]
          rw [hcongr]
          have hb0 : (if ts.workTapes i 0 = .one then 1 else 0) < 2 := by split_ifs <;> omega
          omega
        exact ⟨hbits, hout, hsum⟩
  refine ⟨f_i', f_s', hbin', hscr, haltsWith_mono (haltsWith_seq_any ⟨_, le_rfl, hscan⟩ (fun t₁ ↦
    haltsWith_seq_any (hmvL t₁) (fun t₂ ↦ haltsWith_seq_any (hback_loop t₂) hfin_mv))) (by omega)⟩

/-! ### Unary-to-Binary Conversion (`workUnaryToBin`) and Geometric Doubling (`workMulPow2Unary`) -/

/-- Convert unary `1^L` on `uTape` (`IsUnaryTape`, head `0`) into LSB-first binary on blank
`binTape` (`uTape ≠ binTape`), running in amortized `O(L + 1)` steps. -/
@[expose] def workUnaryToBin {k : ℕ} (uTape binTape : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws uTape ≠ .blank))
      (seq (workIncBin binTape) (workMoveRight uTape)))
    (rewindFromEndWork uTape)

theorem haltsWith_workUnaryToBin {k : ℕ} {uTape binTape : Fin k} (hne : uTape ≠ binTape)
    (inp : ℕ → RATMSym) (t₀ L : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes uTape) L) (huhd : ts.workHeads uTape = 0)
    (hb : IsBlankTape (ts.workTapes binTape)) (hbhd : ts.workHeads binTape = 0) :
    ∃ w_b f_b, w_b ≤ L ∧ IsBinTape f_b w_b L ∧
      (workUnaryToBin uTape binTape).HaltsWith inp t₀ ts (19 * L + 10)
        (setWorkTape (setWorkTape ts binTape f_b 0) uTape (ts.workTapes uTape) 0) := by
  have hblank0 : IsBinTape (ts.workTapes binTape) 0 0 :=
    ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun z _ ↦ hb z, by simp⟩
  let stepBin : (ℕ × (ℤ → RATMSym)) → (ℕ × (ℤ → RATMSym)) := fun wf ↦
    let s := trailingOnes wf.2 (wf.1 + 1) 0
    (max wf.1 (s + 1), incBinTape wf.2 wf.1)
  let wfSeq : ℕ → (ℕ × (ℤ → RATMSym)) := Nat.rec (0, ts.workTapes binTape) (fun _ x ↦ stepBin x)
  let sSeq : ℕ → ℕ := fun r ↦ trailingOnes (wfSeq r).2 ((wfSeq r).1 + 1) 0
  have hwf_bin : ∀ r, (wfSeq r).1 ≤ r ∧ IsBinTape (wfSeq r).2 (wfSeq r).1 r := by
    intro r; induction r with
    | zero => exact ⟨le_rfl, hblank0⟩
    | succ r ih =>
        obtain ⟨_, hbin⟩ := ih
        obtain ⟨hbin', hs_le, _, _⟩ := haltsWith_workIncBin_exact binTape inp 0 (wfSeq r).1 r
          (setWorkTape ts binTape (wfSeq r).2 0) (by simpa using hbin) (by simp)
        refine ⟨?_, by simpa [wfSeq, stepBin] using hbin'⟩
        change max (wfSeq r).1 (trailingOnes (wfSeq r).2 ((wfSeq r).1 + 1) 0 + 1) ≤ r + 1
        have : trailingOnes (wfSeq r).2 ((wfSeq r).1 + 1) 0 ≤ (wfSeq r).1 := by simpa using hs_le
        exact max_le (by omega) (by omega)
  have hsSeq_spec : ∀ r, sSeq r ≤ r ∧ ∀ u ≤ sSeq r, 2 ^ u ∣ (r + 1) := fun r ↦ by
    obtain ⟨hw, hbin⟩ := hwf_bin r
    obtain ⟨_, hs_le, hdvd, _⟩ := haltsWith_workIncBin_exact binTape inp 0 (wfSeq r).1 r
      (setWorkTape ts binTape (wfSeq r).2 0) (by simpa using hbin) (by simp)
    exact ⟨le_trans (by simpa [sSeq] using hs_le) hw, fun u hu ↦ hdvd u (by simpa [sSeq] using hu)⟩
  have hs_sum : ∑ j ∈ Finset.range L, sSeq j ≤ L + L :=
    sum_trailingOnes_le (x₀ := 0) (L := L) (B := L) sSeq
      (fun j hj ↦ le_trans (hsSeq_spec j).1 (Nat.le_of_lt hj))
      (fun j _ u hu ↦ by simpa [add_comm] using (hsSeq_spec j).2 u hu)
  let mkMid : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape ts binTape (wfSeq r).2 0) uTape (ts.workTapes uTape) r
  have hmk0 : mkMid 0 = ts := by
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hlu : l = uTape
      · subst hlu; simp [mkMid]
      · by_cases hlb : l = binTape
        · subst hlb; simp [mkMid, hlu, wfSeq]
        · simp [mkMid, hlu, hlb]
    · by_cases hlu : l = uTape
      · subst hlu; simp [mkMid, huhd]
      · by_cases hlb : l = binTape
        · subst hlb; simp [mkMid, hlu, hbhd]
        · simp [mkMid, hlu, hlb]
  let bud0 := 4 * (∑ j ∈ Finset.range L, sSeq j) + 9 * L
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws uTape ≠ .blank))
    (body := seq (workIncBin binTape) (workMoveRight uTape)) (inp := inp)
    (inv := fun rem bud _ ts1 ↦ ts1 = mkMid (L - rem) ∧ rem ≤ L ∧
      4 * (∑ j ∈ Finset.Ico (L - rem) L, sSeq j) + 9 * rem ≤ bud)
    (post := fun ts1 ↦ ts1 = mkMid L)
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1; exact ⟨by simp [mkMid, hu.2 L (Or.inr le_rfl)], by simp⟩)
    (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
      subst hts1; set r := L - (rem + 1)
      have hrL : r < L := by omega
      have hrs : r + 1 = L - rem := by omega
      have hcond :
          decide ((mkMid r).workTapes uTape ((mkMid r).workHeads uTape) ≠ .blank) = true := by
        simp [mkMid, hu.1 r hrL]
      have hinc := haltsWith_workIncBin_exact binTape inp (t + 1) (wfSeq r).1 r (mkMid r)
        (by simpa [mkMid, hne.symm] using (hwf_bin r).2) (by simp [mkMid, hne.symm])
      rcases hinc with ⟨_, _, _, s1, hs1_le, hs1_at⟩
      have hts_eq :
          setWorkTape (mkMid r) binTape (incBinTape ((mkMid r).workTapes binTape) (wfSeq r).1) 0 =
          setWorkTape (setWorkTape ts binTape (wfSeq (r + 1)).2 0) uTape
            (ts.workTapes uTape) r := by
        refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
        · by_cases hlu : l = uTape
          · subst hlu; simp [mkMid, hne]
          · by_cases hlb : l = binTape
            · subst hlb; simp [mkMid, hne.symm, wfSeq, stepBin]
            · simp [mkMid, hlu, hlb]
        · by_cases hlu : l = uTape
          · subst hlu; simp [mkMid, hne]
          · by_cases hlb : l = binTape
            · subst hlb; simp [mkMid, hlu]
            · simp [mkMid, hlu, hlb]
      rw [hts_eq] at hs1_at
      have hmv : (workMoveRight uTape).HaltsAt inp (t + 1 + s1)
          (setWorkTape (setWorkTape ts binTape (wfSeq (r + 1)).2 0) uTape (ts.workTapes uTape) r)
          1 (mkMid (r + 1)) := by
        have hact := haltsAt_workAct uTape (fun _ s ↦ (s, .right)) inp (t + 1 + s1)
          (setWorkTape (setWorkTape ts binTape (wfSeq (r + 1)).2 0) uTape (ts.workTapes uTape) r)
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
        · by_cases hlu : l = uTape
          · subst hlu; simp [mkMid]
          · simp [mkMid, hlu]
        · by_cases hlu : l = uTape
          · subst hlu; simp [mkMid, TapeMove.delta]
          · simp [mkMid, hlu]
      have hs_eq : trailingOnes ((mkMid r).workTapes binTape) ((wfSeq r).1 + 1) 0 = sSeq r := by
        simp [mkMid, hne.symm, sSeq]
      rw [hs_eq] at hs1_le
      have hIco : Finset.Ico r L = insert r (Finset.Ico (r + 1) L) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hsum_split : ∑ j ∈ Finset.Ico r L, sSeq j =
          sSeq r + ∑ j ∈ Finset.Ico (r + 1) L, sSeq j := by
        rw [hIco, Finset.sum_insert (by simp)]
      refine ⟨hcond, s1 + 1, mkMid (r + 1),
        4 * (∑ j ∈ Finset.Ico (r + 1) L, sSeq j) + 9 * rem, ?_, haltsAt_seq hs1_at hmv, ?_⟩
      · rw [hsum_split] at hbud; omega
      · rw [← hrs]; exact ⟨rfl, by omega, le_rfl⟩)
    L bud0 t₀ ts
    (by simp only [Nat.sub_self, Nat.Ico_zero_eq_range]; exact ⟨hmk0.symm, le_rfl, le_rfl⟩)
  rcases hloop with ⟨ts1, rfl, hwloop⟩
  have hrew : ∀ t₁, (rewindFromEndWork uTape).HaltsWith inp t₁ (mkMid L) (2 * L + 4)
      (setWorkTape (setWorkTape ts binTape (wfSeq L).2 0) uTape (ts.workTapes uTape) 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork uTape inp t₁ L (mkMid L)
      (fun j hj ↦ by simp [mkMid, hu.1 j hj])
      (by simp [mkMid, hu.2 (-1) (Or.inl (by omega))]) (by simp [mkMid])
    convert hr using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hlu : l = uTape
      · subst hlu; simp [mkMid]
      · simp [mkMid, hlu]
    · by_cases hlu : l = uTape
      · subst hlu; simp [mkMid]
      · simp [mkMid, hlu]
  refine ⟨(wfSeq L).1, (wfSeq L).2, (hwf_bin L).1, (hwf_bin L).2,
    haltsWith_mono (haltsWith_seq_any hwloop hrew) ?_⟩
  dsimp only [bud0]; omega

/-- Double the unary length `1^h` on `uTape` using blank scratch `tmp` (`uTape ≠ tmp`) in
`20 * h + 25` steps, restoring `tmp` to blank. -/
@[expose] def workDoubleUnary {k : ℕ} (uTape tmp : Fin k) : TMBlock k :=
  seq (makeUnaryOfLenWork uTape tmp)
    (seq (appendUnaryFromWork tmp uTape) (clearWork tmp))

theorem haltsWith_workDoubleUnary {k : ℕ} {uTape tmp : Fin k} (hne : uTape ≠ tmp)
    (inp : ℕ → RATMSym) (t₀ h : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes uTape) h) (huhd : ts.workHeads uTape = 0)
    (htmp : IsBlankTape (ts.workTapes tmp)) (hthd : ts.workHeads tmp = 0) :
    ∃ f_u' f_t', IsUnaryTape f_u' (2 * h) ∧ IsBlankTape f_t' ∧
      (workDoubleUnary uTape tmp).HaltsWith inp t₀ ts (20 * h + 25)
        (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t' 0) := by
  obtain ⟨f_t1, hft1, hm⟩ := haltsWith_makeUnaryOfLenWork hne inp t₀ h ts
    (fun j hj ↦ by simp [hu.1 j hj]) (hu.2 (-1) (Or.inl (by omega)))
    (hu.2 h (Or.inr le_rfl)) huhd htmp hthd
  have hap : ∀ t₁, ∃ f_u', IsUnaryTape f_u' (2 * h) ∧
      (appendUnaryFromWork tmp uTape).HaltsWith inp t₁
        (setWorkTape (setWorkTape ts tmp f_t1 0) uTape (ts.workTapes uTape) 0) (10 * h + 10)
        (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t1 0) := by
    intro t₁
    obtain ⟨f_u', hfu', ha⟩ := haltsWith_appendUnaryFromWork hne.symm inp t₁ h h
      (setWorkTape (setWorkTape ts tmp f_t1 0) uTape (ts.workTapes uTape) 0)
      (fun j hj ↦ by simp [hne.symm, hft1.1 j hj])
      (by simp [hne.symm, hft1.2 (-1) (Or.inl (by omega))])
      (by simp [hne.symm, hft1.2 h (Or.inr le_rfl)])
      (by simp [hne.symm]) (by simpa [hne.symm] using hu) (by simp)
    refine ⟨f_u', by simpa [two_mul] using hfu', ?_⟩
    convert haltsWith_mono ha (by omega : 4 * h + 6 * h + 10 ≤ 10 * h + 10) using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hlt : l = tmp
      · subst hlt; simp [hne.symm]
      · by_cases hlu : l = uTape
        · subst hlu; simp [hne]
        · simp [hlt, hlu]
    · by_cases hlt : l = tmp
      · subst hlt; simp [hne.symm]
      · by_cases hlu : l = uTape
        · subst hlu; simp [hne]
        · simp [hlt, hlu]
  obtain ⟨f_u', hfu', _⟩ := hap 0
  have hap' : ∀ t₁, (appendUnaryFromWork tmp uTape).HaltsWith inp t₁
      (setWorkTape (setWorkTape ts tmp f_t1 0) uTape (ts.workTapes uTape) 0) (10 * h + 10)
      (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t1 0) := by
    intro t₁; obtain ⟨f_u'', hfu'', ha⟩ := hap t₁; rwa [hfu''.eq hfu'] at ha
  have hclr : ∀ t₁, ∃ f_t', IsBlankTape f_t' ∧
      (clearWork tmp).HaltsWith inp t₁
        (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t1 0) (4 * h + 5)
        (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t' 0) := by
    intro t₁
    obtain ⟨f_t', hft', hc⟩ := haltsWith_clearWork tmp inp t₁ h
      (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t1 0)
      (fun j hj ↦ by simp [hft1.1 j hj])
      (fun z hz ↦ by simp [hft1.2 z hz]) (by simp)
    refine ⟨f_t', hft', ?_⟩; convert hc using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hlt : l = tmp
      · subst hlt; simp
      · simp [hlt]
    · by_cases hlt : l = tmp
      · subst hlt; simp
      · simp [hlt]
  obtain ⟨f_t', hft', _⟩ := hclr 0
  have hclr' : ∀ t₁, (clearWork tmp).HaltsWith inp t₁
      (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t1 0) (4 * h + 5)
      (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t' 0) := by
    intro t₁; obtain ⟨f_t'', hft'', hc⟩ := hclr t₁
    have heqf : f_t'' = f_t' := funext fun z ↦ by rw [hft'' z, hft' z]
    rwa [heqf] at hc
  refine ⟨f_u', f_t', hfu', hft', haltsWith_mono (haltsWith_seq_any hm (fun t₁ ↦
    haltsWith_seq_any (hap' t₁) hclr')) (by omega)⟩

/-- Multiply unary `1^h` on `uTape` by `2^d` (where `dTape` holds `1^d`), using blank scratch
`tmp` (`uTape, dTape, tmp` distinct). Runs in `20 * h * 2^d + 29 * d + 6` steps. -/
@[expose] def workMulPow2Unary {k : ℕ} (uTape dTape tmp : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws dTape ≠ .blank))
      (seq (workDoubleUnary uTape tmp) (workMoveRight dTape)))
    (rewindFromEndWork dTape)

theorem haltsWith_workMulPow2Unary {k : ℕ} {uTape dTape tmp : Fin k}
    (hud : uTape ≠ dTape) (hut : uTape ≠ tmp) (hdt : dTape ≠ tmp)
    (inp : ℕ → RATMSym) (t₀ h d : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes uTape) h) (huhd : ts.workHeads uTape = 0)
    (hd : IsUnaryTape (ts.workTapes dTape) d) (hdhd : ts.workHeads dTape = 0)
    (htmp : IsBlankTape (ts.workTapes tmp)) (hthd : ts.workHeads tmp = 0) :
    ∃ f_u' f_t', IsUnaryTape f_u' (h * 2 ^ d) ∧ IsBlankTape f_t' ∧
      (workMulPow2Unary uTape dTape tmp).HaltsWith inp t₀ ts (20 * h * 2 ^ d + 29 * d + 6)
        (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t' 0) := by
  let bud0 := 20 * h * (2 ^ d - 1) + 27 * d
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws dTape ≠ .blank))
    (body := seq (workDoubleUnary uTape tmp) (workMoveRight dTape)) (inp := inp)
    (inv := fun rem bud _ ts1 ↦ ∃ f_u f_t,
      rem ≤ d ∧ IsUnaryTape f_u (h * 2 ^ (d - rem)) ∧ IsBlankTape f_t ∧
      ts1 = setWorkTape (setWorkTape (setWorkTape ts dTape (ts.workTapes dTape) (d - rem : ℕ))
        uTape f_u 0) tmp f_t 0 ∧
      20 * h * (2 ^ d - 2 ^ (d - rem)) + 27 * rem ≤ bud)
    (post := fun ts1 ↦ ∃ f_u f_t,
      IsUnaryTape f_u (h * 2 ^ d) ∧ IsBlankTape f_t ∧
      ts1 = setWorkTape (setWorkTape (setWorkTape ts dTape (ts.workTapes dTape) d)
        uTape f_u 0) tmp f_t 0)
    (hdone := fun bud _ ts1 ⟨f_u, f_t, _, hfu, hft, hts1, _⟩ ↦ by
      subst hts1; simp only [Nat.sub_zero] at hfu ⊢
      exact ⟨by simp [hdt, hud.symm, hd.2 d (Or.inr le_rfl)], f_u, f_t, hfu, hft, rfl⟩)
    (hstep := fun rem bud t ts1 ⟨f_u, f_t, hrem, hfu, hft, hts1, hbud⟩ ↦ by
      subst hts1; set r := d - (rem + 1)
      have hrd : r < d := by omega
      have hrs : r + 1 = d - rem := by omega
      have hcond : decide ((setWorkTape (setWorkTape
          (setWorkTape ts dTape (ts.workTapes dTape) r) uTape f_u 0) tmp f_t 0).workTapes dTape
          ((setWorkTape (setWorkTape (setWorkTape ts dTape (ts.workTapes dTape) r) uTape f_u 0)
          tmp f_t 0).workHeads dTape) ≠ .blank) = true := by
        simp [hdt, hud.symm, hd.1 r hrd]
      obtain ⟨f_u', f_t', hfu', hft', sd, hsd_le, hsd_at⟩ := haltsWith_workDoubleUnary hut inp
        (t + 1) (h * 2 ^ r)
        (setWorkTape (setWorkTape (setWorkTape ts dTape (ts.workTapes dTape) r) uTape f_u 0)
          tmp f_t 0)
        (by simpa [hut] using hfu) (by simp [hut]) (by simpa using hft) (by simp)
      have hmv : (workMoveRight dTape).HaltsAt inp (t + 1 + sd)
          (setWorkTape (setWorkTape (setWorkTape (setWorkTape
            (setWorkTape ts dTape (ts.workTapes dTape) r) uTape f_u 0) tmp f_t 0)
            uTape f_u' 0) tmp f_t' 0) 1
          (setWorkTape (setWorkTape (setWorkTape ts dTape (ts.workTapes dTape) (r + 1 : ℕ))
            uTape f_u' 0) tmp f_t' 0) := by
        have hact := haltsAt_workAct dTape (fun _ s ↦ (s, .right)) inp (t + 1 + sd)
          (setWorkTape (setWorkTape (setWorkTape (setWorkTape
            (setWorkTape ts dTape (ts.workTapes dTape) r) uTape f_u 0) tmp f_t 0)
            uTape f_u' 0) tmp f_t' 0)
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
        · by_cases hlt : l = tmp
          · subst hlt; simp [hdt.symm]
          · by_cases hlu : l = uTape
            · subst hlu; simp [hut, hud]
            · by_cases hld : l = dTape
              · subst hld; simp [hlt, hlu]
              · simp [hlt, hlu, hld]
        · by_cases hlt : l = tmp
          · subst hlt; simp [hdt.symm]
          · by_cases hlu : l = uTape
            · subst hlu; simp [hut, hud]
            · by_cases hld : l = dTape
              · subst hld; simp [hdt, hud.symm, TapeMove.delta]
              · simp [hlt, hlu, hld]
      have hpow_le_r : 2 ^ r ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_le : 2 ^ (r + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have hsub_eq : 2 ^ d - 2 ^ r = (2 ^ d - 2 ^ (r + 1)) + 2 ^ r := by omega
      have hmul_eq : 20 * h * (2 ^ d - 2 ^ r) =
          20 * h * (2 ^ d - 2 ^ (r + 1)) + 20 * (h * 2 ^ r) := by
        rw [hsub_eq, mul_add]; ring
      refine ⟨hcond, sd + 1, _, bud - (1 + (sd + 1)), ?_, haltsAt_seq hsd_at hmv,
        f_u', f_t', by omega, ?_, hft', ?_, ?_⟩
      · omega
      · rw [← hrs, show h * 2 ^ (r + 1) = 2 * (h * 2 ^ r) by rw [pow_succ]; ring]; exact hfu'
      · rw [← hrs]
      · rw [← hrs]; omega)
    d bud0 t₀ ts ⟨ts.workTapes uTape, ts.workTapes tmp, le_rfl, by simpa using hu, htmp,
      by
        refine RATMTapes.ext (funext fun l ↦ funext fun _ ↦ ?_) (funext fun l ↦ ?_) rfl rfl
        · by_cases hlt : l = tmp <;> [(subst hlt; simp); by_cases hlu : l = uTape <;>
            [(subst hlu; simp [hut]); by_cases hld : l = dTape <;>
              [(subst hld; simp [hdt, hud.symm]); simp [hlt, hlu, hld]]]]
        · by_cases hlt : l = tmp <;> [(subst hlt; simp [hthd]); by_cases hlu : l = uTape <;>
            [(subst hlu; simp [hut, huhd]); by_cases hld : l = dTape <;>
              [(subst hld; simp [hdt, hud.symm, hdhd]); simp [hlt, hlu, hld]]]],
      by simp [bud0]⟩
  rcases hloop with ⟨ts1, ⟨f_u', f_t', hfu', hft', rfl⟩, hwloop⟩
  have hrew : ∀ t₁, (rewindFromEndWork dTape).HaltsWith inp t₁
      (setWorkTape (setWorkTape (setWorkTape ts dTape (ts.workTapes dTape) d)
        uTape f_u' 0) tmp f_t' 0) (2 * d + 4)
      (setWorkTape (setWorkTape ts uTape f_u' 0) tmp f_t' 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork dTape inp t₁ d
      (setWorkTape (setWorkTape (setWorkTape ts dTape (ts.workTapes dTape) d)
        uTape f_u' 0) tmp f_t' 0)
      (fun j hj ↦ by simp [hdt, hud.symm, hd.1 j hj])
      (by simp [hdt, hud.symm, hd.2 (-1) (Or.inl (by omega))])
      (by simp [hdt, hud.symm])
    convert hr using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun _ ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hlt : l = tmp <;> [(subst hlt; simp [hdt.symm]); by_cases hlu : l = uTape <;>
        [(subst hlu; simp [hud, hut]); by_cases hld : l = dTape <;>
          [(subst hld; simp [hlt, hlu]); simp [hlt, hlu, hld]]]]
    · by_cases hlt : l = tmp <;> [(subst hlt; simp [hdt.symm]); by_cases hlu : l = uTape <;>
        [(subst hlu; simp [hud, hut]); by_cases hld : l = dTape <;>
          [(subst hld; simp [hdt, hud.symm, hdhd]); simp [hlt, hlu, hld]]]]
  refine ⟨f_u', f_t', hfu', hft', haltsWith_mono (haltsWith_seq_any hwloop hrew) ?_⟩
  dsimp only [bud0]; have hge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h20 : 20 * h * (2 ^ d - 1) + 20 * h = 20 * h * 2 ^ d := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hge]
  omega
end TMBlock
end Papers.lipics_mfcs_2024_10
