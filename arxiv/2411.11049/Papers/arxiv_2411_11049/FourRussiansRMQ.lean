module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.EulerTour
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four Russians `±1`-RMQ and Pure Bender–Farach-Colton LCA

Pure mathematical specification and correctness proofs for the Bender–Farach-Colton (2000)
`O(n)`-preprocessing, `O(1)`-query `±1` range minimum query algorithm (`main.tex:392–399`):

* Block size `b = max 1 (Nat.log 2 E / 2)` and block count `B = (E + b - 1) / b`.
* Linear table size bounds: `B * (Nat.log 2 B + 1) ≤ 8 * E` (sparse table) and
  `2^(b - 1) * b^2 ≤ E` (micro-block lookup table).
* Exactness of `rmqQuery` on every `±1` array `A : Fin E → ℕ` and combination with `EulerTour`
  to yield `euler_rmqQuery_eq_lca₂`.

## Main definitions

* `Papers.arxiv_2411_11049.IsPmOneArray`: adjacent-difference `±1` predicate.
* `Papers.arxiv_2411_11049.rmqBlockSize`, `rmqNumBlocks`, `rmqBlockMask`, `rmqMicroArgmin`,
  `rmqSparse`, `rmqQuery`.

## Main results

* `Papers.arxiv_2411_11049.rmqMicroTable_size_le`, `rmqSparseTable_size_le`: `O(E)` bounds.
* `Papers.arxiv_2411_11049.rmqQuery_isMin`: `O(1)` RMQ correctness.
* `Papers.arxiv_2411_11049.euler_rmqQuery_eq_lca₂`: pairwise LCA via Euler-tour `±1`-RMQ.
-/

public section

namespace Papers.arxiv_2411_11049

open SimpleGraph

/-- A `±1` array on `Fin E`: consecutive entries differ by exactly `1`. -/
@[expose] def IsPmOneArray {E : ℕ} (A : Fin E → ℕ) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < E),
    A ⟨k + 1, hk⟩ = A ⟨k, by omega⟩ + 1 ∨ A ⟨k, by omega⟩ = A ⟨k + 1, hk⟩ + 1

/-- The Euler-tour depth array of any `TreeInstance` satisfies `IsPmOneArray`. -/
theorem TreeInstance.isPmOneArray_edepth (inst : TreeInstance) : IsPmOneArray inst.edepth :=
  inst.edepth_pm1

/-- Four Russians block size `b = max 1 (Nat.log 2 E / 2)`. -/
@[expose] def rmqBlockSize (E : ℕ) : ℕ := max 1 (Nat.log 2 E / 2)

theorem rmqBlockSize_eq (E : ℕ) : rmqBlockSize E = max 1 (Nat.log 2 E / 2) := rfl

/-- Number of blocks `B = (E + b - 1) / b` covering `[0, E)`. -/
@[expose] def rmqNumBlocks (E : ℕ) : ℕ :=
  let b := rmqBlockSize E
  (E + b - 1) / b

theorem rmqBlockSize_pos (E : ℕ) : 1 ≤ rmqBlockSize E := le_max_left _ _

theorem rmqBlockSize_le (E : ℕ) (hE : 1 ≤ E) : rmqBlockSize E ≤ E := by
  unfold rmqBlockSize
  refine max_le hE ?_
  have hlog : Nat.log 2 E < E := Nat.log_lt_self 2 (by omega)
  omega

theorem rmqNumBlocks_pos (E : ℕ) (hE : 1 ≤ E) : 1 ≤ rmqNumBlocks E := by
  unfold rmqNumBlocks
  have hb := rmqBlockSize_pos E
  have hle : rmqBlockSize E ≤ E + rmqBlockSize E - 1 := by omega
  exact Nat.div_pos hle (by omega)

theorem rmqNumBlocks_le (E : ℕ) (hE : 1 ≤ E) : rmqNumBlocks E ≤ E := by
  unfold rmqNumBlocks; dsimp only
  set b := rmqBlockSize E
  have hb : 1 ≤ b := rmqBlockSize_pos E
  have h1 : E + b - 1 ≤ (b - 1) + E * b := by
    have : E ≤ E * b := Nat.le_mul_of_pos_right E (by omega)
    omega
  have h2 : (E + b - 1) / b ≤ ((b - 1) + E * b) / b := Nat.div_le_div_right h1
  have h3 : ((b - 1) + E * b) / b = E := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  omega

theorem rmqNumBlocks_mul_blockSize_ge (E : ℕ) (hE : 1 ≤ E) :
    E ≤ rmqNumBlocks E * rmqBlockSize E := by
  unfold rmqNumBlocks; dsimp only
  set b := rmqBlockSize E
  have hb : 1 ≤ b := rmqBlockSize_pos E
  have hdiv : b * ((E + b - 1) / b) + (E + b - 1) % b = E + b - 1 := Nat.div_add_mod _ _
  have hmod : (E + b - 1) % b < b := Nat.mod_lt _ (by omega)
  rw [Nat.mul_comm] at hdiv
  omega

/-- Elementary bound `b^2 ≤ 2^(b + 1)` for every `b ≥ 1`. -/
private lemma sq_le_two_pow_succ : ∀ b : ℕ, 1 ≤ b → b * b ≤ 2 ^ (b + 1)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | b + 4, _ => by
    have ih := sq_le_two_pow_succ (b + 3) (by omega)
    have hpow : 2 ^ (b + 4 + 1) = 2 * 2 ^ (b + 3 + 1) := by
      have : b + 4 + 1 = (b + 3 + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; ring
    nlinarith

/-- Linear micro-block table size bound: `2^(b - 1) * b^2 ≤ E` for all `E ≥ 1`. -/
theorem rmqMicroTable_size_le (E : ℕ) (hE : 1 ≤ E) :
    2 ^ (rmqBlockSize E - 1) * (rmqBlockSize E * rmqBlockSize E) ≤ E := by
  set b := rmqBlockSize E
  by_cases hb1 : b = 1
  · simp [hb1, hE]
  · have hb2 : 2 ≤ b := by have := rmqBlockSize_pos E; omega
    have hblog : b = Nat.log 2 E / 2 := by
      unfold b rmqBlockSize
      have hlt : 1 < Nat.log 2 E / 2 := by
        by_contra hle
        have : max 1 (Nat.log 2 E / 2) = 1 := max_eq_left (by omega)
        exact hb1 this
      exact max_eq_right (by omega)
    have h2b_le : 2 * b ≤ Nat.log 2 E := by omega
    have hsq := sq_le_two_pow_succ b (by omega)
    have hmul : 2 ^ (b - 1) * (b * b) ≤ 2 ^ (b - 1) * 2 ^ (b + 1) :=
      Nat.mul_le_mul_left _ hsq
    have hexp : 2 ^ (b - 1) * 2 ^ (b + 1) = 2 ^ (2 * b) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow_le : 2 ^ (2 * b) ≤ 2 ^ (Nat.log 2 E) := Nat.pow_le_pow_right (by decide) h2b_le
    have hlog_le : 2 ^ (Nat.log 2 E) ≤ E := Nat.pow_log_le_self 2 (by omega)
    omega

/-- Linear sparse-table size bound: `B * (Nat.log 2 B + 1) ≤ 8 * E` for all `E ≥ 1`. -/
theorem rmqSparseTable_size_le (E : ℕ) (hE : 1 ≤ E) :
    rmqNumBlocks E * (Nat.log 2 (rmqNumBlocks E) + 1) ≤ 8 * E := by
  set b := rmqBlockSize E
  set B := rmqNumBlocks E
  have hb := rmqBlockSize_pos E
  have hB_le_E := rmqNumBlocks_le E hE
  have hlogB : Nat.log 2 B ≤ Nat.log 2 E := Nat.log_mono_right hB_le_E
  have hB_bound : B * b ≤ E + b - 1 := Nat.div_mul_le_self (E + b - 1) b
  have hlogE_le : Nat.log 2 E + 1 ≤ 4 * b := by
    have h1 : Nat.log 2 E / 2 ≤ b := le_max_right _ _
    omega
  have hmul1 : B * (Nat.log 2 B + 1) ≤ B * (4 * b) :=
    Nat.mul_le_mul_left B (by omega)
  have hmul2 : B * (4 * b) = 4 * (B * b) := by ring
  have hb_le_E := rmqBlockSize_le E hE
  omega

/-- Relative height offset inside a micro-block with bitmask `mask` starting from baseline `b`
(strictly positive on `[0, b)` so no underflow occurs): step `t` adds `+1` if bit `t` of `mask`
is `1`, else `-1`. -/
@[expose] def maskHeight (b mask : ℕ) : ℕ → ℕ
  | 0 => b
  | t + 1 => if (mask >>> t) &&& 1 = 1 then maskHeight b mask t + 1 else maskHeight b mask t - 1

theorem maskHeight_zero (b mask : ℕ) : maskHeight b mask 0 = b := rfl

theorem maskHeight_succ (b mask t : ℕ) :
    maskHeight b mask (t + 1) =
      if (mask >>> t) &&& 1 = 1 then maskHeight b mask t + 1 else maskHeight b mask t - 1 := rfl

theorem maskHeight_ge (b mask : ℕ) : ∀ t ≤ b, b - t ≤ maskHeight b mask t := by
  intro t
  induction t with
  | zero => intro _; simp [maskHeight]
  | succ k ih =>
    intro hk
    have hk' := ih (by omega)
    dsimp only [maskHeight]
    split_ifs <;> omega

theorem maskHeight_le (b mask : ℕ) : ∀ t, maskHeight b mask t ≤ b + t := by
  intro t
  induction t with
  | zero => simp [maskHeight]
  | succ k ih =>
    dsimp only [maskHeight]
    split_ifs <;> omega

/-- Step bit `t` of block `p` of `A`: `1` iff padded (`p*b + t + 1 ≥ E`) or `+1` step. -/
@[expose] def rmqBlockBit {E : ℕ} (A : Fin E → ℕ) (p t : ℕ) : ℕ :=
  let b := rmqBlockSize E
  if h : p * b + t + 1 < E then
    if A ⟨p * b + t + 1, h⟩ = A ⟨p * b + t, by omega⟩ + 1 then 1 else 0
  else 1

theorem rmqBlockBit_eq {E : ℕ} (A : Fin E → ℕ) (p t : ℕ) :
    rmqBlockBit A p t =
      if h : p * rmqBlockSize E + t + 1 < E then
        if A ⟨p * rmqBlockSize E + t + 1, h⟩ = A ⟨p * rmqBlockSize E + t, by omega⟩ + 1
        then 1 else 0
      else 1 := rfl

theorem rmqBlockBit_le_one {E : ℕ} (A : Fin E → ℕ) (p t : ℕ) : rmqBlockBit A p t ≤ 1 := by
  unfold rmqBlockBit; dsimp only; split_ifs <;> omega

/-- Canonical bitmask of block `p` (`0 ≤ p < B`) of a `±1` array `A : Fin E → ℕ`. -/
def rmqBlockMask {E : ℕ} (A : Fin E → ℕ) (p : ℕ) : ℕ :=
  (List.range (rmqBlockSize E - 1)).foldl (fun acc t ↦ acc + rmqBlockBit A p t * 2 ^ t) 0

private lemma foldl_bits_lt (f : ℕ → ℕ) (hf : ∀ s, f s ≤ 1) :
    ∀ k, (List.range k).foldl (fun acc s ↦ acc + f s * 2 ^ s) 0 < 2 ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmul : f m * 2 ^ m ≤ 2 ^ m := by
      calc f m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (hf m)
        _ = 2 ^ m := Nat.one_mul _
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

theorem rmqBlockMask_lt {E : ℕ} (A : Fin E → ℕ) (p : ℕ) :
    rmqBlockMask A p < 2 ^ (rmqBlockSize E - 1) :=
  foldl_bits_lt (rmqBlockBit A p) (rmqBlockBit_le_one A p) (rmqBlockSize E - 1)

/-- Bit `t` (`t < b - 1`) of `rmqBlockMask A p` equals `rmqBlockBit A p t`. -/
theorem rmqBlockMask_bit {E : ℕ} (A : Fin E → ℕ) (p t : ℕ) (ht : t < rmqBlockSize E - 1) :
    ((rmqBlockMask A p) >>> t) &&& 1 = rmqBlockBit A p t := by
  unfold rmqBlockMask
  have haux : ∀ k, t < k →
      (((List.range k).foldl (fun acc s ↦ acc + rmqBlockBit A p s * 2 ^ s) 0) >>> t) &&& 1 =
        rmqBlockBit A p t := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ m ih =>
      intro htm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl (fun acc s ↦ acc + rmqBlockBit A p s * 2 ^ s) 0
      have hprev_lt : prev < 2 ^ m :=
        foldl_bits_lt (rmqBlockBit A p) (rmqBlockBit_le_one A p) m
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      by_cases htm' : t = m
      · subst htm'
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt hprev_lt, Nat.zero_add]
        have hle := rmqBlockBit_le_one A p t
        rcases (show rmqBlockBit A p t = 0 ∨ rmqBlockBit A p t = 1 by omega) with h0 | h1
        · simp [h0]
        · simp [h1]
      · have hlt : t < m := by omega
        have hpow_split : 2 ^ m = 2 ^ (m - t) * 2 ^ t := by
          rw [← Nat.pow_add]; congr 1; omega
        obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (m - t) := dvd_pow_self 2 (by omega)
        have hdiv : (prev + rmqBlockBit A p m * 2 ^ m) / 2 ^ t =
            prev / 2 ^ t + rmqBlockBit A p m * (2 * q) := by
          rw [hpow_split, hq, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
        rw [hdiv]
        have hmod : (prev / 2 ^ t + rmqBlockBit A p m * (2 * q)) % 2 = (prev / 2 ^ t) % 2 := by
          rw [show rmqBlockBit A p m * (2 * q) = 2 * (rmqBlockBit A p m * q) by ring,
            Nat.add_mul_mod_self_left]
        rw [hmod]
        have hih := ih hlt
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hih
        exact hih
  exact haux (rmqBlockSize E - 1) ht

/-- Exact affine correspondence between `A[p * b + t]` and `maskHeight b (rmqBlockMask A p) t`
inside block `p` for every `t` with `p * b + t < E`. -/
theorem array_eq_maskHeight {E : ℕ} {A : Fin E → ℕ} (hpm : IsPmOneArray A) (p : ℕ) :
    ∀ (t : ℕ) (_ : t < rmqBlockSize E) (ht_E : p * rmqBlockSize E + t < E),
      A ⟨p * rmqBlockSize E + t, ht_E⟩ + rmqBlockSize E =
        A ⟨p * rmqBlockSize E, by omega⟩ + maskHeight (rmqBlockSize E) (rmqBlockMask A p) t := by
  intro t
  induction t with
  | zero =>
    intro _ _
    simp [maskHeight]
  | succ k ih =>
    intro hk_b hk_E
    have hih := ih (by omega) (by omega)
    have hbit := rmqBlockMask_bit A p k (by omega)
    have hstep := hpm (p * rmqBlockSize E + k) (by omega)
    have hge := maskHeight_ge (rmqBlockSize E) (rmqBlockMask A p) k (by omega)
    dsimp only [maskHeight]
    rw [hbit]
    have hbit_eq : rmqBlockBit A p k =
        if A ⟨p * rmqBlockSize E + k + 1, by omega⟩ =
          A ⟨p * rmqBlockSize E + k, by omega⟩ + 1 then 1 else 0 := by
      unfold rmqBlockBit; dsimp only
      simp only [show p * rmqBlockSize E + k + 1 < E by omega, ↓reduceDIte]
    rw [hbit_eq]
    have hassoc : (⟨p * rmqBlockSize E + (k + 1), hk_E⟩ : Fin E) =
        ⟨p * rmqBlockSize E + k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hassoc]
    rcases hstep with hup | hdn
    · have hup' : A ⟨p * rmqBlockSize E + k + 1, by omega⟩ =
          A ⟨p * rmqBlockSize E + k, by omega⟩ + 1 := hup
      simp only [hup', ↓reduceIte]
      omega
    · have hne : ¬ A ⟨p * rmqBlockSize E + k + 1, by omega⟩ =
          A ⟨p * rmqBlockSize E + k, by omega⟩ + 1 := by omega
      simp only [hne, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide]
      omega

/-- Exact comparison preservation inside block `p`: `A[p*b + i] ≤ A[p*b + j]` iff
`maskHeight b (rmqBlockMask A p) i ≤ maskHeight b (rmqBlockMask A p) j`. -/
theorem array_le_iff_maskHeight_le {E : ℕ} {A : Fin E → ℕ} (hpm : IsPmOneArray A) (p : ℕ)
    {i j : ℕ} (hi_b : i < rmqBlockSize E) (hj_b : j < rmqBlockSize E)
    (hi_E : p * rmqBlockSize E + i < E) (hj_E : p * rmqBlockSize E + j < E) :
    A ⟨p * rmqBlockSize E + i, hi_E⟩ ≤ A ⟨p * rmqBlockSize E + j, hj_E⟩ ↔
      maskHeight (rmqBlockSize E) (rmqBlockMask A p) i ≤
        maskHeight (rmqBlockSize E) (rmqBlockMask A p) j := by
  have hi := array_eq_maskHeight hpm p i hi_b hi_E
  have hj := array_eq_maskHeight hpm p j hj_b hj_E
  omega

/-- Micro-block argmin offset in `[i, i + d]` for bitmask `mask`, breaking ties toward the
leftmost minimum. -/
@[expose] def rmqMicroArgmin (b mask i : ℕ) : ℕ → ℕ
  | 0 => i
  | d + 1 =>
    let prev := rmqMicroArgmin b mask i d
    if maskHeight b mask (i + d + 1) < maskHeight b mask prev then i + d + 1 else prev

theorem rmqMicroArgmin_zero (b mask i : ℕ) : rmqMicroArgmin b mask i 0 = i := rfl

theorem rmqMicroArgmin_succ (b mask i d : ℕ) :
    rmqMicroArgmin b mask i (d + 1) =
      let prev := rmqMicroArgmin b mask i d
      if maskHeight b mask (i + d + 1) < maskHeight b mask prev then i + d + 1 else prev := rfl

theorem rmqMicroArgmin_bounds (b mask i : ℕ) :
    ∀ d, i ≤ rmqMicroArgmin b mask i d ∧ rmqMicroArgmin b mask i d ≤ i + d := by
  intro d
  induction d with
  | zero => simp [rmqMicroArgmin]
  | succ k ih =>
    dsimp only [rmqMicroArgmin]
    split_ifs <;> omega

theorem rmqMicroArgmin_isMin (b mask i : ℕ) :
    ∀ d t, i ≤ t → t ≤ i + d →
      maskHeight b mask (rmqMicroArgmin b mask i d) ≤ maskHeight b mask t := by
  intro d
  induction d with
  | zero =>
    intro t ht1 ht2
    have hti : t = i := by omega
    subst hti; simp [rmqMicroArgmin]
  | succ k ih =>
    intro t ht1 ht2
    dsimp only [rmqMicroArgmin]
    split_ifs with hlt
    · by_cases hlast : t = i + k + 1
      · subst hlast; exact le_rfl
      · exact (le_of_lt hlt).trans (ih t ht1 (by omega))
    · by_cases hlast : t = i + k + 1
      · subst hlast; omega
      · exact ih t ht1 (by omega)

/-- Convenience argmin of two array indices `i, j < E`. -/
@[expose] def argmin2 {E : ℕ} (A : Fin E → ℕ) (i j : Fin E) : Fin E :=
  if A i ≤ A j then i else j

theorem argmin2_le_left {E : ℕ} (A : Fin E → ℕ) (i j : Fin E) :
    A (argmin2 A i j) ≤ A i := by
  unfold argmin2; split_ifs <;> omega

theorem argmin2_le_right {E : ℕ} (A : Fin E → ℕ) (i j : Fin E) :
    A (argmin2 A i j) ≤ A j := by
  unfold argmin2; split_ifs <;> omega

theorem argmin2_mem {E : ℕ} (A : Fin E → ℕ) (i j : Fin E) :
    argmin2 A i j = i ∨ argmin2 A i j = j := by
  unfold argmin2; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Minimum index in full block `p < rmqNumBlocks E` (clamped at `E - 1`). -/
def rmqBlockMinIdx {E : ℕ} (hE : 1 ≤ E) (A : Fin E → ℕ) (p : ℕ) (hp : p < rmqNumBlocks E) :
    Fin E :=
  let b := rmqBlockSize E
  let lastOff := min (b - 1) (E - 1 - p * b)
  let off := rmqMicroArgmin b (rmqBlockMask A p) 0 lastOff
  ⟨p * b + off, by
    have hb := rmqBlockSize_pos E
    have hpb : p * b < E := by
      unfold rmqNumBlocks at hp
      have h1 : p + 1 ≤ (E + b - 1) / b := hp
      have h2 := Nat.mul_le_mul_right b h1
      have h3 := Nat.div_mul_le_self (E + b - 1) b
      have h4 : (p + 1) * b = p * b + b := by ring
      omega
    have hoff := (rmqMicroArgmin_bounds b (rmqBlockMask A p) 0 lastOff).2
    omega⟩

theorem rmqBlockMinIdx_mem {E : ℕ} (hE : 1 ≤ E) (A : Fin E → ℕ) (p : ℕ)
    (hp : p < rmqNumBlocks E) :
    p * rmqBlockSize E ≤ (rmqBlockMinIdx hE A p hp).val ∧
      (rmqBlockMinIdx hE A p hp).val < (p + 1) * rmqBlockSize E := by
  unfold rmqBlockMinIdx; dsimp only
  have hb := rmqBlockSize_pos E
  have hoff := rmqMicroArgmin_bounds (rmqBlockSize E) (rmqBlockMask A p) 0
    (min (rmqBlockSize E - 1) (E - 1 - p * rmqBlockSize E))
  have hmul : (p + 1) * rmqBlockSize E = p * rmqBlockSize E + rmqBlockSize E := by ring
  omega

theorem rmqBlockMinIdx_isMin {E : ℕ} (hE : 1 ≤ E) {A : Fin E → ℕ} (hpm : IsPmOneArray A)
    (p : ℕ) (hp : p < rmqNumBlocks E) (k : Fin E)
    (hk1 : p * rmqBlockSize E ≤ k.val) (hk2 : k.val < (p + 1) * rmqBlockSize E) :
    A (rmqBlockMinIdx hE A p hp) ≤ A k := by
  unfold rmqBlockMinIdx; dsimp only
  set b := rmqBlockSize E
  have hb : 1 ≤ b := rmqBlockSize_pos E
  have hmul : (p + 1) * b = p * b + b := by ring
  have hk_off_lt : k.val - p * b < b := by omega
  have hlast : k.val - p * b ≤ min (b - 1) (E - 1 - p * b) := by omega
  have hmin_off := rmqMicroArgmin_isMin b (rmqBlockMask A p) 0
    (min (b - 1) (E - 1 - p * b)) (k.val - p * b) (Nat.zero_le _) (by omega)
  have hoff_lt : rmqMicroArgmin b (rmqBlockMask A p) 0 (min (b - 1) (E - 1 - p * b)) < b := by
    have := (rmqMicroArgmin_bounds b (rmqBlockMask A p) 0 (min (b - 1) (E - 1 - p * b))).2
    omega
  have hres_lt : p * b + rmqMicroArgmin b (rmqBlockMask A p) 0
      (min (b - 1) (E - 1 - p * b)) < E := (rmqBlockMinIdx hE A p hp).isLt
  have hk_lt_E : p * rmqBlockSize E + (k.val - p * b) < E := by
    have := k.isLt; dsimp only [b] at *; omega
  have hk_eq : (⟨p * b + (k.val - p * b), by omega⟩ : Fin E) = k :=
    Fin.ext (by dsimp only; omega)
  rw [← hk_eq]
  exact (array_le_iff_maskHeight_le hpm p hoff_lt hk_off_lt hres_lt hk_lt_E).mpr hmin_off

/-- Sparse table over the `B = rmqNumBlocks E` block minima:
`rmqSparse hE A j i` returns an index in `[i * b, (i + 2^j) * b) ∩ [0, E)` minimizing `A`. -/
def rmqSparse {E : ℕ} (hE : 1 ≤ E) (A : Fin E → ℕ) :
    ∀ (j i : ℕ), i + 2 ^ j ≤ rmqNumBlocks E → Fin E
  | 0, i, hi => rmqBlockMinIdx hE A i (by simp only [Nat.pow_zero] at hi; omega)
  | j + 1, i, hi =>
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    argmin2 A
      (rmqSparse hE A j i (by rw [hpow] at hi; omega))
      (rmqSparse hE A j (i + 2 ^ j) (by rw [hpow] at hi; omega))

theorem rmqSparse_bounds {E : ℕ} (hE : 1 ≤ E) (A : Fin E → ℕ) :
    ∀ (j i : ℕ) (hi : i + 2 ^ j ≤ rmqNumBlocks E),
      i * rmqBlockSize E ≤ (rmqSparse hE A j i hi).val ∧
        (rmqSparse hE A j i hi).val < (i + 2 ^ j) * rmqBlockSize E := by
  intro j
  induction j with
  | zero =>
    intro i hi
    have hi' : i < rmqNumBlocks E := by simp only [Nat.pow_zero] at hi; omega
    simpa [rmqSparse] using rmqBlockMinIdx_mem hE A i hi'
  | succ k ih =>
    intro i hi
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    dsimp only [rmqSparse]
    have h1 := ih i (by rw [hpow] at hi; omega)
    have h2 := ih (i + 2 ^ k) (by rw [hpow] at hi; omega)
    have hle1 : i * rmqBlockSize E ≤ (i + 2 ^ k) * rmqBlockSize E :=
      Nat.mul_le_mul_right _ (by omega)
    have hle2 : (i + 2 ^ k) * rmqBlockSize E ≤ (i + 2 ^ (k + 1)) * rmqBlockSize E :=
      Nat.mul_le_mul_right _ (by omega)
    have hle3 : (i + 2 ^ k + 2 ^ k) * rmqBlockSize E = (i + 2 ^ (k + 1)) * rmqBlockSize E := by
      congr 1; omega
    rcases argmin2_mem A (rmqSparse hE A k i (by rw [hpow] at hi; omega))
        (rmqSparse hE A k (i + 2 ^ k) (by rw [hpow] at hi; omega)) with h | h <;>
      rw [h] <;> omega

theorem rmqSparse_isMin {E : ℕ} (hE : 1 ≤ E) {A : Fin E → ℕ} (hpm : IsPmOneArray A) :
    ∀ (j i : ℕ) (hi : i + 2 ^ j ≤ rmqNumBlocks E) (k : Fin E),
      i * rmqBlockSize E ≤ k.val → k.val < (i + 2 ^ j) * rmqBlockSize E →
      A (rmqSparse hE A j i hi) ≤ A k := by
  intro j
  induction j with
  | zero =>
    intro i hi k hk1 hk2
    have hi' : i < rmqNumBlocks E := by simp only [Nat.pow_zero] at hi; omega
    simpa [rmqSparse] using rmqBlockMinIdx_isMin hE hpm i hi' k hk1 hk2
  | succ m ih =>
    intro i hi k hk1 hk2
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    dsimp only [rmqSparse]
    by_cases hmid : k.val < (i + 2 ^ m) * rmqBlockSize E
    · exact (argmin2_le_left A _ _).trans (ih i (by rw [hpow] at hi; omega) k hk1 hmid)
    · have htop : (i + 2 ^ m + 2 ^ m) * rmqBlockSize E = (i + 2 ^ (m + 1)) * rmqBlockSize E := by
        congr 1; omega
      exact (argmin2_le_right A _ _).trans
        (ih (i + 2 ^ m) (by rw [hpow] at hi; omega) k (by omega) (by omega))

/-- Four Russians `O(1)` range minimum query returning an index in `[l, r]` minimizing `A`. -/
def rmqQuery {E : ℕ} (hE : 1 ≤ E) (A : Fin E → ℕ) (l r : Fin E) (hlr : l.val ≤ r.val) : Fin E :=
  let b := rmqBlockSize E
  let bl := l.val / b
  let br := r.val / b
  let il := l.val % b
  let ir := r.val % b
  if hsame : bl = br then
    let off := rmqMicroArgmin b (rmqBlockMask A bl) il (ir - il)
    ⟨bl * b + off, by
      have hb := rmqBlockSize_pos E
      have hoff := (rmqMicroArgmin_bounds b (rmqBlockMask A bl) il (ir - il)).2
      have hdiv_l : bl * b + il = l.val := by
        have := Nat.div_add_mod l.val b; rw [Nat.mul_comm] at this; exact this
      have hdiv_r : br * b + ir = r.val := by
        have := Nat.div_add_mod r.val b; rw [Nat.mul_comm] at this; exact this
      have hmul_eq : bl * b = br * b := congrArg (· * b) hsame
      have hle_il : il ≤ ir := by omega
      have := r.isLt
      omega⟩
  else
    let offL := rmqMicroArgmin b (rmqBlockMask A bl) il (b - 1 - il)
    let offR := rmqMicroArgmin b (rmqBlockMask A br) 0 ir
    let candL : Fin E := ⟨bl * b + offL, by
      have hb := rmqBlockSize_pos E
      have hbl_lt : bl < br := by
        have hle := Nat.div_le_div_right (c := b) hlr
        omega
      have hoff := (rmqMicroArgmin_bounds b (rmqBlockMask A bl) il (b - 1 - il)).2
      have hmod_l : il < b := Nat.mod_lt l.val (by omega)
      have hdiv_r : br * b + ir = r.val := by
        have := Nat.div_add_mod r.val b; rw [Nat.mul_comm] at this; exact this
      have hmul : (bl + 1) * b ≤ br * b := Nat.mul_le_mul_right b hbl_lt
      have hmul' : (bl + 1) * b = bl * b + b := by ring
      have := r.isLt
      omega⟩
    let candR : Fin E := ⟨br * b + offR, by
      have hb := rmqBlockSize_pos E
      have hoff := (rmqMicroArgmin_bounds b (rmqBlockMask A br) 0 ir).2
      have hdiv_r : br * b + ir = r.val := by
        have := Nat.div_add_mod r.val b; rw [Nat.mul_comm] at this; exact this
      have := r.isLt
      omega⟩
    let best := argmin2 A candL candR
    if hmid : bl + 1 < br then
      let len := br - bl - 1
      let k := Nat.log 2 len
      have hpow_le : 2 ^ k ≤ len := Nat.pow_log_le_self 2 (by omega)
      have hbr_lt : br < rmqNumBlocks E := by
        have h1 : br * rmqBlockSize E < E := by
          have hdiv_r : br * rmqBlockSize E + ir = r.val := by
            have := Nat.div_add_mod r.val (rmqBlockSize E); rw [Nat.mul_comm] at this; exact this
          have := r.isLt; omega
        have h2 := rmqNumBlocks_mul_blockSize_ge E hE
        by_contra hge
        have h3 : rmqNumBlocks E * rmqBlockSize E ≤ br * rmqBlockSize E :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h2k_le_br : 2 ^ k ≤ br := hpow_le.trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
      let candM1 := rmqSparse hE A k (bl + 1) (by dsimp only [len] at hpow_le; omega)
      let candM2 := rmqSparse hE A k (br - 2 ^ k) (by omega)
      argmin2 A best (argmin2 A candM1 candM2)
    else best

private lemma rmqMicro_fin_le {E : ℕ} {A : Fin E → ℕ} (hpm : IsPmOneArray A)
    (p i d : ℕ) (hid : i + d < rmqBlockSize E)
    (hres_lt : p * rmqBlockSize E + rmqMicroArgmin (rmqBlockSize E) (rmqBlockMask A p) i d < E)
    (k : Fin E) (hk1 : p * rmqBlockSize E + i ≤ k.val)
    (hk2 : k.val ≤ p * rmqBlockSize E + (i + d)) :
    A ⟨p * rmqBlockSize E + rmqMicroArgmin (rmqBlockSize E) (rmqBlockMask A p) i d, hres_lt⟩ ≤
      A k := by
  have hoff := rmqMicroArgmin_bounds (rmqBlockSize E) (rmqBlockMask A p) i d
  have hmin := rmqMicroArgmin_isMin (rmqBlockSize E) (rmqBlockMask A p) i d
    (k.val - p * rmqBlockSize E) (by omega) (by omega)
  have hk_eq : (⟨p * rmqBlockSize E + (k.val - p * rmqBlockSize E), by omega⟩ : Fin E) = k :=
    Fin.ext (by dsimp only; omega)
  rw [← hk_eq]
  exact (array_le_iff_maskHeight_le hpm p (by omega) (by omega) hres_lt (by omega)).mpr hmin

/-- Exact correctness of Four Russians `±1`-RMQ: `rmqQuery` returns an index in `[l, r]`
minimizing `A` over `[l, r]`. -/
theorem rmqQuery_isMin {E : ℕ} (hE : 1 ≤ E) {A : Fin E → ℕ} (hpm : IsPmOneArray A)
    (l r : Fin E) (hlr : l.val ≤ r.val) :
    let q := rmqQuery hE A l r hlr
    l.val ≤ q.val ∧ q.val ≤ r.val ∧
      ∀ k : Fin E, l.val ≤ k.val → k.val ≤ r.val → A q ≤ A k := by
  dsimp only
  unfold rmqQuery
  dsimp only
  have hb : 1 ≤ rmqBlockSize E := rmqBlockSize_pos E
  have hdiv_l : (l.val / rmqBlockSize E) * rmqBlockSize E + l.val % rmqBlockSize E = l.val := by
    have := Nat.div_add_mod l.val (rmqBlockSize E); rw [Nat.mul_comm] at this; exact this
  have hdiv_r : (r.val / rmqBlockSize E) * rmqBlockSize E + r.val % rmqBlockSize E = r.val := by
    have := Nat.div_add_mod r.val (rmqBlockSize E); rw [Nat.mul_comm] at this; exact this
  have hmod_l : l.val % rmqBlockSize E < rmqBlockSize E := Nat.mod_lt l.val (by omega)
  have hmod_r : r.val % rmqBlockSize E < rmqBlockSize E := Nat.mod_lt r.val (by omega)
  split_ifs with hsame hmid
  · have hmul_eq : (l.val / rmqBlockSize E) * rmqBlockSize E =
        (r.val / rmqBlockSize E) * rmqBlockSize E := congrArg (· * rmqBlockSize E) hsame
    have hil_le : l.val % rmqBlockSize E ≤ r.val % rmqBlockSize E := by omega
    have hoff := rmqMicroArgmin_bounds (rmqBlockSize E) (rmqBlockMask A (l.val / rmqBlockSize E))
      (l.val % rmqBlockSize E) (r.val % rmqBlockSize E - l.val % rmqBlockSize E)
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun k hk1 hk2 ↦ ?_⟩
    exact rmqMicro_fin_le hpm _ _ _ (by omega) _ k (by omega) (by omega)
  · have hbl_lt : l.val / rmqBlockSize E < r.val / rmqBlockSize E := by omega
    have hoffL := rmqMicroArgmin_bounds (rmqBlockSize E) (rmqBlockMask A (l.val / rmqBlockSize E))
      (l.val % rmqBlockSize E) (rmqBlockSize E - 1 - l.val % rmqBlockSize E)
    have hoffR := rmqMicroArgmin_bounds (rmqBlockSize E) (rmqBlockMask A (r.val / rmqBlockSize E))
      0 (r.val % rmqBlockSize E)
    set len := r.val / rmqBlockSize E - l.val / rmqBlockSize E - 1
    set kk := Nat.log 2 len
    have hpow_pos : 0 < 2 ^ kk := Nat.two_pow_pos kk
    have hpow_le : 2 ^ kk ≤ len := Nat.pow_log_le_self 2 (by omega)
    have hpow_gt : len < 2 ^ (kk + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hpow_dbl : 2 ^ (kk + 1) = 2 ^ kk + 2 ^ kk := by rw [Nat.pow_succ]; omega
    have hbr_lt : r.val / rmqBlockSize E < rmqNumBlocks E := by
      have h1 : (r.val / rmqBlockSize E) * rmqBlockSize E < E := by have := r.isLt; omega
      have h2 := rmqNumBlocks_mul_blockSize_ge E hE
      by_contra hge
      have h3 : rmqNumBlocks E * rmqBlockSize E ≤ (r.val / rmqBlockSize E) * rmqBlockSize E :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hm1 := rmqSparse_bounds hE A kk (l.val / rmqBlockSize E + 1) (by omega)
    have h2k_le_br : 2 ^ kk ≤ r.val / rmqBlockSize E :=
      hpow_le.trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
    have hm2 := rmqSparse_bounds hE A kk (r.val / rmqBlockSize E - 2 ^ kk) (by omega)
    have hmul_l : (l.val / rmqBlockSize E + 1) * rmqBlockSize E =
        (l.val / rmqBlockSize E) * rmqBlockSize E + rmqBlockSize E := by ring
    have hmul_le1 : (l.val / rmqBlockSize E + 1) * rmqBlockSize E ≤
        (r.val / rmqBlockSize E) * rmqBlockSize E := Nat.mul_le_mul_right _ hbl_lt
    have hmul_m1 : (l.val / rmqBlockSize E + 1 + 2 ^ kk) * rmqBlockSize E ≤
        (r.val / rmqBlockSize E) * rmqBlockSize E := Nat.mul_le_mul_right _ (by omega)
    have hmul_m2_lo : (l.val / rmqBlockSize E + 1) * rmqBlockSize E ≤
        (r.val / rmqBlockSize E - 2 ^ kk) * rmqBlockSize E := Nat.mul_le_mul_right _ (by omega)
    have hmul_m2_hi : (r.val / rmqBlockSize E - 2 ^ kk + 2 ^ kk) * rmqBlockSize E =
        (r.val / rmqBlockSize E) * rmqBlockSize E := by congr 1; omega
    refine ⟨?_, ?_, fun k hk1 hk2 ↦ ?_⟩
    · rcases argmin2_mem A _ _ with h | h <;> rw [h]
      · rcases argmin2_mem A _ _ with h' | h' <;> rw [h'] <;> dsimp only <;> omega
      · rcases argmin2_mem A _ _ with h' | h' <;> rw [h'] <;>
          (dsimp only [kk, len] at hm1 hm2 hmul_m1 hmul_m2_lo hmul_m2_hi; omega)
    · rcases argmin2_mem A _ _ with h | h <;> rw [h]
      · rcases argmin2_mem A _ _ with h' | h' <;> rw [h'] <;> dsimp only <;> omega
      · rcases argmin2_mem A _ _ with h' | h' <;> rw [h'] <;>
          (dsimp only [kk, len] at hm1 hm2 hmul_m1 hmul_m2_lo hmul_m2_hi; omega)
    · by_cases hkL : k.val < (l.val / rmqBlockSize E + 1) * rmqBlockSize E
      · refine (argmin2_le_left A _ _).trans ((argmin2_le_left A _ _).trans ?_)
        exact rmqMicro_fin_le hpm _ _ _ (by omega) _ k (by omega) (by omega)
      · by_cases hkR : (r.val / rmqBlockSize E) * rmqBlockSize E ≤ k.val
        · refine (argmin2_le_left A _ _).trans ((argmin2_le_right A _ _).trans ?_)
          exact rmqMicro_fin_le hpm _ _ _ (by omega) _ k (by omega) (by omega)
        · refine (argmin2_le_right A _ _).trans ?_
          by_cases hleft : k.val < (l.val / rmqBlockSize E + 1 + 2 ^ kk) * rmqBlockSize E
          · exact (argmin2_le_left A _ _).trans
              (rmqSparse_isMin hE hpm kk (l.val / rmqBlockSize E + 1) (by omega) k
                (by omega) hleft)
          · have hcov : (r.val / rmqBlockSize E - 2 ^ kk) * rmqBlockSize E ≤
                (l.val / rmqBlockSize E + 1 + 2 ^ kk) * rmqBlockSize E :=
              Nat.mul_le_mul_right _ (by omega)
            exact (argmin2_le_right A _ _).trans
              (rmqSparse_isMin hE hpm kk (r.val / rmqBlockSize E - 2 ^ kk) (by omega) k
                (by omega) (by omega))
  · have hbl_lt : l.val / rmqBlockSize E < r.val / rmqBlockSize E := by
      have := Nat.div_le_div_right (c := rmqBlockSize E) hlr; omega
    have hbr_eq : r.val / rmqBlockSize E = l.val / rmqBlockSize E + 1 := by omega
    have hoffL := rmqMicroArgmin_bounds (rmqBlockSize E) (rmqBlockMask A (l.val / rmqBlockSize E))
      (l.val % rmqBlockSize E) (rmqBlockSize E - 1 - l.val % rmqBlockSize E)
    have hoffR := rmqMicroArgmin_bounds (rmqBlockSize E) (rmqBlockMask A (r.val / rmqBlockSize E))
      0 (r.val % rmqBlockSize E)
    have hmul_l : (r.val / rmqBlockSize E) * rmqBlockSize E =
        (l.val / rmqBlockSize E) * rmqBlockSize E + rmqBlockSize E := by rw [hbr_eq]; ring
    refine ⟨?_, ?_, fun k hk1 hk2 ↦ ?_⟩
    · rcases argmin2_mem A _ _ with h | h <;> rw [h] <;> dsimp only <;> omega
    · rcases argmin2_mem A _ _ with h | h <;> rw [h] <;> dsimp only <;> omega
    · by_cases hkL : k.val < (r.val / rmqBlockSize E) * rmqBlockSize E
      · refine (argmin2_le_left A _ _).trans ?_
        exact rmqMicro_fin_le hpm _ _ _ (by omega) _ k (by omega) (by omega)
      · refine (argmin2_le_right A _ _).trans ?_
        exact rmqMicro_fin_le hpm _ _ _ (by omega) _ k (by omega) (by omega)

/-- **End-to-end Pure BFC00 Pairwise LCA**: querying Four Russians `±1`-RMQ on the Euler-tour
depth array `inst.edepth` between `min (firstIdx u) (firstIdx v)` and
`max (firstIdx u) (firstIdx v)` returns `lca₂ inst.hT inst.s u v`. -/
theorem euler_rmqQuery_eq_lca₂ (inst : TreeInstance) (u v : Fin inst.n) :
    let l : Fin inst.eulerLen := ⟨min (inst.firstIdx u) (inst.firstIdx v),
      min_lt_of_left_lt (inst.firstIdx_lt u)⟩
    let r : Fin inst.eulerLen := ⟨max (inst.firstIdx u) (inst.firstIdx v),
      max_lt (inst.firstIdx_lt u) (inst.firstIdx_lt v)⟩
    inst.euler (rmqQuery inst.eulerLen_pos inst.edepth l r min_le_max) =
      lca₂ inst.hT inst.s u v := by
  dsimp only
  have hrmq := rmqQuery_isMin inst.eulerLen_pos inst.edepth_pm1
    ⟨min (inst.firstIdx u) (inst.firstIdx v), min_lt_of_left_lt (inst.firstIdx_lt u)⟩
    ⟨max (inst.firstIdx u) (inst.firstIdx v), max_lt (inst.firstIdx_lt u) (inst.firstIdx_lt v)⟩
    min_le_max
  exact inst.euler_eq_lca₂_of_isMinDepth u v _ hrmq.1 hrmq.2.1 hrmq.2.2

end Papers.arxiv_2411_11049
