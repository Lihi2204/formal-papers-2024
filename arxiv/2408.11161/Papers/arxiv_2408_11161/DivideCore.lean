module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11161.LRBudget
public import Mathlib.Data.Nat.Log

import CslibFrontier.Algorithms.Lean.Huffman.Kraft
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Partition, Clamping, Advice Encoding, and Marking Procedures for `DIVIDE_k`

Structural foundations for Algorithm `DIVIDE_k` in Section 3 (`main.tex:175-251`) of Csaba and
Nagy-György, *On the Advice Complexity of Online Matching on the Line* (`arXiv:2408.11161`).

## Main definitions

- `Papers.arxiv_2408_11161.blockSize`, `blockStart`, `serverBlock`: balanced partition of `n`
  servers into `k` contiguous blocks `S_0, ..., S_{k-1}` of sizes `⌊n/k⌋` or `⌈n/k⌉`.
- `Papers.arxiv_2408_11161.boundaryMid`, `requestBlock`: block boundary midpoints `p_b` and
  disjoint line partition `B_0, ..., B_{k-1}`.
- `Papers.arxiv_2408_11161.clampNat`, `clampRealNat`: clamping of integer/real request positions
  to `{0, ..., N}`.
- `Papers.arxiv_2408_11161.DivideAdvice`, `divideAdviceBits`, `encodeDivideAdvice`,
  `decodeDivideAdvice`: fixed-width binary advice encoding/decoding reusing
  `Cslib.Algorithms.Lean.Huffman.bitsOfNat` and `natOfBits`.
- `Papers.arxiv_2408_11161.markedRight`, `markedLeft`, `markedServers`, `unmarkedServers`:
  First and Second Marking Procedures (`main.tex:204-214`).

## Main results

- `Papers.arxiv_2408_11161.decodeDivideAdvice_encode`: exact round-trip decoding of advice words.
- `Papers.arxiv_2408_11161.markedRight_eq_image_outRight`,
  `Papers.arxiv_2408_11161.markedLeft_eq_image_outLeft`,
  `Papers.arxiv_2408_11161.disjoint_markedRight_markedLeft`,
  `Papers.arxiv_2408_11161.unmarkedServers_eq_image_inside`: closed-form characterization of the
  marked and unmarked server sets in terms of the monotone optimal matching.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Balanced server block partition (`main.tex:187-190`) -/

/-- Size of server block `b : Fin k` when partitioning `n` servers into `k` balanced blocks
(`main.tex:187-189`, including the last block `S_k`). -/
def blockSize (n k : ℕ) (b : Fin k) : ℕ :=
  if b.1 < n % k then n / k + 1 else n / k

/-- Starting index (in `0 .. n`) of server block `b` (`0 ≤ b ≤ k`). -/
def blockStart (n k b : ℕ) : ℕ :=
  b * (n / k) + min b (n % k)

/-- `blockStart n k 0 = 0`. -/
@[simp]
theorem blockStart_zero (n k : ℕ) : blockStart n k 0 = 0 := by
  simp [blockStart]

/-- `blockStart n k k = n` whenever `1 ≤ k`. -/
theorem blockStart_self {n k : ℕ} (hk : 1 ≤ k) : blockStart n k k = n := by
  unfold blockStart
  have hmod : n % k < k := Nat.mod_lt n (by omega)
  rw [min_eq_right (le_of_lt hmod)]
  exact Nat.div_add_mod n k

/-- Recurrence relating `blockStart` and `blockSize`. -/
theorem blockStart_succ (n k : ℕ) (b : Fin k) :
    blockStart n k (b.1 + 1) = blockStart n k b.1 + blockSize n k b := by
  unfold blockStart blockSize
  by_cases h : b.1 < n % k
  · rw [ite_eq_left h]
    have h1 : min (b.1 + 1) (n % k) = b.1 + 1 := min_eq_left (by omega)
    have h2 : min b.1 (n % k) = b.1 := min_eq_left (by omega)
    rw [h1, h2]
    ring
  · rw [ite_eq_right h]
    have h1 : min (b.1 + 1) (n % k) = n % k := min_eq_right (by omega)
    have h2 : min b.1 (n % k) = n % k := min_eq_right (by omega)
    rw [h1, h2]
    ring

/-- Every block is nonempty when `1 ≤ k ≤ n`. -/
theorem one_le_blockSize {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (b : Fin k) :
    1 ≤ blockSize n k b := by
  unfold blockSize
  have hq : 1 ≤ n / k := Nat.div_pos hkn (by omega)
  split_ifs <;> omega

/-- Every block has size at most `⌈n / k⌉ = (n + k - 1) / k`. -/
theorem blockSize_le_ceil {n k : ℕ} (hk : 1 ≤ k) (b : Fin k) :
    blockSize n k b ≤ (n + k - 1) / k := by
  unfold blockSize
  have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have hmod : n % k < k := Nat.mod_lt n (by omega)
  split_ifs with h
  · have hge : k * (n / k + 1) ≤ n + k - 1 := by
      have : k * (n / k + 1) = k * (n / k) + k := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hge)
  · have hge : k * (n / k) ≤ n + k - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hge)

/-- When `k ∣ n`, `(n + k - 1) / k = n / k`. -/
theorem ceil_div_eq_div_of_dvd {n k : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ n) :
    (n + k - 1) / k = n / k := by
  obtain ⟨q, rfl⟩ := hdvd
  have hk0 : 0 < k := by omega
  have h1 : (k * q + (k - 1)) / k = q + (k - 1) / k := by
    rw [Nat.mul_add_div hk0]
  have h2 : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
  have h3 : (k * q) / k = q := Nat.mul_div_cancel_left q hk0
  have heq : k * q + k - 1 = k * q + (k - 1) := by omega
  rw [heq, h1, h2, add_zero, h3]

/-- `blockStart n k` is monotone in `b`. -/
theorem blockStart_mono (n k : ℕ) : Monotone (blockStart n k) := by
  intro a b hab
  unfold blockStart
  have h1 : a * (n / k) ≤ b * (n / k) := Nat.mul_le_mul_right _ hab
  have h2 : min a (n % k) ≤ min b (n % k) := min_le_min_right _ hab
  omega

/-- `blockStart n k` is strictly monotone on `{0, ..., k}` when `1 ≤ k ≤ n`. -/
theorem blockStart_lt_of_lt {n k a b : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hab : a < b) :
    blockStart n k a < blockStart n k b := by
  unfold blockStart
  have hq : 1 ≤ n / k := Nat.div_pos hkn (by omega)
  have h1 : a * (n / k) + (n / k) ≤ b * (n / k) := by
    have : (a + 1) * (n / k) ≤ b * (n / k) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h2 : min a (n % k) ≤ min b (n % k) := min_le_min_right _ (le_of_lt hab)
  omega

/-- `blockStart n k b ≤ n` whenever `1 ≤ k` and `b ≤ k`. -/
theorem blockStart_le_n {n k b : ℕ} (hk : 1 ≤ k) (hbk : b ≤ k) : blockStart n k b ≤ n := by
  calc blockStart n k b ≤ blockStart n k k := blockStart_mono n k hbk
    _ = n := blockStart_self hk

/-- `blockStart n k b < n` whenever `1 ≤ k ≤ n` and `b < k`. -/
theorem blockStart_lt_n {n k b : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hbk : b < k) :
    blockStart n k b < n := by
  calc blockStart n k b < blockStart n k k := blockStart_lt_of_lt hk hkn hbk
    _ = n := blockStart_self hk

/-- Block index `b : Fin k` containing server `j : Fin n`. -/
def serverBlock (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin n) : Fin k :=
  let q := n / k
  let ℓ := n % k
  if hj : j.1 < ℓ * (q + 1) then
    ⟨j.1 / (q + 1), by
      have hℓ : ℓ < k := Nat.mod_lt n (by omega)
      have hlt : j.1 / (q + 1) < ℓ :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr (by simpa [mul_comm] using hj)
      omega⟩
  else
    ⟨ℓ + (j.1 - ℓ * (q + 1)) / q, by
      have hq : 1 ≤ q := Nat.div_pos hkn (by omega)
      have hℓ : ℓ < k := Nat.mod_lt n (by omega)
      have hdiv : n = k * q + ℓ := (Nat.div_add_mod n k).symm
      have hrem : j.1 - ℓ * (q + 1) < (k - ℓ) * q := by
        have h1 : ℓ * (q + 1) + (k - ℓ) * q = k * q + ℓ := by
          have hsub : ℓ * q + (k - ℓ) * q = k * q := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hℓ)]
          linarith
        omega
      have hlt : (j.1 - ℓ * (q + 1)) / q < k - ℓ :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem
      omega⟩

/-- Characterization of `serverBlock`: server `j` belongs to block `b` iff its index lies in
`[blockStart n k b, blockStart n k (b + 1))`. -/
theorem serverBlock_eq_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin n) (b : Fin k) :
    serverBlock n k hk hkn j = b ↔
      blockStart n k b.1 ≤ j.1 ∧ j.1 < blockStart n k (b.1 + 1) := by
  have hq : 1 ≤ n / k := Nat.div_pos hkn (by omega)
  have hq_pos : 0 < n / k := by omega
  have hself : blockStart n k (serverBlock n k hk hkn j).1 ≤ j.1 ∧
      j.1 < blockStart n k ((serverBlock n k hk hkn j).1 + 1) := by
    unfold serverBlock blockStart
    dsimp only
    by_cases hj : j.1 < n % k * (n / k + 1)
    · rw [dite_eq_left hj]
      dsimp only
      set a := j.1 / (n / k + 1)
      have ha_lt : a < n % k :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by simpa [mul_comm] using hj)
      rw [min_eq_left (le_of_lt ha_lt), min_eq_left (by omega)]
      have hmod : (n / k + 1) * a + j.1 % (n / k + 1) = j.1 := Nat.div_add_mod j.1 (n / k + 1)
      have hrem : j.1 % (n / k + 1) < n / k + 1 := Nat.mod_lt j.1 (Nat.succ_pos _)
      have h1 : a * (n / k) + a = (n / k + 1) * a := by ring
      have h2 : (a + 1) * (n / k) + (a + 1) = (n / k + 1) * a + (n / k + 1) := by ring
      constructor <;> omega
    · rw [dite_eq_right hj]
      dsimp only
      set d := (j.1 - n % k * (n / k + 1)) / (n / k)
      have hle1 : n % k ≤ n % k + d := Nat.le_add_right _ _
      have hle2 : n % k ≤ n % k + d + 1 := le_trans hle1 (Nat.le_succ _)
      rw [min_eq_right hle1, min_eq_right hle2]
      have hmod : (n / k) * d + (j.1 - n % k * (n / k + 1)) % (n / k) =
          j.1 - n % k * (n / k + 1) := Nat.div_add_mod _ _
      have hrem : (j.1 - n % k * (n / k + 1)) % (n / k) < n / k := Nat.mod_lt _ hq_pos
      have hge : n % k * (n / k + 1) ≤ j.1 := le_of_not_gt hj
      have hsub : n % k * (n / k + 1) + (j.1 - n % k * (n / k + 1)) = j.1 :=
        Nat.add_sub_cancel' hge
      have h1 : (n % k + d) * (n / k) + n % k = n % k * (n / k + 1) + (n / k) * d := by ring
      have h2 : (n % k + d + 1) * (n / k) + n % k =
          n % k * (n / k + 1) + (n / k) * d + (n / k) := by ring
      constructor <;> omega
  constructor
  · intro h
    subst h
    exact hself
  · rintro ⟨hlo, hhi⟩
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := blockStart_mono n k (show (serverBlock n k hk hkn j).1 + 1 ≤ b.1 by omega)
      omega
    · have := blockStart_mono n k (show b.1 + 1 ≤ (serverBlock n k hk hkn j).1 by omega)
      omega

/-- Server block index is below `b` iff the server index is below `blockStart n k b`. -/
theorem serverBlock_lt_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin n) (b : ℕ)
    (_hb : b ≤ k) :
    (serverBlock n k hk hkn j).1 < b ↔ j.1 < blockStart n k b := by
  have hrange := (serverBlock_eq_iff hk hkn j (serverBlock n k hk hkn j)).mp rfl
  constructor
  · intro hlt
    have hmono := blockStart_mono n k (show (serverBlock n k hk hkn j).1 + 1 ≤ b by omega)
    omega
  · intro hlt
    by_contra hge
    push Not at hge
    have hmono := blockStart_mono n k hge
    omega

/-- `serverBlock` is monotone in the server index `j`. -/
theorem serverBlock_monotone {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Monotone (serverBlock n k hk hkn) := by
  intro j₁ j₂ hj
  by_contra hlt
  push Not at hlt
  have h1 := (serverBlock_eq_iff hk hkn j₁ (serverBlock n k hk hkn j₁)).mp rfl
  have h2 := (serverBlock_eq_iff hk hkn j₂ (serverBlock n k hk hkn j₂)).mp rfl
  have hmono := blockStart_mono n k (show (serverBlock n k hk hkn j₂).1 + 1 ≤
      (serverBlock n k hk hkn j₁).1 by exact hlt)
  have hjv : j₁.1 ≤ j₂.1 := hj
  omega

/-- Number of servers in block `b` equals `blockSize n k b`. -/
theorem card_serverBlock_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (b : Fin k) :
    (Finset.univ.filter fun j : Fin n ↦ serverBlock n k hk hkn j = b).card = blockSize n k b := by
  have hst : blockStart n k (b.1 + 1) ≤ n := blockStart_le_n hk (by omega)
  have hset : (Finset.univ.filter fun j : Fin n ↦ serverBlock n k hk hkn j = b) =
      (Finset.Ico (blockStart n k b.1) (blockStart n k (b.1 + 1))).attach.image
        fun x ↦ ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, serverBlock_eq_iff,
      Finset.mem_image, Finset.mem_attach]
    constructor
    · intro h
      exact ⟨⟨j.1, Finset.mem_Ico.mpr h⟩, Fin.ext rfl⟩
    · rintro ⟨⟨v, hv⟩, hj⟩
      have hv' : v = j.1 := congrArg Fin.val hj
      subst hv'
      exact Finset.mem_Ico.mp hv
  rw [hset, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico, blockStart_succ]
  omega

/-! ### Block midpoints and disjoint line partition (`main.tex:191-193`) -/

/-- Midpoint `p_b = (max S_b + min S_{b+1}) / 2` between consecutive server blocks
(`main.tex:191`). -/
noncomputable def boundaryMid {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (b : Fin (k - 1)) : ℝ :=
  have hpos : 0 < blockStart n k (b.1 + 1) := by
    have := blockStart_lt_of_lt (a := 0) (b := b.1 + 1) hk hkn (by omega)
    simpa using this
  have hlt : blockStart n k (b.1 + 1) < n := blockStart_lt_n hk hkn (by omega)
  (s ⟨blockStart n k (b.1 + 1) - 1, by omega⟩ + s ⟨blockStart n k (b.1 + 1), hlt⟩) / 2

/-- Every server in block `≤ b` sits at or to the left of `boundaryMid s k b`. -/
theorem server_le_boundaryMid {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (b : Fin (k - 1)) {j : Fin n}
    (hj : (serverBlock n k hk hkn j).1 ≤ b.1) :
    s j ≤ boundaryMid s k hk hkn b := by
  have hpos : 0 < blockStart n k (b.1 + 1) := by
    have := blockStart_lt_of_lt (a := 0) (b := b.1 + 1) hk hkn (by omega)
    simpa using this
  have hlt : blockStart n k (b.1 + 1) < n := blockStart_lt_n hk hkn (by omega)
  have hj_lt : j.1 < blockStart n k (b.1 + 1) :=
    (serverBlock_lt_iff hk hkn j (b.1 + 1) (by omega)).mp (by omega)
  have h1 : s j ≤ s ⟨blockStart n k (b.1 + 1) - 1, by omega⟩ :=
    hs (Fin.mk_le_mk.mpr (by omega))
  have h2 : s ⟨blockStart n k (b.1 + 1) - 1, by omega⟩ ≤ s ⟨blockStart n k (b.1 + 1), hlt⟩ :=
    hs (Fin.mk_le_mk.mpr (by omega))
  unfold boundaryMid
  linarith

/-- Every server in block `> b` sits at or to the right of `boundaryMid s k b`. -/
theorem boundaryMid_le_server {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (b : Fin (k - 1)) {j : Fin n}
    (hj : b.1 < (serverBlock n k hk hkn j).1) :
    boundaryMid s k hk hkn b ≤ s j := by
  have hpos : 0 < blockStart n k (b.1 + 1) := by
    have := blockStart_lt_of_lt (a := 0) (b := b.1 + 1) hk hkn (by omega)
    simpa using this
  have hlt : blockStart n k (b.1 + 1) < n := blockStart_lt_n hk hkn (by omega)
  have hj_ge : blockStart n k (b.1 + 1) ≤ j.1 := by
    by_contra hlt'
    push Not at hlt'
    have := (serverBlock_lt_iff hk hkn j (b.1 + 1) (by omega)).mpr hlt'
    omega
  have h1 : s ⟨blockStart n k (b.1 + 1) - 1, by omega⟩ ≤ s ⟨blockStart n k (b.1 + 1), hlt⟩ :=
    hs (Fin.mk_le_mk.mpr (by omega))
  have h2 : s ⟨blockStart n k (b.1 + 1), hlt⟩ ≤ s j :=
    hs (Fin.mk_le_mk.mpr hj_ge)
  unfold boundaryMid
  linarith

/-- The boundary midpoints `boundaryMid s k` are monotone for monotone `s`. -/
theorem boundaryMid_monotone {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Monotone (boundaryMid s k hk hkn) := by
  intro a b hab
  unfold boundaryMid
  have ha_lt : blockStart n k (a.1 + 1) < n := blockStart_lt_n hk hkn (by omega)
  have hb_lt : blockStart n k (b.1 + 1) < n := blockStart_lt_n hk hkn (by omega)
  have hmono := blockStart_mono n k (show a.1 + 1 ≤ b.1 + 1 by exact Nat.add_le_add_right hab 1)
  have h1 : s ⟨blockStart n k (a.1 + 1) - 1, by omega⟩ ≤
      s ⟨blockStart n k (b.1 + 1) - 1, by omega⟩ :=
    hs (Fin.mk_le_mk.mpr (by omega))
  have h2 : s ⟨blockStart n k (a.1 + 1), ha_lt⟩ ≤ s ⟨blockStart n k (b.1 + 1), hb_lt⟩ :=
    hs (Fin.mk_le_mk.mpr hmono)
  linarith

/-- Block index `b : Fin k` containing a real request position `x` (`main.tex:192-193`):
`B_0 = (-∞, p_0]`, `B_b = (p_{b-1}, p_b]`, `B_{k-1} = (p_{k-2}, ∞)`. -/
noncomputable def requestBlock {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : ℝ) : Fin k := by
  classical
  exact ⟨(Finset.univ.filter fun c : Fin (k - 1) ↦ boundaryMid s k hk hkn c < x).card, by
    have hle := Finset.card_le_univ
      (Finset.univ.filter fun c : Fin (k - 1) ↦ boundaryMid s k hk hkn c < x)
    rw [Fintype.card_fin] at hle
    omega⟩

/-- `requestBlock s k` is monotone in `x`. -/
theorem requestBlock_monotone {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Monotone (requestBlock s k hk hkn) := by
  classical
  intro x y hxy
  unfold requestBlock
  apply Fin.mk_le_mk.mpr
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact lt_of_lt_of_le hc hxy

/-- Cardinality of `{d : Fin m | d.1 < t}` equals `t` whenever `t ≤ m`. -/
theorem card_filter_fin_lt {m t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter fun d : Fin m ↦ d.1 < t).card = t := by
  have heq : (Finset.univ.filter fun d : Fin m ↦ d.1 < t) =
      (Finset.range t).attach.image
        fun v ↦ ⟨v.1, by have := Finset.mem_range.mp v.2; omega⟩ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    constructor
    · intro hd; exact ⟨⟨d.1, Finset.mem_range.mpr hd⟩, Fin.ext rfl⟩
    · rintro ⟨⟨v, hv⟩, hd⟩
      have : v = d.1 := congrArg Fin.val hd
      subst this
      exact Finset.mem_range.mp hv
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

/-- Cardinality of `{d : Fin m | d.1 ≤ t}` equals `t + 1` whenever `t < m`. -/
theorem card_filter_fin_le {m t : ℕ} (ht : t < m) :
    (Finset.univ.filter fun d : Fin m ↦ d.1 ≤ t).card = t + 1 := by
  have : (Finset.univ.filter fun d : Fin m ↦ d.1 ≤ t) =
      Finset.univ.filter fun d : Fin m ↦ d.1 < t + 1 := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [this, card_filter_fin_lt (by omega)]

/-- Characterization of `(requestBlock s k x).1 > c`: for monotone `s`, `c < (requestBlock x).1`
iff `boundaryMid s k c < x`. -/
theorem boundaryMid_lt_iff_lt_requestBlock {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (c : Fin (k - 1)) (x : ℝ) :
    boundaryMid s k hk hkn c < x ↔ c.1 < (requestBlock s k hk hkn x).1 := by
  classical
  set S : Finset (Fin (k - 1)) :=
    Finset.univ.filter fun d : Fin (k - 1) ↦ boundaryMid s k hk hkn d < x
  have hdown : ∀ d₁ d₂ : Fin (k - 1), d₁ ≤ d₂ → d₂ ∈ S → d₁ ∈ S := by
    intro d₁ d₂ hd h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
    exact lt_of_le_of_lt (boundaryMid_monotone hs hk hkn hd) h2
  change boundaryMid s k hk hkn c < x ↔ c.1 < S.card
  constructor
  · intro hlt
    have hcS : c ∈ S := by simp [S, hlt]
    have hsub : (Finset.univ.filter fun d : Fin (k - 1) ↦ d.1 ≤ c.1) ⊆ S := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact hdown d c (Fin.mk_le_mk.mpr hd) hcS
    have hcard := card_filter_fin_le c.2
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun d : Fin (k - 1) ↦ d.1 < c.1 := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      have hcS : c ∈ S := hdown c d (Fin.mk_le_mk.mpr hge) hd
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hcS
      exact hnot hcS
    have hcard := card_filter_fin_lt (le_of_lt c.2)
    have hle := Finset.card_le_card hsub
    omega

/-- Strict separation of request blocks: `requestBlock x < requestBlock y → x < y`. -/
theorem lt_of_requestBlock_lt {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {x y : ℝ}
    (h : requestBlock s k hk hkn x < requestBlock s k hk hkn y) :
    x < y := by
  let c : Fin (k - 1) := ⟨(requestBlock s k hk hkn x).1, by
    have := (requestBlock s k hk hkn y).2
    have hlt : (requestBlock s k hk hkn x).1 < (requestBlock s k hk hkn y).1 := h
    omega⟩
  have h1 : ¬ (boundaryMid s k hk hkn c < x) := by
    rw [boundaryMid_lt_iff_lt_requestBlock hs hk hkn c x]
    exact lt_irrefl _
  have h2 : boundaryMid s k hk hkn c < y :=
    (boundaryMid_lt_iff_lt_requestBlock hs hk hkn c y).mpr h
  linarith

/-- If server `j` lies in a strictly earlier block than request `x`, then `s j < x` strictly. -/
theorem server_lt_of_serverBlock_lt_requestBlock {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {j : Fin n} {x : ℝ}
    (h : serverBlock n k hk hkn j < requestBlock s k hk hkn x) :
    s j < x := by
  let b : Fin (k - 1) := ⟨(serverBlock n k hk hkn j).1, by
    have := (requestBlock s k hk hkn x).2
    have hlt : (serverBlock n k hk hkn j).1 < (requestBlock s k hk hkn x).1 := h
    omega⟩
  have h1 : s j ≤ boundaryMid s k hk hkn b := server_le_boundaryMid hs hk hkn b le_rfl
  have h2 : boundaryMid s k hk hkn b < x :=
    (boundaryMid_lt_iff_lt_requestBlock hs hk hkn b x).mpr h
  linarith

/-- If request `x` lies in a strictly earlier block than server `j`, then
`x ≤ boundaryMid ≤ s j`. -/
theorem request_le_boundaryMid_le_server {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {j : Fin n} {x : ℝ}
    (h : requestBlock s k hk hkn x < serverBlock n k hk hkn j) :
    let b : Fin (k - 1) := ⟨(requestBlock s k hk hkn x).1, by
      have := (serverBlock n k hk hkn j).2
      have _hlt : (requestBlock s k hk hkn x).1 < (serverBlock n k hk hkn j).1 := h
      omega⟩
    x ≤ boundaryMid s k hk hkn b ∧ boundaryMid s k hk hkn b ≤ s j := by
  intro b
  have h1 : ¬ (boundaryMid s k hk hkn b < x) := by
    rw [boundaryMid_lt_iff_lt_requestBlock hs hk hkn b x]
    exact lt_irrefl _
  have h2 : boundaryMid s k hk hkn b ≤ s j := boundaryMid_le_server hs hk hkn b h
  exact ⟨le_of_not_gt h1, h2⟩

/-- Any request `x ≤ 0` falls in block `0` when `1 ≤ s 0`. -/
theorem requestBlock_eq_zero_of_le_zero {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hs0 : 1 ≤ s ⟨0, by omega⟩) {x : ℝ} (hx : x ≤ 0) :
    (requestBlock s k hk hkn x).1 = 0 := by
  by_contra hne
  have hpos : 0 < (requestBlock s k hk hkn x).1 := Nat.pos_of_ne_zero hne
  let c : Fin (k - 1) := ⟨0, by have := (requestBlock s k hk hkn x).2; omega⟩
  have hmid : boundaryMid s k hk hkn c < x :=
    (boundaryMid_lt_iff_lt_requestBlock hs hk hkn c x).mpr hpos
  have hs_le : s ⟨0, by omega⟩ ≤ boundaryMid s k hk hkn c := by
    refine server_le_boundaryMid hs hk hkn c ?_
    have : (serverBlock n k hk hkn ⟨0, by omega⟩).1 = 0 := by
      have := (serverBlock_eq_iff hk hkn ⟨0, by omega⟩ ⟨0, by omega⟩).mpr
        ⟨by simp, by
          have := blockStart_lt_of_lt (a := 0) (b := 1) hk hkn (by omega)
          simpa using this⟩
      exact congrArg Fin.val this
    omega
  linarith

/-- Any request `x ≥ N` falls in block `k - 1` when `s (last) ≤ N - 1`. -/
theorem requestBlock_eq_last_of_ge_N {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k N : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hsN : s ⟨n - 1, by omega⟩ ≤ (N : ℝ) - 1) {x : ℝ}
    (hx : (N : ℝ) ≤ x) :
    (requestBlock s k hk hkn x).1 = k - 1 := by
  have hle : (requestBlock s k hk hkn x).1 ≤ k - 1 := by
    have := (requestBlock s k hk hkn x).2; omega
  by_contra hne
  have hlt : (requestBlock s k hk hkn x).1 < k - 1 := by omega
  let c : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hnot : ¬ (boundaryMid s k hk hkn c < x) := by
    rw [boundaryMid_lt_iff_lt_requestBlock hs hk hkn c x]
    dsimp [c]
    omega
  have hmid_le : boundaryMid s k hk hkn c ≤ s ⟨n - 1, by omega⟩ := by
    refine boundaryMid_le_server hs hk hkn c ?_
    have hlast : (serverBlock n k hk hkn ⟨n - 1, by omega⟩).1 = k - 1 := by
      have := (serverBlock_eq_iff hk hkn ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩).mpr
        ⟨by
          dsimp only
          have := blockStart_lt_n hk hkn (show k - 1 < k by omega)
          omega, by
          dsimp only
          have heq : k - 1 + 1 = k := by omega
          rw [heq, blockStart_self hk]
          omega⟩
      exact congrArg Fin.val this
    dsimp [c]
    omega
  linarith

/-! ### Clamping integer and real requests to `{0, ..., N}` -/

/-- Clamp an integer request to `{0, ..., N}`. -/
def clampNat (N : ℕ) (z : ℤ) : ℕ :=
  if z ≤ 0 then 0 else if (N : ℤ) ≤ z then N else z.toNat

/-- Clamp a real request to `{0, ..., N}` using floor on `(0, N)`; agrees with `clampNat` on
integers. -/
noncomputable def clampRealNat (N : ℕ) (x : ℝ) : ℕ :=
  if x ≤ 0 then 0 else if (N : ℝ) ≤ x then N else ⌊x⌋₊

/-- `clampNat N z ≤ N`. -/
theorem clampNat_le (N : ℕ) (z : ℤ) : clampNat N z ≤ N := by
  unfold clampNat
  split_ifs <;> omega

/-- `clampNat N` is monotone. -/
theorem clampNat_monotone (N : ℕ) : Monotone (clampNat N) := by
  intro a b hab
  unfold clampNat
  split_ifs <;> omega

/-- `clampRealNat N (z : ℝ) = clampNat N z` for every integer `z`. -/
theorem clampRealNat_intCast (N : ℕ) (z : ℤ) : clampRealNat N (z : ℝ) = clampNat N z := by
  unfold clampRealNat clampNat
  by_cases h0 : z ≤ 0
  · have h0' : (z : ℝ) ≤ 0 := by exact_mod_cast h0
    rw [ite_eq_left h0', ite_eq_left h0]
  · have h0' : ¬ ((z : ℝ) ≤ 0) := by exact_mod_cast h0
    rw [ite_eq_right h0', ite_eq_right h0]
    by_cases hN : (N : ℤ) ≤ z
    · have hN' : (N : ℝ) ≤ (z : ℝ) := by exact_mod_cast hN
      rw [ite_eq_left hN', ite_eq_left hN]
    · have hN' : ¬ ((N : ℝ) ≤ (z : ℝ)) := by exact_mod_cast hN
      rw [ite_eq_right hN', ite_eq_right hN]
      have hz_eq : (z : ℝ) = ((z.toNat : ℕ) : ℝ) := by
        have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this.symm
      rw [hz_eq, Nat.floor_natCast]

/-- On interior values `0 < clampNat N z < N`, `(clampNat N z : ℝ) = (z : ℝ)`. -/
theorem clampNat_cast_eq {N : ℕ} {z : ℤ} (hpos : 0 < clampNat N z) (hlt : clampNat N z < N) :
    ((clampNat N z : ℕ) : ℝ) = (z : ℝ) := by
  unfold clampNat at hpos hlt ⊢
  by_cases h0 : z ≤ 0
  · rw [ite_eq_left h0] at hpos; omega
  · rw [ite_eq_right h0] at hpos hlt ⊢
    by_cases hN : (N : ℤ) ≤ z
    · rw [ite_eq_left hN] at hlt; omega
    · rw [ite_eq_right hN]
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this

/-- `clampNat N z = 0 ↔ z ≤ 0` when `1 ≤ N`. -/
theorem clampNat_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (z : ℤ) : clampNat N z = 0 ↔ z ≤ 0 := by
  unfold clampNat
  split_ifs <;> omega

/-- `clampNat N z = N ↔ (N : ℤ) ≤ z` when `1 ≤ N`. -/
theorem clampNat_eq_N_iff {N : ℕ} (hN : 1 ≤ N) (z : ℤ) : clampNat N z = N ↔ (N : ℤ) ≤ z := by
  unfold clampNat
  split_ifs <;> omega

/-- Strict inequality of clamped values implies strict inequality of the original integers. -/
theorem lt_of_clampNat_lt {N : ℕ} {a b : ℤ} (h : clampNat N a < clampNat N b) : a < b := by
  by_contra hge
  push Not at hge
  have := clampNat_monotone N hge
  omega

/-- Equal clamped values imply equal request blocks when servers lie in `[1, N - 1]`. -/
theorem requestBlock_eq_of_clampNat_eq {n k N : ℕ} {s : Fin n → ℝ} (hs : Monotone s)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hN : 2 ≤ N)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ (N : ℝ) - 1)
    {a b : ℤ} (h : clampNat N a = clampNat N b) :
    requestBlock s k hk hkn (a : ℝ) = requestBlock s k hk hkn (b : ℝ) := by
  by_cases h0 : clampNat N a = 0
  · have ha : (a : ℝ) ≤ 0 := by exact_mod_cast (clampNat_eq_zero_iff (by omega) a).mp h0
    have hb : (b : ℝ) ≤ 0 := by exact_mod_cast (clampNat_eq_zero_iff (by omega) b).mp (h ▸ h0)
    exact Fin.ext ((requestBlock_eq_zero_of_le_zero hs hk hkn hs0 ha).trans
      (requestBlock_eq_zero_of_le_zero hs hk hkn hs0 hb).symm)
  · by_cases htop : clampNat N a = N
    · have ha : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast (clampNat_eq_N_iff (by omega) a).mp htop
      have hb : (N : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast (clampNat_eq_N_iff (by omega) b).mp (h ▸ htop)
      exact Fin.ext ((requestBlock_eq_last_of_ge_N hs hk hkn hsN ha).trans
        (requestBlock_eq_last_of_ge_N hs hk hkn hsN hb).symm)
    · have ha_lt : clampNat N a < N := lt_of_le_of_ne (clampNat_le N a) htop
      have ha_pos : 0 < clampNat N a := Nat.pos_of_ne_zero h0
      have hb_lt : clampNat N b < N := h ▸ ha_lt
      have hb_pos : 0 < clampNat N b := h ▸ ha_pos
      have hab : (a : ℝ) = (b : ℝ) := by
        rw [← clampNat_cast_eq ha_pos ha_lt, h, clampNat_cast_eq hb_pos hb_lt]
      rw [hab]

/-! ### Fixed-width binary advice encoding via `Cslib.Algorithms.Lean.Huffman` -/

/-- Bit width `⌊log₂ M⌋ + 1` sufficient to represent every integer in `{0, ..., M}` without
collision (repairing `⌊log₂ M⌋` in `main.tex:196-209`). -/
def bitWidth (M : ℕ) : ℕ :=
  Nat.log 2 M + 1

/-- Formula for `bitWidth`. -/
theorem bitWidth_eq (M : ℕ) : bitWidth M = Nat.log 2 M + 1 := by rfl

/-- Every `x ≤ M` is strictly less than `2 ^ bitWidth M`. -/
theorem lt_two_pow_bitWidth {M x : ℕ} (hx : x ≤ M) : x < 2 ^ bitWidth M :=
  lt_of_le_of_lt hx (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M)

/-- Encode a list of natural numbers using fixed bit widths via
`Cslib.Algorithms.Lean.Huffman.bitsOfNat`. -/
def encodeNatList : List ℕ → List ℕ → List Bool
  | [], _ => []
  | _, [] => []
  | w :: ws, x :: xs => Cslib.Algorithms.Lean.Huffman.bitsOfNat w x ++ encodeNatList ws xs

/-- Decode a list of natural numbers of fixed bit widths via
`Cslib.Algorithms.Lean.Huffman.natOfBits`. -/
def decodeNatList : List ℕ → List Bool → List ℕ
  | [], _ => []
  | w :: ws, bs => Cslib.Algorithms.Lean.Huffman.natOfBits (bs.take w) ::
      decodeNatList ws (bs.drop w)

/-- Length of `encodeNatList ws xs` equals `ws.sum` when `ws.length = xs.length`. -/
theorem encodeNatList_length : ∀ {ws xs : List ℕ}, ws.length = xs.length →
    (encodeNatList ws xs).length = ws.sum
  | [], [], _ => rfl
  | w :: ws, x :: xs, h => by
    simp only [encodeNatList, List.length_append,
      Cslib.Algorithms.Lean.Huffman.length_bitsOfNat, List.sum_cons]
    have h' : ws.length = xs.length := by simpa using h
    rw [encodeNatList_length h']

/-- Round-trip decoding of `encodeNatList` when each entry fits in its width. -/
theorem decodeNatList_encode : ∀ {ws xs : List ℕ}, ws.length = xs.length →
    (∀ (i : ℕ) (h1 : i < ws.length) (h2 : i < xs.length), xs[i] < 2 ^ ws[i]) →
    decodeNatList ws (encodeNatList ws xs) = xs
  | [], [], _, _ => rfl
  | w :: ws, x :: xs, hlen, hlt => by
    have hlen' : ws.length = xs.length := by simpa using hlen
    have hx : x < 2 ^ w := hlt 0 (by simp) (by simp)
    have hxs : ∀ (i : ℕ) (h1 : i < ws.length) (h2 : i < xs.length), xs[i] < 2 ^ ws[i] :=
      fun i h1 h2 ↦ hlt (i + 1) (by simpa using h1) (by simpa using h2)
    simp only [encodeNatList, decodeNatList]
    have hbw : (Cslib.Algorithms.Lean.Huffman.bitsOfNat w x).length = w :=
      Cslib.Algorithms.Lean.Huffman.length_bitsOfNat w x
    rw [List.take_left' hbw, List.drop_left' hbw,
      Cslib.Algorithms.Lean.Huffman.natOfBits_bitsOfNat hx, decodeNatList_encode hlen' hxs]

/-- Pre-processing advice payload read by Algorithm `DIVIDE_k` (`main.tex:196-214`), extended with
per-boundary overlap and boundary-zero fields for exact `LRBudget` guidance. -/
@[ext]
structure DivideAdvice (k : ℕ) where
  /-- Leftmost clamped right-crossing request value in block `b` (`0 ≤ b < k - 1`). -/
  qR : Fin (k - 1) → ℕ
  /-- Rightmost clamped left-crossing request value in block `b + 1` (`0 ≤ b < k - 1`). -/
  qL : Fin (k - 1) → ℕ
  /-- Number of requests in block `b` with clamped value `qR b` matched inside `S_b`. -/
  dR : Fin (k - 1) → ℕ
  /-- Number of requests in block `b` matched to `S_{> b}`. -/
  mR : Fin (k - 1) → ℕ
  /-- Number of requests in block `b + 1` with clamped value `qL b` matched inside `S_{b+1}`. -/
  dL : Fin (k - 1) → ℕ
  /-- Number of requests in block `b + 1` matched to `S_{< b+1}`. -/
  mL : Fin (k - 1) → ℕ
  /-- Left-direction budget at the overlap value `qL b = qR (b + 1)` in block `b + 1`. -/
  eOverlap : Fin (k - 1) → ℕ
  /-- Flag indicating `lrRightCount = 0` on `(s_M, r_M)` at `boundaryMid s k b`. -/
  bRightZero : Fin (k - 1) → Bool

/-- Validity bounds ensuring every field of `DivideAdvice k` fits in its fixed-width encoding. -/
def DivideAdvice.Bounded {k : ℕ} (n N : ℕ) (adv : DivideAdvice k) : Prop :=
  ∀ b : Fin (k - 1),
    adv.qR b ≤ N ∧ adv.qL b ≤ N ∧ adv.dR b ≤ n ∧ adv.mR b ≤ n ∧
    adv.dL b ≤ n ∧ adv.mL b ≤ n ∧ adv.eOverlap b ≤ n

/-- Characterization of `DivideAdvice.Bounded`. -/
theorem DivideAdvice.bounded_iff {k : ℕ} {n N : ℕ} {adv : DivideAdvice k} :
    adv.Bounded n N ↔ ∀ b : Fin (k - 1),
      adv.qR b ≤ N ∧ adv.qL b ≤ N ∧ adv.dR b ≤ n ∧ adv.mR b ≤ n ∧
      adv.dL b ≤ n ∧ adv.mL b ≤ n ∧ adv.eOverlap b ≤ n :=
  Iff.rfl

/-- Exact number of advice bits read by `DIVIDE_k` on `n` servers, `k` blocks, span `N`. -/
def divideAdviceBits (n k N : ℕ) : ℕ :=
  (k - 1) * (2 * bitWidth N + 5 * bitWidth n + 1)

/-- Formula for `divideAdviceBits`. -/
theorem divideAdviceBits_eq (n k N : ℕ) :
    divideAdviceBits n k N = (k - 1) * (2 * bitWidth N + 5 * bitWidth n + 1) := by rfl

/-- Per-boundary field bit-width layout. -/
private def boundaryWidths (n N : ℕ) : List ℕ :=
  [bitWidth N, bitWidth N, bitWidth n, bitWidth n, bitWidth n, bitWidth n, bitWidth n, 1]

/-- Encode the 8 advice fields for one boundary `b : Fin (k - 1)`. -/
private def encodeBoundary (n N : ℕ) {k : ℕ} (adv : DivideAdvice k) (b : Fin (k - 1)) :
    List Bool :=
  encodeNatList (boundaryWidths n N)
    [adv.qR b, adv.qL b, adv.dR b, adv.mR b, adv.dL b, adv.mL b, adv.eOverlap b,
      if adv.bRightZero b then 1 else 0]

/-- Bit width of one boundary record. -/
def boundaryRecordBits (n N : ℕ) : ℕ :=
  2 * bitWidth N + 5 * bitWidth n + 1

private theorem encodeBoundary_length (n N : ℕ) {k : ℕ} (adv : DivideAdvice k)
    (b : Fin (k - 1)) :
    (encodeBoundary n N adv b).length = boundaryRecordBits n N := by
  unfold encodeBoundary boundaryWidths boundaryRecordBits
  rw [encodeNatList_length (by simp)]
  simp only [List.sum_cons, List.sum_nil]
  ring

/-- Encode `adv : DivideAdvice k` into a fixed-length bit vector of length
`divideAdviceBits n k N`. -/
def encodeDivideAdvice (n k N : ℕ) (adv : DivideAdvice k) : List Bool :=
  (List.ofFn fun b : Fin (k - 1) ↦ encodeBoundary n N adv b).flatten

/-- Length of `encodeDivideAdvice` equals `divideAdviceBits n k N`. -/
theorem encodeDivideAdvice_length (n k N : ℕ) (adv : DivideAdvice k) :
    (encodeDivideAdvice n k N adv).length = divideAdviceBits n k N := by
  unfold encodeDivideAdvice divideAdviceBits
  rw [List.length_flatten]
  have hmap : (List.ofFn fun b : Fin (k - 1) ↦ encodeBoundary n N adv b).map List.length =
      List.replicate (k - 1) (boundaryRecordBits n N) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp [encodeBoundary_length]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  rfl

/-- Decode a single boundary record from a bit slice. -/
private def decodeBoundary (n N : ℕ) (bs : List Bool) : List ℕ :=
  decodeNatList (boundaryWidths n N) bs

/-- Decode a fixed-length bit vector into `DivideAdvice k`. -/
def decodeDivideAdvice (n k N : ℕ) (bs : List Bool) : DivideAdvice k :=
  let recLen := boundaryRecordBits n N
  let slice (b : Fin (k - 1)) : List ℕ :=
    decodeBoundary n N ((bs.drop (b.1 * recLen)).take recLen)
  { qR := fun b ↦ (slice b).getD 0 0
    qL := fun b ↦ (slice b).getD 1 0
    dR := fun b ↦ (slice b).getD 2 0
    mR := fun b ↦ (slice b).getD 3 0
    dL := fun b ↦ (slice b).getD 4 0
    mL := fun b ↦ (slice b).getD 5 0
    eOverlap := fun b ↦ (slice b).getD 6 0
    bRightZero := fun b ↦ (slice b).getD 7 0 != 0 }

/-- Extracting the `b`-th equal-length chunk from a flattened list of chunks. -/
private theorem take_drop_flatten_ofFn {α : Type*} {m L : ℕ} (f : Fin m → List α)
    (hlen : ∀ i : Fin m, (f i).length = L) (b : Fin m) :
    ((List.ofFn f).flatten.drop (b.1 * L)).take L = f b := by
  have hflat_len : (List.ofFn f).flatten.length = m * L := by
    rw [List.length_flatten]
    have hm : (List.ofFn f).map List.length = List.replicate m L :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [hlen]
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hpref : ∀ t : ℕ, (ht : t ≤ m) →
      ((List.ofFn f).take t).flatten.length = t * L := by
    intro t ht
    rw [List.length_flatten]
    have hm : ((List.ofFn f).take t).map List.length = List.replicate t L := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
      simp [hlen]
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hsplit : List.ofFn f =
      (List.ofFn f).take b.1 ++ [f b] ++ (List.ofFn f).drop (b.1 + 1) := by
    have h2 : (List.ofFn f).drop b.1 = f b :: (List.ofFn f).drop (b.1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    calc List.ofFn f = (List.ofFn f).take b.1 ++ (List.ofFn f).drop b.1 :=
          (List.take_append_drop b.1 (List.ofFn f)).symm
      _ = (List.ofFn f).take b.1 ++ (f b :: (List.ofFn f).drop (b.1 + 1)) := by rw [h2]
      _ = (List.ofFn f).take b.1 ++ [f b] ++ (List.ofFn f).drop (b.1 + 1) := by
          simp [List.append_assoc]
  have hfl : (List.ofFn f).flatten =
      ((List.ofFn f).take b.1).flatten ++ f b ++ ((List.ofFn f).drop (b.1 + 1)).flatten := by
    conv_lhs => rw [hsplit]
    simp [List.flatten_append, List.append_assoc]
  rw [hfl, List.append_assoc, List.drop_left' (hpref b.1 (le_of_lt b.2)),
    List.take_left' (hlen b)]

/-- Exact round-trip decoding of any bounded `DivideAdvice k`. -/
theorem decodeDivideAdvice_encode {n k N : ℕ} {adv : DivideAdvice k}
    (hb : adv.Bounded n N) :
    decodeDivideAdvice n k N (encodeDivideAdvice n k N adv) = adv := by
  have hchunk : ∀ b : Fin (k - 1),
      decodeBoundary n N (((encodeDivideAdvice n k N adv).drop
        (b.1 * boundaryRecordBits n N)).take (boundaryRecordBits n N)) =
      [adv.qR b, adv.qL b, adv.dR b, adv.mR b, adv.dL b, adv.mL b, adv.eOverlap b,
        if adv.bRightZero b then 1 else 0] := by
    intro b
    unfold encodeDivideAdvice decodeBoundary
    rw [take_drop_flatten_ofFn (fun i ↦ encodeBoundary n N adv i)
      (encodeBoundary_length n N adv) b]
    unfold encodeBoundary
    refine decodeNatList_encode (by simp [boundaryWidths]) fun i h1 h2 ↦ ?_
    obtain ⟨hqR, hqL, hdR, hmR, hdL, hmL, heO⟩ := hb b
    simp only [boundaryWidths, List.length_cons, List.length_nil] at h1
    match i with
    | 0 => exact lt_two_pow_bitWidth hqR
    | 1 => exact lt_two_pow_bitWidth hqL
    | 2 => exact lt_two_pow_bitWidth hdR
    | 3 => exact lt_two_pow_bitWidth hmR
    | 4 => exact lt_two_pow_bitWidth hdL
    | 5 => exact lt_two_pow_bitWidth hmL
    | 6 => exact lt_two_pow_bitWidth heO
    | 7 =>
      dsimp only [boundaryWidths]
      split_ifs <;> norm_num
    | _ + 8 => omega
  ext b
  · simp [decodeDivideAdvice, hchunk b]
  · simp [decodeDivideAdvice, hchunk b]
  · simp [decodeDivideAdvice, hchunk b]
  · simp [decodeDivideAdvice, hchunk b]
  · simp [decodeDivideAdvice, hchunk b]
  · simp [decodeDivideAdvice, hchunk b]
  · simp [decodeDivideAdvice, hchunk b]
  · simp only [decodeDivideAdvice, hchunk b, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    cases adv.bRightZero b <;> rfl

/-! ### First and Second Marking Procedures (`main.tex:204-214`) -/

/-- Upper frontier `hiPos n k mR t` after processing blocks `0, ..., t - 1` in the First Marking
Procedure (`main.tex:204-207`). -/
def hiPos (n k : ℕ) (mR : Fin (k - 1) → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if ht : t < k - 1 then
      max (blockStart n k (t + 1)) (hiPos n k mR t) + mR ⟨t, ht⟩
    else
      hiPos n k mR t

/-- Lower frontier `loPosAux n k mL d` after processing the rightmost `d` blocks
`k - 1, ..., k - d` in the Second Marking Procedure (`main.tex:209-212`). -/
def loPosAux (n k : ℕ) (mL : Fin (k - 1) → ℕ) : ℕ → ℕ
  | 0 => n
  | d + 1 =>
    if hd : d < k - 1 then
      min (blockStart n k (k - 1 - d)) (loPosAux n k mL d) - mL ⟨k - 2 - d, by omega⟩
    else
      loPosAux n k mL d

/-- Lower frontier at boundary `b` (`1 ≤ b ≤ k`), obtained from `loPosAux` via `d = k - b`. -/
def loPos (n k : ℕ) (mL : Fin (k - 1) → ℕ) (b : ℕ) : ℕ :=
  loPosAux n k mL (k - b)

/-- Servers marked in the First Marking Procedure (`M_R`, `main.tex:204-207`). -/
def markedRight (n k : ℕ) (mR : Fin (k - 1) → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦
    ∃ t : Fin (k - 1),
      max (blockStart n k (t.1 + 1)) (hiPos n k mR t.1) ≤ j.1 ∧
      j.1 < hiPos n k mR (t.1 + 1)

/-- Servers marked in the Second Marking Procedure (`M_L`, `main.tex:209-212`). -/
def markedLeft (n k : ℕ) (mL : Fin (k - 1) → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦
    ∃ t : Fin (k - 1),
      loPos n k mL (t.1 + 1) ≤ j.1 ∧
      j.1 < min (blockStart n k (t.1 + 1)) (loPos n k mL (t.1 + 2))

/-- Total set of marked servers `M = M_R ∪ M_L` (`main.tex:214`). -/
def markedServers (n k : ℕ) (adv : DivideAdvice k) : Finset (Fin n) := by
  classical
  exact markedRight n k adv.mR ∪ markedLeft n k adv.mL

/-- `markedServers` depends only on `adv.mR` and `adv.mL`. -/
theorem markedServers_congr {n k : ℕ} {adv₁ adv₂ : DivideAdvice k}
    (hmR : adv₁.mR = adv₂.mR) (hmL : adv₁.mL = adv₂.mL) :
    markedServers n k adv₁ = markedServers n k adv₂ := by
  unfold markedServers
  rw [hmR, hmL]

/-- Set of unmarked servers `U ∩ S_b` inside block `b : Fin k` (`main.tex:214`). -/
def unmarkedServers (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (adv : DivideAdvice k) (b : Fin k) :
    Finset (Fin n) := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦ serverBlock n k hk hkn j = b) \
    markedServers n k adv

/-- Every server in `unmarkedServers` belongs to block `b` and is not marked. -/
theorem mem_unmarkedServers_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (adv : DivideAdvice k)
    (b : Fin k) (j : Fin n) :
    j ∈ unmarkedServers n k hk hkn adv b ↔
      serverBlock n k hk hkn j = b ∧ j ∉ markedServers n k adv := by
  classical
  simp [unmarkedServers]

/-- `unmarkedServers` for distinct blocks are pairwise disjoint, and disjoint from `markedServers`.
-/
theorem disjoint_unmarkedServers_marked {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (adv : DivideAdvice k) (b : Fin k) :
    Disjoint (unmarkedServers n k hk hkn adv b) (markedServers n k adv) := by
  classical
  rw [Finset.disjoint_left]
  intro j hj
  exact ((mem_unmarkedServers_iff hk hkn adv b j).mp hj).2

/-- `unmarkedServers` of distinct blocks are disjoint. -/
theorem disjoint_unmarkedServers_of_ne {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (adv : DivideAdvice k) {b₁ b₂ : Fin k} (hne : b₁ ≠ b₂) :
    Disjoint (unmarkedServers n k hk hkn adv b₁) (unmarkedServers n k hk hkn adv b₂) := by
  classical
  rw [Finset.disjoint_left]
  intro j h1 h2
  have hb1 := ((mem_unmarkedServers_iff hk hkn adv b₁ j).mp h1).1
  have hb2 := ((mem_unmarkedServers_iff hk hkn adv b₂ j).mp h2).1
  exact hne (hb1.symm.trans hb2)

/-- `|unmarkedServers| ≤ blockSize n k b`. -/
theorem card_unmarkedServers_le_blockSize {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (adv : DivideAdvice k) (b : Fin k) :
    (unmarkedServers n k hk hkn adv b).card ≤ blockSize n k b := by
  classical
  calc (unmarkedServers n k hk hkn adv b).card
      ≤ (Finset.univ.filter fun j : Fin n ↦ serverBlock n k hk hkn j = b).card :=
        Finset.card_le_card Finset.sdiff_subset
    _ = blockSize n k b := card_serverBlock_eq hk hkn b

/-! ### Interval collapse for the monotone optimal matching (`main.tex:240-249`) -/

/-- Number of requests falling in blocks `< b`. -/
noncomputable def prefReqCount {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) (b : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ (requestBlock s k hk hkn (r i)).1 < b).card

/-- `prefReqCount ... 0 = 0`. -/
@[simp]
theorem prefReqCount_zero {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) :
    prefReqCount s k hk hkn r 0 = 0 := by
  classical
  simp [prefReqCount]

/-- `prefReqCount ... k = n`. -/
theorem prefReqCount_self {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) :
    prefReqCount s k hk hkn r k = n := by
  classical
  unfold prefReqCount
  have : (Finset.univ.filter fun i : Fin n ↦ (requestBlock s k hk hkn (r i)).1 < k) =
      Finset.univ := by
    ext i
    simp
  rw [this, Finset.card_univ, Fintype.card_fin]

/-- `prefReqCount` is monotone in `b`. -/
theorem prefReqCount_mono {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) :
    Monotone (prefReqCount s k hk hkn r) := by
  classical
  intro a b hab
  unfold prefReqCount
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Under `π₀ = monotoneMatching r`, requests in blocks `< b` are mapped onto the initial server
segment `[0, prefReqCount ... b)`. -/
theorem monotoneMatching_lt_prefReqCount_iff {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (b : ℕ) (i : Fin n) :
    (requestBlock s k hk hkn (r i)).1 < b ↔
      (monotoneMatching r i).1 < prefReqCount s k hk hkn r b := by
  classical
  set A : Finset (Fin n) :=
    Finset.univ.filter fun a : Fin n ↦ (requestBlock s k hk hkn (r a)).1 < b
  have hsep : ∀ a₁ a₂ : Fin n, a₁ ∈ A → a₂ ∉ A →
      monotoneMatching r a₁ < monotoneMatching r a₂ := by
    intro a₁ a₂ h1 h2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1 h2
    have hblk : requestBlock s k hk hkn (r a₁) < requestBlock s k hk hkn (r a₂) :=
      Fin.mk_lt_mk.mpr (lt_of_lt_of_le h1 h2)
    exact monotoneMatching_lt_of_lt (lt_of_requestBlock_lt hs hk hkn hblk)
  -- The image of A under monotoneMatching r is downward closed of size A.card = prefReqCount
  have himg : A.image (monotoneMatching r) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < A.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      by_contra hge
      push Not at hge
      -- Every k < monotoneMatching r a must be in A.image (monotoneMatching r)
      have hsub : (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ (monotoneMatching r a).1) ⊆
          A.image (monotoneMatching r) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        let a' := (monotoneMatching r)⁻¹ x
        have ha' : a' ∈ A := by
          by_contra hnot
          have hlt := hsep a a' ha hnot
          have hxe : monotoneMatching r a' = x := by simp [a']
          rw [hxe] at hlt
          have hlt' : (monotoneMatching r a).1 < x.1 := hlt
          omega
        exact Finset.mem_image.mpr ⟨a', ha', by simp [a']⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (monotoneMatching r).injective] at hcard_le
      have hcard_init := card_filter_fin_le (monotoneMatching r a).2
      omega
    · rw [Finset.card_image_of_injective _ (monotoneMatching r).injective]
      have hleA : A.card ≤ n := by
        calc A.card ≤ Finset.univ.card := Finset.card_le_univ A
          _ = n := Fintype.card_fin n
      have hcard_lt := card_filter_fin_lt hleA
      omega
  have hmem : monotoneMatching r i ∈ A.image (monotoneMatching r) ↔ i ∈ A :=
    ⟨fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩
      rwa [(monotoneMatching r).injective heq] at ha,
     fun h ↦ Finset.mem_image_of_mem _ h⟩
  rw [himg] at hmem
  unfold prefReqCount
  simpa [A] using hmem.symm

/-- Requests in block `b` are mapped by `monotoneMatching r` onto the contiguous interval
`[prefReqCount b, prefReqCount (b + 1))`. -/
theorem monotoneMatching_block_iff {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (b : Fin k) (i : Fin n) :
    requestBlock s k hk hkn (r i) = b ↔
      prefReqCount s k hk hkn r b.1 ≤ (monotoneMatching r i).1 ∧
      (monotoneMatching r i).1 < prefReqCount s k hk hkn r (b.1 + 1) := by
  have h1 := monotoneMatching_lt_prefReqCount_iff hs hk hkn r b.1 i
  have h2 := monotoneMatching_lt_prefReqCount_iff hs hk hkn r (b.1 + 1) i
  constructor
  · intro h
    rw [h] at h1 h2
    exact ⟨by by_contra hlt; push Not at hlt; have := h1.mpr hlt; omega, h2.mp (by omega)⟩
  · rintro ⟨hlo, hhi⟩
    have hlt := h2.mpr hhi
    have hge : b.1 ≤ (requestBlock s k hk hkn (r i)).1 := by
      by_contra hlt'
      push Not at hlt'
      have := h1.mp hlt'
      omega
    exact Fin.ext (by omega)

/-- Set of requests in block `b` matched strictly to the right (`S_{> b}`) in
`monotoneMatching r`. -/
noncomputable def outRightBlock {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) (b : Fin (k - 1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    (requestBlock s k hk hkn (r i)).1 = b.1 ∧
    b.1 < (serverBlock n k hk hkn (monotoneMatching r i)).1

/-- Set of requests in block `b + 1` matched strictly to the left (`S_{< b + 1}`) in
`monotoneMatching r`. -/
noncomputable def outLeftBlock {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) (b : Fin (k - 1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    (requestBlock s k hk hkn (r i)).1 = b.1 + 1 ∧
    (serverBlock n k hk hkn (monotoneMatching r i)).1 < b.1 + 1

/-- Set of all requests matched to a strictly right block in `monotoneMatching r`. -/
noncomputable def outRightAll {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    requestBlock s k hk hkn (r i) < serverBlock n k hk hkn (monotoneMatching r i)

/-- Set of all requests matched to a strictly left block in `monotoneMatching r`. -/
noncomputable def outLeftAll {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    serverBlock n k hk hkn (monotoneMatching r i) < requestBlock s k hk hkn (r i)

/-- Set of all requests matched outside their own block in `monotoneMatching r`. -/
noncomputable def outAll {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    serverBlock n k hk hkn (monotoneMatching r i) ≠ requestBlock s k hk hkn (r i)

/-- Set of requests in block `b` matched inside their own block `S_b` in `monotoneMatching r`. -/
noncomputable def insideBlock {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → ℝ) (b : Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    requestBlock s k hk hkn (r i) = b ∧
    serverBlock n k hk hkn (monotoneMatching r i) = b

/-- Membership in `outRightBlock`. -/
theorem mem_outRightBlock {n : ℕ} {s : Fin n → ℝ} {k : ℕ} {hk : 1 ≤ k} {hkn : k ≤ n}
    {r : Fin n → ℝ} {b : Fin (k - 1)} {i : Fin n} :
    i ∈ outRightBlock s k hk hkn r b ↔
      (requestBlock s k hk hkn (r i)).1 = b.1 ∧
      b.1 < (serverBlock n k hk hkn (monotoneMatching r i)).1 := by
  classical
  simp [outRightBlock]

/-- Membership in `outLeftBlock`. -/
theorem mem_outLeftBlock {n : ℕ} {s : Fin n → ℝ} {k : ℕ} {hk : 1 ≤ k} {hkn : k ≤ n}
    {r : Fin n → ℝ} {b : Fin (k - 1)} {i : Fin n} :
    i ∈ outLeftBlock s k hk hkn r b ↔
      (requestBlock s k hk hkn (r i)).1 = b.1 + 1 ∧
      (serverBlock n k hk hkn (monotoneMatching r i)).1 < b.1 + 1 := by
  classical
  simp [outLeftBlock]

/-- Membership in `outAll`. -/
theorem mem_outAll {n : ℕ} {s : Fin n → ℝ} {k : ℕ} {hk : 1 ≤ k} {hkn : k ≤ n}
    {r : Fin n → ℝ} {i : Fin n} :
    i ∈ outAll s k hk hkn r ↔
      serverBlock n k hk hkn (monotoneMatching r i) ≠ requestBlock s k hk hkn (r i) := by
  classical
  simp [outAll]

/-- Membership in `insideBlock`. -/
theorem mem_insideBlock {n : ℕ} {s : Fin n → ℝ} {k : ℕ} {hk : 1 ≤ k} {hkn : k ≤ n}
    {r : Fin n → ℝ} {b : Fin k} {i : Fin n} :
    i ∈ insideBlock s k hk hkn r b ↔
      requestBlock s k hk hkn (r i) = b ∧
      serverBlock n k hk hkn (monotoneMatching r i) = b := by
  classical
  simp [insideBlock]

/-- Exact closed form for `|outRightBlock s k r b|`. -/
theorem card_outRightBlock {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (b : Fin (k - 1)) :
    (outRightBlock s k hk hkn r b).card =
      prefReqCount s k hk hkn r (b.1 + 1) -
        max (prefReqCount s k hk hkn r b.1) (blockStart n k (b.1 + 1)) := by
  classical
  let lo := max (prefReqCount s k hk hkn r b.1) (blockStart n k (b.1 + 1))
  let hi := prefReqCount s k hk hkn r (b.1 + 1)
  have hhi_le : hi ≤ n := by
    calc hi ≤ prefReqCount s k hk hkn r k := prefReqCount_mono s hk hkn r (by omega)
      _ = n := prefReqCount_self s hk hkn r
  have himg : (outRightBlock s k hk hkn r b).image (monotoneMatching r) =
      (Finset.Ico lo hi).attach.image
        fun v ↦ ⟨v.1, by have := (Finset.mem_Ico.mp v.2).2; omega⟩ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_attach, outRightBlock, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hr, hs_gt⟩, rfl⟩
      have hblk : requestBlock s k hk hkn (r i) = ⟨b.1, by omega⟩ := Fin.ext hr
      have hrange := (monotoneMatching_block_iff hs hk hkn r ⟨b.1, by omega⟩ i).mp hblk
      have hge_st : blockStart n k (b.1 + 1) ≤ (monotoneMatching r i).1 := by
        by_contra hlt
        push Not at hlt
        have := (serverBlock_lt_iff hk hkn (monotoneMatching r i) (b.1 + 1) (by omega)).mpr hlt
        omega
      exact ⟨⟨(monotoneMatching r i).1, Finset.mem_Ico.mpr ⟨max_le hrange.1 hge_st, hrange.2⟩⟩,
        Fin.ext rfl⟩
    · rintro ⟨⟨v, hv⟩, hj⟩
      have hv_eq : v = j.1 := congrArg Fin.val hj
      subst hv_eq
      rcases Finset.mem_Ico.mp hv with ⟨hv_lo, hv_hi⟩
      refine ⟨(monotoneMatching r)⁻¹ j, ⟨?_, ?_⟩, by simp⟩
      · have hrange : prefReqCount s k hk hkn r b.1 ≤
            (monotoneMatching r ((monotoneMatching r)⁻¹ j)).1 ∧
            (monotoneMatching r ((monotoneMatching r)⁻¹ j)).1 <
            prefReqCount s k hk hkn r (b.1 + 1) := by
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          exact ⟨le_trans (le_max_left _ _) hv_lo, hv_hi⟩
        exact congrArg Fin.val
          ((monotoneMatching_block_iff hs hk hkn r ⟨b.1, by omega⟩ _).mpr hrange)
      · simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        by_contra hle
        push Not at hle
        have hlt := (serverBlock_lt_iff hk hkn j (b.1 + 1) (by omega)).mp (by omega)
        have : blockStart n k (b.1 + 1) ≤ j.1 := le_trans (le_max_right _ _) hv_lo
        omega
  have hc := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (monotoneMatching r).injective,
    Finset.card_image_of_injective _ (fun u v h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico] at hc
  exact hc

/-- Exact closed form for `|outLeftBlock s k r b|`. -/
theorem card_outLeftBlock {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (b : Fin (k - 1)) :
    (outLeftBlock s k hk hkn r b).card =
      min (prefReqCount s k hk hkn r (b.1 + 2)) (blockStart n k (b.1 + 1)) -
        prefReqCount s k hk hkn r (b.1 + 1) := by
  classical
  let lo := prefReqCount s k hk hkn r (b.1 + 1)
  let hi := min (prefReqCount s k hk hkn r (b.1 + 2)) (blockStart n k (b.1 + 1))
  have hhi_le : hi ≤ n :=
    le_trans (min_le_right _ _) (blockStart_le_n hk (by omega))
  have himg : (outLeftBlock s k hk hkn r b).image (monotoneMatching r) =
      (Finset.Ico lo hi).attach.image
        fun v ↦ ⟨v.1, by have := (Finset.mem_Ico.mp v.2).2; omega⟩ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_attach, outLeftBlock, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hr, hs_lt⟩, rfl⟩
      have hblk : requestBlock s k hk hkn (r i) = ⟨b.1 + 1, by omega⟩ := Fin.ext hr
      have hrange := (monotoneMatching_block_iff hs hk hkn r ⟨b.1 + 1, by omega⟩ i).mp hblk
      have hlt_st : (monotoneMatching r i).1 < blockStart n k (b.1 + 1) :=
        (serverBlock_lt_iff hk hkn (monotoneMatching r i) (b.1 + 1) (by omega)).mp hs_lt
      exact ⟨⟨(monotoneMatching r i).1,
        Finset.mem_Ico.mpr ⟨hrange.1, lt_min hrange.2 hlt_st⟩⟩, Fin.ext rfl⟩
    · rintro ⟨⟨v, hv⟩, hj⟩
      have hv_eq : v = j.1 := congrArg Fin.val hj
      subst hv_eq
      rcases Finset.mem_Ico.mp hv with ⟨hv_lo, hv_hi⟩
      refine ⟨(monotoneMatching r)⁻¹ j, ⟨?_, ?_⟩, by simp⟩
      · have hrange : prefReqCount s k hk hkn r (b.1 + 1) ≤
            (monotoneMatching r ((monotoneMatching r)⁻¹ j)).1 ∧
            (monotoneMatching r ((monotoneMatching r)⁻¹ j)).1 <
            prefReqCount s k hk hkn r (b.1 + 2) := by
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          exact ⟨hv_lo, lt_of_lt_of_le hv_hi (min_le_left _ _)⟩
        exact congrArg Fin.val
          ((monotoneMatching_block_iff hs hk hkn r ⟨b.1 + 1, by omega⟩ _).mpr hrange)
      · simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact (serverBlock_lt_iff hk hkn j (b.1 + 1) (by omega)).mpr
          (lt_of_lt_of_le hv_hi (min_le_right _ _))
  have hc := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (monotoneMatching r).injective,
    Finset.card_image_of_injective _ (fun u v h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico] at hc
  exact hc

/-- Interval collapse for the First Marking Procedure: `hiPos t = max (blockStart t) (prefReq t)`
for every `t ≤ k - 1`. -/
theorem hiPos_eq_max {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ)
    {mR : Fin (k - 1) → ℕ} (hmR : ∀ b : Fin (k - 1), mR b = (outRightBlock s k hk hkn r b).card) :
    ∀ t ≤ k - 1, hiPos n k mR t = max (blockStart n k t) (prefReqCount s k hk hkn r t) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [hiPos]
  | succ t ih =>
    intro ht
    unfold hiPos
    rw [dite_eq_left (show t < k - 1 by omega), ih (by omega),
      hmR ⟨t, by omega⟩, card_outRightBlock hs hk hkn r ⟨t, by omega⟩]
    dsimp only
    have hbs : blockStart n k t ≤ blockStart n k (t + 1) := blockStart_mono n k (by omega)
    have hpr : prefReqCount s k hk hkn r t ≤ prefReqCount s k hk hkn r (t + 1) :=
      prefReqCount_mono s hk hkn r (by omega)
    omega

/-- Interval collapse for the Second Marking Procedure:
`loPos b = min (blockStart b) (prefReq b)` for every `1 ≤ b ≤ k`. -/
theorem loPos_eq_min {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ)
    {mL : Fin (k - 1) → ℕ} (hmL : ∀ b : Fin (k - 1), mL b = (outLeftBlock s k hk hkn r b).card) :
    ∀ d ≤ k - 1, loPosAux n k mL d =
      min (blockStart n k (k - d)) (prefReqCount s k hk hkn r (k - d)) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [loPosAux, blockStart_self hk, prefReqCount_self s hk hkn r]
  | succ d ih =>
    intro hd
    unfold loPosAux
    rw [dite_eq_left (show d < k - 1 by omega), ih (by omega),
      hmL ⟨k - 2 - d, by omega⟩, card_outLeftBlock hs hk hkn r ⟨k - 2 - d, by omega⟩]
    dsimp only
    have heq1 : k - 2 - d + 1 = k - 1 - d := by omega
    have heq2 : k - 2 - d + 2 = k - d := by omega
    have heq3 : k - (d + 1) = k - 1 - d := by omega
    rw [heq1, heq2, heq3]
    have hbs : blockStart n k (k - 1 - d) ≤ blockStart n k (k - d) :=
      blockStart_mono n k (by omega)
    have hpr : prefReqCount s k hk hkn r (k - 1 - d) ≤ prefReqCount s k hk hkn r (k - d) :=
      prefReqCount_mono s hk hkn r (by omega)
    omega

/-- `loPos` closed form for `1 ≤ b ≤ k`. -/
theorem loPos_eq_min' {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ)
    {mL : Fin (k - 1) → ℕ} (hmL : ∀ b : Fin (k - 1), mL b = (outLeftBlock s k hk hkn r b).card)
    {b : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ k) :
    loPos n k mL b = min (blockStart n k b) (prefReqCount s k hk hkn r b) := by
  unfold loPos
  have h := loPos_eq_min hs hk hkn r hmL (k - b) (by omega)
  have heq : k - (k - b) = b := by omega
  simpa only [heq] using h

/-- `markedRight` equals the exact image of `outRightAll` under `monotoneMatching r`. -/
theorem markedRight_eq_image_outRight {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ)
    {mR : Fin (k - 1) → ℕ} (hmR : ∀ b : Fin (k - 1), mR b = (outRightBlock s k hk hkn r b).card) :
    markedRight n k mR = (outRightAll s k hk hkn r).image (monotoneMatching r) := by
  classical
  ext j
  simp only [markedRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    outRightAll]
  constructor
  · rintro ⟨t, hlo, hhi⟩
    rw [hiPos_eq_max hs hk hkn r hmR t.1 (by omega)] at hlo
    rw [hiPos_eq_max hs hk hkn r hmR (t.1 + 1) (by omega)] at hhi
    have hbs : blockStart n k t.1 ≤ blockStart n k (t.1 + 1) := blockStart_mono n k (by omega)
    have hge_st : blockStart n k (t.1 + 1) ≤ j.1 := le_trans (le_max_left _ _) hlo
    have hge_pr : prefReqCount s k hk hkn r t.1 ≤ j.1 :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlo)
    have hlt_pr : j.1 < prefReqCount s k hk hkn r (t.1 + 1) := by omega
    refine ⟨(monotoneMatching r)⁻¹ j, ?_, by simp⟩
    have hblk : requestBlock s k hk hkn (r ((monotoneMatching r)⁻¹ j)) = ⟨t.1, by omega⟩ :=
      (monotoneMatching_block_iff hs hk hkn r ⟨t.1, by omega⟩ _).mpr (by
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact ⟨hge_pr, hlt_pr⟩)
    rw [hblk]
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    change t.1 < (serverBlock n k hk hkn j).1
    by_contra hle
    push Not at hle
    have := (serverBlock_lt_iff hk hkn j (t.1 + 1) (by omega)).mp (by omega)
    omega
  · rintro ⟨i, hlt, rfl⟩
    let t : Fin (k - 1) := ⟨(requestBlock s k hk hkn (r i)).1, by
      have h1 : (requestBlock s k hk hkn (r i)).1 <
          (serverBlock n k hk hkn (monotoneMatching r i)).1 := hlt
      have h2 := (serverBlock n k hk hkn (monotoneMatching r i)).2
      omega⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hiPos_eq_max hs hk hkn r hmR t.1 (by omega)]
      have hrange := (monotoneMatching_block_iff hs hk hkn r ⟨t.1, by omega⟩ i).mp (Fin.ext rfl)
      dsimp only at hrange
      have hge_st : blockStart n k (t.1 + 1) ≤ (monotoneMatching r i).1 := by
        by_contra hlt'
        push Not at hlt'
        have := (serverBlock_lt_iff hk hkn (monotoneMatching r i) (t.1 + 1) (by omega)).mpr hlt'
        have hlt1 : (requestBlock s k hk hkn (r i)).1 <
            (serverBlock n k hk hkn (monotoneMatching r i)).1 := hlt
        dsimp [t] at this
        omega
      have hbs : blockStart n k t.1 ≤ blockStart n k (t.1 + 1) := blockStart_mono n k (by omega)
      omega
    · rw [hiPos_eq_max hs hk hkn r hmR (t.1 + 1) (by omega)]
      have hrange := (monotoneMatching_block_iff hs hk hkn r ⟨t.1, by omega⟩ i).mp (Fin.ext rfl)
      dsimp only at hrange
      exact lt_of_lt_of_le hrange.2 (le_max_right _ _)

/-- `markedLeft` equals the exact image of `outLeftAll` under `monotoneMatching r`. -/
theorem markedLeft_eq_image_outLeft {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ)
    {mL : Fin (k - 1) → ℕ} (hmL : ∀ b : Fin (k - 1), mL b = (outLeftBlock s k hk hkn r b).card) :
    markedLeft n k mL = (outLeftAll s k hk hkn r).image (monotoneMatching r) := by
  classical
  ext j
  simp only [markedLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    outLeftAll]
  constructor
  · rintro ⟨t, hlo, hhi⟩
    rw [loPos_eq_min' hs hk hkn r hmL (by omega) (by omega)] at hlo
    rw [loPos_eq_min' hs hk hkn r hmL (by omega) (by omega)] at hhi
    have hbs : blockStart n k (t.1 + 1) ≤ blockStart n k (t.1 + 2) := blockStart_mono n k (by omega)
    have hlt_st : j.1 < blockStart n k (t.1 + 1) := lt_of_lt_of_le hhi (min_le_left _ _)
    have hlt_pr : j.1 < prefReqCount s k hk hkn r (t.1 + 2) :=
      lt_of_lt_of_le hhi (le_trans (min_le_right _ _) (min_le_right _ _))
    have hge_pr : prefReqCount s k hk hkn r (t.1 + 1) ≤ j.1 := by omega
    refine ⟨(monotoneMatching r)⁻¹ j, ?_, by simp⟩
    have hblk : requestBlock s k hk hkn (r ((monotoneMatching r)⁻¹ j)) = ⟨t.1 + 1, by omega⟩ :=
      (monotoneMatching_block_iff hs hk hkn r ⟨t.1 + 1, by omega⟩ _).mpr (by
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact ⟨hge_pr, hlt_pr⟩)
    rw [hblk]
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact Fin.mk_lt_mk.mpr ((serverBlock_lt_iff hk hkn j (t.1 + 1) (by omega)).mpr hlt_st)
  · rintro ⟨i, hlt, rfl⟩
    let t : Fin (k - 1) := ⟨(requestBlock s k hk hkn (r i)).1 - 1, by
      have h1 : (serverBlock n k hk hkn (monotoneMatching r i)).1 <
          (requestBlock s k hk hkn (r i)).1 := hlt
      have h2 := (requestBlock s k hk hkn (r i)).2
      omega⟩
    have ht_eq : t.1 + 1 = (requestBlock s k hk hkn (r i)).1 := by
      have h1 : (serverBlock n k hk hkn (monotoneMatching r i)).1 <
          (requestBlock s k hk hkn (r i)).1 := hlt
      dsimp [t]; omega
    refine ⟨t, ?_, ?_⟩
    · rw [loPos_eq_min' hs hk hkn r hmL (by omega) (by omega)]
      have hrange := (monotoneMatching_block_iff hs hk hkn r ⟨t.1 + 1, by omega⟩ i).mp
        (Fin.ext ht_eq.symm)
      dsimp only at hrange
      exact le_trans (min_le_right _ _) hrange.1
    · rw [loPos_eq_min' hs hk hkn r hmL (by omega) (by omega)]
      have hrange := (monotoneMatching_block_iff hs hk hkn r ⟨t.1 + 1, by omega⟩ i).mp
        (Fin.ext ht_eq.symm)
      dsimp only at hrange
      have h2eq : t.1 + 1 + 1 = t.1 + 2 := by omega
      rw [h2eq] at hrange
      have hlt_st : (monotoneMatching r i).1 < blockStart n k (t.1 + 1) :=
        (serverBlock_lt_iff hk hkn (monotoneMatching r i) (t.1 + 1) (by omega)).mp
          (by rw [ht_eq]; exact hlt)
      have hbs : blockStart n k (t.1 + 1) ≤ blockStart n k (t.1 + 2) :=
        blockStart_mono n k (by omega)
      omega

/-- Disjointness of `M_R` and `M_L` (`main.tex:240`). -/
theorem disjoint_markedRight_markedLeft {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ)
    {mR mL : Fin (k - 1) → ℕ}
    (hmR : ∀ b : Fin (k - 1), mR b = (outRightBlock s k hk hkn r b).card)
    (hmL : ∀ b : Fin (k - 1), mL b = (outLeftBlock s k hk hkn r b).card) :
    Disjoint (markedRight n k mR) (markedLeft n k mL) := by
  classical
  rw [markedRight_eq_image_outRight hs hk hkn r hmR,
    markedLeft_eq_image_outLeft hs hk hkn r hmL, Finset.disjoint_left]
  intro j h1 h2
  rcases Finset.mem_image.mp h1 with ⟨i1, hi1, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨i2, hi2, heq⟩
  have h12 : i2 = i1 := (monotoneMatching r).injective heq
  subst h12
  simp only [outRightAll, outLeftAll, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
  exact lt_asymm hi1 hi2

/-- `markedServers` equals the exact image of `outAll` under `monotoneMatching r`. -/
theorem markedServers_eq_image_outAll {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) {adv : DivideAdvice k}
    (hmR : ∀ b : Fin (k - 1), adv.mR b = (outRightBlock s k hk hkn r b).card)
    (hmL : ∀ b : Fin (k - 1), adv.mL b = (outLeftBlock s k hk hkn r b).card) :
    markedServers n k adv = (outAll s k hk hkn r).image (monotoneMatching r) := by
  classical
  unfold markedServers
  rw [markedRight_eq_image_outRight hs hk hkn r hmR,
    markedLeft_eq_image_outLeft hs hk hkn r hmL, ← Finset.image_union]
  congr 1
  ext i
  simp only [Finset.mem_union, outRightAll, outLeftAll, outAll, Finset.mem_filter, Finset.mem_univ,
    true_and, ne_iff_lt_or_gt, or_comm]

/-- `unmarkedServers b` equals the exact image of `insideBlock b` under `monotoneMatching r`
(`main.tex:244`). -/
theorem unmarkedServers_eq_image_inside {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) {adv : DivideAdvice k}
    (hmR : ∀ b : Fin (k - 1), adv.mR b = (outRightBlock s k hk hkn r b).card)
    (hmL : ∀ b : Fin (k - 1), adv.mL b = (outLeftBlock s k hk hkn r b).card)
    (b : Fin k) :
    unmarkedServers n k hk hkn adv b = (insideBlock s k hk hkn r b).image (monotoneMatching r) := by
  classical
  ext j
  rw [mem_unmarkedServers_iff, markedServers_eq_image_outAll hs hk hkn r hmR hmL]
  simp only [Finset.mem_image, outAll, insideBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb, hnot⟩
    refine ⟨(monotoneMatching r)⁻¹ j, ⟨?_, by simpa using hb⟩, by simp⟩
    by_contra hne
    exact hnot ⟨(monotoneMatching r)⁻¹ j, by simpa [hb] using Ne.symm hne, by simp⟩
  · rintro ⟨i, ⟨hr, hs_eq⟩, rfl⟩
    refine ⟨hs_eq, ?_⟩
    rintro ⟨i', hne, heq⟩
    have := (monotoneMatching r).injective heq
    subst this
    exact hne (hs_eq.trans hr.symm)

end Papers.arxiv_2408_11161
