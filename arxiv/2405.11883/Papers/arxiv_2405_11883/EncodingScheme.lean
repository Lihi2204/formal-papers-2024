module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.SystemModel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Tree-SPARC-IDMA Encoding Scheme and Equivalent Dual-Sparse Channel Model

Formalization of Sec. 3.1–3.2 (`equ-7`–`equ-9`, `pic-1`, `pic-4`) of Tianya Li et al.,
"Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions"
(`arXiv:2405.11883v1`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`, `ll. 168–193`)

* `\label{sec-3-1}`: `TreeCodeParams`,
  `table1TreeParams`, `TreeParityMatrices`, `treeParityVector`, `treeEncodeSlot`, `treeEncode`,
  `bitsToFinEquiv`, `treeEncodeIndices`, `IsValidTreePath`, `treeValidPaths`,
  `isValidTreePath_treeEncode`, `treeEncodeIndices_injective`, `card_treeValidPaths`.
* `l. 173`, `\label{pic-1}`: `oneHotCol`, `selectionMatrix`, `collisionCount`, `HasCollision`,
  `sparcEncodedSignal`, `idmaTotalChannelUses`.
* `\label{equ-8}`, `\label{pic-4}`: `unnormDftLCol`, `equivalentSensingMatrix`,
  `blockSelectionMatrix`, `blockCfoMatrix`, `ddStackedChannel`, `fdUserChannelFromDd`,
  `equ9_fdUserChannel_eq`, `equivChannelMatrix`, `equivChannelMatrix_entry`,
  `equ8_receivedSignal_eq`, `equivChannelMatrix_cd_sparse`, `equivChannelMatrix_dd_sparse`,
  `table1_encoding_joint_witness`.

## Source notes

* `main.tex:173` prints `G_{s,t-1} ∈ {0,1}^{p_t × b_t}` where `equ-7` requires `p.b s` columns.
* `main.tex:538` prints `L_{tot} = 6874` where
  `idmaTotalChannelUses 1024 4 2688 = 6784`.
-/

public section

namespace Papers.arxiv_2405_11883

open scoped BigOperators Matrix

/-! ### Section 1: Tree Encoder -/

/-- Tree-code parameters `(Tp, J, b)` with `2 ≤ Tp`, `0 < J`, `b 0 = J`, and `b t ≤ J`. -/
@[ext]
structure TreeCodeParams where
  /-- Number of preamble tree-code slots `T_p`. -/
  Tp : ℕ
  /-- At least two preamble slots are used for parity-based splicing. -/
  hTp : 2 ≤ Tp
  /-- Sub-block bit length `J` per slot (codebook size `N = 2^J`). -/
  J : ℕ
  /-- Positivity of sub-block bit length `J`. -/
  hJ : 0 < J
  /-- Information bit allocation `b_t` in each preamble slot. -/
  b : Fin Tp → ℕ
  /-- The first slot carries uncoded information bits (`b_0 = J`). -/
  hb0 : b ⟨0, by omega⟩ = J
  /-- Each slot carries at most `J` information bits. -/
  hb_le : ∀ t, b t ≤ J

namespace TreeCodeParams

/-- Number of parity bits `p_t = J - b_t` appended in slot `t`. -/
def parityLen (p : TreeCodeParams) (t : Fin p.Tp) : ℕ := p.J - p.b t
theorem parityLen_def (p : TreeCodeParams) : p.parityLen = fun t ↦ p.J - p.b t := by rfl
@[simp, grind =] theorem parityLen_apply (p : TreeCodeParams) (t : Fin p.Tp) :
    p.parityLen t = p.J - p.b t := by rfl
/-- Sum of information bits and parity bits equals `J` in every slot. -/
theorem b_add_parityLen (p : TreeCodeParams) (t : Fin p.Tp) : p.b t + p.parityLen t = p.J := by
  rw [parityLen_apply]; exact Nat.add_sub_of_le (p.hb_le t)
/-- The initial slot carries zero parity bits. -/
theorem parityLen_zero (p : TreeCodeParams) :
    p.parityLen ⟨0, lt_of_lt_of_le (by decide : 0 < 2) p.hTp⟩ = 0 := by
  rw [parityLen_apply, p.hb0, Nat.sub_self]
/-- Total preamble information bit length `B_p = ∑_t b_t`. -/
def msgLen (p : TreeCodeParams) : ℕ := ∑ t : Fin p.Tp, p.b t
theorem msgLen_def (p : TreeCodeParams) : p.msgLen = ∑ t : Fin p.Tp, p.b t := by rfl
/-- Per-slot SPARC codebook size `N = 2^J`. -/
def codewordSize (p : TreeCodeParams) : ℕ := 2 ^ p.J
theorem codewordSize_def (p : TreeCodeParams) : p.codewordSize = 2 ^ p.J := by rfl

end TreeCodeParams

/-- Table 1 tree-code witness (`Tp = 4`, `J = 7`, `b = [7, 7, 0, 0]`, `B_p = 14`, `N = 128`). -/
def table1TreeParams : TreeCodeParams where
  Tp := 4; hTp := (by decide); J := 7; hJ := (by decide); b := ![7, 7, 0, 0]
  hb0 := (by decide); hb_le t := by fin_cases t <;> decide

theorem table1TreeParams_Tp : table1TreeParams.Tp = 4 := by rfl
theorem table1TreeParams_J : table1TreeParams.J = 7 := by rfl
theorem table1TreeParams_b (t : Fin table1TreeParams.Tp) :
    table1TreeParams.b t = ![7, 7, 0, 0] (t.cast table1TreeParams_Tp) := by rfl
theorem table1TreeParams_msgLen : table1TreeParams.msgLen = 14 := by decide
theorem table1TreeParams_codewordSize : table1TreeParams.codewordSize = 128 := by decide

/-- Binary parity-check generator matrices `G_{s, t-1}` over `ZMod 2` for `s < t`. Note:
`main.tex:173` prints `b_t` columns, whereas `G_{s, t-1} v_{p, s}` in `equ-7` uses `p.b s`. -/
@[ext]
structure TreeParityMatrices (p : TreeCodeParams) where
  /-- Binary generator matrix coupling information sub-block `s` to parity slot `t` (`s < t`). -/
  G : (s t : Fin p.Tp) → s < t → Matrix (Fin (p.parityLen t)) (Fin (p.b s)) (ZMod 2)

/-- Modulo-2 parity vector `r_t = ∑_{s < t} G_{s, t-1} v_{p, s}` (`equ-7`). -/
def treeParityVector {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) :
    Fin (p.parityLen t) → ZMod 2 :=
  ∑ s : Fin p.Tp, if h : s < t then pm.G s t h *ᵥ v s else 0
theorem treeParityVector_def {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) : treeParityVector pm v =
      fun t ↦ ∑ s : Fin p.Tp, if h : s < t then pm.G s t h *ᵥ v s else 0 := by rfl
@[simp, grind =] theorem treeParityVector_apply {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) (i : Fin (p.parityLen t)) :
    treeParityVector pm v t i =
      ∑ s : Fin p.Tp, if h : s < t then (pm.G s t h *ᵥ v s) i else 0 := by
  rw [treeParityVector_def]; dsimp only; rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> rfl

/-- `treeParityVector` at slot `t` depends only on information sub-blocks strictly before `t`. -/
theorem treeParityVector_congr_lt {p : TreeCodeParams} (pm : TreeParityMatrices p)
    {v₁ v₂ : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2} (t : Fin p.Tp)
    (hv : ∀ s : Fin p.Tp, s < t → v₁ s = v₂ s) :
    treeParityVector pm v₁ t = treeParityVector pm v₂ t := by
  ext i; simp only [treeParityVector_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs with h <;> simp [*]

/-- Single-slot tree-coded sub-block `v_{tr, t}` concatenating `v_{p, t}` and `r_t`. -/
def treeEncodeSlot {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) : Fin p.J → ZMod 2 :=
  fun j ↦ Fin.append (v t) (treeParityVector pm v t) (j.cast (p.b_add_parityLen t).symm)
theorem treeEncodeSlot_def {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) : treeEncodeSlot pm v t =
      fun j ↦ Fin.append (v t) (treeParityVector pm v t)
        (j.cast (p.b_add_parityLen t).symm) := by rfl
@[simp, grind =] theorem treeEncodeSlot_apply {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) (j : Fin p.J) :
    treeEncodeSlot pm v t j =
      Fin.append (v t) (treeParityVector pm v t) (j.cast (p.b_add_parityLen t).symm) := by rfl

/-- Left prefix of `treeEncodeSlot` recovers the information sub-block `v t`. -/
theorem treeEncodeSlot_left {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) (i : Fin (p.b t)) :
    treeEncodeSlot pm v t ⟨i, lt_of_lt_of_le i.isLt (p.hb_le t)⟩ = v t i := by
  rw [treeEncodeSlot_apply]; exact Fin.append_left (v t) (treeParityVector pm v t) i

/-- Right suffix of `treeEncodeSlot` recovers `treeParityVector pm v t`. -/
theorem treeEncodeSlot_right {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) (i : Fin (p.parityLen t)) :
    treeEncodeSlot pm v t ⟨p.b t + i, by have := p.b_add_parityLen t; omega⟩ =
      treeParityVector pm v t i := by
  rw [treeEncodeSlot_apply]; exact Fin.append_right (v t) (treeParityVector pm v t) i

/-- Full `Tp`-slot tree encoder `v_p ↦ (v_{tr, 0}, ..., v_{tr, Tp - 1})`. -/
def treeEncode {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) : Fin p.Tp → Fin p.J → ZMod 2 :=
  fun t ↦ treeEncodeSlot pm v t
theorem treeEncode_def {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) :
    treeEncode pm v = fun t ↦ treeEncodeSlot pm v t := by rfl
@[simp, grind =] theorem treeEncode_apply {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) :
    treeEncode pm v t = treeEncodeSlot pm v t := by rfl

private def bitsVal {J : ℕ} (x : Fin J → ZMod 2) : ℕ := ∑ i : Fin J, (x i).val * 2 ^ (i : ℕ)
private lemma bitsVal_succ {J : ℕ} (x : Fin (J + 1) → ZMod 2) :
    bitsVal x = (x 0).val + 2 * bitsVal (Fin.tail x) := by
  rw [bitsVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, bitsVal, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [Fin.tail, pow_succ', mul_left_comm])
private lemma bitsVal_lt : ∀ {J : ℕ} (x : Fin J → ZMod 2), bitsVal x < 2 ^ J
  | 0, _ => by simp [bitsVal]
  | _ + 1, x => by
    rw [bitsVal_succ, pow_succ']; have h0 := ZMod.val_lt (x 0)
    have ht := bitsVal_lt (Fin.tail x); omega
private def natToBits (J : ℕ) (n : Fin (2 ^ J)) : Fin J → ZMod 2 :=
  fun i ↦ (((n : ℕ) / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2)
private lemma natToBits_bitsVal : ∀ {J : ℕ} (x : Fin J → ZMod 2),
    natToBits J ⟨bitsVal x, bitsVal_lt x⟩ = x
  | 0, _ => by ext i; exact i.elim0
  | _ + 1, x => by
    ext i; refine Fin.cases ?_ ?_ i
    · simp only [natToBits, bitsVal_succ, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt (x 0)), ZMod.natCast_zmod_val]
    · intro j; have ih := congrFun (natToBits_bitsVal (Fin.tail x)) j
      simp only [natToBits, bitsVal_succ, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        at ih ⊢
      have := ZMod.val_lt (x 0)
      rwa [show ((x 0).val + 2 * bitsVal (Fin.tail x)) / 2 = bitsVal (Fin.tail x) by omega]
private lemma bitsVal_natToBits : ∀ {J : ℕ} (n : Fin (2 ^ J)), bitsVal (natToBits J n) = (n : ℕ)
  | 0, n => by simp [bitsVal, Fin.eq_zero n]
  | J + 1, n => by
    have hn : (n : ℕ) / 2 < 2 ^ J := Nat.div_lt_of_lt_mul (n.isLt.trans_eq (pow_succ' 2 J))
    have ih := bitsVal_natToBits (⟨(n : ℕ) / 2, hn⟩ : Fin (2 ^ J))
    have htail : Fin.tail (natToBits (J + 1) n) = natToBits J ⟨(n : ℕ) / 2, hn⟩ := by
      ext j; simp [natToBits, Fin.tail, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [bitsVal_succ, show (natToBits (J + 1) n 0).val = (n : ℕ) % 2 by simp [natToBits],
      htail, ih]; dsimp only; omega

/-- Binary-to-decimal equivalence `(Fin J → ZMod 2) ≃ Fin (2 ^ J)` (zero-based index matching
`d_{k,t} = [v_{tr,t}^k]_{10} + 1` in `main.tex:173`). -/
def bitsToFinEquiv (J : ℕ) : (Fin J → ZMod 2) ≃ Fin (2 ^ J) where
  toFun x := ⟨bitsVal x, bitsVal_lt x⟩
  invFun n := natToBits J n
  left_inv x := natToBits_bitsVal x
  right_inv n := Fin.ext (bitsVal_natToBits n)
@[simp, grind =] theorem bitsToFinEquiv_apply (J : ℕ) (x : Fin J → ZMod 2) :
    (bitsToFinEquiv J x : ℕ) = ∑ i : Fin J, (x i).val * 2 ^ (i : ℕ) := by rfl
theorem bitsToFinEquiv_def (J : ℕ) (x : Fin J → ZMod 2) :
    bitsToFinEquiv J x = ⟨∑ i : Fin J, (x i).val * 2 ^ (i : ℕ),
      by rw [← bitsToFinEquiv_apply]; exact (bitsToFinEquiv J x).isLt⟩ := Fin.ext rfl
@[simp, grind =] theorem bitsToFinEquiv_symm_apply (J : ℕ) (n : Fin (2 ^ J)) (i : Fin J) :
    (bitsToFinEquiv J).symm n i = (((n : ℕ) / 2 ^ (i : ℕ) % 2 : ℕ) : ZMod 2) := by rfl
/-- Injectivity of `bitsToFinEquiv J`. -/
theorem bitsToFinEquiv_injective (J : ℕ) : Function.Injective (bitsToFinEquiv J) :=
  (bitsToFinEquiv J).injective
/-- Bijectivity of `bitsToFinEquiv J`. -/
theorem bitsToFinEquiv_bijective (J : ℕ) : Function.Bijective (bitsToFinEquiv J) :=
  (bitsToFinEquiv J).bijective

/-- Tree-encoded decimal codeword index path `t ↦ [v_{tr, t}]_{10} ∈ Fin (2 ^ J)`. -/
def treeEncodeIndices {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) : Fin p.Tp → Fin (2 ^ p.J) :=
  fun t ↦ bitsToFinEquiv p.J (treeEncode pm v t)
theorem treeEncodeIndices_def {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) :
    treeEncodeIndices pm v = fun t ↦ bitsToFinEquiv p.J (treeEncode pm v t) := by rfl
@[simp, grind =] theorem treeEncodeIndices_apply {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) (t : Fin p.Tp) :
    treeEncodeIndices pm v t = bitsToFinEquiv p.J (treeEncodeSlot pm v t) := by rfl

/-- Predicate checking that every slot `t` of `path` has parity tail matching `treeParityVector`
of its preceding information prefixes. -/
def IsValidTreePath {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (path : Fin p.Tp → Fin (2 ^ p.J)) : Prop :=
  ∀ t : Fin p.Tp, (fun i : Fin (p.parityLen t) ↦ (bitsToFinEquiv p.J).symm (path t)
      ⟨p.b t + i, by have := p.b_add_parityLen t; omega⟩) = treeParityVector pm
    (fun s (i : Fin (p.b s)) ↦
      (bitsToFinEquiv p.J).symm (path s) ⟨i, lt_of_lt_of_le i.isLt (p.hb_le s)⟩) t
theorem isValidTreePath_def {p : TreeCodeParams} (pm : TreeParityMatrices p) :
    IsValidTreePath pm = fun path ↦ ∀ t : Fin p.Tp,
      (fun i : Fin (p.parityLen t) ↦ (bitsToFinEquiv p.J).symm (path t)
        ⟨p.b t + i, by have := p.b_add_parityLen t; omega⟩) = treeParityVector pm
      (fun s (i : Fin (p.b s)) ↦ (bitsToFinEquiv p.J).symm (path s)
        ⟨i, lt_of_lt_of_le i.isLt (p.hb_le s)⟩) t := by rfl
@[simp, grind =] theorem isValidTreePath_iff {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (path : Fin p.Tp → Fin (2 ^ p.J)) : IsValidTreePath pm path ↔ ∀ t : Fin p.Tp,
      (fun i : Fin (p.parityLen t) ↦ (bitsToFinEquiv p.J).symm (path t)
        ⟨p.b t + i, by have := p.b_add_parityLen t; omega⟩) = treeParityVector pm
      (fun s (i : Fin (p.b s)) ↦ (bitsToFinEquiv p.J).symm (path s)
        ⟨i, lt_of_lt_of_le i.isLt (p.hb_le s)⟩) t := by exact Iff.rfl

/-- Finset of all valid tree-coded index paths in `Fin p.Tp → Fin (2 ^ p.J)`. -/
def treeValidPaths (p : TreeCodeParams) (pm : TreeParityMatrices p) :
    Finset (Fin p.Tp → Fin (2 ^ p.J)) := Finset.univ.image (treeEncodeIndices pm)
theorem treeValidPaths_def (p : TreeCodeParams) (pm : TreeParityMatrices p) :
    treeValidPaths p pm = Finset.univ.image (treeEncodeIndices pm) := by rfl

/-- Soundness of the tree encoder: every encoded path satisfies `IsValidTreePath`. -/
theorem isValidTreePath_treeEncode {p : TreeCodeParams} (pm : TreeParityMatrices p)
    (v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2) : IsValidTreePath pm (treeEncodeIndices pm v) := by
  rw [isValidTreePath_iff]; intro t
  have h1 : (fun s (i : Fin (p.b s)) ↦ (bitsToFinEquiv p.J).symm (treeEncodeIndices pm v s)
      ⟨i, lt_of_lt_of_le i.isLt (p.hb_le s)⟩) = v := funext fun s ↦ funext fun i ↦ by
    rw [treeEncodeIndices_apply, Equiv.symm_apply_apply]; exact treeEncodeSlot_left pm v s i
  rw [h1]; ext i
  rw [treeEncodeIndices_apply, Equiv.symm_apply_apply]; exact treeEncodeSlot_right pm v t i

/-- Injectivity of `treeEncodeIndices`: distinct preamble messages map to distinct paths. -/
theorem treeEncodeIndices_injective {p : TreeCodeParams} (pm : TreeParityMatrices p) :
    Function.Injective (treeEncodeIndices pm) := by
  intro v₁ v₂ hv; ext t i
  have henc := congrFun ((bitsToFinEquiv p.J).injective (by
    simpa [treeEncodeIndices_apply] using congrFun hv t)) ⟨i, lt_of_lt_of_le i.isLt (p.hb_le t)⟩
  rwa [treeEncodeSlot_left, treeEncodeSlot_left] at henc

/-- Characterization: a path is valid iff it is the tree encoding of some message array. -/
theorem isValidTreePath_iff_exists_treeEncodeIndices {p : TreeCodeParams}
    (pm : TreeParityMatrices p) (path : Fin p.Tp → Fin (2 ^ p.J)) :
    IsValidTreePath pm path ↔ ∃ v, treeEncodeIndices pm v = path := by
  constructor
  · intro hvalid
    let v : ∀ t : Fin p.Tp, Fin (p.b t) → ZMod 2 := fun t i ↦
      (bitsToFinEquiv p.J).symm (path t) ⟨i, lt_of_lt_of_le i.isLt (p.hb_le t)⟩
    refine ⟨v, funext fun t ↦ ?_⟩
    rw [treeEncodeIndices_apply]; apply (bitsToFinEquiv p.J).symm.injective
    rw [Equiv.symm_apply_apply]; ext j
    rcases lt_or_ge (j : ℕ) (p.b t) with hj | hj
    · exact treeEncodeSlot_left pm v t ⟨j, hj⟩
    · let r : Fin (p.parityLen t) := ⟨(j : ℕ) - p.b t, by rw [p.parityLen_apply]; omega⟩
      rw [show j = ⟨p.b t + r, by have := p.b_add_parityLen t; omega⟩ from
        Fin.ext (by dsimp [r]; omega), treeEncodeSlot_right]
      exact Eq.symm (congrFun ((isValidTreePath_iff pm path).mp hvalid t) r)
  · rintro ⟨v, rfl⟩; exact isValidTreePath_treeEncode pm v

@[simp, grind =] theorem mem_treeValidPaths {p : TreeCodeParams} {pm : TreeParityMatrices p}
    {path : Fin p.Tp → Fin (2 ^ p.J)} : path ∈ treeValidPaths p pm ↔ IsValidTreePath pm path := by
  rw [treeValidPaths_def, Finset.mem_image, isValidTreePath_iff_exists_treeEncodeIndices]; simp

/-- Exact cardinality of `treeValidPaths`: there are `2 ^ p.msgLen` valid tree paths. -/
theorem card_treeValidPaths (p : TreeCodeParams) (pm : TreeParityMatrices p) :
    (treeValidPaths p pm).card = 2 ^ p.msgLen := by
  rw [treeValidPaths_def, Finset.card_image_of_injective _ (treeEncodeIndices_injective pm),
    Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, TreeCodeParams.msgLen_def]

/-! ### Section 2: SPARC Encoder and IDMA Framing -/

/-- One-hot codeword selection column vector `c_k^t ∈ {0, 1}^N` with a single `1` at `d`. -/
def oneHotCol {N : ℕ} (d : Fin N) : Fin N → ℂ := fun n ↦ if n = d then 1 else 0
theorem oneHotCol_def {N : ℕ} (d : Fin N) : oneHotCol d = fun n ↦ if n = d then 1 else 0 := by rfl
@[simp, grind =] theorem oneHotCol_apply {N : ℕ} (d n : Fin N) :
    oneHotCol d n = if n = d then 1 else 0 := by rfl

/-- User codeword selection matrix `C^t = [c_1^t, ..., c_{Ka}^t] ∈ {0, 1}^{N × Ka}`. -/
def selectionMatrix {N Ka : ℕ} (d : Fin Ka → Fin N) : Matrix (Fin N) (Fin Ka) ℂ :=
  Matrix.of fun n k ↦ oneHotCol (d k) n
theorem selectionMatrix_def {N Ka : ℕ} (d : Fin Ka → Fin N) :
    selectionMatrix d = Matrix.of fun n k ↦ oneHotCol (d k) n := by rfl
@[simp, grind =] theorem selectionMatrix_apply {N Ka : ℕ} (d : Fin Ka → Fin N) (n : Fin N)
    (k : Fin Ka) : selectionMatrix d n k = if n = d k then 1 else 0 := by rfl

/-- Number of active users selecting codeword `n`: `c_n = ∑ k, c_k^t(n)`. -/
def collisionCount {N Ka : ℕ} (d : Fin Ka → Fin N) (n : Fin N) : ℕ :=
  ∑ k : Fin Ka, if d k = n then 1 else 0
theorem collisionCount_def {N Ka : ℕ} (d : Fin Ka → Fin N) :
    collisionCount d = fun n ↦ ∑ k : Fin Ka, if d k = n then 1 else 0 := by rfl
@[simp, grind =] theorem collisionCount_apply {N Ka : ℕ} (d : Fin Ka → Fin N) (n : Fin N) :
    collisionCount d n = ∑ k : Fin Ka, if d k = n then 1 else 0 := by rfl

/-- Codeword collision predicate at codeword `n`: `1 < collisionCount d n` (`main.tex:184`). -/
def HasCollision {N Ka : ℕ} (d : Fin Ka → Fin N) (n : Fin N) : Prop := 1 < collisionCount d n
theorem hasCollision_def {N Ka : ℕ} (d : Fin Ka → Fin N) :
    HasCollision d = fun n ↦ 1 < collisionCount d n := by rfl
@[simp, grind =] theorem hasCollision_iff {N Ka : ℕ} (d : Fin Ka → Fin N) (n : Fin N) :
    HasCollision d n ↔ 1 < collisionCount d n := by exact Iff.rfl

/-- Equivalent characterization of `HasCollision`: two distinct users select codeword `n`. -/
theorem hasCollision_iff_exists_ne {N Ka : ℕ} (d : Fin Ka → Fin N) (n : Fin N) :
    HasCollision d n ↔ ∃ k₁ k₂ : Fin Ka, k₁ ≠ k₂ ∧ d k₁ = n ∧ d k₂ = n := by
  rw [hasCollision_iff, collisionCount_apply, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, b, ha, hb, hne⟩ ↦ ⟨a, b, hne, ha, hb⟩,
    fun ⟨a, b, hne, ha, hb⟩ ↦ ⟨a, b, ha, hb, hne⟩⟩

/-- SPARC-encoded preamble symbol `x_k^t = A *ᵥ c_k^t` (`main.tex:173`). -/
def sparcEncodedSignal {S N : ℕ} (A : Matrix (Fin S) (Fin N) ℂ) (d : Fin N) : Fin S → ℂ :=
  A *ᵥ oneHotCol d
theorem sparcEncodedSignal_def {S N : ℕ} (A : Matrix (Fin S) (Fin N) ℂ) (d : Fin N) :
    sparcEncodedSignal A d = A *ᵥ oneHotCol d := by rfl
/-- SPARC encoding selects column `d` of the shared codebook `A`. -/
theorem sparcEncodedSignal_eq_col {S N : ℕ} (A : Matrix (Fin S) (Fin N) ℂ) (d : Fin N) :
    sparcEncodedSignal A d = fun s ↦ A s d := by
  ext s; simp [sparcEncodedSignal_def, Matrix.mulVec, dotProduct]
@[simp, grind =] theorem sparcEncodedSignal_apply {S N : ℕ} (A : Matrix (Fin S) (Fin N) ℂ)
    (d : Fin N) (s : Fin S) :
    sparcEncodedSignal A d s = A s d := congrFun (sparcEncodedSignal_eq_col A d) s

/-- Total number of channel uses `L_tot = S * T_p + L_c` in the IDMA preamble-coding frame. -/
def idmaTotalChannelUses (S Tp Lc : ℕ) : ℕ := S * Tp + Lc
theorem idmaTotalChannelUses_def (S Tp Lc : ℕ) :
    idmaTotalChannelUses S Tp Lc = S * Tp + Lc := by rfl
/-- When `L_c = S * T_c`, total channel uses equal `S * (T_p + T_c)`. -/
theorem idmaTotalChannelUses_of_codingSymbols (S Tp Tc : ℕ) :
    idmaTotalChannelUses S Tp (S * Tc) = S * (Tp + Tc) := by rw [idmaTotalChannelUses_def]; ring

/-! ### Section 3: Equivalent Sensing Matrix, Dual-Sparse `X^t`, and Signal Model -/

/-- Unnormalized `l`-th column `f_l` of `F_{[s, 1:L]}` (`main.tex:184`). -/
noncomputable def unnormDftLCol (p : OfdmSystemParams) (l : Fin p.L) (s : Fin p.S) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (l : ℕ) / (p.Nc : ℂ))
theorem unnormDftLCol_def (p : OfdmSystemParams) (l : Fin p.L) : unnormDftLCol p l = fun s ↦
    Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (l : ℕ) / (p.Nc : ℂ)) := by
  rfl
@[simp, grind =] theorem unnormDftLCol_apply (p : OfdmSystemParams) (l : Fin p.L) (s : Fin p.S) :
    unnormDftLCol p l s = Complex.exp
      (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (l : ℕ) / (p.Nc : ℂ)) := by rfl
/-- `unnormDftLCol` recovers the `√Nc`-rescaled entry of `partialDftLMatrix`. -/
theorem unnormDftLCol_eq_sqrt_mul_partialDftLMatrix (p : OfdmSystemParams) (hL_le : p.L ≤ p.Nc)
    (l : Fin p.L) (s : Fin p.S) :
    unnormDftLCol p l s = (Real.sqrt (p.Nc : ℝ) : ℂ) * partialDftLMatrix p hL_le s l := by
  have h0 : (Real.sqrt (p.Nc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr p.hNc))
  rw [unnormDftLCol_apply, partialDftLMatrix_apply, dftMatrix_apply, Fin.val_castLE,
    mul_inv_cancel_left₀ h0]; congr 1; ring

/-- Equivalent sensing matrix `G = [G_1, ..., G_L] ∈ ℂ^{S × (L × N)}` (`equ-8`). -/
noncomputable def equivalentSensingMatrix (p : OfdmSystemParams) {N : ℕ}
    (A : Matrix (Fin p.S) (Fin N) ℂ) : Matrix (Fin p.S) (Fin p.L × Fin N) ℂ :=
  Matrix.of fun s ln ↦ A s ln.2 * unnormDftLCol p ln.1 s
theorem equivalentSensingMatrix_def (p : OfdmSystemParams) {N : ℕ}
    (A : Matrix (Fin p.S) (Fin N) ℂ) : equivalentSensingMatrix p A =
      Matrix.of fun s ln ↦ A s ln.2 * unnormDftLCol p ln.1 s := by rfl
@[simp, grind =] theorem equivalentSensingMatrix_apply (p : OfdmSystemParams) {N : ℕ}
    (A : Matrix (Fin p.S) (Fin N) ℂ) (s : Fin p.S) (ln : Fin p.L × Fin N) :
    equivalentSensingMatrix p A s ln = A s ln.2 * unnormDftLCol p ln.1 s := by rfl

/-- Block-diagonal user selection matrix `C~^t ∈ {0, 1}^{(L × N) × (L × Ka)}` (`equ-8`). -/
def blockSelectionMatrix {N Ka L : ℕ} (d : Fin Ka → Fin N) :
    Matrix (Fin L × Fin N) (Fin L × Fin Ka) ℂ :=
  Matrix.of fun ln lk ↦ if ln.1 = lk.1 then selectionMatrix d ln.2 lk.2 else 0
theorem blockSelectionMatrix_def {N Ka L : ℕ} (d : Fin Ka → Fin N) :
    blockSelectionMatrix d = Matrix.of fun (ln : Fin L × Fin N) (lk : Fin L × Fin Ka) ↦
      if ln.1 = lk.1 then selectionMatrix d ln.2 lk.2 else 0 := by rfl
@[simp, grind =] theorem blockSelectionMatrix_apply {N Ka L : ℕ} (d : Fin Ka → Fin N)
    (ln : Fin L × Fin N) (lk : Fin L × Fin Ka) : blockSelectionMatrix d ln lk =
      if ln.1 = lk.1 then selectionMatrix d ln.2 lk.2 else 0 := by rfl
/-- Reindexing `blockSelectionMatrix d` by `Equiv.prodComm` produces `Matrix.blockDiagonal`. -/
theorem blockSelectionMatrix_reindex_eq_blockDiagonal {N Ka L : ℕ} (d : Fin Ka → Fin N) :
    (blockSelectionMatrix d).reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) =
      Matrix.blockDiagonal (fun _ : Fin L ↦ selectionMatrix d) := by
  ext ⟨n, l₁⟩ ⟨k, l₂⟩; simp [Matrix.blockDiagonal_apply]

/-- Block-diagonal CFO phase rotation matrix `P~^t ∈ ℂ^{(L × Ka) × (L × Ka)}` (`equ-8`). -/
def blockCfoMatrix {Ka L : ℕ} (pVec : Fin Ka → ℂ) :
    Matrix (Fin L × Fin Ka) (Fin L × Fin Ka) ℂ :=
  Matrix.diagonal fun lk : Fin L × Fin Ka ↦ pVec lk.2
theorem blockCfoMatrix_def {Ka L : ℕ} (pVec : Fin Ka → ℂ) :
    blockCfoMatrix pVec = Matrix.diagonal fun lk : Fin L × Fin Ka ↦ pVec lk.2 := by rfl
@[simp, grind =] theorem blockCfoMatrix_apply {Ka L : ℕ} (pVec : Fin Ka → ℂ)
    (lk₁ lk₂ : Fin L × Fin Ka) :
    blockCfoMatrix pVec lk₁ lk₂ = if lk₁ = lk₂ then pVec lk₁.2 else 0 := by
  simp [blockCfoMatrix, Matrix.diagonal_apply]

/-- Stacked delay-domain channel matrix `H~ ∈ ℂ^{(L × Ka) × M}` (`equ-8`). -/
def ddStackedChannel {L Ka M : ℕ} (hDd : Fin Ka → Fin L → Fin M → ℂ) :
    Matrix (Fin L × Fin Ka) (Fin M) ℂ := Matrix.of fun lk m ↦ hDd lk.2 lk.1 m
theorem ddStackedChannel_def {L Ka M : ℕ} (hDd : Fin Ka → Fin L → Fin M → ℂ) :
    ddStackedChannel hDd = Matrix.of fun lk m ↦ hDd lk.2 lk.1 m := by rfl
@[simp, grind =] theorem ddStackedChannel_apply {L Ka M : ℕ} (hDd : Fin Ka → Fin L → Fin M → ℂ)
    (lk : Fin L × Fin Ka) (m : Fin M) : ddStackedChannel hDd lk m = hDd lk.2 lk.1 m := by rfl

/-- Frequency-domain user channel `H_k = F_{[s, 1:L]} H~_k ∈ ℂ^{S × M}` from DD taps (`equ-8`). -/
noncomputable def fdUserChannelFromDd (p : OfdmSystemParams) {Ka M : ℕ}
    (hDd : Fin Ka → Fin p.L → Fin M → ℂ) (k : Fin Ka) : Matrix (Fin p.S) (Fin M) ℂ :=
  Matrix.of fun s m ↦ ∑ l : Fin p.L, unnormDftLCol p l s * hDd k l m
theorem fdUserChannelFromDd_def (p : OfdmSystemParams) {Ka M : ℕ}
    (hDd : Fin Ka → Fin p.L → Fin M → ℂ) (k : Fin Ka) : fdUserChannelFromDd p hDd k =
      Matrix.of fun s m ↦ ∑ l : Fin p.L, unnormDftLCol p l s * hDd k l m := by rfl
@[simp, grind =] theorem fdUserChannelFromDd_apply (p : OfdmSystemParams) {Ka M : ℕ}
    (hDd : Fin Ka → Fin p.L → Fin M → ℂ) (k : Fin Ka) (s : Fin p.S) (m : Fin M) :
    fdUserChannelFromDd p hDd k s m = ∑ l : Fin p.L, unnormDftLCol p l s * hDd k l m := by rfl

/-- Equivalent multipath delay representation (`equ-9`): placing gains `α k r m` at shifted tap
indices `τl k r + τ k < p.L` yields the TO-absorbed frequency-domain channel `H_k(s, m)`. -/
theorem equ9_fdUserChannel_eq (p : OfdmSystemParams) {Ka Lk M : ℕ}
    (α : Fin Ka → Fin Lk → Fin M → ℂ) (τl : Fin Ka → Fin Lk → ℕ) (τ : Fin Ka → ℕ)
    (hτ : ∀ k r, τl k r + τ k < p.L) (k : Fin Ka) (s : Fin p.S) (m : Fin M) :
    fdUserChannelFromDd p
        (fun k' l m' ↦ ∑ r : Fin Lk, if (l : ℕ) = τl k' r + τ k' then α k' r m' else 0) k s m =
      ∑ r : Fin Lk, α k r m * Complex.exp (-2 * Real.pi * Complex.I *
        (p.subcarriers s : ℕ) * ((τl k r + τ k : ℕ) : ℂ) / (p.Nc : ℂ)) := by
  rw [fdUserChannelFromDd_apply]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_eq_single ⟨τl k r + τ k, hτ k r⟩
    (fun l _ hl ↦ by simp [show (l : ℕ) ≠ τl k r + τ k from fun h ↦ hl (Fin.ext h)])
    (by simp)).trans (by simp [unnormDftLCol_apply, mul_comm])

/-- Equivalent dual-sparse channel matrix `X^t = C~^t P~^t H~ ∈ ℂ^{(L × N) × M}` (`equ-8`). -/
noncomputable def equivChannelMatrix {N Ka L M : ℕ} (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ)
    (hDd : Fin Ka → Fin L → Fin M → ℂ) : Matrix (Fin L × Fin N) (Fin M) ℂ :=
  blockSelectionMatrix d * blockCfoMatrix pVec * ddStackedChannel hDd
theorem equivChannelMatrix_def {N Ka L M : ℕ} (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ)
    (hDd : Fin Ka → Fin L → Fin M → ℂ) : equivChannelMatrix d pVec hDd =
      blockSelectionMatrix d * blockCfoMatrix pVec * ddStackedChannel hDd := by rfl

/-- Entrywise formula for `equivChannelMatrix`: sums `pVec k * hDd k l m` over users choosing
codeword `n`. -/
theorem equivChannelMatrix_entry {N Ka L M : ℕ} (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ)
    (hDd : Fin Ka → Fin L → Fin M → ℂ) (l : Fin L) (n : Fin N) (m : Fin M) :
    equivChannelMatrix d pVec hDd (l, n) m =
      ∑ k ∈ Finset.univ.filter (fun k ↦ d k = n), pVec k * hDd k l m := by
  rw [equivChannelMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single l]
  · simp only [blockSelectionMatrix_apply, ↓reduceIte, selectionMatrix_apply, Matrix.mul_apply]
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi : (∑ x : Fin L × Fin Ka, blockCfoMatrix pVec (l, k) x * ddStackedChannel hDd x m) =
        pVec k * hDd k l m :=
      (Finset.sum_eq_single (l, k) (fun x _ hx ↦ by simp [hx.symm]) (by simp)).trans (by simp)
    rw [hi]; by_cases h : d k = n <;> [simp [h]; simp [h, Ne.symm h]]
  · exact fun l' _ hl' ↦
      Finset.sum_eq_zero fun k _ ↦ by simp [blockSelectionMatrix_apply, hl'.symm]
  · simp

@[simp, grind =] theorem equivChannelMatrix_apply {N Ka L M : ℕ} (d : Fin Ka → Fin N)
    (pVec : Fin Ka → ℂ) (hDd : Fin Ka → Fin L → Fin M → ℂ) (ln : Fin L × Fin N) (m : Fin M) :
    equivChannelMatrix d pVec hDd ln m =
      ∑ k ∈ Finset.univ.filter (fun k ↦ d k = ln.2), pVec k * hDd k ln.1 m :=
  equivChannelMatrix_entry d pVec hDd ln.1 ln.2 m

/-- Matrix factorization identity (`equ-8`, `main.tex:179–181`): the per-user FD superposition
coincides with `equivalentSensingMatrix p A * equivChannelMatrix d pVec hDd + Z`. -/
theorem equ8_receivedSignal_eq (p : OfdmSystemParams) {N Ka M : ℕ}
    (A : Matrix (Fin p.S) (Fin N) ℂ) (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ)
    (hDd : Fin Ka → Fin p.L → Fin M → ℂ) (Z : Matrix (Fin p.S) (Fin M) ℂ) :
    (∑ k : Fin Ka, pVec k •
      (Matrix.diagonal (sparcEncodedSignal A (d k)) * fdUserChannelFromDd p hDd k)) + Z =
      equivalentSensingMatrix p A * equivChannelMatrix d pVec hDd + Z := by
  congr 1; ext s m
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
    sparcEncodedSignal_apply, fdUserChannelFromDd_apply, Finset.mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, equivalentSensingMatrix_apply,
    equivChannelMatrix_entry, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦
    (Finset.sum_eq_single (d k) (fun n _ hn ↦ by simp [hn.symm]) (by simp)).trans
      (by simp; ring)

/-- Codeword-domain (CD) sparsity (`main.tex:188`): any nonzero row `(l, n)` of `X^t` belongs to
some active user's selected codeword `d k = n`. -/
theorem equivChannelMatrix_cd_sparse {N Ka L M : ℕ} (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ)
    (hDd : Fin Ka → Fin L → Fin M → ℂ) {l : Fin L} {n : Fin N}
    (hne : ∃ m : Fin M, equivChannelMatrix d pVec hDd (l, n) m ≠ 0) : ∃ k : Fin Ka, d k = n := by
  by_contra hnone; push Not at hnone; obtain ⟨m, hm⟩ := hne; apply hm
  rw [equivChannelMatrix_entry]
  exact Finset.sum_eq_zero fun k hk ↦ absurd (Finset.mem_filter.mp hk).2 (hnone k)

/-- Delay-domain (DD) sparsity (`main.tex:188`, `pic-4`): the number of nonzero rows `(l, n)` of
`X^t` is at most the sum of per-user DD support sizes. -/
theorem equivChannelMatrix_dd_sparse {N Ka L M : ℕ} (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ)
    (hDd : Fin Ka → Fin L → Fin M → ℂ) (supp : Fin Ka → Finset (Fin L))
    [DecidablePred fun ln : Fin L × Fin N ↦
      ∃ m : Fin M, equivChannelMatrix d pVec hDd ln m ≠ 0]
    (hSupp : ∀ k l m, hDd k l m ≠ 0 → l ∈ supp k) :
    (Finset.univ.filter fun ln : Fin L × Fin N ↦
        ∃ m : Fin M, equivChannelMatrix d pVec hDd ln m ≠ 0).card ≤
      ∑ k : Fin Ka, (supp k).card := by
  have hsub : Finset.univ.filter (fun ln : Fin L × Fin N ↦
      ∃ m : Fin M, equivChannelMatrix d pVec hDd ln m ≠ 0) ⊆
      Finset.univ.biUnion fun k ↦ (supp k).image fun l ↦ (l, d k) := by
    intro ⟨l, n⟩ hmem; obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hmem).2
    rw [equivChannelMatrix_entry] at hm
    obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr
      ⟨l, hSupp k l m fun h0 ↦ hk0 (by simp [h0]), by simp [(Finset.mem_filter.mp hk).2]⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ Finset.card_image_le))

/-! ### Section 4: Joint Table 1 Non-Vacuity Witness -/

/-- Joint non-vacuity witness on `table1FsfParams` (`Nc = 2048, S = 1024, L = 72`) and
`table1TreeParams` (`Tp = 4, J = 7, B_p = 14, N = 128`) with two colliding active users. -/
theorem table1_encoding_joint_witness :
    ∃ (pm : TreeParityMatrices table1TreeParams)
      (v : Fin 2 → ∀ t : Fin table1TreeParams.Tp, Fin (table1TreeParams.b t) → ZMod 2)
      (A : Matrix (Fin table1FsfParams.S) (Fin (2 ^ table1TreeParams.J)) ℂ)
      (pVec : Fin 2 → ℂ) (hDd : Fin 2 → Fin table1FsfParams.L → Fin 16 → ℂ)
      (Z : Matrix (Fin table1FsfParams.S) (Fin 16) ℂ),
      let d : Fin 2 → Fin (2 ^ table1TreeParams.J) := fun k ↦
        treeEncodeIndices pm (v k) ⟨0, lt_of_lt_of_le Nat.zero_lt_two table1TreeParams.hTp⟩
      v 0 ≠ v 1 ∧ IsValidTreePath pm (treeEncodeIndices pm (v 0)) ∧
      IsValidTreePath pm (treeEncodeIndices pm (v 1)) ∧
      (treeValidPaths table1TreeParams pm).card = 2 ^ 14 ∧ HasCollision d (d 0) ∧
      unnormDftLCol table1FsfParams ⟨0, table1FsfParams.hL⟩ ⟨0, table1FsfParams.hS⟩ =
        (Real.sqrt (table1FsfParams.Nc : ℝ) : ℂ) *
          partialDftLMatrix table1FsfParams table1FsfParams_L_le_Nc
            ⟨0, table1FsfParams.hS⟩ ⟨0, table1FsfParams.hL⟩ ∧
      equivChannelMatrix d pVec hDd (⟨0, table1FsfParams.hL⟩, d 0) ⟨0, Nat.zero_lt_succ 15⟩ = 2 ∧
      (∑ k : Fin 2, pVec k • (Matrix.diagonal (sparcEncodedSignal A (d k)) *
        fdUserChannelFromDd table1FsfParams hDd k)) + Z =
        equivalentSensingMatrix table1FsfParams A * equivChannelMatrix d pVec hDd + Z := by
  let t0 : Fin table1TreeParams.Tp := ⟨0, lt_of_lt_of_le Nat.zero_lt_two table1TreeParams.hTp⟩
  let pm : TreeParityMatrices table1TreeParams := ⟨fun _ _ _ ↦ 0⟩
  let v : Fin 2 → ∀ t : Fin table1TreeParams.Tp, Fin (table1TreeParams.b t) → ZMod 2 :=
    ![fun _ _ ↦ 0, fun t _ ↦ if (t : ℕ) = 1 then 1 else 0]
  let A : Matrix (Fin table1FsfParams.S) (Fin (2 ^ table1TreeParams.J)) ℂ := Matrix.of fun _ _ ↦ 1
  let hDd : Fin 2 → Fin table1FsfParams.L → Fin 16 → ℂ :=
    fun _ l _ ↦ if (l : ℕ) = 0 then 1 else 0
  refine ⟨pm, v, A, fun _ ↦ 1, hDd, 0, ?_⟩; dsimp only
  have hv_ne : v 0 ≠ v 1 := fun h ↦ by
    have hval := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩; simp [v] at hval
  have hcol0 : treeEncodeIndices pm (v 0) t0 = treeEncodeIndices pm (v 1) t0 := by
    simp only [treeEncodeIndices_apply]; congr 1
  have hfilt : (Finset.univ.filter fun k : Fin 2 ↦
      treeEncodeIndices pm (v k) t0 = treeEncodeIndices pm (v 0) t0) = Finset.univ :=
    Finset.filter_eq_self.mpr fun k _ ↦ by fin_cases k <;> [rfl; exact hcol0.symm]
  refine ⟨hv_ne, isValidTreePath_treeEncode pm (v 0), isValidTreePath_treeEncode pm (v 1),
    by rw [card_treeValidPaths, table1TreeParams_msgLen],
    (hasCollision_iff_exists_ne _ _).mpr ⟨0, 1, by simp, rfl, hcol0.symm⟩,
    unnormDftLCol_eq_sqrt_mul_partialDftLMatrix table1FsfParams table1FsfParams_L_le_Nc
      ⟨0, table1FsfParams.hL⟩ ⟨0, table1FsfParams.hS⟩,
    by rw [equivChannelMatrix_entry, hfilt, Fin.sum_univ_two]; simp [hDd]; norm_num,
    equ8_receivedSignal_eq table1FsfParams A _ (fun _ ↦ 1) hDd 0⟩

end Papers.arxiv_2405_11883
