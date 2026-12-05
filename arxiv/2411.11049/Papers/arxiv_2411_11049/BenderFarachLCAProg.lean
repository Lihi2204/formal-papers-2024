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

public import Papers.arxiv_2411_11049.BenderFarachLCADfsProg
public import Papers.arxiv_2411_11049.BenderFarachLCAQueryProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Bender–Farach-Colton `O(n)`/`O(1)` LCA Word-RAM Programs and Realization

Memory-client programs (`Memory.Prog`), `Realizes .exact` compilation certificates, and semantic
operational specifications for Phases 3–5 (Four Russians micro-block table, block masks, sparse
table, and header write) plus the combined `O(n)` preprocessing driver of Bender–Farach-Colton
(2000) (`main.tex:392–399`). Phase 1–2 programs live in `BenderFarachLCADfsProg` and `O(1)` query
programs live in `BenderFarachLCAQueryProg`.

## Main definitions

* `Papers.arxiv_2411_11049.BfcInternal.microJStep`, `microIStep`, `microMaskStep`: Phase 3
  Four Russians micro-block table construction programs.
* `Papers.arxiv_2411_11049.BfcInternal.blockBitStep`, `blockInitStep`, `sparseColStep`,
  `sparseRowStep`: Phase 4–5 block-mask and sparse-table construction programs.
* `Papers.arxiv_2411_11049.BfcInternal.headerWriteProg`, `rmqBuildProg`, `lcaPreprocessProg`:
  header writer, Phase 3–5 driver, and full `O(n)` preprocessing driver.

## Main results

* `Papers.arxiv_2411_11049.BfcInternal.rmqBuildProg_realizes`, `lcaPreprocessProg_realizes`:
  exact Word-RAM realizations for BFC00 preprocessing.
* `Papers.arxiv_2411_11049.BfcInternal.headerWriteProg_spec`: functional specification of the
  16-word preprocessed-tree header writer.
-/

namespace Papers.arxiv_2411_11049.BfcInternal

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec

public section

private local instance instWordEncodingNatPair : WordEncoding (ℕ × ℕ) := ⟨2, natPairEnc⟩

private local instance instWordEncodingPreArgs : WordEncoding PreArgs := ⟨2, encPreArgs⟩

private lemma validHistory_bind_step {w : ℕ} {α β : Type} {s : Memory.State}
    {p : Memory.Prog α} {f : α → Memory.Prog β}
    (hp : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hf : (Memory.spec w).ValidHistory ((Memory.spec 0).clientState s p)
      ((Memory.spec w).clientHistory ((Memory.spec 0).clientState s p)
        (f ((Memory.spec 0).clientResult s p)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= f)) := by
  refine (validHistory_bind w p f s).mpr ⟨hp, ?_⟩
  rw [clientState_width w, clientResult_width w]; exact hf

private lemma validHistory_read_bind {w : ℕ} {α : Type} {s : Memory.State} {addr : ℕ}
    {f : ℕ → Memory.Prog α} (haddr : addr < s.frontier)
    (hf : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (f (s.mem addr)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.read addr >>= f)) :=
  validHistory_bind_step ⟨haddr, trivial⟩ (by rw [clientState_read, clientResult_read]; exact hf)

private lemma validHistory_write_bind {w : ℕ} {α : Type} {s : Memory.State} {addr val : ℕ}
    {f : Unit → Memory.Prog α} (haddr : addr < s.frontier) (hval : Fits w val)
    (hf : (Memory.spec w).ValidHistory ⟨Function.update s.mem addr val, s.frontier⟩
      ((Memory.spec w).clientHistory ⟨Function.update s.mem addr val, s.frontier⟩ (f ()))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.write addr val >>= f)) :=
  validHistory_bind_step ⟨⟨haddr, hval⟩, trivial⟩
    (by rw [clientState_write, clientResult_write]; exact hf)

private lemma clientResult_alloc (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientResult s (Memory.alloc k) = s.frontier := rfl

private lemma clientState_alloc (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientState s (Memory.alloc k) =
      ⟨clear s.mem s.frontier k, s.frontier + k⟩ := rfl

private lemma memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s =
      memoryCost p s +
        memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

private lemma validHistory_alloc_step {w n : ℕ} {s : Memory.State} (h : Fits w (s.frontier + n)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.alloc n)) :=
  ⟨h, trivial⟩

private lemma memCost_read_bind {α : Type} {s : Memory.State} {addr : ℕ} {f : ℕ → Memory.Prog α} :
    memoryCost (Memory.read addr >>= f) s = 1 + memoryCost (f (s.mem addr)) s := by
  rw [memoryCost_bind_eq, memoryCost_read, clientState_read, clientResult_read]

private lemma memCost_write_bind {α : Type} {s : Memory.State} {addr val : ℕ}
    {f : Unit → Memory.Prog α} :
    memoryCost (Memory.write addr val >>= f) s =
      1 + memoryCost (f ()) ⟨Function.update s.mem addr val, s.frontier⟩ := by
  rw [memoryCost_bind_eq, memoryCost_write, clientState_write, clientResult_write]

private lemma iterationSafe_map {δ₁ δ₂ σ : Type} {body₁ : δ₁ × σ → Memory.Prog σ}
    {body₂ : δ₂ × σ → Memory.Prog σ} {safe₁ : ℕ → δ₁ × σ → Memory.State → Prop}
    {safe₂ : ℕ → δ₂ × σ → Memory.State → Prop} {w : ℕ} {d₁ : δ₁} {d₂ : δ₂} :
    ∀ {n : ℕ} {a : σ} {s : Memory.State},
      iterationSafe body₁ safe₁ w d₁ n a s →
      (∀ x, body₁ (d₁, x) = body₂ (d₂, x)) →
      (∀ x t, safe₁ w (d₁, x) t → safe₂ w (d₂, x) t) →
      iterationSafe body₂ safe₂ w d₂ n a s
  | 0, _, _, _, _, _ => trivial
  | n + 1, a, s, ⟨h1, h2⟩, hbody, hsafe =>
    ⟨hsafe a s h1, by rw [← hbody a]; exact iterationSafe_map h2 hbody hsafe⟩

private lemma iterationWork_zero_const {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    iterationWork body (fun _ _ ↦ 0) d n a s = n := by
  induction n generalizing a s with
  | zero => rfl
  | succ m ih => simp only [iterationWork, ih]; omega

private lemma iterationWork_eq_of_eq {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {w₁ w₂ : δ × σ → Memory.State → ℕ} {d : δ}
    (h : ∀ a s, w₁ (d, a) s = w₂ (d, a) s) (n : ℕ) (a : σ) (s : Memory.State) :
    iterationWork body w₁ d n a s = iterationWork body w₂ d n a s := by
  induction n generalizing a s with
  | zero => rfl
  | succ m ih => simp only [iterationWork, h, ih]

private lemma iterationWork_snd {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {w : δ × σ → Memory.State → ℕ} (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    iterationWork body (fun x t ↦ w (d, x.2) t) d n a s = iterationWork body w d n a s :=
  @iterationWork_eq_of_eq δ σ body (fun x t ↦ w (d, x.2) t) w d (fun _ _ ↦ rfl) n a s

private lemma iterationWork_le_of_eq {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {w₁ w₂ : δ × σ → Memory.State → ℕ} {d : δ} {n : ℕ} {a : σ} {s : Memory.State}
    (h : ∀ x t, w₁ (d, x) t = w₂ (d, x) t) :
    iterationWork body w₁ d n a s ≤ iterationWork body w₂ d n a s :=
  le_of_eq (iterationWork_eq_of_eq h n a s)

private lemma iterationWork_zero_le {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {w : δ × σ → Memory.State → ℕ} {d : δ} {n : ℕ} {a : σ} {s : Memory.State}
    (h : ∀ x t, w (d, x) t = 0) :
    iterationWork body w d n a s ≤ n := by
  rw [iterationWork_eq_of_eq (w₂ := fun _ _ ↦ 0) h, iterationWork_zero_const]

/-! ### Word-Encoded Argument and Loop-State Structures -/

/-- Read-only parameters for the innermost micro-block table loop `microJStep`. -/
structure MicroJArgs where
  /-- Bitmask encoding the `±1` step pattern of the current micro-block. -/
  mask : ℕ
  /-- Base address of row `i` in the micro-block lookup table. -/
  rowBase : ℕ

/-- Word-RAM encoding of `MicroJArgs`. -/
word_enc_structure encMicroJArgs : MicroJArgs where
  mask : wordWords, rowBase : wordWords

private local instance instWordEncodingMicroJArgs : WordEncoding MicroJArgs := ⟨2, encMicroJArgs⟩

/-- Mutable loop state for the innermost micro-block table loop `microJStep`. -/
structure MicroJState where
  /-- Current right-endpoint offset `j` within the micro-block. -/
  j : ℕ
  /-- Shifted running height at position `j`. -/
  cur : ℕ
  /-- Shifted minimum running height seen in `[i, j]`. -/
  bestV : ℕ
  /-- Leftmost argmin index achieving `bestV` in `[i, j]`. -/
  bestI : ℕ

/-- Word-RAM encoding of `MicroJState`. -/
word_enc_structure encMicroJState : MicroJState where
  j : wordWords, cur : wordWords, bestV : wordWords, bestI : wordWords

private local instance instWordEncodingMicroJState : WordEncoding MicroJState :=
  ⟨4, encMicroJState⟩

/-- Read-only parameters for the middle micro-block table loop `microIStep`. -/
structure MicroIArgs where
  /-- Micro-block size `b`. -/
  b : ℕ
  /-- Bitmask of the current micro-block. -/
  mask : ℕ
  /-- Base address of the `b × b` subtable for `mask`. -/
  maskBase : ℕ

/-- Word-RAM encoding of `MicroIArgs`. -/
word_enc_structure encMicroIArgs : MicroIArgs where
  b : wordWords, mask : wordWords, maskBase : wordWords

private local instance instWordEncodingMicroIArgs : WordEncoding MicroIArgs := ⟨3, encMicroIArgs⟩

/-- Read-only parameters for the outer micro-block table loop `microMaskStep`. -/
structure MicroMaskArgs where
  /-- Micro-block size `b`. -/
  b : ℕ
  /-- Table stride `b * b` per mask. -/
  bSq : ℕ
  /-- Base address of the micro-block lookup table array. -/
  bMicro : ℕ

/-- Word-RAM encoding of `MicroMaskArgs`. -/
word_enc_structure encMicroMaskArgs : MicroMaskArgs where
  b : wordWords, bSq : wordWords, bMicro : wordWords

private local instance instWordEncodingMicroMaskArgs : WordEncoding MicroMaskArgs :=
  ⟨3, encMicroMaskArgs⟩

/-- Read-only parameters for the per-block mask bit loop `blockBitStep`. -/
structure BlockBitArgs where
  /-- Euler tour length `E = 2n - 1`. -/
  E : ℕ
  /-- Base address of the Euler-depth array. -/
  bEdepth : ℕ
  /-- Starting Euler index `p * b` of the current block. -/
  blkStart : ℕ

/-- Word-RAM encoding of `BlockBitArgs`. -/
word_enc_structure encBlockBitArgs : BlockBitArgs where
  E : wordWords, bEdepth : wordWords, blkStart : wordWords

private local instance instWordEncodingBlockBitArgs : WordEncoding BlockBitArgs :=
  ⟨3, encBlockBitArgs⟩

/-- Read-only parameters for the Phase 4 block-initialization loop `blockInitStep`. -/
structure BlockInitArgs where
  /-- Euler tour length `E = 2n - 1`. -/
  E : ℕ
  /-- Micro-block size `b`. -/
  b : ℕ
  /-- Table stride `b * b` per mask. -/
  bSq : ℕ
  /-- Base address of the Euler-depth array. -/
  bEdepth : ℕ
  /-- Base address of the per-block mask array. -/
  bMask : ℕ
  /-- Base address of the micro-block lookup table. -/
  bMicro : ℕ
  /-- Base address of row `0` of the sparse table. -/
  bSparse : ℕ

/-- Word-RAM encoding of `BlockInitArgs`. -/
word_enc_structure encBlockInitArgs : BlockInitArgs where
  E : wordWords, b : wordWords, bSq : wordWords, bEdepth : wordWords,
  bMask : wordWords, bMicro : wordWords, bSparse : wordWords

private local instance instWordEncodingBlockInitArgs : WordEncoding BlockInitArgs :=
  ⟨7, encBlockInitArgs⟩

/-- Read-only parameters for the inner sparse-table column loop `sparseColStep`. -/
structure SparseColArgs where
  /-- Half-span `2^j` separating the two combined intervals from row `j`. -/
  half : ℕ
  /-- Base address of row `j` in the sparse table. -/
  prevRow : ℕ
  /-- Base address of row `j + 1` in the sparse table. -/
  curRow : ℕ
  /-- Base address of the Euler-depth array. -/
  bEdepth : ℕ

/-- Word-RAM encoding of `SparseColArgs`. -/
word_enc_structure encSparseColArgs : SparseColArgs where
  half : wordWords, prevRow : wordWords, curRow : wordWords, bEdepth : wordWords

private local instance instWordEncodingSparseColArgs : WordEncoding SparseColArgs :=
  ⟨4, encSparseColArgs⟩

/-- Read-only parameters for the outer sparse-table row loop `sparseRowStep`. -/
structure SparseRowArgs where
  /-- Number of micro-blocks `B = ⌈E / b⌉`. -/
  B : ℕ
  /-- Base address of the sparse table. -/
  bSparse : ℕ
  /-- Base address of the Euler-depth array. -/
  bEdepth : ℕ

/-- Word-RAM encoding of `SparseRowArgs`. -/
word_enc_structure encSparseRowArgs : SparseRowArgs where
  B : wordWords, bSparse : wordWords, bEdepth : wordWords

private local instance instWordEncodingSparseRowArgs : WordEncoding SparseRowArgs :=
  ⟨3, encSparseRowArgs⟩

/-- Read-only parameters for the Phase 3–5 RMQ table builder `rmqBuildProg`. -/
structure RmqBuildArgs where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Root vertex index `s`. -/
  s : ℕ
  /-- Base address of the Phase 1–2 allocation block (also the returned handle). -/
  base : ℕ
  /-- Euler tour length `E = 2n - 1`. -/
  E : ℕ
  /-- Micro-block size `b`. -/
  b : ℕ
  /-- Number of micro-blocks `B`. -/
  B : ℕ
  /-- Maximum sparse-table level `⌊log₂ B⌋`. -/
  maxLog : ℕ

/-- Word-RAM encoding of `RmqBuildArgs`. -/
word_enc_structure encRmqBuildArgs : RmqBuildArgs where
  n : wordWords, s : wordWords, base : wordWords, E : wordWords,
  b : wordWords, B : wordWords, maxLog : wordWords

private local instance instWordEncodingRmqBuildArgs : WordEncoding RmqBuildArgs :=
  ⟨7, encRmqBuildArgs⟩

/-- Arguments for writing the 16-word preprocessed-tree header via `headerWriteProg`. -/
structure HeaderWriteArgs where
  /-- Base address of the 16-word header. -/
  base : ℕ
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Root vertex index `s`. -/
  s : ℕ
  /-- Euler tour length `E = 2n - 1`. -/
  E : ℕ
  /-- Micro-block size `b`. -/
  b : ℕ
  /-- Number of micro-blocks `B`. -/
  B : ℕ
  /-- Table stride `b * b` per mask. -/
  bSq : ℕ
  /-- Base address of the sparse table. -/
  bSparse : ℕ
  /-- Base address of the micro-block lookup table. -/
  bMicro : ℕ
  /-- Base address of the pre-zeroed `11n + 2`-word scratch workspace. -/
  bScratch : ℕ
  /-- Exclusive end address `bScratch + 11n + 2` of the scratch workspace. -/
  wsEnd : ℕ

/-- Word-RAM encoding of `HeaderWriteArgs`. -/
word_enc_structure encHeaderWriteArgs : HeaderWriteArgs where
  base : wordWords, n : wordWords, s : wordWords, E : wordWords, b : wordWords, B : wordWords,
  bSq : wordWords, bSparse : wordWords, bMicro : wordWords, bScratch : wordWords, wsEnd : wordWords

private local instance instWordEncodingHeaderWriteArgs : WordEncoding HeaderWriteArgs :=
  ⟨11, encHeaderWriteArgs⟩

/-! ### Phase 3: Four Russians Micro-Block Lookup Table -/

/-- One step of the innermost micro-block table loop, advancing endpoint `j` to `j + 1`. -/
@[expose] def microJStep (x : MicroJArgs × MicroJState) : Memory.Prog MicroJState := do
  let a := x.1
  let st := x.2
  let bit := (a.mask >>> st.j) &&& 1
  let cur' := if bit = 1 then st.cur + 1 else st.cur - 1
  let bestV' := if cur' < st.bestV then cur' else st.bestV
  let bestI' := if cur' < st.bestV then st.j + 1 else st.bestI
  Memory.write (a.rowBase + st.j + 1) bestI'
  pure ⟨st.j + 1, cur', bestV', bestI'⟩

/-- Word-width safety predicate for `microJStep`. -/
abbrev MicroJStepSafe (w : ℕ) (x : MicroJArgs × MicroJState) (_ : Memory.State) : Prop :=
  let a := x.1
  let st := x.2
  1 ≤ st.cur ∧ Fits w 1 ∧ Fits w (st.cur + 1) ∧ Fits w (st.j + 1) ∧
    Fits w (a.rowBase + st.j + 1)

theorem microJStepSafe_mk {w : ℕ} {a : MicroJArgs} {st : MicroJState} {s : Memory.State}
    (hcur : 1 ≤ st.cur) (h1 : Fits w 1) (hc1 : Fits w (st.cur + 1)) (hj1 : Fits w (st.j + 1))
    (hr : Fits w (a.rowBase + st.j + 1)) : MicroJStepSafe w (a, st) s :=
  ⟨hcur, h1, hc1, hj1, hr⟩

theorem microJStep_exec {w : ℕ} {a : MicroJArgs} {st : MicroJState} {s : Memory.State}
    (hfr : a.rowBase + st.j + 1 < s.frontier)
    (hbi_fit :
      let bit := (a.mask >>> st.j) &&& 1
      let cur' := if bit = 1 then st.cur + 1 else st.cur - 1
      let bestI' := if cur' < st.bestV then st.j + 1 else st.bestI
      Fits w bestI') :
    let bit := (a.mask >>> st.j) &&& 1
    let cur' := if bit = 1 then st.cur + 1 else st.cur - 1
    let bestV' := if cur' < st.bestV then cur' else st.bestV
    let bestI' := if cur' < st.bestV then st.j + 1 else st.bestI
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (microJStep (a, st))) ∧
    (Memory.spec 0).clientState s (microJStep (a, st)) =
      ⟨Function.update s.mem (a.rowBase + st.j + 1) bestI', s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (microJStep (a, st)) = ⟨st.j + 1, cur', bestV', bestI'⟩ ∧
    memoryCost (microJStep (a, st)) s ≤ 1 := by
  dsimp only [microJStep]
  refine ⟨validHistory_write_bind hfr hbi_fit (validHistory_pure w _ _),
    by rw [clientState_bind_write, clientState_pure],
    by rw [clientResult_bind_write, clientResult_pure],
    by rw [memCost_write_bind, memoryCost_pure]⟩

theorem microJStep_realizes :
    Realizes .exact microJStep (appendWords encMicroJArgs encMicroJState) encMicroJState
      MicroJStepSafe (fun _ _ ↦ 0) := by
  unfold microJStep
  realize
  all_goals
    rcases h with ⟨hcur, h1, hc1, hj1, hr⟩
    assumption

/-- One row of the micro-block lookup table for fixed `mask` and left endpoint `i`. -/
@[expose] def microIStep (x : MicroIArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let i := x.2
  let rowBase := a.maskBase + i * a.b
  Memory.write (rowBase + i) i
  let _ ← iterate microJStep ⟨a.mask, rowBase⟩ (a.b - 1 - i) ⟨i, a.b, a.b, i⟩
  pure (i + 1)

/-- Loop-iteration work budget for `microIStep`. -/
abbrev MicroIStepWork (x : MicroIArgs × ℕ) (_ : Memory.State) : ℕ :=
  x.1.b - 1 - x.2

/-- Word-width safety predicate for `microIStep`. -/
abbrev MicroIStepSafe (w : ℕ) (x : MicroIArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let i := x.2
  let rowBase := a.maskBase + i * a.b
  1 ≤ a.b ∧ i < a.b ∧ Fits w 1 ∧ Fits w (rowBase + a.b) ∧ Fits w (i + 1) ∧
    iterationSafe microJStep MicroJStepSafe w ⟨a.mask, rowBase⟩ (a.b - 1 - i) ⟨i, a.b, a.b, i⟩
      ⟨Function.update s.mem (rowBase + i) i, s.frontier⟩

theorem microIStepWork_eq (a : MicroIArgs) (i : ℕ) (s : Memory.State) :
    MicroIStepWork (a, i) s = a.b - 1 - i := rfl

theorem microIStepSafe_mk {w : ℕ} {a : MicroIArgs} {i : ℕ} {s : Memory.State}
    (hb : 1 ≤ a.b) (hi : i < a.b) (h1 : Fits w 1)
    (hrb : Fits w (a.maskBase + i * a.b + a.b)) (hi1 : Fits w (i + 1))
    (hiter : iterationSafe microJStep MicroJStepSafe w ⟨a.mask, a.maskBase + i * a.b⟩
      (a.b - 1 - i) ⟨i, a.b, a.b, i⟩
      ⟨Function.update s.mem (a.maskBase + i * a.b + i) i, s.frontier⟩) :
    MicroIStepSafe w (a, i) s :=
  ⟨hb, hi, h1, hrb, hi1, hiter⟩

theorem microIStep_exec {w : ℕ} {a : MicroIArgs} {i : ℕ} {s : Memory.State}
    (hfr : a.maskBase + i * a.b + i < s.frontier) (hi_fit : Fits w i)
    (hj_vh :
      let s0 : Memory.State := ⟨Function.update s.mem (a.maskBase + i * a.b + i) i, s.frontier⟩
      (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0
        (iterate microJStep ⟨a.mask, a.maskBase + i * a.b⟩ (a.b - 1 - i) ⟨i, a.b, a.b, i⟩))) :
    let s0 : Memory.State := ⟨Function.update s.mem (a.maskBase + i * a.b + i) i, s.frontier⟩
    let jProg := iterate microJStep ⟨a.mask, a.maskBase + i * a.b⟩ (a.b - 1 - i) ⟨i, a.b, a.b, i⟩
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (microIStep (a, i))) ∧
    (Memory.spec 0).clientState s (microIStep (a, i)) = (Memory.spec 0).clientState s0 jProg ∧
    (Memory.spec 0).clientResult s (microIStep (a, i)) = i + 1 ∧
    memoryCost (microIStep (a, i)) s = 1 + memoryCost jProg s0 := by
  dsimp only [microIStep]
  refine ⟨validHistory_write_bind hfr hi_fit
      (validHistory_bind_step hj_vh (validHistory_pure w _ _)),
    by rw [clientState_bind_write, clientState_bind (D := Memory.spec 0), clientState_pure],
    by rw [clientResult_bind_write, clientResult_bind (D := Memory.spec 0), clientResult_pure],
    by rw [memCost_write_bind, memoryCost_bind_eq, memoryCost_pure, Nat.add_zero]⟩

theorem microIStep_realizes :
    Realizes .exact microIStep (appendWords encMicroIArgs wordWords) wordWords
      MicroIStepSafe MicroIStepWork := by
  unfold microIStep
  realize [microJStep_realizes]
  all_goals
    rcases h with ⟨hb, hi, h1, hrb, hi1, hiter⟩
    first
      | assumption
      | exact hrb.of_le (by omega)
      | (refine iterationSafe_map hiter (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact hrb.of_le (by omega) | constructor))
      | omega

/-- Populates the complete `b × b` RMQ subtable for one micro-block bitmask `mask`. -/
@[expose] def microMaskStep (x : MicroMaskArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let mask := x.2
  let maskBase := a.bMicro + mask * a.bSq
  let _ ← iterate microIStep ⟨a.b, mask, maskBase⟩ a.b 0
  pure (mask + 1)

/-- Loop-iteration work budget for `microMaskStep`. -/
abbrev MicroMaskStepWork (x : MicroMaskArgs × ℕ) (s : Memory.State) : ℕ :=
  let a := x.1
  let mask := x.2
  iterationWork microIStep MicroIStepWork ⟨a.b, mask, a.bMicro + mask * a.bSq⟩ a.b 0 s

/-- Word-width safety predicate for `microMaskStep`. -/
abbrev MicroMaskStepSafe (w : ℕ) (x : MicroMaskArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let mask := x.2
  let maskBase := a.bMicro + mask * a.bSq
  Fits w 1 ∧ Fits w (mask + 1) ∧ Fits w maskBase ∧
    iterationSafe microIStep MicroIStepSafe w ⟨a.b, mask, maskBase⟩ a.b 0 s

theorem microMaskStepWork_eq (a : MicroMaskArgs) (mask : ℕ) (s : Memory.State) :
    MicroMaskStepWork (a, mask) s =
      iterationWork microIStep MicroIStepWork ⟨a.b, mask, a.bMicro + mask * a.bSq⟩ a.b 0 s := rfl

theorem microMaskStepSafe_mk {w : ℕ} {a : MicroMaskArgs} {mask : ℕ} {s : Memory.State}
    (h1 : Fits w 1) (hm1 : Fits w (mask + 1)) (hmb : Fits w (a.bMicro + mask * a.bSq))
    (hiter : iterationSafe microIStep MicroIStepSafe w ⟨a.b, mask, a.bMicro + mask * a.bSq⟩
      a.b 0 s) : MicroMaskStepSafe w (a, mask) s :=
  ⟨h1, hm1, hmb, hiter⟩

theorem microMaskStep_exec {w : ℕ} {a : MicroMaskArgs} {mask : ℕ} {s : Memory.State}
    (hi_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (iterate microIStep ⟨a.b, mask, a.bMicro + mask * a.bSq⟩ a.b 0))) :
    let iProg := iterate microIStep ⟨a.b, mask, a.bMicro + mask * a.bSq⟩ a.b 0
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (microMaskStep (a, mask))) ∧
    (Memory.spec 0).clientState s (microMaskStep (a, mask)) = (Memory.spec 0).clientState s iProg ∧
    (Memory.spec 0).clientResult s (microMaskStep (a, mask)) = mask + 1 ∧
    memoryCost (microMaskStep (a, mask)) s = memoryCost iProg s := by
  dsimp only [microMaskStep]
  refine ⟨validHistory_bind_step hi_vh (validHistory_pure w _ _),
    by rw [clientState_bind (D := Memory.spec 0), clientState_pure],
    by rw [clientResult_bind (D := Memory.spec 0), clientResult_pure],
    by rw [memoryCost_bind_eq, memoryCost_pure, Nat.add_zero]⟩

theorem microMaskStep_realizes :
    Realizes .exact microMaskStep (appendWords encMicroMaskArgs wordWords) wordWords
      MicroMaskStepSafe MicroMaskStepWork := by
  unfold microMaskStep
  realize [microIStep_realizes]
  all_goals
    rcases h with ⟨h1, hm1, hmb, hiter⟩
    first
      | assumption
      | (refine iterationSafe_map hiter (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact hmb.of_le (by omega) | constructor))
      | (dsimp only [MicroMaskStepWork]; exact iterationWork_le_of_eq fun _ _ ↦ rfl)

/-! ### Phase 4: Block Masks and Row 0 of Sparse Table -/

/-- Reads adjacent Euler depths to accumulate bit `t` of the micro-block `±1` bitmask. -/
@[expose] def blockBitStep (x : BlockBitArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let t := x.2.1
  let acc := x.2.2
  if a.blkStart + t + 1 < a.E then
    let d0 ← Memory.read (a.bEdepth + (a.blkStart + t))
    let d1 ← Memory.read (a.bEdepth + (a.blkStart + t + 1))
    let bit := if d1 = d0 + 1 then 1 else 0
    pure (t + 1, acc + (bit <<< t))
  else
    pure (t + 1, acc + (1 <<< t))

/-- Word-width safety predicate for `blockBitStep`. -/
abbrev BlockBitStepSafe (w : ℕ) (x : BlockBitArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := x.1
  let t := x.2.1
  let acc := x.2.2
  Fits w 1 ∧ Fits w (a.blkStart + t + 1) ∧ Fits w (a.bEdepth + (a.blkStart + t + 1)) ∧
    (a.blkStart + t + 1 < a.E → Fits w (s.mem (a.bEdepth + (a.blkStart + t)) + 1)) ∧
    Fits w (t + 1) ∧ Fits w (acc + (1 <<< t))

theorem blockBitStepSafe_mk {w : ℕ} {a : BlockBitArgs} {t acc : ℕ} {s : Memory.State}
    (h1 : Fits w 1) (hbt : Fits w (a.blkStart + t + 1))
    (hed : Fits w (a.bEdepth + (a.blkStart + t + 1)))
    (hd0 : a.blkStart + t + 1 < a.E → Fits w (s.mem (a.bEdepth + (a.blkStart + t)) + 1))
    (ht1 : Fits w (t + 1)) (hacc : Fits w (acc + (1 <<< t))) :
    BlockBitStepSafe w (a, (t, acc)) s :=
  ⟨h1, hbt, hed, hd0, ht1, hacc⟩

theorem blockBitStep_cost_le (a : BlockBitArgs) (t acc : ℕ) (s : Memory.State) :
    memoryCost (blockBitStep (a, (t, acc))) s ≤ 2 := by
  dsimp only [blockBitStep]
  exact memoryCost_ite_le (k := 2)
    (memoryCost_read_bind_le (k := 1) fun _ _ ↦
      memoryCost_read_bind_le (k := 0) fun _ _ ↦ by rw [memoryCost_pure])
    (by rw [memoryCost_pure]; omega)

theorem blockBitStep_lt_exec {w : ℕ} {a : BlockBitArgs} {t acc d0 d1 : ℕ} {s : Memory.State}
    (hlt : a.blkStart + t + 1 < a.E)
    (hd0 : s.mem (a.bEdepth + (a.blkStart + t)) = d0)
    (hd1 : s.mem (a.bEdepth + (a.blkStart + t + 1)) = d1)
    (hfr0 : a.bEdepth + (a.blkStart + t) < s.frontier)
    (hfr1 : a.bEdepth + (a.blkStart + t + 1) < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (blockBitStep (a, (t, acc)))) ∧
    (Memory.spec 0).clientState s (blockBitStep (a, (t, acc))) = s ∧
    (Memory.spec 0).clientResult s (blockBitStep (a, (t, acc))) =
      (t + 1, acc + ((if d1 = d0 + 1 then 1 else 0) <<< t)) := by
  dsimp only [blockBitStep]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
  refine ⟨validHistory_read_bind hfr0 (validHistory_read_bind hfr1 (validHistory_pure w _ _)),
    by rw [clientState_bind_read, clientState_bind_read, clientState_pure],
    by rw [clientResult_bind_read, hd0, clientResult_bind_read, hd1, clientResult_pure]⟩

theorem blockBitStep_ge_exec {w : ℕ} {a : BlockBitArgs} {t acc : ℕ} {s : Memory.State}
    (hge : ¬ a.blkStart + t + 1 < a.E) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (blockBitStep (a, (t, acc)))) ∧
    (Memory.spec 0).clientState s (blockBitStep (a, (t, acc))) = s ∧
    (Memory.spec 0).clientResult s (blockBitStep (a, (t, acc))) = (t + 1, acc + (1 <<< t)) := by
  dsimp only [blockBitStep]
  rw [ite_eq_right_iff.mpr fun h ↦ (hge h).elim]
  exact ⟨validHistory_pure w _ _, clientState_pure .., clientResult_pure ..⟩

theorem blockBitStep_realizes :
    Realizes .exact blockBitStep (appendWords encBlockBitArgs NatPairEnc) NatPairEnc
      BlockBitStepSafe (fun _ _ ↦ 0) := by
  unfold blockBitStep
  realize
  all_goals
    rcases h with ⟨h1, hbt, hed, hd0, ht1, hacc⟩
    first
      | assumption
      | exact hd0 ‹_›
      | exact hed.of_le (by omega)
      | (refine hacc.of_le ?_; simp only [Nat.shiftLeft_eq, Nat.zero_mul, Nat.add_zero];
          exact Nat.le_add_right _ _)

/-- Computes the bitmask of block `p`, writes `bMask[p]`, and records block `p`'s argmin in
row `0` of the sparse table. -/
@[expose] def blockInitStep (x : BlockInitArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let p := x.2
  let blkStart := p * a.b
  let res ← iterate blockBitStep ⟨a.E, a.bEdepth, blkStart⟩ (a.b - 1) (0, 0)
  let mask := res.2
  Memory.write (a.bMask + p) mask
  let lastOff := if blkStart + (a.b - 1) < a.E then a.b - 1 else a.E - 1 - blkStart
  let off ← Memory.read (a.bMicro + mask * a.bSq + lastOff)
  Memory.write (a.bSparse + p) (blkStart + off)
  pure (p + 1)

/-- Loop-iteration work budget for `blockInitStep`. -/
abbrev BlockInitStepWork (x : BlockInitArgs × ℕ) (_ : Memory.State) : ℕ :=
  x.1.b - 1

/-- Word-width safety predicate for `blockInitStep`. -/
abbrev BlockInitStepSafe (w : ℕ) (x : BlockInitArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let p := x.2
  let blkStart := p * a.b
  let res := (Memory.spec 0).clientResult s
    (iterate blockBitStep ⟨a.E, a.bEdepth, blkStart⟩ (a.b - 1) (0, 0))
  let mask := res.2
  let lastOff := if blkStart + (a.b - 1) < a.E then a.b - 1 else a.E - 1 - blkStart
  let off := s.mem (a.bMicro + mask * a.bSq + lastOff)
  1 ≤ a.b ∧ blkStart < a.E ∧ Fits w 1 ∧ Fits w a.E ∧ Fits w (blkStart + (a.b - 1)) ∧
    Fits w (a.bMask + p) ∧ Fits w (a.bMicro + mask * a.bSq + lastOff) ∧
    Fits w (a.bSparse + p) ∧ Fits w (blkStart + off) ∧ Fits w (p + 1) ∧
    a.bMask + p ≠ a.bMicro + mask * a.bSq + lastOff ∧
    iterationSafe blockBitStep BlockBitStepSafe w ⟨a.E, a.bEdepth, blkStart⟩ (a.b - 1) (0, 0) s ∧
    (Memory.spec 0).clientState s
      (iterate blockBitStep ⟨a.E, a.bEdepth, blkStart⟩ (a.b - 1) (0, 0)) = s

theorem blockInitStepWork_eq (a : BlockInitArgs) (p : ℕ) (s : Memory.State) :
    BlockInitStepWork (a, p) s = a.b - 1 := rfl

theorem blockInitStepSafe_mk {w : ℕ} {a : BlockInitArgs} {p mask lastOff off : ℕ}
    {s : Memory.State}
    (hres : (Memory.spec 0).clientResult s
      (iterate blockBitStep ⟨a.E, a.bEdepth, p * a.b⟩ (a.b - 1) (0, 0)) = (a.b - 1, mask))
    (hlast : (if p * a.b + (a.b - 1) < a.E then a.b - 1 else a.E - 1 - p * a.b) = lastOff)
    (hoff : s.mem (a.bMicro + mask * a.bSq + lastOff) = off)
    (hb : 1 ≤ a.b) (hblk : p * a.b < a.E) (h1 : Fits w 1) (hE : Fits w a.E)
    (hblkb : Fits w (p * a.b + (a.b - 1))) (hbm : Fits w (a.bMask + p))
    (hbmi : Fits w (a.bMicro + mask * a.bSq + lastOff)) (hbsp : Fits w (a.bSparse + p))
    (hboff : Fits w (p * a.b + off)) (hp1 : Fits w (p + 1))
    (hne : a.bMask + p ≠ a.bMicro + mask * a.bSq + lastOff)
    (hiter : iterationSafe blockBitStep BlockBitStepSafe w ⟨a.E, a.bEdepth, p * a.b⟩
      (a.b - 1) (0, 0) s)
    (hst : (Memory.spec 0).clientState s
      (iterate blockBitStep ⟨a.E, a.bEdepth, p * a.b⟩ (a.b - 1) (0, 0)) = s) :
    BlockInitStepSafe w (a, p) s := by
  dsimp only [BlockInitStepSafe]; rw [hres]; dsimp only; rw [hlast, hoff]
  exact ⟨hb, hblk, h1, hE, hblkb, hbm, hbmi, hbsp, hboff, hp1, hne, hiter, hst⟩

theorem blockInitStep_exec {w : ℕ} {a : BlockInitArgs} {p mask lastOff off : ℕ}
    {s : Memory.State}
    (hbit_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (iterate blockBitStep ⟨a.E, a.bEdepth, p * a.b⟩ (a.b - 1) (0, 0))))
    (hbit_st : (Memory.spec 0).clientState s
      (iterate blockBitStep ⟨a.E, a.bEdepth, p * a.b⟩ (a.b - 1) (0, 0)) = s)
    (hbit_res : (Memory.spec 0).clientResult s
      (iterate blockBitStep ⟨a.E, a.bEdepth, p * a.b⟩ (a.b - 1) (0, 0)) = (a.b - 1, mask))
    (hlast : (if p * a.b + (a.b - 1) < a.E then a.b - 1 else a.E - 1 - p * a.b) = lastOff)
    (hoff : s.mem (a.bMicro + mask * a.bSq + lastOff) = off)
    (hne : a.bMicro + mask * a.bSq + lastOff ≠ a.bMask + p)
    (hfr_m : a.bMask + p < s.frontier) (hmask_fit : Fits w mask)
    (hfr_mi : a.bMicro + mask * a.bSq + lastOff < s.frontier)
    (hfr_sp : a.bSparse + p < s.frontier) (hcand_fit : Fits w (p * a.b + off)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (blockInitStep (a, p))) ∧
    (Memory.spec 0).clientState s (blockInitStep (a, p)) =
      ⟨Function.update (Function.update s.mem (a.bMask + p) mask)
        (a.bSparse + p) (p * a.b + off), s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (blockInitStep (a, p)) = p + 1 ∧
    memoryCost (blockInitStep (a, p)) s =
      memoryCost (iterate blockBitStep ⟨a.E, a.bEdepth, p * a.b⟩ (a.b - 1) (0, 0)) s + 3 := by
  dsimp only [blockInitStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_bind_step hbit_vh ?_
    rw [hbit_st, hbit_res]; dsimp only; rw [hlast]
    refine validHistory_write_bind hfr_m hmask_fit ?_
    refine validHistory_read_bind (by dsimp only; exact hfr_mi) ?_
    dsimp only; rw [Function.update_of_ne hne, hoff]
    exact validHistory_write_bind (by dsimp only; exact hfr_sp) hcand_fit (validHistory_pure w _ _)
  · rw [clientState_bind (D := Memory.spec 0), hbit_st, hbit_res, clientState_bind_write]
    dsimp only; rw [hlast, clientState_bind_read]; dsimp only
    rw [Function.update_of_ne hne, hoff, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind (D := Memory.spec 0), hbit_st, hbit_res, clientResult_bind_write,
      clientResult_bind_read, clientResult_bind_write, clientResult_pure]
  · rw [memoryCost_bind_eq, hbit_st, hbit_res, memCost_write_bind, memCost_read_bind,
      memCost_write_bind, memoryCost_pure]

theorem blockInitStep_realizes :
    Realizes .exact blockInitStep (appendWords encBlockInitArgs wordWords) wordWords
      BlockInitStepSafe BlockInitStepWork := by
  unfold blockInitStep
  realize [blockBitStep_realizes]
  all_goals
    rcases h with ⟨hb, hblk, h1, hE, hblkb, hbm, hbmi, hbsp, hboff, hp1, hne, hiter, hst⟩
    first
      | assumption
      | (rw [hst, Function.update_of_ne hne.symm]; exact hboff)
      | (split_ifs at hbmi hboff hne <;> first | exact hbmi | omega)
      | (refine iterationSafe_map hiter (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact hblkb.of_le (by omega) | constructor))
      | (dsimp only [BlockInitStepWork]; exact iterationWork_zero_le fun _ _ ↦ rfl)

/-! ### Phase 5: Sparse Table over Block Minima -/

/-- Combines two adjacent `2^j`-block argmins from row `j` to fill column `i` of row `j + 1`. -/
@[expose] def sparseColStep (x : SparseColArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let i := x.2
  let c1 ← Memory.read (a.prevRow + i)
  let c2 ← Memory.read (a.prevRow + i + a.half)
  let d1 ← Memory.read (a.bEdepth + c1)
  let d2 ← Memory.read (a.bEdepth + c2)
  let best := if d1 ≤ d2 then c1 else c2
  Memory.write (a.curRow + i) best
  pure (i + 1)

/-- Word-width safety predicate for `sparseColStep`. -/
abbrev SparseColStepSafe (w : ℕ) (x : SparseColArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let i := x.2
  let c1 := s.mem (a.prevRow + i)
  let c2 := s.mem (a.prevRow + i + a.half)
  Fits w 1 ∧ Fits w (a.prevRow + i + a.half) ∧ Fits w (a.bEdepth + c1) ∧
    Fits w (a.bEdepth + c2) ∧ Fits w (a.curRow + i) ∧ Fits w (i + 1)

theorem sparseColStepSafe_mk {w : ℕ} {a : SparseColArgs} {i c1 c2 : ℕ} {s : Memory.State}
    (hc1 : s.mem (a.prevRow + i) = c1) (hc2 : s.mem (a.prevRow + i + a.half) = c2)
    (h1 : Fits w 1) (hp : Fits w (a.prevRow + i + a.half)) (hd1 : Fits w (a.bEdepth + c1))
    (hd2 : Fits w (a.bEdepth + c2)) (hc : Fits w (a.curRow + i)) (hi1 : Fits w (i + 1)) :
    SparseColStepSafe w (a, i) s := by
  dsimp only [SparseColStepSafe]; rw [hc1, hc2]; exact ⟨h1, hp, hd1, hd2, hc, hi1⟩

theorem sparseColStep_exec {w : ℕ} {a : SparseColArgs} {i c1 c2 d1 d2 : ℕ} {s : Memory.State}
    (hc1 : s.mem (a.prevRow + i) = c1) (hc2 : s.mem (a.prevRow + i + a.half) = c2)
    (hd1 : s.mem (a.bEdepth + c1) = d1) (hd2 : s.mem (a.bEdepth + c2) = d2)
    (hfr1 : a.prevRow + i < s.frontier) (hfr2 : a.prevRow + i + a.half < s.frontier)
    (hfr3 : a.bEdepth + c1 < s.frontier) (hfr4 : a.bEdepth + c2 < s.frontier)
    (hfr5 : a.curRow + i < s.frontier) (hbest_fit : Fits w (if d1 ≤ d2 then c1 else c2)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (sparseColStep (a, i))) ∧
    (Memory.spec 0).clientState s (sparseColStep (a, i)) =
      ⟨Function.update s.mem (a.curRow + i) (if d1 ≤ d2 then c1 else c2), s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (sparseColStep (a, i)) = i + 1 ∧
    memoryCost (sparseColStep (a, i)) s ≤ 5 := by
  dsimp only [sparseColStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hfr1 ?_; rw [hc1]
    refine validHistory_read_bind hfr2 ?_; rw [hc2]
    refine validHistory_read_bind hfr3 ?_; rw [hd1]
    refine validHistory_read_bind hfr4 ?_; rw [hd2]
    exact validHistory_write_bind hfr5 hbest_fit (validHistory_pure w _ _)
  · rw [clientState_bind_read, hc1, clientState_bind_read, hc2, clientState_bind_read, hd1,
      clientState_bind_read, hd2, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientResult_bind_read, clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, memCost_read_bind, memCost_read_bind, memCost_read_bind,
      memCost_write_bind, memoryCost_pure]

theorem sparseColStep_realizes :
    Realizes .exact sparseColStep (appendWords encSparseColArgs wordWords) wordWords
      SparseColStepSafe (fun _ _ ↦ 0) := by
  unfold sparseColStep
  realize
  all_goals
    rcases h with ⟨h1, hp, hd1, hd2, hc, hi1⟩
    first | assumption | exact hp.of_le (by omega)

/-- Builds row `j + 1` of the sparse table from row `j` by iterating `sparseColStep`. -/
@[expose] def sparseRowStep (x : SparseRowArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let j := x.2
  let half := 1 <<< j
  let span := half + half
  let cnt := a.B + 1 - span
  let prevRow := a.bSparse + j * a.B
  let curRow := a.bSparse + (j + 1) * a.B
  let _ ← iterate sparseColStep ⟨half, prevRow, curRow, a.bEdepth⟩ cnt 0
  pure (j + 1)

/-- Loop-iteration work budget for `sparseRowStep`. -/
abbrev SparseRowStepWork (x : SparseRowArgs × ℕ) (_ : Memory.State) : ℕ :=
  let half := 1 <<< x.2
  x.1.B + 1 - (half + half)

/-- Word-width safety predicate for `sparseRowStep`. -/
abbrev SparseRowStepSafe (w : ℕ) (x : SparseRowArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let j := x.2
  let half := 1 <<< j
  let span := half + half
  let cnt := a.B + 1 - span
  let prevRow := a.bSparse + j * a.B
  let curRow := a.bSparse + (j + 1) * a.B
  span ≤ a.B + 1 ∧ Fits w 1 ∧ Fits w (j + 1) ∧ Fits w (a.B + 1) ∧
    Fits w curRow ∧
    iterationSafe sparseColStep SparseColStepSafe w ⟨half, prevRow, curRow, a.bEdepth⟩ cnt 0 s

theorem sparseRowStepWork_eq (a : SparseRowArgs) (j : ℕ) (s : Memory.State) :
    SparseRowStepWork (a, j) s = a.B + 1 - ((1 <<< j) + (1 <<< j)) := rfl

theorem sparseRowStepSafe_mk {w : ℕ} {a : SparseRowArgs} {j span : ℕ} {s : Memory.State}
    (hspan : (1 <<< j) + (1 <<< j) = span) (hsp : span ≤ a.B + 1) (h1 : Fits w 1)
    (hj1 : Fits w (j + 1)) (hB1 : Fits w (a.B + 1)) (hcr : Fits w (a.bSparse + (j + 1) * a.B))
    (hiter : iterationSafe sparseColStep SparseColStepSafe w
      ⟨1 <<< j, a.bSparse + j * a.B, a.bSparse + (j + 1) * a.B, a.bEdepth⟩ (a.B + 1 - span) 0 s) :
    SparseRowStepSafe w (a, j) s := by
  dsimp only [SparseRowStepSafe]; rw [hspan]; exact ⟨hsp, h1, hj1, hB1, hcr, hiter⟩

theorem sparseRowStep_exec {w : ℕ} {a : SparseRowArgs} {j span : ℕ} {s : Memory.State}
    (hspan : (1 <<< j) + (1 <<< j) = span)
    (hc_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (iterate sparseColStep ⟨1 <<< j, a.bSparse + j * a.B, a.bSparse + (j + 1) * a.B, a.bEdepth⟩
        (a.B + 1 - span) 0))) :
    let cProg := iterate sparseColStep
      ⟨1 <<< j, a.bSparse + j * a.B, a.bSparse + (j + 1) * a.B, a.bEdepth⟩ (a.B + 1 - span) 0
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (sparseRowStep (a, j))) ∧
    (Memory.spec 0).clientState s (sparseRowStep (a, j)) = (Memory.spec 0).clientState s cProg ∧
    (Memory.spec 0).clientResult s (sparseRowStep (a, j)) = j + 1 ∧
    memoryCost (sparseRowStep (a, j)) s = memoryCost cProg s := by
  dsimp only [sparseRowStep]; rw [hspan]
  refine ⟨validHistory_bind_step hc_vh (validHistory_pure w _ _),
    by rw [clientState_bind (D := Memory.spec 0), clientState_pure],
    by rw [clientResult_bind (D := Memory.spec 0), clientResult_pure],
    by rw [memoryCost_bind_eq, memoryCost_pure, Nat.add_zero]⟩

theorem sparseRowStep_realizes :
    Realizes .exact sparseRowStep (appendWords encSparseRowArgs wordWords) wordWords
      SparseRowStepSafe SparseRowStepWork := by
  unfold sparseRowStep
  realize [sparseColStep_realizes]
  all_goals
    rcases h with ⟨hsp, h1, hj1, hB1, hcr, hiter⟩
    have hpow_pos : 0 < 1 <<< d.2 := by simp [Nat.shiftLeft_eq]
    have hprev_le : d.2 * d.1.B ≤ (d.2 + 1) * d.1.B := Nat.mul_le_mul_right _ (by omega)
    first
      | assumption
      | (refine iterationSafe_map hiter (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact hj1.of_le (by omega) |
            exact hB1.of_le (by omega) | exact hcr.of_le (by omega) | constructor))

/-! ### Header Writer and Combined `O(n)` Preprocessing Drivers -/

/-- Writes the 16-word preprocessed-tree header at `a.base` and returns `a.base`. -/
@[expose] def headerWriteProg (a : HeaderWriteArgs) : Memory.Prog ℕ := do
  let base := a.base
  Memory.write base a.n
  Memory.write (base + 1) a.s
  Memory.write (base + 2) a.E
  Memory.write (base + 3) a.b
  Memory.write (base + 4) a.B
  Memory.write (base + 5) a.bSq
  Memory.write (base + 6) a.bSparse
  Memory.write (base + 7) a.bMicro
  Memory.write (base + 8) a.bScratch
  Memory.write (base + 9) (base + 16)
  Memory.write (base + 10) (base + 16 + 2 * a.n)
  Memory.write (base + 11) (base + 16 + 4 * a.n)
  Memory.write (base + 12) (base + 16 + 5 * a.n)
  Memory.write (base + 13) (base + 16 + 6 * a.n)
  Memory.write (base + 14) (base + 16 + 8 * a.n + 1)
  Memory.write (base + 15) a.wsEnd
  pure base

/-- Word-width safety predicate for `headerWriteProg`. -/
abbrev HeaderWriteSafe (w : ℕ) (a : HeaderWriteArgs) (_ : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (a.base + 16 + 8 * a.n + 1)

theorem headerWriteProg_realizes :
    Realizes .exact headerWriteProg encHeaderWriteArgs wordWords
      HeaderWriteSafe (fun _ _ ↦ 0) := by
  unfold headerWriteProg
  realize
  all_goals
    rcases h with ⟨h16, hfr⟩
    first | exact h16.of_le (by omega) | exact hfr.of_le (by omega)

/-- Memory state obtained from `m` by writing the 16-word preprocessed-tree header at `a.base`. -/
@[expose] def headerWriteMem (m : ℕ → ℕ) (a : HeaderWriteArgs) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update m a.base a.n)
        (a.base + 1) a.s) (a.base + 2) a.E) (a.base + 3) a.b) (a.base + 4) a.B)
        (a.base + 5) a.bSq) (a.base + 6) a.bSparse) (a.base + 7) a.bMicro)
        (a.base + 8) a.bScratch) (a.base + 9) (a.base + 16))
        (a.base + 10) (a.base + 16 + 2 * a.n)) (a.base + 11) (a.base + 16 + 4 * a.n))
        (a.base + 12) (a.base + 16 + 5 * a.n)) (a.base + 13) (a.base + 16 + 6 * a.n))
        (a.base + 14) (a.base + 16 + 8 * a.n + 1)) (a.base + 15) a.wsEnd

theorem headerWriteMem_other {m : ℕ → ℕ} {a : HeaderWriteArgs} {x : ℕ}
    (hx : x < a.base ∨ a.base + 16 ≤ x) : headerWriteMem m a x = m x := by
  unfold headerWriteMem
  iterate 16 rw [Function.update_of_ne (by rcases hx with h | h <;> omega)]

theorem headerWriteMem_reads {m : ℕ → ℕ} {a : HeaderWriteArgs} :
    let m' := headerWriteMem m a
    m' a.base = a.n ∧ m' (a.base + 1) = a.s ∧ m' (a.base + 2) = a.E ∧
    m' (a.base + 3) = a.b ∧ m' (a.base + 4) = a.B ∧ m' (a.base + 5) = a.bSq ∧
    m' (a.base + 6) = a.bSparse ∧ m' (a.base + 7) = a.bMicro ∧ m' (a.base + 8) = a.bScratch ∧
    m' (a.base + 9) = a.base + 16 ∧ m' (a.base + 10) = a.base + 16 + 2 * a.n ∧
    m' (a.base + 11) = a.base + 16 + 4 * a.n ∧ m' (a.base + 12) = a.base + 16 + 5 * a.n ∧
    m' (a.base + 13) = a.base + 16 + 6 * a.n ∧ m' (a.base + 14) = a.base + 16 + 8 * a.n + 1 ∧
    m' (a.base + 15) = a.wsEnd := by
  dsimp only [headerWriteMem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    repeat rw [Function.update_of_ne (by omega)]
    rw [Function.update_self]

theorem headerWriteProg_spec {w : ℕ} (a : HeaderWriteArgs) (s : Memory.State)
    (hfr : a.base + 16 ≤ s.frontier) (hfit : Fits w s.frontier)
    (h1 : a.n ≤ s.frontier) (h2 : a.s ≤ s.frontier) (h3 : a.E ≤ s.frontier)
    (h4 : a.b ≤ s.frontier) (h5 : a.B ≤ s.frontier) (h6 : a.bSq ≤ s.frontier)
    (h7 : a.bSparse ≤ s.frontier) (h8 : a.bMicro ≤ s.frontier) (h9 : a.bScratch ≤ s.frontier)
    (h10 : a.base + 16 + 8 * a.n + 1 ≤ s.frontier) (h11 : a.wsEnd ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (headerWriteProg a)) ∧
    memoryCost (headerWriteProg a) s = 16 ∧
    (Memory.spec 0).clientResult s (headerWriteProg a) = a.base ∧
    (Memory.spec 0).clientState s (headerWriteProg a) = ⟨headerWriteMem s.mem a, s.frontier⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [headerWriteProg]
    iterate 16
      refine validHistory_write_bind (by (try dsimp only); omega) (hfit.of_le (by omega)) ?_
    exact validHistory_pure w _ _
  · dsimp only [headerWriteProg]
    simp only [memoryCost_bind_eq, memoryCost_write, memoryCost_pure]
  · dsimp only [headerWriteProg]
    iterate 16 rw [clientResult_bind_write]
    rw [clientResult_pure]
  · dsimp only [headerWriteProg, headerWriteMem]
    iterate 16 rw [clientState_bind_write]
    rw [clientState_pure]

/-- Phase 3+4+5 driver: allocates RMQ + scratch block, builds micro/mask/sparse tables,
and writes the 16-word data-structure header at `base`. -/
@[expose] def rmqBuildProg (a : RmqBuildArgs) : Memory.Prog ℕ := do
  let base := a.base
  let bEdepth := base + 16 + 2 * a.n
  let bMask := base + 16 + 8 * a.n + 1
  let numMasks := 1 <<< (a.b - 1)
  let bSq := a.b * a.b
  let sparseSize := a.B * (a.maxLog + 1)
  let microSize := numMasks * bSq
  let base2 ← Memory.alloc (sparseSize + microSize + 11 * a.n + 2)
  let bSparse := base2
  let bMicro := base2 + sparseSize
  let bScratch := bMicro + microSize
  let wsEnd := bScratch + 11 * a.n + 2
  let _ ← iterate microMaskStep ⟨a.b, bSq, bMicro⟩ numMasks 0
  let _ ← iterate blockInitStep ⟨a.E, a.b, bSq, bEdepth, bMask, bMicro, bSparse⟩ a.B 0
  let _ ← iterate sparseRowStep ⟨a.B, bSparse, bEdepth⟩ a.maxLog 0
  headerWriteProg ⟨base, a.n, a.s, a.E, a.b, a.B, bSq, bSparse, bMicro, bScratch, wsEnd⟩

/-- Loop-iteration work budget for `rmqBuildProg`. -/
abbrev RmqBuildWork (a : RmqBuildArgs) (s_lg : Memory.State) : ℕ :=
  let bEdepth := a.base + 16 + 2 * a.n
  let bMask := a.base + 16 + 8 * a.n + 1
  let numMasks := 1 <<< (a.b - 1)
  let bSq := a.b * a.b
  let sparseSize := a.B * (a.maxLog + 1)
  let microSize := numMasks * bSq
  let base2 := s_lg.frontier
  let s_alloc2 : Memory.State :=
    ⟨clear s_lg.mem base2 (sparseSize + microSize + 11 * a.n + 2),
      base2 + (sparseSize + microSize + 11 * a.n + 2)⟩
  let bSparse := base2
  let bMicro := base2 + sparseSize
  let s_micro := (Memory.spec 0).clientState s_alloc2
    (iterate microMaskStep ⟨a.b, bSq, bMicro⟩ numMasks 0)
  let s_blk := (Memory.spec 0).clientState s_micro
    (iterate blockInitStep ⟨a.E, a.b, bSq, bEdepth, bMask, bMicro, bSparse⟩ a.B 0)
  iterationWork microMaskStep MicroMaskStepWork ⟨a.b, bSq, bMicro⟩ numMasks 0 s_alloc2 +
    iterationWork blockInitStep BlockInitStepWork
      ⟨a.E, a.b, bSq, bEdepth, bMask, bMicro, bSparse⟩ a.B 0 s_micro +
    iterationWork sparseRowStep SparseRowStepWork ⟨a.B, bSparse, bEdepth⟩ a.maxLog 0 s_blk

/-- Word-width safety predicate for `rmqBuildProg`. -/
abbrev RmqBuildSafe (w : ℕ) (a : RmqBuildArgs) (s_lg : Memory.State) : Prop :=
  let bEdepth := a.base + 16 + 2 * a.n
  let bMask := a.base + 16 + 8 * a.n + 1
  let numMasks := 1 <<< (a.b - 1)
  let bSq := a.b * a.b
  let sparseSize := a.B * (a.maxLog + 1)
  let microSize := numMasks * bSq
  let base2 := s_lg.frontier
  let s_alloc2 : Memory.State :=
    ⟨clear s_lg.mem base2 (sparseSize + microSize + 11 * a.n + 2),
      base2 + (sparseSize + microSize + 11 * a.n + 2)⟩
  let bSparse := base2
  let bMicro := base2 + sparseSize
  let s_micro := (Memory.spec 0).clientState s_alloc2
    (iterate microMaskStep ⟨a.b, bSq, bMicro⟩ numMasks 0)
  let s_blk := (Memory.spec 0).clientState s_micro
    (iterate blockInitStep ⟨a.E, a.b, bSq, bEdepth, bMask, bMicro, bSparse⟩ a.B 0)
  1 ≤ a.b ∧ 1 ≤ a.B ∧ Fits w 16 ∧ Fits w a.b ∧ Fits w (a.base + 16 + 8 * a.n + 1) ∧
    Fits w (base2 + (sparseSize + microSize + 11 * a.n + 2)) ∧
    Fits w numMasks ∧ Fits w bSq ∧
    iterationSafe microMaskStep MicroMaskStepSafe w ⟨a.b, bSq, bMicro⟩ numMasks 0 s_alloc2 ∧
    iterationSafe blockInitStep BlockInitStepSafe w
      ⟨a.E, a.b, bSq, bEdepth, bMask, bMicro, bSparse⟩ a.B 0 s_micro ∧
    iterationSafe sparseRowStep SparseRowStepSafe w ⟨a.B, bSparse, bEdepth⟩ a.maxLog 0 s_blk

theorem rmqBuildWork_eq {a : RmqBuildArgs} {s_lg s_micro s_blk : Memory.State} {numMasks : ℕ}
    (hnm : 1 <<< (a.b - 1) = numMasks)
    (hs_micro :
      let sparseSize := a.B * (a.maxLog + 1)
      let microSize := numMasks * (a.b * a.b)
      let s_alloc2 : Memory.State :=
        ⟨clear s_lg.mem s_lg.frontier (sparseSize + microSize + 11 * a.n + 2),
          s_lg.frontier + (sparseSize + microSize + 11 * a.n + 2)⟩
      s_micro = (Memory.spec 0).clientState s_alloc2
        (iterate microMaskStep ⟨a.b, a.b * a.b, s_lg.frontier + sparseSize⟩ numMasks 0))
    (hs_blk :
      let sparseSize := a.B * (a.maxLog + 1)
      s_blk = (Memory.spec 0).clientState s_micro
        (iterate blockInitStep ⟨a.E, a.b, a.b * a.b, a.base + 16 + 2 * a.n,
          a.base + 16 + 8 * a.n + 1, s_lg.frontier + sparseSize, s_lg.frontier⟩ a.B 0)) :
    let sparseSize := a.B * (a.maxLog + 1)
    let microSize := numMasks * (a.b * a.b)
    let s_alloc2 : Memory.State :=
      ⟨clear s_lg.mem s_lg.frontier (sparseSize + microSize + 11 * a.n + 2),
        s_lg.frontier + (sparseSize + microSize + 11 * a.n + 2)⟩
    RmqBuildWork a s_lg =
      iterationWork microMaskStep MicroMaskStepWork
        ⟨a.b, a.b * a.b, s_lg.frontier + sparseSize⟩ numMasks 0 s_alloc2 +
      iterationWork blockInitStep BlockInitStepWork
        ⟨a.E, a.b, a.b * a.b, a.base + 16 + 2 * a.n, a.base + 16 + 8 * a.n + 1,
          s_lg.frontier + sparseSize, s_lg.frontier⟩ a.B 0 s_micro +
      iterationWork sparseRowStep SparseRowStepWork
        ⟨a.B, s_lg.frontier, a.base + 16 + 2 * a.n⟩ a.maxLog 0 s_blk := by
  dsimp only [RmqBuildWork]; rw [hnm, ← hs_micro, ← hs_blk]

theorem rmqBuildSafe_mk {w : ℕ} {a : RmqBuildArgs} {s_lg s_micro s_blk : Memory.State}
    {numMasks : ℕ} (hnm : 1 <<< (a.b - 1) = numMasks)
    (hs_micro :
      let sparseSize := a.B * (a.maxLog + 1)
      let microSize := numMasks * (a.b * a.b)
      let s_alloc2 : Memory.State :=
        ⟨clear s_lg.mem s_lg.frontier (sparseSize + microSize + 11 * a.n + 2),
          s_lg.frontier + (sparseSize + microSize + 11 * a.n + 2)⟩
      s_micro = (Memory.spec 0).clientState s_alloc2
        (iterate microMaskStep ⟨a.b, a.b * a.b, s_lg.frontier + sparseSize⟩ numMasks 0))
    (hs_blk :
      let sparseSize := a.B * (a.maxLog + 1)
      s_blk = (Memory.spec 0).clientState s_micro
        (iterate blockInitStep ⟨a.E, a.b, a.b * a.b, a.base + 16 + 2 * a.n,
          a.base + 16 + 8 * a.n + 1, s_lg.frontier + sparseSize, s_lg.frontier⟩ a.B 0))
    (hb : 1 ≤ a.b) (hB : 1 ≤ a.B) (h16 : Fits w 16) (hwb : Fits w a.b)
    (hfr1 : Fits w (a.base + 16 + 8 * a.n + 1))
    (hfr2 : Fits w (s_lg.frontier +
      (a.B * (a.maxLog + 1) + numMasks * (a.b * a.b) + 11 * a.n + 2)))
    (hfnm : Fits w numMasks) (hbsq : Fits w (a.b * a.b))
    (hmicro :
      let sparseSize := a.B * (a.maxLog + 1)
      let microSize := numMasks * (a.b * a.b)
      let s_alloc2 : Memory.State :=
        ⟨clear s_lg.mem s_lg.frontier (sparseSize + microSize + 11 * a.n + 2),
          s_lg.frontier + (sparseSize + microSize + 11 * a.n + 2)⟩
      iterationSafe microMaskStep MicroMaskStepSafe w
        ⟨a.b, a.b * a.b, s_lg.frontier + sparseSize⟩ numMasks 0 s_alloc2)
    (hblk : iterationSafe blockInitStep BlockInitStepSafe w
      ⟨a.E, a.b, a.b * a.b, a.base + 16 + 2 * a.n, a.base + 16 + 8 * a.n + 1,
        s_lg.frontier + a.B * (a.maxLog + 1), s_lg.frontier⟩ a.B 0 s_micro)
    (hsp : iterationSafe sparseRowStep SparseRowStepSafe w
      ⟨a.B, s_lg.frontier, a.base + 16 + 2 * a.n⟩ a.maxLog 0 s_blk) :
    RmqBuildSafe w a s_lg := by
  dsimp only [RmqBuildSafe]; rw [hnm, ← hs_micro, ← hs_blk]
  exact ⟨hb, hB, h16, hwb, hfr1, hfr2, hfnm, hbsq, hmicro, hblk, hsp⟩

theorem rmqBuildProg_exec {w : ℕ} {a : RmqBuildArgs} {s_lg s_micro s_blk s_sp : Memory.State}
    {numMasks : ℕ} (hnm : 1 <<< (a.b - 1) = numMasks)
    (hs_micro :
      let sparseSize := a.B * (a.maxLog + 1)
      let microSize := numMasks * (a.b * a.b)
      let s_alloc2 : Memory.State :=
        ⟨clear s_lg.mem s_lg.frontier (sparseSize + microSize + 11 * a.n + 2),
          s_lg.frontier + (sparseSize + microSize + 11 * a.n + 2)⟩
      s_micro = (Memory.spec 0).clientState s_alloc2
        (iterate microMaskStep ⟨a.b, a.b * a.b, s_lg.frontier + sparseSize⟩ numMasks 0))
    (hs_blk :
      let sparseSize := a.B * (a.maxLog + 1)
      s_blk = (Memory.spec 0).clientState s_micro
        (iterate blockInitStep ⟨a.E, a.b, a.b * a.b, a.base + 16 + 2 * a.n,
          a.base + 16 + 8 * a.n + 1, s_lg.frontier + sparseSize, s_lg.frontier⟩ a.B 0))
    (hs_sp : s_sp = (Memory.spec 0).clientState s_blk
      (iterate sparseRowStep ⟨a.B, s_lg.frontier, a.base + 16 + 2 * a.n⟩ a.maxLog 0))
    (hfit_alloc : Fits w (s_lg.frontier +
      (a.B * (a.maxLog + 1) + numMasks * (a.b * a.b) + 11 * a.n + 2)))
    (hm_vh :
      let sparseSize := a.B * (a.maxLog + 1)
      let microSize := numMasks * (a.b * a.b)
      let s_alloc2 : Memory.State :=
        ⟨clear s_lg.mem s_lg.frontier (sparseSize + microSize + 11 * a.n + 2),
          s_lg.frontier + (sparseSize + microSize + 11 * a.n + 2)⟩
      (Memory.spec w).ValidHistory s_alloc2 ((Memory.spec w).clientHistory s_alloc2
        (iterate microMaskStep ⟨a.b, a.b * a.b, s_lg.frontier + sparseSize⟩ numMasks 0)))
    (hblk_vh : (Memory.spec w).ValidHistory s_micro ((Memory.spec w).clientHistory s_micro
      (iterate blockInitStep ⟨a.E, a.b, a.b * a.b, a.base + 16 + 2 * a.n,
        a.base + 16 + 8 * a.n + 1, s_lg.frontier + a.B * (a.maxLog + 1), s_lg.frontier⟩ a.B 0)))
    (hsp_vh : (Memory.spec w).ValidHistory s_blk ((Memory.spec w).clientHistory s_blk
      (iterate sparseRowStep ⟨a.B, s_lg.frontier, a.base + 16 + 2 * a.n⟩ a.maxLog 0)))
    (hhdr_vh :
      let sparseSize := a.B * (a.maxLog + 1)
      let microSize := numMasks * (a.b * a.b)
      let bMicro := s_lg.frontier + sparseSize
      let bScratch := bMicro + microSize
      let hArgs : HeaderWriteArgs :=
        ⟨a.base, a.n, a.s, a.E, a.b, a.B, a.b * a.b, s_lg.frontier, bMicro, bScratch,
          bScratch + 11 * a.n + 2⟩
      (Memory.spec w).ValidHistory s_sp ((Memory.spec w).clientHistory s_sp
        (headerWriteProg hArgs))) :
    let sparseSize := a.B * (a.maxLog + 1)
    let microSize := numMasks * (a.b * a.b)
    let s_alloc2 : Memory.State :=
      ⟨clear s_lg.mem s_lg.frontier (sparseSize + microSize + 11 * a.n + 2),
        s_lg.frontier + (sparseSize + microSize + 11 * a.n + 2)⟩
    let bMicro := s_lg.frontier + sparseSize
    let bScratch := bMicro + microSize
    let hArgs : HeaderWriteArgs :=
      ⟨a.base, a.n, a.s, a.E, a.b, a.B, a.b * a.b, s_lg.frontier, bMicro, bScratch,
        bScratch + 11 * a.n + 2⟩
    (Memory.spec w).ValidHistory s_lg ((Memory.spec w).clientHistory s_lg (rmqBuildProg a)) ∧
    (Memory.spec 0).clientState s_lg (rmqBuildProg a) =
      (Memory.spec 0).clientState s_sp (headerWriteProg hArgs) ∧
    (Memory.spec 0).clientResult s_lg (rmqBuildProg a) =
      (Memory.spec 0).clientResult s_sp (headerWriteProg hArgs) ∧
    memoryCost (rmqBuildProg a) s_lg =
      (sparseSize + microSize + 11 * a.n + 2 + 1) +
      memoryCost (iterate microMaskStep ⟨a.b, a.b * a.b, bMicro⟩ numMasks 0) s_alloc2 +
      memoryCost (iterate blockInitStep ⟨a.E, a.b, a.b * a.b, a.base + 16 + 2 * a.n,
        a.base + 16 + 8 * a.n + 1, bMicro, s_lg.frontier⟩ a.B 0) s_micro +
      memoryCost (iterate sparseRowStep ⟨a.B, s_lg.frontier, a.base + 16 + 2 * a.n⟩
        a.maxLog 0) s_blk +
      memoryCost (headerWriteProg hArgs) s_sp := by
  dsimp only [rmqBuildProg]; rw [hnm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_bind_step (validHistory_alloc_step hfit_alloc) ?_
    rw [clientResult_alloc, clientState_alloc]
    refine validHistory_bind_step hm_vh ?_; rw [← hs_micro]
    refine validHistory_bind_step hblk_vh ?_; rw [← hs_blk]
    refine validHistory_bind_step hsp_vh ?_; rw [← hs_sp]
    exact hhdr_vh
  · rw [clientState_bind (D := Memory.spec 0), clientResult_alloc, clientState_alloc,
      clientState_bind (D := Memory.spec 0), ← hs_micro,
      clientState_bind (D := Memory.spec 0), ← hs_blk,
      clientState_bind (D := Memory.spec 0), ← hs_sp]
  · rw [clientResult_bind (D := Memory.spec 0), clientResult_alloc, clientState_alloc,
      clientResult_bind (D := Memory.spec 0), ← hs_micro,
      clientResult_bind (D := Memory.spec 0), ← hs_blk,
      clientResult_bind (D := Memory.spec 0), ← hs_sp]
  · rw [memoryCost_bind_eq, memoryCost_alloc, clientResult_alloc, clientState_alloc,
      memoryCost_bind_eq, ← hs_micro, memoryCost_bind_eq, ← hs_blk,
      memoryCost_bind_eq, ← hs_sp]; omega

theorem rmqBuildProg_realizes :
    Realizes .exact rmqBuildProg encRmqBuildArgs wordWords RmqBuildSafe RmqBuildWork := by
  unfold rmqBuildProg
  realize [microMaskStep_realizes, blockInitStep_realizes, sparseRowStep_realizes,
    headerWriteProg_realizes]
  all_goals
    rcases h with ⟨hb, hB, h16, hwb, hfr1, hfr2, hnm, hbsq, hmicro, hblk, hsp⟩
    have hml : d.maxLog + 1 ≤ d.B * (d.maxLog + 1) := Nat.le_mul_of_pos_left _ (by omega)
    first
      | assumption
      | exact h16.of_le (by omega)
      | exact hfr2.of_le (by omega)
      | exact ⟨h16, hfr1⟩
      | (refine iterationSafe_map hmicro (fun _ ↦ rfl) fun _ _ h' ↦ ?_;
          dsimp only;
          repeat' (first | exact h' | exact hfr2.of_le (by omega) | exact hbsq.of_le (by omega) |
            constructor))
      | (refine iterationSafe_map hblk (fun _ ↦ rfl) fun _ _ h' ↦ ?_;
          dsimp only;
          repeat' (first | exact h' | exact h16.of_le (by omega) | exact hfr1.of_le (by omega) |
            exact hfr2.of_le (by omega) | exact hbsq.of_le (by omega) | constructor))
      | (refine iterationSafe_map hsp (fun _ ↦ rfl) fun _ _ h' ↦ ?_;
          dsimp only;
          repeat' (first | exact h' | exact h16.of_le (by omega) | exact hfr1.of_le (by omega) |
            constructor))
      | (dsimp only [RmqBuildWork];
          rw [iterationWork_snd, iterationWork_snd, iterationWork_snd];
          omega)

/-- Top-level `O(n)` Bender–Farach-Colton LCA preprocessing program returning the handle. -/
@[expose] def lcaPreprocessProg (a : PreArgs) : Memory.Prog ℕ := do
  let E := 2 * a.n - 1
  let base ← Memory.alloc (14 * a.n + 17)
  let logE ← dfsAndLgProg (a, base)
  let halfLog := logE / 2
  let b := if 1 < halfLog then halfLog else 1
  let B := (E + b - 1) / b
  let maxLog ← Memory.read (base + 16 + 6 * a.n + B)
  rmqBuildProg ⟨a.n, a.s, base, E, b, B, maxLog⟩

/-- Loop-iteration work budget for `lcaPreprocessProg`. -/
abbrev LcaPreWork (a : PreArgs) (s₀ : Memory.State) : ℕ :=
  let E := 2 * a.n - 1
  let base := s₀.frontier
  let s_alloc1 : Memory.State := ⟨clear s₀.mem base (14 * a.n + 17), base + (14 * a.n + 17)⟩
  let logE := (Memory.spec 0).clientResult s_alloc1 (dfsAndLgProg (a, base))
  let s_lg := (Memory.spec 0).clientState s_alloc1 (dfsAndLgProg (a, base))
  let b := if 1 < logE / 2 then logE / 2 else 1
  let B := (E + b - 1) / b
  let maxLog := s_lg.mem (base + 16 + 6 * a.n + B)
  DfsAndLgWork (a, base) s_alloc1 + RmqBuildWork ⟨a.n, a.s, base, E, b, B, maxLog⟩ s_lg

/-- Word-width safety predicate for `lcaPreprocessProg`. -/
abbrev LcaPreSafe (w : ℕ) (a : PreArgs) (s₀ : Memory.State) : Prop :=
  let E := 2 * a.n - 1
  let base := s₀.frontier
  let s_alloc1 : Memory.State := ⟨clear s₀.mem base (14 * a.n + 17), base + (14 * a.n + 17)⟩
  let logE := (Memory.spec 0).clientResult s_alloc1 (dfsAndLgProg (a, base))
  let s_lg := (Memory.spec 0).clientState s_alloc1 (dfsAndLgProg (a, base))
  let b := if 1 < logE / 2 then logE / 2 else 1
  let B := (E + b - 1) / b
  let maxLog := s_lg.mem (base + 16 + 6 * a.n + B)
  1 ≤ a.n ∧ Fits w 17 ∧ Fits w (base + (14 * a.n + 17)) ∧
    Fits w (E + b) ∧ Fits w (base + 16 + 6 * a.n + B) ∧
    DfsAndLgSafe w (a, base) s_alloc1 ∧
    RmqBuildSafe w ⟨a.n, a.s, base, E, b, B, maxLog⟩ s_lg

theorem lcaPreWork_eq {a : PreArgs} {s₀ s_lg : Memory.State} {E logE b B maxLog : ℕ}
    (hE : 2 * a.n - 1 = E)
    (hs_lg :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      s_lg = (Memory.spec 0).clientState s_alloc1 (dfsAndLgProg (a, s₀.frontier)))
    (hlogE :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      (Memory.spec 0).clientResult s_alloc1 (dfsAndLgProg (a, s₀.frontier)) = logE)
    (hb : (if 1 < logE / 2 then logE / 2 else 1) = b) (hB : (E + b - 1) / b = B)
    (hml : s_lg.mem (s₀.frontier + 16 + 6 * a.n + B) = maxLog) :
    let s_alloc1 : Memory.State :=
      ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
    LcaPreWork a s₀ = DfsAndLgWork (a, s₀.frontier) s_alloc1 +
      RmqBuildWork ⟨a.n, a.s, s₀.frontier, E, b, B, maxLog⟩ s_lg := by
  dsimp only [LcaPreWork]; rw [← hs_lg, hlogE, hE, hb, hB, hml]

theorem lcaPreSafe_mk {w : ℕ} {a : PreArgs} {s₀ s_lg : Memory.State} {E logE b B maxLog : ℕ}
    (hE : 2 * a.n - 1 = E)
    (hs_lg :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      s_lg = (Memory.spec 0).clientState s_alloc1 (dfsAndLgProg (a, s₀.frontier)))
    (hlogE :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      (Memory.spec 0).clientResult s_alloc1 (dfsAndLgProg (a, s₀.frontier)) = logE)
    (hb : (if 1 < logE / 2 then logE / 2 else 1) = b) (hB : (E + b - 1) / b = B)
    (hml : s_lg.mem (s₀.frontier + 16 + 6 * a.n + B) = maxLog)
    (hn : 1 ≤ a.n) (h17 : Fits w 17) (hfr1 : Fits w (s₀.frontier + (14 * a.n + 17)))
    (hEb : Fits w (E + b)) (hlgB : Fits w (s₀.frontier + 16 + 6 * a.n + B))
    (hdfs :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      DfsAndLgSafe w (a, s₀.frontier) s_alloc1)
    (hrmq : RmqBuildSafe w ⟨a.n, a.s, s₀.frontier, E, b, B, maxLog⟩ s_lg) :
    LcaPreSafe w a s₀ := by
  dsimp only [LcaPreSafe]; rw [← hs_lg, hlogE, hE, hb, hB, hml]
  exact ⟨hn, h17, hfr1, hEb, hlgB, hdfs, hrmq⟩

theorem lcaPreprocessProg_exec {w : ℕ} {a : PreArgs} {s₀ s_lg : Memory.State}
    {E logE b B maxLog : ℕ} (hE : 2 * a.n - 1 = E)
    (hs_lg :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      s_lg = (Memory.spec 0).clientState s_alloc1 (dfsAndLgProg (a, s₀.frontier)))
    (hlogE :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      (Memory.spec 0).clientResult s_alloc1 (dfsAndLgProg (a, s₀.frontier)) = logE)
    (hb : (if 1 < logE / 2 then logE / 2 else 1) = b) (hB : (E + b - 1) / b = B)
    (hml : s_lg.mem (s₀.frontier + 16 + 6 * a.n + B) = maxLog)
    (hfr1 : Fits w (s₀.frontier + (14 * a.n + 17)))
    (hdfs_vh :
      let s_alloc1 : Memory.State :=
        ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
      (Memory.spec w).ValidHistory s_alloc1
        ((Memory.spec w).clientHistory s_alloc1 (dfsAndLgProg (a, s₀.frontier))))
    (hlg_fr : s₀.frontier + 16 + 6 * a.n + B < s_lg.frontier)
    (hrmq_vh : (Memory.spec w).ValidHistory s_lg ((Memory.spec w).clientHistory s_lg
      (rmqBuildProg ⟨a.n, a.s, s₀.frontier, E, b, B, maxLog⟩))) :
    let s_alloc1 : Memory.State :=
      ⟨clear s₀.mem s₀.frontier (14 * a.n + 17), s₀.frontier + (14 * a.n + 17)⟩
    let rmqArgs : RmqBuildArgs := ⟨a.n, a.s, s₀.frontier, E, b, B, maxLog⟩
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (lcaPreprocessProg a)) ∧
    (Memory.spec 0).clientState s₀ (lcaPreprocessProg a) =
      (Memory.spec 0).clientState s_lg (rmqBuildProg rmqArgs) ∧
    (Memory.spec 0).clientResult s₀ (lcaPreprocessProg a) =
      (Memory.spec 0).clientResult s_lg (rmqBuildProg rmqArgs) ∧
    memoryCost (lcaPreprocessProg a) s₀ =
      (14 * a.n + 17 + 1) + memoryCost (dfsAndLgProg (a, s₀.frontier)) s_alloc1 + 1 +
      memoryCost (rmqBuildProg rmqArgs) s_lg := by
  dsimp only [lcaPreprocessProg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_bind_step (validHistory_alloc_step hfr1) ?_
    rw [clientResult_alloc, clientState_alloc]
    refine validHistory_bind_step hdfs_vh ?_
    rw [← hs_lg, hlogE, hE, hb, hB]
    refine validHistory_read_bind hlg_fr ?_
    rw [hml]; exact hrmq_vh
  · rw [clientState_bind (D := Memory.spec 0), clientResult_alloc, clientState_alloc,
      clientState_bind (D := Memory.spec 0), ← hs_lg, hlogE, hE, hb, hB,
      clientState_bind_read, hml]
  · rw [clientResult_bind (D := Memory.spec 0), clientResult_alloc, clientState_alloc,
      clientResult_bind (D := Memory.spec 0), ← hs_lg, hlogE, hE, hb, hB,
      clientResult_bind_read, hml]
  · rw [memoryCost_bind_eq, memoryCost_alloc, clientResult_alloc, clientState_alloc,
      memoryCost_bind_eq, ← hs_lg, hlogE, hE, hb, hB, memCost_read_bind, hml]; omega

theorem lcaPreprocessProg_realizes :
    Realizes .exact lcaPreprocessProg encPreArgs wordWords LcaPreSafe LcaPreWork := by
  unfold lcaPreprocessProg
  realize [dfsAndLgProg_realizes, rmqBuildProg_realizes]
  all_goals
    rcases h with ⟨hn, h17, hfr1, hEb, hlgB, hdfs, hrmq⟩
    dsimp only at *
    first
      | assumption
      | exact h17.of_le (by omega)
      | exact hfr1.of_le (by omega)
      | (split_ifs at * <;> first | exact h17.of_le (by omega) | exact hEb.of_le (by omega) |
          omega)

end

end Papers.arxiv_2411_11049.BfcInternal
