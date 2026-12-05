module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.HeapRMQ
public import Papers.arxiv_2403_09893.WordRAM.WaveletBuild
public import Papers.arxiv_2403_09893.WordRAM.WMDecomp

import CslibFrontier.Tactic.Realize

/-!
# Word-RAM `O(n log n)`-Space 5-Sided Geometric Structure Construction (`arXiv:2403.09893`, §5)

This module defines the shared 5-sided query types (`geomVal`, `GeomQuery`, `Hit2`), the
single-level Wavelet Matrix tracking primitive `wmStepPosProg`, the `O(n log n)`-space workspace
`Geom2Work` and invariant `Geom2Valid`, and the `O(n log n)`-time construction `buildGeom2Prog`
for Section 5 (*"Faster and larger"*, `main.tex:552–555`) of Zsuzsanna Lipták, Francesco Masillo,
and Gonzalo Navarro, *"BAT-LZ Out of Hell"* (`arXiv:2403.09893`).

## Main definitions

* `geomVal`, `GeomQuery`, `Hit2`: shared 5-sided value function, query record, and witness record.
* `Seg2Env`, `Geom2Work`, `Geom2Valid`: `O(n log n)`-space workspace descriptor and invariant.
* `pullNode2Prog`, `buildGeom2Prog`, `wmStepPosProg`: Word-RAM `Memory.Prog` primitives.

## Main results

* `buildGeom2Prog_realizes`, `buildGeom2Prog_spec`: `O(n log n)` construction & space bound.
* `pullNode2Prog_realizes`, `pullNode2Prog_spec`: `O(1)` segment-tree pull-up primitive.
* `wmStepPosProg_realizes`, `wmStepPosProg_spec`: `O(1)` single-level Wavelet Matrix step.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Shared 5-Sided Value Function and Query Record -/

/-- Monotonicity of `iterationSafe` with respect to the step domain predicate. -/
theorem iterationSafe_mono {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    {p₁ p₂ : ℕ → δ × σ → Memory.State → Prop} {w : ℕ} {d : δ}
    (himp : ∀ a s, p₁ w (d, a) s → p₂ w (d, a) s) {n : ℕ} {a : σ} {s : Memory.State}
    (h : iterationSafe body p₁ w d n a s) :
    iterationSafe body p₂ w d n a s := by
  induction n generalizing a s with
  | zero => trivial
  | succ n ih => exact ⟨himp _ _ h.1, ih h.2⟩

/-- Shifted 3rd-coordinate value at Wavelet Matrix level `l`, position `pos`:
`D[col] + 1` if `pos < S.length` where `(col, _) = (wmLevel L S l)[pos]`, and `0` for dummy
leaves `pos ≥ S.length`. -/
@[expose] def geomVal (L : ℕ) (S : List ℕ) (D : ℕ → ℕ) (l pos : ℕ) : ℕ :=
  if h : pos < S.length then
    D ((wmLevel L S l)[pos]'(by rw [length_wmLevel]; exact h)).1 + 1
  else 0

/-- `geomVal` at an in-bounds position `pos < S.length` equals `D[col] + 1`. -/
theorem geomVal_of_lt {L : ℕ} {S : List ℕ} {D : ℕ → ℕ} {l pos : ℕ} (h : pos < S.length) :
    geomVal L S D l pos = D ((wmLevel L S l)[pos]'(by rw [length_wmLevel]; exact h)).1 + 1 := by
  simp only [geomVal, h, ↓reduceDIte]

/-- `geomVal` at an out-of-bounds dummy leaf `S.length ≤ pos` is `0`. -/
theorem geomVal_of_ge {L : ℕ} {S : List ℕ} {D : ℕ → ℕ} {l pos : ℕ} (h : S.length ≤ pos) :
    geomVal L S D l pos = 0 := by
  have hnot : ¬pos < S.length := by omega
  simp only [geomVal, hnot, ↓reduceDIte]

/-- All column indices `·.1` appearing at any Wavelet Matrix level `l` are pairwise distinct. -/
theorem wmLevel_fst_nodup (L : ℕ) (S : List ℕ) (l : ℕ) :
    ((wmLevel L S l).map Prod.fst).Nodup := by
  have hperm := (wmLevel_perm L S l).map Prod.fst
  rw [hperm.nodup_iff]
  have h0 : (wmLevel L S 0).map Prod.fst = List.range S.length := by
    rw [wmLevel_zero]
    exact List.map_fst_zip (by simp)
  rw [h0]
  exact List.nodup_range

/-- Updating `D` at column `j` changes `geomVal` at level `l` only at the unique position `pos_l`
whose column index equals `j`. -/
theorem geomVal_update (L : ℕ) (S : List ℕ) (D : ℕ → ℕ) (l j newVal pos_l : ℕ)
    (hpos_l : pos_l < S.length)
    (hcol : ((wmLevel L S l)[pos_l]'(by rw [length_wmLevel]; exact hpos_l)).1 = j) :
    geomVal L S (Function.update D j newVal) l pos_l = newVal + 1 ∧
      ∀ pos ≠ pos_l,
        geomVal L S (Function.update D j newVal) l pos = geomVal L S D l pos := by
  refine ⟨by simp only [geomVal, hpos_l, ↓reduceDIte, hcol, Function.update_self], ?_⟩
  intro pos hne
  by_cases hpos : pos < S.length
  · simp only [geomVal, hpos, ↓reduceDIte]
    have hnd := wmLevel_fst_nodup L S l
    have hne_col : ((wmLevel L S l)[pos]'(by rw [length_wmLevel]; exact hpos)).1 ≠ j := by
      rw [← hcol]
      intro heq
      have hlen : ((wmLevel L S l).map Prod.fst).length = S.length := by
        rw [List.length_map, length_wmLevel]
      have h1 : ((wmLevel L S l).map Prod.fst)[pos]'(by omega) =
          ((wmLevel L S l).map Prod.fst)[pos_l]'(by omega) := by
        simpa [List.getElem_map] using heq
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨pos, by omega⟩ : Fin ((wmLevel L S l).map Prod.fst).length) =
          ⟨pos_l, by omega⟩ := hinj h1
      exact hne (congrArg Fin.val hfin)
    rw [Function.update_of_ne hne_col]
  · simp only [geomVal, hpos, ↓reduceDIte]

/-- At initial `D = fun _ => c`, `geomVal` depends only on whether `pos < S.length`. -/
theorem geomVal_const (L : ℕ) (S : List ℕ) (c l pos : ℕ) :
    geomVal L S (fun _ => c) l pos = if pos < S.length then c + 1 else 0 := by
  unfold geomVal; split_ifs <;> rfl

/-- Any valid heap node `1 ≤ node < 2 * 2^L` has its subtree interval contained in `[0, 2^L)`. -/
theorem segSubtreeRange_hi_le (L node : ℕ) (h1 : 1 ≤ node) (h2 : node < 2 * 2 ^ L) :
    (segSubtreeRange L node).2 ≤ 2 ^ L := by
  rw [segSubtreeRange_eq_pair]
  have hlog : Nat.log 2 node ≤ L := by
    apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [Nat.pow_succ]; omega
  have hlt_pow : node < 2 ^ (Nat.log 2 node + 1) := Nat.lt_pow_succ_log_self (by decide) node
  have hle_pow : 2 ^ Nat.log 2 node ≤ node := Nat.pow_log_le_self 2 (by omega)
  have hsub : node - 2 ^ Nat.log 2 node + 1 ≤ 2 ^ Nat.log 2 node := by
    rw [Nat.pow_succ] at hlt_pow; omega
  calc (node - 2 ^ Nat.log 2 node + 1) * 2 ^ (L - Nat.log 2 node)
      ≤ 2 ^ Nat.log 2 node * 2 ^ (L - Nat.log 2 node) := Nat.mul_le_mul_right _ hsub
    _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_of_le hlog]

/-- Modifying `val` outside the subtree range of `node` preserves `segSubtreeMax`. -/
theorem segSubtreeMax_congr_of_not_mem (L : ℕ) (val val' : ℕ → ℕ) (node pos : ℕ)
    (hnot : ¬((segSubtreeRange L node).1 ≤ pos ∧ pos < (segSubtreeRange L node).2))
    (hdiff : ∀ p, p ≠ pos → val' p = val p) :
    segSubtreeMax L val' node = segSubtreeMax L val node :=
  segSubtreeMax_congr fun k h1 h2 => hdiff k (fun heq => hnot ⟨heq ▸ h1, heq ▸ h2⟩)

/-- Word-encoded 5-sided orthogonal range query `[x1, x2) × [y1, y2) × [ell, ∞)`. -/
@[ext]
structure GeomQuery where
  /-- Inclusive left x-endpoint. -/
  x1 : ℕ
  /-- Exclusive right x-endpoint. -/
  x2 : ℕ
  /-- Inclusive lower y-endpoint. -/
  y1 : ℕ
  /-- Exclusive upper y-endpoint. -/
  y2 : ℕ
  /-- Lower threshold on the 3rd coordinate `D[j]`. -/
  ell : ℕ
  deriving DecidableEq, Repr

/-- Faithful 5-word encoding of `GeomQuery`. -/
word_enc_structure encGeomQuery : GeomQuery where
  x1 : wordWords,
  x2 : wordWords,
  y1 : wordWords,
  y2 : wordWords,
  ell : wordWords

/-- Registered `WordEncoding` for `GeomQuery`. -/
instance instWordEncodingGeomQuery : WordEncoding GeomQuery := ⟨5, encGeomQuery⟩

/-- Witness accumulator carried across canonical `WMRange`s and segment-tree nodes. -/
@[ext]
structure Hit2 where
  /-- `1` iff a valid witness has been found. -/
  found : ℕ
  /-- Wavelet Matrix level of the witness. -/
  hitLvl : ℕ
  /-- Leaf position at `hitLvl` of the witness. -/
  hitPos : ℕ
  /-- Top `hitLvl` bits of the witness y-coordinate. -/
  hitPref : ℕ
  deriving DecidableEq, Repr

/-- Faithful 4-word encoding of `Hit2`. -/
word_enc_structure encHit2 : Hit2 where
  found : wordWords,
  hitLvl : wordWords,
  hitPos : wordWords,
  hitPref : wordWords

/-- Registered `WordEncoding` for `Hit2`. -/
instance instWordEncodingHit2 : WordEncoding Hit2 := ⟨4, encHit2⟩

/-! ## `O(n log n)`-Space Workspace Descriptor and Invariant -/

/-- Compact 4-word segment-tree array descriptor extracted from `Geom2Work` for tight loops. -/
@[ext]
structure Seg2Env where
  /-- Power-of-two leaf count `2 ^ L`. -/
  powL : ℕ
  /-- Per-level array stride `2 * powL`. -/
  stride : ℕ
  /-- Base address of `(L + 1) * stride` subtree maximum values `bMax[l, node]`. -/
  bMax : ℕ
  /-- Base address of `(L + 1) * stride` subtree argmax leaf positions `bArg[l, node]`. -/
  bArg : ℕ
  deriving DecidableEq, Repr

/-- Faithful 4-word encoding of `Seg2Env`. -/
word_enc_structure encSeg2Env : Seg2Env where
  powL : wordWords,
  stride : wordWords,
  bMax : wordWords,
  bArg : wordWords

/-- Registered `WordEncoding` for `Seg2Env`. -/
instance instWordEncodingSeg2Env : WordEncoding Seg2Env := ⟨4, encSeg2Env⟩

/-- Word-RAM workspace for the `O(n log n)`-space, `O(log² n)`-time 5-sided geometric structure. -/
@[ext]
structure Geom2Work where
  /-- Underlying packed Wavelet Matrix workspace. -/
  wm : WMWork
  /-- Power-of-two leaf count `2 ^ wm.L`. -/
  powL : ℕ
  /-- Per-level tree array stride `2 * powL`. -/
  stride : ℕ
  /-- Base address of `(L + 1) * stride` subtree maximum values `bMax[l, node]`. -/
  bMax : ℕ
  /-- Base address of `(L + 1) * stride` subtree argmax leaf positions `bArg[l, node]`. -/
  bArg : ℕ
  /-- Base address of `8 * L`-word scratch buffer for `wmDecompProg`. -/
  bBuf : ℕ
  deriving DecidableEq, Repr

/-- Faithful 16-word encoding of `Geom2Work`. -/
word_enc_structure encGeom2Work : Geom2Work where
  wm : encWMWork,
  powL : wordWords,
  stride : wordWords,
  bMax : wordWords,
  bArg : wordWords,
  bBuf : wordWords

/-- Registered `WordEncoding` for `Geom2Work`. -/
instance instWordEncodingGeom2Work : WordEncoding Geom2Work := ⟨16, encGeom2Work⟩

/-- Extract the compact 4-word `Seg2Env` from a `Geom2Work`. -/
@[expose] def Geom2Work.segEnv (g2 : Geom2Work) : Seg2Env :=
  ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩

/-- Representation invariant for `Geom2Work` storing sequence `S` and dynamic 3rd coordinate `D`. -/
structure Geom2Valid (g2 : Geom2Work) (S : List ℕ) (D : ℕ → ℕ) (s : Memory.State) : Prop where
  /-- Underlying Wavelet Matrix is valid. -/
  hWM : WMValid g2.wm S s
  /-- `powL = 2 ^ L`. -/
  hpowL : g2.powL = 2 ^ g2.wm.L
  /-- `stride = 2 * powL`. -/
  hstride : g2.stride = 2 * g2.powL
  /-- `bMax` lies above `wm`. -/
  hbMax : g2.wm.bDbot + g2.wm.n ≤ g2.bMax
  /-- `bArg` lies above `bMax`. -/
  hbArg : g2.bMax + (g2.wm.L + 1) * g2.stride ≤ g2.bArg
  /-- `bBuf` lies above `bArg`. -/
  hbBuf : g2.bArg + (g2.wm.L + 1) * g2.stride ≤ g2.bBuf
  /-- Frontier covers `bBuf`. -/
  hfr : g2.bBuf + 8 * g2.wm.L ≤ s.frontier
  /-- All active `D` values are bounded by `n`. -/
  hD_le : ∀ j < g2.wm.n, D j ≤ g2.wm.n
  /-- Every node `1 ≤ node < stride` at level `l ≤ L` stores exact `segSubtreeMax`. -/
  hMax : ∀ l ≤ g2.wm.L, ∀ node, 1 ≤ node → node < g2.stride →
    s.mem (g2.bMax + (l * g2.stride + node)) = segSubtreeMax g2.wm.L (geomVal g2.wm.L S D l) node
  /-- Every node `1 ≤ node < stride` at level `l ≤ L` stores a valid argmax leaf in its range. -/
  hArg : ∀ l ≤ g2.wm.L, ∀ node, 1 ≤ node → node < g2.stride →
    (segSubtreeRange g2.wm.L node).1 ≤ s.mem (g2.bArg + (l * g2.stride + node)) ∧
    s.mem (g2.bArg + (l * g2.stride + node)) < (segSubtreeRange g2.wm.L node).2 ∧
    geomVal g2.wm.L S D l (s.mem (g2.bArg + (l * g2.stride + node))) =
      segSubtreeMax g2.wm.L (geomVal g2.wm.L S D l) node

/-- `Geom2Valid` is preserved by any memory change disjoint from `[g2.wm.bPop, g2.bBuf)`. -/
theorem Geom2Valid.of_frame {g2 : Geom2Work} {S : List ℕ} {D : ℕ → ℕ} {s s' : Memory.State}
    (hv : Geom2Valid g2 S D s) (hfr : s.frontier ≤ s'.frontier)
    (hmem : ∀ a, g2.wm.bPop ≤ a → a < g2.bBuf → s'.mem a = s.mem a) :
    Geom2Valid g2 S D s' where
  hWM := hv.hWM.of_frame (by have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; omega)
    fun a h1 h2 => hmem a h1 (by have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; omega)
  hpowL := hv.hpowL
  hstride := hv.hstride
  hbMax := hv.hbMax
  hbArg := hv.hbArg
  hbBuf := hv.hbBuf
  hfr := le_trans hv.hfr hfr
  hD_le := hv.hD_le
  hMax := fun l hl node hn1 hn2 => by
    have hmul : l * g2.stride + node < (g2.wm.L + 1) * g2.stride := by
      have h1 : (l + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
    have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf
    rw [hmem _ (by omega) (by omega)]
    exact hv.hMax l hl node hn1 hn2
  hArg := fun l hl node hn1 hn2 => by
    have hmul : l * g2.stride + node < (g2.wm.L + 1) * g2.stride := by
      have h1 : (l + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
    have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf
    rw [hmem _ (by omega) (by omega)]
    exact hv.hArg l hl node hn1 hn2

/-! ## Shared Segment-Tree Pull-Up Primitive (`pullNode2Prog`) -/

/-- Recompute `(bMax[l, node], bArg[l, node])` from its two children `2 * node`, `2 * node + 1`. -/
def pullNode2Prog (x : (Seg2Env × ℕ) × ℕ) : Memory.Prog ℕ := do
  let env := x.1.1
  let l := x.1.2
  let node := x.2
  let off := l * env.stride
  let c0 := node + node
  let c1 := c0 + 1
  let m0 ← Memory.read (env.bMax + (off + c0))
  let m1 ← Memory.read (env.bMax + (off + c1))
  if m0 < m1 then
    let a1 ← Memory.read (env.bArg + (off + c1))
    Memory.write (env.bMax + (off + node)) m1
    Memory.write (env.bArg + (off + node)) a1
    pure node
  else
    let a0 ← Memory.read (env.bArg + (off + c0))
    Memory.write (env.bMax + (off + node)) m0
    Memory.write (env.bArg + (off + node)) a0
    pure node

/-- Domain predicate for `pullNode2Prog`. -/
def PullNode2Safe (w : ℕ) (x : (Seg2Env × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  let env := x.1.1
  let l := x.1.2
  let node := x.2
  let off := l * env.stride
  let c1 := node + node + 1
  Fits w (env.bMax + (off + c1)) ∧ Fits w (env.bArg + (off + c1))

/-- Word-RAM realization certificate for `pullNode2Prog` (`work = 0`). -/
theorem pullNode2Prog_realizes :
    Realizes .exact pullNode2Prog
      (appendWords (appendWords encSeg2Env wordWords) wordWords) wordWords
      PullNode2Safe (fun _ _ => 0) := by
  unfold pullNode2Prog
  realize
  all_goals
    rcases h with ⟨hM, hA⟩
    first
    | exact hM
    | exact hA
    | exact hM.of_le (by omega)
    | exact hA.of_le (by omega)

/-- Unconditional `≤ 5` memory-cost bound for `pullNode2Prog`. -/
theorem memoryCost_pullNode2Prog_le (x : (Seg2Env × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (pullNode2Prog x) s ≤ 5 := by
  unfold pullNode2Prog; dsimp only
  exact memoryCost_read_bind_le (k := 4) fun _ _ =>
    memoryCost_read_bind_le (k := 3) fun _ _ =>
      memoryCost_ite_le
        (memoryCost_read_bind_le (k := 2) fun _ _ =>
          memoryCost_write_bind_le (k := 1) fun _ _ =>
            memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (memoryCost_read_bind_le (k := 2) fun _ _ =>
          memoryCost_write_bind_le (k := 1) fun _ _ =>
            memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)

/-- Correctness and `≤ 5` memory cost of `pullNode2Prog`. -/
theorem pullNode2Prog_spec {w : ℕ} (env : Seg2Env) (L : ℕ) (val : ℕ → ℕ) (s : Memory.State)
    {l node : ℕ} (hl : l ≤ L) (hpowL : env.powL = 2 ^ L)
    (hstride : env.stride = 2 * env.powL)
    (hbArg : env.bMax + (L + 1) * env.stride ≤ env.bArg)
    (hfr_arg : env.bArg + (L + 1) * env.stride ≤ s.frontier)
    (hn1 : 1 ≤ node) (hn2 : node < env.powL)
    (hfit_fr : Fits w s.frontier)
    (hval_fit : ∀ c, c = 2 * node ∨ c = 2 * node + 1 →
      Fits w (s.mem (env.bMax + (l * env.stride + c))) ∧
      Fits w (s.mem (env.bArg + (l * env.stride + c))))
    (hc0 : s.mem (env.bMax + (l * env.stride + 2 * node)) = segSubtreeMax L val (2 * node) ∧
      (segSubtreeRange L (2 * node)).1 ≤ s.mem (env.bArg + (l * env.stride + 2 * node)) ∧
      s.mem (env.bArg + (l * env.stride + 2 * node)) < (segSubtreeRange L (2 * node)).2 ∧
      val (s.mem (env.bArg + (l * env.stride + 2 * node))) = segSubtreeMax L val (2 * node))
    (hc1 : s.mem (env.bMax + (l * env.stride + (2 * node + 1))) =
        segSubtreeMax L val (2 * node + 1) ∧
      (segSubtreeRange L (2 * node + 1)).1 ≤
        s.mem (env.bArg + (l * env.stride + (2 * node + 1))) ∧
      s.mem (env.bArg + (l * env.stride + (2 * node + 1))) <
        (segSubtreeRange L (2 * node + 1)).2 ∧
      val (s.mem (env.bArg + (l * env.stride + (2 * node + 1)))) =
        segSubtreeMax L val (2 * node + 1)) :
    let p := pullNode2Prog ((env, l), node)
    let s' := (Memory.spec 0).clientState s p
    PullNode2Safe w ((env, l), node) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 5 ∧
      (Memory.spec 0).clientResult s p = node ∧
      s'.frontier = s.frontier ∧
      (∀ a, a ≠ env.bMax + (l * env.stride + node) → a ≠ env.bArg + (l * env.stride + node) →
        s'.mem a = s.mem a) ∧
      s'.mem (env.bMax + (l * env.stride + node)) = segSubtreeMax L val node ∧
      (segSubtreeRange L node).1 ≤ s'.mem (env.bArg + (l * env.stride + node)) ∧
      s'.mem (env.bArg + (l * env.stride + node)) < (segSubtreeRange L node).2 ∧
      val (s'.mem (env.bArg + (l * env.stride + node))) = segSubtreeMax L val node := by
  have hmul : l * env.stride + (node + node + 1) < (L + 1) * env.stride := by
    have h1 : (l + 1) * env.stride ≤ (L + 1) * env.stride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hne_MA : env.bMax + (l * env.stride + node) ≠ env.bArg + (l * env.stride + node) := by omega
  have h2n : node + node = 2 * node := by omega
  obtain ⟨hrc0, hrc1, _, hspan⟩ := segSubtreeRange_children L node hn1 (by omega)
  have hdp : Nat.log 2 node < L := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hpow_le : 2 ^ (L - Nat.log 2 node - 1) ≤ 2 ^ (L - Nat.log 2 node) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hint := segSubtreeMax_internal L val hn1 (by omega)
  have hfit0 := hval_fit (2 * node) (Or.inl rfl)
  have hfit1 := hval_fit (2 * node + 1) (Or.inr rfl)
  have hst_mem : ∀ a,
      ((Memory.spec 0).clientState s (pullNode2Prog ((env, l), node))).mem a =
      if s.mem (env.bMax + (l * env.stride + (node + node))) <
          s.mem (env.bMax + (l * env.stride + (node + node + 1))) then
        Function.update
          (Function.update s.mem (env.bMax + (l * env.stride + node))
            (s.mem (env.bMax + (l * env.stride + (node + node + 1)))))
          (env.bArg + (l * env.stride + node))
          (s.mem (env.bArg + (l * env.stride + (node + node + 1)))) a
      else
        Function.update
          (Function.update s.mem (env.bMax + (l * env.stride + node))
            (s.mem (env.bMax + (l * env.stride + (node + node)))))
          (env.bArg + (l * env.stride + node))
          (s.mem (env.bArg + (l * env.stride + (node + node)))) a := by
    intro a; unfold pullNode2Prog; dsimp only
    rw [clientState_bind, clientState_read, clientResult_read, clientState_bind,
      clientState_read, clientResult_read]
    split_ifs <;> rfl
  refine ⟨?_, ?_, memoryCost_pullNode2Prog_le _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [PullNode2Safe]
    exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
  · unfold pullNode2Prog; dsimp only
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    exact validHistory_ite
      (fun _ => validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) (by rw [h2n]; exact hfit1.1)
          (validHistory_write_bind (by dsimp only; omega) (by rw [h2n]; exact hfit1.2)
            (validHistory_pure w _ _))))
      (fun _ => validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) (by rw [h2n]; exact hfit0.1)
          (validHistory_write_bind (by dsimp only; omega) (by rw [h2n]; exact hfit0.2)
            (validHistory_pure w _ _))))
  · unfold pullNode2Prog; dsimp only
    rw [clientResult_bind, clientState_read, clientResult_read, clientResult_bind,
      clientState_read, clientResult_read]
    split_ifs <;> rfl
  · unfold pullNode2Prog; dsimp only
    rw [clientState_bind, clientState_read, clientResult_read, clientState_bind,
      clientState_read, clientResult_read]
    split_ifs <;> rfl
  · intro a hne1 hne2
    rw [hst_mem]; split_ifs <;> rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
  · rw [hst_mem]; split_ifs with hlt
    · rw [Function.update_of_ne hne_MA, Function.update_self, h2n]
      rw [h2n, hc0.1, hc1.1] at hlt; rw [hc1.1, hint, max_eq_right (le_of_lt hlt)]
    · rw [Function.update_of_ne hne_MA, Function.update_self, h2n]
      rw [h2n, hc0.1, hc1.1] at hlt; rw [hc0.1, hint, max_eq_left (by omega)]
  · rw [hst_mem]; split_ifs
    · rw [Function.update_self, h2n]; have h1 := hc1.2.1; rw [hrc1] at h1
      exact le_trans (Nat.le_add_right _ _) h1
    · rw [Function.update_self, h2n]; have h1 := hc0.2.1; rw [hrc0] at h1; exact h1
  · rw [hst_mem]; split_ifs
    · rw [Function.update_self, h2n]; have h1 := hc1.2.2.1; rw [hrc1] at h1; exact h1
    · rw [Function.update_self, h2n]; have h1 := hc0.2.2.1; rw [hrc0] at h1; dsimp only at h1; omega
  · rw [hst_mem]; split_ifs with hlt
    · rw [Function.update_self, h2n]
      rw [h2n, hc0.1, hc1.1] at hlt; rw [hc1.2.2.2, hint, max_eq_right (le_of_lt hlt)]
    · rw [Function.update_self, h2n]
      rw [h2n, hc0.1, hc1.1] at hlt; rw [hc0.2.2.2, hint, max_eq_left (by omega)]

/-! ## `O(n log n)` Construction (`buildGeom2Prog`) -/

private def initLeaf2Step (x : (ℕ × Seg2Env) × ℕ) : Memory.Prog ℕ := do
  let n := x.1.1
  let env := x.1.2
  let pos := x.2
  let v := if pos < n then n + 1 else 0
  Memory.write (env.bMax + (env.powL + pos)) v
  Memory.write (env.bArg + (env.powL + pos)) pos
  pure (pos + 1)

private abbrev InitLeaf2Safe (w : ℕ) (x : (ℕ × Seg2Env) × ℕ) (_ : Memory.State) : Prop :=
  Fits w 0 ∧ Fits w (x.1.1 + 1) ∧ Fits w (x.1.2.bMax + (x.1.2.powL + x.2)) ∧
  Fits w (x.1.2.bArg + (x.1.2.powL + x.2)) ∧ Fits w (x.2 + 1)

private theorem initLeaf2Step_realizes :
    Realizes .exact initLeaf2Step
      (appendWords (appendWords wordWords encSeg2Env) wordWords) wordWords
      InitLeaf2Safe (fun _ _ => 0) := by
  unfold initLeaf2Step
  realize
  all_goals
    rcases h with ⟨h0, hn1, hM, hA, hp1⟩
    assumption

private def initInt2Step (x : Seg2Env × ℕ) : Memory.Prog ℕ := do
  let env := x.1
  let k := x.2
  let node := env.powL - 1 - k
  let _ ← pullNode2Prog ((env, 0), node)
  pure (k + 1)

private abbrev InitInt2Safe (w : ℕ) (x : Seg2Env × ℕ) (s : Memory.State) : Prop :=
  1 ≤ x.1.powL ∧ x.2 ≤ x.1.powL - 1 ∧ Fits w 0 ∧ Fits w 1 ∧
  PullNode2Safe w ((x.1, 0), x.1.powL - 1 - x.2) s ∧ Fits w (x.2 + 1)

private theorem initInt2Step_realizes :
    Realizes .exact initInt2Step (appendWords encSeg2Env wordWords) wordWords
      InitInt2Safe (fun _ _ => 0) := by
  unfold initInt2Step
  realize [pullNode2Prog_realizes]
  all_goals
    rcases h with ⟨_, _, _, _, _, _⟩
    assumption

private def copyLvl2Step (x : Seg2Env × ℕ) : Memory.Prog ℕ := do
  let env := x.1
  let k := x.2
  let off := (k + 1) * env.stride
  let len := env.stride - 1
  let srcM := env.bMax + 1
  let dstM := env.bMax + off + 1
  let srcA := env.bArg + 1
  let dstA := env.bArg + off + 1
  let _ ← iterate copyWordsStep (srcM, dstM) len 0
  let _ ← iterate copyWordsStep (srcA, dstA) len 0
  pure (k + 1)

private abbrev CopyLvl2Safe (w : ℕ) (x : Seg2Env × ℕ) (s : Memory.State) : Prop :=
  let env := x.1
  let k := x.2
  let off := (k + 1) * env.stride
  let s1 := (Memory.spec 0).clientState s
    (iterate copyWordsStep (env.bMax + 1, env.bMax + off + 1) (env.stride - 1) 0)
  1 ≤ env.stride ∧ Fits w 0 ∧ Fits w 1 ∧ Fits w (k + 1) ∧ Fits w off ∧
  Fits w (env.bMax + off + 1) ∧ Fits w (env.bArg + off + 1) ∧
  iterationSafe copyWordsStep CopyWordsSafe w (env.bMax + 1, env.bMax + off + 1)
    (env.stride - 1) 0 s ∧
  iterationSafe copyWordsStep CopyWordsSafe w (env.bArg + 1, env.bArg + off + 1)
    (env.stride - 1) 0 s1

private theorem copyLvl2Step_realizes :
    Realizes .exact copyLvl2Step (appendWords encSeg2Env wordWords) wordWords
      CopyLvl2Safe (fun _ _ => 0) := by
  unfold copyLvl2Step
  realize [copyWordsStep_realizes]
  all_goals
    rcases h with ⟨hs1, _h0, _h1, hk1, _hoff, hM, hA, hC1, hC2⟩
    first
    | exact hs1
    | exact hk1
    | exact iterationSafe_mono (p₁ := fun w (y : (Seg2Env × ℕ) × ℕ) t =>
          CopyWordsSafe w ((y.1.1.bMax + 1, y.1.1.bMax + (y.1.2 + 1) * y.1.1.stride + 1), y.2) t)
        _ (fun _ _ hc => by dsimp only; exact ⟨hM.of_le (by omega), ⟨hM, hk1⟩, hc⟩)
        (iterationSafe_map_wm (f := fun d' : Seg2Env × ℕ =>
          (d'.1.bMax + 1, d'.1.bMax + (d'.2 + 1) * d'.1.stride + 1))
          copyWordsStep CopyWordsSafe w d (d.1.stride - 1) 0 s hC1)
    | exact iterationSafe_mono (p₁ := fun w (y : ((Seg2Env × ℕ) × ℕ) × ℕ) t =>
          CopyWordsSafe w
            ((y.1.1.1.bArg + 1, y.1.1.1.bArg + (y.1.1.2 + 1) * y.1.1.1.stride + 1), y.2) t)
        _ (fun _ _ hc => by dsimp only; exact ⟨hA.of_le (by omega), ⟨hA, hk1⟩, hc⟩)
        (iterationSafe_map_wm (f := fun d' : (Seg2Env × ℕ) × ℕ =>
          (d'.1.1.bArg + 1, d'.1.1.bArg + (d'.1.2 + 1) * d'.1.1.stride + 1))
          copyWordsStep CopyWordsSafe w _ (d.1.stride - 1) 0 _ hC2)

private def allocGeom2Prog (x : WMArgs × ℕ) : Memory.Prog Geom2Work := do
  let wm ← buildWMProg x.1
  let powL := x.2
  let stride := powL + powL
  let tot := (x.1.L + 1) * stride
  let l2 := x.1.L + x.1.L
  let l4 := l2 + l2
  let bMax ← Memory.allocDirty tot
  let bArg ← Memory.allocDirty tot
  let bBuf ← Memory.allocDirty (l4 + l4)
  pure ⟨wm, powL, stride, bMax, bArg, bBuf⟩

private abbrev AllocGeom2Safe (w : ℕ) (x : WMArgs × ℕ) (s : Memory.State) : Prop :=
  BuildWMSafe w x.1 s ∧ Fits w ((x.1.L + 1) * (x.2 + x.2)) ∧ Fits w (8 * x.1.L) ∧
  Fits w (x.1.L + 1)

private theorem allocGeom2Prog_realizes :
    Realizes .exact allocGeom2Prog (appendWords encWMArgs wordWords) encGeom2Work
      AllocGeom2Safe (fun _ _ => 0) := by
  unfold allocGeom2Prog
  realize [buildWMProg_realizes]
  all_goals
    rcases h with ⟨hWM, htot, h8, hL1⟩
    first
    | exact hWM
    | exact htot
    | exact hL1
    | exact h8.of_le (by omega)
    | exact htot.of_le (Nat.le_mul_of_pos_left _ (by omega))

/-- Build the `O(n log n)`-space, `O(log² n)`-time 5-sided geometric structure for `S[0..n)`
with initial `D = fun _ => n` (`∞`). -/
def buildGeom2Prog (x : WMArgs × ℕ) : Memory.Prog Geom2Work := do
  let g2 ← allocGeom2Prog x
  let env : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  let _ ← iterate initLeaf2Step (x.1.n, env) x.2 0
  let _ ← iterate initInt2Step env (x.2 - 1) 0
  let _ ← iterate copyLvl2Step env x.1.L 0
  pure g2

/-- Domain predicate for `buildGeom2Prog`. -/
def BuildGeom2Safe (w : ℕ) (x : WMArgs × ℕ) (s₀ : Memory.State) : Prop :=
  let g2 := (Memory.spec 0).clientResult s₀ (allocGeom2Prog x)
  let sA := (Memory.spec 0).clientState s₀ (allocGeom2Prog x)
  let env : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  let s1 := (Memory.spec 0).clientState sA (iterate initLeaf2Step (x.1.n, env) x.2 0)
  let s2 := (Memory.spec 0).clientState s1 (iterate initInt2Step env (x.2 - 1) 0)
  AllocGeom2Safe w x s₀ ∧ 1 ≤ x.2 ∧ Fits w 0 ∧
  iterationSafe initLeaf2Step InitLeaf2Safe w (x.1.n, env) x.2 0 sA ∧
  iterationSafe initInt2Step InitInt2Safe w env (x.2 - 1) 0 s1 ∧
  iterationSafe copyLvl2Step CopyLvl2Safe w env x.1.L 0 s2

/-- Word-RAM realization certificate for `buildGeom2Prog` (`work = x.2 + (x.2 - 1) + x.1.L`). -/
theorem buildGeom2Prog_realizes :
    Realizes .exact buildGeom2Prog (appendWords encWMArgs wordWords) encGeom2Work
      BuildGeom2Safe (fun x _ => x.2 + (x.2 - 1) + x.1.L) := by
  unfold buildGeom2Prog
  realize [allocGeom2Prog_realizes, initLeaf2Step_realizes, initInt2Step_realizes,
    copyLvl2Step_realizes]
  all_goals
    rcases h with ⟨hA, hpow1, h0, h1, h2, h3⟩
    first
    | exact hA
    | exact hpow1
    | exact (iterationWork_zero _ _ _ _ _).le.trans (by omega)
    | (apply iterationSafe_map_wm
        (f := fun d' : (WMArgs × ℕ) × Geom2Work =>
          (d'.1.1.n, (⟨d'.2.powL, d'.2.stride, d'.2.bMax, d'.2.bArg⟩ : Seg2Env)))
        initLeaf2Step InitLeaf2Safe; exact h1)
    | (apply iterationSafe_map_wm
        (f := fun d' : ((WMArgs × ℕ) × Geom2Work) × ℕ =>
          (⟨d'.1.2.powL, d'.1.2.stride, d'.1.2.bMax, d'.1.2.bArg⟩ : Seg2Env))
        initInt2Step InitInt2Safe; exact h2)
    | (apply iterationSafe_map_wm
        (f := fun d' : (((WMArgs × ℕ) × Geom2Work) × ℕ) × ℕ =>
          (⟨d'.1.1.2.powL, d'.1.1.2.stride, d'.1.1.2.bMax, d'.1.1.2.bArg⟩ : Seg2Env))
        copyLvl2Step CopyLvl2Safe; exact h3)

/-- **End-to-end correctness and `O(n log n)`-time / `O(n log n)`-space complexity of
`buildGeom2Prog`:** constructs a valid `Geom2Work` for `S` with initial `D = fun _ => n`. -/
theorem buildGeom2Prog_spec {w : ℕ} (args : WMArgs) (powL : ℕ) (S : List ℕ) (s₀ : Memory.State)
    (hn_eq : S.length = args.n) (hn_pos : 0 < args.n)
    (hL_eq : args.L = wmLevels args.n) (hh_eq : args.h = wmHalfBits args.L)
    (hpowH : args.powH = 2 ^ args.h) (hwordsB : args.wordsB = args.n / args.L + 1)
    (hpowL : powL = 2 ^ args.L)
    (hS_lt : ∀ y ∈ S, y < 2 ^ args.L)
    (hbS : args.bS + args.n ≤ s₀.frontier)
    (hS_mem : ∀ (i : ℕ) (hi : i < args.n), s₀.mem (args.bS + i) = S[i]'(by omega))
    (hfit_end : Fits w (s₀.frontier + 26 * args.n * (args.L + 1)))
    (hfit_pow : Fits w (2 ^ args.L)) (hfit1 : Fits w 1) :
    let p := buildGeom2Prog (args, powL)
    let g2 := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    BuildGeom2Safe w (args, powL) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 40 * args.n * (args.L + 1) + 20 ∧
      s'.frontier ≤ s₀.frontier + 26 * args.n * (args.L + 1) ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      Geom2Valid g2 S (fun _ => args.n) s' ∧
      g2.wm.L = args.L ∧ g2.wm.bPop = s₀.frontier := by
  have hL_pos : 0 < args.L := by rw [hL_eq]; exact wmLevels_pos args.n
  have hL_le_n : args.L ≤ args.n := by rw [hL_eq]; exact wmLevels_le_self hn_pos
  have hn_le_pow : args.n ≤ powL := by rw [hpowL, hL_eq]; exact le_two_pow_wmLevels args.n
  have hpowL_le : powL ≤ 2 * args.n := by rw [hpowL, hL_eq]; exact two_pow_wmLevels_le hn_pos
  have hpowL_pos : 1 ≤ powL := by rw [hpowL]; exact Nat.one_le_two_pow
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hfit_wm : Fits w (s₀.frontier + 10 * args.n) :=
    hfit_end.of_le (by
      have := Nat.mul_le_mul_left (26 * args.n) (show 1 ≤ args.L + 1 by omega); omega)
  obtain ⟨hsWM, hvWM, hmcWM, hfrWM, hpreWM, hvWM_v, _, hwm_L, hpop_eq⟩ :=
    buildWMProg_spec (w := w) args S s₀ hn_eq hn_pos hL_eq hh_eq hpowH hwordsB hS_lt hbS hS_mem
      hfit_wm hfit_pow hfit1
  set wm := (Memory.spec 0).clientResult s₀ (buildWMProg args)
  set sW := (Memory.spec 0).clientState s₀ (buildWMProg args)
  have hwm_n : wm.n = args.n := by rw [← hvWM_v.hn_eq, hn_eq]
  have hs0_le_sW : s₀.frontier ≤ sW.frontier := by
    have := hvWM_v.hbB; have := hvWM_v.hbBR; have := hvWM_v.hbZ; have := hvWM_v.hbDbot
    have := hvWM_v.hfr; omega
  set stride := powL + powL with hstride_def
  set tot := (args.L + 1) * stride with htot_def
  have hstride_le : stride ≤ 4 * args.n := by omega
  have htot_le : tot ≤ 4 * args.n * (args.L + 1) := by
    rw [htot_def, Nat.mul_comm (args.L + 1) stride]
    exact Nat.mul_le_mul_right _ hstride_le
  set bMax := sW.frontier with hbMax_def
  set bArg := bMax + tot with hbArg_def
  set bBuf := bArg + tot with hbBuf_def
  set frA := bBuf + 8 * args.L with hfrA_def
  have hfrA_le : frA ≤ s₀.frontier + 26 * args.n * (args.L + 1) := by
    have h1 := Nat.mul_le_mul_left (18 * args.n) (show 1 ≤ args.L + 1 by omega)
    have h26 : 26 * args.n * (args.L + 1) =
        18 * args.n * (args.L + 1) + 2 * (4 * args.n * (args.L + 1)) := by ring
    omega
  have hfit_frA : Fits w frA := hfit_end.of_le hfrA_le
  set g2 : Geom2Work := ⟨wm, powL, stride, bMax, bArg, bBuf⟩
  set env : Seg2Env := ⟨powL, stride, bMax, bArg⟩
  let sA : Memory.State := ⟨sW.mem, frA⟩
  have halloc_res : (Memory.spec 0).clientResult s₀ (allocGeom2Prog (args, powL)) = g2 := by
    unfold allocGeom2Prog; simp only [clientResult_bind, clientResult_allocDirty, clientResult_pure]
    rfl
  have halloc_st : (Memory.spec 0).clientState s₀ (allocGeom2Prog (args, powL)) = sA := by
    unfold allocGeom2Prog; dsimp only
    rw [clientState_bind, clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty, clientState_pure]
    dsimp only [sA]
    congr 1
    change sW.frontier + (args.L + 1) * (powL + powL) + (args.L + 1) * (powL + powL) +
      (args.L + args.L + (args.L + args.L) + (args.L + args.L + (args.L + args.L))) = frA
    rw [hfrA_def, hbBuf_def, hbArg_def, hbMax_def, htot_def, hstride_def]; omega
  have halloc_vh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (allocGeom2Prog (args, powL))) := by
    unfold allocGeom2Prog; dsimp only
    refine validHistory_bind_step hvWM ?_
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by
      change sW.frontier + (args.L + 1) * (powL + powL) ≤ frA
      rw [hfrA_def, hbBuf_def, hbArg_def, hbMax_def, htot_def, hstride_def]; omega)) ?_
    refine validHistory_allocDirty_bind (by
      dsimp only
      exact hfit_frA.of_le (by
        change sW.frontier + (args.L + 1) * (powL + powL) + (args.L + 1) * (powL + powL) ≤ frA
        rw [hfrA_def, hbBuf_def, hbArg_def, hbMax_def, htot_def, hstride_def]; omega)) ?_
    exact validHistory_allocDirty_bind (by
      dsimp only
      exact hfit_frA.of_le (by
        change sW.frontier + (args.L + 1) * (powL + powL) + (args.L + 1) * (powL + powL) +
          (args.L + args.L + (args.L + args.L) + (args.L + args.L + (args.L + args.L))) ≤ frA
        rw [hfrA_def, hbBuf_def, hbArg_def, hbMax_def, htot_def, hstride_def]; omega))
      (validHistory_pure w _ _)
  have halloc_mc : memoryCost (allocGeom2Prog (args, powL)) s₀ ≤
      10 * args.n * (args.L + 1) + 13 := by
    unfold allocGeom2Prog; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
      clientResult_allocDirty, memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
      clientResult_allocDirty, memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
      clientResult_allocDirty, memoryCost_pure]
    omega
  have h1_tot : stride ≤ tot := Nat.le_mul_of_pos_left _ (by omega)
  -- Phase 1: level-0 leaves
  let val0 := geomVal args.L S (fun _ => args.n) 0
  have hval0_eq : ∀ pos, val0 pos = if pos < args.n then args.n + 1 else 0 := fun pos => by
    dsimp only [val0]; rw [geomVal_const, hn_eq]
  have hmax_le : ∀ nd, segSubtreeMax args.L val0 nd ≤ args.n + 1 := fun nd => by
    rw [segSubtreeMax_le_iff]; intro pos _ _; rw [hval0_eq]; split_ifs <;> omega
  let Inv1 : ℕ → ℕ → Memory.State → Prop := fun rem pos s =>
    pos + rem = powL ∧ s.frontier = frA ∧
    (∀ a, a < bMax ∨ bMax + stride ≤ a ∧ a < bArg ∨ bArg + stride ≤ a → s.mem a = sA.mem a) ∧
    (∀ p < pos, s.mem (bMax + (powL + p)) = val0 p ∧ s.mem (bArg + (powL + p)) = p)
  have hstep1 : ∀ rem pos s, Inv1 (rem + 1) pos s →
      InitLeaf2Safe w ((args.n, env), pos) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (initLeaf2Step ((args.n, env), pos))) ∧
      Inv1 rem ((Memory.spec 0).clientResult s (initLeaf2Step ((args.n, env), pos)))
               ((Memory.spec 0).clientState s (initLeaf2Step ((args.n, env), pos))) := by
    intro rem pos s ⟨hsum, hsfr, hframe, hlf⟩
    have hpos : pos < powL := by omega
    have hne_MA : bMax + (powL + pos) ≠ bArg + (powL + pos) := by omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [InitLeaf2Safe, env]
      exact ⟨hfit0, hfit_frA.of_le (by omega),
        hfit_frA.of_le (by omega), hfit_frA.of_le (by omega), hfit_frA.of_le (by omega)⟩
    · unfold initLeaf2Step; dsimp only [env]
      refine validHistory_write_bind (by omega) ?_
        (validHistory_write_bind (by dsimp only; omega)
          (hfit_frA.of_le (by omega)) (validHistory_pure w _ _))
      split_ifs
      · exact hfit_frA.of_le (by omega)
      · exact hfit0
    · change Inv1 rem (pos + 1) ⟨Function.update (Function.update s.mem (bMax + (powL + pos))
        (if pos < args.n then args.n + 1 else 0)) (bArg + (powL + pos)) pos, s.frontier⟩
      dsimp only [Inv1]
      refine ⟨by omega, hsfr, fun a ha => ?_, fun p hp => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hframe a ha
      · by_cases hpp : p = pos
        · subst hpp
          rw [Function.update_of_ne hne_MA, Function.update_self, Function.update_self, hval0_eq]
          exact ⟨rfl, rfl⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hlf p (by omega)
  have hinit1 : Inv1 powL 0 sA := ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega⟩
  have hs1 := iterationSafe_of_stepInv initLeaf2Step InitLeaf2Safe w (args.n, env) Inv1
    (fun rem pos s hI => let h := hstep1 rem pos s hI; ⟨h.1, h.2.2⟩) hinit1
  have hv1 := validHistory_iterate_wm initLeaf2Step w (args.n, env) Inv1
    (fun rem pos s hI => (hstep1 rem pos s hI).2) powL 0 sA hinit1
  have hmc1 : memoryCost (iterate initLeaf2Step (args.n, env) powL 0) sA ≤ 2 * powL := by
    refine memoryCost_iterate_le_of initLeaf2Step 2 (args.n, env) (fun pos s => ?_) powL 0 sA
    unfold initLeaf2Step; dsimp only
    exact memoryCost_write_bind_le (k := 1) fun _ _ =>
      memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le
  obtain ⟨_, hfr1, hframe1, hlf1⟩ :=
    iterate_invariant_of initLeaf2Step (args.n, env) Inv1
      (fun rem pos s hI => (hstep1 rem pos s hI).2.2) hinit1
  set s1 := (Memory.spec 0).clientState sA (iterate initLeaf2Step (args.n, env) powL 0)
  have hpos1 : (Memory.spec 0).clientResult sA (iterate initLeaf2Step (args.n, env) powL 0) =
      powL := by omega
  rw [hpos1] at hlf1
  -- Phase 2: level-0 internal nodes
  let Inv2 : ℕ → ℕ → Memory.State → Prop := fun rem k s =>
    k + rem = powL - 1 ∧ s.frontier = frA ∧
    (∀ a, a < bMax ∨ bMax + stride ≤ a ∧ a < bArg ∨ bArg + stride ≤ a → s.mem a = sA.mem a) ∧
    (∀ node, powL - k ≤ node → node < stride →
      s.mem (bMax + node) = segSubtreeMax args.L val0 node ∧
      (segSubtreeRange args.L node).1 ≤ s.mem (bArg + node) ∧
      s.mem (bArg + node) < (segSubtreeRange args.L node).2 ∧
      val0 (s.mem (bArg + node)) = segSubtreeMax args.L val0 node)
  have hstep2 : ∀ rem k s, Inv2 (rem + 1) k s →
      InitInt2Safe w (env, k) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (initInt2Step (env, k))) ∧
      Inv2 rem ((Memory.spec 0).clientResult s (initInt2Step (env, k)))
               ((Memory.spec 0).clientState s (initInt2Step (env, k))) := by
    intro rem k s ⟨hsum, hsfr, hframe, hnd⟩
    set node := powL - 1 - k
    have hn1 : 1 ≤ node := by omega
    have hn2 : node < powL := by omega
    have hc0 := hnd (2 * node) (by omega) (by omega)
    have hc1 := hnd (2 * node + 1) (by omega) (by omega)
    have hval_fit : ∀ c, c = 2 * node ∨ c = 2 * node + 1 →
        Fits w (s.mem (env.bMax + (0 * env.stride + c))) ∧
        Fits w (s.mem (env.bArg + (0 * env.stride + c))) := by
      rintro c (rfl | rfl)
      · have hr := segSubtreeRange_hi_le args.L (2 * node) (by omega) (by rw [← hpowL]; omega)
        dsimp only [env]; simp only [Nat.zero_mul, Nat.zero_add]
        exact ⟨hfit_frA.of_le (by rw [hc0.1]; exact (hmax_le _).trans (by omega)),
          hfit_frA.of_le (by rw [← hpowL] at hr; omega)⟩
      · have hr := segSubtreeRange_hi_le args.L (2 * node + 1) (by omega) (by rw [← hpowL]; omega)
        dsimp only [env]; simp only [Nat.zero_mul, Nat.zero_add]
        exact ⟨hfit_frA.of_le (by rw [hc1.1]; exact (hmax_le _).trans (by omega)),
          hfit_frA.of_le (by rw [← hpowL] at hr; omega)⟩
    obtain ⟨hsP, hvP, _, _, hfrP, hframeP, hMaxP, hArg1, hArg2, hArg3⟩ :=
      pullNode2Prog_spec (w := w) env args.L val0 s (Nat.zero_le _) hpowL
        (by dsimp only [env]; omega) (by dsimp only [env]; exact le_rfl)
        (by dsimp only [env]; rw [hsfr]; omega) hn1 hn2 (hsfr.symm ▸ hfit_frA) hval_fit
        (by simpa [env] using hc0) (by simpa [env] using hc1)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [InitInt2Safe, env]
      exact ⟨hpowL_pos, by omega, hfit0, hfit1, hsP, hfit_frA.of_le (by omega)⟩
    · unfold initInt2Step; dsimp only; exact validHistory_bind_step hvP (validHistory_pure w _ _)
    · have hres_eq : (Memory.spec 0).clientResult s (initInt2Step (env, k)) = k + 1 := by
        unfold initInt2Step; dsimp only; rw [clientResult_bind, clientResult_pure]
      have hst_eq : (Memory.spec 0).clientState s (initInt2Step (env, k)) =
          (Memory.spec 0).clientState s (pullNode2Prog ((env, 0), node)) := by
        unfold initInt2Step; dsimp only; rw [clientState_bind, clientState_pure]
      rw [hres_eq, hst_eq]; dsimp only [Inv2]
      refine ⟨by omega, hfrP.trans hsfr, fun a ha => ?_, fun nd hnd1 hnd2 => ?_⟩
      · rw [hframeP a (by dsimp only [env]; omega) (by dsimp only [env]; omega)]; exact hframe a ha
      · by_cases hnd_eq : nd = node
        · subst hnd_eq
          dsimp only [env] at hMaxP hArg1 hArg2 hArg3
          simp only [Nat.zero_mul, Nat.zero_add] at hMaxP hArg1 hArg2 hArg3
          exact ⟨hMaxP, hArg1, hArg2, hArg3⟩
        · rw [hframeP _ (by dsimp only [env]; omega) (by dsimp only [env]; omega),
            hframeP _ (by dsimp only [env]; omega) (by dsimp only [env]; omega)]
          exact hnd nd (by omega) hnd2
  have hinit2 : Inv2 (powL - 1) 0 s1 := by
    refine ⟨Nat.zero_add _, hfr1, hframe1, fun node hn1 hn2 => ?_⟩
    have hpos_lt : node - powL < powL := by omega
    have hnode_eq : node = powL + (node - powL) := by omega
    obtain ⟨hm, ha⟩ := hlf1 (node - powL) hpos_lt
    rw [hnode_eq, hm, ha, hpowL, segSubtreeMax_leaf args.L val0 (hpowL ▸ hpos_lt),
      segSubtreeRange_leaf args.L _ (hpowL ▸ hpos_lt)]
    exact ⟨rfl, le_rfl, Nat.lt_succ_self _, rfl⟩
  have hs2 := iterationSafe_of_stepInv initInt2Step InitInt2Safe w env Inv2
    (fun rem k s hI => let h := hstep2 rem k s hI; ⟨h.1, h.2.2⟩) hinit2
  have hv2 := validHistory_iterate_wm initInt2Step w env Inv2
    (fun rem k s hI => (hstep2 rem k s hI).2) (powL - 1) 0 s1 hinit2
  have hmc2 : memoryCost (iterate initInt2Step env (powL - 1) 0) s1 ≤ 5 * (powL - 1) := by
    refine memoryCost_iterate_le_of initInt2Step 5 env (fun k s => ?_) (powL - 1) 0 s1
    unfold initInt2Step; dsimp only
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    exact memoryCost_pullNode2Prog_le _ _
  obtain ⟨_, hfr2, hframe2, hnd2⟩ :=
    iterate_invariant_of initInt2Step env Inv2 (fun rem k s hI => (hstep2 rem k s hI).2.2) hinit2
  set s2 := (Memory.spec 0).clientState s1 (iterate initInt2Step env (powL - 1) 0)
  have hk2 : (Memory.spec 0).clientResult s1 (iterate initInt2Step env (powL - 1) 0) =
      powL - 1 := by omega
  rw [hk2] at hnd2
  -- Phase 3: copy level 0 to levels 1..L
  have hval_same : ∀ l, geomVal args.L S (fun _ => args.n) l = val0 := fun l =>
    funext fun pos => by dsimp only [val0]; rw [geomVal_const, geomVal_const]
  let Inv3 : ℕ → ℕ → Memory.State → Prop := fun rem k s =>
    k + rem = args.L ∧ s.frontier = frA ∧
    (∀ a < bMax, s.mem a = sA.mem a) ∧
    (∀ l ≤ k, ∀ node, 1 ≤ node → node < stride →
      s.mem (bMax + (l * stride + node)) = segSubtreeMax args.L val0 node ∧
      (segSubtreeRange args.L node).1 ≤ s.mem (bArg + (l * stride + node)) ∧
      s.mem (bArg + (l * stride + node)) < (segSubtreeRange args.L node).2 ∧
      val0 (s.mem (bArg + (l * stride + node))) = segSubtreeMax args.L val0 node)
  have hstep3 : ∀ rem k s, Inv3 (rem + 1) k s →
      CopyLvl2Safe w (env, k) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (copyLvl2Step (env, k))) ∧
      Inv3 rem ((Memory.spec 0).clientResult s (copyLvl2Step (env, k)))
               ((Memory.spec 0).clientState s (copyLvl2Step (env, k))) := by
    intro rem k s ⟨hsum, hsfr, hpre, hlvls⟩
    set off := (k + 1) * stride
    have hoff_ge : stride ≤ off := Nat.le_mul_of_pos_left _ (by omega)
    have hoff_le : off + stride ≤ tot := by
      have h1 : (k + 2) * stride ≤ (args.L + 1) * stride := Nat.mul_le_mul_right _ (by omega)
      have h2 : (k + 2) * stride = (k + 1) * stride + stride := by ring
      dsimp only [off, tot]; omega
    have hfit_m : ∀ i < stride - 1, Fits w (s.mem (bMax + 1 + i)) := fun i hi => by
      have hm := (hlvls 0 (Nat.zero_le _) (1 + i) (by omega) (by omega)).1
      rw [Nat.zero_mul, Nat.zero_add, ← Nat.add_assoc] at hm
      exact hfit_frA.of_le (by rw [hm]; exact (hmax_le _).trans (by omega))
    obtain ⟨hsC1, hvC1, _, hfrC1, hframeC1, hcpC1⟩ :=
      copyWords_spec (w := w) (bMax + 1) (bMax + off + 1) (stride - 1) s
        (by omega) (by omega) (Or.inl (by omega)) (hsfr.symm ▸ hfit_frA) hfit_m
    set sC1 := (Memory.spec 0).clientState s
      (iterate copyWordsStep (bMax + 1, bMax + off + 1) (stride - 1) 0)
    have hfit_a : ∀ i < stride - 1, Fits w (sC1.mem (bArg + 1 + i)) := fun i hi => by
      have hsame : sC1.mem (bArg + 1 + i) = s.mem (bArg + 1 + i) := hframeC1 _ (by omega)
      have ha := (hlvls 0 (Nat.zero_le _) (1 + i) (by omega) (by omega)).2.2.1
      have hr := segSubtreeRange_hi_le args.L (1 + i) (by omega) (by rw [← hpowL]; omega)
      rw [Nat.zero_mul, Nat.zero_add, ← Nat.add_assoc] at ha
      rw [hsame]; exact hfit_frA.of_le (by rw [← hpowL] at hr; omega)
    obtain ⟨hsC2, hvC2, _, hfrC2, hframeC2, hcpC2⟩ :=
      copyWords_spec (w := w) (bArg + 1) (bArg + off + 1) (stride - 1) sC1
        (by rw [hfrC1]; omega) (by rw [hfrC1]; omega) (Or.inl (by omega))
        (by rw [hfrC1, hsfr]; exact hfit_frA) hfit_a
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [CopyLvl2Safe, env]
      exact ⟨by omega, hfit0, hfit1, hfit_frA.of_le (by omega),
        hfit_frA.of_le (by omega), hfit_frA.of_le (by omega),
        hfit_frA.of_le (by omega), hsC1, hsC2⟩
    · unfold copyLvl2Step; dsimp only [env]
      exact validHistory_bind_step hvC1 (validHistory_bind_step hvC2 (validHistory_pure w _ _))
    · have hres_eq : (Memory.spec 0).clientResult s (copyLvl2Step (env, k)) = k + 1 := by
        unfold copyLvl2Step; dsimp only; rw [clientResult_bind, clientResult_bind,
          clientResult_pure]
      have hst_eq : (Memory.spec 0).clientState s (copyLvl2Step (env, k)) =
          (Memory.spec 0).clientState sC1
            (iterate copyWordsStep (bArg + 1, bArg + off + 1) (stride - 1) 0) := by
        unfold copyLvl2Step; dsimp only [env]
        rw [clientState_bind, clientState_bind, clientState_pure]
      rw [hres_eq, hst_eq]; dsimp only [Inv3]
      refine ⟨by omega, hfrC2.trans (hfrC1.trans hsfr), fun a ha => ?_, fun l hl node hn1 hn2 => ?_⟩
      · rw [hframeC2 a (by omega), hframeC1 a (by omega)]; exact hpre a ha
      · by_cases hlk : l = k + 1
        · subst hlk
          have hni : node - 1 < stride - 1 := by omega
          have h1 : bMax + ((k + 1) * stride + node) = bMax + off + 1 + (node - 1) := by omega
          have h2 : bArg + ((k + 1) * stride + node) = bArg + off + 1 + (node - 1) := by omega
          have h3 : bMax + 1 + (node - 1) = bMax + (0 * stride + node) := by omega
          have h4 : bArg + 1 + (node - 1) = bArg + (0 * stride + node) := by omega
          rw [h1, h2, hframeC2 _ (by omega), hcpC1 _ hni, hcpC2 _ hni, hframeC1 _ (by omega),
            h3, h4]
          exact hlvls 0 (Nat.zero_le _) node hn1 hn2
        · have hl_lt : (l + 1) * stride ≤ off := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hl_lt
          rw [hframeC2 _ (by omega), hframeC1 _ (by omega),
            hframeC2 _ (by omega), hframeC1 _ (by omega)]
          exact hlvls l (by omega) node hn1 hn2
  have hinit3 : Inv3 args.L 0 s2 := by
    refine ⟨Nat.zero_add _, hfr2, fun a ha => hframe2 a (Or.inl ha), fun l hl node hn1 hn2 => ?_⟩
    have hl0 : l = 0 := by omega
    subst hl0; simp only [Nat.zero_mul, Nat.zero_add]
    exact hnd2 node (by omega) hn2
  have hs3 := iterationSafe_of_stepInv copyLvl2Step CopyLvl2Safe w env Inv3
    (fun rem k s hI => let h := hstep3 rem k s hI; ⟨h.1, h.2.2⟩) hinit3
  have hv3 := validHistory_iterate_wm copyLvl2Step w env Inv3
    (fun rem k s hI => (hstep3 rem k s hI).2) args.L 0 s2 hinit3
  have hmc3 : memoryCost (iterate copyLvl2Step env args.L 0) s2 ≤ 4 * stride * args.L := by
    have h := memoryCost_iterate_le_of copyLvl2Step (4 * stride) env (fun k s => by
      unfold copyLvl2Step; dsimp only [env]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have h1 := memoryCost_iterate_le_of copyWordsStep 2
        (bMax + 1, bMax + (k + 1) * stride + 1) (fun i t => by
          rw [copyWordsStep_eq_bind]
          exact memoryCost_read_bind_le (k := 1) fun _ _ =>
            memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (stride - 1) 0 s
      have h2 := memoryCost_iterate_le_of copyWordsStep 2
        (bArg + 1, bArg + (k + 1) * stride + 1) (fun i t => by
          rw [copyWordsStep_eq_bind]
          exact memoryCost_read_bind_le (k := 1) fun _ _ =>
            memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (stride - 1) 0
        ((Memory.spec 0).clientState s
          (iterate copyWordsStep (bMax + 1, bMax + (k + 1) * stride + 1) (stride - 1) 0))
      omega) args.L 0 s2
    simpa [Nat.mul_comm] using h
  obtain ⟨_, hfr3, hpre3, hlvls3⟩ :=
    iterate_invariant_of copyLvl2Step env Inv3 (fun rem k s hI => (hstep3 rem k s hI).2.2) hinit3
  set s3 := (Memory.spec 0).clientState s2 (iterate copyLvl2Step env args.L 0)
  have hk3 : (Memory.spec 0).clientResult s2 (iterate copyLvl2Step env args.L 0) = args.L := by
    omega
  rw [hk3] at hlvls3
  have hres_all : (Memory.spec 0).clientResult s₀ (buildGeom2Prog (args, powL)) = g2 := by
    unfold buildGeom2Prog; dsimp only; rw [clientResult_bind, halloc_res]
    simp only [clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s₀ (buildGeom2Prog (args, powL)) = s3 := by
    unfold buildGeom2Prog; dsimp only
    rw [clientState_bind, halloc_st, halloc_res, clientState_bind, clientState_bind,
      clientState_bind, clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [hres_all]; exact hwm_L,
    by rw [hres_all]; exact hpop_eq⟩
  · dsimp only [BuildGeom2Safe, AllocGeom2Safe]
    rw [halloc_st, halloc_res]
    exact ⟨⟨hsWM, hfit_frA.of_le (by rw [← hstride_def, ← htot_def]; omega),
      hfit_frA.of_le (by omega), hfit_frA.of_le (by omega)⟩, hpowL_pos, hfit0, hs1, hs2, hs3⟩
  · unfold buildGeom2Prog; dsimp only
    refine validHistory_bind_step halloc_vh ?_
    rw [halloc_st, halloc_res]
    exact validHistory_bind_step hv1 (validHistory_bind_step hv2
      (validHistory_bind_step hv3 (validHistory_pure w _ _)))
  · unfold buildGeom2Prog; dsimp only
    rw [memoryCost_bind', halloc_st, halloc_res, memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_pure]
    have h4st : 4 * stride * args.L ≤ 16 * args.n * (args.L + 1) := by
      calc 4 * stride * args.L ≤ 4 * (4 * args.n) * (args.L + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hstride_le) (Nat.le_succ _)
        _ = 16 * args.n * (args.L + 1) := by ring
    have h14 : 14 * args.n ≤ 14 * args.n * (args.L + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hadd : 10 * args.n * (args.L + 1) + 16 * args.n * (args.L + 1) +
        14 * args.n * (args.L + 1) = 40 * args.n * (args.L + 1) := by ring
    change memoryCost (allocGeom2Prog (args, powL)) s₀ +
      (memoryCost (iterate initLeaf2Step (args.n, env) powL 0) sA +
        (memoryCost (iterate initInt2Step env (powL - 1) 0) s1 +
          (memoryCost (iterate copyLvl2Step env args.L 0) s2 + 0))) ≤ _
    omega
  · rw [hst_all, hfr3]; exact hfrA_le
  · intro a ha
    rw [hst_all, hpre3 a (by omega)]; exact hpreWM a ha
  · rw [hres_all, hst_all]
    refine ⟨hvWM_v.of_frame (by rw [hfr3]; omega) (fun a h1 h2 => hpre3 a (by
      have := hvWM_v.hfr; omega)),
      by dsimp only [g2]; rw [hwm_L, hpowL], by dsimp only [g2]; omega,
      by dsimp only [g2]; have := hvWM_v.hfr; omega,
      by dsimp only [g2]; rw [hwm_L], by dsimp only [g2]; rw [hwm_L],
      by dsimp only [g2]; rw [hwm_L, hfr3], fun _ _ => by dsimp only [g2]; rw [hwm_n],
      fun l hl node hn1 hn2 => ?_, fun l hl node hn1 hn2 => ?_⟩
    · dsimp only [g2] at hl hn2 ⊢; rw [hwm_L] at hl ⊢; rw [hval_same l]
      exact (hlvls3 l hl node hn1 hn2).1
    · dsimp only [g2] at hl hn2 ⊢; rw [hwm_L] at hl ⊢; rw [hval_same l]
      exact (hlvls3 l hl node hn1 hn2).2

/-! ## Shared Single-Level Wavelet Matrix Step (`wmStepPosProg`) -/

/-- Advance position `pos` at Wavelet Matrix level `l` to its position at level `l + 1`. -/
def wmStepPosProg (x : WMWork × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let wm := x.1
  let l := x.2.1
  let pos := x.2.2
  let word ← Memory.read (wm.bB + (l * wm.wordsB + pos / wm.L))
  let bit := (word >>> (pos % wm.L)) &&& 1
  let r1 ← wmRank1Prog (wm, (l, pos))
  if bit = 1 then
    let z ← Memory.read (wm.bZ + l)
    pure (z + r1)
  else
    pure (pos - r1)

/-- Domain predicate for `wmStepPosProg`. -/
def WMStepPosSafe (w : ℕ) (x : WMWork × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let wm := x.1
  let l := x.2.1
  let pos := x.2.2
  let b := (s.mem (wm.bB + (l * wm.wordsB + pos / wm.L)) >>> (pos % wm.L)) &&& 1
  let r1 := (Memory.spec 0).clientResult s (wmRank1Prog (wm, (l, pos)))
  wm.L ≠ 0 ∧ Fits w 1 ∧ Fits w (wm.bB + (l * wm.wordsB + pos / wm.L)) ∧
  WMRank1Safe w (wm, (l, pos)) s ∧
  (b = 1 → Fits w (wm.bZ + l) ∧ Fits w (s.mem (wm.bZ + l) + r1)) ∧
  (b ≠ 1 → r1 ≤ pos)

/-- Word-RAM realization certificate for `wmStepPosProg` (`work = 0`). -/
theorem wmStepPosProg_realizes :
    Realizes .exact wmStepPosProg
      (appendWords encWMWork (appendWords wordWords wordWords)) wordWords
      WMStepPosSafe (fun _ _ => 0) := by
  unfold wmStepPosProg
  realize [wmRank1Prog_realizes]
  all_goals
    rcases h with ⟨hL, h1, haddr, hR, hZ, h0⟩
    try rw [clientState_wmRank1Prog] at *
    first
    | exact hL
    | exact h1
    | exact haddr
    | exact hR
    | exact (hZ ‹_›).1
    | exact (hZ ‹_›).2
    | exact h0 ‹_›

/-- `wmStepPosProg` is read-only. -/
theorem clientState_wmStepPosProg (x : WMWork × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (wmStepPosProg x) = s := by
  unfold wmStepPosProg; dsimp only
  rw [clientState_bind, clientState_read, clientResult_read, clientState_bind,
    clientState_wmRank1Prog]
  split_ifs <;> rfl

/-- Correctness and `≤ 6` memory cost of `wmStepPosProg`. -/
theorem wmStepPosProg_spec {w : ℕ} (wm : WMWork) (S : List ℕ) (s : Memory.State)
    (hv : WMValid wm S s) {l pos : ℕ} (hl : l < wm.L) (hpos : pos < wm.n)
    (hfit_fr : Fits w s.frontier) (hfit_pow : Fits w (2 ^ wm.L)) :
    WMStepPosSafe w (wm, (l, pos)) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (wmStepPosProg (wm, (l, pos)))) ∧
      memoryCost (wmStepPosProg (wm, (l, pos))) s ≤ 6 ∧
      (Memory.spec 0).clientState s (wmStepPosProg (wm, (l, pos))) = s ∧
      (Memory.spec 0).clientResult s (wmStepPosProg (wm, (l, pos))) = wmStep wm.L S l pos := by
  have hfit1 : Fits w 1 := hfit_pow.of_le Nat.one_le_two_pow
  obtain ⟨hsR, hvR, hmcR, hstR, hresR⟩ :=
    wmRank1Prog_spec wm S s hv hl (le_of_lt hpos) hfit_fr hfit_pow
  have hL_pos := hv.hL_pos
  have hq : pos / wm.L < wm.wordsB := by
    rw [hv.hwordsB]; have := Nat.div_le_div_right (c := wm.L) (le_of_lt hpos); omega
  have hr : pos % wm.L < wm.L := Nat.mod_lt pos hL_pos
  have hmul : l * wm.wordsB + pos / wm.L < wm.L * wm.wordsB := by
    have h1 : (l + 1) * wm.wordsB ≤ wm.L * wm.wordsB := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hB_addr : wm.bB + (l * wm.wordsB + pos / wm.L) < s.frontier := by
    have := hv.hbBR; have := hv.hbZ; have := hv.hbDbot; have := hv.hfr; omega
  have hbit_eq :
      ((s.mem (wm.bB + (l * wm.wordsB + pos / wm.L)) >>> (pos % wm.L)) &&& 1) =
        ((wmBits wm.L S l).getD pos false).toNat := by
    have htb := (hv.hBits l hl (pos / wm.L) hq).2 (pos % wm.L) hr
    rw [Nat.mul_comm (pos / wm.L) wm.L, Nat.div_add_mod] at htb
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hdiv : (s.mem (wm.bB + (l * wm.wordsB + pos / wm.L)) / 2 ^ (pos % wm.L)) % 2 =
        ((s.mem (wm.bB + (l * wm.wordsB + pos / wm.L))).testBit (pos % wm.L)).toNat := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt2 : (s.mem (wm.bB + (l * wm.wordsB + pos / wm.L)) / 2 ^ (pos % wm.L)) % 2 < 2 :=
        Nat.mod_lt _ (by decide)
      by_cases h1 : (s.mem (wm.bB + (l * wm.wordsB + pos / wm.L)) / 2 ^ (pos % wm.L)) % 2 = 1
      · simp [h1]
      · have h0 : (s.mem (wm.bB + (l * wm.wordsB + pos / wm.L)) / 2 ^ (pos % wm.L)) % 2 = 0 := by
          omega
        simp [h0]
    rw [hdiv, htb]
  have hZ_eq := hv.hZ l hl
  have hZ_addr : wm.bZ + l < s.frontier := by have := hv.hbDbot; have := hv.hfr; omega
  have hsum := wmRank0_add_wmRank1 wm.L S l pos (by rw [hv.hn_eq]; exact le_of_lt hpos)
  have hZ_sum : wmZeros wm.L S l + wmRank1 wm.L S l pos ≤ wm.n := by
    have := wmZeros_add_wmRank1_le wm.L S l pos; rw [hv.hn_eq] at this; exact this
  have hfr_n : wm.n ≤ s.frontier := by have := hv.hfr; omega
  refine ⟨?_, ?_, ?_, clientState_wmStepPosProg _ _, ?_⟩
  · dsimp only [WMStepPosSafe]
    exact ⟨by omega, hfit1, hfit_fr.of_le (by omega), hsR,
      fun _ => ⟨hfit_fr.of_le (by omega), by rw [hZ_eq, hresR]; exact hfit_fr.of_le (by omega)⟩,
      fun _ => by rw [hresR]; omega⟩
  · unfold wmStepPosProg; dsimp only
    refine validHistory_read_bind hB_addr (validHistory_bind_step hvR ?_)
    rw [hstR]
    exact validHistory_ite (fun _ => validHistory_read_bind hZ_addr (validHistory_pure w _ _))
      (fun _ => validHistory_pure w _ _)
  · unfold wmStepPosProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', hstR]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (memoryCost_ite_le (k := 1)
      (memoryCost_read_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
      (by rw [memoryCost_pure]; exact Nat.zero_le 1)) _) _) ?_
    omega
  · unfold wmStepPosProg; dsimp only
    rw [clientResult_bind, clientState_read, clientResult_read, clientResult_bind, hstR, hresR,
      hbit_eq]
    cases hb : (wmBits wm.L S l).getD pos false
    · rw [ite_eq_right (by decide : ¬(Bool.toNat false = 1)), clientResult_pure,
        wmStep_of_bit_false _ _ _ _ hb]
      omega
    · rw [ite_eq_left (by decide : Bool.toNat true = 1), clientResult_bind, clientState_read,
        clientResult_read, clientResult_pure, hZ_eq, wmStep_of_bit_true _ _ _ _ hb]

end Papers.arxiv_2403_09893
