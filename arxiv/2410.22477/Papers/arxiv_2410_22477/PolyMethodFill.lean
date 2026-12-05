module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PolyMethodPrep
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Realized Word-RAM Matrix-Population Subroutines (`fillXMatProg`, `fillYBlockProg`)

This module constructs and verifies the two realized Word-RAM matrix-population subroutines
for the polynomial-method engine:

1. `fillXMatProg`: populates all `N` rows of `padInnerLeft (pascalLeftMat a b q grp)` at
   `[xBase, xBase + N * d4)`.
2. `fillYBlockProg`: populates one `(d4 × N)` block of `padInnerRight (pascalRightMat q Y_blk)`
   at `[yBase, yBase + d4 * N)`.

## Main definitions

* `fillXMatProg`, `fillYBlockProg`.

## Main results

* `fillXMatProg_realizes`, `fillXMatProg_spec`.
* `fillYBlockProg_realizes`, `fillYBlockProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Realized `fillXMatProg`: populates all `N` rows of `padInnerLeft (pascalLeftMat ...)` -/

/-- Environment for accumulating one group of `s` vectors in `X`. -/
structure FillXVecEnv where
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Feature mode for `X` (`0` OV, `1` CP). -/ modeX : ℕ
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ
  /-- Base address of the group's first `X` vector. -/ groupVecBase : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the group-sum accumulator. -/ uAccBase : ℕ

/-- Word encoding of `FillXVecEnv`. -/
word_enc_structure encFillXVecEnv : FillXVecEnv where
  d : wordWords, D : wordWords, modeX : wordWords, q : wordWords, M_tot : wordWords,
  groupVecBase : wordWords, lenBase : wordWords, offBase : wordWords,
  bufBase : wordWords, uAccBase : wordWords

/-- Processes vector `l` in a group: runs `pascalDPProg` and accumulates into `uAccBase`. -/
def fillXVecStep (x : FillXVecEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let l := Prod.snd x
  let _ ← pascalDPProg ⟨env.d, env.D, env.modeX, env.q, env.M_tot,
    env.groupVecBase + l * env.d, env.lenBase, env.bufBase⟩
  let _ ← accumPascalProg ⟨env.q, env.M_tot, env.lenBase, env.offBase, env.bufBase, env.uAccBase⟩
  pure (l + 1)

/-- Safety predicate for `fillXVecStep`. -/
abbrev FillXVecSafe (w : ℕ) (x : FillXVecEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let l := Prod.snd x
  let dpEnv : PascalDPEnv := ⟨env.d, env.D, env.modeX, env.q, env.M_tot,
    env.groupVecBase + l * env.d, env.lenBase, env.bufBase⟩
  let s1 := (Memory.spec 0).clientState s (pascalDPProg dpEnv)
  Fits w (l * env.d) ∧ Fits w (env.groupVecBase + l * env.d) ∧ Fits w (l + 1) ∧
  PascalDPSafe w dpEnv s ∧
  AccumPascalSafe w ⟨env.q, env.M_tot, env.lenBase, env.offBase, env.bufBase, env.uAccBase⟩ s1

/-- Work function for `fillXVecStep`. -/
def fillXVecWork (x : FillXVecEnv × ℕ) (s : Memory.State) : ℕ :=
  let env := Prod.fst x
  let l := Prod.snd x
  let dpEnv : PascalDPEnv := ⟨env.d, env.D, env.modeX, env.q, env.M_tot,
    env.groupVecBase + l * env.d, env.lenBase, env.bufBase⟩
  let s1 := (Memory.spec 0).clientState s (pascalDPProg dpEnv)
  pascalDPWork dpEnv s +
    accumPascalWork ⟨env.q, env.M_tot, env.lenBase, env.offBase, env.bufBase, env.uAccBase⟩ s1

theorem fillXVecStep_realizes :
    Realizes .exact fillXVecStep (appendWords encFillXVecEnv wordWords) wordWords
      FillXVecSafe fillXVecWork := by
  unfold fillXVecStep
  realize [pascalDPProg_realizes, accumPascalProg_realizes]
  all_goals first
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2

/-- Environment for `fillXMatProg`. -/
structure FillXMatEnv where
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Feature mode for `X` (`0` OV, `1` CP). -/ modeX : ℕ
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ
  /-- Padded inner dimension `4 ^ m`. -/ d4 : ℕ
  /-- Number of groups `N`. -/ N : ℕ
  /-- Group size `s`. -/ s : ℕ
  /-- Base address of the Newton coefficient array. -/ coeffBase : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the group-sum accumulator. -/ uAccBase : ℕ
  /-- Base address of the left matrix `X'`. -/ xBase : ℕ

/-- Word encoding of `FillXMatEnv`. -/
word_enc_structure encFillXMatEnv : FillXMatEnv where
  d : wordWords, D : wordWords, modeX : wordWords, q : wordWords, M_tot : wordWords,
  d4 : wordWords, N : wordWords, s : wordWords, coeffBase : wordWords, lenBase : wordWords,
  offBase : wordWords, bufBase : wordWords, uAccBase : wordWords, xBase : wordWords

/-- Populates row `i` of `X'` at `[xBase + i * d4, xBase + (i + 1) * d4)`. -/
def fillXRowStep (x : FillXMatEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← zeroFillProg (env.uAccBase, env.M_tot)
  let _ ← iterate fillXVecStep ⟨env.d, env.D, env.modeX, env.q, env.M_tot,
    3 + (i * env.s) * env.d, env.lenBase, env.offBase, env.bufBase, env.uAccBase⟩ env.s 0
  let _ ← zeroFillProg (env.xBase + i * env.d4, env.d4)
  let _ ← scaleXRowProg ⟨env.q, env.lenBase, env.offBase, env.coeffBase, env.uAccBase,
    env.xBase + i * env.d4⟩
  pure (i + 1)

/-- Safety predicate for `fillXRowStep`. -/
abbrev FillXRowSafe (w : ℕ) (x : FillXMatEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let i := Prod.snd x
  let vecEnv : FillXVecEnv := ⟨env.d, env.D, env.modeX, env.q, env.M_tot,
    3 + (i * env.s) * env.d, env.lenBase, env.offBase, env.bufBase, env.uAccBase⟩
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.uAccBase, env.M_tot))
  let s2 := (Memory.spec 0).clientState s1 (iterate fillXVecStep vecEnv env.s 0)
  let s3 := (Memory.spec 0).clientState s2 (zeroFillProg (env.xBase + i * env.d4, env.d4))
  Fits w 3 ∧ Fits w (i * env.s) ∧ Fits w ((i * env.s) * env.d) ∧
  Fits w (3 + (i * env.s) * env.d) ∧ Fits w (i * env.d4) ∧ Fits w (env.xBase + i * env.d4) ∧
  Fits w (i + 1) ∧ ZeroFillSafe w (env.uAccBase, env.M_tot) s ∧
  iterationSafe fillXVecStep FillXVecSafe w vecEnv env.s 0 s1 ∧
  ZeroFillSafe w (env.xBase + i * env.d4, env.d4) s2 ∧
  ScaleXRowSafe w ⟨env.q, env.lenBase, env.offBase, env.coeffBase, env.uAccBase,
    env.xBase + i * env.d4⟩ s3

/-- Work function for `fillXRowStep`. -/
def fillXRowWork (x : FillXMatEnv × ℕ) (s : Memory.State) : ℕ :=
  let env := Prod.fst x
  let i := Prod.snd x
  let vecEnv : FillXVecEnv := ⟨env.d, env.D, env.modeX, env.q, env.M_tot,
    3 + (i * env.s) * env.d, env.lenBase, env.offBase, env.bufBase, env.uAccBase⟩
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.uAccBase, env.M_tot))
  let s2 := (Memory.spec 0).clientState s1 (iterate fillXVecStep vecEnv env.s 0)
  let s3 := (Memory.spec 0).clientState s2 (zeroFillProg (env.xBase + i * env.d4, env.d4))
  env.M_tot + iterationWork fillXVecStep fillXVecWork vecEnv env.s 0 s1 + env.d4 +
    scaleXRowWork ⟨env.q, env.lenBase, env.offBase, env.coeffBase, env.uAccBase,
      env.xBase + i * env.d4⟩ s3

theorem fillXRowStep_realizes :
    Realizes .exact fillXRowStep (appendWords encFillXMatEnv wordWords) wordWords
      FillXRowSafe fillXRowWork := by
  unfold fillXRowStep
  realize [zeroFillProg_realizes, fillXVecStep_realizes, scaleXRowProg_realizes]
  all_goals first
    | exact h.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2.2.2.2.1 (fun _ => rfl)
        (fun _ _ hs => ⟨⟨h.2.2.2.1, h.2.1⟩, hs⟩)
    | exact h.2.2.2.2.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.2.2.2.2
    | (unfold fillXRowWork; dsimp only
       rw [Nat.add_assoc, Nat.add_assoc]
       apply Nat.add_le_add_left; apply Nat.add_le_add_right
       apply le_of_eq; apply iterationWork_congr_env; intro _ _; rfl)

/-- Populates all `N` rows of `padInnerLeft (pascalLeftMat a b q grp)` at
`[xBase, xBase + N * d4)`. -/
def fillXMatProg (env : FillXMatEnv) : Memory.Prog ℕ :=
  iterate fillXRowStep env env.N 0

/-- Safety predicate for `fillXMatProg`. -/
abbrev FillXMatSafe (w : ℕ) (env : FillXMatEnv) (s : Memory.State) : Prop :=
  iterationSafe fillXRowStep FillXRowSafe w env env.N 0 s

/-- Work function for `fillXMatProg`. -/
def fillXMatWork (env : FillXMatEnv) (s : Memory.State) : ℕ :=
  iterationWork fillXRowStep fillXRowWork env env.N 0 s

theorem fillXMatProg_realizes :
    Realizes .exact fillXMatProg encFillXMatEnv wordWords FillXMatSafe fillXMatWork := by
  unfold fillXMatProg
  realize [fillXRowStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `fillXMatProg`: writes `Signed.encode (padInnerLeft (pascalLeftMat a b
q grp) i c)` to `xBase + i * d4 + c` for all `i : Fin N, c : Fin d4`. -/
theorem fillXMatProg_spec {w n d modeX q d4 N s coeffBase lenBase offBase bufBase uAccBase
    xBase cBound : ℕ}
    (a b : ℤ) (X : Fin n → Fin d → Bool) (s₀ : Memory.State)
    (hmode : modeX ≤ 1)
    (hd4 : pascalTotalLen (if modeX = 0 then d else d + d) q ≤ d4)
    (hNs : N * s ≤ n)
    (hX_disj : 3 + n * d ≤ coeffBase)
    (hcf_disj : coeffBase + q + 1 ≤ lenBase)
    (hlen_disj : lenBase + q + 1 ≤ offBase)
    (hoff_disj : offBase + q + 1 ≤ bufBase)
    (hbuf_disj : bufBase + (q + 1) * pascalTotalLen (if modeX = 0 then d else d + d) q ≤ uAccBase)
    (hu_disj : uAccBase + pascalTotalLen (if modeX = 0 then d else d + d) q ≤ xBase)
    (hfr : xBase + N * d4 ≤ s₀.frontier)
    (hX_mem : ∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0)
    (hcf_mem : ∀ t ≤ q, s₀.mem (coeffBase + t) = Signed.encode (newtonCoeff a b q t))
    (hcf_abs : ∀ t ≤ q, (newtonCoeff a b q t).natAbs ≤ cBound)
    (hlen_mem : ∀ t ≤ q, s₀.mem (lenBase + t) = (if modeX = 0 then d else d + d).choose t)
    (hoff_mem : ∀ t ≤ q, s₀.mem (offBase + t) =
      pascalPrefixLen (if modeX = 0 then d else d + d) t)
    (hfit : Fits w (xBase + N * d4 + 8 * (cBound * s + cBound + s + 2) +
      (q + 1) * pascalTotalLen (if modeX = 0 then d else d + d) q +
      n * d + n + N + 2 * d + q + 16)) :
    let D := if modeX = 0 then d else d + d
    let M_tot := pascalTotalLen D q
    let env : FillXMatEnv :=
      ⟨d, D, modeX, q, M_tot, d4, N, s, coeffBase, lenBase, offBase, bufBase, uAccBase, xBase⟩
    let grp : Fin N → Fin s → Fin D → Bool := fun i l =>
      modeVec modeX (X ⟨i.val * s + l.val, by
        have h1 : (i.val + 1) * s ≤ N * s := Nat.mul_le_mul_right s i.isLt
        rw [Nat.add_one_mul] at h1; omega⟩)
    FillXMatSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillXMatProg env)) ∧
    memoryCost (fillXMatProg env) s₀ ≤
      N * (M_tot + s * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 3 * M_tot)) +
        d4 + (q + 1) * (3 + 2 * M_tot)) ∧
    fillXMatWork env s₀ ≤
      N * (M_tot + s * ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1) +
        d4 + (q + 1) * (M_tot + 1) + 1) ∧
    let s' := (Memory.spec 0).clientState s₀ (fillXMatProg env)
    s'.frontier = s₀.frontier ∧
    (∀ addr, addr < lenBase ∨ (lenBase + q + 1 ≤ addr ∧ addr < bufBase) ∨
        (uAccBase + M_tot ≤ addr ∧ addr < xBase) ∨ xBase + N * d4 ≤ addr →
        s'.mem addr = s₀.mem addr) ∧
    (∀ t ≤ q, s'.mem (lenBase + t) = D.choose t) ∧
    (∀ (i : Fin N) (c : Fin d4),
      s'.mem (xBase + i.val * d4 + c.val) =
        Signed.encode (padInnerLeft (D' := d4) (pascalLeftMat a b q grp) i c)) := by
  dsimp only
  set D := if modeX = 0 then d else d + d with hD_def
  set M_tot := pascalTotalLen D q with hM_def
  let env : FillXMatEnv :=
    ⟨d, D, modeX, q, M_tot, d4, N, s, coeffBase, lenBase, offBase, bufBase, uAccBase, xBase⟩
  let grp : Fin N → Fin s → Fin D → Bool := fun i l =>
    modeVec modeX (X ⟨i.val * s + l.val, by
      have h1 : (i.val + 1) * s ≤ N * s := Nat.mul_le_mul_right s i.isLt
      rw [Nat.add_one_mul] at h1; omega⟩)
  let outPred : ℕ → Prop := fun addr =>
    addr < lenBase ∨ (lenBase + q + 1 ≤ addr ∧ addr < bufBase) ∨
      (uAccBase + M_tot ≤ addr ∧ addr < xBase) ∨ xBase + N * d4 ≤ addr
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun iDone iCur st =>
    iDone = iCur ∧ st.frontier = s₀.frontier ∧
    (∀ addr, outPred addr → st.mem addr = s₀.mem addr) ∧
    (∀ t ≤ q, st.mem (lenBase + t) = D.choose t) ∧
    (∀ (i : Fin N), i.val < iDone → ∀ c : Fin d4,
      st.mem (xBase + i.val * d4 + c.val) =
        Signed.encode (padInnerLeft (D' := d4) (pascalLeftMat a b q grp) i c))
  set stepMem : ℕ :=
    M_tot + s * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 3 * M_tot)) +
      d4 + (q + 1) * (3 + 2 * M_tot)
  set stepWork : ℕ :=
    M_tot + s * ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1) +
      d4 + (q + 1) * (M_tot + 1)
  have houter := iterate_spec_full fillXRowStep FillXRowSafe fillXRowWork env stepMem stepWork N
    InvOut
    (fun i hi iCur st ⟨rfl, hfr', hout', hlen', hdone'⟩ => by
      have hiN : (i + 1) * s ≤ n := by
        have h1 := Nat.mul_le_mul_right s (show i + 1 ≤ N by omega); omega
      have hid4 : (i + 1) * d4 ≤ N * d4 := Nat.mul_le_mul_right d4 (by omega)
      rw [Nat.add_one_mul] at hiN hid4
      have hzfU := zeroFillProg_spec uAccBase M_tot st (by omega) (hfit.of_le (by omega))
      set s1 := (Memory.spec 0).clientState st (zeroFillProg (uAccBase, M_tot))
      let vecEnv : FillXVecEnv := ⟨d, D, modeX, q, M_tot, 3 + (i * s) * d,
        lenBase, offBase, bufBase, uAccBase⟩
      let accAt : ℕ → ℕ → ℕ := fun lDone c =>
        if hc : c < M_tot then
          ∑ l ∈ Finset.range lDone,
            if hl : l < s then
              (pascalConcat (grp ⟨i, hi⟩ ⟨l, hl⟩) q).getD c 0
            else 0
        else 0
      let InvVec : ℕ → ℕ → Memory.State → Prop := fun lDone lCur st1 =>
        lDone = lCur ∧ st1.frontier = s₀.frontier ∧
        (∀ addr, outPred addr → st1.mem addr = s₀.mem addr) ∧
        (∀ addr, xBase ≤ addr → addr < xBase + N * d4 → st1.mem addr = st.mem addr) ∧
        (∀ t ≤ q, st1.mem (lenBase + t) = D.choose t) ∧
        (∀ c < M_tot, st1.mem (uAccBase + c) = accAt lDone c)
      have hvec := iterate_spec_full fillXVecStep FillXVecSafe fillXVecWork vecEnv
        ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 3 * M_tot))
        ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1)) s InvVec
        (fun l hl lCur st1 ⟨rfl, hfr1, hout1, hx1, hlen1, hu1⟩ => by
          have hil_lt : i * s + l < n := by omega
          have hil_mul : (i * s + l + 1) * d ≤ n * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_one_mul] at hil_mul
          have hvecAddr : 3 + (i * s) * d + l * d = 3 + (i * s + l) * d := by
            rw [Nat.add_mul]; omega
          have hdp := pascalDPProg_spec (w := w) modeX q M_tot
            (3 + (i * s) * d + l * d) lenBase bufBase (X ⟨i * s + l, hil_lt⟩) st1
            (by omega) le_rfl (by omega) (by omega) (by omega)
            (fun j => by
              rw [hvecAddr, hout1 _ (Or.inl (by omega))]
              exact hX_mem ⟨i * s + l, hil_lt⟩ j)
            (hfit.of_le (by omega))
          set dpEnv : PascalDPEnv := ⟨d, D, modeX, q, M_tot,
            3 + (i * s) * d + l * d, lenBase, bufBase⟩
          set s_dp := (Memory.spec 0).clientState st1 (pascalDPProg dpEnv)
          have hu_le_l : ∀ c < M_tot, accAt l c ≤ l := fun c hc => by
            dsimp only [accAt]; rw [dite_eq_left hc]
            obtain ⟨t, ht, idx, hidx, rfl⟩ := exists_pascal_block hc
            calc ∑ l' ∈ Finset.range l,
                  (if hl' : l' < s then
                    (pascalConcat (grp ⟨i, hi⟩ ⟨l', hl'⟩) q).getD (pascalPrefixLen D t + idx) 0
                  else 0)
                ≤ ∑ _l' ∈ Finset.range l, 1 := Finset.sum_le_sum fun l' _ => by
                  split_ifs with hl'
                  · rw [pascalConcat_getD_block _ q ht hidx,
                      list_getD_of_lt _ _ (by rw [pascalList_length]; exact hidx)]
                    exact pascalList_le_one D _ t _ (List.getElem_mem _)
                  · exact Nat.zero_le 1
              _ = l := by simp
          have hacc := accumPascalProg_spec (w := w) (D := D) (q := q) (stride := M_tot)
            (lenBase := lenBase) (offBase := offBase) (bufBase := bufBase) (uAccBase := uAccBase)
            (modeVec modeX (X ⟨i * s + l, hil_lt⟩)) (accAt l) s s_dp
            le_rfl (by omega) (by omega) (by omega)
            (by rw [hdp.2.2.2.2.1]; omega)
            hdp.2.2.2.2.2.2.1
            (fun t ht => by
              rw [hdp.2.2.2.2.2.1 _ (Or.inr (Or.inl (by omega))),
                hout1 _ (Or.inr (Or.inl (by omega)))]
              exact hoff_mem t ht)
            hdp.2.2.2.2.2.2.2
            (fun c hc => by
              rw [hdp.2.2.2.2.2.1 _ (Or.inr (Or.inr (by omega)))]
              exact hu1 c hc)
            (fun c hc => (hu_le_l c hc).trans (by omega))
            (hfit.of_le (by omega))
          have hstep_v : fillXVecStep (vecEnv, l) =
              (pascalDPProg dpEnv >>= fun _ =>
                accumPascalProg ⟨q, M_tot, lenBase, offBase, bufBase, uAccBase⟩ >>= fun _ =>
                pure (l + 1)) := rfl
          have hsafe_v : FillXVecSafe w (vecEnv, l) st1 := by
            have hld_le : l * d ≤ n * d := Nat.mul_le_mul_right d (by omega)
            dsimp only [FillXVecSafe, vecEnv]
            exact ⟨hfit.of_le (by omega), hfit.of_le (by rw [hvecAddr]; omega),
              hfit.of_le (by omega), hdp.1, hacc.1⟩
          refine ⟨hsafe_v, ?_, ?_, ?_, ?_⟩
          · rw [hstep_v]
            refine validHistory_bind_step hdp.2.1 ?_
            rw [clientState_width]
            exact validHistory_bind_step hacc.2.1 (validHistory_pure w _ _)
          · rw [hstep_v, memoryCost_bind', clientState_width 0, memoryCost_bind',
              memoryCost_pure, Nat.add_zero]
            have h1 := hdp.2.2.1; have h2 := hacc.2.2.1
            dsimp only [dpEnv, s_dp] at h1 h2 ⊢
            rw [← hD_def] at h1; omega
          · dsimp only [fillXVecWork, vecEnv]
            have h1 := hdp.2.2.2.1; have h2 := hacc.2.2.2.1
            dsimp only [dpEnv, s_dp] at h1 h2 ⊢
            rw [← hD_def] at h1; omega
          · rw [hstep_v, StateTransitionSpec.clientResult_bind,
              StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
              StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
              StateTransitionSpec.clientState_pure]
            refine ⟨rfl, hacc.2.2.2.2.1.trans (hdp.2.2.2.2.1.trans hfr1), fun addr haddr => ?_,
              fun addr ha1 ha2 => ?_, fun t ht => ?_, fun c hc => ?_⟩
            · rw [hacc.2.2.2.2.2.1 addr (by
                rcases haddr with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> [left; left; right; right] <;> omega),
                hdp.2.2.2.2.2.1 addr (by
                rcases haddr with h | ⟨_, _⟩ | ⟨_, _⟩ | h
                · exact Or.inl h
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                · exact Or.inr (Or.inr (by omega))
                · exact Or.inr (Or.inr (by omega)))]
              exact hout1 addr haddr
            · rw [hacc.2.2.2.2.2.1 addr (Or.inr (by omega)),
                hdp.2.2.2.2.2.1 addr (Or.inr (Or.inr (by omega)))]
              exact hx1 addr ha1 ha2
            · rw [hacc.2.2.2.2.2.1 _ (Or.inl (by omega))]
              exact hdp.2.2.2.2.2.2.1 t ht
            · obtain ⟨t, ht, idx, hidx, rfl⟩ := exists_pascal_block hc
              rw [hacc.2.2.2.2.2.2 t ht idx hidx]
              dsimp only [accAt]
              rw [dite_eq_left hc, dite_eq_left hc, Finset.sum_range_succ, dite_eq_left hl]
              congr 1
              exact (pascalConcat_getD_block (grp ⟨i, hi⟩ ⟨l, hl⟩) q ht hidx).symm)
        0 s1 ⟨rfl, hzfU.2.2.2.1.trans hfr', fun addr haddr => by
            rw [hzfU.2.2.2.2.1 addr (by
              rcases haddr with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> [left; left; right; right] <;> omega)]
            exact hout' addr haddr,
          fun addr ha1 ha2 => hzfU.2.2.2.2.1 addr (Or.inr (by omega)),
          fun t ht => by rw [hzfU.2.2.2.2.1 _ (Or.inl (by omega))]; exact hlen' t ht,
          fun c hc => by
            rw [hzfU.2.2.2.2.2 c hc]; dsimp only [accAt]; rw [dite_eq_left hc]; simp⟩
      set s2 := (Memory.spec 0).clientState s1 (iterate fillXVecStep vecEnv s 0)
      obtain ⟨_, hfr2, hout2, hx2, hlen2, hu2⟩ := hvec.2.2.2.2
      have hzfX := zeroFillProg_spec (xBase + i * d4) d4 s2 (by omega) (hfit.of_le (by omega))
      set s3 := (Memory.spec 0).clientState s2 (zeroFillProg (xBase + i * d4, d4))
      have hsc := scaleXRowProg_spec (w := w) (D := D) (q := q) (lenBase := lenBase)
        (offBase := offBase) (coeffBase := coeffBase) (uAccBase := uAccBase)
        (xRowBase := xBase + i * d4) a b (accAt s) s cBound s3
        (by omega) (by omega) (by omega) (by omega) (by rw [hzfX.2.2.2.1]; omega)
        (fun t ht => by rw [hzfX.2.2.2.2.1 _ (Or.inl (by omega))]; exact hlen2 t ht)
        (fun t ht => by
          rw [hzfX.2.2.2.2.1 _ (Or.inl (by omega)), hout2 _ (Or.inr (Or.inl (by omega)))]
          exact hoff_mem t ht)
        (fun t ht => by
          rw [hzfX.2.2.2.2.1 _ (Or.inl (by omega)), hout2 _ (Or.inl (by omega))]
          exact hcf_mem t ht)
        hcf_abs
        (fun c hc => by rw [hzfX.2.2.2.2.1 _ (Or.inl (by omega))]; exact hu2 c hc)
        (fun c hc => by
          dsimp only [accAt]; rw [dite_eq_left hc]
          obtain ⟨t, ht, idx, hidx, rfl⟩ := exists_pascal_block hc
          calc ∑ l' ∈ Finset.range s,
                (if hl' : l' < s then
                  (pascalConcat (grp ⟨i, hi⟩ ⟨l', hl'⟩) q).getD (pascalPrefixLen D t + idx) 0
                else 0)
              ≤ ∑ _l' ∈ Finset.range s, 1 := Finset.sum_le_sum fun l' _ => by
                split_ifs with hl'
                · rw [pascalConcat_getD_block _ q ht hidx,
                    list_getD_of_lt _ _ (by rw [pascalList_length]; exact hidx)]
                  exact pascalList_le_one D _ t _ (List.getElem_mem _)
                · exact Nat.zero_le 1
            _ = s := by simp)
        (hfit.of_le (by omega))
      have hstep_row : fillXRowStep (env, i) =
          (zeroFillProg (uAccBase, M_tot) >>= fun _ =>
            iterate fillXVecStep vecEnv s 0 >>= fun _ =>
            zeroFillProg (xBase + i * d4, d4) >>= fun _ =>
            scaleXRowProg ⟨q, lenBase, offBase, coeffBase, uAccBase, xBase + i * d4⟩ >>= fun _ =>
            pure (i + 1)) := rfl
      have hisd : (i * s) * d ≤ n * d := Nat.mul_le_mul_right d (by omega)
      have hsafe_row : FillXRowSafe w (env, i) st := by
        dsimp only [FillXRowSafe, env]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hzfU.1, hvec.1, hzfX.1, hsc.1⟩
      refine ⟨hsafe_row, ?_, ?_, ?_, ?_⟩
      · rw [hstep_row]
        refine validHistory_bind_step hzfU.2.1 ?_
        rw [clientState_width]
        refine validHistory_bind_step hvec.2.1 ?_
        rw [clientState_width]
        refine validHistory_bind_step hzfX.2.1 ?_
        rw [clientState_width]
        exact validHistory_bind_step hsc.2.1 (validHistory_pure w _ _)
      · rw [hstep_row, memoryCost_bind', clientState_width 0, memoryCost_bind', clientState_width 0,
          memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have h1 := hzfU.2.2.1; have h2 := hvec.2.2.1; have h3 := hzfX.2.2.1; have h4 := hsc.2.2.1
        dsimp only [s1, s2, s3, stepMem, vecEnv] at h1 h2 h3 h4 ⊢
        rw [← hM_def] at h4; omega
      · dsimp only [fillXRowWork, env]
        have h2 := hvec.2.2.2.1; have h4 := hsc.2.2.2.1
        dsimp only [s1, s2, s3, stepWork, vecEnv] at h2 h4 ⊢
        rw [← hM_def] at h4; omega
      · rw [hstep_row, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
        refine ⟨rfl, hsc.2.2.2.2.1.trans (hzfX.2.2.2.1.trans hfr2), fun addr haddr => ?_,
          fun t ht => ?_, fun i' hi' c => ?_⟩
        · rw [hsc.2.2.2.2.2.1 addr (by
              rcases haddr with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> [left; left; left; right] <;> omega),
            hzfX.2.2.2.2.1 addr (by
              rcases haddr with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> [left; left; left; right] <;> omega)]
          exact hout2 addr haddr
        · rw [hsc.2.2.2.2.2.1 _ (Or.inl (by omega)), hzfX.2.2.2.2.1 _ (Or.inl (by omega))]
          exact hlen2 t ht
        · by_cases hieq : i'.val = i
          · have hifin : i' = ⟨i, hi⟩ := Fin.ext hieq
            subst hifin
            by_cases hc : c.val < M_tot
            · obtain ⟨t, ht, idx, hidx, hc_eq⟩ := exists_pascal_block hc
              have haddr : xBase + i * d4 + c.val =
                  (xBase + i * d4) + (pascalPrefixLen D t + idx) := by omega
              rw [haddr, hsc.2.2.2.2.2.2 t ht idx hidx, padInnerLeft_apply_lt _ _ _ hc]
              congr 1
              have hfin : (⟨c.val, hc⟩ : Fin (pascalTotalLen D q)) =
                  ⟨pascalPrefixLen D t + idx, pascal_block_lt_total ht hidx⟩ := Fin.ext hc_eq
              rw [hfin, pascalLeftMat_block a b q grp ⟨i, hi⟩ ht hidx]
              congr 2
              dsimp only [accAt]
              rw [dite_eq_left (by omega), ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [dite_eq_left l.isLt, pascalConcat_getD_block _ q ht hidx]
            · dsimp only
              rw [hsc.2.2.2.2.2.1 _ (Or.inr (by omega)), hzfX.2.2.2.2.2 c.val c.isLt,
                padInnerLeft_apply_ge _ _ _ hc, signed_encode_eq]
              simp
          · have hlt_row : xBase + i'.val * d4 + c.val < xBase + i * d4 := by
              have h1 : (i'.val + 1) * d4 ≤ i * d4 := Nat.mul_le_mul_right d4 (by omega)
              rw [Nat.add_one_mul] at h1; omega
            rw [hsc.2.2.2.2.2.1 _ (Or.inl hlt_row), hzfX.2.2.2.2.1 _ (Or.inl hlt_row),
              hx2 _ (by omega) (by omega)]
            exact hdone' i' (by omega) c)
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, hlen_mem, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨_, hfr', hout', hlen', hdone'⟩ := houter.2.2.2.2
  exact ⟨houter.1, houter.2.1, houter.2.2.1, houter.2.2.2.1, hfr', hout', hlen',
    fun i c => hdone' i i.isLt c⟩

/-! ### 2. Realized `fillYBlockProg`: populates one `(d4 × N)` block of `padInnerRight` -/

/-- Copies `2 * buf[srcBase + idx]` to column `j` at `yOffColBase + idx * N`. -/
def copyYIdxStep (x : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let srcBase := Prod.fst (Prod.fst (Prod.fst x))
  let yOffColBase := Prod.snd (Prod.fst (Prod.fst x))
  let N := Prod.snd (Prod.fst x)
  let idx := Prod.snd x
  let v ← Memory.read (srcBase + idx)
  Memory.write (yOffColBase + idx * N) (2 * v)
  pure (idx + 1)

/-- Safety predicate for `copyYIdxStep`. -/
abbrev CopyYIdxSafe (w : ℕ) (x : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let srcBase := Prod.fst (Prod.fst (Prod.fst x))
  let yOffColBase := Prod.snd (Prod.fst (Prod.fst x))
  let N := Prod.snd (Prod.fst x)
  let idx := Prod.snd x
  Fits w 2 ∧ Fits w (srcBase + idx) ∧ Fits w (idx * N) ∧
  Fits w (yOffColBase + idx * N) ∧ Fits w (2 * s.mem (srcBase + idx)) ∧ Fits w (idx + 1)

theorem copyYIdxStep_realizes :
    Realizes .exact copyYIdxStep
      (appendWords (appendWords (appendWords wordWords wordWords) wordWords) wordWords)
      wordWords CopyYIdxSafe (fun _ _ => 0) := by
  unfold copyYIdxStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2

/-- Environment for copying all degree-`≤ q` blocks of one `Y` vector into column `j`. -/
structure CopyYColEnv where
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ
  /-- Block width `N`. -/ N : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the right matrix `Y'`. -/ yBase : ℕ
  /-- Target column index `j < N`. -/ j : ℕ

/-- Word encoding of `CopyYColEnv`. -/
word_enc_structure encCopyYColEnv : CopyYColEnv where
  q : wordWords, M_tot : wordWords, N : wordWords, lenBase : wordWords,
  offBase : wordWords, bufBase : wordWords, yBase : wordWords, j : wordWords

/-- One degree-`t` row step of `copyYColProg`. -/
def copyYRowStep (x : CopyYColEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let t := Prod.snd x
  let lt ← Memory.read (env.lenBase + t)
  let off ← Memory.read (env.offBase + t)
  let _ ← iterate copyYIdxStep
    ((env.bufBase + t * env.M_tot, env.yBase + off * env.N + env.j), env.N) lt 0
  pure (t + 1)

/-- Safety predicate for `copyYRowStep`. -/
abbrev CopyYRowSafe (w : ℕ) (x : CopyYColEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let t := Prod.snd x
  let lt := s.mem (env.lenBase + t)
  let off := s.mem (env.offBase + t)
  Fits w (env.lenBase + t) ∧ Fits w (env.offBase + t) ∧
  Fits w (t * env.M_tot) ∧ Fits w (env.bufBase + t * env.M_tot) ∧
  Fits w (off * env.N) ∧ Fits w (env.yBase + off * env.N) ∧
  Fits w (env.yBase + off * env.N + env.j) ∧ Fits w (t + 1) ∧
  iterationSafe copyYIdxStep CopyYIdxSafe w
    ((env.bufBase + t * env.M_tot, env.yBase + off * env.N + env.j), env.N) lt 0 s

theorem copyYRowStep_realizes :
    Realizes .exact copyYRowStep (appendWords encCopyYColEnv wordWords) wordWords
      CopyYRowSafe (fun x s => s.mem ((Prod.fst x).lenBase + Prod.snd x)) := by
  unfold copyYRowStep
  realize [copyYIdxStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.2.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2.2.2.2 (fun _ => rfl)
        (fun _ _ hs => ⟨h.2.2.2.1, h.2.2.2.2.2.2.1, hs⟩)

/-- Environment for `fillYBlockProg`. -/
structure FillYBlockEnv where
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Feature mode for `Y` (`0` OV, `2` CP). -/ modeY : ℕ
  /-- Maximum degree `q`. -/ q : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ
  /-- Padded inner dimension `4 ^ m`. -/ d4 : ℕ
  /-- Block width `N`. -/ N : ℕ
  /-- Base address of the block's first `Y` vector. -/ yVecBase : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the right matrix `Y'`. -/ yBase : ℕ

/-- Word encoding of `FillYBlockEnv`. -/
word_enc_structure encFillYBlockEnv : FillYBlockEnv where
  d : wordWords, D : wordWords, modeY : wordWords, q : wordWords, M_tot : wordWords,
  d4 : wordWords, N : wordWords, yVecBase : wordWords, lenBase : wordWords,
  offBase : wordWords, bufBase : wordWords, yBase : wordWords

/-- Populates column `j` of `Y'` via `pascalDPProg` and `copyYRowStep`. -/
def fillYColStep (x : FillYBlockEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let j := Prod.snd x
  let _ ← pascalDPProg ⟨env.d, env.D, env.modeY, env.q, env.M_tot,
    env.yVecBase + j * env.d, env.lenBase, env.bufBase⟩
  let _ ← iterate copyYRowStep
    ⟨env.q, env.M_tot, env.N, env.lenBase, env.offBase, env.bufBase, env.yBase, j⟩
    (env.q + 1) 0
  pure (j + 1)

/-- Safety predicate for `fillYColStep`. -/
abbrev FillYColSafe (w : ℕ) (x : FillYBlockEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let j := Prod.snd x
  let dpEnv : PascalDPEnv := ⟨env.d, env.D, env.modeY, env.q, env.M_tot,
    env.yVecBase + j * env.d, env.lenBase, env.bufBase⟩
  let s1 := (Memory.spec 0).clientState s (pascalDPProg dpEnv)
  Fits w (j * env.d) ∧ Fits w (env.yVecBase + j * env.d) ∧ Fits w (env.q + 1) ∧ Fits w (j + 1) ∧
  PascalDPSafe w dpEnv s ∧
  iterationSafe copyYRowStep CopyYRowSafe w
    ⟨env.q, env.M_tot, env.N, env.lenBase, env.offBase, env.bufBase, env.yBase, j⟩
    (env.q + 1) 0 s1

/-- Work function for `fillYColStep`. -/
def fillYColWork (x : FillYBlockEnv × ℕ) (s : Memory.State) : ℕ :=
  let env := Prod.fst x
  let j := Prod.snd x
  let dpEnv : PascalDPEnv := ⟨env.d, env.D, env.modeY, env.q, env.M_tot,
    env.yVecBase + j * env.d, env.lenBase, env.bufBase⟩
  let s1 := (Memory.spec 0).clientState s (pascalDPProg dpEnv)
  pascalDPWork dpEnv s +
    iterationWork copyYRowStep (fun y st => st.mem ((Prod.fst y).lenBase + Prod.snd y))
      ⟨env.q, env.M_tot, env.N, env.lenBase, env.offBase, env.bufBase, env.yBase, j⟩
      (env.q + 1) 0 s1

theorem fillYColStep_realizes :
    Realizes .exact fillYColStep (appendWords encFillYBlockEnv wordWords) wordWords
      FillYColSafe fillYColWork := by
  unfold fillYColStep
  realize [pascalDPProg_realizes, copyYRowStep_realizes]
  all_goals first
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | exact iterationSafe_imp h.2.2.2.2.2 (fun _ => rfl) (fun _ _ hs => hs)
    | (dsimp only [fillYColWork]
       apply Nat.add_le_add_left; apply le_of_eq
       apply iterationWork_congr_env; intro _ _; rfl)

/-- Populates `[yBase, yBase + d4 * N)` with `padInnerRight (pascalRightMat q Y_blk)`. -/
def fillYBlockProg (env : FillYBlockEnv) : Memory.Prog ℕ := do
  let _ ← zeroFillProg (env.yBase, env.d4 * env.N)
  iterate fillYColStep env env.N 0

/-- Safety predicate for `fillYBlockProg`. -/
abbrev FillYBlockSafe (w : ℕ) (env : FillYBlockEnv) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.yBase, env.d4 * env.N))
  Fits w (env.d4 * env.N) ∧ ZeroFillSafe w (env.yBase, env.d4 * env.N) s ∧
  iterationSafe fillYColStep FillYColSafe w env env.N 0 s1

/-- Work function for `fillYBlockProg`. -/
def fillYBlockWork (env : FillYBlockEnv) (s : Memory.State) : ℕ :=
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (env.yBase, env.d4 * env.N))
  env.d4 * env.N + iterationWork fillYColStep fillYColWork env env.N 0 s1

theorem fillYBlockProg_realizes :
    Realizes .exact fillYBlockProg encFillYBlockEnv wordWords FillYBlockSafe fillYBlockWork := by
  unfold fillYBlockProg
  realize [zeroFillProg_realizes, fillYColStep_realizes]
  · exact h.1
  · exact h.2.1
  · exact iterationSafe_imp h.2.2 (fun _ => rfl) (fun _ _ hs => hs)
  · dsimp only [fillYBlockWork]
    apply Nat.add_le_add_left; apply le_of_eq
    apply iterationWork_congr_env; intro _ _; rfl

/-- Exact specification of `fillYBlockProg`. -/
theorem fillYBlockProg_spec {w d modeY q d4 N yVecBase lenBase offBase bufBase yBase : ℕ}
    (Y_blk : Fin N → Fin d → Bool) (s₀ : Memory.State)
    (hmode : modeY ≤ 2)
    (hd4 : pascalTotalLen (if modeY = 0 then d else d + d) q ≤ d4)
    (hyv_disj : yVecBase + N * d ≤ lenBase)
    (hlen_disj : lenBase + q + 1 ≤ offBase)
    (hoff_disj : offBase + q + 1 ≤ bufBase)
    (hbuf_disj : bufBase + (q + 1) * pascalTotalLen (if modeY = 0 then d else d + d) q ≤ yBase)
    (hfr : yBase + d4 * N ≤ s₀.frontier)
    (hY_mem : ∀ (j : Fin N) (k : Fin d), s₀.mem (yVecBase + j.val * d + k.val) =
      if Y_blk j k then 1 else 0)
    (hoff_mem : ∀ t ≤ q, s₀.mem (offBase + t) =
      pascalPrefixLen (if modeY = 0 then d else d + d) t)
    (hfit : Fits w (yBase + d4 * N +
      (q + 1) * pascalTotalLen (if modeY = 0 then d else d + d) q +
      N * d + N + 2 * d + q + 16)) :
    let D := if modeY = 0 then d else d + d
    let M_tot := pascalTotalLen D q
    let env : FillYBlockEnv :=
      ⟨d, D, modeY, q, M_tot, d4, N, yVecBase, lenBase, offBase, bufBase, yBase⟩
    let Y_mod : Fin N → Fin D → Bool := fun j => modeVec modeY (Y_blk j)
    FillYBlockSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillYBlockProg env)) ∧
    memoryCost (fillYBlockProg env) s₀ ≤
      d4 * N + N * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot)) ∧
    fillYBlockWork env s₀ ≤
      d4 * N + N * ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1) ∧
    let s' := (Memory.spec 0).clientState s₀ (fillYBlockProg env)
    s'.frontier = s₀.frontier ∧
    (∀ addr, addr < lenBase ∨ (lenBase + q + 1 ≤ addr ∧ addr < bufBase) ∨
        (bufBase + (q + 1) * M_tot ≤ addr ∧ addr < yBase) ∨ yBase + d4 * N ≤ addr →
        s'.mem addr = s₀.mem addr) ∧
    (∀ (c : Fin d4) (j : Fin N),
      s'.mem (yBase + c.val * N + j.val) =
        Signed.encode (padInnerRight (D' := d4) (pascalRightMat q Y_mod) c j)) := by
  dsimp only
  set D := if modeY = 0 then d else d + d with hD_def
  set M_tot := pascalTotalLen D q with hM_def
  let env : FillYBlockEnv :=
    ⟨d, D, modeY, q, M_tot, d4, N, yVecBase, lenBase, offBase, bufBase, yBase⟩
  let Y_mod : Fin N → Fin D → Bool := fun j => modeVec modeY (Y_blk j)
  let outPred : ℕ → Prop := fun addr =>
    addr < lenBase ∨ (lenBase + q + 1 ≤ addr ∧ addr < bufBase) ∨
      (bufBase + (q + 1) * M_tot ≤ addr ∧ addr < yBase) ∨ yBase + d4 * N ≤ addr
  have hzf := zeroFillProg_spec yBase (d4 * N) s₀ hfr (hfit.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s₀ (zeroFillProg (yBase, d4 * N))
  have hch_le : ∀ t ≤ q, D.choose t ≤ M_tot := fun t ht => by
    rw [hM_def, pascalTotalLen_eq]
    exact Finset.single_le_sum (f := fun r => D.choose r) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  let InvCol : ℕ → ℕ → Memory.State → Prop := fun jDone jCur st =>
    jDone = jCur ∧ st.frontier = s₀.frontier ∧
    (∀ addr, outPred addr → st.mem addr = s₀.mem addr) ∧
    (∀ (c : Fin d4) (j : Fin N), j.val < jDone →
      st.mem (yBase + c.val * N + j.val) =
        Signed.encode (padInnerRight (D' := d4) (pascalRightMat q Y_mod) c j)) ∧
    (∀ (c : Fin d4) (j : Fin N), jDone ≤ j.val → st.mem (yBase + c.val * N + j.val) = 0)
  have hcols := iterate_spec_full fillYColStep FillYColSafe fillYColWork env
    ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot))
    ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1)) N InvCol
    (fun j hj jCur st ⟨rfl, hfr', hout', hdone', hzero'⟩ => by
      have hj_mul : (j + 1) * d ≤ N * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_one_mul] at hj_mul
      have hdp := pascalDPProg_spec (w := w) modeY q M_tot
        (yVecBase + j * d) lenBase bufBase (Y_blk ⟨j, hj⟩) st
        hmode le_rfl (by omega) (by omega) (by omega)
        (fun k => by rw [hout' _ (Or.inl (by omega))]; exact hY_mem ⟨j, hj⟩ k)
        (hfit.of_le (by omega))
      set dpEnv : PascalDPEnv := ⟨d, D, modeY, q, M_tot, yVecBase + j * d, lenBase, bufBase⟩
      set s_dp := (Memory.spec 0).clientState st (pascalDPProg dpEnv)
      let copyEnv : CopyYColEnv := ⟨q, M_tot, N, lenBase, offBase, bufBase, yBase, j⟩
      let InvRow : ℕ → ℕ → Memory.State → Prop := fun tDone tCur st1 =>
        tDone = tCur ∧ st1.frontier = s₀.frontier ∧
        (∀ addr, addr < yBase ∨ yBase + d4 * N ≤ addr → st1.mem addr = s_dp.mem addr) ∧
        (∀ (c : Fin d4) (j' : Fin N), j'.val ≠ j →
          st1.mem (yBase + c.val * N + j'.val) = st.mem (yBase + c.val * N + j'.val)) ∧
        (∀ t < tDone, ∀ idx < D.choose t,
          st1.mem (yBase + (pascalPrefixLen D t + idx) * N + j) =
            2 * (pascalList D (Y_mod ⟨j, hj⟩) t).getD idx 0) ∧
        (∀ (c : Fin d4), M_tot ≤ c.val → st1.mem (yBase + c.val * N + j) = 0)
      have hrows := iterate_spec_full copyYRowStep CopyYRowSafe
        (fun y st1 => st1.mem ((Prod.fst y).lenBase + Prod.snd y)) copyEnv
        (2 + 2 * M_tot) M_tot (q + 1) InvRow
        (fun t ht tCur st1 ⟨rfl, hfr1, hout1, hother1, hdone1, hpad1⟩ => by
          have htq : t ≤ q := by omega
          have hlen_t : st1.mem (lenBase + t) = D.choose t := by
            rw [hout1 _ (Or.inl (by omega))]; exact hdp.2.2.2.2.2.2.1 t htq
          have hoff_t : st1.mem (offBase + t) = pascalPrefixLen D t := by
            rw [hout1 _ (Or.inl (by omega)),
              hdp.2.2.2.2.2.1 _ (Or.inr (Or.inl (by omega))),
              hout' _ (Or.inr (Or.inl (by omega)))]
            exact hoff_mem t htq
          have hoff_le : pascalPrefixLen D t + D.choose t ≤ M_tot := by
            rw [hM_def, pascalTotalLen_eq_prefixLen, ← pascalPrefixLen_succ]
            exact pascalPrefixLen_mono (Nat.succ_le_succ htq)
          have hoffN : (pascalPrefixLen D t + D.choose t) * N ≤ d4 * N :=
            Nat.mul_le_mul_right N (hoff_le.trans hd4)
          rw [Nat.add_mul] at hoffN
          have htmul : t * M_tot + M_tot ≤ (q + 1) * M_tot := by
            have h1 : (t + 1) * M_tot ≤ (q + 1) * M_tot := Nat.mul_le_mul_right M_tot (by omega)
            rw [Nat.add_one_mul] at h1; omega
          set srcB := bufBase + t * M_tot
          set yOff := yBase + pascalPrefixLen D t * N + j
          let InvIdx : ℕ → ℕ → Memory.State → Prop := fun iDone iCur st2 =>
            iDone = iCur ∧ st2.frontier = s₀.frontier ∧
            (∀ addr, addr < yBase ∨ yBase + d4 * N ≤ addr → st2.mem addr = s_dp.mem addr) ∧
            (∀ (c : Fin d4) (j' : Fin N),
              (j'.val ≠ j ∨ c.val < pascalPrefixLen D t ∨ pascalPrefixLen D t + iDone ≤ c.val) →
              st2.mem (yBase + c.val * N + j'.val) = st1.mem (yBase + c.val * N + j'.val)) ∧
            (∀ idx < iDone, st2.mem (yBase + (pascalPrefixLen D t + idx) * N + j) =
              2 * (pascalList D (Y_mod ⟨j, hj⟩) t).getD idx 0)
          have hidxLoop := iterate_spec_full copyYIdxStep CopyYIdxSafe (fun _ _ => 0)
            ((srcB, yOff), N) 2 0 (D.choose t) InvIdx
            (fun idx hidx iCur st2 ⟨rfl, hfr2, hout2, hpres2, hdi2⟩ => by
              have hch_t := hch_le t htq
              have hsrc_val : st2.mem (srcB + idx) =
                  (pascalList D (Y_mod ⟨j, hj⟩) t).getD idx 0 := by
                rw [hout2 _ (Or.inl (by omega))]
                exact hdp.2.2.2.2.2.2.2 t htq idx hidx
              have hval_le1 : (pascalList D (Y_mod ⟨j, hj⟩) t).getD idx 0 ≤ 1 := by
                rw [list_getD_of_lt _ _ (by rw [pascalList_length]; exact hidx)]
                exact pascalList_le_one D _ t _ (List.getElem_mem _)
              have hdst_eq : yOff + idx * N = yBase + (pascalPrefixLen D t + idx) * N + j := by
                dsimp only [yOff]; rw [Nat.add_mul]; omega
              have hdst_lt : yOff + idx * N < yBase + d4 * N := by
                have h1 : (pascalPrefixLen D t + idx + 1) * N ≤ d4 * N :=
                  Nat.mul_le_mul_right N (by omega)
                rw [Nat.add_one_mul] at h1; omega
              have hidxN : idx * N ≤ d4 * N := Nat.mul_le_mul_right N (by omega)
              have hstep_i : copyYIdxStep (((srcB, yOff), N), idx) =
                  (Memory.read (srcB + idx) >>= fun v =>
                    Memory.write (yOff + idx * N) (2 * v) >>= fun _ => pure (idx + 1)) := rfl
              refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
                  hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
                  by dsimp only; rw [hsrc_val]; exact hfit.of_le (by omega),
                  hfit.of_le (by dsimp only; omega)⟩, ?_, ?_, le_rfl, ?_⟩
              · rw [hstep_i]
                refine validHistory_read_bind (by omega) ?_
                rw [hsrc_val]
                exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
                  (validHistory_pure w _ _)
              · rw [hstep_i, memoryCost_bind', memoryCost_read, clientState_read,
                  clientResult_read, memoryCost_bind', memoryCost_write, memoryCost_pure]
              · rw [hstep_i, StateTransitionSpec.clientResult_bind, clientResult_read,
                  clientState_read, StateTransitionSpec.clientResult_bind, clientState_write,
                  StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
                  clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
                  clientState_write, StateTransitionSpec.clientState_pure, hsrc_val, hdst_eq]
                refine ⟨rfl, hfr2, fun addr ha => ?_, fun c j' hcond => ?_, fun i' hi' => ?_⟩
                · dsimp only
                  rw [Function.update_of_ne (by omega)]
                  exact hout2 addr ha
                · dsimp only
                  have hne_addr : yBase + c.val * N + j'.val ≠
                      yBase + (pascalPrefixLen D t + idx) * N + j := by
                    intro heq
                    have hsum : c.val * N + j'.val = (pascalPrefixLen D t + idx) * N + j := by omega
                    have hNpos : 0 < N := by omega
                    have hmod : j'.val = j := by
                      have h1 := congrArg (· % N) hsum
                      rw [Nat.add_comm (c.val * N), Nat.add_mul_mod_self_right,
                        Nat.mod_eq_of_lt j'.isLt, Nat.add_comm ((pascalPrefixLen D t + idx) * N),
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj] at h1
                      exact h1
                    have hdiv : c.val = pascalPrefixLen D t + idx := by
                      have h1 := congrArg (· / N) hsum
                      rw [Nat.add_comm (c.val * N), Nat.add_mul_div_right _ _ hNpos,
                        Nat.div_eq_of_lt j'.isLt, Nat.zero_add,
                        Nat.add_comm ((pascalPrefixLen D t + idx) * N),
                        Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt hj, Nat.zero_add] at h1
                      exact h1
                    rcases hcond with h | h | h <;> omega
                  rw [Function.update_of_ne hne_addr]
                  exact hpres2 c j' (by rcases hcond with h | h | h <;> omega)
                · dsimp only
                  by_cases hieq : i' = idx
                  · subst hieq; simp
                  · have hne : yBase + (pascalPrefixLen D t + i') * N + j ≠
                        yBase + (pascalPrefixLen D t + idx) * N + j := by
                      intro heq
                      have hmul : (pascalPrefixLen D t + i') * N =
                          (pascalPrefixLen D t + idx) * N := by omega
                      have hNpos : 0 < N := by omega
                      have := Nat.eq_of_mul_eq_mul_right hNpos hmul
                      omega
                    rw [Function.update_of_ne hne]
                    exact hdi2 i' (by omega))
            0 st1 ⟨rfl, hfr1, hout1, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          have hstep_r : copyYRowStep (copyEnv, t) =
              (Memory.read (lenBase + t) >>= fun lt =>
                Memory.read (offBase + t) >>= fun off =>
                iterate copyYIdxStep ((bufBase + t * M_tot, yBase + off * N + j), N) lt 0 >>=
                fun _ => pure (t + 1)) := rfl
          have hsafe_r : CopyYRowSafe w (copyEnv, t) st1 := by
            dsimp only [CopyYRowSafe, copyEnv]
            rw [hlen_t, hoff_t]
            exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
              hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
              hfit.of_le (by omega), hfit.of_le (by omega), hidxLoop.1⟩
          refine ⟨hsafe_r, ?_, ?_, by dsimp only [copyEnv]; rw [hlen_t]; exact hch_le t htq, ?_⟩
          · rw [hstep_r]
            refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
            rw [hlen_t, hoff_t]
            exact validHistory_bind_step hidxLoop.2.1 (validHistory_pure w _ _)
          · rw [hstep_r, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              hlen_t, hoff_t, memoryCost_bind', memoryCost_pure, Nat.add_zero]
            have h1 : memoryCost (iterate copyYIdxStep ((srcB, yOff), N) (D.choose t) 0) st1 ≤
                D.choose t * 2 := hidxLoop.2.2.1
            have h2 := hch_le t htq
            dsimp only [srcB, yOff] at h1; omega
          · rw [hstep_r, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, hlen_t, hoff_t, StateTransitionSpec.clientResult_bind,
              StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
              clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
              clientResult_read, clientState_read, hlen_t, hoff_t,
              StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
            obtain ⟨_, hfr2, hout2, hpres2, hdi2⟩ := hidxLoop.2.2.2.2
            refine ⟨rfl, hfr2, hout2, fun c j' hj' => ?_, fun t' ht' idx hidx => ?_,
              fun c hc => ?_⟩
            · rw [hpres2 c j' (Or.inl hj')]; exact hother1 c j' hj'
            · by_cases hteq : t' = t
              · subst hteq; exact hdi2 idx hidx
              · have hlt_c : pascalPrefixLen D t' + idx < pascalPrefixLen D t := by
                  have h1 := pascalPrefixLen_mono (D := D) (show t' + 1 ≤ t by omega)
                  rw [pascalPrefixLen_succ] at h1; omega
                have hc_lt : pascalPrefixLen D t' + idx < d4 :=
                  (pascal_block_lt_total (by omega) hidx).trans_le hd4
                rw [hpres2 ⟨pascalPrefixLen D t' + idx, hc_lt⟩ ⟨j, hj⟩ (Or.inr (Or.inl hlt_c))]
                exact hdone1 t' (by omega) idx hidx
            · rw [hpres2 c ⟨j, hj⟩ (Or.inr (Or.inr (by omega)))]
              exact hpad1 c hc)
        0 s_dp ⟨rfl, hdp.2.2.2.2.1.trans hfr', fun _ _ => rfl,
          fun c j' _ => hdp.2.2.2.2.2.1 _ (Or.inr (Or.inr (by omega))),
          fun _ h => absurd h (Nat.not_lt_zero _),
          fun c _ => by
            rw [hdp.2.2.2.2.2.1 _ (Or.inr (Or.inr (by omega)))]
            exact hzero' c ⟨j, hj⟩ le_rfl⟩
      have hstep_c : fillYColStep (env, j) =
          (pascalDPProg dpEnv >>= fun _ =>
            iterate copyYRowStep copyEnv (q + 1) 0 >>= fun _ => pure (j + 1)) := rfl
      have hsafe_c : FillYColSafe w (env, j) st := by
        dsimp only [FillYColSafe, env]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hdp.1, hrows.1⟩
      refine ⟨hsafe_c, ?_, ?_, ?_, ?_⟩
      · rw [hstep_c]
        refine validHistory_bind_step hdp.2.1 ?_
        rw [clientState_width]
        exact validHistory_bind_step hrows.2.1 (validHistory_pure w _ _)
      · rw [hstep_c, memoryCost_bind', clientState_width 0, memoryCost_bind',
          memoryCost_pure, Nat.add_zero]
        have h1 := hdp.2.2.1; have h2 := hrows.2.2.1
        dsimp only [dpEnv, copyEnv, s_dp] at h1 h2 ⊢
        rw [← hD_def] at h1; omega
      · dsimp only [fillYColWork, env]
        have h1 := hdp.2.2.2.1; have h2 := hrows.2.2.2.1
        dsimp only [dpEnv, copyEnv, s_dp] at h1 h2 ⊢
        rw [← hD_def] at h1; omega
      · rw [hstep_c, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr1, hout1, hother1, hdone1, hpad1⟩ := hrows.2.2.2.2
        refine ⟨rfl, hfr1, fun addr ha => ?_, fun c j' hj' => ?_, fun c j' hj' => ?_⟩
        · rw [hout1 addr (by
            rcases ha with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> [left; left; left; right] <;> omega),
            hdp.2.2.2.2.2.1 addr (by
              rcases ha with h | ⟨_, _⟩ | ⟨_, _⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inr (by omega))
              · exact Or.inr (Or.inr (by omega)))]
          exact hout' addr ha
        · by_cases hjeq : j'.val = j
          · have hjfin : j' = ⟨j, hj⟩ := Fin.ext hjeq
            subst hjfin
            by_cases hc : c.val < M_tot
            · obtain ⟨t, ht, idx, hidx, hc_eq⟩ := exists_pascal_block hc
              rw [hc_eq, hdone1 t (by omega) idx hidx, padInnerRight_apply_lt _ _ _ hc]
              have hfin : (⟨c.val, hc⟩ : Fin (pascalTotalLen D q)) =
                  ⟨pascalPrefixLen D t + idx, pascal_block_lt_total ht hidx⟩ := Fin.ext hc_eq
              rw [hfin, pascalRightMat_block q Y_mod ⟨j, hj⟩ ht hidx, signed_encode_eq]
              simp
            · rw [hpad1 c (by omega), padInnerRight_apply_ge _ _ _ hc, signed_encode_eq]; simp
          · rw [hother1 c j' hjeq]; exact hdone' c j' (by omega)
        · rw [hother1 c j' (by omega)]; exact hzero' c j' (by omega))
    0 s1 ⟨rfl, hzf.2.2.2.1, fun addr ha => hzf.2.2.2.2.1 addr (by
        rcases ha with h | ⟨_, _⟩ | ⟨_, _⟩ | h <;> [left; left; left; right] <;> omega),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun c j _ => by
        have hlt : c.val * N + j.val < d4 * N := by
          have h1 : (c.val + 1) * N ≤ d4 * N := Nat.mul_le_mul_right N c.isLt
          rw [Nat.add_one_mul] at h1; omega
        have haddr : yBase + c.val * N + j.val = yBase + (c.val * N + j.val) := by omega
        rw [haddr]; exact hzf.2.2.2.2.2 _ hlt⟩
  have hprog_eq : fillYBlockProg env =
      (zeroFillProg (yBase, d4 * N) >>= fun _ => iterate fillYColStep env N 0) := rfl
  refine ⟨⟨hfit.of_le (by dsimp only [env]; omega), hzf.1, hcols.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [hprog_eq]
    refine validHistory_bind_step hzf.2.1 ?_
    rw [clientState_width]; exact hcols.2.1
  · rw [hprog_eq, memoryCost_bind', clientState_width 0]
    have h1 := hzf.2.2.1; have h2 := hcols.2.2.1
    dsimp only [s1] at h2 ⊢
    rw [← hD_def, ← hM_def]; omega
  · dsimp only [fillYBlockWork, env]
    have h2 := hcols.2.2.2.1; dsimp only [s1, env] at h2 ⊢
    rw [← hD_def, ← hM_def]; omega
  · rw [hprog_eq, StateTransitionSpec.clientState_bind]
    obtain ⟨_, hfr', hout', hdone', _⟩ := hcols.2.2.2.2
    exact ⟨hfr', hout', fun c j => hdone' c j j.isLt⟩

end Papers.arxiv_2410_22477
