module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19415.SizeReductionQuery
public import Papers.arxiv_2412_19415.TableLookup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# DIPS Main Theorem (Theorem 1, `sampling structure for WSS`)

This module combines two levels of size reduction (`SizeReductionQuery.lean`, Lemma 3) with the
table-lookup base case (`TableLookup.lean`, Lemma 4) and global background rebuilding
(`BackgroundRebuild.lean`) to construct the complete dynamic Poisson $\pi$ps sampling index **DIPS**
and prove **Theorem 1** (`sampling structure for WSS`, `main.tex:559-566`) of Jinchao Huang and Sibo
Wang, *DIPS: Optimal Dynamic Index for Poisson $\pi$ps Sampling* (`arXiv:2412.19415`).

## Architecture (`main.tex:559-566`)

Fixing base $b = 2$, for each window base size $N_0 \ge 64$:
- **Level 2 (`tableLookupChunkMethod`)**: handles chunks of width
  $L_1 = \max(2, \lceil \log_2 \lceil \log_2 N_0 \rceil \rceil)$ with normalized weights in
  $(1, 2^{3 L_1}]$ via `TableLookupState 2 3 L1` (`localSpace = 3k + 6`, `queryConst = 7`,
  `updConst = 10`), sharing a single precomputed lookup table of size
  `sharedTableSpace 2 3 L1 ≤ tableLinearConst 2 * N0` (`sharedTableSpace_double_log_le`).
- **Level 1 (`dipsLevel1ChunkMethod`)**: lifts Level 2 via one level of `SizeReductionState`
  (`SizeReductionState.toChunkMethod`) to handle chunks of width
  $L_0 = \max(2, \lceil \log_2 N_0 \rceil) \le 2^{L_1}$ with normalized weights in
  $(1, 4 N_0 \cdot 2^{L_0}]$, keeping `sharedSpace ≤ tableLinearConst 2 * N0` and all local
  space/query/update constants independent of $N_0$.
- **Level 0 (`dipsIndex`)**: lifts `dipsChunkFamily` via `SizeReductionState.toWindowedCore` and
  de-amortizes via `deamortize`, yielding a `DynamicPPSIndex α` with universal constants
  independent of `α`, $|\mathcal{S}|$, $w$, and $c$:
  - $O(n)$ space and $O(n)$ initialization time;
  - Exact `ppsPMF` sampling in $O(1)$ expected query time;
  - Strict $O(1)$ worst-case `changeWeight`, `insert`, and `delete` step count.

## Main definitions

* `Papers.arxiv_2412_19415.tableLookupChunkMethod`: Level-2 table-lookup `ChunkMethod`.
* `Papers.arxiv_2412_19415.dipsLevel1ChunkMethod`: Level-1 size-reduced `ChunkMethod`.
* `Papers.arxiv_2412_19415.dipsChunkFamily`: uniform `ChunkMethodFamily 2` for DIPS.
* `Papers.arxiv_2412_19415.dipsIndex`: the full dynamic DIPS `DynamicPPSIndex α`.

## Main results

* `Papers.arxiv_2412_19415.theorem_dips_main`: **Theorem 1**
  (`sampling structure for WSS`, `main.tex:564-566`).
* `Papers.arxiv_2412_19415.dips_concrete_example`: concrete non-degenerate joint non-vacuity
  verification of `dipsIndex` on a 4-element weighted set on `Fin 4`.
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal

/-! ### Section 1: Two-Level Composition (`main.tex:559-563`) -/

/-- Level-2 chunk-level PPS method backed by `TableLookupState b d m` (`main.tex:460-557`),
with per-chunk space `3 * k + 6`, shared table space `sharedTableSpace b d m`, expected query time
`≤ 7`, and worst-case update time `≤ 10`. -/
noncomputable def tableLookupChunkMethod (b d m : ℕ) : ChunkMethod b m (b ^ (d * m) : ℝ) where
  State := TableLookupState b d m
  Valid := fun s => s.Valid ∧ s.paramC = 1
  elems := fun s => s.active
  weight := fun s => s.weights
  localSpace := fun s => s.localSpace
  sharedSpace := sharedTableSpace b d m
  spaceConst := 3
  spaceConst0 := 6
  queryConst := 7
  updConst := 10
  empty := TableLookupState.empty 1
  query := TableLookupState.query
  changeWeight := TableLookupState.changeWeight
  insert := TableLookupState.insert
  delete := TableLookupState.delete
  valid_base := fun hs k hk => ⟨hs.1.weight_gt_one k hk, hs.1.weight_le_bound k hk⟩
  localSpace_le := fun hs => by rw [hs.1.localSpace_eq]
  valid_empty :=
    ⟨⟨TableLookupState.valid_empty zero_lt_one le_rfl, TableLookupState.empty_paramC 1⟩,
      TableLookupState.empty_active 1⟩
  query_spec := fun {s} hs => by
    have hq := TableLookupState.query_spec hs.1
    refine ⟨?_, by simpa using hq.2⟩
    have hΦ : s.toPPSInstance hs.1 =
        ⟨s.active, s.weights, 1, zero_lt_one, le_rfl,
          fun k hk => by linarith [hs.1.weight_gt_one k hk]⟩ := by
      have he := TableLookupState.toPPSInstance_elems hs.1
      have hw := TableLookupState.toPPSInstance_weight hs.1
      have hc := (TableLookupState.toPPSInstance_paramC hs.1).trans hs.2
      cases hinst : s.toPPSInstance hs.1
      rw [hinst] at he hw hc
      subst he; subst hw; subst hc; rfl
    rw [hq.1, hΦ]
  valid_changeWeight := fun hs hk hw1 hw2 => by
    have h := TableLookupState.valid_changeWeight hs.1 hk hw1 hw2
    exact ⟨⟨h.1, h.2.2.2.1.trans hs.2⟩, h.2.1, h.2.2.1, le_of_eq h.2.2.2.2.2⟩
  valid_insert := fun hs hk hw1 hw2 => by
    have h := TableLookupState.valid_insert hs.1 hk hw1 hw2
    exact ⟨⟨h.1, h.2.2.2.1.trans hs.2⟩, h.2.1, h.2.2.1, le_of_eq h.2.2.2.2.2⟩
  valid_delete := fun hs hk => by
    have h := TableLookupState.valid_delete hs.1 hk
    exact ⟨⟨h.1, h.2.2.2.1.trans hs.2⟩, h.2.1, h.2.2.1, le_of_eq h.2.2.2.2.2⟩

/-- Level-1 chunk method for window base size `N0`: applies one level of size reduction
(`SizeReductionState.toChunkMethod`) over the Level-2 lookup table `tableLookupChunkMethod 2 3 L1`
with `L1 = max 2 (Nat.clog 2 (Nat.clog 2 N0))`, reducing chunk width from
`L0 = max 2 (Nat.clog 2 N0)` to `L1` while sharing the single global table of size
`≤ tableLinearConst 2 * N0` (`main.tex:559-562`). -/
noncomputable def dipsLevel1ChunkMethod (N0 : ℕ) :
    ChunkMethod 2 (max 2 (Nat.clog 2 N0)) ((4 * N0 : ℝ) * (2 : ℝ) ^ (max 2 (Nat.clog 2 N0))) :=
  let L0 := max 2 (Nat.clog 2 N0)
  let L1 := max 2 (Nat.clog 2 (Nat.clog 2 N0))
  have hL1_pos : 0 < L1 := by omega
  have hL0_le_pow : L0 ≤ 2 ^ L1 := by
    refine max_le ?_ ?_
    · exact (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (le_max_left 2 _))
    · exact (Nat.le_pow_clog (by decide) (Nat.clog 2 N0)).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right 2 _))
  have hL_le : L0 ≤ 4 * 2 ^ L1 := by omega
  have hmaxW_nat : L0 * 2 ^ L1 ≤ 2 ^ (3 * L1) := by
    calc L0 * 2 ^ L1 ≤ 2 ^ L1 * 2 ^ L1 := Nat.mul_le_mul_right _ hL0_le_pow
      _ = 2 ^ (L1 + L1) := (pow_add 2 L1 L1).symm
      _ ≤ 2 ^ (3 * L1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmaxW_in : (L0 : ℝ) * (2 : ℝ) ^ L1 ≤ ((2 : ℕ) ^ (3 * L1) : ℝ) := by
    exact_mod_cast hmaxW_nat
  SizeReductionState.toChunkMethod L0 ((4 * N0 : ℝ) * (2 : ℝ) ^ L0)
    (tableLookupChunkMethod 2 3 L1) (by decide) hL1_pos hL_le hmaxW_in

/-- Uniform Level-1 `ChunkMethodFamily 2` for DIPS, with all local space, query, and update
constants independent of the window size `N0` and shared table space `≤ tableLinearConst 2 * N0`.
-/
noncomputable def dipsChunkFamily : SizeReductionState.ChunkMethodFamily 2 where
  preConst := tableLinearConst 2
  spaceConst := 17
  spaceConst0 := 12
  queryConst := SizeReductionState.queryTimeBound 2 7
  updConst := 60
  method := fun N0 _ => dipsLevel1ChunkMethod N0
  sharedSpace_le := fun N0 hN0 => by
    unfold dipsLevel1ChunkMethod
    rw [SizeReductionState.toChunkMethod_sharedSpace]
    exact sharedTableSpace_double_log_le 2 (by decide) (by omega)
  spaceConst_le := fun N0 _ => by
    unfold dipsLevel1ChunkMethod
    rw [SizeReductionState.toChunkMethod_spaceConst]
    exact le_rfl
  spaceConst0_le := fun N0 _ => by
    unfold dipsLevel1ChunkMethod
    rw [SizeReductionState.toChunkMethod_spaceConst0]
  queryConst_le := fun N0 _ => by
    unfold dipsLevel1ChunkMethod
    rw [SizeReductionState.toChunkMethod_queryConst]
    exact le_rfl
  updConst_le := fun N0 _ => by
    unfold dipsLevel1ChunkMethod
    rw [SizeReductionState.toChunkMethod_updConst]
    exact le_rfl

/-- The complete **DIPS** dynamic Poisson $\pi$ps sampling index (`main.tex:559-566`): two levels
of size reduction (`SizeReductionState`) bottoming out in table lookup (`TableLookupState`) and
de-amortized via global background rebuilding (`deamortize`). -/
@[expose] noncomputable def dipsIndex (α : Type*) [DecidableEq α] : DynamicPPSIndex α :=
  deamortize (SizeReductionState.toWindowedCore α (by decide) dipsChunkFamily)

/-! ### Section 2: Theorem 1 (`sampling structure for WSS`, `main.tex:564-566`) -/

/-- **Theorem 1 (`sampling structure for WSS`, `main.tex:564-566`)**:
There exist universal constants `C_sp, C_sp0, C_init, C_init0, C_q, C_upd : ℕ` (independent of the
element type `α`, set cardinality $n = |\mathcal{S}|$, weights $w$, and scaling parameter
$c \in (0, 1]$) such that the dynamic index `dipsIndex α` maintains any dynamic Poisson $\pi$ps
sampling instance $\Phi = \langle \mathcal{S}, w, c \rangle$ with:
1. Linear initialization time `≤ C_init * |S| + C_init0`;
2. Linear space `≤ C_sp * |S| + C_sp0` at every reachable state;
3. Exact `ppsPMF` sampling in $O(1)$ expected query time `≤ C_q`;
4. Strict $O(1)$ worst-case `changeWeight`, `insert`, and `delete` step count `≤ C_upd`
   (which strengthens the paper's $O(1)$ expected update guarantee). -/
theorem theorem_dips_main.{u} :
    ∃ (C_sp C_sp0 C_init C_init0 C_q C_upd : ℕ),
      ∀ (α : Type u) [DecidableEq α],
        let idx := dipsIndex α
        (∀ (S : Finset α) (w : α → ℝ) (c : ℝ), 0 < c → c ≤ 1 → (∀ v ∈ S, 0 ≤ w v) →
          let r := idx.init S w c
          idx.Valid r.1 ∧ idx.elems r.1 = S ∧ (∀ v ∈ S, idx.weight r.1 v = w v) ∧
            idx.paramC r.1 = c ∧ r.2 ≤ C_init * S.card + C_init0) ∧
        (∀ s, idx.Valid s → idx.space s ≤ C_sp * (idx.elems s).card + C_sp0) ∧
        (∀ s, idx.Valid s →
          ∃ (hc0 : 0 < idx.paramC s) (hc1 : idx.paramC s ≤ 1)
            (hw : ∀ v ∈ idx.elems s, 0 ≤ idx.weight s v),
            let Φ : PPSInstance α := ⟨idx.elems s, idx.weight s, idx.paramC s, hc0, hc1, hw⟩
            (idx.query s).output = ppsPMF Φ ∧ (idx.query s).expectedTime ≤ C_q) ∧
        (∀ s v wNew, idx.Valid s → v ∈ idx.elems s → 0 ≤ wNew →
          let r := idx.changeWeight s v wNew
          idx.Valid r.1 ∧ idx.elems r.1 = idx.elems s ∧
            (∀ u ∈ idx.elems s, idx.weight r.1 u = Function.update (idx.weight s) v wNew u) ∧
            idx.paramC r.1 = idx.paramC s ∧ r.2 ≤ C_upd) ∧
        (∀ s v wNew, idx.Valid s → v ∉ idx.elems s → 0 ≤ wNew →
          let r := idx.insert s v wNew
          idx.Valid r.1 ∧ idx.elems r.1 = Insert.insert v (idx.elems s) ∧
            (∀ u ∈ Insert.insert v (idx.elems s),
              idx.weight r.1 u = Function.update (idx.weight s) v wNew u) ∧
            idx.paramC r.1 = idx.paramC s ∧ r.2 ≤ C_upd) ∧
        (∀ s v, idx.Valid s → v ∈ idx.elems s →
          let r := idx.delete s v
          idx.Valid r.1 ∧ idx.elems r.1 = (idx.elems s).erase v ∧
            (∀ u ∈ (idx.elems s).erase v, idx.weight r.1 u = idx.weight s u) ∧
            idx.paramC r.1 = idx.paramC s ∧ r.2 ≤ C_upd) :=
  lemma_size_reduction.{u} (by decide) dipsChunkFamily

/-! ### Section 3: Concrete Non-Degenerate Joint Non-Vacuity Verification -/

/-- Joint non-vacuity verification of **Theorem 1** (`dipsIndex`) on a concrete 4-element weighted
set `Fin 4` with mixed zero and non-uniform positive weights `![0, 3/2, 4, 9]` and $c = 1/2$:
exercises `init`, `space`, `query` (exact `ppsPMF`), `changeWeight`, `delete`, and `insert` in
sequence. -/
theorem dips_concrete_example :
    let idx := dipsIndex (Fin 4)
    let S0 : Finset (Fin 4) := {0, 1, 2}
    let w0 : Fin 4 → ℝ := ![0, 3 / 2, 4, 9]
    let r0 := idx.init S0 w0 (1 / 2)
    let r1 := idx.insert r0.1 3 9
    let r2 := idx.changeWeight r1.1 1 5
    let r3 := idx.delete r2.1 0
    idx.Valid r0.1 ∧ idx.Valid r1.1 ∧ idx.Valid r2.1 ∧ idx.Valid r3.1 ∧
      idx.elems r3.1 = {1, 2, 3} ∧ idx.weight r3.1 1 = 5 ∧ idx.weight r3.1 3 = 9 ∧
      ∃ (hc0 : 0 < idx.paramC r3.1) (hc1 : idx.paramC r3.1 ≤ 1)
        (hw : ∀ v ∈ idx.elems r3.1, 0 ≤ idx.weight r3.1 v),
        (idx.query r3.1).output =
          ppsPMF ⟨idx.elems r3.1, idx.weight r3.1, idx.paramC r3.1, hc0, hc1, hw⟩ := by
  obtain ⟨_, _, _, _, _, _, h⟩ := theorem_dips_main.{0}
  obtain ⟨hInit, _, hQuery, hChg, hIns, hDel⟩ := h (Fin 4)
  dsimp only
  set idx := dipsIndex (Fin 4)
  set S0 : Finset (Fin 4) := {0, 1, 2}
  set w0 : Fin 4 → ℝ := ![0, 3 / 2, 4, 9]
  set r0 := idx.init S0 w0 (1 / 2)
  set r1 := idx.insert r0.1 3 9
  set r2 := idx.changeWeight r1.1 1 5
  set r3 := idx.delete r2.1 0
  have hw0 : ∀ v ∈ S0, 0 ≤ w0 v := by
    intro v _
    fin_cases v <;> norm_num [w0]
  have hr0 := hInit S0 w0 (1 / 2) (by norm_num) (by norm_num) hw0
  have h3not : (3 : Fin 4) ∉ idx.elems r0.1 := by rw [hr0.2.1]; decide
  have hr1 := hIns r0.1 3 9 hr0.1 h3not (by norm_num)
  have h1mem : (1 : Fin 4) ∈ idx.elems r1.1 := by rw [hr1.2.1, hr0.2.1]; decide
  have hr2 := hChg r1.1 1 5 hr1.1 h1mem (by norm_num)
  have h0mem : (0 : Fin 4) ∈ idx.elems r2.1 := by rw [hr2.2.1, hr1.2.1, hr0.2.1]; decide
  have hr3 := hDel r2.1 0 hr2.1 h0mem
  have he3 : idx.elems r3.1 = {1, 2, 3} := by rw [hr3.2.1, hr2.2.1, hr1.2.1, hr0.2.1]; decide
  have hw3_1 : idx.weight r3.1 1 = 5 := by
    have h1_in3 : (1 : Fin 4) ∈ (idx.elems r2.1).erase 0 := by rw [← hr3.2.1, he3]; decide
    rw [hr3.2.2.1 1 h1_in3, hr2.2.2.1 1 h1mem, Function.update_self]
  have hw3_3 : idx.weight r3.1 3 = 9 := by
    have h3_in3 : (3 : Fin 4) ∈ (idx.elems r2.1).erase 0 := by rw [← hr3.2.1, he3]; decide
    have h3_in1 : (3 : Fin 4) ∈ Insert.insert 3 (idx.elems r0.1) := Finset.mem_insert_self _ _
    have h3_in2 : (3 : Fin 4) ∈ idx.elems r1.1 := hr1.2.1.symm ▸ h3_in1
    rw [hr3.2.2.1 3 h3_in3, hr2.2.2.1 3 h3_in2, Function.update_of_ne (by decide),
      hr1.2.2.1 3 h3_in1, Function.update_self]
  obtain ⟨hc0, hc1, hw, hq, _⟩ := hQuery r3.1 hr3.1
  exact ⟨hr0.1, hr1.1, hr2.1, hr3.1, he3, hw3_1, hw3_3, hc0, hc1, hw, hq⟩

/-- Concrete non-degenerate joint non-vacuity check for **Lemma 4** (`lemma_table_lookup`) at
`b = 2, d = 3, m = 2` with distinct weights `w = ![2, 5]` and `c = 1/2`. -/
theorem table_lookup_concrete_example :
    let w : Fin 2 → ℝ := ![2, 5]
    let res := TableLookupState.init (b := 2) (d := 3) (m := 2) Finset.univ w (1 / 2)
    sharedTableSpace 2 3 2 ≤ 2 ^ ((4 + 2 * (3 + 1) * Nat.clog 2 2) * 2 ^ 2) ∧
      res.1.Valid ∧ (∀ hs : res.1.Valid,
        res.1.query.output = ppsPMF (res.1.toPPSInstance hs) ∧
        res.1.query.expectedTime ≤ 7) := by
  have h := lemma_table_lookup (b := 2) (d := 3) (m := 2) (by decide) (by decide)
    ![2, 5] (1 / 2) (by norm_num) (by norm_num)
    (fun v => by fin_cases v <;> norm_num)
    (fun v => by fin_cases v <;> norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end Papers.arxiv_2412_19415
