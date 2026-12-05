module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantized Primal-Dual Scaling Algorithm for MHVC (Claim 11 Core Analysis)

This module formalizes the synchronous quantized power-of-`2` primal-dual scaling iteration
underlying **Claim 11** (`clm:MWHVCAlgorithmComplexity`, Ben-Basat–Even–Kawarabayashi–Schwartzman,
PODC 2019) on any finite hypergraph `H : FinHypergraph V E` with rank `≤ f`, maximum degree `≤ Δ`,
nonempty hyperedges, and positive weights `w : V → ℝ` (`1 ≤ w v ≤ W`).

Key results:
- `pdIter_invariant`: maintains primal-dual feasibility (`∑_{e ∋ v} y_t(e) = w(v) - r_t(v)`) and
  active load bound (`∑_{e ∈ E_act(v)} 2^{-E_t(e)} ≤ r_t(v)`).
- `pdIter_kStep_le`: every step's quantized rescaling exponent satisfies
  `kStep t v ≤ Nat.clog 2 (Nat.ceil (1 / δ))`, ensuring `O(log log(W + 1/δ))`-bit `CONGEST`
  messages.
- `pdIter_approx`: upon termination (`∀ e, eAct T e = false`), the frozen vertex set `C` is a
  hypergraph vertex cover with `coverWeight w C ≤ (f + ε) * coverWeight w OPT`.
- `pdIter_terminates`: every hyperedge becomes covered within
  `pdMaxIters f Δ δ q = Nat.clog 2 (max Δ 1) / q + 4 * f * 2 ^ q * Nat.clog 2 (Nat.ceil (1 / δ))
  + 2` iterations.
-/

public section

namespace Papers.arxiv_2402_13985

section PrimalDualIteration

/-- Number of iterations sufficient for the quantized primal-dual algorithm to cover every
hyperedge of a hypergraph with rank `≤ f`, maximum degree `≤ Δ`, freeze slack `δ ∈ (0, 1)`, and
growth exponent `q ≥ 2`. -/
@[expose] noncomputable def pdMaxIters (f Δ : ℕ) (δ : ℝ) (q : ℕ) : ℕ :=
  Nat.clog 2 (max Δ 1) / q + 4 * f * 2 ^ q * Nat.clog 2 (Nat.ceil (1 / δ)) + 2

/-- Closed-form formula for `pdMaxIters`. -/
theorem pdMaxIters_eq (f Δ : ℕ) (δ : ℝ) (q : ℕ) :
    pdMaxIters f Δ δ q =
      Nat.clog 2 (max Δ 1) / q + 4 * f * 2 ^ q * Nat.clog 2 (Nat.ceil (1 / δ)) + 2 := rfl

/-- Quantized log-weight `⌊log₂ ⌊w(v)⌋₊⌋` of a vertex weight `w v ≥ 1`. -/
@[expose] noncomputable def pdLogWeight (x : ℝ) : ℕ :=
  Nat.log 2 (Nat.floor x)

/-- State of the quantized primal-dual scaling algorithm after `t` iterations. -/
structure PDState (V E : Type*) where
  /-- Whether vertex `v` is still active (`false` means `v` has frozen into the cover). -/
  vAct : V → Bool
  /-- Residual weight `r_t(v) ≥ 0`. -/
  res : V → ℝ
  /-- Whether hyperedge `e` is still uncovered (`∀ v ∈ H.verts e, vAct v = true`). -/
  eAct : E → Bool
  /-- Integer working-dual exponent `E_t(e)` so that `z_t(e) = 2 ^ (-E_t(e))`. -/
  exp : E → ℤ
  /-- Committed dual variable `y_t(e) ≥ 0`. -/
  dual : E → ℝ

/-- Active working-dual load `S_t(v) = ∑_{e ∋ v, eAct e} 2 ^ (-E_t(e))` on vertex `v`. -/
@[expose] noncomputable def pdLoad {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (st : PDState V E) (v : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ st.eAct e = true),
    (2 : ℝ) ^ (-st.exp e)

/-- Sum expression for `pdLoad`. -/
theorem pdLoad_eq_sum {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (st : PDState V E) (v : V) :
    pdLoad H st v =
      ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ st.eAct e = true),
        (2 : ℝ) ^ (-st.exp e) := rfl

/-- Tightness predicate for vertex `v` at growth exponent `q`: `v` is active and
`S_t(v) ≥ r_t(v) / (2 * 2 ^ q)`. -/
@[expose] noncomputable def pdTight {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (q : ℕ) (st : PDState V E) (v : V) : Bool :=
  let _ := Classical.propDecidable (st.vAct v = true ∧ st.res v / (2 * (2 : ℝ) ^ q) ≤ pdLoad H st v)
  decide (st.vAct v = true ∧ st.res v / (2 * (2 : ℝ) ^ q) ≤ pdLoad H st v)

/-- Hit predicate for hyperedge `e`: `e` is active and contains at least one tight vertex. -/
@[expose] noncomputable def pdHit {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (q : ℕ) (st : PDState V E) (e : E) : Bool :=
  decide (st.eAct e = true ∧ ∃ v ∈ H.verts e, pdTight H q st v = true)

/-- Next residual weight `r_{t+1}(v) = r_t(v) - ∑_{e ∋ v, hit_t(e)} 2 ^ (-E_t(e))`. -/
@[expose] noncomputable def pdNextRes {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (q : ℕ) (st : PDState V E) (v : V) : ℝ :=
  st.res v - ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ pdHit H q st e = true),
    (2 : ℝ) ^ (-st.exp e)

/-- Formula for `pdNextRes`. -/
theorem pdNextRes_eq {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (q : ℕ) (st : PDState V E) (v : V) :
    pdNextRes H q st v =
      st.res v - ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ pdHit H q st e = true),
        (2 : ℝ) ^ (-st.exp e) := rfl

/-- Smallest `k : ℕ` with `r_t(v) ≤ 2 ^ k * r_{t+1}(v)` (when `v` stays active; `0` otherwise). -/
@[expose] noncomputable def pdKStep {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (δ : ℝ) (q : ℕ) (st : PDState V E) (v : V) : ℕ :=
  let r' := pdNextRes H q st v
  let _ := Classical.propDecidable (st.vAct v = true ∧ δ * w v < r' ∧ 0 < r')
  if h : st.vAct v = true ∧ δ * w v < r' ∧ 0 < r' then
    have hex : ∃ k : ℕ, st.res v ≤ (2 : ℝ) ^ k * r' := by
      obtain ⟨k, hk⟩ := exists_nat_gt (st.res v / r')
      refine ⟨k, ?_⟩
      have h1 : st.res v / r' ≤ (2 : ℝ) ^ k :=
        (le_of_lt hk).trans (by exact_mod_cast le_of_lt Nat.lt_two_pow_self)
      exact (div_le_iff₀ h.2.2).mp h1
    let _ := Classical.decPred (fun k : ℕ => st.res v ≤ (2 : ℝ) ^ k * r')
    Nat.find hex
  else 0

/-- Initial state `pdInit H w Δ` before iteration `0`. -/
@[expose] noncomputable def pdInit {V E : Type*}
    (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) : PDState V E where
  vAct _ := true
  res v := w v
  eAct _ := true
  exp e :=
    if h : (H.verts e).Nonempty then
      (Nat.clog 2 (max Δ 1) : ℤ) -
        ((((H.verts e).image (fun v => pdLogWeight (w v))).min' (h.image _)) : ℤ)
    else (Nat.clog 2 (max Δ 1) : ℤ)
  dual _ := 0

/-- One synchronous primal-dual iteration `pdStep H w δ q st`. -/
@[expose] noncomputable def pdStep {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (δ : ℝ) (q : ℕ) (st : PDState V E) : PDState V E :=
  let vAct' : V → Bool := fun v =>
    let _ := Classical.propDecidable (st.vAct v = true ∧ δ * w v < pdNextRes H q st v)
    decide (st.vAct v = true ∧ δ * w v < pdNextRes H q st v)
  let eAct' : E → Bool := fun e =>
    decide (st.eAct e = true ∧ ∀ v ∈ H.verts e, vAct' v = true)
  let kMax : E → ℕ := fun e =>
    if h : (H.verts e).Nonempty then
      ((H.verts e).image (pdKStep H w δ q st)).max' (h.image _)
    else 0
  { vAct := vAct'
    res := pdNextRes H q st
    eAct := eAct'
    exp := fun e =>
      if st.eAct e = true then
        if pdHit H q st e = true then st.exp e + (kMax e : ℤ)
        else st.exp e - (q : ℤ)
      else st.exp e
    dual := fun e =>
      if pdHit H q st e = true then st.dual e + (2 : ℝ) ^ (-st.exp e)
      else st.dual e }

/-- State of the quantized primal-dual iteration after `t` iterations. -/
@[expose] noncomputable def pdIter {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (δ : ℝ) (q : ℕ) : ℕ → PDState V E
  | 0 => pdInit H w Δ
  | t + 1 => pdStep H w δ q (pdIter H w Δ δ q t)

/-- Frozen vertex cover produced after `T` iterations (`{v | vAct T v = false}`). -/
@[expose] noncomputable def pdCover {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (δ : ℝ) (q T : ℕ) : Finset V :=
  Finset.univ.filter fun v => (pdIter H w Δ δ q T).vAct v = false

/-- Initial vertex activity of `pdInit`. -/
@[simp] theorem pdInit_vAct {V E : Type*} (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (v : V) :
    (pdInit H w Δ).vAct v = true := rfl

/-- Initial residual weight of `pdInit`. -/
@[simp] theorem pdInit_res {V E : Type*} (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (v : V) :
    (pdInit H w Δ).res v = w v := rfl

/-- Initial hyperedge activity of `pdInit`. -/
@[simp] theorem pdInit_eAct {V E : Type*} (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (e : E) :
    (pdInit H w Δ).eAct e = true := rfl

/-- Initial hyperedge exponent of `pdInit`. -/
theorem pdInit_exp {V E : Type*} (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (e : E) :
    (pdInit H w Δ).exp e =
      if h : (H.verts e).Nonempty then
        (Nat.clog 2 (max Δ 1) : ℤ) -
          ((((H.verts e).image (fun v => pdLogWeight (w v))).min' (h.image _)) : ℤ)
      else (Nat.clog 2 (max Δ 1) : ℤ) := rfl

/-- Zero-step equation for `pdIter`. -/
@[simp] theorem pdIter_zero {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (δ : ℝ) (q : ℕ) :
    pdIter H w Δ δ q 0 = pdInit H w Δ := rfl

/-- Successor-step equation for `pdIter`. -/
theorem pdIter_succ {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (Δ : ℕ) (δ : ℝ) (q t : ℕ) :
    pdIter H w Δ δ q (t + 1) = pdStep H w δ q (pdIter H w Δ δ q t) := rfl

/-- Residual weight projection of `pdStep`. -/
@[simp] theorem pdStep_res {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (δ : ℝ) (q : ℕ) (st : PDState V E) (v : V) :
    (pdStep H w δ q st).res v = pdNextRes H q st v := rfl

/-- Vertex activity projection of `pdStep`. -/
theorem pdStep_vAct {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (δ : ℝ) (q : ℕ) (st : PDState V E) (v : V) :
    (pdStep H w δ q st).vAct v =
      (let _ := Classical.propDecidable (st.vAct v = true ∧ δ * w v < pdNextRes H q st v)
       decide (st.vAct v = true ∧ δ * w v < pdNextRes H q st v)) := rfl

/-- Hyperedge activity projection of `pdStep`. -/
theorem pdStep_eAct {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (δ : ℝ) (q : ℕ) (st : PDState V E) (e : E) :
    (pdStep H w δ q st).eAct e =
      decide (st.eAct e = true ∧ ∀ v ∈ H.verts e, (pdStep H w δ q st).vAct v = true) := rfl

/-- Hyperedge exponent projection of `pdStep`. -/
theorem pdStep_exp {V E : Type*} [Fintype E] [DecidableEq V]
    (H : FinHypergraph V E) (w : V → ℝ) (δ : ℝ) (q : ℕ) (st : PDState V E) (e : E) :
    (pdStep H w δ q st).exp e =
      if st.eAct e = true then
        if pdHit H q st e = true then
          st.exp e + ((if h : (H.verts e).Nonempty then
            ((H.verts e).image (pdKStep H w δ q st)).max' (h.image _) else 0) : ℤ)
        else st.exp e - (q : ℤ)
      else st.exp e := by
  dsimp only [pdStep]
  split_ifs <;> simp

/-- Membership characterization of `pdCover`. -/
@[simp] theorem mem_pdCover_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {w : V → ℝ} {Δ : ℕ} {δ : ℝ} {q T : ℕ} {v : V} :
    v ∈ pdCover H w Δ δ q T ↔ (pdIter H w Δ δ q T).vAct v = false := by
  simp [pdCover]

@[simp] theorem pdTight_eq_true_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {q : ℕ} {st : PDState V E} {v : V} :
    pdTight H q st v = true ↔ st.vAct v = true ∧ st.res v / (2 * (2 : ℝ) ^ q) ≤ pdLoad H st v := by
  simp only [pdTight, decide_eq_true_eq]

@[simp] theorem pdHit_eq_true_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {q : ℕ} {st : PDState V E} {e : E} :
    pdHit H q st e = true ↔ st.eAct e = true ∧ ∃ v ∈ H.verts e, pdTight H q st v = true := by
  simp only [pdHit, decide_eq_true_eq]

@[simp] theorem pdStep_vAct_eq_true_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {w : V → ℝ} {δ : ℝ} {q : ℕ} {st : PDState V E} {v : V} :
    (pdStep H w δ q st).vAct v = true ↔ st.vAct v = true ∧ δ * w v < pdNextRes H q st v := by
  simp only [pdStep, decide_eq_true_eq]

@[simp] theorem pdStep_vAct_eq_false_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {w : V → ℝ} {δ : ℝ} {q : ℕ} {st : PDState V E} {v : V} :
    (pdStep H w δ q st).vAct v = false ↔ ¬ (st.vAct v = true ∧ δ * w v < pdNextRes H q st v) := by
  simp only [pdStep, decide_eq_false_iff_not]

@[simp] theorem pdStep_eAct_eq_true_iff {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {w : V → ℝ} {δ : ℝ} {q : ℕ} {st : PDState V E} {e : E} :
    (pdStep H w δ q st).eAct e = true ↔
      st.eAct e = true ∧ ∀ v ∈ H.verts e, (pdStep H w δ q st).vAct v = true := by
  simp only [pdStep, decide_eq_true_eq]

private lemma pdLogWeight_bounds {x : ℝ} (hx : 1 ≤ x) :
    ((2 ^ pdLogWeight x : ℕ) : ℝ) ≤ x ∧ x < ((2 ^ (pdLogWeight x + 1) : ℕ) : ℝ) := by
  have hfl_pos : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
  have h1 : 2 ^ pdLogWeight x ≤ Nat.floor x := Nat.pow_log_le_self 2 (by omega)
  have h2 : Nat.floor x < 2 ^ (pdLogWeight x + 1) := Nat.lt_pow_succ_log_self (by omega) _
  constructor
  · exact (by exact_mod_cast h1 : ((2 ^ pdLogWeight x : ℕ) : ℝ) ≤ (Nat.floor x : ℝ)).trans
      (Nat.floor_le (by linarith))
  · exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (show Nat.floor x + 1 ≤ _ by omega))

/-- Core invariants maintained at every iteration `t` of `pdIter`. -/
theorem pdIter_invariant {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {Δ q : ℕ} (hq : 2 ≤ q)
    (hdeg : H.HasMaxDegLe Δ) (hne : ∀ e : E, (H.verts e).Nonempty)
    {w : V → ℝ} (hw : ∀ v : V, 1 ≤ w v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ t : ℕ,
      let st := pdIter H w Δ δ q t
      (∀ v, 0 ≤ st.res v ∧ st.res v ≤ w v) ∧
      (∀ v, st.vAct v = true → δ * w v < st.res v) ∧
      (∀ v, st.vAct v = false → st.res v ≤ δ * w v) ∧
      (∀ e, st.eAct e = true ↔ ∀ v ∈ H.verts e, st.vAct v = true) ∧
      (∀ e, 0 ≤ st.dual e) ∧
      (∀ v, ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e), st.dual e = w v - st.res v) ∧
      (∀ v, st.vAct v = true → pdLoad H st v ≤ st.res v) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hα_ge : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
    have : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
    exact_mod_cast this
  have hα_pos : (0 : ℝ) < (2 : ℝ) ^ q := by linarith
  intro t
  induction t with
  | zero =>
    dsimp only [pdIter, pdInit]
    refine ⟨fun v => ⟨by linarith [hw v], le_rfl⟩,
      fun v _ => by nlinarith [hw v],
      fun v h => by simp at h,
      fun e => by simp,
      fun _ => le_rfl,
      fun v => by simp,
      fun v _ => ?_⟩
    dsimp only [pdLoad]
    have hterm : ∀ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ true = true),
        (2 : ℝ) ^ (-((Nat.clog 2 (max Δ 1) : ℤ) -
          (((H.verts e).image (fun u => pdLogWeight (w u))).min' ((hne e).image _) : ℤ))) ≤
          w v / (max Δ 1 : ℝ) := by
      intro e he
      have hve : v ∈ H.verts e := (Finset.mem_filter.mp he).2.1
      set bm := ((H.verts e).image (fun u => pdLogWeight (w u))).min' ((hne e).image _)
      have hbm_le : bm ≤ pdLogWeight (w v) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hve)
      have hpow_num : (2 : ℝ) ^ (bm : ℤ) ≤ w v := by
        rw [zpow_natCast]
        have h1 : (2 : ℝ) ^ bm ≤ (2 : ℝ) ^ pdLogWeight (w v) :=
          pow_le_pow_right₀ (by norm_num) hbm_le
        have h2 := (pdLogWeight_bounds (hw v)).1
        exact_mod_cast h1.trans (by simpa using h2)
      have hpow_den : (max Δ 1 : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (max Δ 1) : ℤ) := by
        rw [zpow_natCast]
        exact_mod_cast Nat.le_pow_clog (by omega) (max Δ 1)
      have hsub : -((Nat.clog 2 (max Δ 1) : ℤ) - (bm : ℤ)) =
          (bm : ℤ) - (Nat.clog 2 (max Δ 1) : ℤ) := by ring
      rw [hsub, zpow_sub₀ (ne_of_gt h2pos)]
      have hmax_pos : (0 : ℝ) < (max Δ 1 : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 (max Δ 1) : ℤ) := zpow_pos h2pos _
      rw [div_le_div_iff₀ hden_pos hmax_pos]
      calc (2 : ℝ) ^ (bm : ℤ) * (max Δ 1 : ℝ)
          ≤ w v * (max Δ 1 : ℝ) := mul_le_mul_of_nonneg_right hpow_num (le_of_lt hmax_pos)
        _ ≤ w v * (2 : ℝ) ^ (Nat.clog 2 (max Δ 1) : ℤ) :=
            mul_le_mul_of_nonneg_left hpow_den (by linarith [hw v])
    have hsum_le : ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ true = true),
        (2 : ℝ) ^ (-(if h : (H.verts e).Nonempty then
          (Nat.clog 2 (max Δ 1) : ℤ) -
            (((H.verts e).image (fun u => pdLogWeight (w u))).min' (h.image _) : ℤ)
          else (Nat.clog 2 (max Δ 1) : ℤ))) ≤
        ∑ _e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ true = true),
          w v / (max Δ 1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      rw [dite_eq_left_of_eq_true (eq_true (hne e))]
      exact hterm e he
    refine hsum_le.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun e : E => v ∈ H.verts e ∧
      true = true)).card ≤ max Δ 1 := by
      have heq : Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ true = true) =
          Finset.univ.filter (fun e : E => v ∈ H.verts e) := by ext e; simp
      rw [heq]
      exact (FinHypergraph.hasMaxDegLe_iff.mp hdeg v).trans (le_max_left Δ 1)
    have hcard_r : ((Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ true = true)).card : ℝ) ≤
        (max Δ 1 : ℝ) := by exact_mod_cast hcard
    have hmax_pos : (0 : ℝ) < (max Δ 1 : ℝ) := by positivity
    calc ((Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ true = true)).card : ℝ) *
          (w v / (max Δ 1 : ℝ))
        ≤ (max Δ 1 : ℝ) * (w v / (max Δ 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_r (div_nonneg (by linarith [hw v]) (le_of_lt hmax_pos))
      _ = w v := mul_div_cancel₀ _ (ne_of_gt hmax_pos)
  | succ t ih =>
    set st := pdIter H w Δ δ q t
    obtain ⟨hres_b, hact_gt, hfrz_le, heAct_iff, hdual_nn, hdual_sum, hload_le⟩ := ih
    -- Helper: `pdHit H q st e = true → st.eAct e = true`.
    have hhit_act : ∀ e, pdHit H q st e = true → st.eAct e = true := fun e h =>
      (decide_eq_true_eq.mp h).1
    -- Helper: if `st.vAct v = false`, no incident hyperedge is hit, so `pdNextRes = st.res v`.
    have hres_frz : ∀ v, st.vAct v = false → pdNextRes H q st v = st.res v := by
      intro v hv
      dsimp only [pdNextRes]
      have hemp : Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ pdHit H q st e = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e _ ⟨hve, hhit⟩
        have h1 := (heAct_iff e).mp (hhit_act e hhit) v hve
        rw [hv] at h1; exact Bool.false_ne_true h1
      rw [hemp, Finset.sum_empty, sub_zero]
    -- Helper: for every `v`, `0 ≤ pdNextRes H q st v ≤ st.res v`.
    have hres_next : ∀ v, 0 ≤ pdNextRes H q st v ∧ pdNextRes H q st v ≤ st.res v := by
      intro v
      have hsum_nn : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧
        pdHit H q st e = true),
          (2 : ℝ) ^ (-st.exp e) :=
        Finset.sum_nonneg fun _ _ => le_of_lt (zpow_pos h2pos _)
      refine ⟨?_, by dsimp only [pdNextRes]; linarith⟩
      cases hv : st.vAct v
      · rw [hres_frz v hv]; exact (hres_b v).1
      · have hsub : Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ pdHit H q st e = true) ⊆
            Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ st.eAct e = true) := by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he.1, hhit_act e he.2⟩
        have hsum_le : ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧
          pdHit H q st e = true),
            (2 : ℝ) ^ (-st.exp e) ≤ pdLoad H st v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (zpow_pos h2pos _)
        have hl := hload_le v hv
        dsimp only [pdNextRes]; linarith
    refine ⟨fun v => ⟨(hres_next v).1, (hres_next v).2.trans (hres_b v).2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact (pdStep_vAct_eq_true_iff.mp hv).2
    · intro v hv
      have hnot := pdStep_vAct_eq_false_iff.mp hv
      cases hprev : st.vAct v
      · change pdNextRes H q st v ≤ δ * w v
        rw [hres_frz v hprev]; exact hfrz_le v hprev
      · change pdNextRes H q st v ≤ δ * w v
        by_contra hgt; push Not at hgt
        exact hnot ⟨hprev, hgt⟩
    · intro e
      change (pdStep H w δ q st).eAct e = true ↔ _
      rw [pdStep_eAct_eq_true_iff]
      constructor
      · exact fun h => h.2
      · intro hall
        refine ⟨(heAct_iff e).mpr fun v hve => (pdStep_vAct_eq_true_iff.mp (hall v hve)).1, hall⟩
    · intro e
      change 0 ≤ if pdHit H q st e = true then st.dual e + (2 : ℝ) ^ (-st.exp e) else st.dual e
      split_ifs
      · linarith [hdual_nn e, zpow_pos h2pos (-st.exp e)]
      · exact hdual_nn e
    · intro v
      change ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e),
          (if pdHit H q st e = true then st.dual e + (2 : ℝ) ^ (-st.exp e) else st.dual e) =
        w v - pdNextRes H q st v
      have hsplit : ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e),
            (if pdHit H q st e = true then st.dual e + (2 : ℝ) ^ (-st.exp e) else st.dual e) =
          (∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e), st.dual e) +
          ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ pdHit H q st e = true),
            (2 : ℝ) ^ (-st.exp e) := by
        have h1 : ∀ e : E,
            (if pdHit H q st e = true then st.dual e + (2 : ℝ) ^ (-st.exp e) else st.dual e) =
              st.dual e + if pdHit H q st e = true then (2 : ℝ) ^ (-st.exp e) else 0 := by
          intro e; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hve : v ∈ H.verts e <;> by_cases hhit : pdHit H q st e = true <;>
          simp [hve, hhit]
      rw [hsplit, hdual_sum v]
      dsimp only [pdNextRes]
      ring
    · -- Active load invariant `pdLoad H (pdStep ...) v ≤ pdNextRes H q st v`.
      intro v hv_next
      have hv_prev : st.vAct v = true := (pdStep_vAct_eq_true_iff.mp hv_next).1
      have hr'_gt : δ * w v < pdNextRes H q st v := (pdStep_vAct_eq_true_iff.mp hv_next).2
      have hr'_pos : 0 < pdNextRes H q st v := lt_trans (mul_pos hδ0 (by linarith [hw v])) hr'_gt
      have hsub_act : Finset.univ.filter (fun e : E => v ∈ H.verts e ∧
        (pdStep H w δ q st).eAct e = true) ⊆
          Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ st.eAct e = true) := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he.1, (pdStep_eAct_eq_true_iff.mp he.2).1⟩
      by_cases htgt : pdTight H q st v = true
      · -- Tight case: every active `e ∋ v` is hit and scales down by at least `2 ^ (-pdKStep v)`.
        set kv := pdKStep H w δ q st v
        have hkv_spec : st.res v ≤ (2 : ℝ) ^ kv * pdNextRes H q st v := by
          dsimp only [kv, pdKStep]
          rw [dite_eq_left_of_eq_true (eq_true ⟨hv_prev, hr'_gt, hr'_pos⟩)]
          exact Nat.find_spec (p := fun k : ℕ => st.res v ≤ (2 : ℝ) ^ k * pdNextRes H q st v) _
        have hterm : ∀ e ∈ Finset.univ.filter (fun e : E =>
              v ∈ H.verts e ∧ (pdStep H w δ q st).eAct e = true),
            (2 : ℝ) ^ (-(pdStep H w δ q st).exp e) ≤
              (2 : ℝ) ^ (-(kv : ℤ)) * (2 : ℝ) ^ (-st.exp e) := by
          intro e he
          obtain ⟨hve, he'⟩ := (Finset.mem_filter.mp he).2
          have he_prev : st.eAct e = true := (Finset.mem_filter.mp (hsub_act he)).2.2
          have hhit_e : pdHit H q st e = true := pdHit_eq_true_iff.mpr ⟨he_prev, v, hve, htgt⟩
          have hkmax_ge : kv ≤ ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) :=
            Finset.le_max' _ _ (Finset.mem_image_of_mem (pdKStep H w δ q st) hve)
          have hexp_eq : (pdStep H w δ q st).exp e =
              st.exp e + (((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) : ℤ) := by
            dsimp only [pdStep]
            rw [ite_eq_left_of_eq_true _ _ (eq_true he_prev),
              ite_eq_left_of_eq_true _ _ (eq_true hhit_e),
              dite_eq_left_of_eq_true (eq_true (hne e))]
          rw [hexp_eq, ← zpow_add₀ (ne_of_gt h2pos)]
          apply zpow_le_zpow_right₀ (by norm_num)
          have : (kv : ℤ) ≤
            (((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) : ℤ) := by
            exact_mod_cast hkmax_ge
          omega
        calc pdLoad H (pdStep H w δ q st) v
            ≤ ∑ e ∈ Finset.univ.filter (fun e : E =>
                v ∈ H.verts e ∧ (pdStep H w δ q st).eAct e = true),
                (2 : ℝ) ^ (-(kv : ℤ)) * (2 : ℝ) ^ (-st.exp e) := Finset.sum_le_sum hterm
          _ = (2 : ℝ) ^ (-(kv : ℤ)) * ∑ e ∈ Finset.univ.filter (fun e : E =>
                v ∈ H.verts e ∧ (pdStep H w δ q st).eAct e = true),
                (2 : ℝ) ^ (-st.exp e) := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 : ℝ) ^ (-(kv : ℤ)) * pdLoad H st v :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_act fun _ _ _ =>
                  le_of_lt (zpow_pos h2pos _))
                (le_of_lt (zpow_pos h2pos _))
          _ ≤ (2 : ℝ) ^ (-(kv : ℤ)) * st.res v :=
              mul_le_mul_of_nonneg_left (hload_le v hv_prev) (le_of_lt (zpow_pos h2pos _))
          _ ≤ (2 : ℝ) ^ (-(kv : ℤ)) * ((2 : ℝ) ^ kv * pdNextRes H q st v) :=
              mul_le_mul_of_nonneg_left hkv_spec (le_of_lt (zpow_pos h2pos _))
          _ = pdNextRes H q st v := by
              rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (ne_of_gt h2pos), neg_add_cancel,
                zpow_zero, one_mul]
      · -- Untight case: `pdLoad H st v < st.res v / (2 * 2^q)`, so `pdLoad` grows by at most `2^q`
        -- while `pdNextRes > st.res v / 2`.
        have hload_lt : pdLoad H st v < st.res v / (2 * (2 : ℝ) ^ q) := by
          by_contra hge; push Not at hge
          exact htgt (pdTight_eq_true_iff.mpr ⟨hv_prev, hge⟩)
        have hterm : ∀ e ∈ Finset.univ.filter (fun e : E =>
              v ∈ H.verts e ∧ (pdStep H w δ q st).eAct e = true),
            (2 : ℝ) ^ (-(pdStep H w δ q st).exp e) ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (-st.exp e) := by
          intro e he
          have he_prev : st.eAct e = true := (Finset.mem_filter.mp (hsub_act he)).2.2
          dsimp only [pdStep]
          rw [ite_eq_left he_prev]
          by_cases hhit : pdHit H q st e = true
          · rw [ite_eq_left hhit, ← zpow_natCast, ← zpow_add₀ (ne_of_gt h2pos)]
            apply zpow_le_zpow_right₀ (by norm_num)
            have hnn : (0 : ℤ) ≤ ((if h : (H.verts e).Nonempty then
                ((H.verts e).image (pdKStep H w δ q st)).max' (h.image _) else 0 : ℕ) : ℤ) :=
              Nat.cast_nonneg _
            omega
          · rw [ite_eq_right hhit, ← zpow_natCast, ← zpow_add₀ (ne_of_gt h2pos)]
            apply zpow_le_zpow_right₀ (by norm_num)
            omega
        have hload_new : pdLoad H (pdStep H w δ q st) v ≤ (2 : ℝ) ^ q * pdLoad H st v := by
          calc pdLoad H (pdStep H w δ q st) v
              ≤ ∑ e ∈ Finset.univ.filter (fun e : E =>
                  v ∈ H.verts e ∧ (pdStep H w δ q st).eAct e = true),
                  (2 : ℝ) ^ q * (2 : ℝ) ^ (-st.exp e) := Finset.sum_le_sum hterm
            _ = (2 : ℝ) ^ q * ∑ e ∈ Finset.univ.filter (fun e : E =>
                  v ∈ H.verts e ∧ (pdStep H w δ q st).eAct e = true),
                  (2 : ℝ) ^ (-st.exp e) := (Finset.mul_sum _ _ _).symm
            _ ≤ (2 : ℝ) ^ q * pdLoad H st v :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub_act fun _ _ _ =>
                    le_of_lt (zpow_pos h2pos _))
                  (le_of_lt hα_pos)
        have hsub_hit : Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ pdHit H q st e = true) ⊆
            Finset.univ.filter (fun e : E => v ∈ H.verts e ∧ st.eAct e = true) := by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he.1, hhit_act e he.2⟩
        have hhit_le : ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e ∧
          pdHit H q st e = true),
            (2 : ℝ) ^ (-st.exp e) ≤ pdLoad H st v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_hit fun _ _ _ => le_of_lt (zpow_pos h2pos _)
        have h1 : (2 : ℝ) ^ q * pdLoad H st v ≤ st.res v / 2 := by
          have h2 : (2 : ℝ) ^ q * (st.res v / (2 * (2 : ℝ) ^ q)) = st.res v / 2 := by
            field_simp [ne_of_gt hα_pos]
          linarith [mul_le_mul_of_nonneg_left (le_of_lt hload_lt) (le_of_lt hα_pos)]
        have h2 : pdLoad H st v ≤ st.res v / 2 := by
          have : st.res v / (2 * (2 : ℝ) ^ q) ≤ st.res v / 2 :=
            div_le_div_of_nonneg_left (hres_b v).1 (by norm_num) (by linarith)
          linarith
        change pdLoad H (pdStep H w δ q st) v ≤ pdNextRes H q st v
        dsimp only [pdNextRes]
        linarith

/-- Every rescaling exponent `pdKStep` is bounded by `Nat.clog 2 (Nat.ceil (1 / δ))`
(guaranteeing `O(log log(1 / δ))`-bit `CONGEST` messages). -/
theorem pdIter_kStep_le {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {Δ q : ℕ} (hq : 2 ≤ q)
    (hdeg : H.HasMaxDegLe Δ) (hne : ∀ e : E, (H.verts e).Nonempty)
    {w : V → ℝ} (hw : ∀ v : V, 1 ≤ w v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (t : ℕ) (v : V) :
    pdKStep H w δ q (pdIter H w Δ δ q t) v ≤ Nat.clog 2 (Nat.ceil (1 / δ)) := by
  have hinv := pdIter_invariant hq hdeg hne hw hδ0 hδ1 t
  dsimp only [pdKStep]
  split_ifs with h
  · apply Nat.find_min'
    set L := Nat.clog 2 (Nat.ceil (1 / δ))
    have hL : (1 / δ : ℝ) ≤ (2 : ℝ) ^ L :=
      (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast Nat.le_pow_clog (by omega) _)
    calc (pdIter H w Δ δ q t).res v
        ≤ w v := (hinv.1 v).2
      _ = (1 / δ) * (δ * w v) := by field_simp [ne_of_gt hδ0]
      _ ≤ (2 : ℝ) ^ L * pdNextRes H q (pdIter H w Δ δ q t) v := by
          have h1 := mul_le_mul hL (le_of_lt h.2.1)
            (mul_nonneg (le_of_lt hδ0) (by linarith [hw v])) (by positivity)
          exact h1
  · exact Nat.zero_le _

/-- Primal-dual approximation guarantee: once all hyperedges are inactive at round `T`, the frozen
set `pdCover` is a valid hypergraph vertex cover with weight at most `(f / (1 - δ)) * w(OPT)`. -/
theorem pdIter_approx {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {f Δ q T : ℕ} (hq : 2 ≤ q)
    (hrank : H.HasRankLe f) (hdeg : H.HasMaxDegLe Δ) (hne : ∀ e : E, (H.verts e).Nonempty)
    {w : V → ℝ} (hw : ∀ v : V, 1 ≤ w v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdone : ∀ e : E, (pdIter H w Δ δ q T).eAct e = false) :
    H.IsVertexCover (pdCover H w Δ δ q T) ∧
    ∀ OPT : Finset V, H.IsVertexCover OPT →
      (1 - δ) * FinHypergraph.coverWeight w (pdCover H w Δ δ q T) ≤
        (f : ℝ) * FinHypergraph.coverWeight w OPT := by
  have hinv := pdIter_invariant hq hdeg hne hw hδ0 hδ1 T
  set st := pdIter H w Δ δ q T
  set C := pdCover H w Δ δ q T
  refine ⟨?_, ?_⟩
  · rw [FinHypergraph.isVertexCover_iff]
    intro e
    by_contra hno
    push Not at hno
    have hall : ∀ v ∈ H.verts e, st.vAct v = true := by
      intro v hve
      have hnotC : v ∉ C := hno v hve
      simp only [C, pdCover, Finset.mem_filter, Finset.mem_univ, true_and] at hnotC
      cases hv : st.vAct v
      · exact (hnotC hv).elim
      · rfl
    have hact := (hinv.2.2.2.1 e).mpr hall
    rw [hdone e] at hact
    exact Bool.false_ne_true hact
  · intro OPT hOPT
    -- Step 1: `(1 - δ) * ∑_{v ∈ C} w v ≤ ∑_{v ∈ C} ∑_{e ∋ v} dual e`.
    have h1 : (1 - δ) * FinHypergraph.coverWeight w C ≤
        ∑ v ∈ C, ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e), st.dual e := by
      rw [FinHypergraph.coverWeight_eq_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v hv
      have hfrz : st.vAct v = false := (Finset.mem_filter.mp hv).2
      have hle := hinv.2.2.1 v hfrz
      rw [hinv.2.2.2.2.2.1 v]
      linarith
    -- Step 2: double counting `∑_{v ∈ C} ∑_{e ∋ v} dual e ≤ f * ∑_{e} dual e`.
    have h2 : ∑ v ∈ C, ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e), st.dual e ≤
        (f : ℝ) * ∑ e : E, st.dual e := by
      have hswap : ∑ v ∈ C, ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e), st.dual e =
          ∑ e : E, (((H.verts e).filter (· ∈ C)).card : ℝ) * st.dual e := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        have hfilt : ∑ v ∈ C, (if v ∈ H.verts e then st.dual e else 0) =
            ∑ _v ∈ (H.verts e).filter (· ∈ C), st.dual e := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ fun _ _ => rfl
          ext v; simp [and_comm]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      have hc : ((H.verts e).filter (· ∈ C)).card ≤ f :=
        (Finset.card_filter_le _ _).trans (FinHypergraph.hasRankLe_iff.mp hrank e)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hinv.2.2.2.2.1 e)
    -- Step 3: weak duality `∑_e dual e ≤ ∑_{v ∈ OPT} w v`.
    have h3 : ∑ e : E, st.dual e ≤ FinHypergraph.coverWeight w OPT := by
      have h4 : ∑ e : E, st.dual e ≤
          ∑ v ∈ OPT, ∑ e ∈ Finset.univ.filter (fun e : E => v ∈ H.verts e), st.dual e := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro e _
        obtain ⟨v, hve, hvOPT⟩ := FinHypergraph.isVertexCover_iff.mp hOPT e
        have hle := Finset.single_le_sum
          (f := fun u => if u ∈ H.verts e then st.dual e else 0)
          (fun u _ => if h : u ∈ H.verts e then by rw [ite_eq_left h]; exact hinv.2.2.2.2.1 e
            else by rw [ite_eq_right h]) hvOPT
        simpa [hve] using hle
      refine h4.trans ?_
      rw [FinHypergraph.coverWeight_eq_sum]
      apply Finset.sum_le_sum
      intro v _
      rw [hinv.2.2.2.2.2.1 v]
      linarith [(hinv.1 v).1]
    calc (1 - δ) * FinHypergraph.coverWeight w C
        ≤ (f : ℝ) * ∑ e : E, st.dual e := h1.trans h2
      _ ≤ (f : ℝ) * FinHypergraph.coverWeight w OPT :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg f)

/-- Algebraic Bernoulli decay bound: for `α ≥ 2`, `(1 - 1 / (2 * α)) ^ (2 * α) ≤ 1 / 2`. -/
private lemma one_sub_inv_pow_le_half {m : ℕ} (hm : 2 ≤ m) :
    (1 - 1 / (2 * m : ℝ)) ^ (2 * m) ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hsub_pos : (0 : ℝ) < 1 - 1 / (2 * m : ℝ) := by
    have : 1 / (2 * m : ℝ) < 1 :=
      (div_lt_one hm_pos).mpr (by exact_mod_cast (show 1 < 2 * m by omega))
    linarith
  have hden_pos : (0 : ℝ) < (2 * m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (show 4 ≤ 2 * m by omega)
    linarith
  have hprod : (1 - 1 / (2 * m : ℝ)) * (1 + 1 / ((2 * m : ℝ) - 1)) = 1 := by
    field_simp [ne_of_gt hm_pos, ne_of_gt hden_pos]
    ring
  have hbern : (2 : ℝ) ≤ (1 + 1 / ((2 * m : ℝ) - 1)) ^ (2 * m) := by
    have hge_m2 : (-2 : ℝ) ≤ 1 / ((2 * m : ℝ) - 1) :=
      le_trans (by norm_num) (div_nonneg zero_le_one (le_of_lt hden_pos))
    have h1 := one_add_mul_le_pow hge_m2 (2 * m)
    have h2 : (1 : ℝ) ≤ (2 * m : ℝ) * (1 / ((2 * m : ℝ) - 1)) := by
      rw [mul_one_div, one_le_div hden_pos]
      linarith
    have h3 : ((2 * m : ℕ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
    rw [h3] at h1
    linarith
  have hmul : (1 - 1 / (2 * m : ℝ)) ^ (2 * m) * (1 + 1 / ((2 * m : ℝ) - 1)) ^ (2 * m) = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hge : (1 - 1 / (2 * m : ℝ)) ^ (2 * m) * 2 ≤ 1 := by
    calc (1 - 1 / (2 * m : ℝ)) ^ (2 * m) * 2
        ≤ (1 - 1 / (2 * m : ℝ)) ^ (2 * m) * (1 + 1 / ((2 * m : ℝ) - 1)) ^ (2 * m) :=
          mul_le_mul_of_nonneg_left hbern (pow_nonneg (le_of_lt hsub_pos) _)
      _ = 1 := hmul
  linarith

/-- Termination theorem: after `pdMaxIters f Δ δ q` iterations, every hyperedge of `H` is
covered (`eAct = false`). -/
theorem pdIter_terminates {V E : Type*} [Fintype E] [DecidableEq V]
    {H : FinHypergraph V E} {f Δ q : ℕ} (hq : 2 ≤ q)
    (hrank : H.HasRankLe f) (hdeg : H.HasMaxDegLe Δ) (hne : ∀ e : E, (H.verts e).Nonempty)
    {w : V → ℝ} (hw : ∀ v : V, 1 ≤ w v) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ e : E, (pdIter H w Δ δ q (pdMaxIters f Δ δ q)).eAct e = false := by
  set T := pdMaxIters f Δ δ q
  set L_δ := Nat.clog 2 (Nat.ceil (1 / δ))
  set L_Δ := Nat.clog 2 (max Δ 1)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hinv_all := pdIter_invariant hq hdeg hne hw hδ0 hδ1
  -- Monotonicity of `vAct` and `eAct` backwards in time.
  have hvAct_mono : ∀ t₁ t₂, t₁ ≤ t₂ → ∀ v,
      (pdIter H w Δ δ q t₂).vAct v = true → (pdIter H w Δ δ q t₁).vAct v = true := by
    intro t₁ t₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => intro v hv; simpa using hv
    | succ d ih =>
      intro v hv
      apply ih (by omega) v
      rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega] at hv
      exact (pdStep_vAct_eq_true_iff.mp hv).1
  have heAct_mono : ∀ t₁ t₂, t₁ ≤ t₂ → ∀ e,
      (pdIter H w Δ δ q t₂).eAct e = true → (pdIter H w Δ δ q t₁).eAct e = true := by
    intro t₁ t₂ hle e he
    exact ((hinv_all t₁).2.2.2.1 e).mpr fun v hve =>
      hvAct_mono t₁ t₂ hle v (((hinv_all t₂).2.2.2.1 e).mp he v hve)
  -- Assume for contradiction some hyperedge `e` is still active at round `T`.
  intro e
  cases heT : (pdIter H w Δ δ q T).eAct e
  · rfl
  exfalso
  have he_act : ∀ t ≤ T, (pdIter H w Δ δ q t).eAct e = true :=
    fun t ht => heAct_mono t T ht e heT
  have hv_act : ∀ v ∈ H.verts e, ∀ t ≤ T, (pdIter H w Δ δ q t).vAct v = true :=
    fun v hve t ht => ((hinv_all t).2.2.2.1 e).mp (he_act t ht) v hve
  -- Step 1: Bound the number of tight rounds `S_u` for each `u ∈ H.verts e`.
  have hSu_lt : ∀ u ∈ H.verts e,
      ((Finset.range T).filter (fun t => pdTight H q (pdIter H w Δ δ q t) u = true)).card ≤
        2 * 2 ^ q * L_δ := by
    intro u hu
    set S_u := ((Finset.range T).filter (fun t => pdTight H q (pdIter H w Δ δ q t) u = true)).card
    -- Inductive decay: `r_k(u) ≤ (1 - 1 / (2 * 2^q)) ^ #{t < k | tight t u} * w u`.
    have hdecay : ∀ k ≤ T,
        (pdIter H w Δ δ q k).res u ≤
          (1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) ^
            ((Finset.range k).filter (fun t => pdTight H q (pdIter H w Δ δ q t) u = true)).card *
            w u := by
      intro k
      induction k with
      | zero => intro _; simp [pdIter, pdInit]
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        set st := pdIter H w Δ δ q k
        have hstep_res : (pdIter H w Δ δ q (k + 1)).res u = pdNextRes H q st u := rfl
        have hcard_split :
            ((Finset.range (k + 1)).filter
              (fun t => pdTight H q (pdIter H w Δ δ q t) u = true)).card =
            ((Finset.range k).filter
              (fun t => pdTight H q (pdIter H w Δ δ q t) u = true)).card +
              if pdTight H q st u = true then 1 else 0 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with ht
          · rw [Finset.card_insert_of_notMem (by simp)]
          · simp
        rw [hcard_split, hstep_res]
        split_ifs with htgt
        · -- Tight round: EVERY active `e' ∋ u` is hit, so `pdNextRes ≤ (1 - 1/(2*2^q)) * st.res u`.
          have hfilt_eq :
              Finset.univ.filter (fun e' : E => u ∈ H.verts e' ∧ pdHit H q st e' = true) =
              Finset.univ.filter (fun e' : E => u ∈ H.verts e' ∧ st.eAct e' = true) := by
            ext e'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, pdHit, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, u, h1, htgt⟩⟩
          have hload_ge : st.res u / (2 * (2 : ℝ) ^ q) ≤ pdLoad H st u :=
            (pdTight_eq_true_iff.mp htgt).2
          have hshrink : pdNextRes H q st u ≤ (1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) * st.res u := by
            dsimp only [pdNextRes]
            rw [hfilt_eq]
            change st.res u - pdLoad H st u ≤ _
            have hcast : (2 * (2 ^ q : ℕ) : ℝ) = 2 * (2 : ℝ) ^ q := by push_cast; rfl
            rw [hcast]
            have : (1 - 1 / (2 * (2 : ℝ) ^ q)) * st.res u =
                st.res u - st.res u / (2 * (2 : ℝ) ^ q) := by ring
            linarith
          have hfac_nn : 0 ≤ 1 - 1 / (2 * (2 ^ q : ℕ) : ℝ) := by
            have h4 : (4 : ℝ) ≤ (2 * (2 ^ q : ℕ) : ℝ) := by
              have : 2 ≤ 2 ^ q := calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
              exact_mod_cast (show 4 ≤ 2 * 2 ^ q by omega)
            have : 1 / (2 * (2 ^ q : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          rw [pow_succ']
          calc pdNextRes H q st u
              ≤ (1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) * st.res u := hshrink
            _ ≤ (1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) *
                ((1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) ^ _ * w u) :=
                  mul_le_mul_of_nonneg_left ih' hfac_nn
            _ = _ := by ring
        · -- Untight round: `pdNextRes ≤ st.res u`.
          rw [add_zero]
          have hsum_nn : 0 ≤ ∑ e' ∈ Finset.univ.filter
              (fun e' : E => u ∈ H.verts e' ∧ pdHit H q st e' = true), (2 : ℝ) ^ (-st.exp e') :=
            Finset.sum_nonneg fun _ _ => le_of_lt (zpow_pos h2pos _)
          dsimp only [pdNextRes]
          linarith
    by_contra hgt; push Not at hgt
    have h2q : 2 ≤ 2 ^ q := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have hbase_nn : 0 ≤ 1 - 1 / (2 * (2 ^ q : ℕ) : ℝ) := by
      have h4 : (4 : ℝ) ≤ (2 * (2 ^ q : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * 2 ^ q by omega)
      have : 1 / (2 * (2 ^ q : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hbase_le1 : 1 - 1 / (2 * (2 ^ q : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (2 * (2 ^ q : ℕ) : ℝ) := by positivity
      linarith
    have hpow_le : (1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) ^ S_u ≤ δ := by
      calc (1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) ^ S_u
          ≤ (1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) ^ (2 * 2 ^ q * L_δ) :=
            pow_le_pow_of_le_one hbase_nn hbase_le1 (le_of_lt hgt)
        _ = ((1 - 1 / (2 * (2 ^ q : ℕ) : ℝ)) ^ (2 * 2 ^ q)) ^ L_δ := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ L_δ :=
            pow_le_pow_left₀ (pow_nonneg hbase_nn _) (one_sub_inv_pow_le_half h2q) L_δ
        _ ≤ δ := by
            have hL : (1 / δ : ℝ) ≤ (2 : ℝ) ^ L_δ :=
              (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast Nat.le_pow_clog (by omega) _)
            rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hδ0]
            rwa [one_div] at hL
    have hdecT := hdecay T le_rfl
    have hgtT := (hinv_all T).2.1 u (hv_act u hu T le_rfl)
    have hleT : (pdIter H w Δ δ q T).res u ≤ δ * w u :=
      hdecT.trans (mul_le_mul_of_nonneg_right hpow_le (by linarith [hw u]))
    linarith
  -- Step 2: Total hit rounds `H_e` of `e` is at most `f * (2 * 2^q * L_δ)`.
  set HitSet := (Finset.range T).filter (fun t => pdHit H q (pdIter H w Δ δ q t) e = true)
  set GrowSet := (Finset.range T).filter (fun t => pdHit H q (pdIter H w Δ δ q t) e = false)
  have hHe_le : HitSet.card ≤ f * (2 * 2 ^ q * L_δ) := by
    have hsub : HitSet ⊆ (H.verts e).biUnion fun u =>
        (Finset.range T).filter (fun t => pdTight H q (pdIter H w Δ δ q t) u = true) := by
      intro t ht
      obtain ⟨htR, hhit⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, u, hu, htgt⟩ := decide_eq_true_eq.mp hhit
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨htR, htgt⟩⟩
    calc HitSet.card
        ≤ ((H.verts e).biUnion fun u =>
            (Finset.range T).filter (fun t => pdTight H q (pdIter H w Δ δ q t) u = true)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ H.verts e,
            ((Finset.range T).filter (fun t => pdTight H q (pdIter H w Δ δ q t) u = true)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ H.verts e, (2 * 2 ^ q * L_δ) := Finset.sum_le_sum fun u hu => hSu_lt u hu
      _ = (H.verts e).card * (2 * 2 ^ q * L_δ) := by simp
      _ ≤ f * (2 * 2 ^ q * L_δ) := Nat.mul_le_mul_right _ (FinHypergraph.hasRankLe_iff.mp hrank e)
  -- Step 3: For every `u ∈ H.verts e`, `∑_{t < T} (pdKStep t u - 1) ≤ L_δ`.
  have hkSum_le : ∀ u ∈ H.verts e,
      ∑ t ∈ Finset.range T, (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1) ≤ L_δ := by
    intro u hu
    have hprod_le : ∀ m ≤ T,
        (2 : ℝ) ^ (∑ t ∈ Finset.range m, (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) *
          (pdIter H w Δ δ q m).res u ≤ w u := by
      intro m
      induction m with
      | zero => intro _; simp [pdIter, pdInit]
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        set st := pdIter H w Δ δ q m
        set k := pdKStep H w δ q st u
        have hstep_le : (2 : ℝ) ^ (k - 1) * (pdIter H w Δ δ q (m + 1)).res u ≤ st.res u := by
          by_cases hk0 : k = 0
          · rw [hk0, Nat.zero_sub, pow_zero, one_mul]
            change pdNextRes H q st u ≤ st.res u
            have hsum_nn : 0 ≤ ∑ e' ∈ Finset.univ.filter
                (fun e' : E => u ∈ H.verts e' ∧ pdHit H q st e' = true), (2 : ℝ) ^ (-st.exp e') :=
              Finset.sum_nonneg fun _ _ => le_of_lt (zpow_pos h2pos _)
            dsimp only [pdNextRes]; linarith
          · have hr'_gt : δ * w u < pdNextRes H q st u :=
              (hinv_all (m + 1)).2.1 u (hv_act u hu (m + 1) hm)
            have hr'_pos : 0 < pdNextRes H q st u :=
              lt_trans (mul_pos hδ0 (by linarith [hw u])) hr'_gt
            have hact_m : st.vAct u = true := hv_act u hu m (by omega)
            have hk_lt : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
            have hnot : ¬ (st.res u ≤ (2 : ℝ) ^ (k - 1) * pdNextRes H q st u) := by
              dsimp only [k, pdKStep] at hk_lt ⊢
              rw [dite_eq_left_of_eq_true (eq_true ⟨hact_m, hr'_gt, hr'_pos⟩)] at hk_lt ⊢
              exact Nat.find_min (p :=
                fun j : ℕ => st.res u ≤ (2 : ℝ) ^ j * pdNextRes H q st u) _ hk_lt
            exact le_of_lt (lt_of_not_ge hnot)
        rw [Finset.sum_range_succ, pow_add, mul_assoc]
        calc (2 : ℝ) ^ (∑ t ∈ Finset.range m, (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) *
              ((2 : ℝ) ^ (k - 1) * (pdIter H w Δ δ q (m + 1)).res u)
            ≤ (2 : ℝ) ^ (∑ t ∈ Finset.range m, (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) *
                st.res u := mul_le_mul_of_nonneg_left hstep_le (by positivity)
          _ ≤ w u := ih'
    have hprodT := hprod_le T le_rfl
    have hrT_gt : δ * w u < (pdIter H w Δ δ q T).res u :=
      (hinv_all T).2.1 u (hv_act u hu T le_rfl)
    have hpow_lt : (2 : ℝ) ^ (∑ t ∈ Finset.range T,
        (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) < (2 : ℝ) ^ L_δ := by
      have h1 : (2 : ℝ) ^ (∑ t ∈ Finset.range T,
            (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) * (δ * w u) < w u := by
        calc _ < (2 : ℝ) ^ (∑ t ∈ Finset.range T,
              (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) * (pdIter H w Δ δ q T).res u :=
              mul_lt_mul_of_pos_left hrT_gt (by positivity)
          _ ≤ w u := hprodT
      have h2 : (2 : ℝ) ^ (∑ t ∈ Finset.range T,
            (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) < 1 / δ := by
        rw [lt_div_iff₀ hδ0]
        have hw_pos : 0 < w u := by linarith [hw u]
        nlinarith
      have hL : (1 / δ : ℝ) ≤ (2 : ℝ) ^ L_δ :=
        (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast Nat.le_pow_clog (by omega) _)
      exact lt_of_lt_of_le h2 hL
    have hnat : 2 ^ (∑ t ∈ Finset.range T, (pdKStep H w δ q (pdIter H w Δ δ q t) u -
      1)) < 2 ^ L_δ := by
      exact_mod_cast hpow_lt
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hnat)
  -- Step 4: Exact telescoping of `exp e` over `0 .. T`.
  have htele : ∀ m ≤ T,
      (pdIter H w Δ δ q m).exp e +
        (q : ℤ) * (((Finset.range m).filter (fun t => pdHit H q (pdIter H w Δ δ q t) e =
          false)).card : ℤ) =
      (pdIter H w Δ δ q 0).exp e +
        ∑ t ∈ (Finset.range m).filter (fun t => pdHit H q (pdIter H w Δ δ q t) e = true),
          ((((H.verts e).image (pdKStep H w δ q (pdIter H w Δ δ q t))).max' ((hne e).image _)) : ℤ)
            := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hem : (pdIter H w Δ δ q m).eAct e = true := he_act m (by omega)
      have hstep_exp : (pdIter H w Δ δ q (m + 1)).exp e =
          if pdHit H q (pdIter H w Δ δ q m) e = true then
            (pdIter H w Δ δ q m).exp e +
              (((H.verts e).image (pdKStep H w δ q (pdIter H w Δ δ q m))).max' ((hne e).image _)
                : ℤ)
          else (pdIter H w Δ δ q m).exp e - (q : ℤ) := by
        change (pdStep H w δ q (pdIter H w Δ δ q m)).exp e = _
        dsimp only [pdStep]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hem), dite_eq_left_of_eq_true (eq_true (hne e))]
      rw [hstep_exp, Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      have hnot_f : m ∉ (Finset.range m).filter
          (fun t => pdHit H q (pdIter H w Δ δ q t) e = false) := by simp
      have hnot_t : m ∉ (Finset.range m).filter
          (fun t => pdHit H q (pdIter H w Δ δ q t) e = true) := by simp
      cases hhit : pdHit H q (pdIter H w Δ δ q m) e
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem hnot_f]
        push_cast
        linarith
      · simp only [↓reduceIte, Bool.true_eq_false, Finset.sum_insert hnot_t]
        linarith
  have hteleT := htele T le_rfl
  -- Step 5: Lower bound `exp T e ≥ -bMin e`, hence `exp 0 e - exp T e ≤ L_Δ`.
  set bm := ((H.verts e).image (fun u => pdLogWeight (w u))).min' ((hne e).image _)
  have hbm_mem : bm ∈ (H.verts e).image (fun u => pdLogWeight (w u)) := Finset.min'_mem _ _
  obtain ⟨uStar, huStar, huStar_bm⟩ := Finset.mem_image.mp hbm_mem
  have hexp0 : (pdIter H w Δ δ q 0).exp e = (L_Δ : ℤ) - (bm : ℤ) := by
    dsimp only [pdIter, pdInit, L_Δ, bm]
    rw [dite_eq_left_of_eq_true (eq_true (hne e))]
  have hexpT_ge : -(bm : ℤ) ≤ (pdIter H w Δ δ q T).exp e := by
    have hz_le : (2 : ℝ) ^ (-(pdIter H w Δ δ q T).exp e) ≤ w uStar := by
      have hmem : e ∈ Finset.univ.filter
          (fun e' : E => uStar ∈ H.verts e' ∧ (pdIter H w Δ δ q T).eAct e' = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huStar, heT⟩
      have h1 : (2 : ℝ) ^ (-(pdIter H w Δ δ q T).exp e) ≤ pdLoad H (pdIter H w Δ δ q T) uStar :=
        Finset.single_le_sum (f := fun e' => (2 : ℝ) ^ (-(pdIter H w Δ δ q T).exp e'))
          (fun _ _ => le_of_lt (zpow_pos h2pos _)) hmem
      exact (h1.trans ((hinv_all T).2.2.2.2.2.2 uStar (hv_act uStar huStar T le_rfl))).trans
        ((hinv_all T).1 uStar).2
    have hz_lt : (2 : ℝ) ^ (-(pdIter H w Δ δ q T).exp e) < (2 : ℝ) ^ ((bm + 1 : ℕ) : ℤ) := by
      have h2 := (pdLogWeight_bounds (hw uStar)).2
      rw [huStar_bm] at h2
      rw [zpow_natCast]
      exact lt_of_le_of_lt hz_le (by exact_mod_cast h2)
    have hlt_z : -(pdIter H w Δ δ q T).exp e < ((bm + 1 : ℕ) : ℤ) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hz_lt
    omega
  -- Step 6: Bound `∑_{t ∈ HitSet} kMax t e ≤ HitSet.card + f * L_δ`.
  have hkMax_sum_le :
      ∑ t ∈ HitSet,
        ((H.verts e).image (pdKStep H w δ q (pdIter H w Δ δ q t))).max' ((hne e).image _) ≤
      HitSet.card + f * L_δ := by
    have hpoint : ∀ t ∈ HitSet,
        ((H.verts e).image (pdKStep H w δ q (pdIter H w Δ δ q t))).max' ((hne e).image _) ≤
          1 + ∑ u ∈ H.verts e, (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1) := by
      intro t _
      have hmem := Finset.max'_mem _ ((hne e).image (pdKStep H w δ q (pdIter H w Δ δ q t)))
      obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hmem
      rw [← hu_eq]
      have h1 : pdKStep H w δ q (pdIter H w Δ δ q t) u ≤
          1 + (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1) := by omega
      have h2 : pdKStep H w δ q (pdIter H w Δ δ q t) u - 1 ≤
          ∑ x ∈ H.verts e, (pdKStep H w δ q (pdIter H w Δ δ q t) x - 1) :=
        Finset.single_le_sum (f := fun x => pdKStep H w δ q (pdIter H w Δ δ q t) x - 1)
          (fun _ _ => Nat.zero_le _) hu
      omega
    calc ∑ t ∈ HitSet,
          ((H.verts e).image (pdKStep H w δ q (pdIter H w Δ δ q t))).max' ((hne e).image _)
        ≤ ∑ t ∈ HitSet, (1 + ∑ u ∈ H.verts e, (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1)) :=
          Finset.sum_le_sum hpoint
      _ = HitSet.card + ∑ t ∈ HitSet, ∑ u ∈ H.verts e,
            (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = HitSet.card + ∑ u ∈ H.verts e, ∑ t ∈ HitSet,
            (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1) := by rw [Finset.sum_comm]
      _ ≤ HitSet.card + ∑ u ∈ H.verts e, ∑ t ∈ Finset.range T,
            (pdKStep H w δ q (pdIter H w Δ δ q t) u - 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
      _ ≤ HitSet.card + ∑ _u ∈ H.verts e, L_δ :=
          Nat.add_le_add_left (Finset.sum_le_sum fun u hu => hkSum_le u hu) _
      _ = HitSet.card + (H.verts e).card * L_δ := by simp
      _ ≤ HitSet.card + f * L_δ :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (FinHypergraph.hasRankLe_iff.mp hrank e)) _
  -- Step 7: Combine into `T = GrowSet.card + HitSet.card < pdMaxIters f Δ δ q`, contradiction!
  have hqG_le : q * GrowSet.card ≤ L_Δ + HitSet.card + f * L_δ := by
    have h1 : (q : ℤ) * (GrowSet.card : ℤ) ≤
        ((L_Δ + HitSet.card + f * L_δ : ℕ) : ℤ) := by
      have hk_z : ∑ t ∈ HitSet,
            ((((H.verts e).image (pdKStep H w δ q (pdIter H w Δ δ q t))).max' ((hne e).image _))
              : ℤ) ≤
          ((HitSet.card + f * L_δ : ℕ) : ℤ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hkMax_sum_le
      have hteleT' : (pdIter H w Δ δ q T).exp e + (q : ℤ) * (GrowSet.card : ℤ) =
          (L_Δ : ℤ) - (bm : ℤ) + ∑ t ∈ HitSet,
            ((((H.verts e).image (pdKStep H w δ q (pdIter H w Δ δ q t))).max' ((hne e).image _))
              : ℤ) := by
        rw [← hexp0]; exact hteleT
      push_cast at hk_z ⊢
      linarith
    exact_mod_cast h1
  have hpart : GrowSet.card + HitSet.card = T := by
    have hdisj : Disjoint GrowSet HitSet := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : GrowSet ∪ HitSet = Finset.range T := by
      ext t
      simp only [Finset.mem_union, GrowSet, HitSet, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        cases hhit : pdHit H q (pdIter H w Δ δ q t) e
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hG_le : GrowSet.card ≤ L_Δ / q + (HitSet.card + f * L_δ) / q + 1 := by
    have hq_pos : 0 < q := by omega
    have hdiv : GrowSet.card ≤ (L_Δ + (HitSet.card + f * L_δ)) / q := by
      rw [Nat.le_div_iff_mul_le hq_pos, mul_comm]
      omega
    have hadd : (L_Δ + (HitSet.card + f * L_δ)) / q ≤
        L_Δ / q + (HitSet.card + f * L_δ) / q + 1 := by
      rw [Nat.add_div hq_pos]
      split_ifs <;> omega
    exact hdiv.trans hadd
  have hdiv2 : (HitSet.card + f * L_δ) / q ≤ (HitSet.card + f * L_δ) / 2 :=
    Nat.div_le_div_left hq (by omega)
  set B := f * 2 ^ q * L_δ
  have hpow_ge1 : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by omega)
  have hfL_le : f * L_δ ≤ B := by
    calc f * L_δ = f * 1 * L_δ := by ring
      _ ≤ f * 2 ^ q * L_δ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_ge1)
  have hHe_le' : HitSet.card ≤ 2 * B := by
    have : f * (2 * 2 ^ q * L_δ) = 2 * B := by dsimp only [B]; ring
    omega
  have hhalf : (HitSet.card + f * L_δ) / 2 ≤ 2 * B := by omega
  have hT_eq : T = L_Δ / q + 4 * B + 2 := by dsimp only [T, pdMaxIters, L_Δ, L_δ, B]; ring
  omega

end PrimalDualIteration

end Papers.arxiv_2402_13985
