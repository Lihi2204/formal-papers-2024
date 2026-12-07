module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.QuantumDefs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Adaptive Quantum Oracle Computation Trees

Section 2.2 (`Preliminaries.tex:56–126`, Figures 1 and 2) of Daiki Suruga, *Direct sum theorems
beyond query complexity* (`arXiv:2408.15570v1`): finite-dimensional adaptive quantum computation
trees with classically controlled oracle access, hybrid Born-rule quantum-classical output
`(ρ_out, c_out) ∈ DensityState HOut × COut`, query-count distributions, budget truncation,
single-coordinate internal simulation (`simCoord`), and classical decision-tree embedding
(`ofOracleTree`).
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker NNReal

/-- Finite-dimensional adaptive quantum oracle computation tree with classically selected oracle
index `Idx`, quantum query registers `(QIn, QOut)`, hybrid Born-rule output
`(ρ_out, c_out) ∈ DensityState HOut × COut`, and current ancilla `ℂ^{Fin anc}` (Figures 1–2,
`Preliminaries.tex:56–88`). -/
inductive QuantumTree (Idx QIn QOut HOut COut : Type*)
    [Fintype QIn] [Fintype QOut] [Fintype HOut] : ℕ → Type _ where
  | halt {anc : ℕ} (m : ℕ) (op : Fin m → QuantumCPMap (Fin anc) HOut)
      (hTP : IsTracePreservingFamily op) (cout : Fin m → COut) :
      QuantumTree Idx QIn QOut HOut COut anc
  | measure {anc : ℕ} (m anc' : ℕ) (op : Fin m → QuantumCPMap (Fin anc) (Fin anc'))
      (hTP : IsTracePreservingFamily op)
      (next : Fin m → QuantumTree Idx QIn QOut HOut COut anc') :
      QuantumTree Idx QIn QOut HOut COut anc
  | call (anc : ℕ) (idx : Idx)
      (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut)) :
      QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QIn)

namespace QuantumTree

section Core

variable {Idx QIn QOut HOut COut : Type*}
  [Fintype QIn] [Fintype QOut] [Fintype HOut]

/-- Worst-case number of oracle queries along any branch of a `QuantumTree`. -/
@[expose] def queryDepth : ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc → ℕ
  | _, .halt _ _ _ _ => 0
  | _, .measure _ _ _ _ next => univ.sup fun a ↦ (next a).queryDepth
  | _, .call _ _ next => 1 + next.queryDepth

@[simp] theorem queryDepth_halt {anc : ℕ} (m : ℕ) (op : Fin m → QuantumCPMap (Fin anc) HOut)
    (hTP : IsTracePreservingFamily op) (cout : Fin m → COut) :
    (QuantumTree.halt (Idx := Idx) (QIn := QIn) (QOut := QOut) m op hTP cout).queryDepth = 0 :=
  rfl

@[simp] theorem queryDepth_measure {anc : ℕ} (m anc' : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) (Fin anc')) (hTP : IsTracePreservingFamily op)
    (next : Fin m → QuantumTree Idx QIn QOut HOut COut anc') :
    (QuantumTree.measure m anc' op hTP next).queryDepth =
      univ.sup fun a ↦ (next a).queryDepth := rfl

@[simp] theorem queryDepth_call (anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut)) :
    (QuantumTree.call anc idx next).queryDepth = 1 + next.queryDepth := rfl

/-- Cast the ancilla dimension of a `QuantumTree` along a propositional equality. -/
@[expose] def castAnc {a₁ a₂ : ℕ} (h : a₁ = a₂) (t : QuantumTree Idx QIn QOut HOut COut a₁) :
    QuantumTree Idx QIn QOut HOut COut a₂ :=
  h ▸ t

@[simp] theorem queryDepth_castAnc {a₁ a₂ : ℕ} (h : a₁ = a₂)
    (t : QuantumTree Idx QIn QOut HOut COut a₁) :
    (t.castAnc h).queryDepth = t.queryDepth := by
  subst h; rfl

/-- Zero-query tree tracing out the ancilla and outputting a fixed pair `(σ₀, c₀)`. -/
@[expose] noncomputable def haltConst (anc : ℕ) (σ₀ : DensityState HOut) (c₀ : COut) :
    QuantumTree Idx QIn QOut HOut COut anc :=
  .halt 1 (fun _ ↦ (QuantumChannel.constState (Fin anc) σ₀).toQuantumCPMap)
    (QuantumChannel.constState (Fin anc) σ₀).isTracePreservingFamily_singleton (fun _ ↦ c₀)

theorem haltConst_eq (anc : ℕ) (σ₀ : DensityState HOut) (c₀ : COut) :
    (haltConst (Idx := Idx) (QIn := QIn) (QOut := QOut) anc σ₀ c₀) =
      .halt 1 (fun _ ↦ (QuantumChannel.constState (Fin anc) σ₀).toQuantumCPMap)
        (QuantumChannel.constState (Fin anc) σ₀).isTracePreservingFamily_singleton (fun _ ↦ c₀) :=
  rfl

@[simp] theorem queryDepth_haltConst (anc : ℕ) (σ₀ : DensityState HOut) (c₀ : COut) :
    (haltConst (Idx := Idx) (QIn := QIn) (QOut := QOut) anc σ₀ c₀).queryDepth = 0 := by
  simp [haltConst]

/-- Post-compose classical outputs with `g : COut → COut'`. -/
@[expose] def mapCOut {COut' : Type*} (g : COut → COut') :
    ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc →
      QuantumTree Idx QIn QOut HOut COut' anc
  | _, .halt m op hTP cout => .halt m op hTP (g ∘ cout)
  | _, .measure m anc' op hTP next => .measure m anc' op hTP fun a ↦ (next a).mapCOut g
  | _, .call anc idx next => .call anc idx (next.mapCOut g)

@[simp] theorem queryDepth_mapCOut {COut' : Type*} (g : COut → COut') {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) :
    (t.mapCOut g).queryDepth = t.queryDepth := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [queryDepth, mapCOut, ih]
  | call _ _ _ ih => simp [queryDepth, mapCOut, ih]

/-- Post-compose the terminal quantum output register with a CPTP channel `Ψ : HOut → HOut'`. -/
@[expose] def mapHOut [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') :
    ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc →
      QuantumTree Idx QIn QOut HOut' COut anc
  | _, .halt m op hTP cout =>
      .halt m (fun a ↦ Ψ.toQuantumCPMap.comp (op a)) (hTP.comp_left Ψ.trace_preserving) cout
  | _, .measure m anc' op hTP next => .measure m anc' op hTP fun a ↦ (next a).mapHOut Ψ
  | _, .call anc idx next => .call anc idx (next.mapHOut Ψ)

@[simp] theorem mapHOut_halt [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') {anc : ℕ} (m : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) HOut) (hTP : IsTracePreservingFamily op)
    (cout : Fin m → COut) :
    (QuantumTree.halt (Idx := Idx) (QIn := QIn) (QOut := QOut) m op hTP cout).mapHOut Ψ =
      .halt m (fun a ↦ Ψ.toQuantumCPMap.comp (op a)) (hTP.comp_left Ψ.trace_preserving) cout := rfl

@[simp] theorem mapHOut_measure [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') {anc : ℕ} (m anc' : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) (Fin anc')) (hTP : IsTracePreservingFamily op)
    (next : Fin m → QuantumTree Idx QIn QOut HOut COut anc') :
    (QuantumTree.measure m anc' op hTP next).mapHOut Ψ =
      .measure m anc' op hTP fun a ↦ (next a).mapHOut Ψ := rfl

@[simp] theorem mapHOut_call [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') (anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut)) :
    (QuantumTree.call anc idx next).mapHOut Ψ = .call anc idx (next.mapHOut Ψ) := rfl

@[simp] theorem queryDepth_mapHOut [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) :
    (t.mapHOut Ψ).queryDepth = t.queryDepth := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [queryDepth, mapHOut, ih]
  | call _ _ _ ih => simp [queryDepth, mapHOut, ih]

/-- Remap oracle indices via `f : Idx → Idx'`. -/
@[expose] def mapIdx {Idx' : Type*} (f : Idx → Idx') :
    ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc →
      QuantumTree Idx' QIn QOut HOut COut anc
  | _, .halt m op hTP cout => .halt m op hTP cout
  | _, .measure m anc' op hTP next => .measure m anc' op hTP fun a ↦ (next a).mapIdx f
  | _, .call anc idx next => .call anc (f idx) (next.mapIdx f)

@[simp] theorem queryDepth_mapIdx {Idx' : Type*} (f : Idx → Idx') {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) :
    (t.mapIdx f).queryDepth = t.queryDepth := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [queryDepth, mapIdx, ih]
  | call _ _ _ ih => simp [queryDepth, mapIdx, ih]

/-! ### Query-count distribution, expected cost, variance, and Born-rule error probability -/

variable [DecidableEq QIn]

/-- Unnormalized probability weight that `t` started on state `ρ` makes exactly `k` oracle queries
under oracle assignment `E : Idx → QuantumChannel QIn QOut`. -/
@[expose] noncomputable def stepProb (E : Idx → QuantumChannel QIn QOut) :
    ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc →
      Matrix (Fin anc) (Fin anc) ℂ → ℕ → ℝ
  | _, .halt _ _ _ _, ρ, 0 => ρ.trace.re
  | _, .halt _ _ _ _, _, _ + 1 => 0
  | _, .measure m _ op _ next, ρ, k =>
      ∑ a : Fin m, (next a).stepProb E ((op a).apply ρ) k
  | _, .call _ _ _, _, 0 => 0
  | _, .call anc idx next, ρ, k + 1 =>
      next.stepProb E (((E idx).amplified anc).apply ρ) k

@[simp] theorem stepProb_halt_zero (E : Idx → QuantumChannel QIn QOut) {anc : ℕ} (m : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) HOut) (hTP : IsTracePreservingFamily op)
    (cout : Fin m → COut) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (QuantumTree.halt m op hTP cout).stepProb E ρ 0 = ρ.trace.re := rfl

@[simp] theorem stepProb_halt_succ (E : Idx → QuantumChannel QIn QOut) {anc : ℕ} (m : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) HOut) (hTP : IsTracePreservingFamily op)
    (cout : Fin m → COut) (ρ : Matrix (Fin anc) (Fin anc) ℂ) (k : ℕ) :
    (QuantumTree.halt m op hTP cout).stepProb E ρ (k + 1) = 0 := rfl

@[simp] theorem stepProb_measure (E : Idx → QuantumChannel QIn QOut) {anc : ℕ} (m anc' : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) (Fin anc')) (hTP : IsTracePreservingFamily op)
    (next : Fin m → QuantumTree Idx QIn QOut HOut COut anc')
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) (k : ℕ) :
    (QuantumTree.measure m anc' op hTP next).stepProb E ρ k =
      ∑ a : Fin m, (next a).stepProb E ((op a).apply ρ) k := rfl

@[simp] theorem stepProb_call_zero (E : Idx → QuantumChannel QIn QOut) (anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut))
    (ρ : Matrix (Fin (anc * Fintype.card QIn)) (Fin (anc * Fintype.card QIn)) ℂ) :
    (QuantumTree.call anc idx next).stepProb E ρ 0 = 0 := rfl

@[simp] theorem stepProb_call_succ (E : Idx → QuantumChannel QIn QOut) (anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut))
    (ρ : Matrix (Fin (anc * Fintype.card QIn)) (Fin (anc * Fintype.card QIn)) ℂ) (k : ℕ) :
    (QuantumTree.call anc idx next).stepProb E ρ (k + 1) =
      next.stepProb E (((E idx).amplified anc).apply ρ) k := rfl

/-- `stepProb` is nonnegative on positive semidefinite input states. -/
theorem stepProb_nonneg (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    0 ≤ t.stepProb E ρ k := by
  induction t generalizing k with
  | halt => cases k with
    | zero => exact posSemidef_trace_re_nonneg hρ
    | succ => exact le_rfl
  | measure _ _ op _ _ ih =>
    exact sum_nonneg fun a _ ↦ ih a ((op a).posSemidef_apply hρ) k
  | call anc idx _ ih =>
    cases k with
    | zero => exact le_rfl
    | succ k => exact ih (((E idx).amplified anc).posSemidef_apply hρ) k

/-- `stepProb` vanishes for `k > t.queryDepth`. -/
theorem stepProb_eq_zero_of_lt (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ)
    {k : ℕ} (hk : t.queryDepth < k) :
    t.stepProb E ρ k = 0 := by
  induction t generalizing k with
  | halt => cases k with
    | zero => simp [queryDepth] at hk
    | succ => rfl
  | measure _ _ op _ next ih =>
    exact sum_eq_zero fun a _ ↦
      ih a ((op a).apply ρ) ((le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a)).trans_lt hk)
  | call anc idx _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [queryDepth] at hk
      exact ih (((E idx).amplified anc).apply ρ) (by omega)

/-- `stepProb` sums over `k ∈ range (B + 1)` (for `t.queryDepth ≤ B`) to `ρ.trace.re`. -/
theorem sum_stepProb (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ)
    {B : ℕ} (hB : t.queryDepth ≤ B) :
    ∑ k ∈ range (B + 1), t.stepProb E ρ k = ρ.trace.re := by
  induction t generalizing B with
  | halt =>
    rw [sum_eq_single 0]
    · rfl
    · intro k _ hk; cases k with | zero => contradiction | succ => rfl
    · simp
  | measure _ _ op hTP next ih =>
    simp only [stepProb]
    rw [sum_comm]
    have hsub : ∀ a, ∑ k ∈ range (B + 1), (next a).stepProb E ((op a).apply ρ) k =
        ((op a).apply ρ).trace.re := fun a ↦
      ih a ((op a).apply ρ) ((le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a)).trans hB)
    simp_rw [hsub]
    exact sum_trace_re_of_isTracePreservingFamily hTP ρ
  | call anc idx next ih =>
    cases B with
    | zero => simp [queryDepth] at hB
    | succ B =>
      rw [sum_range_succ']
      have h0 : (QuantumTree.call anc idx next).stepProb E ρ 0 = 0 := rfl
      rw [h0, add_zero]
      simp only [stepProb]
      rw [ih (((E idx).amplified anc).apply ρ) (by simp only [queryDepth] at hB; omega),
        QuantumChannel.trace_apply]

/-- `stepProb` is real-homogeneous in `ρ`. -/
theorem stepProb_real_smul (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (c : ℝ)
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) (k : ℕ) :
    t.stepProb E (c • ρ) k = c * t.stepProb E ρ k := by
  induction t generalizing k with
  | halt => cases k with
    | zero => simp [stepProb, Matrix.trace_smul, Complex.real_smul]
    | succ => simp [stepProb]
  | measure _ _ op _ _ ih =>
    simp only [stepProb, QuantumCPMap.apply_real_smul, ih, ← mul_sum]
  | call anc idx _ ih =>
    cases k with
    | zero => simp [stepProb]
    | succ k =>
      simp only [stepProb, QuantumChannel.apply_real_smul, ih]

/-- `stepProb` depends continuously on the parameter `α` for any continuous oracle family `E`. -/
theorem continuous_stepProb {Θ α : Type*} [TopologicalSpace Θ] [TopologicalSpace α]
    (E : QuantumOracle Θ QIn QOut) (fidx : Idx → α → Θ)
    (hfidx : ∀ i, Continuous (fidx i)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    (g : α → Matrix (Fin anc) (Fin anc) ℂ) (hg : Continuous g) (k : ℕ) :
    Continuous fun x ↦ t.stepProb (fun i ↦ E.chan (fidx i x)) (g x) k := by
  induction t generalizing k with
  | halt => cases k with
    | zero =>
      exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hg)
    | succ => exact continuous_const
  | measure _ _ op _ _ ih =>
    exact continuous_finsetSum _ fun a _ ↦ ih a _ ((op a).continuous_apply.comp hg) k
  | call anc idx _ ih =>
    cases k with
    | zero => exact continuous_const
    | succ k =>
      exact ih _ (E.continuous_amplified_joint anc (hfidx idx) hg) k

/-- Tail probability weight `Pr[queries(t) > B]` starting on unnormalized state `ρ`. -/
@[expose] noncomputable def tailProb (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) (B : ℕ) : ℝ :=
  ∑ k ∈ (range (t.queryDepth + 1)).filter (B < ·), t.stepProb E ρ k

theorem tailProb_eq_sum (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) (B : ℕ) :
    t.tailProb E ρ B = ∑ k ∈ (range (t.queryDepth + 1)).filter (B < ·), t.stepProb E ρ k := rfl

theorem tailProb_nonneg (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) (B : ℕ) :
    0 ≤ t.tailProb E ρ B :=
  sum_nonneg fun k _ ↦ t.stepProb_nonneg E hρ k

theorem tailProb_eq_sum_filter (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ)
    (B M : ℕ) (hM : t.queryDepth ≤ M) :
    t.tailProb E ρ B = ∑ k ∈ (range (M + 1)).filter (B < ·), t.stepProb E ρ k := by
  refine sum_subset (filter_subset_filter _ (range_mono (Nat.succ_le_succ hM))) fun k hk hnk ↦ ?_
  rw [mem_filter] at hk hnk
  push Not at hnk
  have hlt : t.queryDepth < k := by
    by_contra hle
    exact (hnk (mem_range.mpr (by omega))).not_gt hk.2
  exact t.stepProb_eq_zero_of_lt E ρ hlt

/-- Expected number of oracle queries made by `t` starting on unnormalized state `ρ`. -/
@[expose] noncomputable def expectedCost (E : Idx → QuantumChannel QIn QOut) :
    ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc → Matrix (Fin anc) (Fin anc) ℂ → ℝ
  | _, .halt _ _ _ _, _ => 0
  | _, .measure m _ op _ next, ρ => ∑ a : Fin m, (next a).expectedCost E ((op a).apply ρ)
  | _, .call anc idx next, ρ =>
      ρ.trace.re + next.expectedCost E (((E idx).amplified anc).apply ρ)

@[simp] theorem expectedCost_halt (E : Idx → QuantumChannel QIn QOut) {anc : ℕ} (m : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) HOut) (hTP : IsTracePreservingFamily op)
    (cout : Fin m → COut) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (QuantumTree.halt m op hTP cout).expectedCost E ρ = 0 := rfl

@[simp] theorem expectedCost_measure (E : Idx → QuantumChannel QIn QOut) {anc : ℕ} (m anc' : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) (Fin anc')) (hTP : IsTracePreservingFamily op)
    (next : Fin m → QuantumTree Idx QIn QOut HOut COut anc')
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (QuantumTree.measure m anc' op hTP next).expectedCost E ρ =
      ∑ a : Fin m, (next a).expectedCost E ((op a).apply ρ) := rfl

@[simp] theorem expectedCost_call (E : Idx → QuantumChannel QIn QOut) (anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut))
    (ρ : Matrix (Fin (anc * Fintype.card QIn)) (Fin (anc * Fintype.card QIn)) ℂ) :
    (QuantumTree.call anc idx next).expectedCost E ρ =
      ρ.trace.re + next.expectedCost E (((E idx).amplified anc).apply ρ) := rfl

@[simp] theorem expectedCost_haltConst (E : Idx → QuantumChannel QIn QOut) (anc : ℕ)
    (σ₀ : DensityState HOut) (c₀ : COut) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (haltConst (Idx := Idx) (QIn := QIn) (QOut := QOut) anc σ₀ c₀).expectedCost E ρ = 0 := rfl

/-- Expected squared number of oracle queries made by `t` starting on unnormalized state `ρ`. -/
@[expose] noncomputable def expectedSqCost (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) : ℝ :=
  ∑ k ∈ range (t.queryDepth + 1), ((k : ℝ) ^ 2) * t.stepProb E ρ k

theorem expectedSqCost_eq_sum (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    t.expectedSqCost E ρ = ∑ k ∈ range (t.queryDepth + 1), ((k : ℝ) ^ 2) * t.stepProb E ρ k := rfl

theorem expectedCost_nonneg (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ t.expectedCost E ρ := by
  induction t with
  | halt => exact le_rfl
  | measure _ _ op _ _ ih =>
    exact sum_nonneg fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact add_nonneg (posSemidef_trace_re_nonneg hρ)
      (ih (((E idx).amplified anc).posSemidef_apply hρ))

/-- `expectedCost` agrees with the first moment `∑ k, k · stepProb k`. -/
theorem expectedCost_eq_sum_stepProb (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ)
    {B : ℕ} (hB : t.queryDepth ≤ B) :
    t.expectedCost E ρ = ∑ k ∈ range (B + 1), (k : ℝ) * t.stepProb E ρ k := by
  induction t generalizing B with
  | halt =>
    refine (sum_eq_zero fun k _ ↦ ?_).symm
    cases k with
    | zero => simp
    | succ => simp [stepProb]
  | measure _ _ op _ next ih =>
    simp only [expectedCost, stepProb, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦
      ih a ((op a).apply ρ) ((le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a)).trans hB)
  | call anc idx next ih =>
    cases B with
    | zero => simp [queryDepth] at hB
    | succ B =>
      have hB' : next.queryDepth ≤ B := by simp only [queryDepth] at hB; omega
      rw [sum_range_succ']
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, stepProb,
        add_mul, one_mul, sum_add_distrib]
      rw [← ih (((E idx).amplified anc).apply ρ) hB',
        next.sum_stepProb E (((E idx).amplified anc).apply ρ) hB',
        QuantumChannel.trace_apply, add_comm]
      rfl

theorem expectedCost_real_smul (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (c : ℝ)
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    t.expectedCost E (c • ρ) = c * t.expectedCost E ρ := by
  rw [t.expectedCost_eq_sum_stepProb E _ le_rfl, t.expectedCost_eq_sum_stepProb E _ le_rfl,
    mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [stepProb_real_smul]; ring

theorem expectedCost_le_queryDepth (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    t.expectedCost E ρ ≤ (t.queryDepth : ℝ) * ρ.trace.re := by
  rw [t.expectedCost_eq_sum_stepProb E ρ le_rfl, ← t.sum_stepProb E ρ le_rfl, mul_sum]
  refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (t.stepProb_nonneg E hρ k)
  exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)

theorem expectedSqCost_eq_sum_stepProb (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ)
    {B : ℕ} (hB : t.queryDepth ≤ B) :
    t.expectedSqCost E ρ = ∑ k ∈ range (B + 1), ((k : ℝ) ^ 2) * t.stepProb E ρ k := by
  refine sum_subset (range_mono (Nat.succ_le_succ hB)) fun k _ hnk ↦ ?_
  have hlt : t.queryDepth < k := by simp only [mem_range, not_lt] at hnk; omega
  rw [t.stepProb_eq_zero_of_lt E ρ hlt, mul_zero]

theorem expectedSqCost_nonneg (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ t.expectedSqCost E ρ :=
  sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (t.stepProb_nonneg E hρ k)

theorem expectedSqCost_le_sq_queryDepth (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    t.expectedSqCost E ρ ≤ ((t.queryDepth : ℝ) ^ 2) * ρ.trace.re := by
  rw [expectedSqCost, ← t.sum_stepProb E ρ le_rfl, mul_sum]
  refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (t.stepProb_nonneg E hρ k)
  have hle : (k : ℝ) ≤ t.queryDepth := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Markov / Chebyshev second-moment tail inequality on a single normalized `QuantumTree`. -/
theorem sq_mul_tailProb_le_variance (E : Idx → QuantumChannel QIn QOut)
    (t : QuantumTree Idx QIn QOut HOut COut 1) (μ₀ c : ℝ) (B : ℕ)
    (hc : 0 ≤ c) (hB : μ₀ + c ≤ (B : ℝ)) :
    c ^ 2 * t.tailProb E initAncilla B ≤
      t.expectedSqCost E initAncilla - 2 * μ₀ * t.expectedCost E initAncilla + μ₀ ^ 2 := by
  have hcen : ∑ k ∈ range (t.queryDepth + 1),
      ((k : ℝ) - μ₀) ^ 2 * t.stepProb E initAncilla k =
      t.expectedSqCost E initAncilla - 2 * μ₀ * t.expectedCost E initAncilla + μ₀ ^ 2 := by
    have hexp : ∀ k : ℕ, ((k : ℝ) - μ₀) ^ 2 * t.stepProb E initAncilla k =
        ((k : ℝ) ^ 2) * t.stepProb E initAncilla k -
          2 * μ₀ * ((k : ℝ) * t.stepProb E initAncilla k) +
          μ₀ ^ 2 * t.stepProb E initAncilla k := fun _ ↦ by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← t.expectedCost_eq_sum_stepProb E initAncilla le_rfl,
      t.sum_stepProb E initAncilla le_rfl, trace_re_initAncilla, mul_one]
    rfl
  rw [← hcen, tailProb, mul_sum]
  refine (sum_le_sum fun k hk ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
      mul_nonneg (sq_nonneg _) (t.stepProb_nonneg E posSemidef_initAncilla k))
  have hlt : (B : ℝ) < (k : ℝ) := by exact_mod_cast (mem_filter.mp hk).2
  refine mul_le_mul_of_nonneg_right ?_ (t.stepProb_nonneg E posSemidef_initAncilla k)
  nlinarith

/-- First-moment Markov query-tail inequality `B · Pr[T > B] ≤ E[T]`. -/
theorem mul_tailProb_le_expectedCost (E : Idx → QuantumChannel QIn QOut)
    (t : QuantumTree Idx QIn QOut HOut COut 1) (B : ℕ) :
    (B : ℝ) * t.tailProb E initAncilla B ≤ t.expectedCost E initAncilla := by
  rw [t.expectedCost_eq_sum_stepProb E initAncilla le_rfl, tailProb, mul_sum]
  refine (sum_le_sum fun k hk ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
      mul_nonneg (Nat.cast_nonneg k) (t.stepProb_nonneg E posSemidef_initAncilla k))
  have hlt : (B : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_filter.mp hk).2.le
  exact mul_le_mul_of_nonneg_right hlt (t.stepProb_nonneg E posSemidef_initAncilla k)

/-- Born-rule unnormalized error probability `Pr[(ρ_out, c_out) ∉ S]` starting on `ρ`. -/
@[expose] noncomputable def errorProb (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut)) :
    ∀ {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc → Matrix (Fin anc) (Fin anc) ℂ → ℝ
  | _, .halt m op _ cout, ρ => by
      classical
      exact ∑ a : Fin m,
        let σ := (op a).apply ρ
        if h : σ.PosSemidef ∧ 0 < σ.trace.re then
          if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ S then 0 else σ.trace.re
        else 0
  | _, .measure m _ op _ next, ρ =>
      ∑ a : Fin m, (next a).errorProb E S ((op a).apply ρ)
  | _, .call anc idx next, ρ =>
      next.errorProb E S (((E idx).amplified anc).apply ρ)

theorem errorProb_halt (E : Idx → QuantumChannel QIn QOut) (S : Set (DensityState HOut × COut))
    {anc : ℕ} (m : ℕ) (op : Fin m → QuantumCPMap (Fin anc) HOut)
    (hTP : IsTracePreservingFamily op) (cout : Fin m → COut)
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (QuantumTree.halt m op hTP cout).errorProb E S ρ = by
      classical
      exact ∑ a : Fin m,
        let σ := (op a).apply ρ
        if h : σ.PosSemidef ∧ 0 < σ.trace.re then
          if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ S then 0 else σ.trace.re
        else 0 := rfl

@[simp] theorem errorProb_measure (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut)) {anc : ℕ} (m anc' : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) (Fin anc')) (hTP : IsTracePreservingFamily op)
    (next : Fin m → QuantumTree Idx QIn QOut HOut COut anc')
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (QuantumTree.measure m anc' op hTP next).errorProb E S ρ =
      ∑ a : Fin m, (next a).errorProb E S ((op a).apply ρ) := rfl

@[simp] theorem errorProb_call (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut)) (anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut))
    (ρ : Matrix (Fin (anc * Fintype.card QIn)) (Fin (anc * Fintype.card QIn)) ℂ) :
    (QuantumTree.call anc idx next).errorProb E S ρ =
      next.errorProb E S (((E idx).amplified anc).apply ρ) := rfl

theorem errorProb_nonneg (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ t.errorProb E S ρ := by
  induction t with
  | halt =>
    classical
    refine sum_nonneg fun a _ ↦ ?_
    dsimp only
    split_ifs with h
    · exact le_rfl
    · exact h.2.le
    · exact le_rfl
  | measure _ _ op _ _ ih =>
    exact sum_nonneg fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact ih (((E idx).amplified anc).posSemidef_apply hρ)

theorem errorProb_le_trace_re (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    t.errorProb E S ρ ≤ ρ.trace.re := by
  induction t with
  | halt _ op hTP _ =>
    classical
    rw [← sum_trace_re_of_isTracePreservingFamily hTP ρ]
    refine sum_le_sum fun a _ ↦ ?_
    have hnn := posSemidef_trace_re_nonneg ((op a).posSemidef_apply hρ)
    dsimp only
    split_ifs <;> linarith
  | measure _ _ op hTP _ ih =>
    rw [← sum_trace_re_of_isTracePreservingFamily hTP ρ]
    exact sum_le_sum fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact (ih (((E idx).amplified anc).posSemidef_apply hρ)).trans_eq
      (congrArg Complex.re (QuantumChannel.trace_apply _ _))

theorem errorProb_mono (E : Idx → QuantumChannel QIn QOut)
    {S₁ S₂ : Set (DensityState HOut × COut)} (hS : S₁ ⊆ S₂) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    t.errorProb E S₂ ρ ≤ t.errorProb E S₁ ρ := by
  induction t with
  | halt =>
    classical
    refine sum_le_sum fun a _ ↦ ?_
    dsimp only
    split_ifs with h h2 h1 h1
    · exact le_rfl
    · exact h.2.le
    · exact (h2 (hS h1)).elim
    · exact le_rfl
    · exact le_rfl
  | measure _ _ op _ _ ih =>
    exact sum_le_sum fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact ih (((E idx).amplified anc).posSemidef_apply hρ)

@[simp] theorem errorProb_univ (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    t.errorProb E Set.univ ρ = 0 := by
  induction t with
  | halt => classical simp [errorProb]
  | measure _ _ _ _ _ ih => simp [errorProb, ih]
  | call _ _ _ ih => simp [errorProb, ih]

/-- Finite-intersection union bound for Born-rule error probability. -/
theorem errorProb_iInter_le_sum {ι : Type*} [Fintype ι] (E : Idx → QuantumChannel QIn QOut)
    (S : ι → Set (DensityState HOut × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    t.errorProb E (⋂ i : ι, S i) ρ ≤ ∑ i : ι, t.errorProb E (S i) ρ := by
  induction t with
  | halt _ op _ cout =>
    classical
    dsimp only [errorProb]
    rw [sum_comm]
    refine sum_le_sum fun a _ ↦ ?_
    by_cases h : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re
    · simp only [eq_true h, ↓reduceDIte]
      by_cases hall : (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ ⋂ i : ι, S i
      · simp only [hall, ↓reduceIte]
        exact sum_nonneg fun i _ ↦ by split_ifs <;> linarith [h.2]
      · simp only [hall, ↓reduceIte]
        rw [Set.mem_iInter, not_forall] at hall
        obtain ⟨i₀, hi₀⟩ := hall
        refine le_trans ?_
          (single_le_sum (f := fun i : ι ↦
            if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ S i then (0 : ℝ)
            else ((op a).apply ρ).trace.re)
            (fun i _ ↦ by split_ifs <;> linarith [h.2]) (mem_univ i₀))
        simp [hi₀]
    · simp only [eq_false h, ↓reduceDIte]
      exact sum_nonneg fun _ _ ↦ le_rfl
  | measure _ _ op _ _ ih =>
    dsimp only [errorProb]
    rw [sum_comm]
    exact sum_le_sum fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact ih (((E idx).amplified anc).posSemidef_apply hρ)

/-- Positive homogeneity `errorProb (c • ρ) = c * errorProb ρ` for `c ≥ 0`. -/
theorem errorProb_real_smul (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) {c : ℝ} (hc : 0 ≤ c)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    t.errorProb E S (c • ρ) = c * t.errorProb E S ρ := by
  induction t with
  | halt _ op _ _ =>
    classical
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp [errorProb]
    · simp only [errorProb, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      have hσ := (op a).posSemidef_apply hρ
      have hsc : (op a).apply (c • ρ) = c • (op a).apply ρ := (op a).apply_real_smul c ρ
      have htr : (c • (op a).apply ρ).trace.re = c * ((op a).apply ρ).trace.re := by
        simp [Matrix.trace_smul, Complex.real_smul]
      by_cases hp : 0 < ((op a).apply ρ).trace.re
      · have h1 : (c • (op a).apply ρ).PosSemidef ∧ 0 < (c • (op a).apply ρ).trace.re :=
          ⟨hσ.smul hcpos.le, by rw [htr]; exact mul_pos hcpos hp⟩
        have h2 : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re := ⟨hσ, hp⟩
        have heq_st : DensityState.ofPosSemidef h1.1 h1.2 =
            DensityState.ofPosSemidef h2.1 h2.2 :=
          DensityState.ext (normalizeDensity_smul_pos hcpos _)
        simp only [hsc]
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
        simp only [heq_st, htr]
        split_ifs <;> simp
      · have h1 : ¬((c • (op a).apply ρ).PosSemidef ∧ 0 < (c • (op a).apply ρ).trace.re) := by
          rintro ⟨_, hpos⟩
          rw [htr] at hpos
          exact hp (pos_of_mul_pos_right hpos hcpos.le)
        have h2 : ¬(((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re) :=
          fun h ↦ hp h.2
        simp only [hsc]
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
        simp
  | measure _ _ op _ _ ih =>
    simp only [errorProb, QuantumCPMap.apply_real_smul, mul_sum]
    exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    simp only [errorProb, QuantumChannel.apply_real_smul]
    exact ih (((E idx).amplified anc).posSemidef_apply hρ)

/-- Joint measurability of `x ↦ t.errorProb (fun i ↦ E.chan (fidx i x)) (F x) (g x)`. -/
theorem measurable_errorProb {Θ α : Type*} [TopologicalSpace Θ]
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace COut]
    (E : QuantumOracle Θ QIn QOut) (fidx : Idx → α → Θ)
    (hfidx : ∀ i, Continuous (fidx i))
    {F : α → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {p : α × (DensityState HOut × COut) | p.2 ∈ F p.1})
    {anc : ℕ} (t : QuantumTree Idx QIn QOut HOut COut anc)
    (g : α → Matrix (Fin anc) (Fin anc) ℂ) (hg : Continuous g)
    (hpsd : ∀ x, (g x).PosSemidef) :
    Measurable fun x ↦ t.errorProb (fun i ↦ E.chan (fidx i x)) (F x) (g x) := by
  classical
  induction t with
  | halt _ op _ cout =>
    refine Finset.measurable_sum univ fun a _ ↦ ?_
    let σ : α → Matrix HOut HOut ℂ := fun x ↦ (op a).apply (g x)
    have hσ_cont : Continuous σ := (op a).continuous_apply.comp hg
    have hσ_psd : ∀ x, (σ x).PosSemidef := fun x ↦ (op a).posSemidef_apply (hpsd x)
    have htr_cont : Continuous fun x ↦ (σ x).trace.re :=
      Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hσ_cont)
    let posSet : Set α := {x | 0 < (σ x).trace.re}
    have hpos_meas : MeasurableSet posSet := (isOpen_lt continuous_const htr_cont).measurableSet
    by_cases hne : Nonempty HOut
    · let h₀ : HOut := Classical.choice hne
      let st : α → DensityState HOut := fun x ↦
        if hp : 0 < (σ x).trace.re then DensityState.ofPosSemidef (hσ_psd x) hp
        else DensityState.basis h₀
      have hst_meas : Measurable st := by
        refine measurable_densityState_mk (fun i j ↦ ?_) fun x ↦ (st x).isDensity
        have heq : (fun x ↦ (st x).mat i j) = fun x ↦
            if 0 < (σ x).trace.re then Cslib.Quantum.normalizeDensity (σ x) i j
            else (DensityState.basis h₀).mat i j := by
          ext x; by_cases hp : 0 < (σ x).trace.re <;> simp [st, hp]
        rw [heq]
        have hnorm_meas : Measurable fun x ↦ Cslib.Quantum.normalizeDensity (σ x) i j := by
          simp only [Cslib.Quantum.normalizeDensity_apply, Matrix.smul_apply, Complex.real_smul]
          exact (Complex.continuous_ofReal.measurable.comp htr_cont.measurable.inv).mul
            ((continuous_apply j).comp ((continuous_apply i).comp hσ_cont)).measurable
        exact Measurable.ite hpos_meas hnorm_meas measurable_const
      let hitSet : Set α := {x | (st x, cout a) ∈ F x}
      have hhit_meas : MeasurableSet hitSet :=
        (measurable_id.prodMk (hst_meas.prodMk measurable_const)) hF
      have hval : (fun x ↦
          if h : (σ x).PosSemidef ∧ 0 < (σ x).trace.re then
            if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ F x then (0 : ℝ) else (σ x).trace.re
          else 0) =
          fun x ↦ if x ∈ posSet ∩ hitSetᶜ then (σ x).trace.re else 0 := by
        ext x
        by_cases hp : 0 < (σ x).trace.re
        · have h : (σ x).PosSemidef ∧ 0 < (σ x).trace.re := ⟨hσ_psd x, hp⟩
          have hst_eq : st x = DensityState.ofPosSemidef h.1 h.2 := by simp [st, hp]
          rw [dite_eq_left_of_eq_true (eq_true h)]
          simp only [posSet, hitSet, Set.mem_inter_iff, Set.mem_compl_iff,
            Set.mem_ofPred_eq, hp, true_and, hst_eq]
          by_cases hm : (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ F x <;> simp [hm]
        · have h : ¬((σ x).PosSemidef ∧ 0 < (σ x).trace.re) := fun hc ↦ hp hc.2
          rw [dite_eq_right_of_eq_false (eq_false h)]
          simp [posSet, hp]
      change Measurable fun x ↦
        if h : (σ x).PosSemidef ∧ 0 < (σ x).trace.re then
          if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ F x then (0 : ℝ) else (σ x).trace.re
        else 0
      rw [hval]
      exact Measurable.ite (hpos_meas.inter hhit_meas.compl) htr_cont.measurable measurable_const
    · have hempty : IsEmpty HOut := not_nonempty_iff.mp hne
      have h0 : ∀ x, (σ x).trace.re = 0 := fun x ↦ by simp [Matrix.trace]
      have hval : (fun x ↦
          if h : (σ x).PosSemidef ∧ 0 < (σ x).trace.re then
            if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ F x then (0 : ℝ) else (σ x).trace.re
          else 0) = fun _ ↦ 0 := by
        ext x
        have hn : ¬((σ x).PosSemidef ∧ 0 < (σ x).trace.re) := fun hc ↦ by linarith [hc.2, h0 x]
        rw [dite_eq_right_of_eq_false (eq_false hn)]
      change Measurable fun x ↦
        if h : (σ x).PosSemidef ∧ 0 < (σ x).trace.re then
          if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ F x then (0 : ℝ) else (σ x).trace.re
        else 0
      rw [hval]
      exact measurable_const
  | measure _ _ op _ _ ih =>
    exact Finset.measurable_sum univ fun a _ ↦
      ih a _ ((op a).continuous_apply.comp hg) fun x ↦ (op a).posSemidef_apply (hpsd x)
  | call anc idx _ ih =>
    exact ih _ (E.continuous_amplified_joint anc (hfidx idx) hg)
      fun x ↦ ((E.chan (fidx idx x)).amplified anc).posSemidef_apply (hpsd x)

/-- Under classical output (`[Subsingleton HOut]`), any two density states on `HOut` coincide. -/
theorem densityState_eq_of_subsingleton [Subsingleton HOut] (τ σ : DensityState HOut) :
    τ = σ := by
  ext i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  have h1 : τ.mat.trace = τ.mat i i := by
    simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_subsingleton _ i]
  have h2 : σ.mat.trace = σ.mat i i := by
    simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_subsingleton _ i]
  rw [← h1, ← h2, τ.isDensity.trace_eq_one, σ.isDensity.trace_eq_one]

/-- Under classical output (`[Subsingleton HOut]`), Born's rule simplifies terminal `errorProb` to
the linear trace sum `∑_{a : (σ₀, cout a) ∉ S} Tr(op_a(ρ))`. -/
theorem errorProb_halt_subsingleton [Subsingleton HOut] (E : Idx → QuantumChannel QIn QOut)
    (S : Set (DensityState HOut × COut)) (σ₀ : DensityState HOut)
    {anc : ℕ} (m : ℕ) (op : Fin m → QuantumCPMap (Fin anc) HOut)
    (hTP : IsTracePreservingFamily op) (cout : Fin m → COut)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    (QuantumTree.halt (Idx := Idx) (QIn := QIn) (QOut := QOut) m op hTP cout).errorProb E S ρ =
      by
        classical
        exact ∑ a : Fin m, if (σ₀, cout a) ∈ S then 0 else ((op a).apply ρ).trace.re := by
  classical
  dsimp only [errorProb]
  refine sum_congr rfl fun a _ ↦ ?_
  have hσ := (op a).posSemidef_apply hρ
  by_cases hp : 0 < ((op a).apply ρ).trace.re
  · have h : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re := ⟨hσ, hp⟩
    have hst := densityState_eq_of_subsingleton (DensityState.ofPosSemidef h.1 h.2) σ₀
    rw [dite_eq_left_of_eq_true (eq_true h), hst]
  · have h0 : ((op a).apply ρ).trace.re = 0 :=
      le_antisymm (not_lt.mp hp) (posSemidef_trace_re_nonneg hσ)
    have h : ¬(((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re) := fun hc ↦ hp hc.2
    rw [dite_eq_right_of_eq_false (eq_false h), h0]
    simp

@[simp] theorem stepProb_mapCOut {COut' : Type*} (g : COut → COut')
    (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) (k : ℕ) :
    (t.mapCOut g).stepProb E ρ k = t.stepProb E ρ k := by
  induction t generalizing k with
  | halt => cases k <;> rfl
  | measure _ _ _ _ _ ih => simp [mapCOut, stepProb, ih]
  | call _ _ _ ih => cases k <;> simp [mapCOut, stepProb, ih]

@[simp] theorem expectedCost_mapCOut {COut' : Type*} (g : COut → COut')
    (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (t.mapCOut g).expectedCost E ρ = t.expectedCost E ρ := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [mapCOut, expectedCost, ih]
  | call _ _ _ ih => simp [mapCOut, expectedCost, ih]

@[simp] theorem errorProb_mapCOut {COut' : Type*} (g : COut → COut')
    (E : Idx → QuantumChannel QIn QOut) (S : Set (DensityState HOut × COut')) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (t.mapCOut g).errorProb E S ρ = t.errorProb E {p | (p.1, g p.2) ∈ S} ρ := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [mapCOut, errorProb, ih]
  | call _ _ _ ih => simp [mapCOut, errorProb, ih]

@[simp] theorem stepProb_mapHOut [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) (k : ℕ) :
    (t.mapHOut Ψ).stepProb E ρ k = t.stepProb E ρ k := by
  induction t generalizing k with
  | halt => cases k <;> rfl
  | measure _ _ _ _ _ ih => simp [mapHOut, stepProb, ih]
  | call _ _ _ ih => cases k <;> simp [mapHOut, stepProb, ih]

@[simp] theorem expectedCost_mapHOut [DecidableEq HOut] {HOut' : Type*} [Fintype HOut']
    (Ψ : QuantumChannel HOut HOut') (E : Idx → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (t.mapHOut Ψ).expectedCost E ρ = t.expectedCost E ρ := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [mapHOut, expectedCost, ih]
  | call _ _ _ ih => simp [mapHOut, expectedCost, ih]

@[simp] theorem stepProb_mapIdx {Idx' : Type*} (f : Idx → Idx')
    (E : Idx' → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) (k : ℕ) :
    (t.mapIdx f).stepProb E ρ k = t.stepProb (E ∘ f) ρ k := by
  induction t generalizing k with
  | halt => cases k <;> rfl
  | measure _ _ _ _ _ ih => simp [mapIdx, stepProb, ih]
  | call _ _ _ ih => cases k <;> simp [mapIdx, stepProb, ih]

@[simp] theorem expectedCost_mapIdx {Idx' : Type*} (f : Idx → Idx')
    (E : Idx' → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (t.mapIdx f).expectedCost E ρ = t.expectedCost (E ∘ f) ρ := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [mapIdx, expectedCost, ih]
  | call _ _ _ ih => simp [mapIdx, expectedCost, ih]

@[simp] theorem errorProb_mapIdx {Idx' : Type*} (f : Idx → Idx')
    (E : Idx' → QuantumChannel QIn QOut) (S : Set (DensityState HOut × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (t.mapIdx f).errorProb E S ρ = t.errorProb (E ∘ f) S ρ := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih => simp [mapIdx, errorProb, ih]
  | call _ _ _ ih => simp [mapIdx, errorProb, ih]

/-- Applying the physical partial-trace channel `partialTraceCoord H i` at termination computes
the exact coordinate-`i` marginal error probability. -/
theorem errorProb_mapHOut_partialTrace {n : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (i : Fin n) (E : Idx → QuantumChannel QIn QOut) (S : Set (DensityState H × COut)) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut (Fin n → H) COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    (t.mapHOut (QuantumChannel.partialTraceCoord H i)).errorProb E S ρ =
      t.errorProb E {p | (p.1.marginal i, p.2) ∈ S} ρ := by
  induction t with
  | halt _ op _ cout =>
    classical
    dsimp only [mapHOut, errorProb]
    refine sum_congr rfl fun a _ ↦ ?_
    let M := ((QuantumChannel.partialTraceCoord H i).toQuantumCPMap.comp (op a)).apply ρ
    have hσ := (op a).posSemidef_apply hρ
    have heq : M = marginalMatrix i ((op a).apply ρ) := by
      dsimp only [M]
      rw [QuantumCPMap.apply_comp]
      exact QuantumChannel.apply_partialTraceCoord (H := H) i _
    have htr : M.trace.re = ((op a).apply ρ).trace.re := by
      rw [heq, trace_marginalMatrix]
    change (if h : M.PosSemidef ∧ 0 < M.trace.re then
        if (DensityState.ofPosSemidef h.1 h.2, cout a) ∈ S then 0 else M.trace.re
      else 0) = _
    by_cases hp : 0 < ((op a).apply ρ).trace.re
    · have h1 : M.PosSemidef ∧ 0 < M.trace.re :=
        ⟨heq ▸ posSemidef_marginalMatrix i hσ, by rw [htr]; exact hp⟩
      have h2 : ((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re := ⟨hσ, hp⟩
      have hst : DensityState.ofPosSemidef h1.1 h1.2 =
          (DensityState.ofPosSemidef h2.1 h2.2).marginal i := by
        ext x y
        change Cslib.Quantum.normalizeDensity M x y =
          marginalMatrix i (Cslib.Quantum.normalizeDensity ((op a).apply ρ)) x y
        rw [heq, marginalMatrix_normalizeDensity]
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      simp only [hst, Set.mem_ofPred_eq, htr]
    · have h1 : ¬(M.PosSemidef ∧ 0 < M.trace.re) := by rw [htr]; exact fun hc ↦ hp hc.2
      have h2 : ¬(((op a).apply ρ).PosSemidef ∧ 0 < ((op a).apply ρ).trace.re) := fun hc ↦ hp hc.2
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  | measure _ _ op _ _ ih =>
    exact sum_congr rfl fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    exact ih (((E idx).amplified anc).posSemidef_apply hρ)

/-! ### Budget truncation -/

/-- Truncate `t` after at most `B` oracle queries, emitting default `(σ₀, c₀)` if exceeded. -/
@[expose] noncomputable def truncate (σ₀ : DensityState HOut) (c₀ : COut) :
    ∀ (_B : ℕ) {anc : ℕ}, QuantumTree Idx QIn QOut HOut COut anc →
      QuantumTree Idx QIn QOut HOut COut anc
  | _, _, .halt m op hTP cout => .halt m op hTP cout
  | B, _, .measure m anc' op hTP next =>
      .measure m anc' op hTP fun a ↦ (next a).truncate σ₀ c₀ B
  | 0, _, .call anc _ _ => haltConst (anc * Fintype.card QIn) σ₀ c₀
  | B + 1, _, .call anc idx next => .call anc idx (next.truncate σ₀ c₀ B)

omit [DecidableEq QIn] in
@[simp] theorem truncate_halt (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) {anc : ℕ} (m : ℕ)
    (op : Fin m → QuantumCPMap (Fin anc) HOut) (hTP : IsTracePreservingFamily op)
    (cout : Fin m → COut) :
    (QuantumTree.halt (Idx := Idx) (QIn := QIn) (QOut := QOut) m op hTP cout).truncate σ₀ c₀ B =
      .halt m op hTP cout := rfl

omit [DecidableEq QIn] in
@[simp] theorem truncate_measure (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) {anc : ℕ}
    (m anc' : ℕ) (op : Fin m → QuantumCPMap (Fin anc) (Fin anc'))
    (hTP : IsTracePreservingFamily op)
    (next : Fin m → QuantumTree Idx QIn QOut HOut COut anc') :
    (QuantumTree.measure m anc' op hTP next).truncate σ₀ c₀ B =
      .measure m anc' op hTP fun a ↦ (next a).truncate σ₀ c₀ B := rfl

omit [DecidableEq QIn] in
@[simp] theorem truncate_call_zero (σ₀ : DensityState HOut) (c₀ : COut) (anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut)) :
    (QuantumTree.call anc idx next).truncate σ₀ c₀ 0 =
      haltConst (anc * Fintype.card QIn) σ₀ c₀ := rfl

omit [DecidableEq QIn] in
@[simp] theorem truncate_call_succ (σ₀ : DensityState HOut) (c₀ : COut) (B anc : ℕ) (idx : Idx)
    (next : QuantumTree Idx QIn QOut HOut COut (anc * Fintype.card QOut)) :
    (QuantumTree.call anc idx next).truncate σ₀ c₀ (B + 1) =
      .call anc idx (next.truncate σ₀ c₀ B) := rfl

omit [DecidableEq QIn] in
theorem queryDepth_truncate_le (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) {anc : ℕ}
    (t : QuantumTree Idx QIn QOut HOut COut anc) :
    (t.truncate σ₀ c₀ B).queryDepth ≤ B := by
  induction t generalizing B with
  | halt => exact Nat.zero_le B
  | measure _ _ _ _ _ ih =>
    simp only [truncate, queryDepth]
    exact Finset.sup_le fun a _ ↦ ih a B
  | call _ _ _ ih =>
    cases B with
    | zero => simp [truncate]
    | succ B =>
      simp only [truncate, queryDepth]
      have h := ih B
      omega

/-- Truncation increases Born-rule error probability by at most `tailProb B`. -/
theorem errorProb_truncate_le (σ₀ : DensityState HOut) (c₀ : COut)
    (E : Idx → QuantumChannel QIn QOut) (S : Set (DensityState HOut × COut))
    (B : ℕ) {anc : ℕ} (t : QuantumTree Idx QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    (t.truncate σ₀ c₀ B).errorProb E S ρ ≤ t.errorProb E S ρ + t.tailProb E ρ B := by
  induction t generalizing B with
  | halt =>
    exact le_add_of_nonneg_right (tailProb_nonneg E _ hρ B)
  | measure _ _ op hTP next ih =>
    have htail : (QuantumTree.measure _ _ op hTP next).tailProb E ρ B =
        ∑ a, (next a).tailProb E ((op a).apply ρ) B := by
      let M := (QuantumTree.measure _ _ op hTP next).queryDepth
      rw [tailProb_eq_sum_filter _ _ _ B M le_rfl]
      simp only [stepProb]
      rw [sum_comm]
      exact sum_congr rfl fun a _ ↦
        ((next a).tailProb_eq_sum_filter E _ B M
          (le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a))).symm
    rw [htail]
    dsimp only [truncate, errorProb]
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ ↦ ih a B ((op a).posSemidef_apply hρ)
  | call anc idx next ih =>
    cases B with
    | zero =>
      have htail : (QuantumTree.call anc idx next).tailProb E ρ 0 = ρ.trace.re := by
        rw [← (QuantumTree.call anc idx next).sum_stepProb E ρ le_rfl]
        unfold tailProb
        dsimp only [queryDepth]
        rw [sum_range_succ']
        have h0 : (QuantumTree.call anc idx next).stepProb E ρ 0 = 0 := rfl
        rw [h0, add_zero]
        have hfilt : (range (1 + next.queryDepth + 1)).filter (0 < ·) =
            (range (1 + next.queryDepth)).image (· + 1) := by
          ext k
          simp only [mem_filter, mem_range, mem_image]
          refine ⟨fun ⟨hk, hpos⟩ ↦ ⟨k - 1, by omega, by omega⟩, ?_⟩
          rintro ⟨j, hj, rfl⟩; omega
        rw [hfilt, sum_image fun _ _ _ _ h ↦ by omega]
      rw [htail]
      exact ((haltConst _ σ₀ c₀).errorProb_le_trace_re E S hρ).trans
        (le_add_of_nonneg_left (errorProb_nonneg E S _ hρ))
    | succ B =>
      have htail : (QuantumTree.call anc idx next).tailProb E ρ (B + 1) =
          next.tailProb E (((E idx).amplified anc).apply ρ) B := by
        unfold tailProb
        dsimp only [queryDepth]
        have hfilt : (range (1 + next.queryDepth + 1)).filter (B + 1 < ·) =
            ((range (next.queryDepth + 1)).filter (B < ·)).image (· + 1) := by
          ext k
          simp only [mem_filter, mem_range, mem_image]
          refine ⟨fun ⟨hk, hpos⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
          rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; omega
        rw [hfilt, sum_image fun _ _ _ _ h ↦ by omega]
        rfl
      rw [htail]
      exact ih B (((E idx).amplified anc).posSemidef_apply hρ)

/-! ### Single-coordinate internal simulation (`simCoord`, Section 4) -/

/-- Expected queries made by an `n`-oracle tree `t` specifically to coordinate `i`. -/
@[expose] noncomputable def coordCost {n : ℕ} (E : Fin n → QuantumChannel QIn QOut) (i : Fin n) :
    ∀ {anc : ℕ}, QuantumTree (Fin n) QIn QOut HOut COut anc → Matrix (Fin anc) (Fin anc) ℂ → ℝ
  | _, .halt _ _ _ _, _ => 0
  | _, .measure m _ op _ next, ρ => ∑ a : Fin m, (next a).coordCost E i ((op a).apply ρ)
  | _, .call anc idx next, ρ =>
      (if idx = i then ρ.trace.re else 0) +
        next.coordCost E i (((E idx).amplified anc).apply ρ)

theorem coordCost_nonneg {n : ℕ} (E : Fin n → QuantumChannel QIn QOut) (i : Fin n) {anc : ℕ}
    (t : QuantumTree (Fin n) QIn QOut HOut COut anc)
    {ρ : Matrix (Fin anc) (Fin anc) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ t.coordCost E i ρ := by
  induction t with
  | halt => exact le_rfl
  | measure _ _ op _ _ ih =>
    exact sum_nonneg fun a _ ↦ ih a ((op a).posSemidef_apply hρ)
  | call anc idx _ ih =>
    refine add_nonneg ?_ (ih (((E idx).amplified anc).posSemidef_apply hρ))
    split_ifs
    · exact posSemidef_trace_re_nonneg hρ
    · exact le_rfl

/-- Coordinate expected costs sum to the total expected cost. -/
theorem sum_coordCost {n : ℕ} (E : Fin n → QuantumChannel QIn QOut) {anc : ℕ}
    (t : QuantumTree (Fin n) QIn QOut HOut COut anc) (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    ∑ i : Fin n, t.coordCost E i ρ = t.expectedCost E ρ := by
  induction t with
  | halt => simp [coordCost, expectedCost]
  | measure _ _ op _ _ ih =>
    simp only [coordCost, expectedCost]
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ ih a ((op a).apply ρ)
  | call anc idx _ ih =>
    simp [coordCost, expectedCost, sum_add_distrib, ih]

/-- Continuity of `coordCost` in the oracle parameter tuple `θ : Fin n → Θ`. -/
theorem continuous_coordCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    (E : QuantumOracle Θ QIn QOut) (i : Fin n) {anc : ℕ}
    (t : QuantumTree (Fin n) QIn QOut HOut COut anc)
    (g : (Fin n → Θ) → Matrix (Fin anc) (Fin anc) ℂ) (hg : Continuous g) :
    Continuous fun θ : Fin n → Θ ↦ t.coordCost (fun j ↦ E.chan (θ j)) i (g θ) := by
  induction t with
  | halt => exact continuous_const
  | measure _ _ op _ _ ih =>
    exact continuous_finsetSum _ fun a _ ↦ ih a _ ((op a).continuous_apply.comp hg)
  | call anc idx _ ih =>
    have htr : Continuous fun θ : Fin n → Θ ↦ if idx = i then (g θ).trace.re else 0 := by
      by_cases h : idx = i
      · simp only [h, ↓reduceIte]
        exact Complex.continuous_re.comp <| continuous_finsetSum _ fun k _ ↦
          (continuous_apply k).comp ((continuous_apply k).comp hg)
      · simp only [h, ↓reduceIte]; exact continuous_const
    exact htr.add (ih _ (E.continuous_amplified_joint anc (continuous_apply idx) hg))

/-- Simulate an `n`-oracle tree `t` using a single real oracle placed at coordinate `i`, executing
all oracle calls `j ≠ i` locally via `Esim j` with `0` real queries. -/
@[expose] noncomputable def simCoord {n : ℕ} (Esim : Fin n → QuantumChannel QIn QOut) (i : Fin n) :
    ∀ {anc : ℕ}, QuantumTree (Fin n) QIn QOut HOut COut anc →
      QuantumTree Unit QIn QOut HOut COut anc
  | _, .halt m op hTP cout => .halt m op hTP cout
  | _, .measure m anc' op hTP next =>
      .measure m anc' op hTP fun a ↦ (next a).simCoord Esim i
  | _, .call anc idx next =>
      if idx = i then
        .call anc () (next.simCoord Esim i)
      else
        .measure 1 (anc * Fintype.card QOut)
          (fun _ ↦ ((Esim idx).amplified anc).toQuantumCPMap)
          ((Esim idx).amplified anc).isTracePreservingFamily_singleton
          (fun _ ↦ next.simCoord Esim i)

@[simp] theorem simCoord_halt {n : ℕ} (Esim : Fin n → QuantumChannel QIn QOut) (i : Fin n)
    {anc : ℕ} (m : ℕ) (op : Fin m → QuantumCPMap (Fin anc) HOut)
    (hTP : IsTracePreservingFamily op) (cout : Fin m → COut) :
    (QuantumTree.halt (Idx := Fin n) (QIn := QIn) (QOut := QOut) m op hTP cout).simCoord Esim i =
      .halt m op hTP cout := rfl

@[simp] theorem simCoord_measure {n : ℕ} (Esim : Fin n → QuantumChannel QIn QOut) (i : Fin n)
    {anc : ℕ} (m anc' : ℕ) (op : Fin m → QuantumCPMap (Fin anc) (Fin anc'))
    (hTP : IsTracePreservingFamily op)
    (next : Fin m → QuantumTree (Fin n) QIn QOut HOut COut anc') :
    (QuantumTree.measure m anc' op hTP next).simCoord Esim i =
      .measure m anc' op hTP fun a ↦ (next a).simCoord Esim i := rfl

@[simp] theorem simCoord_call {n : ℕ} (Esim : Fin n → QuantumChannel QIn QOut) (i : Fin n)
    (anc : ℕ) (idx : Fin n)
    (next : QuantumTree (Fin n) QIn QOut HOut COut (anc * Fintype.card QOut)) :
    (QuantumTree.call anc idx next).simCoord Esim i =
      if idx = i then .call anc () (next.simCoord Esim i)
      else .measure 1 (anc * Fintype.card QOut)
        (fun _ ↦ ((Esim idx).amplified anc).toQuantumCPMap)
        ((Esim idx).amplified anc).isTracePreservingFamily_singleton
        (fun _ ↦ next.simCoord Esim i) := rfl

theorem queryDepth_simCoord_le {n : ℕ} (Esim : Fin n → QuantumChannel QIn QOut) (i : Fin n)
    {anc : ℕ} (t : QuantumTree (Fin n) QIn QOut HOut COut anc) :
    (t.simCoord Esim i).queryDepth ≤ t.queryDepth := by
  induction t with
  | halt => exact le_rfl
  | measure _ _ _ _ next ih =>
    simp only [simCoord, queryDepth]
    exact Finset.sup_le fun a _ ↦
      (ih a).trans (le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ a))
  | call _ idx _ ih =>
    simp only [simCoord]
    split_ifs <;>
      simp only [queryDepth, Finset.univ_unique, Fin.default_eq_zero, sup_singleton] <;> omega

theorem expectedCost_simCoord {n : ℕ} (Esim : Fin n → QuantumChannel QIn QOut)
    (Ereal : QuantumChannel QIn QOut) (i : Fin n)
    (E' : Fin n → QuantumChannel QIn QOut)
    (hself : E' i = Ereal) (hother : ∀ j, j ≠ i → E' j = Esim j)
    {anc : ℕ} (t : QuantumTree (Fin n) QIn QOut HOut COut anc)
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (t.simCoord Esim i).expectedCost (fun _ ↦ Ereal) ρ = t.coordCost E' i ρ := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih =>
    exact sum_congr rfl fun a _ ↦ ih a _
  | call anc idx _ ih =>
    simp only [simCoord, coordCost]
    by_cases h : idx = i
    · subst h; simp only [↓reduceIte, expectedCost, ih, hself]
    · simp only [h, ↓reduceIte, expectedCost, Finset.univ_unique, Fin.default_eq_zero,
        sum_singleton, zero_add, hother idx h]
      exact ih (((Esim idx).amplified anc).apply ρ)

theorem errorProb_simCoord {n : ℕ} (Esim : Fin n → QuantumChannel QIn QOut)
    (Ereal : QuantumChannel QIn QOut) (i : Fin n)
    (E' : Fin n → QuantumChannel QIn QOut)
    (hself : E' i = Ereal) (hother : ∀ j, j ≠ i → E' j = Esim j)
    (S : Set (DensityState HOut × COut))
    {anc : ℕ} (t : QuantumTree (Fin n) QIn QOut HOut COut anc)
    (ρ : Matrix (Fin anc) (Fin anc) ℂ) :
    (t.simCoord Esim i).errorProb (fun _ ↦ Ereal) S ρ = t.errorProb E' S ρ := by
  induction t with
  | halt => rfl
  | measure _ _ _ _ _ ih =>
    exact sum_congr rfl fun a _ ↦ ih a _
  | call anc idx _ ih =>
    simp only [simCoord]
    by_cases h : idx = i
    · subst h; simp only [↓reduceIte, errorProb, ih, hself]
    · simp only [h, ↓reduceIte, errorProb, Finset.univ_unique, Fin.default_eq_zero,
        sum_singleton, hother idx h]
      exact ih (((Esim idx).amplified anc).apply ρ)

end Core

/-! ### Exact classical-to-quantum decision-tree embedding -/

/-- Embed any classical `OracleTree X Y COut` as a classical-output `QuantumTree Unit X Y Unit COut`
over `QuantumOracle.ofClassical N`, preserving query depth, expected cost, and error probability. -/
@[expose] noncomputable def ofOracleTree {X Y COut : Type*} [Fintype X] [Fintype Y] :
    OracleTree X Y COut → QuantumTree Unit X Y Unit COut 1
  | .leaf o =>
      haltConst 1 (DensityState.basis ()) o
  | .query x next =>
      let jx : Fin (1 * Fintype.card X) := (QuantumChannel.ancProdEquiv 1 X).symm (0, x)
      let prep := QuantumChannel.constState (Fin 1) (DensityState.basis jx)
      .measure 1 (1 * Fintype.card X)
        (fun _ ↦ prep.toQuantumCPMap) prep.isTracePreservingFamily_singleton fun _ ↦
        .call 1 ()
          (.measure (Fintype.card Y) 1
            (QuantumChannel.basisMeasOp Y)
            (QuantumChannel.isTracePreservingFamily_basisMeasOp Y)
            fun b ↦ ofOracleTree (next ((Fintype.equivFin Y).symm b)))

@[simp] theorem queryDepth_ofOracleTree {X Y COut : Type*} [Fintype X] [Fintype Y]
    (t : OracleTree X Y COut) :
    (ofOracleTree t).queryDepth = t.depth := by
  induction t with
  | leaf => simp [ofOracleTree]
  | query x next ih =>
    simp only [ofOracleTree, queryDepth, Finset.univ_unique, Fin.default_eq_zero, sup_singleton,
      ih, OracleTree.depth_query]
    have hsup : (univ.sup fun b : Fin (Fintype.card Y) ↦
        (next ((Fintype.equivFin Y).symm b)).depth) =
        univ.sup fun y : Y ↦ (next y).depth :=
      le_antisymm
        (Finset.sup_le fun b _ ↦
          le_sup (f := fun y ↦ (next y).depth) (mem_univ ((Fintype.equivFin Y).symm b)))
        (Finset.sup_le fun y _ ↦ by
          simpa using le_sup (f := fun b ↦ (next ((Fintype.equivFin Y).symm b)).depth)
            (mem_univ (Fintype.equivFin Y y)))
    rw [hsup, Nat.add_comm]

private theorem basisMeasOp_amplified_ofClassical {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (p : X → Y → ℝ)
    (hnn : ∀ x y, 0 ≤ p x y) (hsum : ∀ x, ∑ y, p x y = 1) (x : X)
    (b : Fin (Fintype.card Y)) :
    (QuantumChannel.basisMeasOp Y b).apply
        (((QuantumChannel.ofClassical p hnn hsum).amplified 1).apply
          ((DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x))).mat)) =
      (p x ((Fintype.equivFin Y).symm b)) • initAncilla := by
  let y := (Fintype.equivFin Y).symm b
  let jy := (QuantumChannel.ancProdEquiv 1 Y).symm (0, y)
  let M := ((QuantumChannel.ofClassical p hnn hsum).amplified 1).apply
    (DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x))).mat
  have hM : M jy jy = (p x y : ℂ) := by
    dsimp only [M]
    rw [QuantumChannel.apply_amplified_eq]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, jy,
      Equiv.apply_symm_apply, QuantumChannel.apply_ofClassical, Matrix.diagonal_apply_eq,
      Matrix.of_apply]
    rw [sum_eq_single x]
    · simp [DensityState.basis_mat_apply]
    · intro x' _ hx'
      have hne : (QuantumChannel.ancProdEquiv 1 X).symm (0, x') ≠
          (QuantumChannel.ancProdEquiv 1 X).symm (0, x) := fun h ↦
        hx' (congrArg Prod.snd ((QuantumChannel.ancProdEquiv 1 X).symm.injective h))
      simp [DensityState.basis_mat_apply, hne]
    · simp
  change (QuantumChannel.basisMeasOp Y b).apply M = (p x y) • initAncilla
  rw [QuantumChannel.apply_basisMeasOp, hM]
  ext i₁ i₂
  simp [Complex.real_smul, initAncilla_eq_one]

/-- `ofOracleTree` preserves expected query cost identically over `QuantumOracle.ofClassical N`. -/
theorem expectedCost_ofOracleTree {Θ X Y COut : Type*} [TopologicalSpace Θ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (N : ClassicalOracle Θ X Y) (θ : Θ) (t : OracleTree X Y COut) :
    (ofOracleTree t).expectedCost (fun _ ↦ (QuantumOracle.ofClassical N).chan θ) initAncilla =
      t.expectedCost N θ := by
  induction t with
  | leaf => rfl
  | query x next ih =>
    simp only [ofOracleTree, expectedCost, Finset.univ_unique, Fin.default_eq_zero,
      sum_singleton, OracleTree.expectedCost_query]
    have hprep : ((QuantumChannel.constState (Fin 1)
        (DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x)))).toQuantumCPMap).apply
        initAncilla = (DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x))).mat := by
      change (QuantumChannel.constState _ _).apply initAncilla = _
      simp
    rw [hprep, (DensityState.basis _).isDensity.trace_eq_one, Complex.one_re]
    congr 1
    have hterm : ∀ b : Fin (Fintype.card Y),
        (ofOracleTree (next ((Fintype.equivFin Y).symm b))).expectedCost
          (fun _ ↦ (QuantumOracle.ofClassical N).chan θ)
          ((QuantumChannel.basisMeasOp Y b).apply
            ((((QuantumOracle.ofClassical N).chan θ).amplified 1).apply
              (DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x))).mat)) =
        N.prob θ x ((Fintype.equivFin Y).symm b) *
          (next ((Fintype.equivFin Y).symm b)).expectedCost N θ := fun b ↦ by
      rw [QuantumOracle.chan_ofClassical, basisMeasOp_amplified_ofClassical,
        expectedCost_real_smul, ← QuantumOracle.chan_ofClassical, ih]
    simp_rw [hterm]
    exact Equiv.sum_comp (Fintype.equivFin Y).symm fun y ↦ N.prob θ x y * (next y).expectedCost N θ

/-- `ofOracleTree` preserves Born-rule error probability identically over
`QuantumOracle.ofClassical N`. -/
theorem errorProb_ofOracleTree {Θ X Y COut : Type*} [TopologicalSpace Θ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (N : ClassicalOracle Θ X Y) (F : Θ → Set COut) (θ : Θ) (t : OracleTree X Y COut) :
    (ofOracleTree t).errorProb (fun _ ↦ (QuantumOracle.ofClassical N).chan θ)
        (Set.univ ×ˢ F θ) initAncilla =
      t.errorProb N F θ := by
  induction t with
  | leaf o =>
    classical
    rw [OracleTree.errorProb_leaf]
    simp only [ofOracleTree, haltConst]
    rw [errorProb_halt_subsingleton _ _ (DensityState.basis ()) _ _ _ _ posSemidef_initAncilla]
    simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton, Set.mem_prod,
      Set.mem_univ, true_and]
    have htr : (((QuantumChannel.constState (Fin 1)
        (DensityState.basis ())).toQuantumCPMap).apply initAncilla).trace.re = 1 := by
      change ((QuantumChannel.constState (Fin 1) (DensityState.basis ())).apply
        initAncilla).trace.re = 1
      simp [(DensityState.basis ()).isDensity.trace_eq_one]
    rw [htr]
  | query x next ih =>
    simp only [ofOracleTree, errorProb, Finset.univ_unique, Fin.default_eq_zero, sum_singleton]
    have hprep : ((QuantumChannel.constState (Fin 1)
        (DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x)))).toQuantumCPMap).apply
        initAncilla = (DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x))).mat := by
      change (QuantumChannel.constState _ _).apply initAncilla = _
      simp
    rw [hprep]
    have hterm : ∀ b : Fin (Fintype.card Y),
        (ofOracleTree (next ((Fintype.equivFin Y).symm b))).errorProb
          (fun _ ↦ (QuantumOracle.ofClassical N).chan θ) (Set.univ ×ˢ F θ)
          ((QuantumChannel.basisMeasOp Y b).apply
            ((((QuantumOracle.ofClassical N).chan θ).amplified 1).apply
              (DensityState.basis ((QuantumChannel.ancProdEquiv 1 X).symm (0, x))).mat)) =
        N.prob θ x ((Fintype.equivFin Y).symm b) *
          (next ((Fintype.equivFin Y).symm b)).errorProb N F θ := fun b ↦ by
      rw [QuantumOracle.chan_ofClassical, basisMeasOp_amplified_ofClassical,
        errorProb_real_smul _ _ _ (N.prob_nonneg θ x _) posSemidef_initAncilla,
        ← QuantumOracle.chan_ofClassical, ih]
    simp_rw [hterm]
    exact Equiv.sum_comp (Fintype.equivFin Y).symm fun y ↦ N.prob θ x y * (next y).errorProb N F θ

end QuantumTree

end Papers.arxiv_2408_15570
