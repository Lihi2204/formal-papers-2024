module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09585.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multicommodity Flow Congestion and Strong LP Duality (Appendix A)

This module formalizes terminal demands, edge-capacitated concurrent multicommodity flows, minimum
routing congestion, weak duality, and exact strong LP duality via
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` for Appendix A of Yu Chen and
Zihan Tan, *Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`).

## Main definitions

* `Papers.arxiv_2401_09585.Demand`: nonnegative demand `D : T → T → ℝ` on terminals.
* `Papers.arxiv_2401_09585.MulticommodityFlow` and `Papers.arxiv_2401_09585.congestion`:
  edge-flow concurrent multicommodity flow and minimum routing congestion.

## Main results

* `Papers.arxiv_2401_09585.weak_duality_congestion`: weak LP duality for flow congestion.
* `Papers.arxiv_2401_09585.strong_duality_congestion`: exact strong LP duality on any finite
  connected positively capacitated graph.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph Matrix

section MulticommodityFlow

/-- A nonnegative demand `D : T × T → ℝ≥0` on a terminal set `T ⊆ V` (`main.tex` line 856). -/
@[ext]
structure Demand {V : Type*} (T : Finset V) where
  /-- Demand between ordered pairs of terminals. -/
  val : T → T → ℝ
  /-- Demands are nonnegative. -/
  nonneg : ∀ t₁ t₂, 0 ≤ val t₁ t₂

namespace Demand

/-- Zero demand. -/
@[expose, simps]
def zero {V : Type*} (T : Finset V) : Demand T where
  val _ _ := 0
  nonneg _ _ := le_rfl

/-- Pointwise sum of two demands. -/
@[expose, simps]
def add {V : Type*} {T : Finset V} (D₁ D₂ : Demand T) : Demand T where
  val t₁ t₂ := D₁.val t₁ t₂ + D₂.val t₁ t₂
  nonneg t₁ t₂ := add_nonneg (D₁.nonneg t₁ t₂) (D₂.nonneg t₁ t₂)

/-- Nonnegative scalar multiple of a demand. -/
@[expose, simps]
def smul {V : Type*} {T : Finset V} (a : ℝ) (ha : 0 ≤ a) (D : Demand T) : Demand T where
  val t₁ t₂ := a * D.val t₁ t₂
  nonneg t₁ t₂ := mul_nonneg ha (D.nonneg t₁ t₂)

/-- Single-commodity demand of value `d ≥ 0` between `t₁` and `t₂`. -/
@[expose] noncomputable def single {V : Type*} {T : Finset V} (t₁ t₂ : T) (d : ℝ) (hd : 0 ≤ d) :
    Demand T where
  val a b := by
    classical
    exact if a = t₁ ∧ b = t₂ then d else 0
  nonneg a b := by
    classical
    split_ifs <;> linarith

/-- Value of a single-commodity demand on its target pair. -/
theorem single_val_self {V : Type*} {T : Finset V} (t₁ t₂ : T) (d : ℝ) (hd : 0 ≤ d) :
    (single t₁ t₂ d hd).val t₁ t₂ = d := by
  classical
  simp [single]

/-- Value of a single-commodity demand off its target pair. -/
theorem single_val_of_ne {V : Type*} {T : Finset V} {t₁ t₂ a b : T} (d : ℝ) (hd : 0 ≤ d)
    (h : ¬ (a = t₁ ∧ b = t₂)) : (single t₁ t₂ d hd).val a b = 0 := by
  classical
  simp [single, h]

/-- Push forward a demand on `T ⊆ V` along an injective map `φ : V → W` (or `T → W`). -/
noncomputable def pushforward {V W : Type*} [DecidableEq W] {T : Finset V}
    (φ : T → W) (D : Demand T) : Demand (Finset.univ.image φ) where
  val a b := ∑ t₁ : T, ∑ t₂ : T, if φ t₁ = a.1 ∧ φ t₂ = b.1 then D.val t₁ t₂ else 0
  nonneg a b := by
    refine sum_nonneg fun t₁ _ ↦ sum_nonneg fun t₂ _ ↦ ?_
    split_ifs
    · exact D.nonneg t₁ t₂
    · exact le_rfl

/-- Explicit sum formula for `(D.pushforward φ).val`. -/
theorem pushforward_val {V W : Type*} [DecidableEq W] {T : Finset V}
    (φ : T → W) (D : Demand T) (a b : Finset.univ.image φ) :
    (D.pushforward φ).val a b =
      ∑ t₁ : T, ∑ t₂ : T, if φ t₁ = a.1 ∧ φ t₂ = b.1 then D.val t₁ t₂ else 0 := by
  rfl

theorem pushforward_val_of_injective {V W : Type*} [DecidableEq W] {T : Finset V}
    {φ : T → W} (hφ : Function.Injective φ) (D : Demand T) (t₁ t₂ : T) :
    (D.pushforward φ).val ⟨φ t₁, mem_image_of_mem _ (mem_univ t₁)⟩
      ⟨φ t₂, mem_image_of_mem _ (mem_univ t₂)⟩ = D.val t₁ t₂ := by
  rw [pushforward_val]
  rw [Finset.sum_eq_single t₁]
  · rw [Finset.sum_eq_single t₂]
    · simp
    · intro b _ hb
      simp [hφ.eq_iff, hb]
    · intro h; exact absurd (mem_univ t₂) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hφ.eq_iff, ha]
  · intro h; exact absurd (mem_univ t₁) h

end Demand

/-- An edge-flow concurrent multicommodity flow routing demand `D` on an undirected capacitated
graph `(G, c)` with congestion `lam ≥ 0`. -/
structure MulticommodityFlow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) (D : Demand T) (lam : ℝ) where
  /-- Directed flow of commodity `(t₁, t₂)` along arc `(u, v)`. -/
  flow : T × T → V → V → ℝ
  /-- Flows are nonnegative. -/
  flow_nonneg : ∀ p u v, 0 ≤ flow p u v
  /-- Flow is supported on edges of `G`. -/
  flow_zero_of_not_adj : ∀ p u v, ¬ G.Adj u v → flow p u v = 0
  /-- Flow conservation at every vertex `v` for every commodity `(t₁, t₂)`. -/
  conservation : ∀ (p : T × T) (v : V),
    (∑ u : V, flow p v u) - (∑ u : V, flow p u v) =
      (if v = p.1.1 then D.val p.1 p.2 else 0) - (if v = p.2.1 then D.val p.1 p.2 else 0)
  /-- Undirected edge capacity constraint with congestion `lam`. -/
  capacity : ∀ u v : V, G.Adj u v →
    ∑ p : T × T, (flow p u v + flow p v u) ≤ lam * c s(u, v)
  /-- Congestion is nonnegative. -/
  lam_nonneg : 0 ≤ lam

/-- Minimum congestion `cong_G(D)` required to route demand `D` in capacitated graph `(G, c)`. -/
noncomputable def congestion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) (D : Demand T) : ℝ :=
  sInf { lam : ℝ | Nonempty (MulticommodityFlow G c T D lam) }

theorem congestion_bddBelow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) (D : Demand T) :
    BddBelow { lam : ℝ | Nonempty (MulticommodityFlow G c T D lam) } :=
  ⟨0, fun _ ⟨f⟩ ↦ f.lam_nonneg⟩

theorem congestion_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) (D : Demand T) :
    0 ≤ congestion G c T D := by
  by_cases hne : ({ lam : ℝ | Nonempty (MulticommodityFlow G c T D lam) }).Nonempty
  · exact le_csInf hne fun _ ⟨f⟩ ↦ f.lam_nonneg
  · rw [congestion, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem congestion_le_of_flow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {T : Finset V} {D : Demand T} {lam : ℝ}
    (f : MulticommodityFlow G c T D lam) : congestion G c T D ≤ lam :=
  csInf_le (congestion_bddBelow G c T D) ⟨f⟩

/-- If `B` is a lower bound on the congestion of every feasible flow, then `B ≤ congestion`. -/
theorem le_congestion_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {T : Finset V} {D : Demand T} {B : ℝ}
    (hfeas : ∃ lam, Nonempty (MulticommodityFlow G c T D lam))
    (h : ∀ lam, Nonempty (MulticommodityFlow G c T D lam) → B ≤ lam) :
    B ≤ congestion G c T D :=
  le_csInf hfeas h

/-- If no feasible multicommodity flow exists, the infimum congestion defaults to `0`. -/
theorem congestion_eq_zero_of_not_exists {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {T : Finset V} {D : Demand T}
    (h : ¬ ∃ lam, Nonempty (MulticommodityFlow G c T D lam)) :
    congestion G c T D = 0 := by
  have hne : ¬ ({ lam : ℝ | Nonempty (MulticommodityFlow G c T D lam) }).Nonempty :=
    fun ⟨lam, hf⟩ ↦ h ⟨lam, hf⟩
  rw [congestion, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Two multicommodity flow instances with the same set of feasible congestion values have equal
minimum congestion. -/
theorem congestion_eq_of_iff {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {c₁ : Sym2 V₁ → ℝ} {T₁ : Finset V₁} {D₁ : Demand T₁}
    {G₂ : SimpleGraph V₂} {c₂ : Sym2 V₂ → ℝ} {T₂ : Finset V₂} {D₂ : Demand T₂}
    (h : ∀ lam, Nonempty (MulticommodityFlow G₁ c₁ T₁ D₁ lam) ↔
      Nonempty (MulticommodityFlow G₂ c₂ T₂ D₂ lam)) :
    congestion G₁ c₁ T₁ D₁ = congestion G₂ c₂ T₂ D₂ := by
  dsimp only [congestion]
  congr 1
  exact Set.ext h

/-- Unit flow along a walk `q : G.Walk a b` sending `d` units from `a` to `b`. -/
private def walkFlow {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (d : ℝ) (u v : V) : ℝ :=
  match q with
  | .nil => 0
  | .cons (v := w) _ rest => (if u = a ∧ v = w then d else 0) + walkFlow rest d u v

private theorem walkFlow_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) {d : ℝ} (hd : 0 ≤ d) (u v : V) :
    0 ≤ walkFlow q d u v := by
  induction q with
  | nil => exact le_rfl
  | cons _ rest ih =>
    dsimp only [walkFlow]
    refine add_nonneg ?_ ih
    split_ifs <;> linarith

private theorem walkFlow_zero_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (d : ℝ) {u v : V} (hn : ¬ G.Adj u v) :
    walkFlow q d u v = 0 := by
  induction q with
  | nil => rfl
  | cons h rest ih =>
    dsimp only [walkFlow]
    rw [ih, add_zero]
    split_ifs with hEq
    · exact absurd (hEq.1 ▸ hEq.2 ▸ h) hn
    · rfl

private theorem walkFlow_conservation {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (d : ℝ) (x : V) :
    (∑ u : V, walkFlow q d x u) - (∑ u : V, walkFlow q d u x) =
      (if x = a then d else 0) - (if x = b then d else 0) := by
  induction q with
  | nil => simp [walkFlow]
  | @cons a₀ w b₀ _ rest ih =>
    simp only [walkFlow, Finset.sum_add_distrib]
    have h1 : (∑ u : V, if x = a₀ ∧ u = w then d else 0) = if x = a₀ then d else 0 := by
      by_cases hx : x = a₀
      · simp [hx]
      · simp [hx]
    have h2 : (∑ u : V, if u = a₀ ∧ x = w then d else 0) = if x = w then d else 0 := by
      by_cases hx : x = w
      · simp [hx]
      · simp [hx]
    linarith

/-- On a connected graph with strictly positive edge capacities, every demand is routable with
some finite congestion. -/
theorem exists_multicommodityFlow_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {c : Sym2 V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 < c s(u, v)) (T : Finset V) (D : Demand T) :
    ∃ lam : ℝ, Nonempty (MulticommodityFlow G c T D lam) := by
  classical
  let pathOf : T × T → (p : T × T) → G.Walk p.1.1 p.2.1 := fun _ p ↦ (hconn p.1.1 p.2.1).some
  let f : T × T → V → V → ℝ := fun p u v ↦ walkFlow (pathOf p p) (D.val p.1 p.2) u v
  let lam : ℝ := ∑ u : V, ∑ v : V, if h : G.Adj u v then
    (∑ p : T × T, (f p u v + f p v u)) / c s(u, v) else 0
  have hf_nn : ∀ p u v, 0 ≤ f p u v := fun p u v ↦ walkFlow_nonneg _ (D.nonneg p.1 p.2) u v
  have hlam_nn : 0 ≤ lam := by
    refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
    split_ifs with h
    · exact div_nonneg (sum_nonneg fun p _ ↦ add_nonneg (hf_nn p u v) (hf_nn p v u))
        (hc u v h).le
    · exact le_rfl
  refine ⟨lam, ⟨⟨f, hf_nn, fun p u v hn ↦ walkFlow_zero_of_not_adj _ _ hn,
    fun p v ↦ walkFlow_conservation _ _ v, ?_, hlam_nn⟩⟩⟩
  intro u v huv
  have hterm_le : (∑ p : T × T, (f p u v + f p v u)) / c s(u, v) ≤ lam := by
    have hinner : (∑ p : T × T, (f p u v + f p v u)) / c s(u, v) ≤
        ∑ v' : V, if h : G.Adj u v' then
          (∑ p : T × T, (f p u v' + f p v' u)) / c s(u, v') else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun v' : V ↦ if h : G.Adj u v' then
          (∑ p : T × T, (f p u v' + f p v' u)) / c s(u, v') else 0)
        (fun v' _ ↦ by
          split_ifs with h
          · exact div_nonneg (sum_nonneg fun p _ ↦ add_nonneg (hf_nn p u v') (hf_nn p v' u))
              (hc u v' h).le
          · exact le_rfl)
        (mem_univ v)
      simpa [huv] using hsingle
    have houter := Finset.single_le_sum
      (f := fun u' : V ↦ ∑ v' : V, if h : G.Adj u' v' then
        (∑ p : T × T, (f p u' v' + f p v' u')) / c s(u', v') else 0)
      (fun u' _ ↦ sum_nonneg fun v' _ ↦ by
        split_ifs with h
        · exact div_nonneg (sum_nonneg fun p _ ↦ add_nonneg (hf_nn p u' v') (hf_nn p v' u'))
            (hc u' v' h).le
        · exact le_rfl)
      (mem_univ u)
    exact hinner.trans houter
  exact (div_le_iff₀ (hc u v huv)).mp hterm_le

theorem congestion_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V) :
    congestion G c T (Demand.zero T) = 0 := by
  apply le_antisymm
  · refine congestion_le_of_flow ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ ↦ by simp [Demand.zero], fun _ _ _ ↦ by simp, le_rfl⟩
  · exact congestion_nonneg G c T (Demand.zero T)

theorem congestion_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (T : Finset V)
    {a : ℝ} (ha : 0 < a) (D : Demand T) :
    congestion G c T (D.smul a ha.le) = a * congestion G c T D := by
  by_cases hne : ({ lam : ℝ | Nonempty (MulticommodityFlow G c T D lam) }).Nonempty
  · apply le_antisymm
    · rw [← div_le_iff₀' ha]
      refine le_csInf hne fun lam ⟨f⟩ ↦ ?_
      rw [div_le_iff₀' ha]
      refine congestion_le_of_flow
        ⟨fun p u v ↦ a * f.flow p u v,
         fun p u v ↦ mul_nonneg ha.le (f.flow_nonneg p u v),
         fun p u v hn ↦ by rw [f.flow_zero_of_not_adj p u v hn, mul_zero],
         fun p v ↦ by
           simp only [← Finset.mul_sum, ← mul_sub, f.conservation p v, Demand.smul_val]
           split_ifs <;> ring,
         fun u v huv ↦ by
           have hc := f.capacity u v huv
           calc ∑ p : T × T, (a * f.flow p u v + a * f.flow p v u)
               = a * ∑ p : T × T, (f.flow p u v + f.flow p v u) := by
                   rw [Finset.mul_sum]; refine sum_congr rfl fun p _ ↦ by ring
             _ ≤ a * (lam * c s(u, v)) := mul_le_mul_of_nonneg_left hc ha.le
             _ = (a * lam) * c s(u, v) := by ring,
         mul_nonneg ha.le f.lam_nonneg⟩
    · have hne' : ({ lam : ℝ |
          Nonempty (MulticommodityFlow G c T (D.smul a ha.le) lam) }).Nonempty := by
        obtain ⟨lam, ⟨f⟩⟩ := hne
        exact ⟨a * lam, ⟨⟨fun p u v ↦ a * f.flow p u v,
          fun p u v ↦ mul_nonneg ha.le (f.flow_nonneg p u v),
          fun p u v hn ↦ by rw [f.flow_zero_of_not_adj p u v hn, mul_zero],
          fun p v ↦ by
            simp only [← Finset.mul_sum, ← mul_sub, f.conservation p v, Demand.smul_val]
            split_ifs <;> ring,
          fun u v huv ↦ by
            calc ∑ p : T × T, (a * f.flow p u v + a * f.flow p v u)
                = a * ∑ p : T × T, (f.flow p u v + f.flow p v u) := by
                    rw [Finset.mul_sum]; refine sum_congr rfl fun p _ ↦ by ring
              _ ≤ a * (lam * c s(u, v)) := mul_le_mul_of_nonneg_left (f.capacity u v huv) ha.le
              _ = (a * lam) * c s(u, v) := by ring,
          mul_nonneg ha.le f.lam_nonneg⟩⟩⟩
      refine le_csInf hne' fun lam ⟨f⟩ ↦ ?_
      rw [← le_div_iff₀' ha]
      refine congestion_le_of_flow
        ⟨fun p u v ↦ f.flow p u v / a,
         fun p u v ↦ div_nonneg (f.flow_nonneg p u v) ha.le,
         fun p u v hn ↦ by rw [f.flow_zero_of_not_adj p u v hn, zero_div],
         fun p v ↦ by
           have hcons := f.conservation p v
           simp only [← Finset.sum_div, ← sub_div, hcons, Demand.smul_val]
           split_ifs <;> field_simp [ha.ne'] <;> ring,
         fun u v huv ↦ by
           have hc := f.capacity u v huv
           calc ∑ p : T × T, (f.flow p u v / a + f.flow p v u / a)
               = (∑ p : T × T, (f.flow p u v + f.flow p v u)) / a := by
                   rw [Finset.sum_div]; refine sum_congr rfl fun p _ ↦ by ring
             _ ≤ (lam * c s(u, v)) / a := div_le_div_of_nonneg_right hc ha.le
             _ = (lam / a) * c s(u, v) := by ring,
         div_nonneg f.lam_nonneg ha.le⟩
  · have hne' : ¬ ({ lam : ℝ |
        Nonempty (MulticommodityFlow G c T (D.smul a ha.le) lam) }).Nonempty := by
      rintro ⟨lam, ⟨f⟩⟩
      refine hne ⟨lam / a, ⟨⟨fun p u v ↦ f.flow p u v / a,
        fun p u v ↦ div_nonneg (f.flow_nonneg p u v) ha.le,
        fun p u v hn ↦ by rw [f.flow_zero_of_not_adj p u v hn, zero_div],
        fun p v ↦ by
          have hcons := f.conservation p v
          simp only [← Finset.sum_div, ← sub_div, hcons, Demand.smul_val]
          split_ifs <;> field_simp [ha.ne'] <;> ring,
        fun u v huv ↦ by
          calc ∑ p : T × T, (f.flow p u v / a + f.flow p v u / a)
              = (∑ p : T × T, (f.flow p u v + f.flow p v u)) / a := by
                  rw [Finset.sum_div]; refine sum_congr rfl fun p _ ↦ by ring
            _ ≤ (lam * c s(u, v)) / a := div_le_div_of_nonneg_right (f.capacity u v huv) ha.le
            _ = (lam / a) * c s(u, v) := by ring,
        div_nonneg f.lam_nonneg ha.le⟩⟩⟩
    rw [congestion, congestion, Set.not_nonempty_iff_eq_empty.mp hne,
      Set.not_nonempty_iff_eq_empty.mp hne', Real.sInf_empty, mul_zero]

theorem congestion_add_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {T : Finset V} {D₁ D₂ : Demand T}
    (h₁ : ∃ lam, Nonempty (MulticommodityFlow G c T D₁ lam))
    (h₂ : ∃ lam, Nonempty (MulticommodityFlow G c T D₂ lam)) :
    congestion G c T (D₁.add D₂) ≤ congestion G c T D₁ + congestion G c T D₂ := by
  have hle : ∀ lam₁, Nonempty (MulticommodityFlow G c T D₁ lam₁) →
      ∀ lam₂, Nonempty (MulticommodityFlow G c T D₂ lam₂) →
        congestion G c T (D₁.add D₂) ≤ lam₁ + lam₂ := by
    intro lam₁ ⟨f₁⟩ lam₂ ⟨f₂⟩
    refine congestion_le_of_flow
      ⟨fun p u v ↦ f₁.flow p u v + f₂.flow p u v,
       fun p u v ↦ add_nonneg (f₁.flow_nonneg p u v) (f₂.flow_nonneg p u v),
       fun p u v hn ↦ by
         rw [f₁.flow_zero_of_not_adj p u v hn, f₂.flow_zero_of_not_adj p u v hn, add_zero],
       fun p v ↦ by
         simp only [Finset.sum_add_distrib, Demand.add_val]
         have h1 := f₁.conservation p v
         have h2 := f₂.conservation p v
         split_ifs at h1 h2 ⊢ <;> linarith,
       fun u v huv ↦ by
         have hc1 := f₁.capacity u v huv
         have hc2 := f₂.capacity u v huv
         have hsum : ∑ p : T × T, (f₁.flow p u v + f₂.flow p u v +
             (f₁.flow p v u + f₂.flow p v u)) =
             (∑ p : T × T, (f₁.flow p u v + f₁.flow p v u)) +
             (∑ p : T × T, (f₂.flow p u v + f₂.flow p v u)) := by
           rw [← Finset.sum_add_distrib]
           refine sum_congr rfl fun p _ ↦ by ring
         rw [hsum]
         linarith,
       add_nonneg f₁.lam_nonneg f₂.lam_nonneg⟩
  have hstep1 : ∀ lam₁, Nonempty (MulticommodityFlow G c T D₁ lam₁) →
      congestion G c T (D₁.add D₂) - lam₁ ≤ congestion G c T D₂ := fun lam₁ hf₁ ↦
    le_csInf h₂ fun lam₂ hf₂ ↦ by linarith [hle lam₁ hf₁ lam₂ hf₂]
  have hstep2 : congestion G c T (D₁.add D₂) - congestion G c T D₂ ≤ congestion G c T D₁ :=
    le_csInf h₁ fun lam₁ hf₁ ↦ by linarith [hstep1 lam₁ hf₁]
  linarith

theorem congestion_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {T : Finset V} {D₁ D₂ : Demand T}
    (h₂ : ∃ lam, Nonempty (MulticommodityFlow G c T D₂ lam))
    (hle : ∀ t₁ t₂, D₁.val t₁ t₂ ≤ D₂.val t₁ t₂) :
    congestion G c T D₁ ≤ congestion G c T D₂ := by
  classical
  refine le_csInf h₂ fun lam ⟨f⟩ ↦ ?_
  let α : T × T → ℝ := fun p ↦ if D₂.val p.1 p.2 = 0 then 0 else D₁.val p.1 p.2 / D₂.val p.1 p.2
  have hα_nn : ∀ p, 0 ≤ α p := fun p ↦ by
    dsimp only [α]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (D₁.nonneg p.1 p.2) (D₂.nonneg p.1 p.2)
  have hα_le1 : ∀ p, α p ≤ 1 := fun p ↦ by
    dsimp only [α]
    split_ifs with h0
    · exact zero_le_one
    · have hpos : 0 < D₂.val p.1 p.2 := lt_of_le_of_ne (D₂.nonneg p.1 p.2) (Ne.symm h0)
      exact (div_le_one hpos).mpr (hle p.1 p.2)
  have hα_mul : ∀ p, α p * D₂.val p.1 p.2 = D₁.val p.1 p.2 := fun p ↦ by
    dsimp only [α]
    split_ifs with h0
    · have h1 := hle p.1 p.2
      have h0' := D₁.nonneg p.1 p.2
      linarith
    · exact div_mul_cancel₀ _ h0
  refine congestion_le_of_flow
    ⟨fun p u v ↦ α p * f.flow p u v,
     fun p u v ↦ mul_nonneg (hα_nn p) (f.flow_nonneg p u v),
     fun p u v hn ↦ by rw [f.flow_zero_of_not_adj p u v hn, mul_zero],
     fun p v ↦ by
       simp only [← Finset.mul_sum, ← mul_sub, f.conservation p v]
       have hm := hα_mul p
       split_ifs <;> linarith,
     fun u v huv ↦ by
       calc ∑ p : T × T, (α p * f.flow p u v + α p * f.flow p v u)
           = ∑ p : T × T, α p * (f.flow p u v + f.flow p v u) :=
               sum_congr rfl fun p _ ↦ by ring
         _ ≤ ∑ p : T × T, (1 : ℝ) * (f.flow p u v + f.flow p v u) :=
               sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hα_le1 p)
                 (add_nonneg (f.flow_nonneg p u v) (f.flow_nonneg p v u))
         _ = ∑ p : T × T, (f.flow p u v + f.flow p v u) := by simp
         _ ≤ lam * c s(u, v) := f.capacity u v huv,
     f.lam_nonneg⟩

/-- **Weak LP Duality** for multicommodity flow congestion: for any nonnegative edge lengths `ℓ`
and any flow routing `D` with congestion `lam`,
`∑_{t₁, t₂} D(t₁, t₂) · dist_ℓ(t₁, t₂) ≤ lam · ∑_{e ∈ E(G)} c(e) · ℓ(e)`. -/
theorem weak_duality_congestion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected)
    {c : Sym2 V → ℝ} {T : Finset V} {D : Demand T}
    {lam : ℝ} (f : MulticommodityFlow G c T D lam)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ u v, G.Adj u v → 0 ≤ ℓ s(u, v)) :
    ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1 ≤
      lam * ∑ e ∈ G.edgeFinset, c e * ℓ e := by
  classical
  have hcomm_bound : ∀ p : T × T,
      D.val p.1 p.2 * vertexDist G ℓ p.1.1 p.2.1 ≤
        ∑ u : V, ∑ v : V, f.flow p u v * ℓ s(u, v) := by
    intro p
    let π : V → ℝ := fun v ↦ vertexDist G ℓ v p.2.1
    have hcons_sum :
        ∑ v : V, π v * ((∑ u : V, f.flow p v u) - (∑ u : V, f.flow p u v)) =
          D.val p.1 p.2 * vertexDist G ℓ p.1.1 p.2.1 := by
      have h1 : ∀ v : V, π v * ((∑ u : V, f.flow p v u) - (∑ u : V, f.flow p u v)) =
          (if v = p.1.1 then D.val p.1 p.2 * π v else 0) -
          (if v = p.2.1 then D.val p.1 p.2 * π v else 0) := by
        intro v
        rw [f.conservation p v]
        split_ifs <;> ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      have hself : π p.2.1 = 0 := vertexDist_self hℓ p.2.1
      rw [hself, mul_zero, sub_zero]
    have hreidx :
        ∑ v : V, π v * ((∑ u : V, f.flow p v u) - (∑ u : V, f.flow p u v)) =
          ∑ u : V, ∑ v : V, f.flow p u v * (π u - π v) := by
      have hsub : ∀ v : V, π v * ((∑ u : V, f.flow p v u) - (∑ u : V, f.flow p u v)) =
          (∑ u : V, f.flow p v u * π v) - (∑ u : V, f.flow p u v * π v) := by
        intro v; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine sum_congr rfl fun u _ ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      have hswap : (∑ v : V, ∑ u : V, f.flow p u v * π v) =
          ∑ u : V, ∑ v : V, f.flow p u v * π v := Finset.sum_comm
      rw [hswap, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun v _ ↦ by ring
    rw [← hcons_sum, hreidx]
    refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · have htri : π u ≤ vertexDist G ℓ u v + π v :=
        vertexDist_triangle hℓ hadj.reachable (hconn v p.2.1)
      have hadj_le : vertexDist G ℓ u v ≤ ℓ s(u, v) := vertexDist_adj_le hℓ hadj
      exact mul_le_mul_of_nonneg_left (by linarith) (f.flow_nonneg p u v)
    · rw [f.flow_zero_of_not_adj p u v hadj, zero_mul, zero_mul]
  have hsum_comm :
      ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1 ≤
        ∑ u : V, ∑ v : V, (∑ p : T × T, f.flow p u v) * ℓ s(u, v) := by
    calc ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1
        = ∑ p : T × T, D.val p.1 p.2 * vertexDist G ℓ p.1.1 p.2.1 :=
            (Fintype.sum_prod_type
              (fun p : T × T ↦ D.val p.1 p.2 * vertexDist G ℓ p.1.1 p.2.1)).symm
      _ ≤ ∑ p : T × T, ∑ u : V, ∑ v : V, f.flow p u v * ℓ s(u, v) :=
            sum_le_sum fun p _ ↦ hcomm_bound p
      _ = ∑ u : V, ∑ v : V, ∑ p : T × T, f.flow p u v * ℓ s(u, v) := by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, (∑ p : T × T, f.flow p u v) * ℓ s(u, v) := by
            refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
  have hfilt :
      ∑ u : V, ∑ v : V, (∑ p : T × T, f.flow p u v) * ℓ s(u, v) =
        ∑ d : G.Dart, (∑ p : T × T, f.flow p d.fst d.snd) * ℓ d.edge := by
    have h1 : (∑ u : V, ∑ v : V, (∑ p : T × T, f.flow p u v) * ℓ s(u, v)) =
        ∑ q ∈ (Finset.univ : Finset (V × V)).filter (fun q ↦ G.Adj q.1 q.2),
          (∑ p : T × T, f.flow p q.1 q.2) * ℓ s(q.1, q.2) := by
      rw [← Fintype.sum_prod_type (fun q : V × V ↦ (∑ p : T × T, f.flow p q.1 q.2) * ℓ s(q.1, q.2))]
      symm
      refine Finset.sum_subset (filter_subset _ _) fun q _ hq ↦ ?_
      have hna : ¬ G.Adj q.1 q.2 := by simpa using hq
      have hzero : ∑ p : T × T, f.flow p q.1 q.2 = 0 :=
        sum_eq_zero fun p _ ↦ f.flow_zero_of_not_adj p q.1 q.2 hna
      rw [hzero, zero_mul]
    rw [h1]
    symm
    refine Finset.sum_bij (fun d _ ↦ d.toProd)
      (fun d _ ↦ mem_filter.mpr ⟨mem_univ _, d.adj⟩)
      (fun d₁ _ d₂ _ h ↦ SimpleGraph.Dart.ext _ _ h)
      (fun q hq ↦ ⟨⟨q, (mem_filter.mp hq).2⟩, mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  refine hsum_comm.trans ?_
  rw [hfilt]
  have hfiber :
      ∑ d : G.Dart, (∑ p : T × T, f.flow p d.fst d.snd) * ℓ d.edge =
        ∑ e ∈ G.edgeFinset,
          ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
            (∑ p : T × T, f.flow p d.fst d.snd) * ℓ d.edge := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge)
      (fun d _ ↦ SimpleGraph.mem_edgeFinset.mpr d.edge_mem)]
  rw [hfiber, Finset.mul_sum]
  refine sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    let d₀ : G.Dart := ⟨(u, v), huv⟩
    have hne : d₀ ≠ d₀.symm := fun h ↦ G.loopless.irrefl u (by
      have h1 : d₀.fst = d₀.symm.fst := congrArg (fun d : G.Dart ↦ d.fst) h
      dsimp only [d₀] at h1
      exact h1 ▸ huv)
    have hfib : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} := by
      convert SimpleGraph.Dart.edge_fiber d₀
      rfl
    rw [hfib, Finset.sum_pair hne]
    have hed1 : d₀.edge = s(u, v) := rfl
    have hed2 : d₀.symm.edge = s(u, v) := SimpleGraph.Dart.edge_symm d₀
    rw [hed1, hed2]
    have hcap := f.capacity u v huv
    have hsum_eq : (∑ p : T × T, f.flow p d₀.fst d₀.snd) * ℓ s(u, v) +
        (∑ p : T × T, f.flow p d₀.symm.fst d₀.symm.snd) * ℓ s(u, v) =
        (∑ p : T × T, (f.flow p u v + f.flow p v u)) * ℓ s(u, v) := by
      have hf1 : d₀.fst = u := rfl
      have hf2 : d₀.snd = v := rfl
      have hs1 : d₀.symm.fst = v := rfl
      have hs2 : d₀.symm.snd = u := rfl
      rw [hf1, hf2, hs1, hs2, ← add_mul, ← Finset.sum_add_distrib]
    rw [hsum_eq]
    calc (∑ p : T × T, (f.flow p u v + f.flow p v u)) * ℓ s(u, v)
        ≤ (lam * c s(u, v)) * ℓ s(u, v) :=
          mul_le_mul_of_nonneg_right hcap (hℓ u v huv)
      _ = lam * (c s(u, v) * ℓ s(u, v)) := by ring

private theorem potential_diff_le_walkLength {V : Type*} {G : SimpleGraph V}
    {π : V → ℝ} {ℓ : Sym2 V → ℝ}
    (hπ : ∀ u v, G.Adj u v → π u - π v ≤ ℓ s(u, v)) {a b : V} (w : G.Walk a b) :
    π a - π b ≤ walkLength ℓ w := by
  induction w with
  | nil => simp [walkLength_nil]
  | @cons u v x hadj rest ih =>
    rw [walkLength_cons]
    linarith [hπ u v hadj]

/-- **Strong LP Duality** for multicommodity flow congestion: on a finite connected graph with
strictly positive edge capacities, there exists a nonnegative edge length `ℓ` with
`∑_{e ∈ E(G)} c(e) · ℓ(e) ≤ 1` and `cong_G(D) ≤ ∑_{t₁, t₂} D(t₁, t₂) · dist_ℓ(t₁, t₂)`. -/
theorem strong_duality_congestion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected) {c : Sym2 V → ℝ}
    (hc : ∀ u v, G.Adj u v → 0 < c s(u, v)) (T : Finset V) (D : Demand T) :
    ∃ ℓ : Sym2 V → ℝ, (∀ e, 0 ≤ ℓ e) ∧
      (∑ e ∈ G.edgeFinset, c e * ℓ e) ≤ 1 ∧
      congestion G c T D ≤ ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1 := by
  classical
  let E := { e : Sym2 V // e ∈ G.edgeFinset }
  let κ := ((T × T) × V) ⊕ E
  let ι := ((T × T) × G.Dart) ⊕ E ⊕ Unit
  let A : Matrix ι κ ℝ := fun i j ↦ match i, j with
    | Sum.inl (p, d), Sum.inl (p', v) =>
        if p = p' then (if d.fst = v then 1 else 0) - (if d.snd = v then 1 else 0) else 0
    | Sum.inl (_, d), Sum.inr e => if d.edge = e.1 then -1 else 0
    | Sum.inr (Sum.inl _), Sum.inl _ => 0
    | Sum.inr (Sum.inl e₁), Sum.inr e₂ => if e₁ = e₂ then -1 else 0
    | Sum.inr (Sum.inr ()), Sum.inl _ => 0
    | Sum.inr (Sum.inr ()), Sum.inr e => c e.1
  let b : ι → ℝ := fun i ↦ match i with
    | Sum.inr (Sum.inr ()) => 1
    | _ => 0
  let cVec : κ → ℝ := fun j ↦ match j with
    | Sum.inl (p, v) =>
        (if v = p.1.1 then D.val p.1 p.2 else 0) - (if v = p.2.1 then D.val p.1 p.2 else 0)
    | Sum.inr _ => 0
  have hP : ∃ x : κ → ℝ, A *ᵥ x ≤ b := by
    refine ⟨0, fun i ↦ ?_⟩
    rw [Matrix.mulVec_zero]
    cases i with
    | inl _ => exact le_rfl
    | inr r => cases r with | inl _ => exact le_rfl | inr _ => exact zero_le_one
  have hD : ∃ y : ι → ℝ, 0 ≤ y ∧ y ᵥ* A = cVec := by
    obtain ⟨lam, ⟨f⟩⟩ := exists_multicommodityFlow_of_connected hconn hc T D
    let y : ι → ℝ := fun i ↦ match i with
      | Sum.inl (p, d) => f.flow p d.fst d.snd
      | Sum.inr (Sum.inl e) =>
          lam * c e.1 - ∑ p : T × T, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e.1),
            f.flow p d.fst d.snd
      | Sum.inr (Sum.inr ()) => lam
    have hy_nn : 0 ≤ y := by
      intro i
      change (0 : ℝ) ≤ y i
      cases i with
      | inl pd => exact f.flow_nonneg pd.1 pd.2.fst pd.2.snd
      | inr r =>
        cases r with
        | inr _ => exact f.lam_nonneg
        | inl e =>
          dsimp only [y]
          rcases e with ⟨eVal, heMem⟩
          induction eVal using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heMem
            let d₀ : G.Dart := ⟨(u, v), huv⟩
            have hne : d₀ ≠ d₀.symm := fun h ↦ G.loopless.irrefl u (by
              have h1 : d₀.fst = d₀.symm.fst := congrArg (fun d : G.Dart ↦ d.fst) h
              dsimp only [d₀] at h1
              exact h1 ▸ huv)
            have hfib : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} := by
              convert SimpleGraph.Dart.edge_fiber d₀
              rfl
            have hcap := f.capacity u v huv
            have hsum_eq : (∑ p : T × T,
                ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)),
                  f.flow p d.fst d.snd) =
                ∑ p : T × T, (f.flow p u v + f.flow p v u) := by
              refine sum_congr rfl fun p _ ↦ ?_
              rw [hfib, Finset.sum_pair hne]; rfl
            change (0 : ℝ) ≤ lam * c s(u, v) -
              ∑ p : T × T, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)),
                f.flow p d.fst d.snd
            rw [hsum_eq]; linarith
    have hyA : y ᵥ* A = cVec := by
      ext j
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      cases j with
      | inl pv =>
        rcases pv with ⟨p, v⟩
        simp only [A, cVec, mul_zero, sum_const_zero, add_zero]
        rw [Fintype.sum_prod_type]
        have hpick : ∀ p' : T × T,
            (∑ d : G.Dart, y (Sum.inl (p', d)) *
              if p' = p then (if d.fst = v then (1 : ℝ) else 0) -
                (if d.snd = v then 1 else 0) else 0) =
            if p' = p then
              (∑ d : G.Dart, if d.fst = v then f.flow p d.fst d.snd else 0) -
              (∑ d : G.Dart, if d.snd = v then f.flow p d.fst d.snd else 0)
            else 0 := by
          intro p'
          split_ifs with hEq
          · subst hEq
            rw [← Finset.sum_sub_distrib]
            refine sum_congr rfl fun d _ ↦ ?_
            dsimp only [y]
            split_ifs <;> ring
          · exact sum_eq_zero fun d _ ↦ by simp
        simp only [hpick, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        have hout : (∑ d : G.Dart, if d.fst = v then f.flow p d.fst d.snd else 0) =
            ∑ u : V, f.flow p v u := by
          rw [← Finset.sum_filter]
          have hsub : (∑ u : V, f.flow p v u) =
              ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u), f.flow p v u := by
            symm
            refine Finset.sum_subset (filter_subset _ _) fun u _ hu ↦
              f.flow_zero_of_not_adj p v u (by simpa using hu)
          rw [hsub]
          refine Finset.sum_bij (fun d _ ↦ d.snd)
            (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2 ▸ d.adj⟩)
            (fun d₁ hd₁ d₂ hd₂ h ↦ SimpleGraph.Dart.ext _ _
              (Prod.ext ((mem_filter.mp hd₁).2.trans (mem_filter.mp hd₂).2.symm) h))
            (fun u hu ↦ ⟨⟨(v, u), (mem_filter.mp hu).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
            (fun d hd ↦ by rw [(mem_filter.mp hd).2])
        have hin : (∑ d : G.Dart, if d.snd = v then f.flow p d.fst d.snd else 0) =
            ∑ u : V, f.flow p u v := by
          rw [← Finset.sum_filter]
          have hsub : (∑ u : V, f.flow p u v) =
              ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj u v), f.flow p u v := by
            symm
            refine Finset.sum_subset (filter_subset _ _) fun u _ hu ↦
              f.flow_zero_of_not_adj p u v (by simpa using hu)
          rw [hsub]
          refine Finset.sum_bij (fun d _ ↦ d.fst)
            (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2 ▸ d.adj⟩)
            (fun d₁ hd₁ d₂ hd₂ h ↦ SimpleGraph.Dart.ext _ _
              (Prod.ext h ((mem_filter.mp hd₁).2.trans (mem_filter.mp hd₂).2.symm)))
            (fun u hu ↦ ⟨⟨(u, v), (mem_filter.mp hu).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
            (fun d hd ↦ by rw [(mem_filter.mp hd).2])
        rw [hout, hin, f.conservation p v]
      | inr e =>
        simp only [A, cVec, Fintype.sum_unique]
        have h1 : (∑ x : (T × T) × G.Dart, y (Sum.inl x) * if x.2.edge = e.1 then -1 else 0) =
            -(∑ p : T × T, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e.1),
              f.flow p d.fst d.snd) := by
          rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_neg_distrib, Finset.sum_filter]
          refine sum_congr rfl fun d _ ↦ ?_
          dsimp only [y]; split_ifs <;> ring
        have h2 : (∑ e' : E, y (Sum.inr (Sum.inl e')) * if e' = e then -1 else 0) =
            -y (Sum.inr (Sum.inl e)) := by
          have : ∀ e' : E, y (Sum.inr (Sum.inl e')) * (if e' = e then (-1 : ℝ) else 0) =
              if e' = e then -y (Sum.inr (Sum.inl e')) else 0 := fun e' ↦ by split_ifs <;> ring
          simp only [this, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        rw [h1, h2]
        dsimp only [y]
        ring
    exact ⟨y, hy_nn, hyA⟩
  obtain ⟨v, ⟨⟨x, hxA, hxc⟩, _⟩, ⟨⟨yOpt, ⟨hyOpt_nn, hyOptA⟩, hyOptb⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct A b cVec hP hD
  -- From `yOpt`, build a valid `MulticommodityFlow` with congestion `v = yOpt ⬝ᵥ b`:
  have hcong_le_v : congestion G c T D ≤ v := by
    let lam := yOpt (Sum.inr (Sum.inr ()))
    have hv_eq : v = lam := by
      rw [← hyOptb]
      dsimp only [dotProduct]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [b, lam]
    rw [hv_eq]
    let fl : T × T → V → V → ℝ := fun p u v' ↦
      if h : G.Adj u v' then yOpt (Sum.inl (p, ⟨(u, v'), h⟩)) else 0
    refine congestion_le_of_flow
      ⟨fl,
       fun p u v' ↦ by
         dsimp only [fl]; split_ifs with h
         · exact hyOpt_nn _
         · exact le_rfl,
       fun p u v' hn ↦ by dsimp only [fl]; simp [hn],
       fun p u ↦ ?_,
       fun u v' huv ↦ ?_,
       hyOpt_nn (Sum.inr (Sum.inr ()))⟩
    · have hcol := congrFun hyOptA (Sum.inl (p, u))
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type] at hcol
      simp only [A, cVec, mul_zero, sum_const_zero, add_zero] at hcol
      rw [Fintype.sum_prod_type] at hcol
      have hpick : ∀ p' : T × T,
          (∑ d : G.Dart, yOpt (Sum.inl (p', d)) *
            if p' = p then (if d.fst = u then (1 : ℝ) else 0) -
              (if d.snd = u then 1 else 0) else 0) =
          if p' = p then
            (∑ d : G.Dart, if d.fst = u then yOpt (Sum.inl (p, d)) else 0) -
            (∑ d : G.Dart, if d.snd = u then yOpt (Sum.inl (p, d)) else 0)
          else 0 := by
        intro p'
        split_ifs with hEq
        · subst hEq
          rw [← Finset.sum_sub_distrib]
          refine sum_congr rfl fun d _ ↦ by split_ifs <;> ring
        · exact sum_eq_zero fun d _ ↦ by simp
      simp only [hpick, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hcol
      have hout : (∑ d : G.Dart, if d.fst = u then yOpt (Sum.inl (p, d)) else 0) =
          ∑ w : V, fl p u w := by
        rw [← Finset.sum_filter]
        have hsub : (∑ w : V, fl p u w) =
            ∑ w ∈ Finset.univ.filter (fun w : V ↦ G.Adj u w), fl p u w := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun w _ hw ↦ by
            dsimp only [fl]; simp [show ¬ G.Adj u w by simpa using hw]
        rw [hsub]
        refine Finset.sum_bij (fun d _ ↦ d.snd)
          (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2 ▸ d.adj⟩)
          (fun d₁ hd₁ d₂ hd₂ h ↦ SimpleGraph.Dart.ext _ _
            (Prod.ext ((mem_filter.mp hd₁).2.trans (mem_filter.mp hd₂).2.symm) h))
          (fun w hw ↦ ⟨⟨(u, w), (mem_filter.mp hw).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          (fun d hd ↦ by
            have hfst : d.fst = u := (mem_filter.mp hd).2
            have hadj : G.Adj u d.snd := hfst ▸ d.adj
            dsimp only [fl]
            rw [dite_eq_left hadj]
            exact congrArg (fun d' ↦ yOpt (Sum.inl (p, d')))
              (SimpleGraph.Dart.ext _ _ (Prod.ext hfst rfl)))
      have hin : (∑ d : G.Dart, if d.snd = u then yOpt (Sum.inl (p, d)) else 0) =
          ∑ w : V, fl p w u := by
        rw [← Finset.sum_filter]
        have hsub : (∑ w : V, fl p w u) =
            ∑ w ∈ Finset.univ.filter (fun w : V ↦ G.Adj w u), fl p w u := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun w _ hw ↦ by
            dsimp only [fl]; simp [show ¬ G.Adj w u by simpa using hw]
        rw [hsub]
        refine Finset.sum_bij (fun d _ ↦ d.fst)
          (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2 ▸ d.adj⟩)
          (fun d₁ hd₁ d₂ hd₂ h ↦ SimpleGraph.Dart.ext _ _
            (Prod.ext h ((mem_filter.mp hd₁).2.trans (mem_filter.mp hd₂).2.symm)))
          (fun w hw ↦ ⟨⟨(w, u), (mem_filter.mp hw).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          (fun d hd ↦ by
            have hsnd : d.snd = u := (mem_filter.mp hd).2
            have hadj : G.Adj d.fst u := hsnd ▸ d.adj
            dsimp only [fl]
            rw [dite_eq_left hadj]
            exact congrArg (fun d' ↦ yOpt (Sum.inl (p, d')))
              (SimpleGraph.Dart.ext _ _ (Prod.ext rfl hsnd)))
      rw [← hout, ← hin]
      exact hcol
    · let e : E := ⟨s(u, v'), SimpleGraph.mem_edgeFinset.mpr huv⟩
      have hcol := congrFun hyOptA (Sum.inr e)
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type] at hcol
      simp only [A, cVec, Fintype.sum_unique] at hcol
      let d₀ : G.Dart := ⟨(u, v'), huv⟩
      have hne : d₀ ≠ d₀.symm := fun h ↦ G.loopless.irrefl u (by
        have h1 : d₀.fst = d₀.symm.fst := congrArg (fun d : G.Dart ↦ d.fst) h
        dsimp only [d₀] at h1
        exact h1 ▸ huv)
      have hfib : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v')) = {d₀, d₀.symm} := by
        convert SimpleGraph.Dart.edge_fiber d₀
        rfl
      have h1 : (∑ z : (T × T) × G.Dart, yOpt (Sum.inl z) * if z.2.edge = e.1 then -1 else 0) =
          -(∑ p : T × T, (fl p u v' + fl p v' u)) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine sum_congr rfl fun p _ ↦ ?_
        have hinner : (∑ d : G.Dart, yOpt (Sum.inl (p, d)) * if d.edge = e.1 then -1 else 0) =
            -(∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v')),
              yOpt (Sum.inl (p, d))) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_filter]
          refine sum_congr rfl fun d _ ↦ by dsimp only [e]; split_ifs <;> ring
        rw [hinner, hfib, Finset.sum_pair hne]
        dsimp only [fl, d₀]
        rw [dite_eq_left huv, dite_eq_left huv.symm]
        rfl
      have h2 : (∑ e' : E, yOpt (Sum.inr (Sum.inl e')) * if e' = e then -1 else 0) =
          -yOpt (Sum.inr (Sum.inl e)) := by
        have : ∀ e' : E, yOpt (Sum.inr (Sum.inl e')) * (if e' = e then (-1 : ℝ) else 0) =
            if e' = e then -yOpt (Sum.inr (Sum.inl e')) else 0 := fun e' ↦ by split_ifs <;> ring
        simp only [this, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      rw [h1, h2] at hcol
      have hslack : 0 ≤ yOpt (Sum.inr (Sum.inl e)) := hyOpt_nn _
      dsimp only [lam, e] at hcol ⊢
      linarith
  -- From `x`, build nonnegative edge lengths `ℓ`:
  let ℓ : Sym2 V → ℝ := fun e ↦ if h : e ∈ G.edgeFinset then x (Sum.inr ⟨e, h⟩) else 0
  have hℓ_nn : ∀ e, 0 ≤ ℓ e := by
    intro e
    dsimp only [ℓ]
    split_ifs with he
    · have hrow := hxA (Sum.inr (Sum.inl ⟨e, he⟩))
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hrow
      simp only [A, b, zero_mul, sum_const_zero, zero_add] at hrow
      have hpick : (∑ e' : E, (if (⟨e, he⟩ : E) = e' then (-1 : ℝ) else 0) * x (Sum.inr e')) =
          -x (Sum.inr ⟨e, he⟩) := by
        have : ∀ e' : E, (if (⟨e, he⟩ : E) = e' then (-1 : ℝ) else 0) * x (Sum.inr e') =
            if e' = ⟨e, he⟩ then -x (Sum.inr e') else 0 := fun e' ↦ by
          by_cases h : (⟨e, he⟩ : E) = e'
          · subst h; simp
          · simp [h, Ne.symm h]
        simp only [this, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      rw [hpick] at hrow
      linarith
    · exact le_rfl
  have hcap_le1 : (∑ e ∈ G.edgeFinset, c e * ℓ e) ≤ 1 := by
    have hrow := hxA (Sum.inr (Sum.inr ()))
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hrow
    simp only [A, b, zero_mul, sum_const_zero, zero_add] at hrow
    have heq : (∑ e ∈ G.edgeFinset, c e * ℓ e) = ∑ e : E, c e.1 * x (Sum.inr e) := by
      rw [← Finset.sum_coe_sort G.edgeFinset]
      refine sum_congr rfl fun e _ ↦ by dsimp only [ℓ]; rw [dite_eq_left e.2]
    rw [heq]
    exact hrow
  have hdist_ge_v : v ≤ ∑ t₁ : T, ∑ t₂ : T, D.val t₁ t₂ * vertexDist G ℓ t₁.1 t₂.1 := by
    rw [← hxc]
    dsimp only [dotProduct]
    rw [Fintype.sum_sum_type]
    simp only [cVec, zero_mul, sum_const_zero, add_zero, Fintype.sum_prod_type]
    refine sum_le_sum fun t₁ _ ↦ sum_le_sum fun t₂ _ ↦ ?_
    have hinner :
        ∑ u : V, ((if u = t₁.1 then D.val t₁ t₂ else 0) -
            (if u = t₂.1 then D.val t₁ t₂ else 0)) * x (Sum.inl ((t₁, t₂), u)) =
          D.val t₁ t₂ * (x (Sum.inl ((t₁, t₂), t₁.1)) - x (Sum.inl ((t₁, t₂), t₂.1))) := by
      have h1 : ∀ u : V,
          ((if u = t₁.1 then D.val t₁ t₂ else 0) -
            (if u = t₂.1 then D.val t₁ t₂ else 0)) * x (Sum.inl ((t₁, t₂), u)) =
          (if u = t₁.1 then D.val t₁ t₂ * x (Sum.inl ((t₁, t₂), u)) else 0) -
          (if u = t₂.1 then D.val t₁ t₂ * x (Sum.inl ((t₁, t₂), u)) else 0) := fun u ↦ by
        split_ifs <;> ring
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    rw [hinner]
    refine mul_le_mul_of_nonneg_left ?_ (D.nonneg t₁ t₂)
    obtain ⟨w, _, hw⟩ := exists_isPath_walkLength_eq_vertexDist
      (G := G) (w := ℓ) (fun u v _ ↦ hℓ_nn s(u, v)) (hconn t₁.1 t₂.1)
    rw [← hw]
    refine potential_diff_le_walkLength (π := fun u ↦ x (Sum.inl ((t₁, t₂), u))) ?_ w
    intro u v' huv
    let d : G.Dart := ⟨(u, v'), huv⟩
    have hrow := hxA (Sum.inl ((t₁, t₂), d))
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hrow
    simp only [A, b] at hrow
    have hpart1 :
        ∑ z : (T × T) × V,
          (if (t₁, t₂) = z.1 then
            (if d.fst = z.2 then (1 : ℝ) else 0) - (if d.snd = z.2 then 1 else 0)
          else 0) * x (Sum.inl z) =
        x (Sum.inl ((t₁, t₂), u)) - x (Sum.inl ((t₁, t₂), v')) := by
      rw [Fintype.sum_prod_type]
      have houter : ∀ p' : T × T,
          (∑ z : V, (if (t₁, t₂) = p' then
              (if d.fst = z then (1 : ℝ) else 0) - (if d.snd = z then 1 else 0)
            else 0) * x (Sum.inl (p', z))) =
          if p' = (t₁, t₂) then
            x (Sum.inl ((t₁, t₂), u)) - x (Sum.inl ((t₁, t₂), v'))
          else 0 := by
        intro p'
        by_cases hEq : p' = (t₁, t₂)
        · subst hEq
          have hsub : ∀ z : V,
              (((if d.fst = z then (1 : ℝ) else 0) - (if d.snd = z then 1 else 0)) *
                x (Sum.inl ((t₁, t₂), z))) =
              (if z = u then x (Sum.inl ((t₁, t₂), z)) else 0) -
              (if z = v' then x (Sum.inl ((t₁, t₂), z)) else 0) := fun z ↦ by
            have h1 : d.fst = u := rfl
            have h2 : d.snd = v' := rfl
            rw [h1, h2, sub_mul]
            congr 1
            · by_cases h : z = u
              · subst h; simp
              · simp [h, Ne.symm h]
            · by_cases h : z = v'
              · subst h; simp
              · simp [h, Ne.symm h]
          simp only [↓reduceIte, hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ]
        · have hne' : (t₁, t₂) ≠ p' := Ne.symm hEq
          simp [hne', hEq]
      simp only [houter, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    have hpart2 :
        ∑ e' : E, (if d.edge = e'.1 then (-1 : ℝ) else 0) * x (Sum.inr e') = -ℓ s(u, v') := by
      have hed : s(u, v') ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have hpick : ∀ e' : E, (if d.edge = e'.1 then (-1 : ℝ) else 0) * x (Sum.inr e') =
          if e' = ⟨s(u, v'), hed⟩ then -x (Sum.inr e') else 0 := fun e' ↦ by
        by_cases hEq : e' = ⟨s(u, v'), hed⟩
        · subst hEq; simp [d]
        · have hne : d.edge ≠ e'.1 := fun h ↦ hEq (Subtype.ext h.symm)
          simp [hne, hEq]
      simp only [hpick, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      dsimp only [ℓ]
      rw [dite_eq_left hed]
    rw [hpart1, hpart2] at hrow
    linarith
  exact ⟨ℓ, hℓ_nn, hcap_le1, hcong_le_v.trans hdist_ge_v⟩

end MulticommodityFlow

end Papers.arxiv_2401_09585
