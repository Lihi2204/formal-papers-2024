module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09011.SparseSet

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-Dual Analysis of `Sparse_Set` and the `2β²`-Approximation Trade-Off (Section 3)

This module proves the primal-dual correctness, arboricity bound, `β`-approximation, knowledge-free
`β`-approximation, and `O(√k)`-round `2β²`-approximation trade-off (Algorithm 2) for `Sparse_Set`
from Section 3 (`section:sparse-set`) of Yuval Gil's `arXiv:2402.09011`.

## Main definitions

* `virtualGraph`, `virtualWeight`, `virtualLarger`, `virtualDual`: virtual-node analysis graph `G'`
  and feasible dual assignment `y'` (`main.tex:332`).
* `stage1Eliminated`, `stage2Eliminated`: eliminated vertex sets `R₁` and `R₂` (`main.tex:353`).
* `ceilSqrt`, `splitColorHi`, `splitColorLo`, `tradeOffBetaProtocol`, `tradeOffBetaRounds`:
  Algorithm 2 (`alg:trade-off-beta`, `main.tex:429-439`).

## Main results

* `optMWIS_virtualGraph_eq`, `isFeasibleDual_virtualDual`, `virtualDual_eq_zero_of_mem_R1`,
  `dualObj_virtual_eq_sum_selected_union_R2`, `card_selected_inter_larger_ge_of_mem_R2`,
  `dualObj_virtual_le_mul_weightSum_selected`, `weightSum_univ_le_two_mul_f_mul_selected`:
  Observations 3.2–3.6, Corollary 3.5, and Lemmas 3.7–3.8 (`main.tex:336-398`).
* `sparseSet_spec`, `arboricity_sparseSet_lt`, `betaApprox_spec`, `betaApproxNoKnowledge_spec`:
  Lemma `lemma:sparsify` / `lemma:sparse-set-contributions`, Observation
  `observation:sparse-set-arb`, Lemma `lemma:beta-approximation`, and
  Remark `remark:knowledge-of-beta`.
* `tradeOffBeta_spec`: Lemma `lemma:trade-off` (`2β²`-approximation in `O(√k)` CONGEST rounds).
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.LocalGraph Finset

/-! ### 3. Primal-Dual Analysis via the Virtual Graph `G'` (Observations 3.2–3.8, Lemma 3.1) -/

section Analysis

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} (w : V → ℝ) (c : V → Fin k) (f : ℕ) (localF : Bool)

/-- The virtual-node analysis graph `G' = (V ∪ {z}, E')` obtained by connecting a virtual
zero-weight vertex `none` (`z`) to every `v ∈ V` with `L(v) = ∅` (`main.tex:332`). -/
@[expose] def virtualGraph : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | some u, some v => G.Adj u v
    | none, some v => (largerNeighbors G c v).card = 0
    | some v, none => (largerNeighbors G c v).card = 0
    | none, none => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h => by cases a with | none => exact h | some v => exact G.irrefl h⟩

instance instDecidableRelVirtualGraph : DecidableRel (virtualGraph G c).Adj := fun a b => by
  cases a <;> cases b <;> dsimp only [virtualGraph] <;> infer_instance

/-- Extended weight function `w'` on `G'`: `w'(none) = 0` and `w'(some v) = w(v)`. -/
@[expose] def virtualWeight : Option V → ℝ
  | none => 0
  | some v => w v

/-- **Observation `observation:optg'`** (`main.tex:336-341`): `OPT(G) = OPT(G')`. -/
theorem optMWIS_virtualGraph_eq [DecidableEq V] :
    optMWIS G w = optMWIS (virtualGraph G c) (virtualWeight w) := by
  apply le_antisymm
  · rw [optMWIS_le_iff]
    intro X hX
    let X' : Finset (Option V) := X.map ⟨some, Option.some_injective V⟩
    have hX' : (virtualGraph G c).IsIndepSet (X' : Set (Option V)) := by
      intro a ha b hb hne hadj
      simp only [X', Finset.coe_map, Set.mem_image, Function.Embedding.coeFn_mk] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨v, hv, rfl⟩ := hb
      exact hX hu hv (fun h => hne (congrArg some h)) hadj
    have hwt : weightSum (virtualWeight w) X' = weightSum w X := by
      simp [weightSum_eq_sum, X', virtualWeight]
    rw [← hwt]
    exact weightSum_le_optMWIS hX'
  · rw [optMWIS_le_iff]
    intro I hI
    let IV : Finset V := I.filterMap id fun _ _ _ h₁ h₂ =>
      (Option.mem_def.1 h₁).trans (Option.mem_def.1 h₂).symm
    have hIV : G.IsIndepSet (IV : Set V) := by
      intro u hu v hv hne huv
      have huI : some u ∈ I := by
        simpa [IV] using hu
      have hvI : some v ∈ I := by
        simpa [IV] using hv
      exact hI huI hvI (fun h => hne (Option.some.inj h)) huv
    have hwt : weightSum (virtualWeight w) I = weightSum w IV := by
      have hpart : I = I.filter (fun x => x.isSome = true) ∪
          I.filter (fun x => x.isSome = false) := by
        ext x; cases x <;> simp
      have hdisj : Disjoint (I.filter (fun x => x.isSome = true))
          (I.filter (fun x => x.isSome = false)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have h1' := (Finset.mem_filter.1 h1).2
        have h2' := (Finset.mem_filter.1 h2).2
        rw [h1'] at h2'
        exact Bool.noConfusion h2'
      rw [hpart, weightSum_union_disjoint _ hdisj]
      have hnone : weightSum (virtualWeight w) (I.filter (fun x => x.isSome = false)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        cases x with
        | none => rfl
        | some v => simp at hx
      rw [hnone, add_zero]
      have hmap : I.filter (fun x => x.isSome = true) =
          IV.map ⟨some, Option.some_injective V⟩ := by
        ext x
        cases x with
        | none => simp
        | some v =>
          simp only [Finset.mem_filter, Option.isSome_some, and_true, Finset.mem_map,
            Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right, IV,
            Finset.mem_filterMap, id_eq]
      rw [hmap]
      simp [weightSum_eq_sum, virtualWeight]
    rw [hwt]
    exact weightSum_le_optMWIS hIV

/-- Extended larger-neighbor finset `L'(v)` in `G'`: `L'(v) = {none}` if `L(v) = ∅`, and
`L'(v) = some '' L(v)` otherwise (`main.tex:332`). -/
@[expose] def virtualLarger (v : V) : Finset (Option V) :=
  if (largerNeighbors G c v).card = 0 then {none}
  else (largerNeighbors G c v).map ⟨some, Option.some_injective V⟩

theorem card_virtualLarger (v : V) :
    (virtualLarger G c v).card =
      if (largerNeighbors G c v).card = 0 then 1 else (largerNeighbors G c v).card := by
  unfold virtualLarger
  split_ifs <;> simp

theorem virtualLarger_nonempty (v : V) : (virtualLarger G c v).Nonempty := by
  unfold virtualLarger
  split_ifs with h0
  · exact Finset.singleton_nonempty none
  · exact (Finset.card_pos.1 (Nat.pos_of_ne_zero h0)).map

/-- Extended dual edge assignment `y'` on `G'` (`main.tex:332`). -/
noncomputable def virtualDual : Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨fun a b =>
    match a, b with
    | some u, some v =>
      if c u < c v then sparseSetCoreYOut G w c f localF u
      else if c v < c u then sparseSetCoreYOut G w c f localF v
      else 0
    | some v, none =>
      if (largerNeighbors G c v).card = 0 then
        if localF then sparseSetCoreLam G w c f localF v
        else sparseSetCoreLam G w c f localF v * (f : ℝ)
      else 0
    | none, some v =>
      if (largerNeighbors G c v).card = 0 then
        if localF then sparseSetCoreLam G w c f localF v
        else sparseSetCoreLam G w c f localF v * (f : ℝ)
      else 0
    | none, none => 0,
    fun a b => by
      cases a with
      | none => cases b <;> rfl
      | some u =>
        cases b with
        | none => rfl
        | some v =>
          dsimp only
          by_cases h1 : c u < c v
          · have h2 : ¬ c v < c u := lt_asymm h1
            simp [h1, h2]
          · by_cases h2 : c v < c u <;> simp [h1, h2]⟩

theorem virtualDual_some_some (u v : V) :
    virtualDual G w c f localF s(some u, some v) =
      if c u < c v then sparseSetCoreYOut G w c f localF u
      else if c v < c u then sparseSetCoreYOut G w c f localF v
      else 0 := by
  rw [virtualDual]
  rfl

theorem virtualDual_some_none (v : V) :
    virtualDual G w c f localF s(some v, none) =
      if (largerNeighbors G c v).card = 0 then
        if localF then sparseSetCoreLam G w c f localF v
        else sparseSetCoreLam G w c f localF v * (f : ℝ)
      else 0 := by
  rw [virtualDual]
  rfl

theorem virtualDual_nonneg (e : Sym2 (Option V)) :
    0 ≤ virtualDual G w c f localF e := by
  induction e using Sym2.ind with
  | _ a b =>
    cases a with
    | none =>
      cases b with
      | none =>
        rw [virtualDual]
        exact le_rfl
      | some v =>
        rw [Sym2.eq_swap, virtualDual_some_none]
        have hlam := sparseSetCoreLam_nonneg G w c f localF v
        split_ifs <;> positivity
    | some u =>
      cases b with
      | none =>
        rw [virtualDual_some_none]
        have hlam := sparseSetCoreLam_nonneg G w c f localF u
        split_ifs <;> positivity
      | some v =>
        rw [virtualDual_some_some]
        have h1 := sparseSetCoreYOut_nonneg G w c f localF u
        have h2 := sparseSetCoreYOut_nonneg G w c f localF v
        split_ifs <;> positivity

/-- Sum of `y'_{v,u}` over `u ∈ L'(v)`: equals `λ(v) * f` in standard mode (`localF = false`)
and `|L'(v)| * λ(v)` in knowledge-free mode (`localF = true`). -/
theorem sum_virtualDual_virtualLarger (v : V) :
    (∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(some v, u)) =
      if localF then ((virtualLarger G c v).card : ℝ) * sparseSetCoreLam G w c f localF v
      else sparseSetCoreLam G w c f localF v * (f : ℝ) := by
  by_cases h0 : (largerNeighbors G c v).card = 0
  · simp only [virtualLarger, h0, ↓reduceIte, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, one_mul, virtualDual_some_none]
  · simp only [virtualLarger, h0, ↓reduceIte, Finset.sum_map, Function.Embedding.coeFn_mk,
      Finset.card_map]
    have hterm : ∀ u ∈ largerNeighbors G c v,
        virtualDual G w c f localF s(some v, some u) =
          if localF then sparseSetCoreLam G w c f localF v
          else sparseSetCoreLam G w c f localF v * (f : ℝ) /
            ((largerNeighbors G c v).card : ℝ) := fun u hu => by
      rw [virtualDual_some_some]
      simp only [(mem_largerNeighbors.1 hu).2, ↓reduceIte, sparseSetCoreYOut_eq, h0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hne : ((largerNeighbors G c v).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    cases localF with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hne]
    | true =>
      simp only [↓reduceIte]

/-- **Observation `observation:dualg'`** (`main.tex:345-351`): `y'` is a feasible dual solution
for `G'` whenever `c` is proper and `1 ≤ f` (or `localF = true`). -/
theorem isFeasibleDual_virtualDual (hc : IsProperNodeColoring G c)
    (hf : localF = true ∨ 1 ≤ f) :
    IsFeasibleDual (virtualGraph G c) (virtualWeight w) (virtualDual G w c f localF) := by
  classical
  refine ⟨fun e _ => virtualDual_nonneg G w c f localF e, fun a => ?_⟩
  cases a with
  | none =>
    simp only [virtualWeight]
    exact Finset.sum_nonneg fun u _ => virtualDual_nonneg G w c f localF _
  | some v =>
    simp only [virtualWeight]
    have hnbr : (virtualGraph G c).neighborFinset (some v) =
        virtualLarger G c v ∪ (smallerNeighbors G c v).map ⟨some, Option.some_injective V⟩ := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, mem_smallerNeighbors]
      cases x with
      | none =>
        change (largerNeighbors G c v).card = 0 ↔ _
        by_cases h0 : (largerNeighbors G c v).card = 0
        · simp [virtualLarger, h0]
        · simp [virtualLarger, h0]
      | some u =>
        change G.Adj v u ↔ _
        by_cases h0 : (largerNeighbors G c v).card = 0
        · simp only [virtualLarger, h0, ↓reduceIte, Finset.mem_singleton, reduceCtorEq, false_or,
            Option.some.injEq, exists_eq_right]
          constructor
          · intro huv
            have hnot : ¬ c v < c u := fun hlt => by
              have hmem : u ∈ largerNeighbors G c v := mem_largerNeighbors.2 ⟨huv, hlt⟩
              rw [Finset.card_eq_zero.1 h0] at hmem
              exact Finset.notMem_empty u hmem
            have hne := hc v u huv
            exact ⟨huv, lt_of_le_of_ne (le_of_not_gt hnot) hne.symm⟩
          · intro h; exact h.1
        · simp only [virtualLarger, h0, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk,
            Option.some.injEq, exists_eq_right, mem_largerNeighbors]
          constructor
          · intro huv
            rcases lt_or_gt_of_ne (hc v u huv) with hlt | hgt
            · exact Or.inl ⟨huv, hlt⟩
            · exact Or.inr ⟨huv, hgt⟩
          · rintro (h | h) <;> exact h.1
    have hdisj : Disjoint (virtualLarger G c v)
        ((smallerNeighbors G c v).map ⟨some, Option.some_injective V⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx2
      obtain ⟨u, huS, rfl⟩ := hx2
      unfold virtualLarger at hx1
      split_ifs at hx1 with h0
      · simp at hx1
      · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
          exists_eq_right] at hx1
        exact Finset.disjoint_left.1 (disjoint_larger_smaller G c v) hx1 huS
    rw [hnbr, Finset.sum_union hdisj]
    have hswap : (∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(u, some v)) =
        ∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(some v, u) :=
      Finset.sum_congr rfl fun _ _ => by rw [Sym2.eq_swap]
    have hLge : sparseSetCoreLam G w c f localF v ≤
        ∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(u, some v) := by
      rw [hswap, sum_virtualDual_virtualLarger]
      have hlam := sparseSetCoreLam_nonneg G w c f localF v
      cases localF with
      | true =>
        simp only [↓reduceIte]
        have hpos : (1 : ℝ) ≤ ((virtualLarger G c v).card : ℝ) :=
          Nat.one_le_cast.2 (Finset.card_pos.2 (virtualLarger_nonempty G c v))
        nlinarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hf1 : (1 : ℝ) ≤ (f : ℝ) := by
          rcases hf with h | h
          · simp at h
          · exact Nat.one_le_cast.2 h
        nlinarith
    have hS : (∑ u ∈ (smallerNeighbors G c v).map ⟨some, Option.some_injective V⟩,
        virtualDual G w c f localF s(u, some v)) =
        ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Function.Embedding.coeFn_mk, virtualDual_some_some]
      simp only [(mem_smallerNeighbors.1 hu).2, ↓reduceIte]
    have hlam_ge : w v - ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u ≤
        sparseSetCoreLam G w c f localF v := by
      rw [sparseSetCoreLam_eq]
      exact le_max_right _ _
    linarith

/-- Nodes eliminated in Stage 1: `R₁ = {v ∈ V \ X | ∑_{u ∈ S(v)} y'_{u,v} ≥ w(v)}`
(`main.tex:353`). -/
noncomputable def stage1Eliminated : Finset V :=
  Finset.univ.filter fun v =>
    (sparseSetProtocolCore k f localF).run G (fun u => (c u, w u)) (sparseSetRounds k) v ≠ true ∧
      w v ≤ ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u

/-- Nodes eliminated in Stage 2: `R₂ = V \ X \ R₁` (`main.tex:353`). -/
noncomputable def stage2Eliminated : Finset V :=
  Finset.univ.filter fun v =>
    (sparseSetProtocolCore k f localF).run G (fun u => (c u, w u)) (sparseSetRounds k) v ≠ true ∧
      ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u < w v

theorem mem_stage1Eliminated_iff {v : V} :
    v ∈ stage1Eliminated G w c f localF ↔
      v ∉ sparseSetCoreSet G w c f localF ∧
        w v ≤ ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u := by
  simp [stage1Eliminated, mem_sparseSetCoreSet_run_iff]

theorem mem_stage2Eliminated_iff {v : V} :
    v ∈ stage2Eliminated G w c f localF ↔
      v ∉ sparseSetCoreSet G w c f localF ∧
        ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u < w v := by
  simp [stage2Eliminated, mem_sparseSetCoreSet_run_iff]

theorem sparseSetLam_eq_zero_of_mem_R1 {v : V} (hv : v ∈ stage1Eliminated G w c f localF) :
    sparseSetCoreLam G w c f localF v = 0 := by
  have hle : w v ≤ ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u :=
    ((mem_stage1Eliminated_iff G w c f localF).1 hv).2
  rw [sparseSetCoreLam_eq]
  exact max_eq_left (by linarith)

/-- **Observation `observation:r1`** (`main.tex:356-358`): for every `v ∈ R₁` and `u ∈ L'(v)`,
`y'_{u,v} = 0`. -/
theorem virtualDual_eq_zero_of_mem_R1 {v : V} (hv : v ∈ stage1Eliminated G w c f localF)
    {u : Option V} (hu : u ∈ virtualLarger G c v) :
    virtualDual G w c f localF s(u, some v) = 0 := by
  have hlam0 := sparseSetLam_eq_zero_of_mem_R1 G w c f localF hv
  rw [Sym2.eq_swap]
  unfold virtualLarger at hu
  split_ifs at hu with h0
  · rw [Finset.mem_singleton.1 hu, virtualDual_some_none]
    simp only [h0, ↓reduceIte]
    cases localF <;> simp [hlam0]
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    rw [virtualDual_some_some]
    simp only [(mem_largerNeighbors.1 hu').2, ↓reduceIte, sparseSetCoreYOut_eq, h0]
    cases localF <;> simp [hlam0]

/-- Double-sum decomposition of `∑_{e ∈ E'} y'_e = ∑_{v ∈ V} ∑_{u ∈ L'(v)} y'_{u,v}`
(`main.tex:364`). -/
theorem dualObj_virtual_eq_sum_univ (hc : IsProperNodeColoring G c) :
    dualObj (virtualGraph G c) (virtualDual G w c f localF) =
      ∑ v : V, ∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(some v, u) := by
  classical
  let S : Finset (Σ _ : V, Option V) := Finset.univ.sigma fun v => virtualLarger G c v
  let g : (Σ _ : V, Option V) → ℝ := fun p => virtualDual G w c f localF s(some p.1, p.2)
  have hsum : (∑ v : V, ∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(some v, u)) =
      ∑ p ∈ S, g p := by
    simpa [S, g] using (Finset.sum_sigma (Finset.univ : Finset V) (fun v => virtualLarger G c v)
      g).symm
  rw [hsum, dualObj_eq_sum]
  let φ : (Σ _ : V, Option V) → Sym2 (Option V) := fun p => s(some p.1, p.2)
  have hinj : Set.InjOn φ (S : Set (Σ _ : V, Option V)) := by
    rintro ⟨v₁, u₁⟩ h₁ ⟨v₂, u₂⟩ h₂ hEq
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and] at h₁ h₂
    have hEq' : (some v₁ = some v₂ ∧ u₁ = u₂) ∨ (some v₁ = u₂ ∧ u₁ = some v₂) :=
      Sym2.eq_iff.1 hEq
    rcases hEq' with ⟨hv, hu⟩ | ⟨h1, h2⟩
    · cases Option.some.inj hv; cases hu; rfl
    · exfalso
      subst h1; subst h2
      unfold virtualLarger at h₁ h₂
      split_ifs at h₁ with ha
      · simp at h₁
      · split_ifs at h₂ with hb
        · simp at h₂
        · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq,
            exists_eq_right, mem_largerNeighbors] at h₁ h₂
          exact lt_asymm h₁.2 h₂.2
  have himg : S.image φ = (virtualGraph G c).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_image, S, Finset.mem_sigma, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, φ]
      cases a <;> cases b
      · constructor
        · rintro ⟨⟨v, u⟩, _, hEq⟩
          rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
        · intro h; exact False.elim h
      · rename_i v
        constructor
        · rintro ⟨⟨v', u⟩, hu, hEq⟩
          rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · simp at h1
          · cases Option.some.inj h1
            subst h2
            unfold virtualLarger at hu
            split_ifs at hu with h0
            · exact h0
            · simp at hu
        · intro h0
          have h0' : (largerNeighbors G c v).card = 0 := h0
          refine ⟨⟨v, none⟩, ?_, Sym2.eq_swap⟩
          simp [virtualLarger, h0']
      · rename_i v
        constructor
        · rintro ⟨⟨v', u⟩, hu, hEq⟩
          rcases Sym2.eq_iff.1 hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · cases Option.some.inj h1
            subst h2
            unfold virtualLarger at hu
            split_ifs at hu with h0
            · exact h0
            · simp at hu
          · simp at h1
        · intro h0
          have h0' : (largerNeighbors G c v).card = 0 := h0
          refine ⟨⟨v, none⟩, ?_, rfl⟩
          simp [virtualLarger, h0']
      · rename_i u v
        constructor
        · rintro ⟨⟨v', u'⟩, hu', hEq⟩
          unfold virtualLarger at hu'
          split_ifs at hu' with h0
          · rw [Finset.mem_singleton.1 hu'] at hEq
            rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
          · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu'
            obtain ⟨w', hw', rfl⟩ := hu'
            have hadj := (mem_largerNeighbors.1 hw').1
            rcases Sym2.eq_iff.1 hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases Option.some.inj h1; cases Option.some.inj h2; exact hadj
            · cases Option.some.inj h1; cases Option.some.inj h2; exact hadj.symm
        · intro huv
          rcases lt_or_gt_of_ne (hc u v huv) with hlt | hgt
          · have hmem : v ∈ largerNeighbors G c u := mem_largerNeighbors.2 ⟨huv, hlt⟩
            have hne0 : (largerNeighbors G c u).card ≠ 0 :=
              (Finset.card_pos.2 ⟨v, hmem⟩).ne'
            refine ⟨⟨u, some v⟩, ?_, rfl⟩
            simp [virtualLarger, hne0, hmem]
          · have hmem : u ∈ largerNeighbors G c v := mem_largerNeighbors.2 ⟨huv.symm, hgt⟩
            have hne0 : (largerNeighbors G c v).card ≠ 0 :=
              (Finset.card_pos.2 ⟨u, hmem⟩).ne'
            refine ⟨⟨v, some u⟩, ?_, Sym2.eq_swap⟩
            simp [virtualLarger, hne0, hmem]
  rw [← himg]
  exact Finset.sum_image fun a ha b hb h => hinj ha hb h

/-- **Corollary `corollary:r1isneg`** (`main.tex:360-365`):
`∑_{e ∈ E'} y'_e = ∑_{v ∈ X ∪ R₂} ∑_{u ∈ L'(v)} y'_{u,v}`. -/
theorem dualObj_virtual_eq_sum_selected_union_R2 [DecidableEq V]
    (hc : IsProperNodeColoring G c) :
    dualObj (virtualGraph G c) (virtualDual G w c f localF) =
      ∑ v ∈ sparseSetCoreSet G w c f localF ∪ stage2Eliminated G w c f localF,
        ∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(some v, u) := by
  rw [dualObj_virtual_eq_sum_univ G w c f localF hc]
  have huniv : (Finset.univ : Finset V) =
      (sparseSetCoreSet G w c f localF ∪ stage2Eliminated G w c f localF) ∪
        stage1Eliminated G w c f localF := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, mem_stage1Eliminated_iff,
      mem_stage2Eliminated_iff, true_iff]
    by_cases hX : v ∈ sparseSetCoreSet G w c f localF
    · exact Or.inl (Or.inl hX)
    · rcases lt_or_ge (∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u) (w v) with
        hlt | hge
      · exact Or.inl (Or.inr ⟨hX, hlt⟩)
      · exact Or.inr ⟨hX, hge⟩
  have hdisj : Disjoint (sparseSetCoreSet G w c f localF ∪ stage2Eliminated G w c f localF)
      (stage1Eliminated G w c f localF) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have hR1 := (mem_stage1Eliminated_iff G w c f localF).1 h2
    rcases Finset.mem_union.1 h1 with hX | hR2
    · exact hR1.1 hX
    · linarith [((mem_stage2Eliminated_iff G w c f localF).1 hR2).2, hR1.2]
  rw [huniv, Finset.sum_union hdisj]
  have hzero :
      (∑ v ∈ stage1Eliminated G w c f localF,
        ∑ u ∈ virtualLarger G c v, virtualDual G w c f localF s(some v, u)) = 0 := by
    refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun u hu => ?_
    rw [Sym2.eq_swap]
    exact virtualDual_eq_zero_of_mem_R1 G w c f localF hv hu
  rw [hzero, add_zero]

/-- **Observation `observation:r2`** (`main.tex:367-372`): every node `v ∈ R₂` satisfies
`L(v) ≠ ∅` (so `L'(v) = some '' L(v)`) and `|L'(v)| ≤ f * |X ∩ L(v)|` (or `1 ≤ |X ∩ L(v)|`
when `localF = true`). -/
theorem card_selected_inter_larger_ge_of_mem_R2 [DecidableEq V] {v : V}
    (hv : v ∈ stage2Eliminated G w c f localF) :
    (largerNeighbors G c v).card ≠ 0 ∧
      virtualLarger G c v = (largerNeighbors G c v).map ⟨some, Option.some_injective V⟩ ∧
      if localF then 1 ≤ (sparseSetCoreSet G w c f localF ∩ largerNeighbors G c v).card
      else (virtualLarger G c v).card ≤
        f * (sparseSetCoreSet G w c f localF ∩ largerNeighbors G c v).card := by
  have hnotX : v ∉ sparseSetCoreSet G w c f localF :=
    ((mem_stage2Eliminated_iff G w c f localF).1 hv).1
  have hlt : ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u < w v :=
    ((mem_stage2Eliminated_iff G w c f localF).1 hv).2
  have hlam_pos : 0 < sparseSetCoreLam G w c f localF v := by
    rw [sparseSetCoreLam_eq]
    exact lt_max_of_lt_right (by linarith)
  have hcond := (mem_sparseSetCoreSet_iff G w c f localF v).not.1 hnotX
  cases localF with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, not_and, not_or, not_lt] at hcond
    obtain ⟨hne0, hge⟩ := hcond hlam_pos
    refine ⟨hne0, by simp [virtualLarger, hne0], ?_⟩
    simp [card_virtualLarger, hne0, hge]
  | true =>
    simp only [↓reduceIte, not_and, not_or] at hcond
    obtain ⟨hne0, hne_in⟩ := hcond hlam_pos
    refine ⟨hne0, by simp [virtualLarger, hne0], Nat.pos_of_ne_zero hne_in⟩

/-- For any selected node `v ∈ X`, `λ(v) = w(v) - ∑_{u ∈ S(v)} y_{u,v}`. -/
private theorem sparseSetLam_eq_sub_of_mem_selected {v : V}
    (hv : v ∈ sparseSetCoreSet G w c f localF) :
    sparseSetCoreLam G w c f localF v =
      w v - ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u := by
  classical
  have hpos : 0 < sparseSetCoreLam G w c f localF v :=
    ((mem_sparseSetCoreSet_iff G w c f localF v).1 hv).1
  rw [sparseSetCoreLam_eq] at hpos ⊢
  have hpos' : 0 < w v - ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c f localF u := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at hpos
    exact lt_irrefl 0 hpos
  exact max_eq_right hpos'.le

/-- **Lemma `lemma:dual-bound`** (`main.tex:375-390`): `∑_{e ∈ E'} y'_e ≤ f * w(X)`. -/
theorem dualObj_virtual_le_mul_weightSum_selected
    (hc : IsProperNodeColoring G c) :
    dualObj (virtualGraph G c) (virtualDual G w c f false) ≤
      (f : ℝ) * weightSum w (sparseSetSet G w c f) := by
  classical
  rw [dualObj_virtual_eq_sum_selected_union_R2 G w c f false hc]
  have hdisj : Disjoint (sparseSetSet G w c f) (stage2Eliminated G w c f false) := by
    rw [Finset.disjoint_left]
    intro v hX hR2
    exact ((mem_stage2Eliminated_iff G w c f false).1 hR2).1 hX
  rw [Finset.sum_union hdisj]
  -- Term 1: sum over `v ∈ X` equals `f * ∑_{v ∈ X} λ(v)`.
  have hX_sum :
      (∑ v ∈ sparseSetSet G w c f,
        ∑ u ∈ virtualLarger G c v, virtualDual G w c f false s(some v, u)) =
      (f : ℝ) * ∑ v ∈ sparseSetSet G w c f, sparseSetLam G w c f v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_virtualDual_virtualLarger]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_comm]
  -- Term 2: sum over `v ∈ R₂` is bounded by `f * ∑_{u ∈ X} ∑_{v ∈ S(u) ∩ R₂} y'_{v, u}`.
  have hR2_each : ∀ v ∈ stage2Eliminated G w c f false,
      (∑ u ∈ virtualLarger G c v, virtualDual G w c f false s(some v, u)) ≤
        (f : ℝ) * ∑ u ∈ sparseSetSet G w c f ∩ largerNeighbors G c v,
          sparseSetYOut G w c f v := by
    intro v hv
    obtain ⟨hne0, hL'eq, hcard⟩ := card_selected_inter_larger_ge_of_mem_R2 G w c f false hv
    have hL' : (∑ u ∈ virtualLarger G c v, virtualDual G w c f false s(some v, u)) =
        ((virtualLarger G c v).card : ℝ) * sparseSetYOut G w c f v := by
      rw [hL'eq, Finset.sum_map, Finset.card_map]
      simp only [Function.Embedding.coeFn_mk]
      have hterm : ∀ u ∈ largerNeighbors G c v,
          virtualDual G w c f false s(some v, some u) = sparseSetYOut G w c f v := fun u hu => by
        rw [virtualDual_some_some]
        simp only [(mem_largerNeighbors.1 hu).2, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hL', Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hcardR : ((virtualLarger G c v).card : ℝ) ≤
        (f : ℝ) * ((sparseSetSet G w c f ∩ largerNeighbors G c v).card : ℝ) := by
      exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcardR (sparseSetCoreYOut_nonneg G w c f false v)
  have hR2_sum :
      (∑ v ∈ stage2Eliminated G w c f false,
        ∑ u ∈ virtualLarger G c v, virtualDual G w c f false s(some v, u)) ≤
      (f : ℝ) * ∑ u ∈ sparseSetSet G w c f,
        ∑ v ∈ smallerNeighbors G c u ∩ stage2Eliminated G w c f false,
          sparseSetYOut G w c f v := by
    calc
      (∑ v ∈ stage2Eliminated G w c f false,
          ∑ u ∈ virtualLarger G c v, virtualDual G w c f false s(some v, u))
        ≤ ∑ v ∈ stage2Eliminated G w c f false,
            (f : ℝ) * ∑ u ∈ sparseSetSet G w c f ∩ largerNeighbors G c v,
              sparseSetYOut G w c f v :=
          Finset.sum_le_sum hR2_each
      _ = (f : ℝ) * ∑ v ∈ stage2Eliminated G w c f false,
            ∑ u ∈ sparseSetSet G w c f,
              if u ∈ largerNeighbors G c v then sparseSetYOut G w c f v else 0 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      _ = (f : ℝ) * ∑ u ∈ sparseSetSet G w c f,
            ∑ v ∈ stage2Eliminated G w c f false,
              if v ∈ smallerNeighbors G c u then sparseSetYOut G w c f v else 0 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          simp only [mem_largerNeighbors_iff_mem_smallerNeighbors]
      _ = (f : ℝ) * ∑ u ∈ sparseSetSet G w c f,
            ∑ v ∈ smallerNeighbors G c u ∩ stage2Eliminated G w c f false,
              sparseSetYOut G w c f v := by
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  rw [hX_sum]
  calc
    (f : ℝ) * ∑ v ∈ sparseSetSet G w c f, sparseSetLam G w c f v +
        ∑ v ∈ stage2Eliminated G w c f false,
          ∑ u ∈ virtualLarger G c v, virtualDual G w c f false s(some v, u)
      ≤ (f : ℝ) * ∑ v ∈ sparseSetSet G w c f, sparseSetLam G w c f v +
        (f : ℝ) * ∑ u ∈ sparseSetSet G w c f,
          ∑ v ∈ smallerNeighbors G c u ∩ stage2Eliminated G w c f false,
            sparseSetYOut G w c f v := by linarith
    _ = (f : ℝ) * ∑ v ∈ sparseSetSet G w c f,
          (sparseSetLam G w c f v +
            ∑ u ∈ smallerNeighbors G c v ∩ stage2Eliminated G w c f false,
              sparseSetYOut G w c f u) := by rw [← mul_add, ← Finset.sum_add_distrib]
    _ ≤ (f : ℝ) * ∑ v ∈ sparseSetSet G w c f, w v := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (Nat.cast_nonneg f)
        have hlam : sparseSetLam G w c f v =
            w v - ∑ u ∈ smallerNeighbors G c v, sparseSetYOut G w c f u :=
          sparseSetLam_eq_sub_of_mem_selected G w c f false hv
        have hsub :
            (∑ u ∈ smallerNeighbors G c v ∩ stage2Eliminated G w c f false,
              sparseSetYOut G w c f u) ≤
            ∑ u ∈ smallerNeighbors G c v, sparseSetYOut G w c f u :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun u _ _ =>
            sparseSetCoreYOut_nonneg G w c f false u
        linarith
    _ = (f : ℝ) * weightSum w (sparseSetSet G w c f) := rfl

/-- **Lemma `lemma:property3`** (`main.tex:393-398`): `w(V) ≤ 2 * f * w(X)`. -/
theorem weightSum_univ_le_two_mul_f_mul_selected (hc : IsProperNodeColoring G c) (hf : 1 ≤ f) :
    weightSum w Finset.univ ≤ 2 * (f : ℝ) * weightSum w (sparseSetSet G w c f) := by
  classical
  have hfeas := isFeasibleDual_virtualDual G w c f false hc (Or.inr hf)
  have h2dual := two_mul_dualObj (virtualGraph G c) (virtualDual G w c f false)
  have hsum_ge : weightSum w Finset.univ ≤
      ∑ a : Option V, ∑ b ∈ (virtualGraph G c).neighborFinset a,
        virtualDual G w c f false s(b, a) := by
    have hV : weightSum w Finset.univ =
        ∑ a : Option V, virtualWeight w a := by
      rw [Fintype.sum_option]
      simp [weightSum_eq_sum, virtualWeight]
    rw [hV]
    exact Finset.sum_le_sum fun a _ => hfeas.2 a
  have hdual_ge : weightSum w Finset.univ ≤
      2 * dualObj (virtualGraph G c) (virtualDual G w c f false) := by
    rw [h2dual]
    exact hsum_ge
  have hdual_le := dualObj_virtual_le_mul_weightSum_selected G w c f hc
  linarith

/-- **Lemma `lemma:sparsify` / Lemma `lemma:sparse-set-contributions`** (`main.tex:134-136`,
`263-265`): for any `β`-bounded `k`-coloring `c : V → Fin k` (`β > 0`) and integer `f ≥ 1` (in
particular `1 ≤ f ≤ β`), `Sparse_Set(c, f)` runs in `2 * k + 1 = O(k)` synchronous CONGEST rounds
and returns a subset `X ⊆ V` satisfying:
1. `|X ∩ L(v)| < β / f` for every `v ∈ X`;
2. `OPT(G) ≤ f * w(X)`;
3. `w(V) ≤ 2 * f * w(X)`. -/
theorem sparseSet_spec [DecidableEq V] {β : ℕ} (hβ : 0 < β) (hf : 1 ≤ f)
    (hc : IsBetaBoundedColoring G β c) :
    let X := sparseSetSet G w c f
    ProtocolHasCongestBandwidth (sparseSetProtocol k f) 3 (max 4 k) 1 ∧
    (∀ v ∈ X, ((X ∩ largerNeighbors G c v).card : ℝ) < (β : ℝ) / (f : ℝ)) ∧
    optMWIS G w ≤ (f : ℝ) * weightSum w X ∧
    weightSum w Finset.univ ≤ 2 * (f : ℝ) * weightSum w X := by
  intro X
  refine ⟨protocolHasCongestBandwidth_sparseSetProtocol k f, ?_, ?_, ?_⟩
  · intro v hv
    have hmem := (mem_sparseSetSet_iff G w c f v).1 hv
    have hLle : (largerNeighbors G c v).card ≤ β := hc.2 v
    have hfpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.2 (by omega)
    rw [lt_div_iff₀ hfpos]
    rcases hmem.2 with h0 | hlt
    · have hcap0 : (X ∩ largerNeighbors G c v).card = 0 := by
        have hsub : (X ∩ largerNeighbors G c v).card ≤ (largerNeighbors G c v).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      rw [hcap0]
      simp only [Nat.cast_zero, zero_mul]
      exact Nat.cast_pos.2 hβ
    · have hnat : (X ∩ largerNeighbors G c v).card * f < β := by
        rw [Nat.mul_comm]
        exact lt_of_lt_of_le hlt hLle
      exact_mod_cast hnat
  · rw [optMWIS_virtualGraph_eq G w c]
    exact (optMWIS_le_dualObj (isFeasibleDual_virtualDual G w c f false hc.1 (Or.inr hf))).trans
      (dualObj_virtual_le_mul_weightSum_selected G w c f hc.1)
  · exact weightSum_univ_le_two_mul_f_mul_selected G w c f hc.1 hf

/-- **Observation `observation:sparse-set-arb`** (`main.tex:408-413`): the arboricity of the
induced subgraph `G(X)` returned by `Sparse_Set(c, f)` is strictly smaller than `β / f`. -/
theorem arboricity_sparseSet_lt {β : ℕ} (hβ : 0 < β) (hf : 1 ≤ f)
    (hc : IsBetaBoundedColoring G β c) :
    (arboricity (G.induce (sparseSetSet G w c f : Set V)) : ℝ) < (β : ℝ) / (f : ℝ) := by
  classical
  let X := sparseSetSet G w c f
  let q : ℕ := (β - 1) / f
  have hpropX : IsProperNodeColoring (G.induce (X : Set V)) (fun v : (X : Set V) => c v.1) :=
    fun u v huv => hc.1 u.1 v.1 huv
  have hout : ∀ v : (X : Set V),
      (largerNeighbors (G.induce (X : Set V)) (fun u => c u.1) v).card ≤ q := by
    intro v
    have hmem := (mem_sparseSetSet_iff G w c f v.1).1 v.2
    have hcard_eq :
        (largerNeighbors (G.induce (X : Set V)) (fun u => c u.1) v).card =
          (X ∩ largerNeighbors G c v.1).card := by
      let emb : (X : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap :
          (largerNeighbors (G.induce (X : Set V)) (fun u => c u.1) v).map emb =
            X ∩ largerNeighbors G c v.1 := by
        ext u
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_largerNeighbors,
          Finset.mem_inter, SimpleGraph.induce_adj]
        constructor
        · rintro ⟨⟨w', hw'⟩, ⟨hadj, hlt⟩, rfl⟩
          exact ⟨hw', hadj, hlt⟩
        · rintro ⟨huX, hadj, hlt⟩
          exact ⟨⟨u, huX⟩, ⟨hadj, hlt⟩, rfl⟩
      rw [← hmap, Finset.card_map]
    rw [hcard_eq]
    have hLle : (largerNeighbors G c v.1).card ≤ β := hc.2 v.1
    rcases hmem.2 with h0 | hlt
    · have hsub : (X ∩ largerNeighbors G c v.1).card ≤ (largerNeighbors G c v.1).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hcap0 : (X ∩ largerNeighbors G c v.1).card = 0 := by omega
      rw [hcap0]
      exact Nat.zero_le q
    · have hltβ : f * (X ∩ largerNeighbors G c v.1).card ≤ β - 1 :=
        Nat.le_sub_one_of_lt (lt_of_lt_of_le hlt hLle)
      exact (Nat.le_div_iff_mul_le (by omega : 0 < f)).2 (by rw [Nat.mul_comm]; exact hltβ)
  have harb : arboricity (G.induce (X : Set V)) ≤ q :=
    arboricity_le_of_acyclic_outdeg hpropX hout
  have hfq : f * q < β :=
    lt_of_le_of_lt (Nat.mul_div_le (β - 1) f) (Nat.sub_lt hβ (by omega))
  have hfpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.2 (by omega)
  rw [lt_div_iff₀ hfpos]
  have hnat : arboricity (G.induce (X : Set V)) * f < β := by
    calc
      arboricity (G.induce (X : Set V)) * f ≤ q * f := Nat.mul_le_mul_right f harb
      _ = f * q := Nat.mul_comm q f
      _ < β := hfq
  exact_mod_cast hnat

/-- When `f ≥ β` (in particular `f = β`), `Sparse_Set(c, f)` returns an independent set. -/
theorem isIndepSet_sparseSet_of_le {β : ℕ} (hβ : 0 < β) (hf : β ≤ f)
    (hc : IsBetaBoundedColoring G β c) :
    G.IsIndepSet (sparseSetSet G w c f : Set V) := by
  classical
  intro u hu v hv hne huv
  have hsp := (sparseSet_spec G w c f hβ (by omega) hc).2.1
  rcases lt_or_gt_of_ne (hc.1 u v huv) with hlt | hgt
  · have hmem : v ∈ sparseSetSet G w c f ∩ largerNeighbors G c u :=
      Finset.mem_inter.2 ⟨hv, mem_largerNeighbors.2 ⟨huv, hlt⟩⟩
    have h1 : (1 : ℝ) ≤ ((sparseSetSet G w c f ∩ largerNeighbors G c u).card : ℝ) :=
      Nat.one_le_cast.2 (Finset.card_pos.2 ⟨v, hmem⟩)
    have hlt1 : ((sparseSetSet G w c f ∩ largerNeighbors G c u).card : ℝ) < (β : ℝ) / (f : ℝ) :=
      hsp u hu
    have hdiv : (β : ℝ) / (f : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.2 hf) (Nat.cast_nonneg f)
    linarith
  · have hmem : u ∈ sparseSetSet G w c f ∩ largerNeighbors G c v :=
      Finset.mem_inter.2 ⟨hu, mem_largerNeighbors.2 ⟨huv.symm, hgt⟩⟩
    have h1 : (1 : ℝ) ≤ ((sparseSetSet G w c f ∩ largerNeighbors G c v).card : ℝ) :=
      Nat.one_le_cast.2 (Finset.card_pos.2 ⟨u, hmem⟩)
    have hlt1 : ((sparseSetSet G w c f ∩ largerNeighbors G c v).card : ℝ) < (β : ℝ) / (f : ℝ) :=
      hsp v hv
    have hdiv : (β : ℝ) / (f : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.2 hf) (Nat.cast_nonneg f)
    linarith

/-- **Lemma `lemma:beta-approximation`** (`main.tex:417-419`): given a `β`-bounded `k`-coloring
`c` (`β > 0`), `Sparse_Set(c, β)` computes a `β`-approximation `X` for MWIS satisfying
`2 * β * w(X) ≥ w(V)` in `2 * k + 1 = O(k)` synchronous CONGEST rounds. -/
theorem betaApprox_spec [DecidableEq V] {β : ℕ} (hβ : 0 < β) (hc : IsBetaBoundedColoring G β c) :
    let X := sparseSetSet G w c β
    ProtocolHasCongestBandwidth (sparseSetProtocol k β) 3 (max 4 k) 1 ∧
    IsApproxMWIS G w (β : ℝ) X ∧
    weightSum w Finset.univ ≤ 2 * (β : ℝ) * weightSum w X := by
  have hsp := sparseSet_spec G w c β hβ hβ hc
  exact ⟨hsp.1, ⟨isIndepSet_sparseSet_of_le G w c β hβ le_rfl hc, hsp.2.2.1⟩, hsp.2.2.2⟩

/-- **Remark `remark:knowledge-of-beta`** (`main.tex:420-422`): replacing `f` with `|L(v)|` at each
node (`betaApproxNoKnowledgeProtocol`) yields a `β`-approximation `X` satisfying
`2 * β * w(X) ≥ w(V)` in `2 * k + 1 = O(k)` CONGEST rounds without any node knowing `β`. -/
theorem betaApproxNoKnowledge_spec [DecidableEq V] {β : ℕ} (hβ : 0 < β)
    (hc : IsBetaBoundedColoring G β c) :
    let X := sparseSetCoreSet G w c 1 true
    ProtocolHasCongestBandwidth (betaApproxNoKnowledgeProtocol k) 3 (max 4 k) 1 ∧
    IsApproxMWIS G w (β : ℝ) X ∧
    weightSum w Finset.univ ≤ 2 * (β : ℝ) * weightSum w X := by
  intro X
  have hdual_le :
      dualObj (virtualGraph G c) (virtualDual G w c 1 true) ≤ (β : ℝ) * weightSum w X := by
    rw [dualObj_virtual_eq_sum_selected_union_R2 G w c 1 true hc.1]
    have hdisj : Disjoint X (stage2Eliminated G w c 1 true) := by
      rw [Finset.disjoint_left]
      intro v hX hR2
      exact ((mem_stage2Eliminated_iff G w c 1 true).1 hR2).1 hX
    rw [Finset.sum_union hdisj]
    have hX_le :
        (∑ v ∈ X, ∑ u ∈ virtualLarger G c v, virtualDual G w c 1 true s(some v, u)) ≤
          (β : ℝ) * ∑ v ∈ X, sparseSetCoreLam G w c 1 true v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [sum_virtualDual_virtualLarger]
      simp only [↓reduceIte]
      have hcard : ((virtualLarger G c v).card : ℝ) ≤ (β : ℝ) := by
        rw [card_virtualLarger]
        split_ifs with h0
        · exact Nat.cast_le.2 hβ
        · exact Nat.cast_le.2 (hc.2 v)
      exact mul_le_mul_of_nonneg_right hcard (sparseSetCoreLam_nonneg G w c 1 true v)
    have hR2_each : ∀ v ∈ stage2Eliminated G w c 1 true,
        (∑ u ∈ virtualLarger G c v, virtualDual G w c 1 true s(some v, u)) ≤
          (β : ℝ) * ∑ u ∈ X ∩ largerNeighbors G c v, sparseSetCoreYOut G w c 1 true v := by
      intro v hv
      obtain ⟨hne0, hL'eq, hge1⟩ := card_selected_inter_larger_ge_of_mem_R2 G w c 1 true hv
      have hL' : (∑ u ∈ virtualLarger G c v, virtualDual G w c 1 true s(some v, u)) =
          ((largerNeighbors G c v).card : ℝ) * sparseSetCoreYOut G w c 1 true v := by
        rw [hL'eq, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hterm : ∀ u ∈ largerNeighbors G c v,
            virtualDual G w c 1 true s(some v, some u) = sparseSetCoreYOut G w c 1 true v :=
          fun u hu => by
            rw [virtualDual_some_some]
            simp only [(mem_largerNeighbors.1 hu).2, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hL', Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hcardR : ((largerNeighbors G c v).card : ℝ) ≤
          (β : ℝ) * ((X ∩ largerNeighbors G c v).card : ℝ) := by
        simp only [↓reduceIte] at hge1
        have h1 : (largerNeighbors G c v).card ≤ β * (X ∩ largerNeighbors G c v).card := by
          dsimp only [X]
          exact (hc.2 v).trans (Nat.le_mul_of_pos_right β (by omega))
        exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right hcardR (sparseSetCoreYOut_nonneg G w c 1 true v)
    have hR2_sum :
        (∑ v ∈ stage2Eliminated G w c 1 true,
          ∑ u ∈ virtualLarger G c v, virtualDual G w c 1 true s(some v, u)) ≤
        (β : ℝ) * ∑ u ∈ X,
          ∑ v ∈ smallerNeighbors G c u ∩ stage2Eliminated G w c 1 true,
            sparseSetCoreYOut G w c 1 true v := by
      calc
        (∑ v ∈ stage2Eliminated G w c 1 true,
            ∑ u ∈ virtualLarger G c v, virtualDual G w c 1 true s(some v, u))
          ≤ ∑ v ∈ stage2Eliminated G w c 1 true,
              (β : ℝ) * ∑ u ∈ X ∩ largerNeighbors G c v, sparseSetCoreYOut G w c 1 true v :=
            Finset.sum_le_sum hR2_each
        _ = (β : ℝ) * ∑ v ∈ stage2Eliminated G w c 1 true,
              ∑ u ∈ X,
                if u ∈ largerNeighbors G c v then sparseSetCoreYOut G w c 1 true v else 0 := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        _ = (β : ℝ) * ∑ u ∈ X,
              ∑ v ∈ stage2Eliminated G w c 1 true,
                if v ∈ smallerNeighbors G c u then sparseSetCoreYOut G w c 1 true v else 0 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            simp only [mem_largerNeighbors_iff_mem_smallerNeighbors]
        _ = (β : ℝ) * ∑ u ∈ X,
              ∑ v ∈ smallerNeighbors G c u ∩ stage2Eliminated G w c 1 true,
                sparseSetCoreYOut G w c 1 true v := by
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    calc
      (∑ v ∈ X, ∑ u ∈ virtualLarger G c v, virtualDual G w c 1 true s(some v, u)) +
          ∑ v ∈ stage2Eliminated G w c 1 true,
            ∑ u ∈ virtualLarger G c v, virtualDual G w c 1 true s(some v, u)
        ≤ (β : ℝ) * ∑ v ∈ X, sparseSetCoreLam G w c 1 true v +
          (β : ℝ) * ∑ u ∈ X,
            ∑ v ∈ smallerNeighbors G c u ∩ stage2Eliminated G w c 1 true,
              sparseSetCoreYOut G w c 1 true v := add_le_add hX_le hR2_sum
      _ = (β : ℝ) * ∑ v ∈ X,
            (sparseSetCoreLam G w c 1 true v +
              ∑ u ∈ smallerNeighbors G c v ∩ stage2Eliminated G w c 1 true,
                sparseSetCoreYOut G w c 1 true u) := by rw [← mul_add, ← Finset.sum_add_distrib]
      _ ≤ (β : ℝ) * weightSum w X := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (Nat.cast_nonneg β)
          rw [sparseSetLam_eq_sub_of_mem_selected G w c 1 true hv]
          have hsub :
              (∑ u ∈ smallerNeighbors G c v ∩ stage2Eliminated G w c 1 true,
                sparseSetCoreYOut G w c 1 true u) ≤
              ∑ u ∈ smallerNeighbors G c v, sparseSetCoreYOut G w c 1 true u :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun u _ _ =>
              sparseSetCoreYOut_nonneg G w c 1 true u
          linarith
  have hfeas := isFeasibleDual_virtualDual G w c 1 true hc.1 (Or.inl rfl)
  have hind : G.IsIndepSet (X : Set V) := by
    intro u hu v hv _ huv
    rcases lt_or_gt_of_ne (hc.1 u v huv) with hlt | hgt
    · have hmem := (mem_sparseSetCoreSet_iff G w c 1 true u).1 hu
      simp only [↓reduceIte] at hmem
      have hpos : 0 < (sparseSetCoreSet G w c 1 true ∩ largerNeighbors G c u).card :=
        Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨hv, mem_largerNeighbors.2 ⟨huv, hlt⟩⟩⟩
      have hLpos : 0 < (largerNeighbors G c u).card :=
        Finset.card_pos.2 ⟨v, mem_largerNeighbors.2 ⟨huv, hlt⟩⟩
      omega
    · have hmem := (mem_sparseSetCoreSet_iff G w c 1 true v).1 hv
      simp only [↓reduceIte] at hmem
      have hpos : 0 < (sparseSetCoreSet G w c 1 true ∩ largerNeighbors G c v).card :=
        Finset.card_pos.2 ⟨u, Finset.mem_inter.2 ⟨hu, mem_largerNeighbors.2 ⟨huv.symm, hgt⟩⟩⟩
      have hLpos : 0 < (largerNeighbors G c v).card :=
        Finset.card_pos.2 ⟨u, mem_largerNeighbors.2 ⟨huv.symm, hgt⟩⟩
      omega
  have hprop3 : weightSum w Finset.univ ≤ 2 * (β : ℝ) * weightSum w X := by
    have hV : weightSum w Finset.univ = ∑ a : Option V, virtualWeight w a := by
      rw [Fintype.sum_option]; simp [weightSum_eq_sum, virtualWeight]
    have hsum_ge : weightSum w Finset.univ ≤
        2 * dualObj (virtualGraph G c) (virtualDual G w c 1 true) := by
      rw [two_mul_dualObj, hV]
      exact Finset.sum_le_sum fun a _ => hfeas.2 a
    linarith
  exact ⟨protocolHasCongestBandwidth_betaApproxNoKnowledge k,
    ⟨hind, (optMWIS_virtualGraph_eq G w c).symm ▸ (optMWIS_le_dualObj hfeas).trans hdual_le⟩,
    hprop3⟩

end Analysis

/-! ### 4. Faster `2β²`-Approximation in `O(√k)` Rounds (Algorithm 2 & Lemma `lemma:trade-off`) -/

section TradeOff

/-- Ceiling square root `s = ⌊√(k - 1)⌋ + 1` satisfying `k ≤ s * s` for all `k ≥ 1` and
`s ≤ Nat.sqrt k + 1`. -/
@[expose] def ceilSqrt (k : ℕ) : ℕ :=
  if k = 0 then 1 else Nat.sqrt (k - 1) + 1

theorem ceilSqrt_pos (k : ℕ) : 0 < ceilSqrt k := by
  unfold ceilSqrt
  split_ifs <;> omega

theorem le_ceilSqrt_sq (k : ℕ) : k ≤ ceilSqrt k * ceilSqrt k := by
  unfold ceilSqrt
  split_ifs with hk
  · omega
  · have hlt := Nat.lt_succ_sqrt (k - 1)
    rw [Nat.succ_eq_add_one] at hlt
    omega

theorem ceilSqrt_le_sqrt_add_one (k : ℕ) : ceilSqrt k ≤ Nat.sqrt k + 1 := by
  unfold ceilSqrt
  split_ifs with hk
  · omega
  · exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.sub_le k 1)) 1

/-- High digit `c₁(v) = c(v) / ceilSqrt k ∈ Fin (ceilSqrt k)` in Algorithm 2 (`main.tex:433`). -/
@[expose] def splitColorHi {k : ℕ} (c : Fin k) : Fin (ceilSqrt k) :=
  ⟨c.1 / ceilSqrt k, (Nat.div_lt_iff_lt_mul (ceilSqrt_pos k)).2
    (lt_of_lt_of_le c.2 (le_ceilSqrt_sq k))⟩

/-- Low digit `c₂(v) = c(v) % ceilSqrt k ∈ Fin (ceilSqrt k)` in Algorithm 2 (`main.tex:433`). -/
@[expose] def splitColorLo {k : ℕ} (c : Fin k) : Fin (ceilSqrt k) :=
  ⟨c.1 % ceilSqrt k, Nat.mod_lt c.1 (ceilSqrt_pos k)⟩

theorem splitColor_reconstruct {k : ℕ} (c : Fin k) :
    ceilSqrt k * (splitColorHi c).1 + (splitColorLo c).1 = c.1 :=
  Nat.div_add_mod c.1 (ceilSqrt k)

/-- Round count of Algorithm 2 (`alg:trade-off-beta`): `2 * (2 * ceilSqrt k + 1) = O(√k)`. -/
@[expose] def tradeOffBetaRounds (k : ℕ) : ℕ :=
  sparseSetRounds (ceilSqrt k) + sparseSetRounds (ceilSqrt k)

theorem tradeOffBetaRounds_le (k : ℕ) :
    tradeOffBetaRounds k ≤ 4 * Nat.sqrt k + 6 := by
  rw [tradeOffBetaRounds, sparseSetRounds_eq]
  have := ceilSqrt_le_sqrt_add_one k
  omega

/-- Phase 1 of Algorithm 2: run `Sparse_Set(c₁, β)` on the `c₁`-bichromatic edges `G₁` while
carrying forward `(c₂, w)` for Phase 2. -/
@[expose] noncomputable def tradeOffPhase1 (k β : ℕ) :
    BroadcastProtocol (Fin k × ℝ)
      ((Fin (ceilSqrt k) × SparseSetState (ceilSqrt k)) × (Fin (ceilSqrt k) × ℝ))
      (Fin (ceilSqrt k) × SparseSetMsg (ceilSqrt k))
      (Bool × (Fin (ceilSqrt k) × ℝ)) where
  init inp :=
    let c₁ := splitColorHi inp.1
    let c₂ := splitColorLo inp.1
    let P₁ := onFilteredSubgraph (fun a b : Fin (ceilSqrt k) => decide (a ≠ b))
      (sparseSetProtocol (ceilSqrt k) β)
    (P₁.init (c₁, (c₁, inp.2)), (c₂, inp.2))
  send r s :=
    let P₁ := onFilteredSubgraph (fun a b : Fin (ceilSqrt k) => decide (a ≠ b))
      (sparseSetProtocol (ceilSqrt k) β)
    P₁.send r s.1
  recv r s msgs :=
    let P₁ := onFilteredSubgraph (fun a b : Fin (ceilSqrt k) => decide (a ≠ b))
      (sparseSetProtocol (ceilSqrt k) β)
    (P₁.recv r s.1 msgs, s.2)
  output s :=
    let P₁ := onFilteredSubgraph (fun a b : Fin (ceilSqrt k) => decide (a ≠ b))
      (sparseSetProtocol (ceilSqrt k) β)
    (P₁.output s.1, s.2)

/-- Synchronous CONGEST `BroadcastProtocol` for Algorithm 2 (`alg:trade-off-beta`,
`main.tex:429-439`): sequential composition of Phase 1 (`Sparse_Set(c₁, β)` on `G₁`) and Phase 2
(`Sparse_Set(c₂, β)` on `G(X)`). -/
@[expose] noncomputable def tradeOffBetaProtocol (k β : ℕ) :
    BroadcastProtocol (Fin k × ℝ)
      (((Fin (ceilSqrt k) × SparseSetState (ceilSqrt k)) × (Fin (ceilSqrt k) × ℝ)) ×
        (Bool × SparseSetState (ceilSqrt k)))
      ((Fin (ceilSqrt k) × SparseSetMsg (ceilSqrt k)) ⊕ Option (SparseSetMsg (ceilSqrt k)))
      Bool :=
  ((tradeOffPhase1 k β).seq (sparseSetRounds (ceilSqrt k))
    (onInducedSubgraph (sparseSetProtocol (ceilSqrt k) β))).mapOutput
      (fun out => out.1 && out.2)

theorem protocolHasCongestBandwidth_tradeOffBeta (k β : ℕ) :
    ProtocolHasCongestBandwidth (tradeOffBetaProtocol k β) 7 (max 4 (ceilSqrt k)) 1 := by
  have hmsg : HasCongestBandwidth (SparseSetMsg (ceilSqrt k)) 3 (max 4 (ceilSqrt k)) 1 :=
    hasCongestBandwidth_sparseSetMsg (ceilSqrt k)
  have h1 : HasCongestBandwidth (Fin (ceilSqrt k) × SparseSetMsg (ceilSqrt k))
      6 (max 4 (ceilSqrt k)) 1 := by
    have hprod := hasCongestBandwidth_prod (hasCongestBandwidth_fin (ceilSqrt k)) hmsg
    exact hasCongestBandwidth_mono hprod (by omega) (by omega) (by omega)
  have h2 : HasCongestBandwidth (Option (SparseSetMsg (ceilSqrt k)))
      4 (max 4 (ceilSqrt k)) 1 :=
    hasCongestBandwidth_option (by omega) hmsg
  have hsum := hasCongestBandwidth_sum h1 h2
  exact hasCongestBandwidth_mono hsum (by omega) (by omega) (by omega)

private theorem tradeOffPhase1_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k β : ℕ} (w : V → ℝ) (c : V → Fin k)
    (r : ℕ) (v : V) :
    let c₁ := fun u => splitColorHi (c u)
    let c₂ := fun u => splitColorLo (c u)
    let G₁ := edgeFilterSubgraph G c₁ (fun a b => decide (a ≠ b))
      (fun a b => by by_cases h : a = b <;> simp [h, ne_comm])
    (tradeOffPhase1 k β).run G (fun u => (c u, w u)) r v =
      ((sparseSetProtocol (ceilSqrt k) β).run G₁ (fun u => (c₁ u, w u)) r v, (c₂ v, w v)) := by
  intro c₁ c₂ G₁
  let P₁ := onFilteredSubgraph (fun a b : Fin (ceilSqrt k) => decide (a ≠ b))
    (sparseSetProtocol (ceilSqrt k) β)
  have hst : ∀ t u,
      (tradeOffPhase1 k β).state G (fun z => (c z, w z)) t u =
        (P₁.state G (fun z => (c₁ z, (c₁ z, w z))) t u, (c₂ u, w u)) := by
    intro t
    induction t with
    | zero => intro u; rfl
    | succ t ih =>
      intro u
      rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
      change (P₁.recv t ((tradeOffPhase1 k β).state G _ t u).1
        (((G.neighborFinset u).val.map fun z => P₁.send t ((tradeOffPhase1 k β).state G _ t z).1)),
        ((tradeOffPhase1 k β).state G _ t u).2) = _
      rw [ih u]
      congr 1
      congr 1
      exact Multiset.map_congr rfl fun z _ => by rw [ih z]
  change (P₁.output ((tradeOffPhase1 k β).state G _ r v).1,
    ((tradeOffPhase1 k β).state G _ r v).2) = _
  rw [hst r v]
  congr 1
  exact onFilteredSubgraph_run (sparseSetProtocol (ceilSqrt k) β) G c₁
    (fun a b => decide (a ≠ b)) (fun a b => by by_cases h : a = b <;> simp [h, ne_comm])
    (fun u => (c₁ u, w u)) r v

/-- **Lemma `lemma:trade-off`** (`main.tex:425-446`): given a `β`-bounded `k`-coloring
`c : V → Fin k` (`β > 0`), Algorithm 2 (`tradeOffBetaProtocol`) computes a `2 * β ^ 2`-approximation
for MWIS in `tradeOffBetaRounds k ≤ 4 * √k + 6 = O(√k)` synchronous CONGEST rounds. -/
theorem tradeOffBeta_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k β : ℕ} (hβ : 0 < β)
    (w : V → ℝ) (c : V → Fin k) (hc : IsBetaBoundedColoring G β c) :
    let X' := Finset.univ.filter fun v =>
      (tradeOffBetaProtocol k β).run G (fun u => (c u, w u)) (tradeOffBetaRounds k) v = true
    ProtocolHasCongestBandwidth (tradeOffBetaProtocol k β) 7 (max 4 (ceilSqrt k)) 1 ∧
    tradeOffBetaRounds k ≤ 4 * Nat.sqrt k + 6 ∧
    IsApproxMWIS G w (2 * (β : ℝ) ^ 2) X' := by
  intro X'
  let s := ceilSqrt k
  let c₁ : V → Fin s := fun u => splitColorHi (c u)
  let c₂ : V → Fin s := fun u => splitColorLo (c u)
  have hsym : ∀ a b : Fin s, decide (a ≠ b) = decide (b ≠ a) := fun a b => by
    by_cases h : a = b <;> simp [h, ne_comm]
  let G₁ := edgeFilterSubgraph G c₁ (fun a b => decide (a ≠ b)) hsym
  let X : Finset V := sparseSetSet G₁ w c₁ β
  -- Step 1: `c₁` is `β`-bounded on `G₁`.
  have hc₁ : IsBetaBoundedColoring G₁ β c₁ := by
    refine ⟨fun u v huv => of_decide_eq_true huv.2, fun v => ?_⟩
    have hsub : largerNeighbors G₁ c₁ v ⊆ largerNeighbors G c v := by
      intro u hu
      obtain ⟨huv, hlt⟩ := mem_largerNeighbors.1 hu
      refine mem_largerNeighbors.2 ⟨huv.1, ?_⟩
      have h1 : (c₁ v).1 + 1 ≤ (c₁ u).1 := hlt
      have h2 := splitColor_reconstruct (c v)
      have h3 := splitColor_reconstruct (c u)
      have h4 : (splitColorLo (c v)).1 < s := (splitColorLo (c v)).2
      change (c v).1 < (c u).1
      nlinarith
    exact (Finset.card_le_card hsub).trans (hc.2 v)
  have hphase1 := betaApprox_spec G₁ w c₁ hβ hc₁
  have hX_indG₁ : G₁.IsIndepSet (X : Set V) := hphase1.2.1.1
  have hG₁_le : G₁ ≤ G := fun _ _ h => h.1
  have hX_opt : optMWIS G w ≤ (β : ℝ) * weightSum w X :=
    (optMWIS_anti hG₁_le w).trans hphase1.2.1.2
  -- Step 2: `c₂` is `β`-bounded on `G(X)`.
  let GX := G.induce (X : Set V)
  let c₂X : ↥(X : Set V) → Fin s := fun v => c₂ v.1
  let wX : ↥(X : Set V) → ℝ := fun v => w v.1
  have hc₁_eq_on_GX : ∀ u v : ↥(X : Set V), GX.Adj u v → c₁ u.1 = c₁ v.1 := by
    intro u v huv
    by_contra hne
    exact hX_indG₁ u.2 v.2 (fun h => huv.ne (Subtype.ext h)) ⟨huv, decide_eq_true hne⟩
  have hc₂ : IsBetaBoundedColoring GX β c₂X := by
    refine ⟨fun u v huv heq => ?_, fun v => ?_⟩
    · have h1 := hc₁_eq_on_GX u v huv
      have hce : (c u.1).1 = (c v.1).1 := by
        rw [← splitColor_reconstruct (c u.1), ← splitColor_reconstruct (c v.1)]
        have h1' : (splitColorHi (c u.1)).1 = (splitColorHi (c v.1)).1 := congrArg Fin.val h1
        have h2' : (splitColorLo (c u.1)).1 = (splitColorLo (c v.1)).1 := congrArg Fin.val heq
        rw [h1', h2']
      exact hc.1 u.1 v.1 huv (Fin.ext hce)
    · let emb : ↥(X : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : (largerNeighbors GX c₂X v).map emb ⊆ largerNeighbors G c v.1 := by
        intro u hu
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hu
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨huv, hlt⟩ := mem_largerNeighbors.1 hu'
        have h1 := hc₁_eq_on_GX v u' huv
        refine mem_largerNeighbors.2 ⟨huv, ?_⟩
        change (c v.1).1 < (c u'.1).1
        rw [← splitColor_reconstruct (c v.1), ← splitColor_reconstruct (c u'.1)]
        have h1' : (splitColorHi (c v.1)).1 = (splitColorHi (c u'.1)).1 := congrArg Fin.val h1
        have hlt' : (splitColorLo (c v.1)).1 < (splitColorLo (c u'.1)).1 := hlt
        rw [h1']
        omega
      rw [← Finset.card_map emb]
      exact (Finset.card_le_card hsub).trans (hc.2 v.1)
  have hphase2 := betaApprox_spec GX wX c₂X hβ hc₂
  let X'sub : Finset ↥(X : Set V) := sparseSetSet GX wX c₂X β
  -- Step 3: Identify `X'` with the image of `X'sub` under `Subtype.val`.
  have hrun_eq : ∀ v : V,
      (tradeOffBetaProtocol k β).run G (fun u => (c u, w u)) (tradeOffBetaRounds k) v = true ↔
        ∃ hv : v ∈ X, ⟨v, hv⟩ ∈ X'sub := by
    intro v
    have hseq :
        (tradeOffBetaProtocol k β).run G (fun u => (c u, w u)) (tradeOffBetaRounds k) v =
          let p := (onInducedSubgraph (sparseSetProtocol s β)).run G
            ((tradeOffPhase1 k β).run G (fun u => (c u, w u)) (sparseSetRounds s))
            (sparseSetRounds s) v
          p.1 && p.2 := by
      rw [tradeOffBetaProtocol, BroadcastProtocol.mapOutput_run, tradeOffBetaRounds,
        BroadcastProtocol.seq_run]
    have hinp : (tradeOffPhase1 k β).run G (fun u => (c u, w u)) (sparseSetRounds s) =
        fun u => (decide (u ∈ X), (c₂ u, w u)) := by
      funext u
      rw [tradeOffPhase1_run]
      congr 1
      by_cases hu : (sparseSetProtocol s β).run G₁ (fun z => (c₁ z, w z)) (sparseSetRounds s) u =
          true
      · have huX : u ∈ X := (mem_sparseSetCoreSet_run_iff G₁ w c₁ β false u).2 hu
        rw [decide_eq_true huX]
        exact hu
      · have huX : u ∉ X := mt (mem_sparseSetCoreSet_run_iff G₁ w c₁ β false u).1 hu
        rw [decide_eq_false huX]
        exact Bool.eq_false_iff.2 hu
    rw [hseq, hinp]
    dsimp only
    by_cases hv : v ∈ X
    · have h := onInducedSubgraph_run (sparseSetProtocol s β) G X (fun u => (c₂ u, w u))
        (sparseSetRounds s) ⟨v, hv⟩
      rw [h]
      simp only [Bool.true_and]
      constructor
      · intro htrue
        exact ⟨hv, (mem_sparseSetCoreSet_run_iff GX wX c₂X β false ⟨v, hv⟩).2 htrue⟩
      · rintro ⟨_, hmem⟩
        exact (mem_sparseSetCoreSet_run_iff GX wX c₂X β false ⟨v, hv⟩).1 hmem
    · have hst := (onInducedSubgraph_state (sparseSetProtocol s β) G X (fun u => (c₂ u, w u))
        (sparseSetRounds s)).1 v
      have h1 : ((onInducedSubgraph (sparseSetProtocol s β)).run G
          (fun u => (decide (u ∈ X), (c₂ u, w u))) (sparseSetRounds s) v).1 = false := by
        change ((onInducedSubgraph (sparseSetProtocol s β)).state G _ _ v).1 = false
        rw [hst, decide_eq_false hv]
      simp [h1, hv]
  have hX'_ind : G.IsIndepSet (X' : Set V) := by
    intro u hu v hv hne huv
    obtain ⟨huX, hu'⟩ := (hrun_eq u).1 (Finset.mem_filter.1 hu).2
    obtain ⟨hvX, hv'⟩ := (hrun_eq v).1 (Finset.mem_filter.1 hv).2
    exact hphase2.2.1.1 hu' hv' (fun h => hne (congrArg Subtype.val h)) huv
  have hwt_X' : weightSum w X' = weightSum wX X'sub := by
    let emb : ↥(X : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : X' = X'sub.map emb := by
      ext v
      simp only [X', Finset.mem_filter, Finset.mem_univ, true_and, hrun_eq, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩, fun ⟨⟨_, hv⟩, h, hEq⟩ => ⟨hEq ▸ hv, hEq ▸ h⟩⟩
    rw [heq, weightSum_map]
    rfl
  have hwt_X : weightSum w X = weightSum wX Finset.univ :=
    weightSum_coe_sort w X
  have hratio : optMWIS G w ≤ 2 * (β : ℝ) ^ 2 * weightSum w X' := by
    have h2 : weightSum w X ≤ 2 * (β : ℝ) * weightSum w X' := by
      rw [hwt_X, hwt_X']
      exact hphase2.2.2
    have hβ_nn : (0 : ℝ) ≤ (β : ℝ) := Nat.cast_nonneg β
    calc
      optMWIS G w ≤ (β : ℝ) * weightSum w X := hX_opt
      _ ≤ (β : ℝ) * (2 * (β : ℝ) * weightSum w X') := mul_le_mul_of_nonneg_left h2 hβ_nn
      _ = 2 * (β : ℝ) ^ 2 * weightSum w X' := by ring
  exact ⟨protocolHasCongestBandwidth_tradeOffBeta k β, tradeOffBetaRounds_le k,
    ⟨hX'_ind, hratio⟩⟩

end TradeOff


end Papers.arxiv_2402_09011

