module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Edmonds's Primal-Dual Theorem for Minimum-Cost Out-Arborescences

Proves Edmonds's (1967) primal-dual optimality theorem for minimum-cost `r`-out-arborescences
with nonnegative arc costs (`Edm67`, cited at `main.tex:228`) by cycle contraction, together with
single-root weak duality and parent-digraph cost evaluation helpers used to prove Lemma 2
(`lem:mcdsf`).

## Main results

- `weak_duality_single_root`: weak duality between the single-root bidirected cut polyhedron and
  laminar/subset dual packings.
- `digraphArcCost_outParentDigraph`: exact cost formula for `Digraph.outParentDigraph`.
- `edmonds_outArborescence_primal_dual`: Edmonds's primal-dual theorem on any finite type `V`.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section PrimalDualHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weak duality for the single-root bidirected cut LP. -/
theorem weak_duality_single_root {D : Digraph V} {r : V} {c : V → V → ℝ}
    {x : V × V → ℝ} (hx : x ∈ bidirectedCutPolyhedron D {r})
    {y : Finset V → ℝ} (hy_nonneg : ∀ U, 0 ≤ y U)
    (hy_supp : ∀ U, y U ≠ 0 → U.Nonempty ∧ r ∉ U)
    (hy_feas : ∀ u v, D.Adj u v →
      (∑ U ∈ (Finset.univ : Finset (Finset V)).filter (fun U ↦ u ∉ U ∧ v ∈ U), y U) ≤ c u v) :
    (∑ U : Finset V, y U) ≤ arcVecCost D c x := by
  classical
  rw [mem_bidirectedCutPolyhedron] at hx
  have h1 : (∑ U : Finset V, y U) ≤ ∑ U : Finset V, y U * inCutSum D x U := by
    refine Finset.sum_le_sum fun U _ ↦ ?_
    by_cases h0 : y U = 0
    · simp [h0]
    · obtain ⟨hne, hrU⟩ := hy_supp U h0
      have hdisj : Disjoint U {r} := Finset.disjoint_singleton_right.2 hrU
      have hcut := hx.2.2 U hne hdisj
      nlinarith [hy_nonneg U]
  have h2 : (∑ U : Finset V, y U * inCutSum D x U) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2),
        (∑ U ∈ (Finset.univ : Finset (Finset V)).filter (fun U ↦ p.1 ∉ U ∧ p.2 ∈ U), y U) *
          x p := by
    calc
      ∑ U : Finset V, y U * inCutSum D x U
        = ∑ U : Finset V, ∑ p : V × V,
            if D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U then y U * x p else 0 := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [inCutSum_eq_sum, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ p : V × V, ∑ U : Finset V,
            if D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U then y U * x p else 0 := Finset.sum_comm
      _ = ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2),
            (∑ U ∈ (Finset.univ : Finset (Finset V)).filter (fun U ↦ p.1 ∉ U ∧ p.2 ∈ U), y U) *
              x p := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hD : D.Adj p.1 p.2
          · simp only [hD, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun U _ ↦ ?_
            simp
          · simp [hD]
  have h3 :
      (∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2),
        (∑ U ∈ (Finset.univ : Finset (Finset V)).filter (fun U ↦ p.1 ∉ U ∧ p.2 ∈ U), y U) * x p)
      ≤ arcVecCost D c x := by
    rw [arcVecCost_eq_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hD : D.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
    exact mul_le_mul_of_nonneg_right (hy_feas p.1 p.2 hD) (hx.1 p)
  exact h1.trans (h2.le.trans h3)

/-- Arc cost of `Digraph.outParentDigraph r p` equals `∑ v ≠ r, c (p v) v`. -/
theorem digraphArcCost_outParentDigraph (r : V) (p : V → V) (c : V → V → ℝ) :
    digraphArcCost c (Digraph.outParentDigraph r p) =
      ∑ v ∈ (Finset.univ : Finset V).erase r, c (p v) v := by
  classical
  rw [digraphArcCost_eq_sum]
  refine Finset.sum_bij (fun e _ ↦ e.2) ?_ ?_ ?_ ?_
  · intro e he
    have hadj : e.2 ≠ r ∧ p e.2 = e.1 :=
      Digraph.outParentDigraph_adj.1 (Finset.mem_filter.1 he).2
    exact Finset.mem_erase.2 ⟨hadj.1, Finset.mem_univ _⟩
  · intro e₁ he₁ e₂ he₂ h2
    have h1 := Digraph.outParentDigraph_adj.1 (Finset.mem_filter.1 he₁).2
    have h2' := Digraph.outParentDigraph_adj.1 (Finset.mem_filter.1 he₂).2
    exact Prod.ext (by rw [← h1.2, ← h2'.2, h2]) h2
  · intro v hv
    have hvr : v ≠ r := (Finset.mem_erase.1 hv).1
    refine ⟨(p v, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Digraph.outParentDigraph_adj.2 ⟨hvr, rfl⟩
  · intro e he
    have h1 := Digraph.outParentDigraph_adj.1 (Finset.mem_filter.1 he).2
    rw [h1.2]

end PrimalDualHelpers

section CycleHelpers

/-- If `p : V → V` has no non-root fixed points and some vertex never reaches `r`, then there is a
cycle `C ⊆ V \ {r}` of size at least `2` closed under `p` and strongly connected. -/
private theorem exists_cycle_of_not_reach_root {V : Type*} [Finite V] {r : V} {p : V → V}
    (hno_fix : ∀ v, v ≠ r → p v ≠ v) {v₀ : V} (hnr : ∀ k : ℕ, p^[k] v₀ ≠ r) :
    ∃ C : Finset V, C.Nonempty ∧ r ∉ C ∧ 2 ≤ C.card ∧
      (∀ v ∈ C, p v ∈ C) ∧ ∀ u ∈ C, ∀ v ∈ C, ∃ k : ℕ, p^[k] u = v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hnot_inj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) ↦ p^[i.1] v₀) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm
      (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hij_ne.symm))
  let L : ℕ := j.1 - i.1
  have hL_pos : 0 < L := Nat.sub_pos_of_lt hlt
  let x₀ : V := p^[i.1] v₀
  have hper : p^[L] x₀ = x₀ := by
    change p^[j.1 - i.1] (p^[i.1] v₀) = p^[i.1] v₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact hij_eq.symm
  have hper_mod : ∀ m : ℕ, p^[m] x₀ = p^[m % L] x₀ := by
    intro m
    have hdiv : m = L * (m / L) + m % L := (Nat.div_add_mod m L).symm
    have hmul : ∀ q : ℕ, p^[L * q] x₀ = x₀ := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul]
  let C : Finset V := (Finset.range L).image (fun k ↦ p^[k] x₀)
  have hx₀C : x₀ ∈ C := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hL_pos, rfl⟩
  have hclosed : ∀ v ∈ C, p v ∈ C := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hv
    have h1 : p (p^[k] x₀) = p^[k + 1] x₀ := (Function.iterate_succ_apply' p k x₀).symm
    rw [h1, hper_mod (k + 1)]
    exact Finset.mem_image.2 ⟨(k + 1) % L, Finset.mem_range.2 (Nat.mod_lt _ hL_pos), rfl⟩
  have hrC : r ∉ C := by
    intro hr_mem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hr_mem
    have : p^[k + i.1] v₀ = r := by
      rw [Function.iterate_add_apply]; exact hk
    exact hnr (k + i.1) this
  have hcard : 2 ≤ C.card := by
    have hpx₀C : p x₀ ∈ C := hclosed x₀ hx₀C
    have hx₀_ne_r : x₀ ≠ r := fun h ↦ hrC (h ▸ hx₀C)
    have hne : p x₀ ≠ x₀ := hno_fix x₀ hx₀_ne_r
    have hsub : ({x₀, p x₀} : Finset V) ⊆ C := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx₀C
      · exact hpx₀C
    have h2 : ({x₀, p x₀} : Finset V).card = 2 := Finset.card_pair hne.symm
    exact h2 ▸ Finset.card_le_card hsub
  have hconn : ∀ u ∈ C, ∀ v ∈ C, ∃ k : ℕ, p^[k] u = v := by
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_range] at ha hb
    by_cases hab : a ≤ b
    · refine ⟨b - a, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
    · refine ⟨L + b - a, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [add_comm L b, Function.iterate_add_apply, hper]
  exact ⟨C, ⟨x₀, hx₀C⟩, hrC, hcard, hclosed, hconn⟩

/-- Every non-root vertex reachable from `r` has an entering non-loop arc in `D`. -/
private theorem exists_in_arc_of_reachable {V : Type*} {D : Digraph V} {r v : V}
    (hvr : v ≠ r) (hr : Relation.ReflTransGen D.Adj r v) : ∃ u : V, D.Adj u v ∧ u ≠ v := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hvr rfl).elim
  | @head a b hab hbv ih =>
    by_cases hbv_eq : v = b
    · subst hbv_eq
      exact ⟨a, hab, fun h ↦ hvr (h ▸ rfl)⟩
    · exact ih hbv_eq

end CycleHelpers

section EdmondsInduction

/-- Edmonds's (1967) primal-dual theorem on `Fin n`: if every vertex is reachable from `r` in `D`
and `c ≥ 0`, there exist an `r`-out-arborescence `T ≤ D` and a dual packing `y ≥ 0` on nonempty
subsets `U ⊆ Fin n \ {r}` with `∑_{U : (u,v) ∈ δ^{in}(U)} y U ≤ c u v` and
`digraphArcCost c T = ∑ U, y U`. -/
private theorem edmonds_fin :
    ∀ (n : ℕ) (D : Digraph (Fin n)) (r : Fin n) (c : Fin n → Fin n → ℝ),
      (∀ u v, 0 ≤ c u v) → (∀ v, Relation.ReflTransGen D.Adj r v) →
      ∃ (T : Digraph (Fin n)) (y : Finset (Fin n) → ℝ),
        T ≤ D ∧ T.IsOutArborescence r ∧
        (∀ U, 0 ≤ y U) ∧ (∀ U, y U ≠ 0 → U.Nonempty ∧ r ∉ U) ∧
        (∀ u v, D.Adj u v →
          (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧ v ∈ U), y U)
            ≤ c u v) ∧
        digraphArcCost c T = ∑ U : Finset (Fin n), y U := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D r c hc hreach
    classical
    -- Step 1: For each `v ≠ r`, pick a minimum-cost entering arc `(p v, v)` with `p v ≠ v`.
    have hex_min : ∀ v : Fin n, v ≠ r →
        ∃ u : Fin n, D.Adj u v ∧ u ≠ v ∧ ∀ w, D.Adj w v → w ≠ v → c u v ≤ c w v := by
      intro v hvr
      let inV : Finset (Fin n) := Finset.univ.filter fun u ↦ D.Adj u v ∧ u ≠ v
      obtain ⟨u₀, hu₀D, hu₀ne⟩ := exists_in_arc_of_reachable hvr (hreach v)
      have hne : inV.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀D, hu₀ne⟩⟩
      obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image inV (fun u ↦ c u v) hne
      have hu_prop := (Finset.mem_filter.1 hu_mem).2
      exact ⟨u, hu_prop.1, hu_prop.2, fun w hwD hwne ↦
        hu_min w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwD, hwne⟩)⟩
    let p : Fin n → Fin n := fun v ↦
      if h : v = r then r else (hex_min v h).choose
    have hp_r : p r = r := by simp [p]
    have hp_spec : ∀ v, v ≠ r →
        D.Adj (p v) v ∧ p v ≠ v ∧ ∀ w, D.Adj w v → w ≠ v → c (p v) v ≤ c w v := by
      intro v hvr
      have hpv : p v = (hex_min v hvr).choose := by simp [p, hvr]
      rw [hpv]
      exact (hex_min v hvr).choose_spec
    let ySing : Fin n → ℝ := fun v ↦ if v = r then 0 else c (p v) v
    have hySing_nonneg : ∀ v, 0 ≤ ySing v := by
      intro v; dsimp [ySing]; split_ifs
      · exact le_rfl
      · exact hc _ _
    let c' : Fin n → Fin n → ℝ := fun u v ↦ c u v - ySing v
    have hc'_nonneg : ∀ u v, D.Adj u v → u ≠ v → 0 ≤ c' u v := by
      intro u v huv huvne
      dsimp [c', ySing]
      split_ifs with hvr
      · linarith [hc u v]
      · linarith [(hp_spec v hvr).2.2 u huv huvne]
    have hc'_parent : ∀ v, v ≠ r → c' (p v) v = 0 := by
      intro v hvr; simp [c', ySing, hvr]
    -- Step 2: Either `p` has no cycle (base case) or `p` has a cycle `C ⊆ V \ {r}` of size ≥ 2.
    by_cases hacyc : ∀ v : Fin n, ∃ k : ℕ, p^[k] v = r
    · -- Case A: `outParentDigraph r p` is already an `r`-out-arborescence!
      refine ⟨Digraph.outParentDigraph r p,
        fun U ↦ if h : ∃ v, v ≠ r ∧ U = {v} then ySing h.choose else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u v huv
        obtain ⟨hvr, rfl⟩ := Digraph.outParentDigraph_adj.1 huv
        exact (hp_spec v hvr).1
      · exact Digraph.isOutArborescence_outParentDigraph_iff.2 hacyc
      · intro U
        dsimp only
        split_ifs with h
        · exact hySing_nonneg _
        · exact le_rfl
      · intro U hne
        dsimp only at hne
        split_ifs at hne with h
        · obtain ⟨hvr, hUeq⟩ := h.choose_spec
          rw [hUeq]
          exact ⟨Finset.singleton_nonempty _, by simp [Ne.symm hvr]⟩
        · exact (hne rfl).elim
      · intro u v huv
        by_cases hvu : u = v
        · subst hvu
          have hempty : (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧
            u ∈ U) = ∅ := by
            ext U; simp
          rw [hempty, Finset.sum_empty]
          exact hc u u
        · by_cases hvr : v = r
          · subst v
            have hzero : ∀ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                (fun U ↦ u ∉ U ∧ r ∈ U),
                (if h : ∃ v, v ≠ r ∧ U = {v} then ySing h.choose else 0) = 0 := by
              intro U hU
              have hrU : r ∈ U := (Finset.mem_filter.1 hU).2.2
              split_ifs with h
              · obtain ⟨hv_ne, hUeq⟩ := h.choose_spec
                rw [hUeq, Finset.mem_singleton] at hrU
                exact (hv_ne hrU.symm).elim
              · rfl
            rw [Finset.sum_eq_zero hzero]
            exact hc u r
          · have hsub :
                (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧ v ∈ U),
                  if h : ∃ w, w ≠ r ∧ U = {w} then ySing h.choose else 0) = ySing v := by
              have hmem : ({v} : Finset (Fin n)) ∈
                  (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧ v ∈ U) := by
                simp [hvu]
              rw [Finset.sum_eq_single {v}]
              · have hex : ∃ w, w ≠ r ∧ ({v} : Finset (Fin n)) = {w} := ⟨v, hvr, rfl⟩
                simp only [hex, ↓reduceDIte]
                have hweq : hex.choose = v := by
                  have h1 := hex.choose_spec.2
                  simpa using (Finset.singleton_injective h1).symm
                rw [hweq]
              · intro U hU hUne
                split_ifs with h
                · obtain ⟨_, hUeq⟩ := h.choose_spec
                  have hvU : v ∈ U := (Finset.mem_filter.1 hU).2.2
                  rw [hUeq, Finset.mem_singleton] at hvU
                  subst hvU
                  exact (hUne hUeq).elim
                · rfl
              · intro hnot; exact (hnot hmem).elim
            rw [hsub]
            simp only [ySing, hvr, ↓reduceIte]
            exact (hp_spec v hvr).2.2 u huv hvu
      · rw [digraphArcCost_outParentDigraph]
        symm
        have hbij : (∑ U : Finset (Fin n),
              if h : ∃ v, v ≠ r ∧ U = {v} then ySing h.choose else 0) =
            ∑ v ∈ (Finset.univ : Finset (Fin n)).erase r, c (p v) v := by
          rw [← Finset.sum_subset (Finset.subset_univ
            (((Finset.univ : Finset (Fin n)).erase r).image fun v ↦ ({v} : Finset (Fin n))))]
          · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hvr : v ≠ r := (Finset.mem_erase.1 hv).1
            have hex : ∃ w, w ≠ r ∧ ({v} : Finset (Fin n)) = {w} := ⟨v, hvr, rfl⟩
            simp only [hex, ↓reduceDIte]
            have hweq : hex.choose = v := (Finset.singleton_injective hex.choose_spec.2).symm
            rw [hweq]
            simp [ySing, hvr]
          · intro U _ hnot
            split_ifs with h
            · obtain ⟨hvr, hUeq⟩ := h.choose_spec
              exfalso
              apply hnot
              exact Finset.mem_image.2 ⟨h.choose, Finset.mem_erase.2 ⟨hvr, Finset.mem_univ _⟩,
                hUeq.symm⟩
            · rfl
        exact hbij
    · -- Case B: `p` has a cycle `C ⊆ Fin n \ {r}` with `2 ≤ C.card`! Contract `C`!
      push Not at hacyc
      obtain ⟨v₀, hv₀⟩ := hacyc
      obtain ⟨C, hCne, hrC, hCcard, hCclosed, hCconn⟩ :=
        exists_cycle_of_not_reach_root (fun v hvr ↦ (hp_spec v hvr).2.1) hv₀
      -- Quotient type `W := Option {v : Fin n // v ∉ C}` with `card W < n`.
      let W := Option {v : Fin n // v ∉ C}
      have hcardW : Fintype.card W < n := by
        have h1 : Fintype.card W = Fintype.card {v : Fin n // v ∉ C} + 1 := Fintype.card_option
        have h2 : Fintype.card {v : Fin n // v ∉ C} = n - C.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin]
          have : Fintype.card {v : Fin n // v ∈ C} = C.card := Fintype.card_coe C
          rw [this]
        have hCle : C.card ≤ n := by
          have := Finset.card_le_univ C
          simpa using this
        omega
      let m := Fintype.card W
      let eW : W ≃ Fin m := Fintype.equivFin W
      let qW : Fin n → W := fun v ↦ if hv : v ∈ C then none else some ⟨v, hv⟩
      let q : Fin n → Fin m := fun v ↦ eW (qW v)
      have hq_surj : Function.Surjective q := by
        intro y
        cases hy : eW.symm y with
        | none =>
          obtain ⟨x₀, hx₀⟩ := hCne
          refine ⟨x₀, ?_⟩
          simp [q, qW, hx₀, ← hy]
        | some v =>
          refine ⟨v.1, ?_⟩
          simp [q, qW, v.2, ← hy]
      have hq_eq_iff : ∀ u v : Fin n, q u = q v ↔ (u ∈ C ∧ v ∈ C) ∨ u = v := by
        intro u v
        simp only [q, Equiv.apply_eq_iff_eq, qW]
        by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
        · simp [hu, hv]
        · simp only [hu, hv, ↓reduceDIte, and_false, false_or, reduceCtorEq, false_iff]
          rintro rfl; exact hv hu
        · simp only [hu, hv, ↓reduceDIte, false_and, false_or, reduceCtorEq, false_iff]
          rintro rfl; exact hu hv
        · simp only [hu, hv, ↓reduceDIte, false_and, false_or]
          exact ⟨fun h ↦ congrArg Subtype.val (Option.some.inj h), fun h ↦ by subst h; rfl⟩
      have hq_ne_of_in_out : ∀ {u v : Fin n}, u ∈ C → v ∉ C → q u ≠ q v := by
        intro u v hu hv heq
        rcases (hq_eq_iff u v).1 heq with ⟨_, hv'⟩ | rfl
        · exact hv hv'
        · exact hv hu
      -- Contracted digraph `D_q` on `Fin m` and contracted costs `c_q`.
      let Dq : Digraph (Fin m) :=
        { Adj := fun a b ↦ a ≠ b ∧ ∃ u v : Fin n, q u = a ∧ q v = b ∧ D.Adj u v }
      have hex_arc : ∀ a b : Fin m, Dq.Adj a b →
          ∃ p₀ : Fin n × Fin n, q p₀.1 = a ∧ q p₀.2 = b ∧ D.Adj p₀.1 p₀.2 ∧
            ∀ u v, q u = a → q v = b → D.Adj u v → c' p₀.1 p₀.2 ≤ c' u v := by
        intro a b hab
        let arcs : Finset (Fin n × Fin n) :=
          Finset.univ.filter fun e ↦ q e.1 = a ∧ q e.2 = b ∧ D.Adj e.1 e.2
        obtain ⟨u₀, v₀, hu₀, hv₀, hD₀⟩ := hab.2
        have hne : arcs.Nonempty :=
          ⟨(u₀, v₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀, hv₀, hD₀⟩⟩
        obtain ⟨e₀, he₀, he₀min⟩ := Finset.exists_min_image arcs (fun e ↦ c' e.1 e.2) hne
        have hp := (Finset.mem_filter.1 he₀).2
        exact ⟨e₀, hp.1, hp.2.1, hp.2.2, fun u v hu hv hD ↦
          he₀min (u, v) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hv, hD⟩)⟩
      let cq : Fin m → Fin m → ℝ := fun a b ↦
        if h : Dq.Adj a b then c' (hex_arc a b h).choose.1 (hex_arc a b h).choose.2 else 0
      have hcq_nonneg : ∀ a b, 0 ≤ cq a b := by
        intro a b; dsimp [cq]
        split_ifs with h
        · have hs := (hex_arc a b h).choose_spec
          have hne : (hex_arc a b h).choose.1 ≠ (hex_arc a b h).choose.2 := fun heq ↦
            h.1 (hs.1.symm.trans ((congrArg q heq).trans hs.2.1))
          exact hc'_nonneg _ _ hs.2.2.1 hne
        · exact le_rfl
      have hcq_le : ∀ u v : Fin n, D.Adj u v → q u ≠ q v → cq (q u) (q v) ≤ c' u v := by
        intro u v huv hne
        have hDq : Dq.Adj (q u) (q v) := ⟨hne, u, v, rfl, rfl, huv⟩
        simp only [cq, hDq, ↓reduceDIte]
        exact (hex_arc (q u) (q v) hDq).choose_spec.2.2.2 u v rfl rfl huv
      -- Every vertex of `Fin m` is reachable from `q r` in `Dq`.
      have hreach_q : ∀ a : Fin m, Relation.ReflTransGen Dq.Adj (q r) a := by
        intro a
        obtain ⟨v, rfl⟩ := hq_surj a
        have hv := hreach v
        induction hv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hxy ihw =>
          by_cases hqxy : q x = q y
          · rwa [← hqxy]
          · exact ihw.tail ⟨hqxy, x, y, rfl, rfl, hxy⟩
      -- Apply IH to `(m, Dq, q r, cq)`!
      obtain ⟨Tq, yq, hTq_le, hTq_arb, hyq_nonneg, hyq_supp, hyq_feas, hTq_cost⟩ :=
        ih m hcardW Dq (q r) cq hcq_nonneg hreach_q
      obtain ⟨pq, hpq_r, hpq_eq⟩ := hTq_arb.exists_outParentDigraph_eq
      have hpq_reach : ∀ a : Fin m, ∃ k : ℕ, pq^[k] a = q r :=
        Digraph.isOutArborescence_outParentDigraph_iff.1 (hpq_eq.symm ▸ hTq_arb)
      have hpq_adj : ∀ a : Fin m, a ≠ q r → Dq.Adj (pq a) a := by
        intro a har
        have h1 : Tq.Adj (pq a) a := by
          rw [← hpq_eq]
          exact Digraph.outParentDigraph_adj.2 ⟨har, rfl⟩
        exact hTq_le h1
      -- Pick the entering arc `(uStar, wStar)` for the contracted cycle node `cNode := eW none`.
      let cNode : Fin m := eW none
      have hcNode_ne_r : cNode ≠ q r := by
        intro h
        have h1 : (none : W) = qW r := eW.injective h
        simp [qW, hrC] at h1
      have h_cNode_adj : Dq.Adj (pq cNode) cNode := hpq_adj cNode hcNode_ne_r
      let eStar := (hex_arc (pq cNode) cNode h_cNode_adj).choose
      have heStar := (hex_arc (pq cNode) cNode h_cNode_adj).choose_spec
      have hwStar_C : eStar.2 ∈ C := by
        have h1 : qW eStar.2 = none := eW.injective heStar.2.1
        by_contra hnot
        simp [qW, hnot] at h1
      have huStar_notC : eStar.1 ∉ C := by
        intro huC
        have h1 : q eStar.1 = cNode := by simp [q, qW, huC, cNode]
        exact h_cNode_adj.1 (heStar.1.symm.trans h1)
      -- Define uncontracted parent function `P : Fin n → Fin n`.
      let P : Fin n → Fin n := fun v ↦
        if hvr : v = r then r
        else if hvC : v ∈ C then
          if v = eStar.2 then eStar.1 else p v
        else
          have hqv_ne : q v ≠ q r := by
            intro heq
            rcases (hq_eq_iff v r).1 heq with ⟨hv', _⟩ | hvr'
            · exact hvC hv'
            · exact hvr hvr'
          (hex_arc (pq (q v)) (q v) (hpq_adj (q v) hqv_ne)).choose.1
      have hP_r : P r = r := by simp [P]
      have hP_outside : ∀ v : Fin n, v ≠ r → v ∉ C →
          D.Adj (P v) v ∧ q (P v) = pq (q v) ∧ c' (P v) v = cq (pq (q v)) (q v) := by
        intro v hvr hvC
        have hqv_ne : q v ≠ q r := by
          intro heq
          rcases (hq_eq_iff v r).1 heq with ⟨hv', _⟩ | hvr'
          · exact hvC hv'
          · exact hvr hvr'
        have hspec := (hex_arc (pq (q v)) (q v) (hpq_adj (q v) hqv_ne)).choose_spec
        have hPv : P v = (hex_arc (pq (q v)) (q v) (hpq_adj (q v) hqv_ne)).choose.1 := by
          simp [P, hvr, hvC]
        have hv_eq : (hex_arc (pq (q v)) (q v) (hpq_adj (q v) hqv_ne)).choose.2 = v := by
          rcases (hq_eq_iff _ v).1 hspec.2.1 with ⟨_, hv'⟩ | h
          · exact (hvC hv').elim
          · exact h
        refine ⟨?_, ?_, ?_⟩
        · have hD := hspec.2.2.1
          rw [hv_eq] at hD
          rw [hPv]
          exact hD
        · rw [hPv]; exact hspec.1
        · simp only [cq, hpq_adj (q v) hqv_ne, ↓reduceDIte, hPv, hv_eq]
      -- Check `T := outParentDigraph r P` satisfies `T ≤ D` and `T.IsOutArborescence r`.
      have hT_le : Digraph.outParentDigraph r P ≤ D := by
        intro u v huv
        obtain ⟨hvr, rfl⟩ := Digraph.outParentDigraph_adj.1 huv
        by_cases hvC : v ∈ C
        · by_cases hvw : v = eStar.2
          · subst hvw
            have hPv : P eStar.2 = eStar.1 := by simp [P, hvr, hvC]
            rw [hPv]; exact heStar.2.2.1
          · have hPv : P v = p v := by simp [P, hvr, hvC, hvw]
            rw [hPv]; exact (hp_spec v hvr).1
        · exact (hP_outside v hvr hvC).1
      -- Show every vertex reaches `r` under iterates of `P`, by induction on steps in `pq`!
      have hP_cycle_to_wStar : ∀ v ∈ C, ∃ k : ℕ, P^[k] v = eStar.2 := by
        intro v hvC
        obtain ⟨k, hk⟩ := hCconn v hvC eStar.2 hwStar_C
        induction k generalizing v with
        | zero => exact ⟨0, hk⟩
        | succ k ih =>
          by_cases hvw : v = eStar.2
          · exact ⟨0, hvw⟩
          · have hvr : v ≠ r := fun h ↦ hrC (h ▸ hvC)
            have hPv : P v = p v := by simp [P, hvr, hvC, hvw]
            have hpk : p^[k] (p v) = eStar.2 := by
              rw [← Function.iterate_succ_apply]; exact hk
            obtain ⟨m, hm⟩ := ih (p v) (hCclosed v hvC) hpk
            exact ⟨m + 1, by rw [Function.iterate_succ_apply, hPv, hm]⟩
      have hP_reach_of_pq : ∀ k : ℕ, ∀ v : Fin n, pq^[k] (q v) = q r → ∃ m : ℕ, P^[m] v = r := by
        intro k
        induction k with
        | zero =>
          intro v hqv
          rcases (hq_eq_iff v r).1 hqv with ⟨_, hr'⟩ | rfl
          · exact (hrC hr').elim
          · exact ⟨0, rfl⟩
        | succ k ihk =>
          intro v hqv
          by_cases hvr : v = r
          · exact ⟨0, hvr⟩
          · by_cases hvC : v ∈ C
            · obtain ⟨m₁, hm₁⟩ := hP_cycle_to_wStar v hvC
              have hw_ne_r : eStar.2 ≠ r := fun h ↦ hrC (h ▸ hwStar_C)
              have hPw : P eStar.2 = eStar.1 := by simp [P, hw_ne_r, hwStar_C]
              have hqv_cNode : q v = cNode := by simp [q, qW, hvC, cNode]
              have hqu : q eStar.1 = pq (q v) := by rw [hqv_cNode]; exact heStar.1
              have hstep : pq^[k] (q eStar.1) = q r := by
                rw [hqu, ← Function.iterate_succ_apply]; exact hqv
              obtain ⟨m₂, hm₂⟩ := ihk eStar.1 hstep
              refine ⟨m₂ + 1 + m₁, ?_⟩
              rw [Function.iterate_add_apply, hm₁, Function.iterate_add_apply,
                Function.iterate_one, hPw, hm₂]
            · have hqPv : q (P v) = pq (q v) := (hP_outside v hvr hvC).2.1
              have hstep : pq^[k] (q (P v)) = q r := by
                rw [hqPv, ← Function.iterate_succ_apply]; exact hqv
              obtain ⟨m₂, hm₂⟩ := ihk (P v) hstep
              exact ⟨m₂ + 1, by rw [Function.iterate_succ_apply, hm₂]⟩
      have hT_arb : (Digraph.outParentDigraph r P).IsOutArborescence r := by
        rw [Digraph.isOutArborescence_outParentDigraph_iff]
        intro v
        obtain ⟨k, hk⟩ := hpq_reach (q v)
        exact hP_reach_of_pq k v hk
      -- Compute `digraphArcCost c (outParentDigraph r P)`!
      have hcost_T : digraphArcCost c (Digraph.outParentDigraph r P) =
          (∑ v ∈ (Finset.univ : Finset (Fin n)).erase r, ySing v) + digraphArcCost cq Tq := by
        rw [digraphArcCost_outParentDigraph, ← hpq_eq, digraphArcCost_outParentDigraph]
        have hsplit : (∑ v ∈ (Finset.univ : Finset (Fin n)).erase r, c (P v) v) =
            (∑ v ∈ (Finset.univ : Finset (Fin n)).erase r, ySing v) +
            ∑ v ∈ (Finset.univ : Finset (Fin n)).erase r, c' (P v) v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ by dsimp [c']; ring
        rw [hsplit]
        congr 1
        -- On `v ∈ C \ {eStar.2}`, `c' (P v) v = c' (p v) v = 0`; the remaining vertices
        -- (`eStar.2` plus `v ∉ C, v ≠ r`) are in bijection with `(Finset.univ : Finset (Fin
        -- m)).erase (q r)`!
        let active : Finset (Fin n) :=
          ((Finset.univ : Finset (Fin n)).erase r).filter fun v ↦ v ∉ C ∨ v = eStar.2
        have hsum_active :
            (∑ v ∈ (Finset.univ : Finset (Fin n)).erase r, c' (P v) v) =
            ∑ v ∈ active, c' (P v) v := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot ↦ ?_
          have hvr : v ≠ r := (Finset.mem_erase.1 hv).1
          simp only [active, Finset.mem_filter, hv, true_and, not_or, not_not] at hnot
          have hPv : P v = p v := by simp [P, hvr, hnot.1, hnot.2]
          rw [hPv]
          exact hc'_parent v hvr
        rw [hsum_active]
        refine Finset.sum_bij (fun v _ ↦ q v) ?_ ?_ ?_ ?_
        · intro v hv
          have hv1 := Finset.mem_filter.1 hv
          have hvr : v ≠ r := (Finset.mem_erase.1 hv1.1).1
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
          intro heq
          rcases (hq_eq_iff v r).1 heq with ⟨_, hr'⟩ | hvr'
          · exact hrC hr'
          · exact hvr hvr'
        · intro v₁ hv₁ v₂ hv₂ hqeq
          have h1 := (Finset.mem_filter.1 hv₁).2
          have h2 := (Finset.mem_filter.1 hv₂).2
          rcases (hq_eq_iff v₁ v₂).1 hqeq with ⟨hv₁C, hv₂C⟩ | heq
          · have he1 : v₁ = eStar.2 := h1.resolve_left (not_not.2 hv₁C)
            have he2 : v₂ = eStar.2 := h2.resolve_left (not_not.2 hv₂C)
            exact he1.trans he2.symm
          · exact heq
        · intro a ha
          have har : a ≠ q r := (Finset.mem_erase.1 ha).1
          by_cases haC : a = cNode
          · refine ⟨eStar.2, ?_, ?_⟩
            · refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h ↦ hrC (h ▸ hwStar_C),
                Finset.mem_univ _⟩, Or.inr rfl⟩
            · rw [haC]; exact heStar.2.1
          · obtain ⟨v, hvq⟩ := hq_surj a
            have hvC : v ∉ C := by
              intro hvC'
              apply haC
              rw [← hvq]
              simp [q, qW, hvC', cNode]
            have hvr : v ≠ r := fun h ↦ har (hvq ▸ h ▸ rfl)
            refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hvr, Finset.mem_univ _⟩,
              Or.inl hvC⟩, hvq⟩
        · intro v hv
          have hv1 := Finset.mem_filter.1 hv
          have hvr : v ≠ r := (Finset.mem_erase.1 hv1.1).1
          by_cases hvC : v ∈ C
          · have hvw : v = eStar.2 := hv1.2.resolve_left (not_not.2 hvC)
            subst hvw
            have hPv : P eStar.2 = eStar.1 := by simp [P, hvr, hvC]
            rw [hPv, heStar.2.1]
            simp only [cq, h_cNode_adj, ↓reduceDIte]
            rfl
          · exact (hP_outside v hvr hvC).2.2
      -- Step 3: Lift the dual `yq` along `q` and add the singleton dual `ySing`!
      let preImg : Finset (Fin m) → Finset (Fin n) := fun Uw ↦
        Finset.univ.filter fun v ↦ q v ∈ Uw
      have hpreImg_inj : Function.Injective preImg := by
        intro U₁ U₂ h
        ext a
        obtain ⟨v, rfl⟩ := hq_surj a
        have hv := congrArg (v ∈ ·) h
        simpa [preImg] using hv
      let y1 : Finset (Fin n) → ℝ := fun U ↦
        if h : ∃ v, v ≠ r ∧ U = {v} then ySing h.choose else 0
      let y2 : Finset (Fin n) → ℝ := fun U ↦
        if h : ∃ Uw, U = preImg Uw then yq h.choose else 0
      let y : Finset (Fin n) → ℝ := fun U ↦ y1 U + y2 U
      refine ⟨Digraph.outParentDigraph r P, y, hT_le, hT_arb, ?_, ?_, ?_, ?_⟩
      · intro U
        have h1 : 0 ≤ y1 U := by dsimp [y1]; split_ifs <;> [exact hySing_nonneg _; exact le_rfl]
        have h2 : 0 ≤ y2 U := by dsimp [y2]; split_ifs <;> [exact hyq_nonneg _; exact le_rfl]
        exact add_nonneg h1 h2
      · intro U hne
        by_cases h1 : y1 U ≠ 0
        · dsimp [y1] at h1
          split_ifs at h1 with h
          · obtain ⟨hvr, hUeq⟩ := h.choose_spec
            rw [hUeq]
            exact ⟨Finset.singleton_nonempty _, by simp [Ne.symm hvr]⟩
          · exact (h1 rfl).elim
        · push Not at h1
          have h2 : y2 U ≠ 0 := by intro h2'; exact hne (by simp [y, h1, h2'])
          dsimp [y2] at h2
          split_ifs at h2 with h
          · obtain ⟨hUw_ne, hrUw⟩ := hyq_supp h.choose h2
            obtain ⟨a, ha⟩ := hUw_ne
            obtain ⟨v, rfl⟩ := hq_surj a
            rw [h.choose_spec]
            refine ⟨⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩, ?_⟩
            simpa [preImg] using hrUw
          · exact (h2 rfl).elim
      · -- Dual feasibility for every arc `(u, v)` of `D`!
        intro u v huv
        rw [Finset.sum_add_distrib]
        -- Bound the `y1` sum by `ySing v` (or `0` if `u = v` or `v = r`).
        have hsum1 :
            (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧ v ∈ U), y1 U)
            ≤ ySing v := by
          by_cases hvu : u = v
          · subst hvu
            have hemp : (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧
              u ∈ U) = ∅ := by
              ext U; simp
            rw [hemp, Finset.sum_empty]
            exact hySing_nonneg u
          · by_cases hvr : v = r
            · subst v
              have hz : ∀ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
                  (fun U ↦ u ∉ U ∧ r ∈ U), y1 U = 0 := by
                intro U hU
                dsimp [y1]
                split_ifs with h
                · obtain ⟨hvne, hUeq⟩ := h.choose_spec
                  have hrU : r ∈ U := (Finset.mem_filter.1 hU).2.2
                  rw [hUeq, Finset.mem_singleton] at hrU
                  exact (hvne hrU.symm).elim
                · rfl
              rw [Finset.sum_eq_zero hz]
              exact hySing_nonneg r
            · have hmem : ({v} : Finset (Fin n)) ∈
                  (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧ v ∈ U) := by
                simp [hvu]
              rw [Finset.sum_eq_single {v}]
              · have hex : ∃ w, w ≠ r ∧ ({v} : Finset (Fin n)) = {w} := ⟨v, hvr, rfl⟩
                simp only [y1, hex, ↓reduceDIte]
                have hweq : hex.choose = v := (Finset.singleton_injective hex.choose_spec.2).symm
                rw [hweq]
              · intro U hU hUne
                dsimp [y1]
                split_ifs with h
                · obtain ⟨_, hUeq⟩ := h.choose_spec
                  have hvU : v ∈ U := (Finset.mem_filter.1 hU).2.2
                  rw [hUeq, Finset.mem_singleton] at hvU
                  subst hvU
                  exact (hUne hUeq).elim
                · rfl
              · intro hnot; exact (hnot hmem).elim
        -- Bound the `y2` sum: `0` if `q u = q v`, else `≤ cq (q u) (q v) ≤ c' u v`.
        by_cases hquv : q u = q v
        · have hz2 : ∀ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun U ↦ u ∉ U ∧ v ∈ U), y2 U = 0 := by
            intro U hU
            dsimp [y2]
            split_ifs with h
            · obtain ⟨huU, hvU⟩ := (Finset.mem_filter.1 hU).2
              rw [h.choose_spec] at huU hvU
              simp only [preImg, Finset.mem_filter, Finset.mem_univ, true_and] at huU hvU
              exact (huU (hquv.symm ▸ hvU)).elim
            · rfl
          rw [Finset.sum_eq_zero hz2, add_zero]
          by_cases hvu : u = v
          · subst hvu
            have hemp : (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧
              u ∈ U) = ∅ := by
              ext U; simp
            rw [hemp, Finset.sum_empty]
            exact hc u u
          · have h1 := hc'_nonneg u v huv hvu
            dsimp [c'] at h1
            linarith
        · have hDq : Dq.Adj (q u) (q v) := ⟨hquv, u, v, rfl, rfl, huv⟩
          have hsum2 :
              (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧ v ∈ U), y2 U)
              = ∑ Uw ∈ (Finset.univ : Finset (Finset (Fin m))).filter
                  (fun Uw ↦ q u ∉ Uw ∧ q v ∈ Uw), yq Uw := by
            let img := ((Finset.univ : Finset (Finset (Fin m))).filter
              (fun Uw ↦ q u ∉ Uw ∧ q v ∈ Uw)).image preImg
            have hsub : img ⊆
                (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ u ∉ U ∧ v ∈ U) := by
              intro U hU
              obtain ⟨Uw, hUw, rfl⟩ := Finset.mem_image.1 hU
              have hUw' := (Finset.mem_filter.1 hUw).2
              simp [preImg, hUw'.1, hUw'.2]
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_image (fun _ _ _ _ h ↦ hpreImg_inj h)]
              refine Finset.sum_congr rfl fun Uw _ ↦ ?_
              have hex : ∃ Uw', preImg Uw = preImg Uw' := ⟨Uw, rfl⟩
              simp only [y2, hex, ↓reduceDIte]
              rw [hpreImg_inj hex.choose_spec.symm]
            · intro U hU hnot
              dsimp [y2]
              split_ifs with h
              · exfalso
                apply hnot
                refine Finset.mem_image.2 ⟨h.choose, ?_, h.choose_spec.symm⟩
                have hU' := (Finset.mem_filter.1 hU).2
                rw [h.choose_spec] at hU'
                simpa [preImg] using hU'
              · rfl
          rw [hsum2]
          have hfeas := (hyq_feas (q u) (q v) hDq).trans (hcq_le u v huv hquv)
          dsimp [c'] at hfeas
          linarith
      · -- Complementary slackness: total cost equals total dual!
        rw [hcost_T, hTq_cost, Finset.sum_add_distrib]
        congr 1
        · symm
          rw [← Finset.sum_subset (Finset.subset_univ
            (((Finset.univ : Finset (Fin n)).erase r).image fun v ↦ ({v} : Finset (Fin n))))]
          · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hvr : v ≠ r := (Finset.mem_erase.1 hv).1
            have hex : ∃ w, w ≠ r ∧ ({v} : Finset (Fin n)) = {w} := ⟨v, hvr, rfl⟩
            simp only [y1, hex, ↓reduceDIte]
            have hweq : hex.choose = v := (Finset.singleton_injective hex.choose_spec.2).symm
            rw [hweq]
          · intro U _ hnot
            dsimp [y1]
            split_ifs with h
            · obtain ⟨hvr, hUeq⟩ := h.choose_spec
              exfalso
              apply hnot
              exact Finset.mem_image.2
                ⟨h.choose, Finset.mem_erase.2 ⟨hvr, Finset.mem_univ _⟩, hUeq.symm⟩
            · rfl
        · symm
          rw [← Finset.sum_subset (Finset.subset_univ
            ((Finset.univ : Finset (Finset (Fin m))).image preImg))]
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ hpreImg_inj h)]
            refine Finset.sum_congr rfl fun Uw _ ↦ ?_
            have hex : ∃ Uw', preImg Uw = preImg Uw' := ⟨Uw, rfl⟩
            simp only [y2, hex, ↓reduceDIte]
            rw [hpreImg_inj hex.choose_spec.symm]
          · intro U _ hnot
            dsimp [y2]
            split_ifs with h
            · exact (hnot (Finset.mem_image.2 ⟨h.choose, Finset.mem_univ _,
              h.choose_spec.symm⟩)).elim
            · rfl

/-- **Edmonds's (1967) Primal-Dual Theorem** for minimum-cost `r`-out-arborescences on any finite
type `V`: if every vertex is reachable from `r` in `D` and arc costs `c` are nonnegative, there
exist an `r`-out-arborescence `T ≤ D` and a dual feasible packing `y ≥ 0` on nonempty subsets
`U ⊆ V \ {r}` with `digraphArcCost c T = ∑ U, y U`. -/
theorem edmonds_outArborescence_primal_dual {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {r : V} {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v)
    (hreach : ∀ v : V, Relation.ReflTransGen D.Adj r v) :
    ∃ (T : Digraph V) (y : Finset V → ℝ),
      T ≤ D ∧ T.IsOutArborescence r ∧
      (∀ U, 0 ≤ y U) ∧ (∀ U, y U ≠ 0 → U.Nonempty ∧ r ∉ U) ∧
      (∀ u v, D.Adj u v →
        (∑ U ∈ (Finset.univ : Finset (Finset V)).filter (fun U ↦ u ∉ U ∧ v ∈ U), y U) ≤ c u v) ∧
      digraphArcCost c T = ∑ U : Finset V, y U := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := { Adj := fun a b ↦ D.Adj (e.symm a) (e.symm b) }
  let c' : Fin (Fintype.card V) → Fin (Fintype.card V) → ℝ := fun a b ↦ c (e.symm a) (e.symm b)
  have hreach' : ∀ a, Relation.ReflTransGen D'.Adj (e r) a := by
    intro a
    have h := hreach (e.symm a)
    have h1 : ∀ {x y : V}, Relation.ReflTransGen D.Adj x y →
        Relation.ReflTransGen D'.Adj (e x) (e y) := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih => exact ih.tail (by simpa [D'] using hxy)
    simpa using h1 h
  obtain ⟨T', y', hT'le, hT'arb, hy'nn, hy'supp, hy'feas, hT'cost⟩ :=
    edmonds_fin (Fintype.card V) D' (e r) c' (fun a b ↦ hc _ _) hreach'
  let T : Digraph V := { Adj := fun u v ↦ T'.Adj (e u) (e v) }
  let y : Finset V → ℝ := fun U ↦ y' (U.map e.toEmbedding)
  refine ⟨T, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have h := hT'le huv
    simpa [D'] using h
  · rw [Digraph.isOutArborescence_iff] at hT'arb ⊢
    refine ⟨fun u hu ↦ hT'arb.1 (e u) hu, fun v hvr ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨a, ha, huniq⟩ := hT'arb.2.1 (e v) (fun h ↦ hvr (e.injective h))
      refine ⟨e.symm a, by simpa [T] using ha, fun u hu ↦ ?_⟩
      have heu : e u = a := huniq (e u) hu
      exact (e.symm_apply_eq.2 heu.symm).symm
    · have h := hT'arb.2.2 (e v)
      have hback : ∀ {a b : Fin (Fintype.card V)}, Relation.ReflTransGen T'.Adj a b →
          Relation.ReflTransGen T.Adj (e.symm a) (e.symm b) := by
        intro a b hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih => exact ih.tail (by simpa [T] using hab)
      simpa using hback h
  · intro U; exact hy'nn _
  · intro U hne
    obtain ⟨hUne, hrU⟩ := hy'supp _ hne
    obtain ⟨a, ha⟩ := hUne
    rw [Finset.mem_map] at ha
    obtain ⟨v, hv, _⟩ := ha
    exact ⟨⟨v, hv⟩, fun hr ↦ hrU (Finset.mem_map.2 ⟨r, hr, rfl⟩)⟩
  · intro u v huv
    have hD' : D'.Adj (e u) (e v) := by simpa [D'] using huv
    have hfeas := hy'feas (e u) (e v) hD'
    have hsum :
        (∑ U ∈ (Finset.univ : Finset (Finset V)).filter (fun U ↦ u ∉ U ∧ v ∈ U), y U) =
        ∑ U' ∈ (Finset.univ : Finset (Finset (Fin (Fintype.card V)))).filter
          (fun U' ↦ e u ∉ U' ∧ e v ∈ U'), y' U' := by
      refine Finset.sum_bij (fun U _ ↦ U.map e.toEmbedding) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro U hU
        have hU' := (Finset.mem_filter.1 hU).2
        simp [hU'.1, hU'.2]
      · intro U₁ _ U₂ _ h
        ext x
        have := congrArg (e x ∈ ·) h
        simpa [Finset.mem_map] using this
      · intro U' hU'
        have hU'' := (Finset.mem_filter.1 hU').2
        refine ⟨U'.map e.symm.toEmbedding, ?_, ?_⟩
        · simp [hU''.1, hU''.2]
        · ext a; simp
    rw [hsum]
    simpa [c'] using hfeas
  · have hcost_eq : digraphArcCost c T = digraphArcCost c' T' := by
      rw [digraphArcCost_eq_sum, digraphArcCost_eq_sum]
      refine Finset.sum_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
      · intro p hp
        refine ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩
        simp [T, (Finset.mem_filter.1 hp).2]
      · intro p _; simp [c']
    have hdual_eq : (∑ U : Finset V, y U) = ∑ U' : Finset (Fin (Fintype.card V)), y' U' := by
      refine Finset.sum_bij (fun U _ ↦ U.map e.toEmbedding) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        (fun _ _ ↦ rfl)
      · intro U₁ _ U₂ _ h
        ext x
        have := congrArg (e x ∈ ·) h
        simpa [Finset.mem_map] using this
      · intro U' _
        refine ⟨U'.map e.symm.toEmbedding, Finset.mem_univ _, ?_⟩
        ext a; simp
    rw [hcost_eq, hdual_eq, hT'cost]

end EdmondsInduction

end Papers.arxiv_2405_12876
