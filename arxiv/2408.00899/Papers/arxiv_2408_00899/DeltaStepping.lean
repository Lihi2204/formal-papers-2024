module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Adrien Fradin, "On
   Constrained and k Shortest Paths", arXiv:2408.00899, https://arxiv.org/abs/2408.00899.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00899.SSSPAlgorithms

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The $\Delta$-Stepping Algorithm

This module formalizes Section I.3 (`alg:alg2` at `main.tex:504-570`) of Abderrahim Bendahi and
Adrien Fradin, *On Constrained and $k$ Shortest Paths* (`arXiv:2408.00899`), covering the
$\Delta$-stepping SSSP algorithm of Meyer and Sanders (2003):

* Light and heavy edge partition $E_\ell = \{(u,v) \in E : \omega(u,v) \le \Delta\}$ and
  $E_h = E \setminus E_\ell$ (`main.tex:521-522`).
* Bucket index `bucketOf Δ x = ⌊x / Δ⌋` (`main.tex:533, 539`).
* **Formalization note counterexample (`main.tex:528-541`)**: the literal `RelaxRequests`
  pseudo-code unconditionally re-inserts `v` into `B[⌊d[v]/Δ⌋]` even when `d[v]` did not strictly
  decrease, causing an infinite inner loop on a 2-vertex positive-weight cycle
  (`deltaStepping_literal_nontermination_counterexample`).
* **Termination and correctness of repaired $\Delta$-stepping** (with the strict `<` relaxation
  guard and standard `initDist s` initialization): finite inner-loop termination via finiteness of
  bounded walk weights, bucket-phase invariant preservation, and exact shortest-path optimality
  `deltaSteppingRun_correct` for any `Δ > 0`.
-/

public section

namespace Papers.arxiv_2408_00899

open TauCeti

namespace WeightedDigraph

variable {V : Type*} (G : WeightedDigraph V)

/-- Light edges `E_ℓ = {(u, v) ∈ E : ω(u, v) ≤ Δ}` (`main.tex:521`). -/
noncomputable def lightEdges [Fintype V] [DecidableRel G.digraph.Adj] (Δ : NNReal) :
    Finset (V × V) :=
  G.edges.filter (fun e ↦ G.weight e.1 e.2 ≤ Δ)

/-- Heavy edges `E_h = E \ E_ℓ = {(u, v) ∈ E : Δ < ω(u, v)}` (`main.tex:522`). -/
noncomputable def heavyEdges [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (Δ : NNReal) : Finset (V × V) :=
  G.edges \ G.lightEdges Δ

@[simp]
theorem mem_lightEdges [Fintype V] [DecidableRel G.digraph.Adj] {Δ : NNReal} {e : V × V} :
    e ∈ G.lightEdges Δ ↔ G.digraph.Adj e.1 e.2 ∧ G.weight e.1 e.2 ≤ Δ := by
  simp [lightEdges]

@[simp]
theorem mem_heavyEdges [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj] {Δ : NNReal}
    {e : V × V} :
    e ∈ G.heavyEdges Δ ↔ G.digraph.Adj e.1 e.2 ∧ Δ < G.weight e.1 e.2 := by
  simp only [heavyEdges, Finset.mem_sdiff, mem_edges, mem_lightEdges, not_and, not_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- Bucket index `⌊x / Δ⌋` for a non-negative distance `x` and step width `Δ`
(`main.tex:533, 539`). -/
noncomputable def bucketOf (Δ x : NNReal) : ℕ :=
  Nat.floor ((x : ℝ) / (Δ : ℝ))

/-- Basic bucket lower bound: `bucketOf Δ x * Δ ≤ x` whenever `0 < Δ`. -/
theorem bucketOf_mul_le {Δ : NNReal} (hΔ : 0 < Δ) (x : NNReal) :
    (bucketOf Δ x : NNReal) * Δ ≤ x := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := hΔ
  have hfl : (Nat.floor ((x : ℝ) / (Δ : ℝ)) : ℝ) ≤ (x : ℝ) / (Δ : ℝ) :=
    Nat.floor_le (div_nonneg x.coe_nonneg hΔr.le)
  have hmul : (Nat.floor ((x : ℝ) / (Δ : ℝ)) : ℝ) * (Δ : ℝ) ≤ (x : ℝ) :=
    (le_div_iff₀ hΔr).1 hfl
  exact_mod_cast hmul

/-- Basic bucket upper bound: `x < (bucketOf Δ x + 1) * Δ` whenever `0 < Δ`. -/
theorem lt_succ_bucketOf_mul {Δ : NNReal} (hΔ : 0 < Δ) (x : NNReal) :
    x < ((bucketOf Δ x + 1 : ℕ) : NNReal) * Δ := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := hΔ
  have hfl : (x : ℝ) / (Δ : ℝ) < (Nat.floor ((x : ℝ) / (Δ : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : (x : ℝ) < ((Nat.floor ((x : ℝ) / (Δ : ℝ)) : ℝ) + 1) * (Δ : ℝ) :=
    (div_lt_iff₀ hΔr).1 hfl
  exact_mod_cast hmul

/-- Exact characterization of `bucketOf Δ x = k` for `0 < Δ`. -/
theorem bucketOf_eq_iff {Δ : NNReal} (hΔ : 0 < Δ) {x : NNReal} {k : ℕ} :
    bucketOf Δ x = k ↔
      (k : NNReal) * Δ ≤ x ∧ x < ((k + 1 : ℕ) : NNReal) * Δ := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := hΔ
  constructor
  · rintro rfl
    exact ⟨bucketOf_mul_le hΔ x, lt_succ_bucketOf_mul hΔ x⟩
  · rintro ⟨hle, hlt⟩
    have hle' : (k : ℝ) ≤ (x : ℝ) / (Δ : ℝ) :=
      (le_div_iff₀ hΔr).2 (by exact_mod_cast hle)
    have hlt' : (x : ℝ) / (Δ : ℝ) < (k : ℝ) + 1 :=
      (div_lt_iff₀ hΔr).2 (by exact_mod_cast hlt)
    exact (Nat.floor_eq_iff (div_nonneg x.coe_nonneg hΔr.le)).2 ⟨hle', hlt'⟩

@[simp]
theorem bucketOf_zero (Δ : NNReal) : bucketOf Δ 0 = 0 := by
  simp [bucketOf]

/-- Bucket index is monotone in distance. -/
theorem bucketOf_mono {Δ : NNReal} {x y : NNReal} (hxy : x ≤ y) :
    bucketOf Δ x ≤ bucketOf Δ y :=
  Nat.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast hxy) Δ.coe_nonneg)

/-- State of the $\Delta$-stepping algorithm: tentative distance array and bucket map
(`main.tex:520-523`). -/
@[ext]
structure DeltaState (V : Type*) where
  /-- Current tentative distance array `d`. -/
  dist : V → ENNReal
  /-- Bucket priority queue `B[k]`, mapping bucket index `k` to a finite set of vertices. -/
  buckets : ℕ → Finset V

/-! ### Formalization note: literal `RelaxRequests` non-termination (`main.tex:528-541`) -/

/-- Literal edge update of `RelaxRequests` (`main.tex:532-539`), which unconditionally inserts
`v` into `B[⌊d[v] / Δ⌋]` even when `d[v]` did not strictly decrease. -/
noncomputable def literalDeltaRelaxEdge [DecidableEq V] (Δ : NNReal) (u v : V)
    (st : DeltaState V) : DeltaState V :=
  let b1 : ℕ → Finset V :=
    match st.dist v with
    | ⊤ => st.buckets
    | (x : NNReal) => Function.update st.buckets (bucketOf Δ x) (st.buckets (bucketOf Δ x) \ {v})
  let newVal := min (st.dist v) (st.dist u + (G.weight u v : ENNReal))
  let d' := Function.update st.dist v newVal
  let b2 : ℕ → Finset V :=
    match newVal with
    | ⊤ => b1
    | (y : NNReal) => Function.update b1 (bucketOf Δ y) (insert v (b1 (bucketOf Δ y)))
  ⟨d', b2⟩

/-- One inner `do ... while` iteration of literal Algorithm 5 on bucket `i` (`main.tex:549-556`). -/
noncomputable def literalDeltaInnerStep [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (Δ : NNReal) (i : ℕ) (st : DeltaState V) : DeltaState V :=
  let b0 := st.buckets i
  let stCleared : DeltaState V := ⟨st.dist, Function.update st.buckets i ∅⟩
  (G.lightEdges Δ).toList.foldl
    (fun acc e ↦ if e.1 ∈ b0 then G.literalDeltaRelaxEdge Δ e.1 e.2 acc else acc)
    stCleared

/-- **Formalization note counterexample (`main.tex:528-541`, Algorithm 5)**: in the literal
`RelaxRequests` pseudo-code, unconditionally executing `B[⌊d[v]/Δ⌋].Insert(v)` without guarding
on `d[u] + ω(u, v) < d[v]` causes the inner `do ... while B[0] ≠ ∅` loop to run forever on a
positive-weight 2-cycle `0 ↔ 1` with `ω = 1/2` and `Δ = 1`. Every iterate `k ≥ 0` keeps
`B[0]` non-empty. -/
theorem deltaStepping_literal_nontermination_counterexample :
    ∃ (G : WeightedDigraph (Fin 2)) (_ : DecidableRel G.digraph.Adj) (Δ : NNReal),
      0 < Δ ∧
      ∀ k : ℕ,
        (((G.literalDeltaInnerStep Δ 0)^[k]
          ⟨initDist 0, fun j ↦ if j = 0 then {0} else ∅⟩).buckets 0).Nonempty := by
  let half : NNReal := ⟨(1 : ℝ) / 2, by norm_num⟩
  let G : WeightedDigraph (Fin 2) :=
    { digraph := { Adj := fun u v ↦ u ≠ v }
      loopless := fun v h ↦ h rfl
      weight := fun _ _ ↦ half }
  let hdec : DecidableRel G.digraph.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
  refine ⟨G, hdec, 1, by norm_num, ?_⟩
  have hhalf_le : half ≤ (1 : NNReal) := by
    change ((1 : ℝ) / 2) ≤ (1 : ℝ); norm_num
  have hbuck_half : bucketOf 1 half = 0 := by
    rw [bucketOf_eq_iff (by norm_num)]
    constructor
    · simp
    · change ((1 : ℝ) / 2) < ((0 + 1 : ℕ) : ℝ) * 1; norm_num
  have hlight : G.lightEdges 1 = {(0, 1), (1, 0)} := by
    ext ⟨u, v⟩
    simp only [mem_lightEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, G,
      hhalf_le, and_true]
    fin_cases u <;> fin_cases v <;> simp
  have hperm : (G.lightEdges 1).toList = [(0, 1), (1, 0)] ∨
      (G.lightEdges 1).toList = [(1, 0), (0, 1)] := by
    have hlen : (G.lightEdges 1).toList.length = 2 := by
      rw [Finset.length_toList, hlight]; decide
    have hnd : (G.lightEdges 1).toList.Nodup := Finset.nodup_toList _
    have hmem : ∀ x, x ∈ (G.lightEdges 1).toList ↔ x = (0, 1) ∨ x = (1, 0) := by
      intro x; simp [Finset.mem_toList, hlight]
    rcases List.length_eq_two.1 hlen with ⟨a, b, hab⟩
    rw [hab] at hnd hmem
    have ha := (hmem a).1 (by simp)
    have hb := (hmem b).1 (by simp)
    have hne : a ≠ b := by simpa using hnd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl hab
    · exact Or.inr hab
    · exact (hne rfl).elim
  let dOpt : Fin 2 → ENNReal := fun v ↦ if v = 0 then 0 else (half : ENNReal)
  have hrel01_init : ∀ (B : ℕ → Finset (Fin 2)),
      (G.literalDeltaRelaxEdge 1 0 1 ⟨initDist 0, B⟩).dist = dOpt ∧
      (1 : Fin 2) ∈ (G.literalDeltaRelaxEdge 1 0 1 ⟨initDist 0, B⟩).buckets 0 := by
    intro B
    have h1top : initDist (0 : Fin 2) 1 = ⊤ := initDist_of_ne (by decide)
    have h0zero : initDist (0 : Fin 2) 0 = 0 := initDist_self 0
    have hnew : min (initDist (0 : Fin 2) 1)
        (initDist (0 : Fin 2) 0 + (G.weight 0 1 : ENNReal)) = (half : ENNReal) := by
      rw [h1top, h0zero]; simp [G]
    have hdist : Function.update (initDist (0 : Fin 2)) 1 (half : ENNReal) = dOpt := by
      funext v
      fin_cases v
      · simp [dOpt]
      · simp [dOpt]
    unfold literalDeltaRelaxEdge
    dsimp only
    rw [hnew, hdist]
    refine ⟨rfl, ?_⟩
    simp [hbuck_half]
  have hrel01_opt : ∀ (B : ℕ → Finset (Fin 2)),
      (G.literalDeltaRelaxEdge 1 0 1 ⟨dOpt, B⟩).dist = dOpt ∧
      (1 : Fin 2) ∈ (G.literalDeltaRelaxEdge 1 0 1 ⟨dOpt, B⟩).buckets 0 := by
    intro B
    have hnew : min (dOpt 1) (dOpt 0 + (G.weight 0 1 : ENNReal)) = (half : ENNReal) := by
      simp [dOpt, G]
    have hdist : Function.update dOpt 1 (half : ENNReal) = dOpt := by
      funext v; fin_cases v <;> simp [dOpt]
    unfold literalDeltaRelaxEdge
    dsimp only
    rw [hnew, hdist]
    refine ⟨rfl, ?_⟩
    simp [hbuck_half]
  have hrel10_opt : ∀ (B : ℕ → Finset (Fin 2)),
      (G.literalDeltaRelaxEdge 1 1 0 ⟨dOpt, B⟩).dist = dOpt ∧
      (0 : Fin 2) ∈ (G.literalDeltaRelaxEdge 1 1 0 ⟨dOpt, B⟩).buckets 0 := by
    intro B
    have hnew : min (dOpt 0) (dOpt 1 + (G.weight 1 0 : ENNReal)) = ((0 : NNReal) : ENNReal) := by
      simp [dOpt]
    have hdist : Function.update dOpt 0 ((0 : NNReal) : ENNReal) = dOpt := by
      funext v; fin_cases v <;> simp [dOpt]
    unfold literalDeltaRelaxEdge
    dsimp only
    rw [hnew, hdist]
    refine ⟨rfl, ?_⟩
    simp
  have hstep1 :
      let st0 : DeltaState (Fin 2) := ⟨initDist 0, fun j ↦ if j = 0 then {0} else ∅⟩
      (G.literalDeltaInnerStep 1 0 st0).dist = dOpt ∧
      ((G.literalDeltaInnerStep 1 0 st0).buckets 0).Nonempty := by
    intro st0
    unfold literalDeltaInnerStep
    rcases hperm with h12 | h21
    · rw [h12]
      simp only [List.foldl_cons, List.foldl_nil, st0, ↓reduceIte, Finset.mem_singleton,
        one_ne_zero]
      obtain ⟨hd, hb⟩ := hrel01_init (Function.update (fun j ↦ if j = 0 then {0} else ∅) 0 ∅)
      exact ⟨hd, 1, hb⟩
    · rw [h21]
      simp only [List.foldl_cons, List.foldl_nil, st0, ↓reduceIte, Finset.mem_singleton,
        one_ne_zero]
      obtain ⟨hd, hb⟩ := hrel01_init (Function.update (fun j ↦ if j = 0 then {0} else ∅) 0 ∅)
      exact ⟨hd, 1, hb⟩
  have hstep_opt : ∀ (st : DeltaState (Fin 2)),
      st.dist = dOpt → (st.buckets 0).Nonempty →
      (G.literalDeltaInnerStep 1 0 st).dist = dOpt ∧
      ((G.literalDeltaInnerStep 1 0 st).buckets 0).Nonempty := by
    intro ⟨d, B⟩ hd hne
    dsimp only at hd hne
    subst hd
    unfold literalDeltaInnerStep
    dsimp only
    rcases hperm with h12 | h21
    · rw [h12]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases h0 : (0 : Fin 2) ∈ B 0
      · simp only [h0, ↓reduceIte]
        obtain ⟨hd1, h1m⟩ := hrel01_opt (Function.update B 0 ∅)
        by_cases h1 : (1 : Fin 2) ∈ B 0
        · simp only [h1, ↓reduceIte]
          have hst1 : G.literalDeltaRelaxEdge 1 0 1 ⟨dOpt, Function.update B 0 ∅⟩ =
              ⟨dOpt, (G.literalDeltaRelaxEdge 1 0 1 ⟨dOpt, Function.update B 0 ∅⟩).buckets⟩ :=
            DeltaState.ext hd1 rfl
          rw [hst1]
          obtain ⟨hd2, h0m⟩ := hrel10_opt _
          exact ⟨hd2, 0, h0m⟩
        · simp only [h1, ↓reduceIte]
          exact ⟨hd1, 1, h1m⟩
      · simp only [h0, ↓reduceIte]
        have h1 : (1 : Fin 2) ∈ B 0 := by
          obtain ⟨x, hx⟩ := hne
          fin_cases x
          · exact (h0 hx).elim
          · exact hx
        simp only [h1, ↓reduceIte]
        obtain ⟨hd2, h0m⟩ := hrel10_opt (Function.update B 0 ∅)
        exact ⟨hd2, 0, h0m⟩
    · rw [h21]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases h1 : (1 : Fin 2) ∈ B 0
      · simp only [h1, ↓reduceIte]
        obtain ⟨hd1, h0m⟩ := hrel10_opt (Function.update B 0 ∅)
        by_cases h0 : (0 : Fin 2) ∈ B 0
        · simp only [h0, ↓reduceIte]
          have hst1 : G.literalDeltaRelaxEdge 1 1 0 ⟨dOpt, Function.update B 0 ∅⟩ =
              ⟨dOpt, (G.literalDeltaRelaxEdge 1 1 0 ⟨dOpt, Function.update B 0 ∅⟩).buckets⟩ :=
            DeltaState.ext hd1 rfl
          rw [hst1]
          obtain ⟨hd2, h1m⟩ := hrel01_opt _
          exact ⟨hd2, 1, h1m⟩
        · simp only [h0, ↓reduceIte]
          exact ⟨hd1, 0, h0m⟩
      · simp only [h1, ↓reduceIte]
        have h0 : (0 : Fin 2) ∈ B 0 := by
          obtain ⟨x, hx⟩ := hne
          fin_cases x
          · exact hx
          · exact (h1 hx).elim
        simp only [h0, ↓reduceIte]
        obtain ⟨hd2, h1m⟩ := hrel01_opt (Function.update B 0 ∅)
        exact ⟨hd2, 1, h1m⟩
  intro k
  cases k with
  | zero => exact ⟨0, by simp⟩
  | succ k =>
    suffices ∀ m,
        ((G.literalDeltaInnerStep 1 0)^[m + 1]
          ⟨initDist 0, fun j ↦ if j = 0 then {0} else ∅⟩).dist = dOpt ∧
        (((G.literalDeltaInnerStep 1 0)^[m + 1]
          ⟨initDist 0, fun j ↦ if j = 0 then {0} else ∅⟩).buckets 0).Nonempty from
      (this k).2
    intro m
    induction m with
    | zero => simpa using hstep1
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_opt _ ih.1 ih.2

/-! ### Repaired $\Delta$-stepping algorithm (`main.tex:513-568`) -/

/-- Remove `v` from its old bucket if `d` is finite. -/
private noncomputable def removeFromBucket [DecidableEq V] (Δ : NNReal) (v : V) (d : ENNReal)
    (B : ℕ → Finset V) : ℕ → Finset V :=
  WithTop.recTopCoe B (fun x ↦ Function.update B (bucketOf Δ x) (B (bucketOf Δ x) \ {v})) d

/-- Insert `v` into its new bucket if `d` is finite. -/
private noncomputable def insertIntoBucket [DecidableEq V] (Δ : NNReal) (v : V) (d : ENNReal)
    (B : ℕ → Finset V) : ℕ → Finset V :=
  WithTop.recTopCoe B (fun y ↦ Function.update B (bucketOf Δ y) (insert v (B (bucketOf Δ y)))) d

private theorem mem_removeFromBucket_of_ne [DecidableEq V] (Δ : NNReal) {v w : V} (hwv : w ≠ v)
    (d : ENNReal) (B : ℕ → Finset V) (k : ℕ) :
    w ∈ removeFromBucket Δ v d B k ↔ w ∈ B k := by
  unfold removeFromBucket
  cases d with
  | top => rfl
  | coe x =>
    change w ∈ Function.update B (bucketOf Δ x) (B (bucketOf Δ x) \ {v}) k ↔ w ∈ B k
    by_cases hk : k = bucketOf Δ x
    · subst hk; simp [hwv]
    · simp [hk]

private theorem mem_insertIntoBucket_of_ne [DecidableEq V] (Δ : NNReal) {v w : V} (hwv : w ≠ v)
    (d : ENNReal) (B : ℕ → Finset V) (k : ℕ) :
    w ∈ insertIntoBucket Δ v d B k ↔ w ∈ B k := by
  unfold insertIntoBucket
  cases d with
  | top => rfl
  | coe y =>
    change w ∈ Function.update B (bucketOf Δ y) (insert v (B (bucketOf Δ y))) k ↔ w ∈ B k
    by_cases hk : k = bucketOf Δ y
    · subst hk; simp [hwv]
    · simp [hk]

private theorem mem_insertIntoBucket_self [DecidableEq V] (Δ : NNReal) (v : V) (y : NNReal)
    (B : ℕ → Finset V) :
    v ∈ insertIntoBucket Δ v (y : ENNReal) B (bucketOf Δ y) := by
  unfold insertIntoBucket
  change v ∈ Function.update B (bucketOf Δ y) (insert v (B (bucketOf Δ y))) (bucketOf Δ y)
  simp

/-- Repaired edge relaxation for $\Delta$-stepping (`main.tex:528-541`, guarded on strict
decrease `d[u] + ω(u, v) < d[v]`). -/
noncomputable def deltaRelaxEdge [DecidableEq V] (Δ : NNReal) (u v : V)
    (st : DeltaState V) : DeltaState V :=
  if st.dist u + (G.weight u v : ENNReal) < st.dist v then
    let newVal := st.dist u + (G.weight u v : ENNReal)
    ⟨Function.update st.dist v newVal,
     insertIntoBucket Δ v newVal (removeFromBucket Δ v (st.dist v) st.buckets)⟩
  else
    st

/-- `deltaRelaxEdge` never increases tentative distances. -/
theorem deltaRelaxEdge_dist_le [DecidableEq V] (Δ : NNReal) (u v : V) (st : DeltaState V) :
    (G.deltaRelaxEdge Δ u v st).dist ≤ st.dist := by
  intro x
  unfold deltaRelaxEdge
  split_ifs with hlt
  · by_cases hxv : x = v
    · subst hxv; simpa using hlt.le
    · simp [hxv]
  · exact le_rfl

/-- `deltaRelaxEdge Δ u v` does not change `dist w` for `w ≠ v`. -/
private theorem deltaRelaxEdge_dist_of_ne [DecidableEq V] (Δ : NNReal) (u v : V)
    (st : DeltaState V) {w : V} (hwv : w ≠ v) :
    (G.deltaRelaxEdge Δ u v st).dist w = st.dist w := by
  unfold deltaRelaxEdge
  split_ifs
  · simp [hwv]
  · rfl

/-- `deltaRelaxEdge Δ u v` preserves bucket membership of every vertex `w ≠ v`. -/
private theorem deltaRelaxEdge_mem_buckets_of_ne [DecidableEq V] (Δ : NNReal) (u v : V)
    (st : DeltaState V) {w : V} (hwv : w ≠ v) (k : ℕ) :
    w ∈ (G.deltaRelaxEdge Δ u v st).buckets k ↔ w ∈ st.buckets k := by
  unfold deltaRelaxEdge
  split_ifs
  · dsimp only
    rw [mem_insertIntoBucket_of_ne Δ hwv, mem_removeFromBucket_of_ne Δ hwv]
  · rfl

/-- After `deltaRelaxEdge Δ u v st`, `d'[v] ≤ d[u] + ω(u, v)`. -/
theorem deltaRelaxEdge_apply_le [DecidableEq V] (Δ : NNReal) (u v : V) (st : DeltaState V) :
    (G.deltaRelaxEdge Δ u v st).dist v ≤ st.dist u + (G.weight u v : ENNReal) := by
  unfold deltaRelaxEdge
  split_ifs with hlt
  · simp
  · exact not_lt.1 hlt

/-- If a vertex `w`'s distance is unchanged across a fold of `deltaRelaxEdge`, its membership in
any bucket `k` is preserved (both ways). -/
private theorem foldl_deltaRelaxEdge_bucket_iff [DecidableEq V] (Δ : NNReal)
    (es : List (V × V)) (st : DeltaState V) (w : V) (k : ℕ)
    (heq : (es.foldl (fun a e ↦ G.deltaRelaxEdge Δ e.1 e.2 a) st).dist w = st.dist w) :
    w ∈ (es.foldl (fun a e ↦ G.deltaRelaxEdge Δ e.1 e.2 a) st).buckets k ↔ w ∈ st.buckets k := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons] at heq ⊢
    let st1 := G.deltaRelaxEdge Δ e.1 e.2 st
    have hle1 : st1.dist w ≤ st.dist w := G.deltaRelaxEdge_dist_le Δ e.1 e.2 st w
    have hle2 : (es.foldl (fun a x ↦ G.deltaRelaxEdge Δ x.1 x.2 a) st1).dist w ≤ st1.dist w :=
      List.foldlRecOn (motive := fun (a : DeltaState V) ↦ a.dist w ≤ st1.dist w) es _ le_rfl
        fun _ hb (x : V × V) _ ↦ (G.deltaRelaxEdge_dist_le Δ x.1 x.2 _ w).trans hb
    have hst1eq : st1.dist w = st.dist w := le_antisymm hle1 (heq ▸ hle2)
    have hstep : w ∈ st1.buckets k ↔ w ∈ st.buckets k := by
      by_cases hwe : w = e.2
      · subst hwe
        unfold st1 deltaRelaxEdge at hst1eq ⊢
        split_ifs at hst1eq ⊢ with hc
        · simp only [Function.update_self] at hst1eq
          exact (lt_irrefl _ (hst1eq ▸ hc)).elim
        · rfl
      · exact G.deltaRelaxEdge_mem_buckets_of_ne Δ e.1 e.2 st hwe k
    exact (ih st1 (heq.trans hst1eq.symm)).trans hstep

/-- If a vertex `w`'s distance strictly decreases across a fold of `deltaRelaxEdge` to a finite
value `x`, then `w` is placed into bucket `bucketOf Δ x`. -/
private theorem foldl_deltaRelaxEdge_mem_bucket_of_lt [DecidableEq V] (Δ : NNReal)
    (es : List (V × V)) (st : DeltaState V) (w : V) (x : NNReal)
    (hx : (es.foldl (fun a e ↦ G.deltaRelaxEdge Δ e.1 e.2 a) st).dist w = (x : ENNReal))
    (hlt : (es.foldl (fun a e ↦ G.deltaRelaxEdge Δ e.1 e.2 a) st).dist w < st.dist w) :
    w ∈ (es.foldl (fun a e ↦ G.deltaRelaxEdge Δ e.1 e.2 a) st).buckets (bucketOf Δ x) := by
  induction es generalizing st with
  | nil => exact (lt_irrefl _ hlt).elim
  | cons e es ih =>
    rw [List.foldl_cons] at hx hlt ⊢
    let st1 := G.deltaRelaxEdge Δ e.1 e.2 st
    have hle2 : (es.foldl (fun a x ↦ G.deltaRelaxEdge Δ x.1 x.2 a) st1).dist w ≤ st1.dist w :=
      List.foldlRecOn (motive := fun (a : DeltaState V) ↦ a.dist w ≤ st1.dist w) es _ le_rfl
        fun _ hb (y : V × V) _ ↦ (G.deltaRelaxEdge_dist_le Δ y.1 y.2 _ w).trans hb
    by_cases hlt2 : (es.foldl (fun a x ↦ G.deltaRelaxEdge Δ x.1 x.2 a) st1).dist w < st1.dist w
    · exact ih st1 hx hlt2
    · have hst1eq : (es.foldl (fun a x ↦ G.deltaRelaxEdge Δ x.1 x.2 a) st1).dist w = st1.dist w :=
        le_antisymm hle2 (not_lt.1 hlt2)
      have hlt1 : st1.dist w < st.dist w := hst1eq ▸ hlt
      have hst1x : st1.dist w = (x : ENNReal) := hst1eq.symm.trans hx
      have he2w : e.2 = w := by
        by_contra hne
        have heq := G.deltaRelaxEdge_dist_of_ne Δ e.1 e.2 st (Ne.symm hne)
        exact lt_irrefl _ (heq ▸ hlt1)
      have hmem1 : w ∈ st1.buckets (bucketOf Δ x) := by
        subst he2w
        unfold st1 deltaRelaxEdge at hlt1 hst1x ⊢
        split_ifs at hlt1 hst1x ⊢ with hc
        · simp only [Function.update_self] at hst1x
          dsimp only
          rw [hst1x]
          exact mem_insertIntoBucket_self Δ e.2 x _
        · exact (lt_irrefl _ hlt1).elim
      exact (G.foldl_deltaRelaxEdge_bucket_iff Δ es st1 w (bucketOf Δ x) hst1eq).2 hmem1

/-- Relax all outgoing edges of `u` in an edge subset `E₀` (`RelaxRequests`, `main.tex:528-541`). -/
noncomputable def deltaRelaxRequests [DecidableEq V] (Δ : NNReal) (E₀ : Finset (V × V))
    (u : V) (st : DeltaState V) : DeltaState V :=
  (E₀.filter (fun e ↦ e.1 = u)).toList.foldl (fun acc e ↦ G.deltaRelaxEdge Δ e.1 e.2 acc) st

/-- `deltaRelaxRequests` never increases tentative distances. -/
theorem deltaRelaxRequests_dist_le [DecidableEq V] (Δ : NNReal) (E₀ : Finset (V × V))
    (u : V) (st : DeltaState V) :
    (G.deltaRelaxRequests Δ E₀ u st).dist ≤ st.dist := by
  unfold deltaRelaxRequests
  exact List.foldlRecOn (motive := fun (acc : DeltaState V) ↦ acc.dist ≤ st.dist) _ _ le_rfl
    fun _ hb (e : V × V) _ ↦ (G.deltaRelaxEdge_dist_le Δ e.1 e.2 _).trans hb

/-- After `deltaRelaxRequests Δ E₀ u st`, every edge `(u, v) ∈ E₀` satisfies
`d'[v] ≤ d[u] + ω(u, v)`. -/
theorem deltaRelaxRequests_apply_le [DecidableEq V] (Δ : NNReal)
    {E₀ : Finset (V × V)} {u v : V} (he : (u, v) ∈ E₀) (st : DeltaState V) :
    (G.deltaRelaxRequests Δ E₀ u st).dist v ≤ st.dist u + (G.weight u v : ENNReal) := by
  have hmem : (u, v) ∈ (E₀.filter (fun e ↦ e.1 = u)).toList :=
    Finset.mem_toList.2 (Finset.mem_filter.2 ⟨he, rfl⟩)
  suffices ∀ (l : List (V × V)), (u, v) ∈ l → ∀ (s : DeltaState V) (c : ENNReal),
      s.dist u ≤ c →
      (l.foldl (fun acc e ↦ G.deltaRelaxEdge Δ e.1 e.2 acc) s).dist v ≤
        c + (G.weight u v : ENNReal) from this _ hmem st (st.dist u) le_rfl
  intro l hl
  induction l with
  | nil => simp at hl
  | cons e l ih =>
    intro s c hc
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hl with rfl | hl'
    · have hle : (l.foldl (fun acc e ↦ G.deltaRelaxEdge Δ e.1 e.2 acc)
          (G.deltaRelaxEdge Δ u v s)).dist ≤ (G.deltaRelaxEdge Δ u v s).dist :=
        List.foldlRecOn
          (motive := fun (acc : DeltaState V) ↦ acc.dist ≤ (G.deltaRelaxEdge Δ u v s).dist)
          l _ le_rfl fun _ hb (x : V × V) _ ↦ (G.deltaRelaxEdge_dist_le Δ x.1 x.2 _).trans hb
      exact (hle v).trans ((G.deltaRelaxEdge_apply_le Δ u v s).trans (add_le_add hc le_rfl))
    · exact ih hl' _ c ((G.deltaRelaxEdge_dist_le Δ e.1 e.2 s u).trans hc)

/-- One inner `do ... while` step on bucket `i` (`main.tex:549-556`): moves `B₀ := B[i]` into `R`,
clears `B[i]`, and relaxes light edges out of every `u ∈ B₀`. -/
noncomputable def deltaInnerStep [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (Δ : NNReal) (i : ℕ) (p : DeltaState V × Finset V) : DeltaState V × Finset V :=
  let st := p.1
  let R := p.2
  let b0 := st.buckets i
  let stCleared : DeltaState V := ⟨st.dist, Function.update st.buckets i ∅⟩
  let st' := b0.toList.foldl (fun acc u ↦ G.deltaRelaxRequests Δ (G.lightEdges Δ) u acc) stCleared
  (st', R ∪ b0)

/-- Finiteness of all walk weights bounded by `M` in a finite non-negatively weighted digraph. -/
theorem finite_walkWeights_le [Finite V] (s : V) (M : NNReal) :
    Set.Finite {x : NNReal | ∃ v : V, ∃ p : G.Walk s v, G.walkWeight p = x ∧ x ≤ M} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P : Finset NNReal :=
    (G.edges.image (fun e ↦ G.weight e.1 e.2)).filter (fun w ↦ 0 < w)
  by_cases hP : P.Nonempty
  · let ε : NNReal := P.min' hP
    have hε_mem : ε ∈ P := Finset.min'_mem P hP
    have hε_pos : 0 < ε := (Finset.mem_filter.1 hε_mem).2
    have hε_le : ∀ w ∈ P, ε ≤ w := fun w hw ↦ Finset.min'_le P w hw
    let K : ℕ := Nat.floor ((M : ℝ) / (ε : ℝ)) + 1
    let eval : (P → Fin (K + 1)) → NNReal := fun c ↦ ∑ w : P, (c w : NNReal) * w.1
    have himg : {x : NNReal | ∃ v : V, ∃ p : G.Walk s v, G.walkWeight p = x ∧ x ≤ M} ⊆
        Set.range eval := by
      rintro x ⟨v, p, rfl, hle⟩
      let cnt (w : P) : ℕ := p.arrows.countP (fun a ↦ decide (G.weight a.1 a.2.1 = w.1))
      have hsum : G.walkWeight p = ∑ w : P, (cnt w : NNReal) * w.1 := by
        rw [G.walkWeight_eq_sum_arrows]
        have hlist : ∀ (l : List (Σ x y, G.digraph.AdjHom x y)),
            (l.map (fun a ↦ G.weight a.1 a.2.1)).sum =
              ∑ w : P, ((l.countP (fun a ↦ decide (G.weight a.1 a.2.1 = w.1)) : ℕ) : NNReal) * w.1
          := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
            by_cases hw : 0 < G.weight a.1 a.2.1
            · have haP : G.weight a.1 a.2.1 ∈ P := by
                refine Finset.mem_filter.2 ⟨Finset.mem_image.2
                  ⟨(a.1, a.2.1), G.mem_edges.2 a.2.2.down, rfl⟩, hw⟩
              let w0 : P := ⟨G.weight a.1 a.2.1, haP⟩
              have hsplit : ∑ w : P,
                  ((l.countP (fun b ↦ decide (G.weight b.1 b.2.1 = w.1)) +
                    (if decide (G.weight a.1 a.2.1 = w.1) then 1 else 0) : ℕ) : NNReal) * w.1 =
                  ∑ w : P, ((l.countP (fun b ↦ decide (G.weight b.1 b.2.1 = w.1)) : ℕ) : NNReal)
                    * w.1 +
                  ∑ w : P, (if w = w0 then w.1 else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                by_cases hww : w = w0
                · subst hww; simp [w0, add_mul]
                · have hne : G.weight a.1 a.2.1 ≠ w.1 := fun h ↦ hww (Subtype.ext h.symm)
                  simp [hne, hww]
              rw [hsplit]
              simp [w0, add_comm]
            · have h0 : G.weight a.1 a.2.1 = 0 := le_antisymm (not_lt.1 hw) zero_le
              rw [h0, zero_add]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              have hne : (0 : NNReal) ≠ w.1 := ne_of_lt (Finset.mem_filter.1 w.2).2
              simp [hne]
        exact hlist p.arrows
      have hbound : ∀ w : P, cnt w < K + 1 := by
        intro w
        have hsingle : (cnt w : NNReal) * w.1 ≤ ∑ u : P, (cnt u : NNReal) * u.1 :=
          Finset.single_le_sum (f := fun u : P ↦ (cnt u : NNReal) * u.1)
            (fun _ _ ↦ zero_le) (Finset.mem_univ w)
        have hmul : (cnt w : NNReal) * ε ≤ M := by
          calc (cnt w : NNReal) * ε
              ≤ (cnt w : NNReal) * w.1 := mul_le_mul_of_nonneg_left (hε_le w.1 w.2) zero_le
            _ ≤ ∑ u : P, (cnt u : NNReal) * u.1 := hsingle
            _ = G.walkWeight p := hsum.symm
            _ ≤ M := hle
        have hεr : (0 : ℝ) < (ε : ℝ) := hε_pos
        have hdiv : (cnt w : ℝ) ≤ (M : ℝ) / (ε : ℝ) :=
          (le_div_iff₀ hεr).2 (by exact_mod_cast hmul)
        have hfl : cnt w ≤ Nat.floor ((M : ℝ) / (ε : ℝ)) := Nat.le_floor hdiv
        omega
      exact ⟨fun w ↦ ⟨cnt w, hbound w⟩, hsum.symm⟩
    exact (Set.finite_range eval).subset himg
  · have hall0 : ∀ {v : V} (p : G.Walk s v), G.walkWeight p = 0 := by
      intro v p
      induction p using Walk.induction with
      | nil => simp
      | @cons a b p e ih =>
        rw [walkWeight_cons, ih, zero_add]
        by_contra hne
        have hpos : 0 < G.weight a b := pos_iff_ne_zero.2 hne
        exact hP ⟨G.weight a b, Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨(a, b), G.mem_edges.2 e.down, rfl⟩, hpos⟩⟩
    have himg : {x : NNReal | ∃ v : V, ∃ p : G.Walk s v, G.walkWeight p = x ∧ x ≤ M} ⊆ {0} := by
      rintro x ⟨v, p, rfl, _⟩
      exact Set.mem_singleton_iff.2 (hall0 p)
    exact (Set.finite_singleton 0).subset himg

/-- Invariant maintained across the outer bucket loop of repaired $\Delta$-stepping
(`main.tex:546-564`) at bucket index `i`. -/
structure DeltaInv (s : V) (Δ : NNReal) (i : ℕ) (st : DeltaState V) : Prop where
  /-- Every finite tentative distance is realized by a walk from `s`, and `d[s] = 0`. -/
  sound : G.IsSoundDist s st.dist
  /-- Every vertex in `B[k]` has `k ≥ i` and finite distance belonging to bucket `k`. -/
  bucket_mem : ∀ k v, v ∈ st.buckets k →
    i ≤ k ∧ ∃ x : NNReal, st.dist v = (x : ENNReal) ∧ bucketOf Δ x = k
  /-- Every vertex at distance `< i * Δ` already has its exact shortest-path distance. -/
  settled_exact : ∀ v, G.dist s v < ((i : NNReal) * Δ : ENNReal) → st.dist v = G.dist s v
  /-- Every vertex with tentative distance `< i * Δ` has all outgoing edges relaxed. -/
  settled_relaxed : ∀ u, st.dist u < ((i : NNReal) * Δ : ENNReal) →
    ∀ v, G.digraph.Adj u v → st.dist v ≤ st.dist u + (G.weight u v : ENNReal)
  /-- Every unsettled vertex with finite tentative distance `≥ i * Δ` resides in its bucket. -/
  in_bucket : ∀ v (x : NNReal), st.dist v = (x : ENNReal) →
    ((i : NNReal) * Δ : ENNReal) ≤ st.dist v → v ∈ st.buckets (bucketOf Δ x)

/-- Invariant maintained inside the inner `do ... while B[i] ≠ ∅` loop on bucket `i`, tracking the
set `pending` of vertices from `B₀` whose light edges have not yet been relaxed in the current
iteration. -/
private structure DeltaInnerInv [Fintype V] [DecidableRel G.digraph.Adj] (s : V) (Δ : NNReal)
    (i : ℕ) (st : DeltaState V) (R pending : Finset V) : Prop where
  sound : G.IsSoundDist s st.dist
  bucket_mem : ∀ k v, v ∈ st.buckets k →
    i ≤ k ∧ ∃ x : NNReal, st.dist v = (x : ENNReal) ∧ bucketOf Δ x = k
  settled_exact : ∀ v, G.dist s v < ((i : NNReal) * Δ : ENNReal) → st.dist v = G.dist s v
  settled_relaxed : ∀ u, st.dist u < ((i : NNReal) * Δ : ENNReal) →
    ∀ v, G.digraph.Adj u v → st.dist v ≤ st.dist u + (G.weight u v : ENNReal)
  R_range : ∀ u ∈ R, ((i : NNReal) * Δ : ENNReal) ≤ st.dist u ∧
    st.dist u < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal)
  light_relaxed_of_R : ∀ u ∈ R, u ∉ st.buckets i → u ∉ pending →
    ∀ v, (u, v) ∈ G.lightEdges Δ → st.dist v ≤ st.dist u + (G.weight u v : ENNReal)
  bucket_or_R : ∀ v (x : NNReal), st.dist v = (x : ENNReal) →
    ((i : NNReal) * Δ : ENNReal) ≤ st.dist v →
    v ∈ st.buckets (bucketOf Δ x) ∨ (bucketOf Δ x = i ∧ v ∈ R)

/-- Initial $\Delta$-stepping state: `d = initDist s`, `B[0] = {s}`, and `B[k] = ∅` for `k > 0`
(`main.tex:545`). -/
def deltaInit [DecidableEq V] (s : V) : DeltaState V :=
  ⟨initDist s, fun k ↦ if k = 0 then {s} else ∅⟩

/-- `DeltaInv` holds initially at `i = 0`. -/
theorem DeltaInv.init [DecidableEq V] (s : V) (Δ : NNReal) :
    G.DeltaInv s Δ 0 (deltaInit s) where
  sound := G.isSoundDist_initDist s
  bucket_mem k v hv := by
    by_cases hk : k = 0
    · subst hk
      have hvs : v = s := by simpa [deltaInit] using hv
      subst hvs
      exact ⟨le_rfl, 0, by simp [deltaInit], by simp⟩
    · simp [deltaInit, hk] at hv
  settled_exact v hv := by simp at hv
  settled_relaxed u hu := by simp at hu
  in_bucket v x hx _ := by
    by_cases hvs : v = s
    · subst hvs
      have hx0 : x = 0 := by
        have : (0 : ENNReal) = (x : ENNReal) := by simpa [deltaInit] using hx
        exact_mod_cast this.symm
      subst hx0
      simp [deltaInit]
    · simp [deltaInit, hvs] at hx

/-- Lifting `DeltaInv` into `DeltaInnerInv` with `R = ∅, pending = ∅`. -/
private theorem DeltaInv.toInner [Fintype V] [DecidableRel G.digraph.Adj] {s : V} {Δ : NNReal}
    {i : ℕ} {st : DeltaState V} (h : G.DeltaInv s Δ i st) :
    G.DeltaInnerInv s Δ i st ∅ ∅ where
  sound := h.sound
  bucket_mem := h.bucket_mem
  settled_exact := h.settled_exact
  settled_relaxed := h.settled_relaxed
  R_range _ hu := (Finset.notMem_empty _ hu).elim
  light_relaxed_of_R _ hu := (Finset.notMem_empty _ hu).elim
  bucket_or_R v x hx hge := Or.inl (h.in_bucket v x hx hge)

/-- Single guarded edge relaxation preserves `DeltaInnerInv` for any edge `(u, v) ∈ E`. -/
private theorem DeltaInnerInv.relaxEdge [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {Δ : NNReal} (hΔ : 0 < Δ) {i : ℕ} {st : DeltaState V} {R pending : Finset V}
    (h : G.DeltaInnerInv s Δ i st R pending) {u v : V} (huv : G.digraph.Adj u v) :
    G.DeltaInnerInv s Δ i (G.deltaRelaxEdge Δ u v st) R pending := by
  unfold deltaRelaxEdge
  split_ifs with hlt
  · cases hau : st.dist u with
    | top =>
      rw [hau, top_add] at hlt
      exact (not_lt_of_ge le_top hlt).elim
    | coe au =>
      let y : NNReal := au + G.weight u v
      have hnew_eq : st.dist u + (G.weight u v : ENNReal) = (y : ENNReal) := by
        rw [hau, ← ENNReal.coe_add]
      have hsound' : G.IsSoundDist s (Function.update st.dist v (y : ENNReal)) := by
        rw [← hnew_eq, ← G.relaxEdge_eq_update_of_lt hlt]
        exact h.sound.relaxEdge G huv
      have hy_ge : ((i : NNReal) * Δ : ENNReal) ≤ (y : ENNReal) := by
        by_contra hylt
        push Not at hylt
        have hdist_lt : G.dist s v < ((i : NNReal) * Δ : ENNReal) :=
          (hsound'.dist_le G v).trans_lt (by simpa using hylt)
        have heq := h.settled_exact v hdist_lt
        have hle : G.dist s v ≤ (y : ENNReal) := by simpa using hsound'.dist_le G v
        rw [hnew_eq, heq] at hlt
        exact (hlt.trans_le hle).false
      have hby_ge : i ≤ bucketOf Δ y := by
        have h1 : (i : NNReal) * Δ ≤ y := by exact_mod_cast hy_ge
        have h2 := lt_succ_bucketOf_mul hΔ y
        have hlt_n : (i : NNReal) * Δ < ((bucketOf Δ y + 1 : ℕ) : NNReal) * Δ := h1.trans_lt h2
        have : (i : NNReal) < ((bucketOf Δ y + 1 : ℕ) : NNReal) := lt_of_mul_lt_mul_right' hlt_n
        have : i < bucketOf Δ y + 1 := by exact_mod_cast this
        omega
      let b1 := removeFromBucket Δ v (st.dist v) st.buckets
      let b2 := insertIntoBucket Δ v (y : ENNReal) b1
      have hb1_v_not : ∀ k, v ∉ b1 k := by
        intro k hvmem
        dsimp only [b1] at hvmem
        unfold removeFromBucket at hvmem
        cases hv0 : st.dist v with
        | top =>
          rw [hv0] at hvmem
          change v ∈ st.buckets k at hvmem
          obtain ⟨_, x, hx, _⟩ := h.bucket_mem k v hvmem
          rw [hv0] at hx
          exact ENNReal.top_ne_coe hx
        | coe x =>
          rw [hv0] at hvmem
          change v ∈ Function.update st.buckets (bucketOf Δ x)
            (st.buckets (bucketOf Δ x) \ {v}) k at hvmem
          by_cases hk : k = bucketOf Δ x
          · subst hk; simp at hvmem
          · simp only [Function.update_of_ne hk] at hvmem
            obtain ⟨_, x', hx', hkx'⟩ := h.bucket_mem k v hvmem
            rw [hv0, ENNReal.coe_inj] at hx'
            subst hx'
            exact hk hkx'.symm
      have hb2_mem : ∀ k w, w ∈ b2 k ↔
          (w = v ∧ k = bucketOf Δ y) ∨ (w ≠ v ∧ w ∈ st.buckets k) := by
        intro k w
        by_cases hwv : w = v
        · subst hwv
          dsimp only [b2]
          unfold insertIntoBucket
          change w ∈ Function.update b1 (bucketOf Δ y) (insert w (b1 (bucketOf Δ y))) k ↔ _
          by_cases hk : k = bucketOf Δ y
          · subst hk; simp
          · simp [hk, hb1_v_not k]
        · dsimp only [b2, b1]
          rw [mem_insertIntoBucket_of_ne Δ hwv, mem_removeFromBucket_of_ne Δ hwv]
          simp [hwv]
      have hgoal_eq :
          (⟨Function.update st.dist v ((au : ENNReal) + (G.weight u v : ENNReal)),
            insertIntoBucket Δ v ((au : ENNReal) + (G.weight u v : ENNReal))
              (removeFromBucket Δ v (st.dist v) st.buckets)⟩ : DeltaState V) =
          ⟨Function.update st.dist v (y : ENNReal), b2⟩ := by
        simp only [← hau, hnew_eq, b2, b1]
      dsimp only
      rw [hgoal_eq]
      refine ⟨hsound', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k w hwm
        rcases (hb2_mem k w).1 hwm with ⟨rfl, rfl⟩ | ⟨hwv, hwm'⟩
        · exact ⟨hby_ge, y, by simp, rfl⟩
        · obtain ⟨hk, x, hx, hbx⟩ := h.bucket_mem k w hwm'
          exact ⟨hk, x, by simp [hwv, hx], hbx⟩
      · intro w hw
        dsimp only
        have hvw : w ≠ v := by
          rintro rfl
          have hst : st.dist w = G.dist s w := h.settled_exact w hw
          have hlt' : (y : ENNReal) < ((i : NNReal) * Δ : ENNReal) := by
            rw [← hnew_eq]; exact hlt.trans (hst ▸ hw)
          exact (not_lt.2 hy_ge) hlt'
        rw [Function.update_of_ne hvw]
        exact h.settled_exact w hw
      · intro a ha b hab
        dsimp only at ha ⊢
        have hav : a ≠ v := by
          rintro rfl
          simp only [Function.update_self] at ha
          exact (not_lt.2 hy_ge) ha
        rw [Function.update_of_ne hav] at ha ⊢
        have hle_b : Function.update st.dist v (y : ENNReal) b ≤ st.dist b := by
          by_cases hbv : b = v
          · subst hbv; simpa [hnew_eq] using hlt.le
          · simp [hbv]
        exact hle_b.trans (h.settled_relaxed a ha b hab)
      · intro a haR
        dsimp only
        by_cases hav : a = v
        · subst hav
          simp only [Function.update_self]
          exact ⟨hy_ge, (hnew_eq ▸ hlt).trans (h.R_range a haR).2⟩
        · rw [Function.update_of_ne hav]
          exact h.R_range a haR
      · intro a haR haNot haPend b hlight
        dsimp only at haNot ⊢
        have hav : a ≠ v := by
          rintro rfl
          have hylt : y < ((i + 1 : ℕ) : NNReal) * Δ := by
            have : (y : ENNReal) < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) :=
              (hnew_eq ▸ hlt).trans (h.R_range a haR).2
            exact_mod_cast this
          have hby : bucketOf Δ y = i :=
            (bucketOf_eq_iff hΔ).2 ⟨by exact_mod_cast hy_ge, hylt⟩
          exact haNot ((hb2_mem i a).2 (Or.inl ⟨rfl, hby.symm⟩))
        rw [Function.update_of_ne hav]
        have haNotOld : a ∉ st.buckets i := fun hmem ↦
          haNot ((hb2_mem i a).2 (Or.inr ⟨hav, hmem⟩))
        have hle_b : Function.update st.dist v (y : ENNReal) b ≤ st.dist b := by
          by_cases hbv : b = v
          · subst hbv; simpa [hnew_eq] using hlt.le
          · simp [hbv]
        exact hle_b.trans (h.light_relaxed_of_R a haR haNotOld haPend b hlight)
      · intro w x hx hge
        dsimp only at hx hge ⊢
        by_cases hwv : w = v
        · subst hwv
          simp only [Function.update_self, ENNReal.coe_inj] at hx
          subst hx
          exact Or.inl ((hb2_mem _ w).2 (Or.inl ⟨rfl, rfl⟩))
        · rw [Function.update_of_ne hwv] at hx hge
          rcases h.bucket_or_R w x hx hge with hbm | hr
          · exact Or.inl ((hb2_mem _ w).2 (Or.inr ⟨hwv, hbm⟩))
          · exact Or.inr hr
  · exact h

/-- `deltaRelaxRequests` preserves `DeltaInnerInv` when `E₀ ⊆ G.edges`. -/
private theorem DeltaInnerInv.relaxRequests [Fintype V] [DecidableEq V]
    [DecidableRel G.digraph.Adj] {s : V} {Δ : NNReal} (hΔ : 0 < Δ) {i : ℕ} {E₀ : Finset (V × V)}
    (hE : E₀ ⊆ G.edges) (u : V) {st : DeltaState V} {R pending : Finset V}
    (h : G.DeltaInnerInv s Δ i st R pending) :
    G.DeltaInnerInv s Δ i (G.deltaRelaxRequests Δ E₀ u st) R pending := by
  unfold WeightedDigraph.deltaRelaxRequests
  exact List.foldlRecOn (motive := fun acc ↦ G.DeltaInnerInv s Δ i acc R pending) _ _ h
    fun _ hb e he ↦
      hb.relaxEdge G hΔ (G.mem_edges.1 (hE (Finset.mem_filter.1 (Finset.mem_toList.1 he)).1))

/-- Processing light edges out of `u ∈ R` removes `u` from `pending`. -/
private theorem DeltaInnerInv.relaxLight_erase [Fintype V] [DecidableEq V]
    [DecidableRel G.digraph.Adj] {s : V} {Δ : NNReal} (hΔ : 0 < Δ) {i : ℕ} {st : DeltaState V}
    {R pending : Finset V} (h : G.DeltaInnerInv s Δ i st R pending) {u : V} (huR : u ∈ R) :
    G.DeltaInnerInv s Δ i (G.deltaRelaxRequests Δ (G.lightEdges Δ) u st) R (pending.erase u) := by
  have h1 := h.relaxRequests G hΔ (E₀ := G.lightEdges Δ)
    (fun e he ↦ G.mem_edges.2 (G.mem_lightEdges.1 he).1) u
  refine ⟨h1.sound, h1.bucket_mem, h1.settled_exact, h1.settled_relaxed, h1.R_range, ?_,
    h1.bucket_or_R⟩
  intro a haR haNot haPend v hlight
  by_cases hau : a = u
  · subst hau
    have hle : (G.deltaRelaxRequests Δ (G.lightEdges Δ) a st).dist v ≤
        st.dist a + (G.weight a v : ENNReal) :=
      G.deltaRelaxRequests_apply_le Δ hlight st
    have heq : (G.deltaRelaxRequests Δ (G.lightEdges Δ) a st).dist a = st.dist a := by
      apply le_antisymm (G.deltaRelaxRequests_dist_le Δ _ a st a)
      by_contra hlt
      push Not at hlt
      have ha_range := h1.R_range a huR
      cases hy : (G.deltaRelaxRequests Δ (G.lightEdges Δ) a st).dist a with
      | top => exact (not_lt_of_ge le_top) (hy ▸ ha_range.2)
      | coe y =>
        have hby : bucketOf Δ y = i := (bucketOf_eq_iff hΔ).2
          ⟨by exact_mod_cast (hy ▸ ha_range.1), by exact_mod_cast (hy ▸ ha_range.2)⟩
        have hmem : a ∈ (G.deltaRelaxRequests Δ (G.lightEdges Δ) a st).buckets (bucketOf Δ y) := by
          unfold WeightedDigraph.deltaRelaxRequests at hy hlt ⊢
          exact G.foldl_deltaRelaxEdge_mem_bucket_of_lt Δ _ st a y hy hlt
        exact haNot (hby ▸ hmem)
    exact heq ▸ hle
  · have haPend' : a ∉ pending := fun hm ↦ haPend (Finset.mem_erase.2 ⟨hau, hm⟩)
    exact h1.light_relaxed_of_R a haR haNot haPend' v hlight

/-- One inner-loop step `deltaInnerStep` preserves `DeltaInnerInv · · · · · ∅`. -/
private theorem deltaInnerStep_preserves [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {Δ : NNReal} (hΔ : 0 < Δ) {i : ℕ} {st : DeltaState V} {R : Finset V}
    (h : G.DeltaInnerInv s Δ i st R ∅) :
    G.DeltaInnerInv s Δ i (G.deltaInnerStep Δ i (st, R)).1 (G.deltaInnerStep Δ i (st, R)).2 ∅ := by
  unfold deltaInnerStep
  dsimp only
  let b0 := st.buckets i
  let stCleared : DeltaState V := ⟨st.dist, Function.update st.buckets i ∅⟩
  have hcle : G.DeltaInnerInv s Δ i stCleared (R ∪ b0) b0 := by
    refine ⟨h.sound, ?_, h.settled_exact, h.settled_relaxed, ?_, ?_, ?_⟩
    · intro k v hv
      dsimp only [stCleared] at hv
      by_cases hk : k = i
      · subst hk; simp at hv
      · simp only [Function.update_of_ne hk] at hv
        exact h.bucket_mem k v hv
    · intro u hu
      rcases Finset.mem_union.1 hu with huR | hub0
      · exact h.R_range u huR
      · obtain ⟨_, x, hx, hbx⟩ := h.bucket_mem i u hub0
        obtain ⟨hle, hlt⟩ := (bucketOf_eq_iff hΔ).1 hbx
        rw [hx]
        exact ⟨by exact_mod_cast hle, by exact_mod_cast hlt⟩
    · intro u hu _ hub0 v hlight
      rcases Finset.mem_union.1 hu with huR | hum
      · exact h.light_relaxed_of_R u huR hub0 (Finset.notMem_empty u) v hlight
      · exact (hub0 hum).elim
    · intro v x hx hge
      rcases h.bucket_or_R v x hx hge with hbm | ⟨hb, hvR⟩
      · by_cases hbx : bucketOf Δ x = i
        · have hbm' : v ∈ b0 := by dsimp only [b0]; rwa [hbx] at hbm
          exact Or.inr ⟨hbx, Finset.mem_union_right _ hbm'⟩
        · exact Or.inl (by dsimp only [stCleared]; rw [Function.update_of_ne hbx]; exact hbm)
      · exact Or.inr ⟨hb, Finset.mem_union_left _ hvR⟩
  have hfold : ∀ (l : List V) (acc : DeltaState V) (pend : Finset V),
      (∀ u ∈ l, u ∈ R ∪ b0) →
      G.DeltaInnerInv s Δ i acc (R ∪ b0) pend →
      G.DeltaInnerInv s Δ i
        (l.foldl (fun a u ↦ G.deltaRelaxRequests Δ (G.lightEdges Δ) u a) acc)
        (R ∪ b0) (pend \ l.toFinset) := by
    intro l
    induction l with
    | nil =>
      intro acc pend _ hacc
      simpa using hacc
    | cons u l ih =>
      intro acc pend hl hacc
      rw [List.foldl_cons]
      have huR : u ∈ R ∪ b0 := hl u (List.mem_cons_self ..)
      have h1 := hacc.relaxLight_erase G hΔ huR
      have hres := ih _ (pend.erase u) (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) h1
      have hset : pend.erase u \ l.toFinset = pend \ (u :: l).toFinset := by
        ext x; simp [and_assoc, and_left_comm, not_or]
      exact hset ▸ hres
  have hres := hfold b0.toList stCleared b0
    (fun u hu ↦ Finset.mem_union_right _ (Finset.mem_toList.1 hu)) hcle
  have hempty : b0 \ b0.toList.toFinset = ∅ := by
    ext x; simp
  rwa [hempty] at hres

/-- Inner-loop termination: starting from any state satisfying `DeltaInv s Δ i st`, iterating
`deltaInnerStep Δ i` reaches `buckets i = ∅` in finitely many steps (`main.tex:549-556`). -/
theorem exists_deltaInner_empty [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {Δ : NNReal} (hΔ : 0 < Δ) {i : ℕ} {st : DeltaState V} (h : G.DeltaInv s Δ i st) :
    ∃ k : ℕ, ((G.deltaInnerStep Δ i)^[k] (st, ∅)).1.buckets i = ∅ := by
  classical
  let M : NNReal := ((i + 1 : ℕ) : NNReal) * Δ
  let Wfin : Finset NNReal := (G.finite_walkWeights_le s M).toFinset
  let Φ (s' : DeltaState V) : ℕ :=
    ∑ v : V, (Wfin.filter (fun (x : NNReal) ↦ (x : ENNReal) < s'.dist v)).card
  have hstep_dec : ∀ (p : DeltaState V × Finset V),
      G.DeltaInnerInv s Δ i p.1 p.2 ∅ →
      (G.deltaInnerStep Δ i p).1.buckets i = ∅ ∨ Φ (G.deltaInnerStep Δ i p).1 < Φ p.1 := by
    intro ⟨s0, R0⟩ hinv
    let res := G.deltaInnerStep Δ i (s0, R0)
    by_cases hem : res.1.buckets i = ∅
    · exact Or.inl hem
    · right
      obtain ⟨w, hwmem⟩ := Finset.nonempty_iff_ne_empty.2 hem
      have hinv' : G.DeltaInnerInv s Δ i res.1 res.2 ∅ := G.deltaInnerStep_preserves hΔ hinv
      obtain ⟨_, y, hy, hby⟩ := hinv'.bucket_mem i w hwmem
      have hyM : y ≤ M := (lt_succ_bucketOf_mul hΔ y).le.trans (by rw [hby])
      have hyW : y ∈ Wfin := by
        rw [Set.Finite.mem_toFinset]
        obtain ⟨q, hq⟩ := hinv'.sound.exists_walk G hy
        exact ⟨w, q, hq, hyM⟩
      have hle_all : res.1.dist ≤ s0.dist := by
        unfold res deltaInnerStep
        dsimp only
        exact List.foldlRecOn (motive := fun (a : DeltaState V) ↦ a.dist ≤ s0.dist) _ _ le_rfl
          fun _ hb u _ ↦ (G.deltaRelaxRequests_dist_le Δ _ u _).trans hb
      have hlt_w : res.1.dist w < s0.dist w := by
        apply lt_of_le_of_ne (hle_all w)
        intro heq
        have hnot_ins : ∀ (l : List V) (a0 : DeltaState V),
            (l.foldl (fun a u ↦ G.deltaRelaxRequests Δ (G.lightEdges Δ) u a) a0).dist w =
              a0.dist w →
            w ∉ a0.buckets i →
            w ∉ (l.foldl (fun a u ↦ G.deltaRelaxRequests Δ (G.lightEdges Δ) u a) a0).buckets i
          := by
          intro l
          induction l with
          | nil => intro _ _ hnot; exact hnot
          | cons u l ihl =>
            intro a0 haeq hnot
            rw [List.foldl_cons] at haeq ⊢
            let a1 := G.deltaRelaxRequests Δ (G.lightEdges Δ) u a0
            have h1 : a1.dist w ≤ a0.dist w := G.deltaRelaxRequests_dist_le Δ _ u a0 w
            have h2 : (l.foldl (fun a x ↦ G.deltaRelaxRequests Δ (G.lightEdges Δ) x a) a1).dist w ≤
                a1.dist w :=
              List.foldlRecOn (motive := fun (a : DeltaState V) ↦ a.dist w ≤ a1.dist w) l _ le_rfl
                fun _ hb x _ ↦ (G.deltaRelaxRequests_dist_le Δ _ x _ w).trans hb
            have ha1eq : a1.dist w = a0.dist w := le_antisymm h1 (haeq ▸ h2)
            have hnot1 : w ∉ a1.buckets i := by
              unfold a1 deltaRelaxRequests at ha1eq ⊢
              exact mt (G.foldl_deltaRelaxEdge_bucket_iff Δ _ a0 w i ha1eq).1 hnot
            exact ihl a1 (haeq.trans ha1eq.symm) hnot1
        exact hnot_ins (s0.buckets i).toList ⟨s0.dist, Function.update s0.buckets i ∅⟩ heq
          (by simp) hwmem
      refine Finset.sum_lt_sum ?_ ⟨w, Finset.mem_univ w, ?_⟩
      · intro v _
        refine Finset.card_le_card fun x hx ↦ ?_
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans_le (hle_all v)⟩
      · refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨y, ?_, ?_⟩)
        · intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans_le (hle_all w)⟩
        · exact Finset.mem_filter.2 ⟨hyW, hy ▸ hlt_w⟩
        · simp only [Finset.mem_filter, not_and, not_lt]
          intro _
          exact hy.le
  suffices ∀ n (p : DeltaState V × Finset V),
      G.DeltaInnerInv s Δ i p.1 p.2 ∅ → Φ p.1 ≤ n →
      ∃ k : ℕ, ((G.deltaInnerStep Δ i)^[k] p).1.buckets i = ∅ from
    this (Φ st) (st, ∅) h.toInner le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp hle
    rcases hstep_dec p hp with hem | hlt
    · exact ⟨1, by simpa using hem⟩
    · omega
  | succ n ih =>
    intro p hp hle
    rcases hstep_dec p hp with hem | hlt
    · exact ⟨1, by simpa using hem⟩
    · obtain ⟨k, hk⟩ := ih (G.deltaInnerStep Δ i p) (G.deltaInnerStep_preserves hΔ hp) (by omega)
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- Run the inner light-edge loop on bucket `i` until `B[i] = ∅` (`main.tex:549-556`). -/
noncomputable def deltaInnerFinish [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (Δ : NNReal) (i : ℕ) (st : DeltaState V) : DeltaState V × Finset V := by
  classical
  exact
    if h : ∃ k : ℕ, ((G.deltaInnerStep Δ i)^[k] (st, ∅)).1.buckets i = ∅ then
      (G.deltaInnerStep Δ i)^[Nat.find h] (st, ∅)
    else
      (st, ∅)

/-- One complete outer bucket phase at index `i` (`main.tex:547-563`): drain bucket `i` via
light edges into `R`, then relax all heavy edges out of `R`. -/
noncomputable def deltaOuterStep [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (Δ : NNReal) (i : ℕ) (st : DeltaState V) : DeltaState V :=
  let res := G.deltaInnerFinish Δ i st
  res.2.toList.foldl (fun acc u ↦ G.deltaRelaxRequests Δ (G.heavyEdges Δ) u acc) res.1

/-- **Bucket-phase invariant preservation**: processing bucket `i` via `deltaOuterStep` advances
`DeltaInv s Δ i` to `DeltaInv s Δ (i + 1)` (`main.tex:546-564`). -/
theorem DeltaInv.outerStep [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {s : V} {Δ : NNReal} (hΔ : 0 < Δ) {i : ℕ} {st : DeltaState V} (h : G.DeltaInv s Δ i st) :
    G.DeltaInv s Δ (i + 1) (G.deltaOuterStep Δ i st) := by
  classical
  have hex : ∃ k : ℕ, ((G.deltaInnerStep Δ i)^[k] (st, ∅)).1.buckets i = ∅ :=
    G.exists_deltaInner_empty hΔ h
  have hfin_eq : G.deltaInnerFinish Δ i st = (G.deltaInnerStep Δ i)^[Nat.find hex] (st, ∅) := by
    unfold deltaInnerFinish
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hinv_iter : ∀ k, G.DeltaInnerInv s Δ i
      ((G.deltaInnerStep Δ i)^[k] (st, ∅)).1 ((G.deltaInnerStep Δ i)^[k] (st, ∅)).2 ∅ := by
    intro k
    induction k with
    | zero => exact h.toInner
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact G.deltaInnerStep_preserves hΔ ih
  let st1 := (G.deltaInnerFinish Δ i st).1
  let R := (G.deltaInnerFinish Δ i st).2
  have hinv1 : G.DeltaInnerInv s Δ i st1 R ∅ := by
    dsimp only [st1, R]
    rw [hfin_eq]
    exact hinv_iter (Nat.find hex)
  have hbi_empty : st1.buckets i = ∅ := by
    dsimp only [st1]
    rw [hfin_eq]
    exact Nat.find_spec hex
  have hheavy_preserve : ∀ (l : List V) (acc : DeltaState V),
      (∀ u ∈ l, u ∈ R) →
      G.DeltaInnerInv s Δ i acc R ∅ →
      acc.buckets i = ∅ →
      (∀ u ∈ R, acc.dist u = st1.dist u) →
      let res := l.foldl (fun a u ↦ G.deltaRelaxRequests Δ (G.heavyEdges Δ) u a) acc
      G.DeltaInnerInv s Δ i res R ∅ ∧
      res.buckets i = ∅ ∧
      (∀ u ∈ R, res.dist u = st1.dist u) ∧
      (∀ u ∈ l, ∀ v, (u, v) ∈ G.heavyEdges Δ → res.dist v ≤ st1.dist u + (G.weight u v : ENNReal))
    := by
    intro l
    induction l with
    | nil =>
      intro acc _ hacc hem hreq
      exact ⟨hacc, hem, hreq, fun _ hu ↦ (List.not_mem_nil hu).elim⟩
    | cons u l ih =>
      intro acc hl hacc hem hreq
      rw [List.foldl_cons]
      have huR : u ∈ R := hl u (List.mem_cons_self ..)
      have hsingle : ∀ (es : List (V × V)) (t0 : DeltaState V),
          (∀ e ∈ es, e ∈ G.heavyEdges Δ ∧ e.1 = u) →
          G.DeltaInnerInv s Δ i t0 R ∅ →
          t0.buckets i = ∅ →
          (∀ a ∈ R, t0.dist a = st1.dist a) →
          let t1 := es.foldl (fun a e ↦ G.deltaRelaxEdge Δ e.1 e.2 a) t0
          G.DeltaInnerInv s Δ i t1 R ∅ ∧ t1.buckets i = ∅ ∧
          (∀ a ∈ R, t1.dist a = st1.dist a) := by
        intro es
        induction es with
        | nil => intro t0 _ ht0 hte htr; exact ⟨ht0, hte, htr⟩
        | cons e es ihe =>
          intro t0 hes ht0 hte htr
          rw [List.foldl_cons]
          obtain ⟨he_heavy, he1⟩ := hes e (List.mem_cons_self ..)
          obtain ⟨he_adj, he_gt⟩ := G.mem_heavyEdges.1 he_heavy
          have ht1_inv := ht0.relaxEdge G hΔ he_adj
          have hsum_gt : (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) <
              t0.dist e.1 + (G.weight e.1 e.2 : ENNReal) := by
            rw [he1] at he_gt ⊢
            have hge := (ht0.R_range u huR).1
            have hgt' : ((i : NNReal) * Δ : ENNReal) + (Δ : ENNReal) <
                ((i : NNReal) * Δ : ENNReal) + (G.weight u e.2 : ENNReal) :=
              ENNReal.add_lt_add_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top i)
                ENNReal.coe_ne_top) (by exact_mod_cast he_gt)
            have hmul : (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) =
                ((i : NNReal) * Δ : ENNReal) + (Δ : ENNReal) := by
              rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
              congr 1
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            rw [hmul]
            exact hgt'.trans_le (add_le_add hge le_rfl)
          have hstep_eq : ∀ a ∈ R, (G.deltaRelaxEdge Δ e.1 e.2 t0).dist a = t0.dist a := by
            intro a haR
            unfold deltaRelaxEdge
            split_ifs with hc
            · have hne : a ≠ e.2 := by
                rintro rfl
                exact (not_lt.2 ((ht0.R_range e.2 haR).2.le.trans hsum_gt.le)) hc
              simp [hne]
            · rfl
          have hstep_em : (G.deltaRelaxEdge Δ e.1 e.2 t0).buckets i = ∅ := by
            ext w
            simp only [Finset.notMem_empty, iff_false]
            intro hwm
            by_cases hwe : w = e.2
            · subst hwe
              obtain ⟨_, x, hx, hbx⟩ := ht1_inv.bucket_mem i e.2 hwm
              have hxlt : (x : ENNReal) < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) := by
                have := (bucketOf_eq_iff hΔ).1 hbx |>.2
                exact_mod_cast this
              unfold deltaRelaxEdge at hx hwm
              split_ifs at hx hwm with hc
              · dsimp only at hx
                rw [Function.update_self] at hx
                exact (not_lt.2 (hx ▸ hsum_gt).le) hxlt
              · rw [hte] at hwm; simp at hwm
            · have hm0 := (G.deltaRelaxEdge_mem_buckets_of_ne Δ e.1 e.2 t0 hwe i).1 hwm
              rw [hte] at hm0; simp at hm0
          exact ihe _ (fun x hx ↦ hes x (List.mem_cons_of_mem _ hx)) ht1_inv hstep_em
            (fun a ha ↦ (hstep_eq a ha).trans (htr a ha))
      let acc1 := G.deltaRelaxRequests Δ (G.heavyEdges Δ) u acc
      obtain ⟨hacc1, hem1, hreq1⟩ := hsingle _ acc
        (fun e he ↦ Finset.mem_filter.1 (Finset.mem_toList.1 he)) hacc hem hreq
      obtain ⟨hres_inv, hres_em, hres_req, hres_hvy⟩ :=
        ih acc1 (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) hacc1 hem1 hreq1
      refine ⟨hres_inv, hres_em, hres_req, ?_⟩
      intro a ha v hhv
      rcases List.mem_cons.1 ha with rfl | ha'
      · have hle_tail :
            (l.foldl (fun x y ↦ G.deltaRelaxRequests Δ (G.heavyEdges Δ) y x) acc1).dist ≤
              acc1.dist :=
          List.foldlRecOn (motive := fun (x : DeltaState V) ↦ x.dist ≤ acc1.dist) l _ le_rfl
            fun _ hb y _ ↦ (G.deltaRelaxRequests_dist_le Δ _ y _).trans hb
        calc (l.foldl (fun x y ↦ G.deltaRelaxRequests Δ (G.heavyEdges Δ) y x) acc1).dist v
            ≤ acc1.dist v := hle_tail v
          _ ≤ acc.dist a + (G.weight a v : ENNReal) := G.deltaRelaxRequests_apply_le Δ hhv acc
          _ = st1.dist a + (G.weight a v : ENNReal) := by rw [hreq a huR]
      · exact hres_hvy a ha' v hhv
  let st2 := G.deltaOuterStep Δ i st
  have hst2 : st2 = R.toList.foldl
      (fun a u ↦ G.deltaRelaxRequests Δ (G.heavyEdges Δ) u a) st1 := rfl
  obtain ⟨hinv2, hbi2, hreq2, hhvy2⟩ :=
    hheavy_preserve R.toList st1 (fun u hu ↦ Finset.mem_toList.1 hu) hinv1 hbi_empty (fun _ _ ↦ rfl)
  rw [← hst2] at hinv2 hbi2 hreq2 hhvy2
  change G.DeltaInv s Δ (i + 1) st2
  have hrel_succ : ∀ u, st2.dist u < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) →
      ∀ v, G.digraph.Adj u v → st2.dist v ≤ st2.dist u + (G.weight u v : ENNReal) := by
    intro u hu v hadj
    by_cases hlt_i : st2.dist u < ((i : NNReal) * Δ : ENNReal)
    · exact hinv2.settled_relaxed u hlt_i v hadj
    · have hge_i : ((i : NNReal) * Δ : ENNReal) ≤ st2.dist u := not_lt.1 hlt_i
      cases hx : st2.dist u with
      | top => exact (not_lt_of_ge le_top (hx ▸ hu)).elim
      | coe x =>
        have hbx : bucketOf Δ x = i :=
          (bucketOf_eq_iff hΔ).2 ⟨by exact_mod_cast (hx ▸ hge_i), by exact_mod_cast (hx ▸ hu)⟩
        have huR : u ∈ R := by
          rcases hinv2.bucket_or_R u x hx hge_i with hbm | ⟨_, hur⟩
          · rw [hbx, hbi2] at hbm; simp at hbm
          · exact hur
        rw [← hx]
        by_cases hleΔ : G.weight u v ≤ Δ
        · exact hinv2.light_relaxed_of_R u huR (by rw [hbi2]; simp) (Finset.notMem_empty u) v
            (G.mem_lightEdges.2 ⟨hadj, hleΔ⟩)
        · have hgtΔ : Δ < G.weight u v := not_le.1 hleΔ
          rw [hreq2 u huR]
          exact hhvy2 u (Finset.mem_toList.2 huR) v (G.mem_heavyEdges.2 ⟨hadj, hgtΔ⟩)
  have hexact_succ : ∀ v, G.dist s v < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) →
      st2.dist v = G.dist s v := by
    intro v hv
    obtain ⟨p, _, hpw⟩ := G.exists_isPath_dist_eq (G.dist_ne_top_iff.1 (ne_top_of_lt hv))
    have hwalk_eq : ∀ {w : V} (q : G.Walk s w),
        (G.walkWeight q : ENNReal) < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) →
        st2.dist w ≤ (G.walkWeight q : ENNReal) := by
      intro w q
      induction q using Walk.induction with
      | nil => intro _; simp [hinv2.sound.source]
      | @cons a b q e ih =>
        intro hqlt
        have hqle : (G.walkWeight q : ENNReal) ≤ (G.walkWeight (q.cons e) : ENNReal) := by
          rw [walkWeight_cons, ENNReal.coe_add]; exact le_self_add
        have ha : st2.dist a ≤ (G.walkWeight q : ENNReal) := ih (hqle.trans_lt hqlt)
        have halt : st2.dist a < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) :=
          ha.trans_lt (hqle.trans_lt hqlt)
        rw [walkWeight_cons, ENNReal.coe_add]
        exact (hrel_succ a halt b e.down).trans (add_le_add ha le_rfl)
    exact le_antisymm (hpw ▸ hwalk_eq p (hpw.symm ▸ hv)) (hinv2.sound.dist_le G v)
  refine ⟨hinv2.sound, ?_, hexact_succ, hrel_succ, ?_⟩
  · intro k v hv
    obtain ⟨hki, x, hx, hbx⟩ := hinv2.bucket_mem k v hv
    have hkne : k ≠ i := by rintro rfl; rw [hbi2] at hv; simp at hv
    exact ⟨by omega, x, hx, hbx⟩
  · intro v x hx hge
    have hge_i : ((i : NNReal) * Δ : ENNReal) ≤ st2.dist v := by
      refine le_trans ?_ hge
      exact_mod_cast mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) zero_le
    rcases hinv2.bucket_or_R v x hx hge_i with hbm | ⟨hbx, _⟩
    · exact hbm
    · exfalso
      have hlt : x < (((i + 1 : ℕ) : NNReal) * Δ) := (bucketOf_eq_iff hΔ).1 hbx |>.2
      have hlt' : (x : ENNReal) < (((i + 1 : ℕ) : NNReal) * Δ : ENNReal) := by exact_mod_cast hlt
      exact (not_lt.2 (hx ▸ hge)) hlt'

/-- An upper bound on the finite distance of every reachable vertex in `G`. -/
noncomputable def maxSimpleDistBound [Fintype V] [DecidableRel G.digraph.Adj] : NNReal :=
  (Fintype.card V : NNReal) * (G.edges.sup (fun e ↦ G.weight e.1 e.2))

/-- Every simple path in `G` has weight at most `maxSimpleDistBound`. -/
theorem walkWeight_le_maxSimpleDistBound [Fintype V] [DecidableRel G.digraph.Adj]
    {s v : V} {p : G.Walk s v} (hp : p.IsPath) :
    G.walkWeight p ≤ G.maxSimpleDistBound := by
  let wMax : NNReal := G.edges.sup (fun e ↦ G.weight e.1 e.2)
  have hwalk : ∀ {u : V} (q : G.Walk s u), G.walkWeight q ≤ (q.length : NNReal) * wMax := by
    intro u q
    induction q using Walk.induction with
    | nil => simp
    | @cons a b q e ih =>
      rw [walkWeight_cons, Walk.length_cons]
      have he : G.weight a b ≤ wMax :=
        Finset.le_sup (f := fun e : V × V ↦ G.weight e.1 e.2) (b := (a, b)) (G.mem_edges.2 e.down)
      calc G.walkWeight q + G.weight a b
          ≤ (q.length : NNReal) * wMax + wMax := add_le_add ih he
        _ = ((q.length + 1 : ℕ) : NNReal) * wMax := by push_cast; ring
  have hlen : p.length ≤ Fintype.card V := (G.isPath_length_lt_card hp).le
  exact (hwalk p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) zero_le)

/-- Full execution of repaired $\Delta$-stepping (`main.tex:545-564`) running through bucket
`bucketOf Δ G.maxSimpleDistBound`. -/
noncomputable def deltaSteppingRun [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    (Δ : NNReal) (s : V) : DeltaState V :=
  (List.range (bucketOf Δ G.maxSimpleDistBound + 1)).foldl
    (fun acc i ↦ G.deltaOuterStep Δ i acc) (deltaInit s)

/-- **Correctness of repaired $\Delta$-stepping (`alg:alg2`, `main.tex:513-568`)**: for any
`Δ > 0`, `deltaSteppingRun Δ s` computes the exact shortest-path distance `G.dist s v` for every
vertex `v ∈ V`. -/
theorem deltaSteppingRun_correct [Fintype V] [DecidableEq V] [DecidableRel G.digraph.Adj]
    {Δ : NNReal} (hΔ : 0 < Δ) (s v : V) :
    (G.deltaSteppingRun Δ s).dist v = G.dist s v := by
  have hinv : ∀ k : ℕ, G.DeltaInv s Δ k
      ((List.range k).foldl (fun acc i ↦ G.deltaOuterStep Δ i acc) (deltaInit s)) := by
    intro k
    induction k with
    | zero => exact DeltaInv.init G s Δ
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ih.outerStep G hΔ
  let N := bucketOf Δ G.maxSimpleDistBound + 1
  have hN : G.DeltaInv s Δ N (G.deltaSteppingRun Δ s) := hinv N
  by_cases hreach : G.dist s v = ⊤
  · rw [hreach]
    exact top_unique (hreach ▸ hN.sound.dist_le G v)
  · obtain ⟨p, hpp, hpw⟩ := G.exists_isPath_dist_eq (G.dist_ne_top_iff.1 hreach)
    have hlt : G.dist s v < ((N : NNReal) * Δ : ENNReal) := by
      rw [← hpw]
      have hle := G.walkWeight_le_maxSimpleDistBound hpp
      have hstrict : G.maxSimpleDistBound < ((N : NNReal) * Δ) := lt_succ_bucketOf_mul hΔ _
      exact_mod_cast hle.trans_lt hstrict
    exact hN.settled_exact v hlt

end WeightedDigraph

/-- Concrete 3-vertex cyclic digraph witnessing Section I.1–I.3 algorithms:
`0 → 1` (weight `2`, light for `Δ = 2`), `1 → 2` (weight `3`, heavy), `0 → 2` (weight `7`, heavy),
and `2 → 0` (weight `4`, heavy). -/
private def ssspAlgWitnessGraph : WeightedDigraph (Fin 3) where
  digraph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) }
  loopless := by
    intro v hv
    fin_cases v <;> simp at hv
  weight u v :=
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 3
    else if u = 0 ∧ v = 2 then 7
    else if u = 2 ∧ v = 0 then 4
    else 0

private instance instDecRelSSSPAlgWitness : DecidableRel ssspAlgWitnessGraph.digraph.Adj :=
  fun u v ↦
    inferInstanceAs
      (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- **Joint non-degenerate witness for Section I.1–I.3 algorithms**: on a 3-vertex cyclic weighted
digraph with both light (`ω ≤ 2`) and heavy (`ω > 2`) edges and shortest-path distance
`dist 0 2 = 5 < 7`, Dijkstra (`dijkstraRun`), Bellman-Ford (`bellmanFordRun`), Yen's algorithm
(`yenPass`), $\Delta$-stepping (`deltaSteppingRun`), and shortest-path predecessor reconstruction
(`IsShortestPathPredTree` / `reconstructPath`) all jointly apply and recover exact optimality. -/
theorem ssspAlgorithms_nondegenerate_witness :
    ∃ (G : WeightedDigraph (Fin 3)) (_ : DecidableRel G.digraph.Adj) (Δ : NNReal),
      0 < Δ ∧
      (G.lightEdges Δ).Nonempty ∧
      (G.heavyEdges Δ).Nonempty ∧
      G.dist 0 2 = (5 : NNReal) ∧
      (G.dijkstraRun 0).2 2 = (5 : NNReal) ∧
      WeightedDigraph.withTopToENNReal (G.bellmanFordRun 0 2) = (5 : NNReal) ∧
      ((G.yenPass (Fintype.equivFin (Fin 3)))^[(Fintype.card (Fin 3) + 1) / 2]
        (WeightedDigraph.initDist 0)) 2 = (5 : NNReal) ∧
      (G.deltaSteppingRun Δ 0).dist 2 = (5 : NNReal) ∧
      ∃ (pred : Fin 3 → Option (Fin 3)) (p : G.Walk 0 2),
        G.IsShortestPathPredTree 0 pred ∧ p.IsPath ∧
        (G.walkWeight p : ENNReal) = (5 : NNReal) ∧
        p.vertices = WeightedDigraph.reconstructPath 0 2 pred 3 := by
  let G := ssspAlgWitnessGraph
  have h01 : G.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.digraph.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  let p01 : G.Walk 0 1 := (ArrowWalk.nil (0 : Fin 3)).cons ⟨h01⟩
  let p02 : G.Walk 0 2 := p01.cons ⟨h12⟩
  have hw02 : G.walkWeight p02 = 5 := by
    change G.walkWeight (p01.cons ⟨h12⟩) = 5
    rw [G.walkWeight_cons]
    have hw01 : G.walkWeight p01 = 2 := by
      change G.walkWeight ((ArrowWalk.nil (0 : Fin 3)).cons ⟨h01⟩) = 2
      rw [G.walkWeight_cons, G.walkWeight_nil, zero_add]
      simp [G, ssspAlgWitnessGraph]
    rw [hw01]
    have hw12 : G.weight 1 2 = 3 := by simp [G, ssspAlgWitnessGraph]
    rw [hw12]; norm_num
  have hdist2 : G.dist 0 2 = (5 : NNReal) := by
    apply le_antisymm
    · rw [← hw02]; exact G.dist_le_walkWeight p02
    · refine G.le_dist_of_forall fun p ↦ ?_
      let _ : Quiver (Fin 3) := ⟨G.digraph.AdjHom⟩
      cases p with
      | @cons u _ q e =>
        have he := e.down
        fin_cases u
        · have hw02e : G.weight 0 2 = 7 := by simp [G, ssspAlgWitnessGraph]
          change ((5 : NNReal) : ENNReal) ≤ (G.walkWeight (ArrowWalk.cons q e) : ENNReal)
          rw [G.walkWeight_cons]
          change ((5 : NNReal) : ENNReal) ≤ ((G.walkWeight q + G.weight 0 2 : NNReal) : ENNReal)
          rw [hw02e]
          exact_mod_cast (show (5 : NNReal) ≤ G.walkWeight q + 7 by
            calc (5 : NNReal) ≤ 7 := by norm_num
              _ ≤ G.walkWeight q + 7 := le_add_of_nonneg_left zero_le)
        · have hw12e : G.weight 1 2 = 3 := by simp [G, ssspAlgWitnessGraph]
          change ((5 : NNReal) : ENNReal) ≤ (G.walkWeight (ArrowWalk.cons q e) : ENNReal)
          rw [G.walkWeight_cons]
          change ((5 : NNReal) : ENNReal) ≤ ((G.walkWeight q + G.weight 1 2 : NNReal) : ENNReal)
          rw [hw12e]
          cases q with
          | @cons u' _ q' e' =>
            have he' := e'.down
            fin_cases u'
            · have hw01e : G.weight 0 1 = 2 := by simp [G, ssspAlgWitnessGraph]
              change ((5 : NNReal) : ENNReal) ≤
                ((G.walkWeight (ArrowWalk.cons q' e') + 3 : NNReal) : ENNReal)
              rw [G.walkWeight_cons]
              change ((5 : NNReal) : ENNReal) ≤
                ((G.walkWeight q' + G.weight 0 1 + 3 : NNReal) : ENNReal)
              rw [hw01e]
              exact_mod_cast (show (5 : NNReal) ≤ G.walkWeight q' + 2 + 3 by
                calc (5 : NNReal) = 2 + 3 := by norm_num
                  _ ≤ G.walkWeight q' + 2 + 3 := by
                    rw [add_assoc]; exact le_add_of_nonneg_left zero_le)
            · simp [G, ssspAlgWitnessGraph] at he'
            · simp [G, ssspAlgWitnessGraph] at he'
        · simp [G, ssspAlgWitnessGraph] at he
  have hΔ : (0 : NNReal) < 2 := by norm_num
  have hlight : (G.lightEdges 2).Nonempty :=
    ⟨(0, 1), G.mem_lightEdges.2 ⟨h01, by simp [G, ssspAlgWitnessGraph]⟩⟩
  have hheavy : (G.heavyEdges 2).Nonempty :=
    ⟨(1, 2), G.mem_heavyEdges.2 ⟨h12, by simp [G, ssspAlgWitnessGraph]; norm_num⟩⟩
  obtain ⟨pred, htree⟩ := G.exists_isShortestPathPredTree 0
  obtain ⟨p, hpp, hpw, hpv⟩ := G.reconstructPath_correct (t := 2) htree (by simp [hdist2])
  refine ⟨G, instDecRelSSSPAlgWitness, 2, hΔ, hlight, hheavy, hdist2, ?_, ?_, ?_, ?_,
    pred, p, htree, hpp, hpw.trans hdist2, by simpa using hpv⟩
  · rw [G.dijkstraRun_correct, hdist2]
  · rw [G.bellmanFord_correct, hdist2]
  · rw [G.yenPass_correct, hdist2]
  · rw [G.deltaSteppingRun_correct hΔ, hdist2]

end Papers.arxiv_2408_00899
