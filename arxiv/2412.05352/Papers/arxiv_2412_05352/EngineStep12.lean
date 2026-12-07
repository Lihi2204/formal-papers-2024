module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v2, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_05352.BipartiteParity
public import Papers.arxiv_2412_05352.KempeBalance
public import Papers.arxiv_2412_05352.MultifanExtension
public import Papers.arxiv_2412_05352.Partition

/-!
# Regular Precoloring Completion Engine: Asymptotic Thresholds and Steps 1–2

This module formalizes the asymptotic threshold arithmetic and Steps 1 and 2 of Section 3 of Gao,
Shan, and Wang (`arXiv:2412.05352v2`) under standard Lean axioms:

- **Asymptotic threshold (`engineThreshold`)**: explicit threshold `M₀(ε)` above which
  `r := (m : ℝ) ^ (1 / 6)` satisfies `1000 ≤ r` and `1000 ≤ ε * r`, reducing all fractional-power
  estimates in Steps 1–5 to polynomial inequalities in `r`.
- **Step 1 (`exists_step1_equitable_bipartition`)**: bounds the edge multiplicity of `G*` by `4`
  and applies Shan's balanced multigraph bipartition (`exists_multigraph_equitable_bipartition`) to
  split `V(G*)` into equal halves `A, B` of size `m` satisfying `\eqref{eq2}`, `\eqref{eq3}`, and
  the internal edge-count identity `|E(G*_A)| = |E(G*_B)|` (`\eqref{eq4}`).
- **Step 2 (`exists_step2_balanced_extension`)**: extends the precoloring `φ₀` on `E_Q` to the
  spanning subgraph `G*_{A,B} = G*_A ∪ G*_B ∪ Q` using `k = ⌈(d* + m^{2/3}) / 2⌉ + 50` colors
  `C₂ ⊆ P` via Lemma 2.6 (`exists_extension_edgeColoring_of_simple_outside`) and balances missing
  vertex counts via Lemma 2.5 (`exists_kempeMissingBalanced_edgeColoring`), establishing
  `\eqref{eq7}`, `\eqref{eq8}`, `\eqref{eq9}`, per-vertex missing bound `≤ m^{2/3} + 51`, and the
  total missing-color sum bound `< 3 * m^{5/3}` (`< 2 * m^{5/3}` MCC-pairs).

## Main declarations

- `Papers.«arxiv-2412.05352».engineThreshold`, `Papers.«arxiv-2412.05352».mRoot`,
  `Papers.«arxiv-2412.05352».step2ColorCount`, `Papers.«arxiv-2412.05352».step4ColorCount`
- `Papers.«arxiv-2412.05352».internalEdges`, `Papers.«arxiv-2412.05352».crossEdges`,
  `Papers.«arxiv-2412.05352».partialMissingCount`
- `Papers.«arxiv-2412.05352».exists_step1_equitable_bipartition`
- `Papers.«arxiv-2412.05352».exists_step2_balanced_extension`

## Source correspondence

- `arxiv.tex`, Section 3, Steps 1–2 (lines 755–824,
  `\label{eq2}`, `\label{eq3}`, `\label{eq4}`, `\label{eq7}`, `\label{eq8}`, `\label{eq9}`) and
  total MCC-pair count (lines 848–849).
-/

public section

namespace Papers.arxiv_2412_05352

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Asymptotic Threshold and `m ^ (1 / 6)` Algebra -/

/-- Explicit threshold `M₀(ε)` for the half-order `m = |V(G*)| / 2` of the regular
precoloring-extension engine. -/
noncomputable def engineThreshold (ε : ℝ) : ℕ :=
  max ((210 * 4 ^ 8) ^ 3 + 1) ((Nat.ceil (max 1000 (1000 / ε))) ^ 6)

/-- Sixth root `r = m ^ (1 / 6)` converting fractional powers `m^{2/3}, m^{5/6}, m^{5/3}` into
integer powers `r^4, r^5, r^{10}`. -/
noncomputable def mRoot (m : ℕ) : ℝ :=
  (m : ℝ) ^ ((1 : ℝ) / 6)

lemma mRoot_def (m : ℕ) : mRoot m = (m : ℝ) ^ ((1 : ℝ) / 6) := (rfl)

/-- Nonnegativity of the sixth root `mRoot m`. -/
lemma mRoot_nonneg (m : ℕ) : 0 ≤ mRoot m := Real.rpow_nonneg (Nat.cast_nonneg m) _

/-- Sixth power identity `(mRoot m) ^ 6 = m`. -/
lemma mRoot_pow_six (m : ℕ) : (mRoot m) ^ 6 = (m : ℝ) := by
  rw [mRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num

/-- Fourth power identity `(mRoot m) ^ 4 = m ^ (2 / 3)`. -/
lemma mRoot_pow_four (m : ℕ) : (mRoot m) ^ 4 = (m : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [mRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num

/-- Fifth power identity `(mRoot m) ^ 5 = m ^ (5 / 6)`. -/
lemma mRoot_pow_five (m : ℕ) : (mRoot m) ^ 5 = (m : ℝ) ^ ((5 : ℝ) / 6) := by
  rw [mRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num

/-- Tenth power identity `(mRoot m) ^ 10 = m ^ (5 / 3)`. -/
lemma mRoot_pow_ten (m : ℕ) : (mRoot m) ^ 10 = (m : ℝ) ^ ((5 : ℝ) / 3) := by
  rw [mRoot_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num

/-- Lower bound `(210 * 4 ^ 8) ^ 3 + 1 ≤ m` whenever `engineThreshold ε ≤ m`. -/
lemma partition_bound_le_of_engineThreshold {ε : ℝ} {m : ℕ} (hm : engineThreshold ε ≤ m) :
    (210 * 4 ^ 8) ^ 3 + 1 ≤ m := (le_max_left _ _).trans hm

/-- Lower bound `max 1000 (1000 / ε) ≤ mRoot m` whenever `engineThreshold ε ≤ m`. -/
lemma max_bound_le_mRoot {ε : ℝ} {m : ℕ} (hm : engineThreshold ε ≤ m) :
    max 1000 (1000 / ε) ≤ mRoot m := by
  let B : ℕ := Nat.ceil (max 1000 (1000 / ε))
  have hB6_real : ((B : ℝ) ^ 6) ≤ (m : ℝ) := by exact_mod_cast (le_max_right _ _).trans hm
  have hrpow : ((B : ℝ) ^ 6) ^ ((1 : ℝ) / 6) ≤ mRoot m :=
    Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg B) 6) hB6_real (by norm_num)
  have hB_eq : ((B : ℝ) ^ 6) ^ ((1 : ℝ) / 6) = (B : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B)]; norm_num
  exact (Nat.le_ceil _).trans (hB_eq ▸ hrpow)

/-- Lower bound `1000 ≤ mRoot m` whenever `engineThreshold ε ≤ m`. -/
lemma one_thousand_le_mRoot {ε : ℝ} {m : ℕ} (hm : engineThreshold ε ≤ m) :
    1000 ≤ mRoot m := (le_max_left _ _).trans (max_bound_le_mRoot hm)

/-- Lower bound `1000 ≤ ε * mRoot m` whenever `0 < ε` and `engineThreshold ε ≤ m`. -/
lemma one_thousand_le_mul_mRoot {ε : ℝ} (hε0 : 0 < ε) {m : ℕ} (hm : engineThreshold ε ≤ m) :
    1000 ≤ ε * mRoot m := by
  have h' := (div_le_iff₀ hε0).mp ((le_max_right _ _).trans (max_bound_le_mRoot hm)); linarith

/-- Initial palette size `k = ⌈(d* + m^{2/3}) / 2⌉ + 50` for the partial extension on the internal
subgraphs and precolored edges. -/
noncomputable def step2ColorCount (m dstar : ℕ) : ℕ :=
  Nat.ceil (((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2) + 50

lemma step2ColorCount_def (m dstar : ℕ) :
    step2ColorCount m dstar = Nat.ceil (((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2) + 50 := (rfl)

/-- Secondary palette size `ℓ = ⌈m^{5/6}⌉ + 1` used to color the uncolored internal subgraphs. -/
noncomputable def step4ColorCount (m : ℕ) : ℕ :=
  Nat.ceil ((m : ℝ) ^ ((5 : ℝ) / 6)) + 1

lemma step4ColorCount_def (m : ℕ) :
    step4ColorCount m = Nat.ceil ((m : ℝ) ^ ((5 : ℝ) / 6)) + 1 := (rfl)

/-- Combined upper and lower inequalities on `step2ColorCount m dstar` and `step4ColorCount m`
above `engineThreshold ε`. -/
lemma step2ColorCount_bounds {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ)) :
    dstar / 2 + 20 ≤ step2ColorCount m dstar ∧
    step2ColorCount m dstar + step4ColorCount m ≤ dstar ∧
    (((dstar : ℝ) + (mRoot m) ^ 4) / 2 ≤ (step2ColorCount m dstar : ℝ) - 50) ∧
    ((step2ColorCount m dstar : ℝ) < ((dstar : ℝ) + (mRoot m) ^ 4) / 2 + 51) ∧
    (m : ℝ) / 2 < (step2ColorCount m dstar : ℝ) := by
  have hr : 1000 ≤ mRoot m := one_thousand_le_mRoot hm
  have hr0 : 0 ≤ mRoot m := mRoot_nonneg m
  have hm6 : (mRoot m) ^ 6 = (m : ℝ) := mRoot_pow_six m
  have hm4 : (mRoot m) ^ 4 = (m : ℝ) ^ ((2 : ℝ) / 3) := mRoot_pow_four m
  have hm5 : (mRoot m) ^ 5 = (m : ℝ) ^ ((5 : ℝ) / 6) := mRoot_pow_five m
  have hceil_ge := Nat.le_ceil (((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2)
  have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 by
    positivity)
  have hy_lt := Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ) ^ ((5 : ℝ) / 6) by positivity)
  have hd_half : dstar / 2 ≤ Nat.ceil (((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2) := by
    have hle : (2 : ℝ) * (dstar / 2 : ℕ) ≤ (dstar : ℝ) := by exact_mod_cast Nat.mul_div_le dstar 2
    have h0 : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    exact_mod_cast (show ((dstar / 2 : ℕ) : ℝ) ≤ _ by linarith).trans hceil_ge
  have hk_lb : ((dstar : ℝ) + (mRoot m) ^ 4) / 2 ≤ (step2ColorCount m dstar : ℝ) - 50 := by
    rw [step2ColorCount_def, hm4, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hk_ub : (step2ColorCount m dstar : ℝ) < ((dstar : ℝ) + (mRoot m) ^ 4) / 2 + 51 := by
    rw [step2ColorCount_def, hm4, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hℓ_ub : (step4ColorCount m : ℝ) < (mRoot m) ^ 5 + 2 := by
    rw [step4ColorCount_def, hm5, Nat.cast_add, Nat.cast_one]; linarith
  have hr2 : 1000 ^ 2 ≤ (mRoot m) ^ 2 := by nlinarith
  have hr4_ge : 1000 ^ 4 ≤ (mRoot m) ^ 4 := by nlinarith
  have hr5_ge : 1000 * (mRoot m) ^ 4 ≤ (mRoot m) ^ 5 := by
    have : (mRoot m) ^ 5 = mRoot m * (mRoot m) ^ 4 := by ring
    nlinarith
  have hr6_ge : 1000 * (mRoot m) ^ 5 ≤ (mRoot m) ^ 6 := by
    have : (mRoot m) ^ 6 = mRoot m * (mRoot m) ^ 5 := by ring
    nlinarith
  have hd_lb : (1 + ε) * (mRoot m) ^ 6 ≤ (dstar : ℝ) := hm6 ▸ hdstar
  have hpos_εm : 0 < ε * (mRoot m) ^ 6 := by positivity
  have hkl_lt : ((step2ColorCount m dstar + step4ColorCount m : ℕ) : ℝ) < (dstar : ℝ) := by
    push_cast; linarith
  exact ⟨by rw [step2ColorCount_def]; omega, by exact_mod_cast hkl_lt.le, hk_lb, hk_ub,
    by rw [← hm6]; linarith⟩

/-! ### 2. Internal and Cross Edge Finsets & Handshaking -/

/-- Edges of `G` with both endpoints in `S` (`E(G[S])`). -/
noncomputable def internalEdges {V β : Type*} (G : Graph V β) [Fintype E(G)]
    (S : Finset V) : Finset E(G) := by
  classical exact Finset.univ.filter fun e : E(G) ↦ ∃ x ∈ S, ∃ y ∈ S, G.IsLink e.1 x y

/-- Edges of `G` with one endpoint in `A` and one endpoint in `B` (`E_G(A, B)`). -/
noncomputable def crossEdges {V β : Type*} (G : Graph V β) [Fintype E(G)]
    (A B : Finset V) : Finset E(G) := by
  classical exact Finset.univ.filter fun e : E(G) ↦ ∃ a ∈ A, ∃ b ∈ B, G.IsLink e.1 a b

@[simp]
theorem mem_internalEdges {V β : Type*} {G : Graph V β} {_ : Fintype E(G)} {S : Finset V}
    {e : E(G)} : e ∈ internalEdges G S ↔ ∃ x ∈ S, ∃ y ∈ S, G.IsLink e.1 x y := by
  classical simp [internalEdges]

@[simp]
theorem mem_crossEdges {V β : Type*} {G : Graph V β} {_ : Fintype E(G)} {A B : Finset V}
    {e : E(G)} : e ∈ crossEdges G A B ↔ ∃ a ∈ A, ∃ b ∈ B, G.IsLink e.1 a b := by
  classical simp [crossEdges]

/-- Symmetry of `crossEdges G A B` in `A` and `B`. -/
lemma crossEdges_comm {V β : Type*} (G : Graph V β) [Fintype E(G)] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  ext e; simp only [mem_crossEdges]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h.symm⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩⟩

/-- Disjointness and covering partition of `E(G)` into `internalEdges G A`, `internalEdges G B`,
and `crossEdges G A B` for a bipartition `V = A ⊔ B`. -/
lemma internal_and_cross_partition {V β : Type*} [Fintype V] [DecidableEq V]
    (G : Graph V β) [Fintype E(G)] [DecidableEq E(G)]
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) :
    Disjoint (internalEdges G A) (internalEdges G B) ∧
    Disjoint (internalEdges G A) (crossEdges G A B) ∧
    Disjoint (internalEdges G B) (crossEdges G A B) ∧
    internalEdges G A ∪ internalEdges G B ∪ crossEdges G A B = Finset.univ := by
  have hnotBoth {z : V} (hzA : z ∈ A) (hzB : z ∈ B) : False := Finset.disjoint_left.mp hdisj hzA hzB
  refine ⟨Finset.disjoint_left.mpr fun e hA hB ↦ ?_, Finset.disjoint_left.mpr fun e hA hH ↦ ?_,
    Finset.disjoint_left.mpr fun e hB hH ↦ ?_, ?_⟩
  · obtain ⟨x, hxA, _, _, hxy⟩ := mem_internalEdges.mp hA
    obtain ⟨u, huB, v, hvB, huv⟩ := mem_internalEdges.mp hB
    exact (hxy.inc_left.eq_or_eq_of_isLink huv).elim (hnotBoth hxA <| · ▸ huB)
      (hnotBoth hxA <| · ▸ hvB)
  · obtain ⟨x, hxA, y, hyA, hxy⟩ := mem_internalEdges.mp hA
    obtain ⟨_, _, b, hbB, hab⟩ := mem_crossEdges.mp hH
    exact (hab.inc_right.eq_or_eq_of_isLink hxy).elim (· ▸ hnotBoth hxA <| hbB)
      (· ▸ hnotBoth hyA <| hbB)
  · obtain ⟨x, hxB, y, hyB, hxy⟩ := mem_internalEdges.mp hB
    obtain ⟨a, haA, _, _, hab⟩ := mem_crossEdges.mp hH
    exact (hab.inc_left.eq_or_eq_of_isLink hxy).elim (hnotBoth haA <| · ▸ hxB)
      (hnotBoth haA <| · ▸ hyB)
  · ext (e : E(G)); simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ x) with hxA | hxB <;>
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ y) with hyA | hyB
    · exact Or.inl (Or.inl (mem_internalEdges.mpr ⟨x, hxA, y, hyA, hxy⟩))
    · exact Or.inr (mem_crossEdges.mpr ⟨x, hxA, y, hyB, hxy⟩)
    · exact Or.inr (mem_crossEdges.mpr ⟨y, hyA, x, hxB, hxy.symm⟩)
    · exact Or.inl (Or.inr (mem_internalEdges.mpr ⟨x, hxB, y, hyB, hxy⟩))

/-- No internal edge of `T` is incident to `v ∈ S` when `Disjoint S T`. -/
lemma filter_inc_internalEdges_other_eq_empty {V β : Type*} (G : Graph V β) [Fintype E(G)]
    {S T : Finset V} (hdisj : Disjoint S T) {v : V} (hvS : v ∈ S)
    [DecidablePred fun e : E(G) ↦ G.Inc e.1 v] :
    (internalEdges G T).filter (fun e ↦ G.Inc e.1 v) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro e heT hinc
  obtain ⟨x, hxT, y, hyT, hxy⟩ := mem_internalEdges.mp heT
  exact (hinc.eq_or_eq_of_isLink hxy).elim (Finset.disjoint_left.mp hdisj hvS <| · ▸ hxT)
    (Finset.disjoint_left.mp hdisj hvS <| · ▸ hyT)

private lemma card_filter_isLink_mem_eq_crossDegreeCount {V β : Type*} (G : Graph V β)
    [Fintype E(G)] (v : V) (S : Finset V)
    [DecidablePred fun e : E(G) ↦ ∃ u ∈ S, G.IsLink e.1 v u] :
    (Finset.univ.filter fun e : E(G) ↦ ∃ u ∈ S, G.IsLink e.1 v u).card =
      crossDegreeCount G v S := by
  classical
  rw [crossDegreeCount_def]
  let f : E(G) → V := fun e ↦ if h : ∃ u ∈ S, G.IsLink e.1 v u then h.choose else v
  have hf_mem : ∀ e ∈ Finset.univ.filter (fun e : E(G) ↦ ∃ u ∈ S, G.IsLink e.1 v u),
      f e ∈ S := fun e he ↦ by
    have h : ∃ u ∈ S, G.IsLink e.1 v u := (Finset.mem_filter.mp he).2
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec.1
  rw [Finset.card_eq_sum_card_fiberwise hf_mem]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfinLink : (G.linkEdgeSet v u).Finite :=
    (G.finite_incidenceSet v).subset (G.linkEdgeSet_subset_incidenceSet_left v u)
  rw [G.edgeMultiplicity_def, ← hfinLink.coe_toFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ by
      obtain ⟨heF, hfe⟩ := Finset.mem_filter.mp he
      have hEx : ∃ w ∈ S, G.IsLink e.1 v w := (Finset.mem_filter.mp heF).2
      have hfu : f e = hEx.choose := by simp [f, hEx]
      rw [hfu] at hfe
      exact hfinLink.mem_toFinset.mpr ((G.mem_linkEdgeSet_iff v u e.1).mpr
        (hfe ▸ hEx.choose_spec.2)))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun b hb ↦ by
      have hvu : G.IsLink b v u := (G.mem_linkEdgeSet_iff v u b).mp (hfinLink.mem_toFinset.mp hb)
      have hEx : ∃ w ∈ S, G.IsLink b v w := ⟨u, hu, hvu⟩
      refine ⟨⟨b, hvu.edge_mem⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEx⟩, ?_⟩, rfl⟩
      simp only [f, hEx, ↓reduceDIte]
      exact hEx.choose_spec.2.right_unique hvu

/-- For `v ∈ S`, the number of edges in `internalEdges G S` incident to `v` equals
`crossDegreeCount G v S`. -/
lemma card_filter_inc_internalEdges_eq_crossDegreeCount {V β : Type*} (G : Graph V β)
    [Fintype E(G)] {S : Finset V} {v : V} (hvS : v ∈ S)
    [DecidablePred fun e : E(G) ↦ G.Inc e.1 v] :
    ((internalEdges G S).filter fun e ↦ G.Inc e.1 v).card = crossDegreeCount G v S := by
  classical
  rw [← card_filter_isLink_mem_eq_crossDegreeCount G v S]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_internalEdges, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨x, hxS, y, hyS, hxy⟩, hinc⟩ ↦ ?_, fun ⟨u, huS, hvu⟩ ↦
    ⟨⟨v, hvS, u, huS, hvu⟩, hvu.inc_left⟩⟩
  rcases hinc.eq_or_eq_of_isLink hxy with rfl | rfl
  · exact ⟨y, hyS, hxy⟩
  · exact ⟨x, hxS, hxy.symm⟩

/-- For `v ∈ S` with `Disjoint S T`, the number of edges in `crossEdges G S T` incident to `v`
equals `crossDegreeCount G v T`. -/
lemma card_filter_inc_crossEdges_eq_crossDegreeCount {V β : Type*} (G : Graph V β) [Fintype E(G)]
    {S T : Finset V} (hdisj : Disjoint S T) {v : V} (hvS : v ∈ S)
    [DecidablePred fun e : E(G) ↦ G.Inc e.1 v] :
    ((crossEdges G S T).filter fun e ↦ G.Inc e.1 v).card = crossDegreeCount G v T := by
  classical
  rw [← card_filter_isLink_mem_eq_crossDegreeCount G v T]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_crossEdges, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨a, _, b, hbT, hab⟩, hinc⟩ ↦ ?_, fun ⟨u, huT, hvu⟩ ↦
    ⟨⟨v, hvS, u, huT, hvu⟩, hvu.inc_left⟩⟩
  rcases hinc.eq_or_eq_of_isLink hab with rfl | rfl
  · exact ⟨b, hbT, hab⟩
  · exact False.elim (Finset.disjoint_left.mp hdisj hvS hbT)

/-- Handshaking identity on any subset `F ⊆ internalEdges G S` in a loopless multigraph. -/
lemma sum_card_filter_inc_of_subset_internalEdges {V β : Type*} (G : Graph V β) [G.Loopless]
    [Fintype E(G)] {S : Finset V} {F : Finset E(G)} (hF : F ⊆ internalEdges G S)
    [∀ v : V, DecidablePred fun e : E(G) ↦ G.Inc e.1 v] :
    ∑ v ∈ S, (F.filter fun e ↦ G.Inc e.1 v).card = 2 * F.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow (e : E(G)) (he : e ∈ F) : ∑ v ∈ S, (if G.Inc e.1 v then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    obtain ⟨x, hxS, y, hyS, hxy⟩ := mem_internalEdges.mp (hF he)
    have hne : x ≠ y := fun h ↦ G.not_isLoopAt e.1 x (h ▸ hxy)
    have heq : S.filter (fun v ↦ G.Inc e.1 v) = {x, y} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hv⟩ ↦ hv.eq_or_eq_of_isLink hxy, fun h ↦
        h.elim (fun hvx ↦ ⟨hvx ▸ hxS, hvx ▸ hxy.inc_left⟩)
          (fun hvy ↦ ⟨hvy ▸ hyS, hvy ▸ hxy.inc_right⟩)⟩
    rw [heq, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Handshaking identity on any subset `F ⊆ crossEdges G S T` when `Disjoint S T`. -/
lemma sum_card_filter_inc_of_subset_crossEdges {V β : Type*} (G : Graph V β) [Fintype E(G)]
    {S T : Finset V} (hdisj : Disjoint S T) {F : Finset E(G)} (hF : F ⊆ crossEdges G S T)
    [∀ v : V, DecidablePred fun e : E(G) ↦ G.Inc e.1 v] :
    ∑ v ∈ S, (F.filter fun e ↦ G.Inc e.1 v).card = F.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hrow (e : E(G)) (he : e ∈ F) : ∑ v ∈ S, (if G.Inc e.1 v then 1 else 0) = 1 := by
    rw [← Finset.card_filter]
    obtain ⟨a, haS, b, hbT, hab⟩ := mem_crossEdges.mp (hF he)
    have heq : S.filter (fun v ↦ G.Inc e.1 v) = {a} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hvS, hv⟩ ↦ ?_, fun h ↦ ⟨h ▸ haS, h ▸ hab.inc_left⟩⟩
      rcases hv.eq_or_eq_of_isLink hab with rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj hvS hbT)
    rw [heq, Finset.card_singleton]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_one]

/-! ### 3. Step 1: Balanced Bipartition of `V(G*)` (`arxiv.tex:765–796`) -/

private lemma maxMultiplicity_le_four {V β : Type*} [Finite V] (Gstar : Graph V β)
    [Finite E(Gstar)] (hV : V(Gstar) = Set.univ) (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    (hdegQ : ∀ v : V, (by classical exact (E_Q.filter fun e ↦ Gstar.Inc e.1 v).card) ≤ 3) :
    Gstar.maxMultiplicity ≤ 4 := by
  classical
  let _ : Fintype E(Gstar) := Fintype.ofFinite E(Gstar)
  have : Finite V(Gstar) := Set.finite_coe_iff.mpr (by rw [hV]; exact Set.finite_univ)
  rw [Gstar.maxMultiplicity_le_iff]
  intro x _ y _
  let linkF : Finset E(Gstar) := Finset.univ.filter fun e : E(Gstar) ↦ Gstar.IsLink e.1 x y
  have hmult : Gstar.edgeMultiplicity x y = linkF.card := by
    rw [Gstar.edgeMultiplicity_def]
    have hfin : (Gstar.linkEdgeSet x y).Finite :=
      (Gstar.finite_incidenceSet x).subset (Gstar.linkEdgeSet_subset_incidenceSet_left x y)
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun b hb ↦ ⟨b, ((Gstar.mem_linkEdgeSet_iff x y b).mp
      (hfin.mem_toFinset.mp hb)).edge_mem⟩)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Gstar.mem_linkEdgeSet_iff x y b).mp (hfin.mem_toFinset.mp hb)⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      fun e he ↦ ⟨e.1, hfin.mem_toFinset.mpr
        ((Gstar.mem_linkEdgeSet_iff x y e.1).mpr (Finset.mem_filter.mp he).2), rfl⟩
  rw [hmult]
  have hpart : linkF = linkF \ E_Q ∪ linkF ∩ E_Q := (Finset.sdiff_union_inter linkF E_Q).symm
  have hQ_le : (linkF ∩ E_Q).card ≤ 3 :=
    (Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp he).2, (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2.inc_left⟩
    ).trans (hdegQ x)
  have hout_le : (linkF \ E_Q).card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
    hSimpleOut e₁ e₂ (Finset.mem_sdiff.mp he₁).2 (Finset.mem_sdiff.mp he₂).2 x y
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₁).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₂).1).2
  calc linkF.card
      = (linkF \ E_Q ∪ linkF ∩ E_Q).card := congrArg Finset.card hpart
    _ ≤ (linkF \ E_Q).card + (linkF ∩ E_Q).card := Finset.card_union_le _ _
    _ ≤ 1 + 3 := Nat.add_le_add hout_le hQ_le

/-- For any vertex partition `V = A ⊔ B`, the cross-degree counts of `v` into `A` and `B` sum to
`G.incidenceCount v`. -/
lemma crossDegreeCount_add_eq_incidenceCount {V β : Type*} [Fintype V] [DecidableEq V]
    (G : Graph V β) [Finite E(G)] {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (v : V) :
    crossDegreeCount G v A + crossDegreeCount G v B = G.incidenceCount v := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  obtain ⟨_, hAE_H, hBE_H, hpart⟩ := internal_and_cross_partition G hdisj hunion
  have hinc_eq : G.incidenceCount v = (Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 v).card :=
    (G.card_filter_inc_eq_incidenceCount v).symm
  rw [hinc_eq, ← hpart, Finset.filter_union, Finset.filter_union]
  rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ v) with hvA | hvB
  · rw [filter_inc_internalEdges_other_eq_empty G hdisj hvA, Finset.union_empty,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAE_H),
      card_filter_inc_internalEdges_eq_crossDegreeCount G hvA,
      card_filter_inc_crossEdges_eq_crossDegreeCount G hdisj hvA]
  · rw [filter_inc_internalEdges_other_eq_empty G hdisj.symm hvB, Finset.empty_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hBE_H),
      card_filter_inc_internalEdges_eq_crossDegreeCount G hvB, crossEdges_comm,
      card_filter_inc_crossEdges_eq_crossDegreeCount G hdisj.symm hvB, add_comm]

/-- Partitions the vertex set of a `dstar`-regular loopless multigraph `Gstar` on `2 * m` vertices
(`engineThreshold ε ≤ m`), simple outside a subgraph `E_Q` of maximum degree at most `3`, into
equal halves `A, B` of cardinality `m` with cross-degrees in
`[(dstar - m^{2/3}) / 2, (dstar + m^{2/3}) / 2]` and equal internal edge counts
`(internalEdges Gstar A).card = (internalEdges Gstar B).card`. -/
theorem exists_step1_equitable_bipartition {ε : ℝ} {m dstar : ℕ} (hm : engineThreshold ε ≤ m)
    {V β : Type*} [Fintype V] [DecidableEq V] (hcardV : Fintype.card V = 2 * m)
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] (hV : V(Gstar) = Set.univ)
    (hreg : ∀ v : V, Gstar.incidenceCount v = dstar) (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    (hdegQ : ∀ v : V, (by classical exact (E_Q.filter fun e ↦ Gstar.Inc e.1 v).card) ≤ 3) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = m ∧ B.card = m ∧
      (∀ v : V, ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v A : ℝ) ∧
        (crossDegreeCount Gstar v A : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ∧
        ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v B : ℝ) ∧
        (crossDegreeCount Gstar v B : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2) ∧
      (internalEdges Gstar A).card = (internalEdges Gstar B).card := by
  classical
  have hμ : Gstar.maxMultiplicity ≤ 4 :=
    maxMultiplicity_le_four Gstar hV E_Q hSimpleOut hdegQ
  have hinj0 : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → V) Fin.elim0) := by
    rintro (i | i) <;> exact Fin.elim0 i
  obtain ⟨A, B, hdisj, hunion, hAB_eq, _, hbal⟩ :=
    exists_multigraph_equitable_bipartition Gstar hV (partition_bound_le_of_engineThreshold hm)
      hcardV hμ Fin.elim0 Fin.elim0 hinj0
  have hsumAB : A.card + B.card = 2 * m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcardV]
  have hAcard : A.card = m := by omega
  have hBcard : B.card = m := by omega
  refine ⟨A, B, hdisj, hunion, hAcard, hBcard, fun v ↦ ?_, ?_⟩
  · have hsum_v : (crossDegreeCount Gstar v A : ℝ) + (crossDegreeCount Gstar v B : ℝ) = dstar := by
      exact_mod_cast (crossDegreeCount_add_eq_incidenceCount Gstar hdisj hunion v).trans (hreg v)
    obtain ⟨hl, hu⟩ := abs_sub_le_iff.mp (hbal v)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hsumA : ∑ v ∈ A, Gstar.incidenceCount v =
        2 * (internalEdges Gstar A).card + (crossEdges Gstar A B).card := by
      have h1 := sum_card_filter_inc_of_subset_internalEdges Gstar Finset.Subset.rfl (S := A)
      have h2 := sum_card_filter_inc_of_subset_crossEdges Gstar hdisj Finset.Subset.rfl (T := B)
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hvA ↦ ?_
      rw [card_filter_inc_internalEdges_eq_crossDegreeCount Gstar hvA,
        card_filter_inc_crossEdges_eq_crossDegreeCount Gstar hdisj hvA,
        crossDegreeCount_add_eq_incidenceCount Gstar hdisj hunion v]
    have hsumB : ∑ v ∈ B, Gstar.incidenceCount v =
        2 * (internalEdges Gstar B).card + (crossEdges Gstar A B).card := by
      have h1 := sum_card_filter_inc_of_subset_internalEdges Gstar Finset.Subset.rfl (S := B)
      have h2 :=
        sum_card_filter_inc_of_subset_crossEdges Gstar hdisj.symm Finset.Subset.rfl (T := A)
      rw [crossEdges_comm Gstar B A] at h2
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hvB ↦ ?_
      rw [card_filter_inc_internalEdges_eq_crossDegreeCount Gstar hvB, crossEdges_comm,
        card_filter_inc_crossEdges_eq_crossDegreeCount Gstar hdisj.symm hvB, add_comm,
        crossDegreeCount_add_eq_incidenceCount Gstar hdisj hunion v]
    have hregA : ∑ v ∈ A, Gstar.incidenceCount v = m * dstar := by simp [hreg, hAcard]
    have hregB : ∑ v ∈ B, Gstar.incidenceCount v = m * dstar := by simp [hreg, hBcard]
    omega

/-! ### 4. Step 2: Precoloring Extension & Kempe Balancing (`arxiv.tex:799–824`) -/

/-- Number of vertices of `V` missing color `α` under partial coloring `φ : E(G) → Option κ`. -/
noncomputable def partialMissingCount {V β κ : Type*} [Fintype V] (G : Graph V β)
    (φ : E(G) → Option κ) (α : κ) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ IsFree G φ v α).card

lemma partialMissingCount_def {V β κ : Type*} [Fintype V] (G : Graph V β)
    (φ : E(G) → Option κ) (α : κ) :
    partialMissingCount G φ α =
      (by classical exact (Finset.univ.filter fun v : V ↦ IsFree G φ v α).card) := (rfl)

/-- Selects a `step2ColorCount m dstar`-color palette `C₂ ⊆ P` containing the image of `φ₀` and
constructs a missing-color-balanced partial `C₂`-coloring `φ₂` of `Gstar` coloring precisely
`internalEdges Gstar A ∪ internalEdges Gstar B ∪ E_Q` and agreeing with `φ₀` on `E_Q`. -/
theorem exists_step2_balanced_extension {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] [DecidableEq V] (hcardV : Fintype.card V = 2 * m)
    (Gstar : Graph V β) [Gstar.Loopless] [Fintype E(Gstar)] [DecidableEq E(Gstar)]
    (hV : V(Gstar) = Set.univ) {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hdegAB : ∀ v : V,
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v A : ℝ) ∧
      (crossDegreeCount Gstar v A : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ∧
      ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v B : ℝ) ∧
      (crossDegreeCount Gstar v B : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2)
    (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    (hdegQ : ∀ v : V, (by classical exact (E_Q.filter fun e ↦ Gstar.Inc e.1 v).card) ≤ 3)
    (P : Finset ℕ) (hcardP : P.card = dstar) (φ₀ : E_Q → ℕ)
    (hφ₀_mem : ∀ e : E_Q, φ₀ e ∈ P)
    (hφ₀_proper : ∀ e₁ e₂ : E_Q, ∀ v : V, e₁ ≠ e₂ →
      Gstar.Inc e₁.1.1 v → Gstar.Inc e₂.1.1 v → φ₀ e₁ ≠ φ₀ e₂)
    (hφ₀_mult : ∀ c : ℕ, (Finset.univ.filter fun e : E_Q ↦ φ₀ e = c).card ≤ 4)
    (hφ₀_range : (Finset.univ.image φ₀).card ≤ dstar / 2 + 20) :
    ∃ (C₂ : Finset ℕ), C₂ ⊆ P ∧ C₂.card = step2ColorCount m dstar ∧
      (∀ e : E_Q, φ₀ e ∈ C₂) ∧
      ∃ (c₀ : E_Q → C₂) (φ₂ : E(Gstar) → Option C₂),
        (∀ e : E_Q, (c₀ e).1 = φ₀ e) ∧
        IsProperExt Gstar E_Q c₀ φ₂ ∧
        (∀ e : E(Gstar),
          (φ₂ e).isSome ↔ e ∈ internalEdges Gstar A ∪ internalEdges Gstar B ∪ E_Q) ∧
        (∀ α β : C₂, partialMissingCount Gstar φ₂ α ≤ partialMissingCount Gstar φ₂ β + 16) ∧
        (∀ α : C₂, (partialMissingCount Gstar φ₂ α : ℝ) < 5 * (m : ℝ) ^ ((2 : ℝ) / 3)) ∧
        ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) < 3 * (m : ℝ) ^ ((5 : ℝ) / 3) := by
  classical
  obtain ⟨hk_ge_c1, hkl_le_d, hk_lb, hk_ub, hm_lt_k⟩ := step2ColorCount_bounds hε0 hm hdstar
  let k : ℕ := step2ColorCount m dstar
  have hk_def : k = step2ColorCount m dstar := rfl
  have hk_ge_50 : 50 ≤ k := by rw [hk_def, step2ColorCount_def]; omega
  have hk_le_P : k ≤ P.card := by rw [hcardP]; omega
  let C₁ : Finset ℕ := Finset.univ.image φ₀
  have hC₁_sub : C₁ ⊆ P := by
    intro c hc; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc; exact hφ₀_mem e
  have hC₁_le_k : C₁.card ≤ k := hφ₀_range.trans hk_ge_c1
  have hrem_card : k - C₁.card ≤ (P \ C₁).card := by
    rw [Finset.card_sdiff_of_subset hC₁_sub]; omega
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hrem_card
  let C₂ : Finset ℕ := C₁ ∪ D
  have hC₁_D_disj : Disjoint C₁ D :=
    Finset.disjoint_left.mpr fun x hxC₁ hxD ↦ (Finset.mem_sdiff.mp (hD_sub hxD)).2 hxC₁
  have hC₂_sub : C₂ ⊆ P := Finset.union_subset hC₁_sub (hD_sub.trans Finset.sdiff_subset)
  have hC₂_card : C₂.card = k := by rw [Finset.card_union_of_disjoint hC₁_D_disj, hD_card]; omega
  have hφ₀_C₂ (e : E_Q) : φ₀ e ∈ C₂ :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
  let c₀ : E_Q → C₂ := fun e ↦ ⟨φ₀ e, hφ₀_C₂ e⟩
  let E_AB : Finset E(Gstar) := internalEdges Gstar A ∪ internalEdges Gstar B ∪ E_Q
  let F_AB : Set β := Subtype.val '' (E_AB : Set E(Gstar))
  let G_AB : Graph V β := Gstar.restrict F_AB
  have : G_AB.Loopless := Graph.Loopless.anti Graph.restrict_le
  have hV_AB : V(G_AB) = Set.univ := by simp [G_AB, hV]
  have : Finite V(G_AB) := Set.finite_coe_iff.mpr (by rw [hV_AB]; exact Set.finite_univ)
  let eABEquiv : E_AB ≃ E(G_AB) :=
    { toFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.1, e.2, rfl⟩⟩
      invFun := fun f ↦ ⟨⟨f.1, f.2.1⟩, by
        obtain ⟨e', he', hval⟩ := f.2.2
        have hsub : (⟨f.1, f.2.1⟩ : E(Gstar)) = e' := Subtype.ext hval.symm
        exact hsub ▸ he'⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let _ : Fintype E(G_AB) := Fintype.ofEquiv E_AB eABEquiv
  have hinc_AB (v : V) : G_AB.incidenceCount v = (E_AB.filter fun e ↦ Gstar.Inc e.1 v).card := by
    rw [← G_AB.card_filter_inc_eq_incidenceCount v]
    refine Finset.card_bij (fun f _ ↦ (eABEquiv.symm f).1)
      (fun f hf ↦ Finset.mem_filter.mpr ⟨(eABEquiv.symm f).2,
        (Graph.restrict_inc.mp (Finset.mem_filter.mp hf).2).1⟩)
      (fun f₁ _ f₂ _ h ↦ eABEquiv.symm.injective (Subtype.ext h))
      fun e he ↦ ⟨eABEquiv ⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Graph.restrict_inc.mpr
          ⟨(Finset.mem_filter.mp he).2, e, (Finset.mem_filter.mp he).1, rfl⟩⟩, rfl⟩
  have hdeg_bounds (v : V) :
      ((dstar : ℝ) - (mRoot m) ^ 4) / 2 ≤ (G_AB.incidenceCount v : ℝ) ∧
      (G_AB.incidenceCount v : ℝ) ≤ ((dstar : ℝ) + (mRoot m) ^ 4) / 2 + 3 := by
    rw [hinc_AB v, mRoot_pow_four]
    have hside {S T : Finset V} (hd : Disjoint S T) (hvS : v ∈ S)
        (hsub : internalEdges Gstar S ⊆ E_AB)
        (hfilt : (E_AB.filter fun e ↦ Gstar.Inc e.1 v) =
          ((internalEdges Gstar S).filter fun e ↦ Gstar.Inc e.1 v) ∪
          (E_Q.filter fun e ↦ Gstar.Inc e.1 v))
        (hl : ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤ (crossDegreeCount Gstar v S : ℝ))
        (hu : (crossDegreeCount Gstar v S : ℝ) ≤ ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2) :
        ((dstar : ℝ) - (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 ≤
          ((E_AB.filter fun e ↦ Gstar.Inc e.1 v).card : ℝ) ∧
        ((E_AB.filter fun e ↦ Gstar.Inc e.1 v).card : ℝ) ≤
          ((dstar : ℝ) + (m : ℝ) ^ ((2 : ℝ) / 3)) / 2 + 3 := by
      have hlb_n : crossDegreeCount Gstar v S ≤ (E_AB.filter fun e ↦ Gstar.Inc e.1 v).card := by
        rw [← card_filter_inc_internalEdges_eq_crossDegreeCount Gstar hvS]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      have hub_n : (E_AB.filter fun e ↦ Gstar.Inc e.1 v).card ≤ crossDegreeCount Gstar v S + 3 := by
        rw [hfilt]
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (hdegQ v))
        rw [card_filter_inc_internalEdges_eq_crossDegreeCount Gstar hvS]
      have hubR : ((E_AB.filter fun e ↦ Gstar.Inc e.1 v).card : ℝ) ≤
          (crossDegreeCount Gstar v S : ℝ) + 3 := by exact_mod_cast hub_n
      exact ⟨hl.trans (by exact_mod_cast hlb_n), by linarith⟩
    obtain ⟨hAl, hAu, hBl, hBu⟩ := hdegAB v
    rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ v) with hvA | hvB
    · exact hside hdisj hvA (Finset.subset_union_left.trans Finset.subset_union_left)
        (by rw [Finset.filter_union, Finset.filter_union,
          filter_inc_internalEdges_other_eq_empty Gstar hdisj hvA, Finset.union_empty]) hAl hAu
    · exact hside hdisj.symm hvB (Finset.subset_union_right.trans Finset.subset_union_left)
        (by rw [Finset.filter_union, Finset.filter_union,
          filter_inc_internalEdges_other_eq_empty Gstar hdisj.symm hvB, Finset.empty_union]) hBl hBu
  have hΔ_AB : G_AB.maxIncidenceCount + 4 * 3 * 4 - 1 ≤ Fintype.card C₂ := by
    rw [Fintype.card_coe, hC₂_card]
    have hmax : G_AB.maxIncidenceCount ≤ k - 47 := G_AB.maxIncidenceCount_le_iff.mpr fun v _ ↦ by
      have hub := (hdeg_bounds v).2
      have hlt : (G_AB.incidenceCount v : ℝ) ≤ ((k - 47 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 47 ≤ k), Nat.cast_ofNat]; linarith
      exact_mod_cast hlt
    omega
  let qToAB : E_Q ↪ E(G_AB) :=
    ⟨fun e ↦ eABEquiv ⟨e.1, Finset.mem_union_right _ e.2⟩,
      fun e₁ e₂ h ↦ Subtype.ext (congrArg (fun z : E_AB ↦ z.1) (eABEquiv.injective h))⟩
  let E_Q' : Finset E(G_AB) := Finset.univ.map qToAB
  let qEquiv : E_Q ≃ E_Q' :=
    { toFun := fun e ↦ ⟨qToAB e, Finset.mem_map_of_mem qToAB (Finset.mem_univ e)⟩
      invFun := fun f ↦ (Finset.mem_map.mp f.2).choose
      left_inv := fun e ↦ qToAB.injective
        (Finset.mem_map.mp (Finset.mem_map_of_mem qToAB (Finset.mem_univ e))).choose_spec.2
      right_inv := fun f ↦ Subtype.ext (Finset.mem_map.mp f.2).choose_spec.2 }
  let c₀' : E_Q' → C₂ := fun f ↦ c₀ (qEquiv.symm f)
  have hSimpleOut_AB : ∀ f₁ f₂ : E(G_AB), f₁ ∉ E_Q' → f₂ ∉ E_Q' →
      ∀ x y : V, G_AB.IsLink f₁.1 x y → G_AB.IsLink f₂.1 x y → f₁ = f₂ := by
    intro f₁ f₂ hf₁ hf₂ x y hl₁ hl₂
    have outQ (f : E(G_AB)) (hf : f ∉ E_Q') : (⟨f.1, f.2.1⟩ : E(Gstar)) ∉ E_Q := fun hQ ↦
      hf (Finset.mem_map.mpr ⟨⟨⟨f.1, f.2.1⟩, hQ⟩, Finset.mem_univ _, rfl⟩)
    exact Subtype.ext (congrArg (Subtype.val : E(Gstar) → β)
      (hSimpleOut ⟨f₁.1, f₁.2.1⟩ ⟨f₂.1, f₂.2.1⟩ (outQ f₁ hf₁) (outQ f₂ hf₂) x y hl₁.2 hl₂.2))
  have hdegQ_AB : ∀ u ∈ V(G_AB), (E_Q'.filter fun f ↦ G_AB.Inc f.1 u).card ≤ 3 := fun u _ ↦ by
    refine (Finset.card_bij (fun f hf ↦ (qEquiv.symm ⟨f, (Finset.mem_filter.mp hf).1⟩).1)
      (fun f hf ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (qEquiv.symm.injective (Subtype.ext h)))
      (fun e he ↦ ?_)).trans_le (hdegQ u)
    · obtain ⟨hfQ, hfInc⟩ := Finset.mem_filter.mp hf
      have hch : qToAB (qEquiv.symm ⟨f, hfQ⟩) = f :=
        congrArg Subtype.val (qEquiv.apply_symm_apply ⟨f, hfQ⟩)
      rw [← hch] at hfInc
      exact Finset.mem_filter.mpr ⟨(qEquiv.symm ⟨f, hfQ⟩).2, (Graph.restrict_inc.mp hfInc).1⟩
    · obtain ⟨heQ, heInc⟩ := Finset.mem_filter.mp he
      exact ⟨(qEquiv ⟨e, heQ⟩).1, Finset.mem_filter.mpr ⟨(qEquiv ⟨e, heQ⟩).2,
        Graph.restrict_inc.mpr ⟨heInc, e, Finset.mem_union_right _ heQ, rfl⟩⟩,
        congrArg Subtype.val (qEquiv.symm_apply_apply ⟨e, heQ⟩)⟩
  have hproperQ_AB : ∀ f₁ f₂ : E_Q', ∀ u : V, f₁ ≠ f₂ →
      G_AB.Inc f₁.1.1 u → G_AB.Inc f₂.1.1 u → c₀' f₁ ≠ c₀' f₂ := by
    intro f₁ f₂ u hne h₁ h₂ hcol
    have hf₁ : qToAB (qEquiv.symm f₁) = f₁.1 := congrArg Subtype.val (qEquiv.apply_symm_apply f₁)
    have hf₂ : qToAB (qEquiv.symm f₂) = f₂.1 := congrArg Subtype.val (qEquiv.apply_symm_apply f₂)
    rw [← hf₁] at h₁; rw [← hf₂] at h₂
    exact hφ₀_proper (qEquiv.symm f₁) (qEquiv.symm f₂) u (fun h ↦ hne (qEquiv.symm.injective h))
      (Graph.restrict_inc.mp h₁).1 (Graph.restrict_inc.mp h₂).1 (congrArg Subtype.val hcol)
  have hmultQ_AB : ∀ α : C₂, (Finset.univ.filter fun f : E_Q' ↦ c₀' f = α).card ≤ 4 := fun α ↦
    (Finset.card_bij (fun f _ ↦ qEquiv.symm f)
      (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg Subtype.val (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ _ _ h ↦ qEquiv.symm.injective h)
      fun e he ↦ ⟨qEquiv e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [c₀']; rw [qEquiv.symm_apply_apply]
        exact Subtype.ext (Finset.mem_filter.mp he).2⟩,
        qEquiv.symm_apply_apply e⟩).trans_le (hφ₀_mult α.1)
  obtain ⟨col₁, hcol₁_ext⟩ := exists_extension_edgeColoring_of_simple_outside G_AB E_Q'
    (by omega : 1 ≤ 3) (by omega : 1 ≤ 4) c₀' hSimpleOut_AB hdegQ_AB hproperQ_AB hmultQ_AB hΔ_AB
  have hcol₁_mult : ∀ α : C₂, (E_Q'.filter fun f ↦ col₁ f = α).card ≤ 4 := fun α ↦
    (Finset.card_bij (fun f hf ↦ (⟨f, (Finset.mem_filter.mp hf).1⟩ : E_Q'))
      (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcol₁_ext ⟨f, (Finset.mem_filter.mp hf).1⟩).symm.trans (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      fun f hf ↦ ⟨f.1, Finset.mem_filter.mpr ⟨f.2,
        (hcol₁_ext f).trans (Finset.mem_filter.mp hf).2⟩, rfl⟩).trans_le (hmultQ_AB α)
  obtain ⟨col₂, hcol₂_keep, hcol₂_bal⟩ :=
    exists_kempeMissingBalanced_edgeColoring col₁ E_Q' 4 hcol₁_mult
  let φ₂ : E(Gstar) → Option C₂ :=
    fun e ↦ if he : e ∈ E_AB then some (col₂ (eABEquiv ⟨e, he⟩)) else none
  have hφ₂_ext (e : E_Q) : φ₂ e.1 = some (c₀ e) := by
    have heAB : e.1 ∈ E_AB := Finset.mem_union_right _ e.2
    simp only [φ₂, heAB, ↓reduceDIte, Option.some.injEq]
    change col₂ (qEquiv e).1 = c₀ e
    rw [hcol₂_keep (qEquiv e).1 (qEquiv e).2, hcol₁_ext (qEquiv e)]
    exact congrArg c₀ (qEquiv.symm_apply_apply e)
  have hφ₂_proper : IsProperExt Gstar E_Q c₀ φ₂ := isProperExt_iff.mpr
    ⟨fun e₁ e₂ x α h₁ h₂ hc₁ hc₂ ↦ by
      by_cases he₁ : e₁ ∈ E_AB <;> by_cases he₂ : e₂ ∈ E_AB
      · simp only [φ₂, he₁, he₂, ↓reduceDIte, Option.some.injEq] at hc₁ hc₂
        by_contra hne
        exact col₂.ne_of_inc (fun h ↦ hne (congrArg Subtype.val (eABEquiv.injective h)))
          (Graph.restrict_inc.mpr ⟨h₁, e₁, he₁, rfl⟩)
          (Graph.restrict_inc.mpr ⟨h₂, e₂, he₂, rfl⟩) (hc₁.trans hc₂.symm)
      · simp [φ₂, he₂] at hc₂
      · simp [φ₂, he₁] at hc₁
      · simp [φ₂, he₁] at hc₁, hφ₂_ext⟩
  have hφ₂_some (e : E(Gstar)) : (φ₂ e).isSome ↔ e ∈ E_AB := by
    by_cases he : e ∈ E_AB <;> simp [φ₂, he]
  have hmiss_eq (α : C₂) : partialMissingCount Gstar φ₂ α = graphMissingCount G_AB col₂ α := by
    rw [partialMissingCount_def, graphMissingCount_def, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun v _ ↦ ⟨v, by simp [hV_AB]⟩)
      (fun v hv ↦ mem_graphMissingVertices.mpr fun f hf_inc hf_col ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      fun v hv ↦ ⟨v.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isFree_iff.mpr fun e he_inc he_col ↦ ?_⟩), Subtype.ext rfl⟩
    · have hv_free := isFree_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      let e : E_AB := eABEquiv.symm f
      have hf_eq : eABEquiv e = f := eABEquiv.apply_symm_apply f
      exact hv_free e.1 (Graph.restrict_inc.mp hf_inc).1 (by simp [φ₂, e.2, hf_eq, hf_col])
    · by_cases he : e ∈ E_AB
      · simp only [φ₂, he, ↓reduceDIte, Option.some.injEq] at he_col
        exact mem_graphMissingVertices.mp hv (eABEquiv ⟨e, he⟩)
          (Graph.restrict_inc.mpr ⟨he_inc, e, he, rfl⟩) he_col
      · simp [φ₂, he] at he_col
  have hbal₁₆ (α β : C₂) :
      partialMissingCount Gstar φ₂ α ≤ partialMissingCount Gstar φ₂ β + 16 := by
    rw [hmiss_eq α, hmiss_eq β]; simpa using hcol₂_bal α β
  have hsum_miss : ∑ α : C₂, partialMissingCount Gstar φ₂ α =
      ∑ v : V, (Finset.univ.filter fun α : C₂ ↦ IsFree Gstar φ₂ v α).card := by
    simp_rw [partialMissingCount_def, Finset.card_filter]; exact Finset.sum_comm
  have hv_miss_ub (v : V) :
      ((Finset.univ.filter fun α : C₂ ↦ IsFree Gstar φ₂ v α).card : ℝ) < (mRoot m) ^ 4 + 51 := by
    let hitC : Finset C₂ := Finset.univ.filter fun α : C₂ ↦ ¬ IsFree Gstar φ₂ v α
    have hpartC : (Finset.univ.filter fun α : C₂ ↦ IsFree Gstar φ₂ v α).card + hitC.card = k := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C₂))
        (p := fun α : C₂ ↦ IsFree Gstar φ₂ v α)
      rwa [Finset.card_univ, Fintype.card_coe, hC₂_card] at h
    have hhit_eq : hitC.card = G_AB.incidenceCount v := by
      rw [← G_AB.card_filter_inc_eq_incidenceCount v]
      refine (Finset.card_bij (fun f _ ↦ col₂ f)
        (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfree ↦ ?_⟩)
        (fun f₁ hf₁ f₂ hf₂ hcol ↦ by
          by_contra hne
          exact col₂.ne_of_inc hne (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2 hcol)
        fun α hα ↦ ?_).symm
      · let e : E_AB := eABEquiv.symm f
        have hf_eq : eABEquiv e = f := eABEquiv.apply_symm_apply f
        exact isFree_iff.mp hfree e.1 (Graph.restrict_inc.mp (Finset.mem_filter.mp hf).2).1
          (by simp [φ₂, e.2, hf_eq])
      · have hnot : ¬ IsFree Gstar φ₂ v α := (Finset.mem_filter.mp hα).2
        rw [isFree_iff] at hnot; push Not at hnot
        obtain ⟨e, he_inc, he_col⟩ := hnot
        have heAB : e ∈ E_AB := (hφ₂_some e).mp (by simp [he_col])
        simp only [φ₂, heAB, ↓reduceDIte, Option.some.injEq] at he_col
        exact ⟨eABEquiv ⟨e, heAB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Graph.restrict_inc.mpr ⟨he_inc, e, heAB, rfl⟩⟩, he_col⟩
    rw [hhit_eq] at hpartC
    have hpartR : ((Finset.univ.filter fun α : C₂ ↦ IsFree Gstar φ₂ v α).card : ℝ) +
        (G_AB.incidenceCount v : ℝ) = (k : ℝ) := by exact_mod_cast hpartC
    have hlb := (hdeg_bounds v).1
    linarith
  have hr : 1000 ≤ mRoot m := one_thousand_le_mRoot hm
  have hr0 : 0 ≤ mRoot m := mRoot_nonneg m
  have hm6 : (mRoot m) ^ 6 = (m : ℝ) := mRoot_pow_six m
  have hm4 : (mRoot m) ^ 4 = (m : ℝ) ^ ((2 : ℝ) / 3) := mRoot_pow_four m
  have hm10 : (mRoot m) ^ 10 = (m : ℝ) ^ ((5 : ℝ) / 3) := mRoot_pow_ten m
  have hsum_le_prod : ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) ≤
      (2 * (m : ℝ)) * ((mRoot m) ^ 4 + 51) := by
    rw [hsum_miss, Nat.cast_sum]
    calc ∑ v : V, ((Finset.univ.filter fun α : C₂ ↦ IsFree Gstar φ₂ v α).card : ℝ)
        ≤ ∑ _v : V, ((mRoot m) ^ 4 + 51) := Finset.sum_le_sum fun v _ ↦ (hv_miss_ub v).le
      _ = (Fintype.card V : ℝ) * ((mRoot m) ^ 4 + 51) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 * (m : ℝ)) * ((mRoot m) ^ 4 + 51) := by rw [hcardV]; push_cast; ring
  have hr2 : 1000 ^ 2 ≤ (mRoot m) ^ 2 := by nlinarith
  have hr4_ge : 1000 ^ 4 ≤ (mRoot m) ^ 4 := by nlinarith
  have hr6_pos : 0 < (mRoot m) ^ 6 := by positivity
  have hsum_lt_3 : ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) <
      3 * (m : ℝ) ^ ((5 : ℝ) / 3) := by
    have hprod_r : ((∑ α : C₂, partialMissingCount Gstar φ₂ α : ℕ) : ℝ) ≤
        (2 * (mRoot m) ^ 6) * ((mRoot m) ^ 4 + 51) := by rwa [hm6]
    rw [← hm10]
    have h10 : (mRoot m) ^ 6 * (mRoot m) ^ 4 = (mRoot m) ^ 10 := by ring
    nlinarith
  have heq9 (α : C₂) : (partialMissingCount Gstar φ₂ α : ℝ) < 5 * (m : ℝ) ^ ((2 : ℝ) / 3) := by
    have hmul_nat : k * partialMissingCount Gstar φ₂ α ≤
        (∑ β : C₂, partialMissingCount Gstar φ₂ β) + k * 16 := by
      calc k * partialMissingCount Gstar φ₂ α
          = ∑ _β : C₂, partialMissingCount Gstar φ₂ α := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hC₂_card, smul_eq_mul]
        _ ≤ ∑ β : C₂, (partialMissingCount Gstar φ₂ β + 16) :=
              Finset.sum_le_sum fun β _ ↦ hbal₁₆ α β
        _ = (∑ β : C₂, partialMissingCount Gstar φ₂ β) + k * 16 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
                hC₂_card, smul_eq_mul]
    have hmulR : (k : ℝ) * (partialMissingCount Gstar φ₂ α : ℝ) ≤
        ((∑ β : C₂, partialMissingCount Gstar φ₂ β : ℕ) : ℝ) + (k : ℝ) * 16 := by
      exact_mod_cast hmul_nat
    have heq8_num : (2 * (m : ℝ)) * ((mRoot m) ^ 4 + 51) <
        ((m : ℝ) / 2) * (5 * (mRoot m) ^ 4 - 17) := by
      rw [← hm6]; nlinarith
    have heq8 : ((∑ β : C₂, partialMissingCount Gstar φ₂ β : ℕ) : ℝ) <
        (k : ℝ) * (5 * (mRoot m) ^ 4 - 17) := by
      have hpos5 : 0 < 5 * (mRoot m) ^ 4 - 17 := by linarith
      have hk_mul : ((m : ℝ) / 2) * (5 * (mRoot m) ^ 4 - 17) <
          (k : ℝ) * (5 * (mRoot m) ^ 4 - 17) :=
        mul_lt_mul_of_pos_right hm_lt_k hpos5
      linarith
    have hk_pos : 0 < (k : ℝ) := by positivity
    have hlt_mul : (k : ℝ) * (partialMissingCount Gstar φ₂ α : ℝ) <
        (k : ℝ) * (5 * (mRoot m) ^ 4) := by linarith
    rw [← hm4]
    exact lt_of_mul_lt_mul_left hlt_mul hk_pos.le
  exact ⟨C₂, hC₂_sub, hC₂_card, hφ₀_C₂, c₀, φ₂, fun _ ↦ rfl, hφ₂_proper, hφ₂_some, hbal₁₆, heq9,
    hsum_lt_3⟩

end Papers.arxiv_2412_05352
