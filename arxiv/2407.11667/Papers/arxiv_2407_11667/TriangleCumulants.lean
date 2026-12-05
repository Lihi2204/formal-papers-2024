module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.GraphRiemannSums
public import Papers.arxiv_2407_11667.Regimes
public import Papers.arxiv_2407_11667.TriangleDiagrams
public import Papers.arxiv_2407_11667.TriangleTreeEnumeration
public import Papers.arxiv_2407_11667.WalkCumulants

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Triangle Cumulant Asymptotics Across Dense, Dilute, and Sparse Regimes

This module proves the Section 5 triangle diagram-weight and family-weight asymptotic lemmas
(Lemmas 5.1 and 5.2) and Theorem 2.3 (`(2.21)–(2.24)`) for `X^{(α, 3)} = closedWalkCount n 3 α R ψ`
together with its `weightedTriangleCount = (1 / 6) X^{(α, 3)}` corollaries under standard Lean
axioms (`arXiv:2407.11667`). Section 2 Remarks 1–3 (`(2.25)–(2.28)`) and discrepancy
witnesses are formalized in `Papers/arxiv-2407.11667/TriangleRemarks.lean`.

## Main declarations

- `Papers.«arxiv-2407.11667».triFamilyWeight`,
  `Papers.«arxiv-2407.11667».denseTriCumulantLimit`,
  `Papers.«arxiv-2407.11667».diluteTriCumulantLimit`,
  `Papers.«arxiv-2407.11667».sparseTriCumulantLimit`.
- `Papers.«arxiv-2407.11667».tendsto_triDiagramWeight_div`,
  `Papers.«arxiv-2407.11667».tendsto_superTriDiagramWeight_div`: Lemma 5.2 (`(5.10)`).
- `Papers.«arxiv-2407.11667».tendsto_triFamilyWeight_dense_ratio`,
  `Papers.«arxiv-2407.11667».tendsto_triFamilyWeight_dilute_ratio`,
  `Papers.«arxiv-2407.11667».tendsto_triFamilyWeight_sparse_ratio`: Lemma 5.1 (`(5.3)–(5.5)`).
- `Papers.«arxiv-2407.11667».tendsto_cumulant_closedWalkCount_three_dense`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_closedWalkCount_three_dilute`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_closedWalkCount_three_sparse`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_weightedTriangleCount_dense`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_weightedTriangleCount_dilute`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_weightedTriangleCount_sparse`:
  Theorem 2.3 (`(2.21)–(2.24)`) and triangle-count corollaries.

## Source correspondence

`LTWT-06-26.tex`:
- Section 2, Theorem 2.3 (`(2.21)–(2.24)`).
- Section 5, `(5.1)–(5.5)` (Lemma 5.1), `(5.10)` (Lemma 5.2), `(5.11)–(5.14)`.
-/

public section

namespace Papers.arxiv_2407_11667

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped BigOperators

/-! ### 1. Triangle Family Weights, Limiting Cumulants, and Strict Positivity -/

private lemma tendsto_finset_sum {α ι : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {g : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Total diagram weight `𝒲_{N,c,R}(𝒟) = ∑_{D ∈ F} W_{N,c,R}(D)` of a finite family `F` of
triangle diagrams (`(5.3)`). -/
noncomputable def triFamilyWeight {k : ℕ} (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ)
    (F : Finset (TriDiagram k)) : ℝ :=
  ∑ D ∈ F, triDiagramWeight n c α R ψ D

/-- Definitional unfolding of `triFamilyWeight`. -/
theorem triFamilyWeight_def {k : ℕ} (n : ℕ) (c α R : ℝ) (ψ : ℝ → ℝ)
    (F : Finset (TriDiagram k)) :
    triFamilyWeight n c α R ψ F = ∑ D ∈ F, triDiagramWeight n c α R ψ D := by
  unfold triFamilyWeight; rfl

/-- Limiting dense triangle cumulant `Θ_k^{(α, i)} = ∑_{D : MaxTriTree(k)} w^{(α)}(D)` (`(2.21)`,
`(5.11)`). -/
noncomputable def denseTriCumulantLimit (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ D ∈ Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k)), D.spatialIntegral α ψ

/-- Definitional unfolding of `denseTriCumulantLimit`. -/
theorem denseTriCumulantLimit_def (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    denseTriCumulantLimit α ψ k =
      ∑ D ∈ Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k)), D.spatialIntegral α ψ := by
  unfold denseTriCumulantLimit; rfl

/-- Limiting dilute triangle cumulant polynomial
`Θ_k^{(α, ii)}(s) = ∑_{D : SuperTriangleTree(k)} s^{|Cluster(D)|} w^{(α)}(D)` (`(2.22)`,
`(5.13)`). -/
noncomputable def diluteTriCumulantLimit (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ D ∈ Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)),
    s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ

/-- Definitional unfolding of `diluteTriCumulantLimit`. -/
theorem diluteTriCumulantLimit_def (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) (s : ℝ) :
    diluteTriCumulantLimit α ψ k s =
      ∑ D ∈ Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)),
        s ^ (Fintype.card D.Cluster) * D.spatialIntegral α ψ := by
  unfold diluteTriCumulantLimit; rfl

/-- Limiting sparse triangle cumulant `Θ_k^{(α, iii)} = 6^{k - 1} H̃_k^{(α, 3)}` (`(2.23)`). -/
noncomputable def sparseTriCumulantLimit (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  (6 : ℝ) ^ (k - 1) * triangleFourierIntegral α ψ k

/-- Definitional unfolding of `sparseTriCumulantLimit`. -/
theorem sparseTriCumulantLimit_def (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    sparseTriCumulantLimit α ψ k = (6 : ℝ) ^ (k - 1) * triangleFourierIntegral α ψ k := by
  unfold sparseTriCumulantLimit; rfl

/-- Minimal-diagram sum representation `(5.14)` of `sparseTriCumulantLimit`. -/
theorem sparseTriCumulantLimit_eq_sum_minTriTrees {k : ℕ} (hk : 1 ≤ k) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    sparseTriCumulantLimit α ψ k =
      ∑ D ∈ Finset.univ.filter (TriDiagram.IsMinTriTree (k := k)), D.spatialIntegral α ψ := by
  have hmk : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (Or.inr ∘ Or.inr)
  rw [sparseTriCumulantLimit_def, triangleFourierIntegral_eq_spatial hψ hmk]
  have hconst : ∀ D ∈ Finset.univ.filter (TriDiagram.IsMinTriTree (k := k)),
      D.spatialIntegral α ψ = triangleSpatialIntegral α ψ k := fun D hD ↦
    (Finset.mem_filter.mp hD).2.spatialIntegral_eq hψ hmk
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_minTriTreeDiagrams hk, nsmul_eq_mul]
  push_cast; rfl

/-- At `s = 0`, `diluteTriCumulantLimit α ψ k 0 = 0` for `1 ≤ k`. -/
theorem diluteTriCumulantLimit_zero_right {k : ℕ} (hk : 1 ≤ k) (α : ℝ) (ψ : ℝ → ℝ) :
    diluteTriCumulantLimit α ψ k 0 = 0 := by
  rw [diluteTriCumulantLimit_def]
  refine Finset.sum_eq_zero fun D _ ↦ ?_
  have hpos : 0 < Fintype.card D.Cluster := Fintype.card_pos_iff.mpr ⟨D.clusterOf ⟨0, hk⟩⟩
  rw [zero_pow hpos.ne', zero_mul]

/-- Nonnegativity of `D.spatialIntegral α ψ` when `0 ≤ α`. -/
theorem TriDiagram.spatialIntegral_nonneg {k : ℕ} (D : TriDiagram k) {α : ℝ} (hα : 0 ≤ α)
    (ψ : ℝ → ℝ) : 0 ≤ D.spatialIntegral α ψ := by
  rw [D.spatialIntegral_def]
  split_ifs with hV
  · rw [graphSpatialIntegral_def]
    refine integral_nonneg fun x ↦ Finset.prod_nonneg fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    rw [sym2RealEdgeKernel_mk]; exact edgeKernel_nonneg hα ψ _ _
  · exact le_rfl

/-- Strict positivity of `graphSpatialIntegral α ψ G mult` on any connected graph `G` when
`0 ≤ α`. -/
theorem graphSpatialIntegral_pos_of_connected {V : ℕ} (G : SimpleGraph (Fin (V + 1)))
    [Fintype G.edgeSet] (hG : G.Connected) {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (mult : Sym2 (Fin (V + 1)) → ℕ)
    (hmom : ∀ e ∈ G.edgeSet, α = 0 ∨ mult e = 0 ∨ HasAllProfileMoments ψ) :
    0 < graphSpatialIntegral α ψ G mult := by
  classical
  have hn : Tendsto (fun m : ℕ ↦ m ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hR : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRN : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [Function.comp]
    push_cast; field_simp [hm0]
  have hlim := tendsto_connectedGraph_sum_div G hG hψ mult hmom hn hR hRN
  set c₀ : ℝ := (1 / 6 : ℝ) * (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine lt_of_lt_of_le hc₀_pos (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_le : m ≤ m ^ 2 := by nlinarith
  have hm2_nn : (0 : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := Int.natCast_nonneg _
  let boxMap : Fin (m ^ 2 - m) × (Fin V → Fin m) → (Fin (V + 1) → Set.Icc (-(m ^ 2 : ℤ)) (m ^ 2)) :=
    fun p ↦ Fin.cons ⟨(p.1.1 : ℤ), by
        have hlt : p.1.1 < m ^ 2 - m := p.1.2
        have h1 : ((p.1.1 : ℤ)) ≤ ((m ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : p.1.1 ≤ m ^ 2)
        have h0 : (0 : ℤ) ≤ (p.1.1 : ℤ) := Int.natCast_nonneg _
        refine ⟨?_, ?_⟩
        · push_cast at hm2_nn ⊢; linarith
        · push_cast at h1 ⊢; exact h1⟩
      fun j ↦ ⟨(p.1.1 : ℤ) + ((p.2 j).1 : ℤ), by
        have h1 : p.1.1 < m ^ 2 - m := p.1.2
        have h2 : (p.2 j).1 < m := (p.2 j).2
        have hsum : ((p.1.1 + (p.2 j).1 : ℕ) : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := by
          exact_mod_cast (by omega : p.1.1 + (p.2 j).1 ≤ m ^ 2)
        have h0 : (0 : ℤ) ≤ (p.1.1 : ℤ) + ((p.2 j).1 : ℤ) :=
          add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        refine ⟨?_, ?_⟩
        · push_cast at hm2_nn ⊢; linarith
        · push_cast at hsum ⊢; exact hsum⟩
  have hbox_inj : Function.Injective boxMap := fun p₁ p₂ hp ↦ by
    have h0 := congrArg (fun s ↦ (s 0 : ℤ)) hp
    simp only [boxMap, Fin.cons_zero] at h0
    have hp1 : p₁.1 = p₂.1 := Fin.ext (Int.ofNat.inj h0)
    refine Prod.ext hp1 (funext fun j ↦ Fin.ext ?_)
    have hj := congrArg (fun s ↦ (s j.succ : ℤ)) hp
    simp only [boxMap, Fin.cons_succ, hp1] at hj
    omega
  have hterm_ge : ∀ p : Fin (m ^ 2 - m) × (Fin V → Fin m),
      (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card ≤
        ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (m : ℝ) (fun v ↦ (boxMap p v : ℤ)) e :=
    fun p ↦ by
      rw [← Finset.prod_const]
      gcongr with e _
      induction e using Sym2.ind with | _ u v =>
      rw [sym2EdgeKernel_mk, edgeKernel_def]
      have hcoord : ∀ w : Fin (V + 1),
          (p.1.1 : ℤ) ≤ (boxMap p w : ℤ) ∧ (boxMap p w : ℤ) ≤ (p.1.1 : ℤ) + (m : ℤ) :=
        fun w ↦ Fin.cases (by simp [boxMap])
          (fun j ↦ by
            simp only [boxMap, Fin.cons_succ]
            have hlt := (p.2 j).2
            omega) w
      have hdiff_le : |(boxMap p u : ℝ) - (boxMap p v : ℝ)| / (m : ℝ) ≤ 1 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_one hm_pos]
        have hu := hcoord u; have hv := hcoord v
        have h1 : -((m : ℤ) : ℝ) ≤ ((boxMap p u : ℤ) : ℝ) - ((boxMap p v : ℤ) : ℝ) := by
          exact_mod_cast (by omega : -(m : ℤ) ≤ (boxMap p u : ℤ) - (boxMap p v : ℤ))
        have h2 : ((boxMap p u : ℤ) : ℝ) - ((boxMap p v : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (boxMap p u : ℤ) - (boxMap p v : ℤ) ≤ (m : ℤ))
        exact abs_le.mpr ⟨by simpa using h1, by simpa using h2⟩
      set y : ℝ := |(boxMap p u : ℝ) - (boxMap p v : ℝ)| / (m : ℝ)
      have hy0 : 0 ≤ y := by dsimp [y]; positivity
      have hψ_le : ψ y ≤ ψ 1 := hψ.monotoneOn hy0 zero_le_one hdiff_le
      have hsq_le : (ψ y) ^ 2 ≤ (ψ 1) ^ 2 :=
        pow_le_pow_left₀ (hψ.pos y).le hψ_le 2
      have hexp_le : Real.exp (-(ψ 1) ^ 2) ≤ Real.exp (-(ψ y) ^ 2) :=
        Real.exp_le_exp.mpr (neg_le_neg hsq_le)
      have hbase_ge : 1 ≤ 1 + α * (ψ y) ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hα (sq_nonneg _))
      have hone_le : (1 : ℝ) ≤ (1 + α * (ψ y) ^ 2) ^ (mult s(u, v)) :=
        one_le_pow₀ hbase_ge
      calc Real.exp (-(ψ 1) ^ 2)
          = 1 * Real.exp (-(ψ 1) ^ 2) := (one_mul _).symm
        _ ≤ (1 + α * (ψ y) ^ 2) ^ (mult s(u, v)) * Real.exp (-(ψ y) ^ 2) :=
            mul_le_mul hone_le hexp_le (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  have hsum_ge : (((m ^ 2 - m : ℕ) : ℝ) * (m : ℝ) ^ V) *
        (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card ≤
      ∑ s : (Fin (V + 1) → Set.Icc (-(m ^ 2 : ℤ)) (m ^ 2)),
        ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (m : ℝ) (fun v ↦ (s v : ℤ)) e := by
    have himg : (∑ p : Fin (m ^ 2 - m) × (Fin V → Fin m),
          ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (m : ℝ) (fun v ↦ (boxMap p v : ℤ)) e) ≤
        ∑ s : (Fin (V + 1) → Set.Icc (-(m ^ 2 : ℤ)) (m ^ 2)),
          ∏ e ∈ G.edgeFinset, sym2EdgeKernel α ψ (mult e) (m : ℝ) (fun v ↦ (s v : ℤ)) e := by
      rw [← Finset.sum_image (f := fun s ↦ ∏ e ∈ G.edgeFinset,
        sym2EdgeKernel α ψ (mult e) (m : ℝ) (fun v ↦ (s v : ℤ)) e) (g := boxMap)
        (fun _ _ _ _ h ↦ hbox_inj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun s ↦ Finset.prod_nonneg fun e _ ↦ by
        induction e using Sym2.ind with | _ u v =>
        rw [sym2EdgeKernel_mk]; exact edgeKernel_nonneg hα ψ _ _
    refine le_trans ?_ himg
    calc (((m ^ 2 - m : ℕ) : ℝ) * (m : ℝ) ^ V) * (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card
        = ∑ _ : Fin (m ^ 2 - m) × (Fin V → Fin m),
            (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun p _ ↦ hterm_ge p
  have hrat : (1 / 6 : ℝ) ≤
      (((2 * ((m ^ 2 : ℕ) : ℝ) + 1) * (m : ℝ) ^ V)⁻¹ *
        (((m ^ 2 - m : ℕ) : ℝ) * (m : ℝ) ^ V)) := by
    have hm0 : (m : ℝ) ^ V ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have hden_pos : (0 : ℝ) < 2 * ((m ^ 2 : ℕ) : ℝ) + 1 := by positivity
    rw [Nat.cast_sub hm_le, Nat.cast_pow]
    field_simp [hm0, hden_pos.ne']
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  calc c₀ = (1 / 6 : ℝ) * (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card := rfl
    _ ≤ (((2 * ((m ^ 2 : ℕ) : ℝ) + 1) * (m : ℝ) ^ V)⁻¹ *
          (((m ^ 2 - m : ℕ) : ℝ) * (m : ℝ) ^ V)) *
          (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card :=
        mul_le_mul_of_nonneg_right hrat (by positivity)
    _ = ((2 * ((m ^ 2 : ℕ) : ℝ) + 1) * (m : ℝ) ^ V)⁻¹ *
          ((((m ^ 2 - m : ℕ) : ℝ) * (m : ℝ) ^ V) *
            (Real.exp (-(ψ 1) ^ 2)) ^ G.edgeFinset.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Strict positivity of `D.spatialIntegral α ψ` for every e-connected triangle diagram `D`
when `0 ≤ α`. -/
theorem TriDiagram.spatialIntegral_pos {k : ℕ} {D : TriDiagram k} (hD : D.IsEConnected)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    0 < D.spatialIntegral α ψ := by
  classical
  have hk : 1 ≤ k := D.one_le_k_of_isEConnected hD
  have hV1 : 1 ≤ D.V := by have := D.three_le_V hk; omega
  rw [D.spatialIntegral_def]; simp only [hV1, ↓reduceDIte]
  let eFin : Fin ((D.V - 1) + 1) ≃ Fin D.V := finCongr (Nat.sub_add_cancel hV1)
  let hiso : (D.graph.comap eFin) ≃g D.graph := { toEquiv := eFin, map_rel_iff' := Iff.rfl }
  exact graphSpatialIntegral_pos_of_connected (D.graph.comap eFin)
    (hiso.symm.connected_iff.mp hD.graph_connected) hα hψ (fun e' ↦ D.mult (e'.map eFin))
    fun _ _ ↦ hmom.elim Or.inl (Or.inr ∘ Or.inr)

/-- Strict positivity of `denseTriCumulantLimit α ψ k` (`1 ≤ k`, `0 ≤ α`). -/
theorem denseTriCumulantLimit_pos {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    0 < denseTriCumulantLimit α ψ k := by
  classical
  rw [denseTriCumulantLimit_def]
  have hcard_pos : 0 < (Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k))).card := by
    have hc := card_maxTriTreeDiagrams hk
    have hm_pos : 0 < maxTreeDiagramCount k 3 := by rw [maxTreeDiagramCount_def]; positivity
    exact Nat.cast_pos.mp (hc ▸ hm_pos)
  obtain ⟨D₀, hD₀⟩ := Finset.card_pos.mp hcard_pos
  exact lt_of_lt_of_le
    (D₀.spatialIntegral_pos ((D₀.isMaxTriTree_def ▸ (Finset.mem_filter.mp hD₀).2).1) hα hψ hmom)
    (Finset.single_le_sum (fun D _ ↦ D.spatialIntegral_nonneg hα ψ) hD₀)

/-- Strict positivity of `diluteTriCumulantLimit α ψ k s` (`1 ≤ k`, `0 ≤ α`, `0 < s`). -/
theorem diluteTriCumulantLimit_pos {k : ℕ} (hk : 1 ≤ k) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    0 < diluteTriCumulantLimit α ψ k s := by
  classical
  rw [diluteTriCumulantLimit_def]
  have hcard_pos : 0 < (Finset.univ.filter (TriDiagram.IsMinTriTree (k := k))).card := by
    rw [card_minTriTreeDiagrams hk]; positivity
  obtain ⟨D₀, hD₀⟩ := Finset.card_pos.mp hcard_pos
  have hmin : D₀.IsMinTriTree := (Finset.mem_filter.mp hD₀).2
  have hmem : D₀ ∈ Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ D₀, hmin.isSuperTriangleTree⟩
  exact lt_of_lt_of_le
    (mul_pos (pow_pos hs _) (D₀.spatialIntegral_pos (D₀.isMinTriTree_def ▸ hmin).1 hα hψ hmom))
    (Finset.single_le_sum (fun D _ ↦ mul_nonneg (pow_nonneg hs.le _)
      (D.spatialIntegral_nonneg hα ψ)) hmem)

/-- Strict positivity of `sparseTriCumulantLimit α ψ k` (`0 ≤ α`). -/
theorem sparseTriCumulantLimit_pos {k : ℕ} {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    0 < sparseTriCumulantLimit α ψ k := by
  rw [sparseTriCumulantLimit_def]
  exact mul_pos (by positivity)
    (triangleFourierIntegral_pos hψ hα (hmom.elim Or.inl (Or.inr ∘ Or.inr)))

/-! ### 2. Lemma 5.2 (`(5.10)`): Normalized Triangle-Diagram Riemann-Sum Limit -/

/-- **Connected triangle-diagram normalized Riemann-sum limit**: for any e-connected
`D : TriDiagram k`, `((c / N)^E * N * R^{V - 1})⁻¹ * triDiagramWeight n c α R ψ D` converges to
`D.spatialIntegral α ψ`. -/
theorem tendsto_triDiagramWeight_div {k : ℕ} {D : TriDiagram k} (hD : D.IsEConnected)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦
      ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card *
        (Fintype.card (Vertex (n i)) : ℝ) * (R i) ^ (D.V - 1))⁻¹ *
        triDiagramWeight (n i) (c i) α (R i) ψ D)
      l (𝓝 (D.spatialIntegral α ψ)) := by
  classical
  have hk : 1 ≤ k := D.one_le_k_of_isEConnected hD
  have hV1 : 1 ≤ D.V := by have := D.three_le_V hk; omega
  let eFin : Fin ((D.V - 1) + 1) ≃ Fin D.V := finCongr (Nat.sub_add_cancel hV1)
  let G' : SimpleGraph (Fin ((D.V - 1) + 1)) := D.graph.comap eFin
  let mult' : Sym2 (Fin ((D.V - 1) + 1)) → ℕ := fun e' ↦ D.mult (e'.map eFin)
  let hiso : G' ≃g D.graph := { toEquiv := eFin, map_rel_iff' := Iff.rfl }
  have hG'_conn : G'.Connected := hiso.symm.connected_iff.mp hD.graph_connected
  have hmom' : ∀ e' ∈ G'.edgeSet, α = 0 ∨ mult' e' = 0 ∨ HasAllProfileMoments ψ :=
    fun _ _ ↦ hmom.elim Or.inl (Or.inr ∘ Or.inr)
  have hlim := tendsto_connectedGraph_embedding_sum_div G' hG'_conn hψ mult' hmom' hn hR
    (tendsto_div_nat_of_div_vertexCard hn hRN)
  have hsp : D.spatialIntegral α ψ = graphSpatialIntegral α ψ G' mult' := by
    rw [D.spatialIntegral_def]; simp only [hV1, ↓reduceDIte]; rfl
  rw [hsp]
  have hmap_edges : D.graph.edgeFinset = G'.edgeFinset.map eFin.toEmbedding.sym2Map := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_map]
    constructor
    · intro huv
      refine ⟨s(eFin.symm u, eFin.symm v), ?_, by simp⟩
      change D.graph.Adj (eFin (eFin.symm u)) (eFin (eFin.symm v)); simpa using huv
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ u' v' =>
      simp only [Embedding.sym2Map_apply, Sym2.map_mk, Equiv.coe_toEmbedding] at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he'
      · exact he'.symm
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  refine hlim.congr' ?_
  filter_upwards [hc_pos, hc_le, hR (eventually_ge_atTop 1)] with i hci hciN hRi
  have hci0 : 0 < c i := hci
  have hN_ne : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  have hp_ne : (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hci0.ne' hN_ne)
  have hR_ne : (R i) ^ (D.V - 1) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le hRi).ne'
  rw [triDiagramWeight_eq_sum_prod hci0.le hciN α (R i) hψ.even D, ← vertexCard_real (n i)]
  have hsum_eq : (∑ s : Fin D.V ↪ Vertex (n i),
      ∏ e ∈ D.graph.edgeFinset, (c i / (Fintype.card (Vertex (n i)) : ℝ)) *
        sym2EdgeKernel α ψ (D.mult e) (R i) (fun v ↦ (s v : ℤ)) e) =
      (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card *
        ∑ s' : (Fin ((D.V - 1) + 1) ↪ Set.Icc (-(n i : ℤ)) (n i)),
          ∏ e' ∈ G'.edgeFinset,
            sym2EdgeKernel α ψ (mult' e') (R i) (fun w ↦ (s' w : ℤ)) e' := by
    let eEmb : (Fin D.V ↪ Vertex (n i)) ≃ (Fin ((D.V - 1) + 1) ↪ Set.Icc (-(n i : ℤ)) (n i)) :=
      { toFun := fun s ↦ eFin.toEmbedding.trans s
        invFun := fun s' ↦ eFin.symm.toEmbedding.trans s'
        left_inv := fun s ↦ by ext v; simp
        right_inv := fun s' ↦ by ext w; simp }
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv eEmb _ _ fun s ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, hmap_edges, Finset.prod_map]
    congr 1; refine Finset.prod_congr rfl fun e' _ ↦ ?_
    induction e' using Sym2.ind with | _ u' v' =>
    dsimp [eEmb, mult']; simp [sym2EdgeKernel_mk]
  rw [hsum_eq, vertexCard_real (n i)]
  field_simp [hp_ne, hN_ne, hR_ne]

/-- **Lemma 5.2 (`(5.10)`)**: for any super-triangle tree diagram `D` (`D.IsSuperTriangleTree`),
`(N * R^{V - 1} * (c / N)^E)⁻¹ * triDiagramWeight n c α R ψ D` converges to
`D.spatialIntegral α ψ`. -/
theorem tendsto_superTriDiagramWeight_div {k : ℕ} {D : TriDiagram k} (hT : D.IsSuperTriangleTree)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsLargeRadiusLimit l n c R) :
    Tendsto (fun i ↦
      ((Fintype.card (Vertex (n i)) : ℝ) * (R i) ^ (D.V - 1) *
        (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card)⁻¹ *
        triDiagramWeight (n i) (c i) α (R i) ψ D)
      l (𝓝 (D.spatialIntegral α ψ)) := by
  refine (tendsto_triDiagramWeight_div (D.isSuperTriangleTree_def ▸ hT).1 hψ hmom
    hreg.1 hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2 (hreg.2.1 (eventually_gt_atTop 0))).congr
    fun i ↦ ?_
  congr 1; congr 1; ring

/-! ### 3. Plane Scaling Identity and Lemma 5.1 (`(5.3)–(5.5)`) -/

/-- Plane scaling factorization `(c / N)^E * N * R^{V - 1} =
(c R) * (c^2 R / N^2)^{V - 2} * (c / N)^{E + 3 - 2 V}` (`(5.2)`). -/
theorem tri_order_identity {V E : ℕ} (hV3 : 3 ≤ V) (hVE : 2 * V ≤ E + 3)
    {c R N : ℝ} (hN : N ≠ 0) :
    (c / N) ^ E * N * R ^ (V - 1) =
      (c * R) * (c ^ 2 * R / N ^ 2) ^ (V - 2) * (c / N) ^ (E + 3 - 2 * V) := by
  have hexp_c : 1 + 2 * (V - 2) + (E + 3 - 2 * V) = E := by omega
  have hexp_R : 1 + (V - 2) = V - 1 := by omega
  have hexp_N : 2 * (V - 2) + (E + 3 - 2 * V) + 1 = E := by omega
  rw [div_pow, div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul]
  field_simp [hN]
  have hc_pow : c * c ^ (2 * (V - 2)) * c ^ (E + 3 - 2 * V) = c ^ E := by
    calc c * c ^ (2 * (V - 2)) * c ^ (E + 3 - 2 * V)
        = c ^ (1 + 2 * (V - 2) + (E + 3 - 2 * V)) := by rw [pow_add, pow_add, pow_one]
      _ = c ^ E := by rw [hexp_c]
  have hR_pow : R * R ^ (V - 2) = R ^ (V - 1) := by
    calc R * R ^ (V - 2) = R ^ (1 + (V - 2)) := by rw [pow_add, pow_one]
      _ = R ^ (V - 1) := by rw [hexp_R]
  have hN_pow : N * (N ^ (2 * (V - 2)) * N ^ (E + 3 - 2 * V)) = N ^ E := by
    calc N * (N ^ (2 * (V - 2)) * N ^ (E + 3 - 2 * V))
        = N ^ (2 * (V - 2) + (E + 3 - 2 * V) + 1) := by rw [pow_add, pow_add, pow_one]; ring
      _ = N ^ E := by rw [hexp_N]
  calc c ^ E * N * R ^ (V - 1) * N ^ (2 * (V - 2)) * N ^ (E + 3 - 2 * V)
      = c ^ E * R ^ (V - 1) * (N * (N ^ (2 * (V - 2)) * N ^ (E + 3 - 2 * V))) := by ring
    _ = c ^ E * R ^ (V - 1) * N ^ E := by rw [hN_pow]
    _ = (c * c ^ (2 * (V - 2)) * c ^ (E + 3 - 2 * V)) * (R * R ^ (V - 2)) * N ^ E := by
        rw [hc_pow, hR_pow]
    _ = N ^ E * c * R * c ^ (2 * (V - 2)) * R ^ (V - 2) * c ^ (E + 3 - 2 * V) := by ring

private lemma exists_triDiagramWeight_order_le {k : ℕ} (hk : 1 ≤ k) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {D : TriDiagram k} (hDc : D.IsEConnected) :
    ∃ C > 0, ∀ (n : ℕ) {c R : ℝ}, 0 < c → c ≤ 2 * (n : ℝ) + 1 → 1 ≤ R →
      |triDiagramWeight n c α R ψ D| ≤
        C * ((c * R) * (c ^ 2 * R / (Fintype.card (Vertex n) : ℝ) ^ 2) ^ (D.V - 2) *
          (c / (Fintype.card (Vertex n) : ℝ)) ^ (D.graph.edgeFinset.card + 3 - 2 * D.V)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_triDiagramWeight_le hDc hψ hmom
  refine ⟨C, hC_pos, fun n {c R} hc0 hcN hR1 ↦ ?_⟩
  have hN_pos : 0 < (Fintype.card (Vertex n) : ℝ) := vertexCard_pos n
  have hb := hC n hc0.le hcN hR1
  rw [← vertexCard_real n] at hb
  have hid := tri_order_identity (D.three_le_V hk)
    (D.two_mul_V_le_edgeCard_add_three hDc) hN_pos.ne' (c := c) (R := R)
  refine hb.trans_eq ?_
  calc C * (Fintype.card (Vertex n) : ℝ) * R ^ (D.V - 1) *
          (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card
      = C * ((c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
          (Fintype.card (Vertex n) : ℝ) * R ^ (D.V - 1)) := by ring
    _ = C * ((c * R) * (c ^ 2 * R / (Fintype.card (Vertex n) : ℝ) ^ 2) ^ (D.V - 2) *
          (c / (Fintype.card (Vertex n) : ℝ)) ^
            (D.graph.edgeFinset.card + 3 - 2 * D.V)) := by rw [hid]

/-- **Normalized dense family-weight convergence**: in `IsDenseTriangleRegime`, both the maximal
triangle-tree family weight and the full e-connected family weight, divided by
`(c R) * (c^2 R / N^2)^k`, converge to `denseTriCumulantLimit α ψ k`. -/
theorem tendsto_triFamilyWeight_dense_div {k : ℕ} (hk : 1 ≤ k) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseTriangleRegime l n c R) :
    Tendsto (fun i ↦
        ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
          triFamilyWeight (n i) (c i) α (R i) ψ
            (Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k))))
      l (𝓝 (denseTriCumulantLimit α ψ k)) ∧
    Tendsto (fun i ↦
        ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
          triFamilyWeight (n i) (c i) α (R i) ψ
            (Finset.univ.filter (TriDiagram.IsEConnected (k := k))))
      l (𝓝 (denseTriCumulantLimit α ψ k)) := by
  classical
  have hc_pos : ∀ᶠ i in l, 0 < c i := hreg.1.2.1 (eventually_gt_atTop 0)
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hreg.1.2.2.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hmax_lim : Tendsto (fun i ↦
      ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
        triFamilyWeight (n i) (c i) α (R i) ψ
          (Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k))))
      l (𝓝 (denseTriCumulantLimit α ψ k)) := by
    rw [denseTriCumulantLimit_def]
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    refine tendsto_finset_sum _ fun D hD ↦ ?_
    have hDm : D.IsMaxTriTree := (Finset.mem_filter.mp hD).2
    obtain ⟨hDc, hMV, hME⟩ := D.isMaxTriTree_def ▸ hDm
    refine (tendsto_triDiagramWeight_div hDc hψ hmom hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1
      hreg.1.2.2.2.2 hc_pos).congr' ?_
    filter_upwards [hc_pos, hreg.1.2.2.1 (eventually_ge_atTop 1)] with i hci hRi
    have hci0 : 0 < c i := hci
    have hR0 : 0 < R i := zero_lt_one.trans_le hRi
    have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
    let V : ℕ := D.V
    let E : ℕ := D.graph.edgeFinset.card
    symm
    change ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
        triDiagramWeight (n i) (c i) α (R i) ψ D =
      ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
        (Fintype.card (Vertex (n i)) : ℝ) * (R i) ^ (V - 1))⁻¹ *
        triDiagramWeight (n i) (c i) α (R i) ψ D
    congr 1; congr 1
    have hid := tri_order_identity (V := V) (E := E) (by change 3 ≤ D.V; exact D.three_le_V hk)
      (by change 2 * D.V ≤ D.graph.edgeFinset.card + 3; exact D.two_mul_V_le_edgeCard_add_three hDc)
      hN0 (c := c i) (R := R i)
    rw [hid]
    have hV2 : V - 2 = k := by change D.V - 2 = k; omega
    have hd0 : E + 3 - 2 * V = 0 := by change D.graph.edgeFinset.card + 3 - 2 * D.V = 0; omega
    rw [hV2, hd0, pow_zero, mul_one]
  refine ⟨hmax_lim, ?_⟩
  have hsub : Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k)) ⊆
      Finset.univ.filter (TriDiagram.IsEConnected (k := k)) := fun D hD ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ D, (D.isMaxTriTree_def ▸ (Finset.mem_filter.mp hD).2).1⟩
  have hrest : Tendsto (fun i ↦
      ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
        triFamilyWeight (n i) (c i) α (R i) ψ
          (Finset.univ.filter (TriDiagram.IsEConnected (k := k)) \
            Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k)))) l (𝓝 0) := by
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    have h0 := tendsto_finset_sum
      (Finset.univ.filter (TriDiagram.IsEConnected (k := k)) \
        Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k)))
      (f := fun D i ↦
        ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
          triDiagramWeight (n i) (c i) α (R i) ψ D)
      (g := fun _ ↦ (0 : ℝ)) fun D hD ↦ by
        obtain ⟨hDc_mem, hnotM⟩ := Finset.mem_sdiff.mp hD
        have hDc : D.IsEConnected := (Finset.mem_filter.mp hDc_mem).2
        obtain ⟨C, _, hC⟩ := exists_triDiagramWeight_order_le hk hψ hmom hDc
        have hVk : D.V < k + 2 := lt_of_le_of_ne (D.V_le_add_two hDc) fun hEq ↦
          hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ D, D.isMaxTriTree_iff.mpr ⟨hDc, hEq⟩⟩)
        set m : ℕ := k - (D.V - 2)
        set d : ℕ := D.graph.edgeFinset.card + 3 - 2 * D.V
        have hm1 : 1 ≤ m := by
          have := D.three_le_V hk; dsimp [m]; omega
        have hu_inv : Tendsto (fun i ↦
            ((c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ m)⁻¹) l (𝓝 0) :=
          ((tendsto_pow_atTop (by omega : m ≠ 0)).comp hreg.2).inv_tendsto_atTop
        have hdom : Tendsto (fun i ↦ C *
            ((c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ m)⁻¹ *
            (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
          rcases Nat.eq_zero_or_pos d with hd0 | hdp
          · simpa [hd0] using tendsto_const_nhds.mul hu_inv
          · simpa [zero_pow hdp.ne'] using
              (tendsto_const_nhds.mul hu_inv).mul (hreg.1.2.2.2.2.pow d)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [hc_pos, hc_le, hreg.1.2.2.1 (eventually_ge_atTop 1)] with i hci hciN hRi
        have hci0 : 0 < c i := hci
        have hR0 : 0 < R i := zero_lt_one.trans_le hRi
        have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity)]
        have hm_add : (D.V - 2) + m = k := by
          have := D.three_le_V hk; dsimp [m]; omega
        calc ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
              |triDiagramWeight (n i) (c i) α (R i) ψ D|
            ≤ ((c i * R i) * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k)⁻¹ *
                (C * ((c i * R i) *
                  (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ (D.V - 2) *
                  (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d)) :=
              mul_le_mul_of_nonneg_left (hC (n i) hci0 hciN hRi) (by positivity)
          _ = C * ((c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ m)⁻¹ *
                (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d := by
              have hpow_k :
                  (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ k =
                    (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ (D.V - 2) *
                      (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ m := by
                rw [← pow_add, hm_add]
              rw [hpow_k]
              have hu_pos : 0 < c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2 := by
                positivity
              field_simp [hci0.ne', hR0.ne', hu_pos.ne']
    rwa [Finset.sum_const_zero] at h0
  have hadd := hmax_lim.add hrest
  rw [add_zero] at hadd
  refine hadd.congr fun i ↦ ?_
  rw [← mul_add, triFamilyWeight_def, triFamilyWeight_def, triFamilyWeight_def,
    ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]

/-- **Normalized dilute family-weight convergence**: in `IsDiluteTriangleRegime l n c R s`, both
the super-triangle tree family weight and the full e-connected family weight, divided by `c * R`,
converge to `diluteTriCumulantLimit α ψ k s`. -/
theorem tendsto_triFamilyWeight_dilute_div {k : ℕ} (hk : 1 ≤ k) {α s : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsDiluteTriangleRegime l n c R s) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ *
        triFamilyWeight (n i) (c i) α (R i) ψ
          (Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k))))
      l (𝓝 (diluteTriCumulantLimit α ψ k s)) ∧
    Tendsto (fun i ↦ (c i * R i)⁻¹ *
        triFamilyWeight (n i) (c i) α (R i) ψ
          (Finset.univ.filter (TriDiagram.IsEConnected (k := k))))
      l (𝓝 (diluteTriCumulantLimit α ψ k s)) := by
  classical
  have hc_pos : ∀ᶠ i in l, 0 < c i := hreg.1.2.1 (eventually_gt_atTop 0)
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hreg.1.2.2.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hsup_lim : Tendsto (fun i ↦ (c i * R i)⁻¹ *
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k))))
      l (𝓝 (diluteTriCumulantLimit α ψ k s)) := by
    rw [diluteTriCumulantLimit_def]
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    refine tendsto_finset_sum _ fun D hD ↦ ?_
    have hDs : D.IsSuperTriangleTree := (Finset.mem_filter.mp hD).2
    obtain ⟨hDc, hVc, hEc⟩ := D.isSuperTriangleTree_iff.mp hDs
    have hterm := (hreg.2.pow (Fintype.card D.Cluster)).mul
      (tendsto_triDiagramWeight_div hDc hψ hmom hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1
        hreg.1.2.2.2.2 hc_pos)
    refine hterm.congr' ?_
    filter_upwards [hc_pos, hreg.1.2.2.1 (eventually_ge_atTop 1)] with i hci hRi
    have hci0 : 0 < c i := hci
    have hR0 : 0 < R i := zero_lt_one.trans_le hRi
    have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
    let V : ℕ := D.V
    let E : ℕ := D.graph.edgeFinset.card
    change _ * (((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
        (Fintype.card (Vertex (n i)) : ℝ) * (R i) ^ (V - 1))⁻¹ *
        triDiagramWeight (n i) (c i) α (R i) ψ D) = _
    have hid := tri_order_identity (V := V) (E := E) (by change 3 ≤ D.V; exact D.three_le_V hk)
      (by change 2 * D.V ≤ D.graph.edgeFinset.card + 3; exact D.two_mul_V_le_edgeCard_add_three hDc)
      hN0 (c := c i) (R := R i)
    have hV2 : V - 2 = Fintype.card D.Cluster := by change D.V - 2 = _; omega
    have hd0 : E + 3 - 2 * V = 0 := by change D.graph.edgeFinset.card + 3 - 2 * D.V = 0; omega
    rw [hid, hV2, hd0, pow_zero, mul_one]
    have hu_pos : 0 < c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2 := by
      have hN_pos := vertexCard_pos (n i); positivity
    field_simp [hci0.ne', hR0.ne', hu_pos.ne']
  refine ⟨hsup_lim, ?_⟩
  have hsub : Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)) ⊆
      Finset.univ.filter (TriDiagram.IsEConnected (k := k)) := fun D hD ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ D, (D.isSuperTriangleTree_def ▸ (Finset.mem_filter.mp hD).2).1⟩
  have hrest : Tendsto (fun i ↦ (c i * R i)⁻¹ *
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k)) \
          Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)))) l (𝓝 0) := by
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    have h0 := tendsto_finset_sum
      (Finset.univ.filter (TriDiagram.IsEConnected (k := k)) \
        Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)))
      (f := fun D i ↦ (c i * R i)⁻¹ * triDiagramWeight (n i) (c i) α (R i) ψ D)
      (g := fun _ ↦ (0 : ℝ)) fun D hD ↦ by
        obtain ⟨hDc_mem, hnotS⟩ := Finset.mem_sdiff.mp hD
        have hDc : D.IsEConnected := (Finset.mem_filter.mp hDc_mem).2
        obtain ⟨C, _, hC⟩ := exists_triDiagramWeight_order_le hk hψ hmom hDc
        set d : ℕ := D.graph.edgeFinset.card + 3 - 2 * D.V
        have hd1 : 1 ≤ d := by
          have hVE := D.two_mul_V_le_edgeCard_add_three hDc
          have hne : 2 * D.V ≠ D.graph.edgeFinset.card + 3 := fun hEq ↦
            hnotS (Finset.mem_filter.mpr
              ⟨Finset.mem_univ D, D.isSuperTriangleTree_def ▸ ⟨hDc, hEq⟩⟩)
          dsimp [d]; omega
        have hdom : Tendsto (fun i ↦ C *
            |c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2| ^ (D.V - 2) *
            (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
          simpa [zero_pow (by omega : d ≠ 0)] using
            (tendsto_const_nhds.mul (hreg.2.abs.pow (D.V - 2))).mul (hreg.1.2.2.2.2.pow d)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [hc_pos, hc_le, hreg.1.2.2.1 (eventually_ge_atTop 1)] with i hci hciN hRi
        have hci0 : 0 < c i := hci
        have hR0 : 0 < R i := zero_lt_one.trans_le hRi
        have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (mul_pos hci0 hR0),
          abs_of_pos (by positivity : 0 < c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)]
        calc (c i * R i)⁻¹ * |triDiagramWeight (n i) (c i) α (R i) ψ D|
            ≤ (c i * R i)⁻¹ *
                (C * ((c i * R i) *
                  (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ (D.V - 2) *
                  (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d)) :=
              mul_le_mul_of_nonneg_left (hC (n i) hci0 hciN hRi) (by positivity)
          _ = C * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ (D.V - 2) *
                (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d := by
              field_simp [hci0.ne', hR0.ne']
    rwa [Finset.sum_const_zero] at h0
  have hadd := hsup_lim.add hrest
  rw [add_zero] at hadd
  refine hadd.congr fun i ↦ ?_
  rw [← mul_add, triFamilyWeight_def, triFamilyWeight_def, triFamilyWeight_def,
    ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]

/-- **Normalized sparse family-weight convergence (general auxiliary form)**: under `n → ∞`,
`R → ∞`, `R / N → 0`, `c / N → 0`, `c^2 R / N^2 → 0`, and eventually `0 < c`, both the minimal
triangle-tree family weight and the full e-connected family weight, divided by `c^3 R^2 / N^2`,
converge to `sparseTriCumulantLimit α ψ k`. -/
theorem tendsto_triFamilyWeight_sparse_div_aux {k : ℕ} (hk : 1 ≤ k) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hu : Tendsto (fun i ↦ c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) l (𝓝 0))
    (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦
        (c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)⁻¹ *
          triFamilyWeight (n i) (c i) α (R i) ψ
            (Finset.univ.filter (TriDiagram.IsMinTriTree (k := k))))
      l (𝓝 (sparseTriCumulantLimit α ψ k)) ∧
    Tendsto (fun i ↦
        (c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)⁻¹ *
          triFamilyWeight (n i) (c i) α (R i) ψ
            (Finset.univ.filter (TriDiagram.IsEConnected (k := k))))
      l (𝓝 (sparseTriCumulantLimit α ψ k)) := by
  classical
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hmin_lim : Tendsto (fun i ↦
      (c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)⁻¹ *
        triFamilyWeight (n i) (c i) α (R i) ψ
          (Finset.univ.filter (TriDiagram.IsMinTriTree (k := k))))
      l (𝓝 (sparseTriCumulantLimit α ψ k)) := by
    rw [sparseTriCumulantLimit_eq_sum_minTriTrees hk hψ hmom]
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    refine tendsto_finset_sum _ fun D hD ↦ ?_
    have hDm : D.IsMinTriTree := (Finset.mem_filter.mp hD).2
    obtain ⟨hDc, hV3, hE3⟩ := D.isMinTriTree_def ▸ hDm
    refine (tendsto_triDiagramWeight_div hDc hψ hmom hn hR hRN hp hc_pos).congr' ?_
    filter_upwards [hc_pos, hR (eventually_ge_atTop 1)] with i hci hRi
    have hci0 : 0 < c i := hci
    have hR0 : 0 < R i := zero_lt_one.trans_le hRi
    have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
    congr 1; congr 1; rw [hE3, hV3]; field_simp [hN0]
  refine ⟨hmin_lim, ?_⟩
  have hsub : Finset.univ.filter (TriDiagram.IsMinTriTree (k := k)) ⊆
      Finset.univ.filter (TriDiagram.IsEConnected (k := k)) := fun D hD ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ D, (D.isMinTriTree_def ▸ (Finset.mem_filter.mp hD).2).1⟩
  have hrest : Tendsto (fun i ↦
      (c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)⁻¹ *
        triFamilyWeight (n i) (c i) α (R i) ψ
          (Finset.univ.filter (TriDiagram.IsEConnected (k := k)) \
            Finset.univ.filter (TriDiagram.IsMinTriTree (k := k)))) l (𝓝 0) := by
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    have h0 := tendsto_finset_sum
      (Finset.univ.filter (TriDiagram.IsEConnected (k := k)) \
        Finset.univ.filter (TriDiagram.IsMinTriTree (k := k)))
      (f := fun D i ↦
        (c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)⁻¹ *
          triDiagramWeight (n i) (c i) α (R i) ψ D)
      (g := fun _ ↦ (0 : ℝ)) fun D hD ↦ by
        obtain ⟨hDc_mem, hnotMin⟩ := Finset.mem_sdiff.mp hD
        have hDc : D.IsEConnected := (Finset.mem_filter.mp hDc_mem).2
        obtain ⟨C, _, hC⟩ := exists_triDiagramWeight_order_le hk hψ hmom hDc
        have hV4 : 4 ≤ D.V := by
          have hV3 := D.three_le_V hk
          have hne3 : D.V ≠ 3 := fun hEq ↦
            hnotMin (Finset.mem_filter.mpr
              ⟨Finset.mem_univ D, D.isMinTriTree_iff_V_eq_three.mpr hEq⟩)
          omega
        set m : ℕ := D.V - 3
        set d : ℕ := D.graph.edgeFinset.card + 3 - 2 * D.V
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hu_pow : Tendsto (fun i ↦
            (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ m) l (𝓝 0) := by
          simpa [zero_pow (by omega : m ≠ 0)] using hu.pow m
        have hdom : Tendsto (fun i ↦ C *
            (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ m *
            (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
          rcases Nat.eq_zero_or_pos d with hd0 | hdp
          · simpa [hd0] using tendsto_const_nhds.mul hu_pow
          · simpa [zero_pow hdp.ne'] using (tendsto_const_nhds.mul hu_pow).mul (hp.pow d)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [hc_pos, hc_le, hR (eventually_ge_atTop 1)] with i hci hciN hRi
        have hci0 : 0 < c i := hci
        have hR0 : 0 < R i := zero_lt_one.trans_le hRi
        have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity)]
        have hm_succ : m + 1 = D.V - 2 := by dsimp [m]; omega
        calc (c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)⁻¹ *
              |triDiagramWeight (n i) (c i) α (R i) ψ D|
            ≤ (c i ^ 3 * R i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ^ 2)⁻¹ *
                (C * ((c i * R i) *
                  (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ (D.V - 2) *
                  (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d)) :=
              mul_le_mul_of_nonneg_left (hC (n i) hci0 hciN hRi) (by positivity)
          _ = C * (c i ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) ^ m *
                (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d := by
              rw [← hm_succ, pow_succ _ m]
              field_simp [hci0.ne', hR0.ne', hN_pos.ne']
    rwa [Finset.sum_const_zero] at h0
  have hadd := hmin_lim.add hrest
  rw [add_zero] at hadd
  refine hadd.congr fun i ↦ ?_
  rw [← mul_add, triFamilyWeight_def, triFamilyWeight_def, triFamilyWeight_def,
    ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]

/-- **Lemma 5.1(i) (`(5.3)`)**: in the dense triangle regime (`c^2 R / N^2 → ∞`), the ratio
`𝒲(𝔇^{μ, con}) / 𝒲(𝔗^{μ, max})` converges to `1` (`0 ≤ α`). -/
theorem tendsto_triFamilyWeight_dense_ratio {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseTriangleRegime l n c R) :
    Tendsto (fun i ↦
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k))) /
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k)))) l (𝓝 1) := by
  obtain ⟨hmax, hcon⟩ := tendsto_triFamilyWeight_dense_div hk hψ hmom hreg
  have hL := denseTriCumulantLimit_pos hk hα hψ hmom
  have hdiv := hcon.div hmax hL.ne'
  rw [div_self hL.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 := vertexCard_pos (n i)
  exact mul_div_mul_left _ _ (inv_ne_zero (by positivity))

/-- **Lemma 5.1(ii) (`(5.4)`)**: in the dilute triangle regime (`c^2 R / N^2 → s`, `0 < s`), the
ratio `𝒲(𝔇^{μ, con}) / 𝒲(𝔗^{μ})` converges to `1` (`0 ≤ α`). -/
theorem tendsto_triFamilyWeight_dilute_ratio {k : ℕ} (hk : 1 ≤ k) {α s : ℝ} (hα : 0 ≤ α)
    (hs : 0 < s) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsDiluteTriangleRegime l n c R s) :
    Tendsto (fun i ↦
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k))) /
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)))) l (𝓝 1) := by
  obtain ⟨hsup, hcon⟩ := tendsto_triFamilyWeight_dilute_div hk hψ hmom hreg
  have hL := diluteTriCumulantLimit_pos hk hα hs hψ hmom
  have hdiv := hcon.div hsup hL.ne'
  rw [div_self hL.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  exact mul_div_mul_left _ _ (inv_ne_zero (mul_pos hci (zero_lt_one.trans_le hRi)).ne')

/-- **Lemma 5.1(iii) (`(5.5)`)**: in the sparse triangle regime (`c^2 R / N^2 → 0`), the ratio
`𝒲(𝔇^{μ, con}) / 𝒲(𝔗^{μ, min})` converges to `1` (`0 ≤ α`). -/
theorem tendsto_triFamilyWeight_sparse_ratio {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsSparseTriangleRegime l n c R) :
    Tendsto (fun i ↦
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k))) /
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsMinTriTree (k := k)))) l (𝓝 1) := by
  obtain ⟨hmin, hcon⟩ := tendsto_triFamilyWeight_sparse_div_aux hk hψ hmom
    hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
    (hreg.1.2.1 (eventually_gt_atTop 0))
  have hL := sparseTriCumulantLimit_pos (k := k) hα hψ hmom
  have hdiv := hcon.div hmin hL.ne'
  rw [div_self hL.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 := vertexCard_pos (n i)
  exact mul_div_mul_left _ _ (inv_ne_zero (by positivity))

/-! ### 4. Theorem 2.3 (`(2.21)–(2.24)`) and Triangle-Count Corollaries -/

/-- Transfer of asymptotic convergence from the e-connected triangle-diagram family weight
`triFamilyWeight` to the `k`-th cumulant of `closedWalkCount n 3 α R ψ` via the Section 5
subleading remainder bound (`(5.1)–(5.2)`). -/
theorem tendsto_tri_cumulant_of_connected_sum {k : ℕ} (hk : 1 ≤ k)
    {α L : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R S : ι → ℝ}
    (hc_pos : ∀ᶠ i in l, 0 ≤ c i)
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hS_pos : ∀ᶠ i in l, 0 < S i)
    (hcon : Tendsto (fun i ↦ (S i)⁻¹ *
      triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k)))) l (𝓝 L)) :
    Tendsto (fun i ↦ (S i)⁻¹ * cumulant (closedWalkCount (n i) 3 α (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) l (𝓝 L) := by
  classical
  set C_k : ℝ := ((Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
      2 ≤ P.parts.card).sum fun P ↦ ((P.parts.card - 1).factorial : ℝ))
  have hCk_nn : 0 ≤ C_k := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hdiff : Tendsto (fun i ↦ (S i)⁻¹ * cumulant (closedWalkCount (n i) 3 α (R i) ψ) k
        (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ) -
      (S i)⁻¹ * triFamilyWeight (n i) (c i) α (R i) ψ
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k)))) l (𝓝 0) := by
    have hdom : Tendsto (fun i ↦ C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) *
        |(S i)⁻¹ * triFamilyWeight (n i) (c i) α (R i) ψ
          (Finset.univ.filter (TriDiagram.IsEConnected (k := k)))|) l (𝓝 0) := by
      conv_rhs => rw [show (0 : ℝ) = C_k * 0 * |L| by ring]
      exact (tendsto_const_nhds.mul hp).mul hcon.abs
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hc_pos, hc_le, hS_pos] with i hci0 hciN hSi
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hSi), triFamilyWeight_def]
    have hb := abs_cumulant_closedWalkCount_three_sub_sum_connected_le hk (n i) hci0 hciN α (R i) hψ
    rw [abs_of_nonneg hα, ← vertexCard_real (n i)] at hb
    calc (S i)⁻¹ * |cumulant (closedWalkCount (n i) 3 α (R i) ψ) k
            (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ) - ∑ D ∈ _, _|
        ≤ (S i)⁻¹ * (C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) * ∑ D ∈ _, _) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hSi).le
      _ ≤ C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) * |(S i)⁻¹ * ∑ D ∈ _, _| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hSi)]
          have : ∑ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
              triDiagramWeight (n i) (c i) α (R i) ψ D ≤
              |∑ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
                triDiagramWeight (n i) (c i) α (R i) ψ D| := le_abs_self _
          have hfac : 0 ≤ C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) * (S i)⁻¹ :=
            mul_nonneg (mul_nonneg hCk_nn (div_nonneg hci0 (vertexCard_pos (n i)).le))
              (inv_pos.mpr hSi).le
          nlinarith
  simpa using hdiff.add hcon

/-- **Theorem 2.3(i) (`(2.21)`)**: in the dense triangle regime (`c^2 R / N^2 → ∞`),
`(c R)⁻¹ * cumulant ((N^2 / (c^2 R)) X^{(α, 3)}) k` converges to `denseTriCumulantLimit α ψ k`
(`0 ≤ α`). -/
theorem tendsto_cumulant_closedWalkCount_three_dense {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseTriangleRegime l n c R) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant
      (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 2 * R i)) *
        closedWalkCount (n i) 3 α (R i) ψ G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (denseTriCumulantLimit α ψ k)) := by
  obtain ⟨_, hcon⟩ := tendsto_triFamilyWeight_dense_div hk hψ hmom hreg
  have hraw := tendsto_tri_cumulant_of_connected_sum hk hα hψ.even
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0)] with i hi using hi.le)
    hreg.1.2.2.2.2
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
        with i hci hRi
        have hci0 : 0 < c i := hci
        have hR0 : 0 < R i := zero_lt_one.trans_le hRi
        have hN0 := vertexCard_pos (n i)
        positivity)
    hcon
  refine hraw.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci0 : 0 < c i := hci
  have hR0 : 0 < R i := zero_lt_one.trans_le hRi
  have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  rw [cumulant_const_mul (zero_mem_interior_integrableExpSet_of_finite _ _) _ k, ← mul_assoc]
  congr 1; rw [div_pow, div_pow]; field_simp [hci0.ne', hR0.ne', hN0]

/-- **Theorem 2.3(ii) (`(2.22)`)**: in the dilute triangle regime (`c^2 R / N^2 → s`),
`(c R)⁻¹ * cumulant (X^{(α, 3)}) k` converges to `diluteTriCumulantLimit α ψ k s` (`0 ≤ α`). -/
theorem tendsto_cumulant_closedWalkCount_three_dilute {k : ℕ} (hk : 1 ≤ k)
    {α s : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsDiluteTriangleRegime l n c R s) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant (closedWalkCount (n i) 3 α (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (diluteTriCumulantLimit α ψ k s)) := by
  obtain ⟨_, hcon⟩ := tendsto_triFamilyWeight_dilute_div hk hψ hmom hreg
  exact tendsto_tri_cumulant_of_connected_sum hk hα hψ.even
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0)] with i hi using hi.le)
    hreg.1.2.2.2.2
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
        with i hci hRi using mul_pos hci (zero_lt_one.trans_le hRi))
    hcon

/-- **Theorem 2.3(iii) (`(2.23)–(2.24)`)**: in the sparse triangle regime (`c^2 R / N^2 → 0`),
`(N^2 / (c^3 R^2)) * cumulant (X^{(α, 3)}) k` converges to
`sparseTriCumulantLimit α ψ k = 6^{k - 1} H̃_k^{(α, 3)}` (`0 ≤ α`). -/
theorem tendsto_cumulant_closedWalkCount_three_sparse {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsSparseTriangleRegime l n c R) :
    Tendsto (fun i ↦
      ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 3 * R i ^ 2)) *
        cumulant (closedWalkCount (n i) 3 α (R i) ψ) k
          (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (sparseTriCumulantLimit α ψ k)) := by
  obtain ⟨_, hcon⟩ := tendsto_triFamilyWeight_sparse_div_aux hk hψ hmom
    hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
    (hreg.1.2.1 (eventually_gt_atTop 0))
  refine (tendsto_tri_cumulant_of_connected_sum hk hα hψ.even
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0)] with i hi using hi.le)
    hreg.1.2.2.2.2
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
        with i hci hRi
        have hci0 : 0 < c i := hci
        have hR0 : 0 < R i := zero_lt_one.trans_le hRi
        have hN0 := vertexCard_pos (n i)
        positivity)
    hcon).congr fun i ↦ by rw [inv_div]

/-- Dense cumulant convergence for `weightedTriangleCount = (1 / 6) X^{(α, 3)}`. -/
theorem tendsto_cumulant_weightedTriangleCount_dense {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseTriangleRegime l n c R) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant
      (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 2 * R i)) *
        weightedTriangleCount (n i) α (R i) ψ G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 ((1 / 6 : ℝ) ^ k * denseTriCumulantLimit α ψ k)) := by
  refine ((tendsto_cumulant_closedWalkCount_three_dense hk hα hψ hmom hreg).const_mul
    ((1 / 6 : ℝ) ^ k)).congr fun i ↦ ?_
  have hfn : (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 2 * R i)) *
      weightedTriangleCount (n i) α (R i) ψ G) =
      fun G ↦ (1 / 6 : ℝ) * (((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 2 * R i)) *
        closedWalkCount (n i) 3 α (R i) ψ G) := by
    ext G; rw [weightedTriangleCount_def]; ring
  change (1 / 6 : ℝ) ^ k * ((c i * R i)⁻¹ * cumulant _ k _) =
    (c i * R i)⁻¹ * cumulant
      (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 2 * R i)) *
        weightedTriangleCount (n i) α (R i) ψ G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)
  rw [hfn, cumulant_const_mul (zero_mem_interior_integrableExpSet_of_finite _ _) (1 / 6 : ℝ) k]
  ring

/-- Dilute cumulant convergence for `weightedTriangleCount = (1 / 6) X^{(α, 3)}`. -/
theorem tendsto_cumulant_weightedTriangleCount_dilute {k : ℕ} (hk : 1 ≤ k)
    {α s : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hreg : IsDiluteTriangleRegime l n c R s) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant (weightedTriangleCount (n i) α (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 ((1 / 6 : ℝ) ^ k * diluteTriCumulantLimit α ψ k s)) := by
  refine ((tendsto_cumulant_closedWalkCount_three_dilute hk hα hψ hmom hreg).const_mul
    ((1 / 6 : ℝ) ^ k)).congr fun i ↦ ?_
  have hfn : weightedTriangleCount (n i) α (R i) ψ =
      fun G ↦ (1 / 6 : ℝ) * closedWalkCount (n i) 3 α (R i) ψ G := by
    ext G; exact weightedTriangleCount_def _ _ _ _ _
  rw [hfn, cumulant_const_mul (zero_mem_interior_integrableExpSet_of_finite _ _) (1 / 6 : ℝ) k]
  ring

/-- Sparse cumulant convergence for `weightedTriangleCount = (1 / 6) X^{(α, 3)}`:
`(N^2 / (c^3 R^2)) * cumulant (T^{(α)}) k → (1 / 6) H̃_k^{(α, 3)}` (`(6.14)`). -/
theorem tendsto_cumulant_weightedTriangleCount_sparse {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsSparseTriangleRegime l n c R) :
    Tendsto (fun i ↦
      ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c i ^ 3 * R i ^ 2)) *
        cumulant (weightedTriangleCount (n i) α (R i) ψ) k
          (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 ((1 / 6 : ℝ) * triangleFourierIntegral α ψ k)) := by
  have h6 : (1 / 6 : ℝ) ^ k * sparseTriCumulantLimit α ψ k =
      (1 / 6 : ℝ) * triangleFourierIntegral α ψ k := by
    rw [sparseTriCumulantLimit_def]
    rcases k with _ | k'
    · omega
    · simp only [Nat.add_sub_cancel]
      rw [pow_succ' (1 / 6 : ℝ) k', mul_assoc ((1 / 6 : ℝ)) ((1 / 6 : ℝ) ^ k'),
        ← mul_assoc ((1 / 6 : ℝ) ^ k'), ← mul_pow]
      norm_num
  rw [← h6]
  refine ((tendsto_cumulant_closedWalkCount_three_sparse hk hα hψ hmom hreg).const_mul
    ((1 / 6 : ℝ) ^ k)).congr fun i ↦ ?_
  have hfn : weightedTriangleCount (n i) α (R i) ψ =
      fun G ↦ (1 / 6 : ℝ) * closedWalkCount (n i) 3 α (R i) ψ G := by
    ext G; exact weightedTriangleCount_def _ _ _ _ _
  rw [hfn, cumulant_const_mul (zero_mem_interior_integrableExpSet_of_finite _ _) (1 / 6 : ℝ) k]
  ring

end Papers.arxiv_2407_11667
