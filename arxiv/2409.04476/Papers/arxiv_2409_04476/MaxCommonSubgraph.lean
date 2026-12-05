module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Defs
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.QuboBridge
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Penalized
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induced Subgraph and Maximum Common Induced Subgraph QUBO Theorems

Top-level correctness theorems, canonical QUBO matrix characterizations, non-degenerate `P₄` vs
`C₄` benchmark, and parameter-sharpness counterexamples for the Induced Sub-graph and Maximum
Common Induced Sub-graph (MCIS) QUBO formulations from Fuidio, Canale, and Sotelo, *"QUBO
formulation for the Snake-in-the-box and Coil-in-the-box problems"*, `arXiv:2409.04476v1`, under
standard Lean axioms.

## Main declarations

- **Induced Sub-graph QUBO matrix theorem**:
  `exists_isQUBOMinSol_induced_zero_iff_nonempty_embedding`.
- **Main MCIS correctness theorems**:
  `mcis_minimizer_isInducedPartialIso`, `mcis_minimizer_max_common_induced_subgraph`,
  `mcis_minimizer_card_ge_of_common_embedding`, `isMcisMin_isoInd_of_max_common_induced`,
  `mcis_ordered_hb_minimizer_max_common_induced_subgraph`,
  `isQUBOMinSol_mcis_max_common_induced_subgraph`.
- **Benchmark and parameter sharpness**:
  `mcis_pathGraph4_cycleGraph4_card_eq_three`,
  `exists_isMcisMin_not_isInducedPartialIso_at_alpha_eq_gamma`,
  `exists_isMcisMin_not_isInducedPartialIso_at_beta_eq_gamma`.

## Source correspondence

- Section III-A:
  `exists_isQUBOMinSol_induced_zero_iff_nonempty_embedding`.
- Section IV-A & Appendix VI-A:
  `mcis_minimizer_isInducedPartialIso`.
- Section IV-A & Appendix VI-B:
  `mcis_minimizer_max_common_induced_subgraph`, `mcis_minimizer_card_ge_of_common_embedding`,
  `isMcisMin_isoInd_of_max_common_induced`,
  `mcis_ordered_hb_minimizer_max_common_induced_subgraph`, and
  `isQUBOMinSol_mcis_max_common_induced_subgraph`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: Induced Sub-graph and Main MCIS Correctness Theorems -/

section MainTheorems

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- **Induced Sub-graph QUBO Matrix Theorem**: the canonical QUBO instance
`(inducedQuboMatrix G₁ G₂, inducedQuboLinear, inducedQuboConst V₁)` on `(V₁ × V₂) ⊕ V₂` admits
a binary minimizer with zero objective value if and only if `G₁` embeds as an induced subgraph of
`G₂`. -/
theorem exists_isQUBOMinSol_induced_zero_iff_nonempty_embedding
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (∃ z, Optimization.Qubo.IsQUBOMinSol (inducedQuboMatrix G₁ G₂) inducedQuboLinear
        (inducedQuboConst V₁) z ∧
      Optimization.Qubo.quboObj (inducedQuboMatrix G₁ G₂) inducedQuboLinear
        (inducedQuboConst V₁) z = 0) ↔ Nonempty (G₁ ↪g G₂) := by
  constructor
  · rintro ⟨z, hmin, hz0⟩
    rw [← packInducedVars_unpack z] at hmin hz0
    obtain ⟨hx, hs, _⟩ := (isQUBOMinSol_packInducedVars_iff_induced G₁ G₂ _ _).mp hmin
    rw [quboObj_packInducedVars_eq_quboInduced] at hz0
    exact (exists_quboInduced_eq_zero_iff_nonempty_embedding G₁ G₂).mp ⟨_, _, hx, hs, hz0⟩
  · intro hne
    obtain ⟨x, s, hx, hs, h0⟩ :=
      (exists_quboInduced_eq_zero_iff_nonempty_embedding G₁ G₂).mpr hne
    refine ⟨packInducedVars x s, ?_, ?_⟩
    · refine (isQUBOMinSol_packInducedVars_iff_induced G₁ G₂ x s).mpr ⟨hx, hs, ?_⟩
      intro x' s' hx' _
      linarith [quboInduced_nonneg G₁ G₂ hx' s']
    · rw [quboObj_packInducedVars_eq_quboInduced, h0]

/-- **MCIS Soundness Theorem**: if `γ > 0`, `α, β > γ`, and `(x, p, s)` is a global binary
minimizer of `quboMcis G₁ G₂ α β γ`, then `haMcis x p s = 0`, `hbTerm G₁ G₂ x = 0`,
`IsInducedPartialIso G₁ G₂ x`, and `Nonempty (G₁.induce (domSet x) ≃g G₂.induce (ranSet x))`. -/
theorem mcis_minimizer_isInducedPartialIso
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {α β γ : ℝ}
    (hγ : 0 < γ) (hα : γ < α) (hβ : γ < β)
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hmin : IsMcisMin G₁ G₂ α β γ x p s) :
    haMcis x p s = 0 ∧ hbTerm G₁ G₂ x = 0 ∧
      IsInducedPartialIso G₁ G₂ x ∧
      Nonempty (G₁.induce (domSet x) ≃g G₂.induce (ranSet x)) := by
  obtain ⟨hx, hp, hs, hle⟩ := (isMcisMin_iff G₁ G₂ α β γ x p s).mp hmin
  have hzero := penalized_mcis_lipschitz_minimizer G₁ G₂ (fun _ ↦ (0 : ℝ))
    (α := α) (β := β) (γ := γ) (L := 0) le_rfl (fun _ _ _ _ _ ↦ by norm_num)
    hγ (by linarith) (by linarith) hx hp hs
    fun x' p' s' hx' hp' hs' ↦ by simpa using hle x' p' s' hx' hp' hs'
  have hiso := ((haMcis_eq_zero_and_hbTerm_eq_zero_iff G₁ G₂ hx hp hs).mp hzero).1
  exact ⟨hzero.1, hzero.2, hiso, hiso.nonempty_iso⟩

/-- **MCIS Optimality Theorem**: under `γ > 0` and `α, β > γ`, any global binary minimizer
`(x, p, s)` of `quboMcis G₁ G₂ α β γ` defines an induced common subgraph isomorphism
`G₁[A_x] ≃ G₂[B_x]` of maximum possible vertex cardinality among all common induced subgraphs
`G₁[A] ≃ G₂[B]`. -/
theorem mcis_minimizer_max_common_induced_subgraph
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {α β γ : ℝ}
    (hγ : 0 < γ) (hα : γ < α) (hβ : γ < β)
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hmin : IsMcisMin G₁ G₂ α β γ x p s) :
    IsInducedPartialIso G₁ G₂ x ∧
      Nonempty (G₁.induce (domSet x) ≃g G₂.induce (ranSet x)) ∧
      ∀ (A : Set V₁) (B : Set V₂), Nonempty (G₁.induce A ≃g G₂.induce B) →
        A.ncard ≤ (domFinset x).card := by
  obtain ⟨hx, hp, hs, hle_min⟩ := (isMcisMin_iff G₁ G₂ α β γ x p s).mp hmin
  obtain ⟨ha0, hb0, hiso, hne⟩ :=
    mcis_minimizer_isInducedPartialIso G₁ G₂ hγ hα hβ hmin
  refine ⟨hiso, hne, fun A B ⟨ψ⟩ ↦ ?_⟩
  have hchar := (haMcis_eq_zero_and_hbTerm_eq_zero_iff G₁ G₂ hx hp hs).mp ⟨ha0, hb0⟩
  have hQx : quboMcis G₁ G₂ α β γ x p s = -γ * ((domFinset x).card : ℝ) := by
    rw [quboMcis_def, ha0, hb0, hoTerm_eq_neg_card_domFinset hchar.2.1]
    ring
  obtain ⟨ha', hb', ho'⟩ := isoInd_penalties_eq G₁ G₂ A B ψ
  have hQ' : quboMcis G₁ G₂ α β γ (isoIndX A B ψ) (isoIndP A) (isoIndS B) =
      -γ * (A.ncard : ℝ) := by
    rw [quboMcis_def, ha', hb', ho']
    ring
  have hle := hle_min (isoIndX A B ψ) (isoIndP A) (isoIndS B)
    (isBinaryMatrix_isoIndX A B ψ) (isBinaryVec_isoIndP A) (isBinaryVec_isoIndS B)
  rw [hQx, hQ'] at hle
  have hcast : (A.ncard : ℝ) ≤ ((domFinset x).card : ℝ) := by nlinarith
  exact_mod_cast hcast

/-- Any graph `H` embedding as an induced subgraph of both `G₁` and `G₂` has order at most
`(domFinset x).card` for every MCIS minimizer `(x, p, s)`. -/
theorem mcis_minimizer_card_ge_of_common_embedding
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {α β γ : ℝ}
    (hγ : 0 < γ) (hα : γ < α) (hβ : γ < β)
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hmin : IsMcisMin G₁ G₂ α β γ x p s)
    {W : Type*} [Fintype W] (H : SimpleGraph W)
    (h₁ : Nonempty (H ↪g G₁)) (h₂ : Nonempty (H ↪g G₂)) :
    Fintype.card W ≤ (domFinset x).card := by
  obtain ⟨f₁⟩ := h₁
  obtain ⟨f₂⟩ := h₂
  have ψ₁ : G₁.induce (Set.range f₁) ≃g H :=
    (embeddingToInduceIso f₁).symm.trans (SimpleGraph.induceUnivIso H)
  have ψ₂ : H ≃g G₂.induce (Set.range f₂) :=
    (SimpleGraph.induceUnivIso H).symm.trans (embeddingToInduceIso f₂)
  have hle := (mcis_minimizer_max_common_induced_subgraph G₁ G₂ hγ hα hβ hmin).2.2
    (Set.range f₁) (Set.range f₂) ⟨ψ₁.trans ψ₂⟩
  rwa [Set.ncard_range_of_injective f₁.injective, Nat.card_eq_fintype_card] at hle

/-- Converse optimality: any common induced subgraph isomorphism `ψ : G₁.induce A ≃g G₂.induce B`
of maximum order yields a global binary minimizer `IsMcisMin G₁ G₂ α β γ` via
`(isoIndX A B ψ, isoIndP A, isoIndS B)`. -/
theorem isMcisMin_isoInd_of_max_common_induced
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {α β γ : ℝ}
    (hγ : 0 < γ) (hα : γ < α) (hβ : γ < β)
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B)
    (hmax : ∀ (A' : Set V₁) (B' : Set V₂), Nonempty (G₁.induce A' ≃g G₂.induce B') →
      A'.ncard ≤ A.ncard) :
    IsMcisMin G₁ G₂ α β γ (isoIndX A B ψ) (isoIndP A) (isoIndS B) := by
  refine (isMcisMin_iff G₁ G₂ α β γ _ _ _).mpr
    ⟨isBinaryMatrix_isoIndX A B ψ, isBinaryVec_isoIndP A, isBinaryVec_isoIndS B, ?_⟩
  intro x' p' s' hx' hp' hs'
  obtain ⟨x₀, p₀, s₀, hmin₀⟩ := exists_isMcisMin G₁ G₂ α β γ
  obtain ⟨hx₀, hp₀, hs₀, hle₀⟩ := (isMcisMin_iff G₁ G₂ α β γ x₀ p₀ s₀).mp hmin₀
  have hQ0_le : quboMcis G₁ G₂ α β γ x₀ p₀ s₀ ≤ quboMcis G₁ G₂ α β γ x' p' s' :=
    hle₀ x' p' s' hx' hp' hs'
  obtain ⟨ha0, hb0, _, hne0⟩ :=
    mcis_minimizer_isInducedPartialIso G₁ G₂ hγ hα hβ hmin₀
  have hchar0 := (haMcis_eq_zero_and_hbTerm_eq_zero_iff G₁ G₂ hx₀ hp₀ hs₀).mp ⟨ha0, hb0⟩
  have hQ0 : quboMcis G₁ G₂ α β γ x₀ p₀ s₀ = -γ * ((domFinset x₀).card : ℝ) := by
    rw [quboMcis_def, ha0, hb0, hoTerm_eq_neg_card_domFinset hchar0.2.1]
    ring
  obtain ⟨ha, hb, ho⟩ := isoInd_penalties_eq G₁ G₂ A B ψ
  have hQ : quboMcis G₁ G₂ α β γ (isoIndX A B ψ) (isoIndP A) (isoIndS B) =
      -γ * (A.ncard : ℝ) := by
    rw [quboMcis_def, ha, hb, ho]
    ring
  have hcard : (domFinset x₀).card ≤ A.ncard := by
    rw [← ncard_domSet_eq_card_domFinset]
    exact hmax (domSet x₀) (ranSet x₀) hne0
  have hcast : ((domFinset x₀).card : ℝ) ≤ (A.ncard : ℝ) := by exact_mod_cast hcard
  have hle_Q0 : quboMcis G₁ G₂ α β γ (isoIndX A B ψ) (isoIndP A) (isoIndS B) ≤
      quboMcis G₁ G₂ α β γ x₀ p₀ s₀ := by
    rw [hQ, hQ0]
    nlinarith
  exact le_trans hle_Q0 hQ0_le

/-- Ordered-`H_B` corollary: replacing `hbTerm` by the full ordered-pair sum
`hbOrderedTerm = 2 * hbTerm` preserves MCIS correctness whenever `γ > 0`, `α > γ`, and
`β > γ`. -/
theorem mcis_ordered_hb_minimizer_max_common_induced_subgraph
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {α β γ : ℝ}
    (hγ : 0 < γ) (hα : γ < α) (hβ : γ < β)
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (hp : UnitCommitment.IsBinaryVec p)
    (hs : UnitCommitment.IsBinaryVec s)
    (hmin : ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') →
      UnitCommitment.IsBinaryVec p' → UnitCommitment.IsBinaryVec s' →
      α * haMcis x p s + β * hbOrderedTerm G₁ G₂ x + γ * hoTerm p ≤
        α * haMcis x' p' s' + β * hbOrderedTerm G₁ G₂ x' + γ * hoTerm p') :
    IsInducedPartialIso G₁ G₂ x ∧
      Nonempty (G₁.induce (domSet x) ≃g G₂.induce (ranSet x)) ∧
      ∀ (A : Set V₁) (B : Set V₂), Nonempty (G₁.induce A ≃g G₂.induce B) →
        A.ncard ≤ (domFinset x).card := by
  have hmin2 : IsMcisMin G₁ G₂ α (2 * β) γ x p s := by
    refine (isMcisMin_iff G₁ G₂ α (2 * β) γ x p s).mpr ⟨hx, hp, hs, fun x' p' s' hx' hp' hs' ↦ ?_⟩
    have h := hmin x' p' s' hx' hp' hs'
    rw [← hbTerm_mul_two_eq_ordered_sum, ← hbTerm_mul_two_eq_ordered_sum] at h
    simpa [quboMcis_def, mul_left_comm, mul_assoc] using h
  exact mcis_minimizer_max_common_induced_subgraph G₁ G₂ hγ hα (by linarith) hmin2

/-- Canonical QUBO-matrix corollary for MCIS: any `Optimization.Qubo.IsQUBOMinSol` for
`(mcisQuboMatrix G₁ G₂ α β, mcisQuboLinear γ, mcisQuboConst)` unpacks via `unpackMcisX z` to a
maximum common induced subgraph isomorphism whenever `0 < γ`, `γ < α`, and `γ < β`. -/
theorem isQUBOMinSol_mcis_max_common_induced_subgraph
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {α β γ : ℝ}
    (hγ : 0 < γ) (hα : γ < α) (hβ : γ < β)
    {z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ}
    (hmin : Optimization.Qubo.IsQUBOMinSol (mcisQuboMatrix G₁ G₂ α β)
      (mcisQuboLinear γ) mcisQuboConst z) :
    IsInducedPartialIso G₁ G₂ (unpackMcisX z) ∧
      Nonempty (G₁.induce (domSet (unpackMcisX z)) ≃g G₂.induce (ranSet (unpackMcisX z))) ∧
      ∀ (A : Set V₁) (B : Set V₂), Nonempty (G₁.induce A ≃g G₂.induce B) →
        A.ncard ≤ (domFinset (unpackMcisX z)).card := by
  rw [← packMcisVars_unpack z] at hmin
  exact mcis_minimizer_max_common_induced_subgraph G₁ G₂ hγ hα hβ
    ((isQUBOMinSol_packMcisVars_iff_isMcisMin G₁ G₂ α β γ _ _ _).mp hmin)

end MainTheorems

/-! ### Section 2: Non-Degenerate Benchmark and Parameter Sharpness -/

section BenchmarkAndSharpness

private lemma eq_univ_of_ncard_eq_four {S : Set (Fin 4)} (hS : S.ncard = 4) :
    S = Set.univ := by
  have hfin : S.Finite := Set.toFinite S
  have hcard : hfin.toFinset.card = Fintype.card (Fin 4) := by
    rw [← Set.ncard_eq_toFinset_card S hfin, hS, Fintype.card_fin]
  have heq := Finset.eq_univ_of_card hfin.toFinset hcard
  ext u
  simpa using Finset.ext_iff.mp heq u

private lemma fin4_sub_one_ne_add_one (b : Fin 4) : b - 1 ≠ b + 1 := by
  fin_cases b <;> decide

private lemma cycleGraph4_adj_sub_one (b : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj b (b - 1) := by
  fin_cases b <;> decide

private lemma cycleGraph4_adj_add_one (b : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj b (b + 1) := by
  fin_cases b <;> decide

private lemma pathGraph4_adj_zero_eq_one (u : Fin 4)
    (h : (SimpleGraph.pathGraph 4).Adj 0 u) : u = 1 := by
  fin_cases u <;> simp_all [SimpleGraph.pathGraph_adj]

private lemma cycleGraph4_adj_iff_pathGraph4_adj {u v : Fin 4}
    (hu : u = 0 ∨ u = 1 ∨ u = 2) (hv : v = 0 ∨ v = 1 ∨ v = 2) :
    (SimpleGraph.cycleGraph 4).Adj u v ↔ (SimpleGraph.pathGraph 4).Adj u v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide

private lemma pathGraph4_not_iso_cycleGraph4_of_four
    (A B : Set (Fin 4))
    (ψ : (SimpleGraph.pathGraph 4).induce A ≃g (SimpleGraph.cycleGraph 4).induce B)
    (hA : A.ncard = 4) : False := by
  have hAs : A = Set.univ := eq_univ_of_ncard_eq_four hA
  have hB : B.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr ψ.toEquiv, Nat.card_coe_set_eq, hA]
  have hBs : B = Set.univ := eq_univ_of_ncard_eq_four hB
  have h0 : (0 : Fin 4) ∈ A := hAs ▸ Set.mem_univ 0
  let b : Fin 4 := (ψ ⟨0, h0⟩).1
  have hb1 : b - 1 ∈ B := hBs ▸ Set.mem_univ _
  have hb2 : b + 1 ∈ B := hBs ▸ Set.mem_univ _
  have hadj1 : ((SimpleGraph.cycleGraph 4).induce B).Adj (ψ ⟨0, h0⟩) ⟨b - 1, hb1⟩ :=
    cycleGraph4_adj_sub_one b
  have hadj2 : ((SimpleGraph.cycleGraph 4).induce B).Adj (ψ ⟨0, h0⟩) ⟨b + 1, hb2⟩ :=
    cycleGraph4_adj_add_one b
  have hne_b : (⟨b - 1, hb1⟩ : B) ≠ ⟨b + 1, hb2⟩ :=
    fun h ↦ fin4_sub_one_ne_add_one b (congrArg Subtype.val h)
  let u₁ := (ψ.symm ⟨b - 1, hb1⟩).1
  let u₂ := (ψ.symm ⟨b + 1, hb2⟩).1
  have hne_u : u₁ ≠ u₂ := fun h ↦ hne_b (ψ.symm.injective (Subtype.ext h))
  have hadj_u1 : (SimpleGraph.pathGraph 4).Adj 0 u₁ := by
    have h := (ψ.symm.map_rel_iff (a := ψ ⟨0, h0⟩) (b := ⟨b - 1, hb1⟩)).mpr hadj1
    simpa [SimpleGraph.induce_adj] using h
  have hadj_u2 : (SimpleGraph.pathGraph 4).Adj 0 u₂ := by
    have h := (ψ.symm.map_rel_iff (a := ψ ⟨0, h0⟩) (b := ⟨b + 1, hb2⟩)).mpr hadj2
    simpa [SimpleGraph.induce_adj] using h
  exact hne_u ((pathGraph4_adj_zero_eq_one u₁ hadj_u1).trans
    (pathGraph4_adj_zero_eq_one u₂ hadj_u2).symm)

/-- Non-degenerate MCIS benchmark on `SimpleGraph.pathGraph 4` (`P₄`) and
`SimpleGraph.cycleGraph 4` (`C₄`) with `α = 2, β = 2, γ = 1`: every MCIS QUBO minimizer has
exactly `3` selected vertices (`(domFinset x).card = 3`). -/
theorem mcis_pathGraph4_cycleGraph4_card_eq_three
    {x : Fin 4 → Fin 4 → ℝ} {p : Fin 4 → ℝ} {s : Fin 4 → ℝ}
    (hmin : IsMcisMin (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 4) 2 2 1 x p s) :
    (domFinset x).card = 3 := by
  obtain ⟨_, ⟨ψ⟩, hmax⟩ :=
    mcis_minimizer_max_common_induced_subgraph
      (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 4)
      one_pos one_lt_two one_lt_two hmin
  let A : Set (Fin 4) := {0, 1, 2}
  let ψ₃ : (SimpleGraph.pathGraph 4).induce A ≃g (SimpleGraph.cycleGraph 4).induce A :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        simp only [Equiv.coe_fn_mk, id_eq, SimpleGraph.induce_adj]
        exact cycleGraph4_adj_iff_pathGraph4_adj (by simpa [A] using hu)
          (by simpa [A] using hv) }
  have hAcard : A.ncard = 3 := by
    have hfin : A = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      ext u; simp [A]
    rw [hfin, Set.ncard_coe_finset]
    decide
  have hge3 : 3 ≤ (domFinset x).card := hAcard ▸ hmax A A ⟨ψ₃⟩
  have hle4 : (domFinset x).card ≤ 4 := by
    simpa using (Finset.card_le_univ (domFinset x))
  have hne4 : (domFinset x).card ≠ 4 := fun h4 ↦
    pathGraph4_not_iso_cycleGraph4_of_four (domSet x) (ranSet x) ψ
      (by rwa [ncard_domSet_eq_card_domFinset])
  omega

private lemma sharp_alpha_row_bound {p x : ℝ} (hp : p = 0 ∨ p = 1) (hx : x = 0 ∨ x = 1) :
    -x ≤ (p - x) ^ 2 - p := by
  rcases hp with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num

private lemma sharp_alpha_col_bound {s x₀ x₁ : ℝ}
    (hs : s = 0 ∨ s = 1) (hx₀ : x₀ = 0 ∨ x₀ = 1) (hx₁ : x₁ = 0 ∨ x₁ = 1) :
    -1 ≤ (s - (x₀ + x₁)) ^ 2 - (x₀ + x₁) := by
  rcases hs with rfl | rfl <;> rcases hx₀ with rfl | rfl <;> rcases hx₁ with rfl | rfl <;>
    norm_num

/-- Sharpness of `α > γ` in the MCIS soundness theorem: at `α = γ = 1`, `β = 2`, on
`V₁ = Fin 2`, `V₂ = Fin 1`, `G₁ = ⊥`, `G₂ = ⊥`, there exists an `IsMcisMin` minimizer violating
`IsInducedPartialIso`. -/
theorem exists_isMcisMin_not_isInducedPartialIso_at_alpha_eq_gamma :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ) (s : Fin 1 → ℝ),
      IsMcisMin (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1)) 1 2 1 x p s ∧
      ¬IsInducedPartialIso (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1)) x := by
  let x : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let s : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨x, p, s, (isMcisMin_iff _ _ _ _ _ _ _ _).mpr ?_, ?_⟩
  · refine ⟨(UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mpr fun _ _ ↦ Or.inr rfl,
      (UnitCommitment.isBinaryVec_iff p).mpr fun _ ↦ Or.inr rfl,
      (UnitCommitment.isBinaryVec_iff s).mpr fun _ ↦ Or.inr rfl, ?_⟩
    intro x' p' s' hx' hp' hs'
    have hhb : hbTerm (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1)) x = 0 := by
      have h2 : 2 * hbTerm (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1)) x = 0 := by
        rw [hbTerm_mul_two_eq_ordered_sum, hbOrderedTerm_def]
        simp
      linarith
    have hhb' : 0 ≤ hbTerm (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1)) x' :=
      hbTerm_nonneg _ _ hx'
    have hQx : quboMcis (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 1)) 1 2 1 x p s = -1 := by
      rw [quboMcis_def, hhb, haMcis_def, hoTerm_def]
      simp [x, p, s]
      norm_num
    have hr0 := sharp_alpha_row_bound ((UnitCommitment.isBinaryVec_iff p').mp hp' 0)
      ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 0 0)
    have hr1 := sharp_alpha_row_bound ((UnitCommitment.isBinaryVec_iff p').mp hp' 1)
      ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 1 0)
    have hc0 := sharp_alpha_col_bound ((UnitCommitment.isBinaryVec_iff s').mp hs' 0)
      ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 0 0)
      ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 1 0)
    simp only [Matrix.of_apply] at hr0 hr1 hc0
    rw [hQx, quboMcis_def, haMcis_def, hoTerm_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    linarith
  · intro h
    have h01 : (0 : Fin 2) = 1 := h.left_unique (u := 0) (v := 1) (i := 0) rfl rfl
    exact absurd h01 (by decide)

private lemma hbTerm_top2_bot2 (y : Fin 2 → Fin 2 → ℝ) :
    hbTerm (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) y =
      y 0 0 * y 1 1 + y 0 1 * y 1 0 := by
  have h2 : 2 * hbTerm (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) y =
      2 * (y 0 0 * y 1 1 + y 0 1 * y 1 0) := by
    rw [hbTerm_mul_two_eq_ordered_sum, hbOrderedTerm_def]
    simp [Fin.sum_univ_two]
    ring
  linarith

private lemma sharp_beta_row_bound {p a b : ℝ}
    (hp : p = 0 ∨ p = 1) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    -(a + b) + 2 * (a * b) ≤ 2 * (p - (a + b)) ^ 2 - p := by
  rcases hp with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num

private lemma sharp_beta_col_bound {s a c : ℝ}
    (hs : s = 0 ∨ s = 1) (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1) :
    2 * (a * c) ≤ 2 * (s - (a + c)) ^ 2 := by
  rcases hs with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num

private lemma binary_nat_val {a : ℝ} (ha : a = 0 ∨ a = 1) : ∃ n : ℕ, a = n := by
  rcases ha with rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩

private lemma nat_sub_one_mul_sub_two_nonneg (k : ℕ) :
    (0 : ℝ) ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    nlinarith

private lemma sharp_beta_quad_bound {a b c d : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    -1 ≤ -(a + b + c + d) + 2 * (a * b + c * d + a * c + b * d) + (a * d + b * c) := by
  obtain ⟨na, rfl⟩ := binary_nat_val ha
  obtain ⟨nb, rfl⟩ := binary_nat_val hb
  obtain ⟨nc, rfl⟩ := binary_nat_val hc
  obtain ⟨nd, rfl⟩ := binary_nat_val hd
  have hsq : ∀ {r : ℝ}, r = 0 ∨ r = 1 → r ^ 2 = r := fun hr ↦ by
    rcases hr with rfl | rfl <;> norm_num
  have ha0 : (0 : ℝ) ≤ na := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ nb := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ nc := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ nd := Nat.cast_nonneg _
  have hk := nat_sub_one_mul_sub_two_nonneg (na + nb + nc + nd)
  push_cast at hk
  have hS2 : ((na : ℝ) + nb + nc + nd) ^ 2 =
      na + nb + nc + nd +
        2 * (na * nb + nc * nd + na * nc + nb * nd + na * nd + nb * nc) := by
    nlinarith [hsq ha, hsq hb, hsq hc, hsq hd]
  linarith [mul_nonneg ha0 hb0, mul_nonneg hc0 hd0, mul_nonneg ha0 hc0, mul_nonneg hb0 hd0]

/-- Sharpness of `β > γ` in the MCIS soundness theorem: at `β = γ = 1`, `α = 2`, on
`G₁ = ⊤ : SimpleGraph (Fin 2)` and `G₂ = ⊥ : SimpleGraph (Fin 2)`, there exists an `IsMcisMin`
minimizer violating `IsInducedPartialIso`. -/
theorem exists_isMcisMin_not_isInducedPartialIso_at_beta_eq_gamma :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ) (s : Fin 2 → ℝ),
      IsMcisMin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) 2 1 1 x p s ∧
      ¬IsInducedPartialIso (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) x := by
  let x : Fin 2 → Fin 2 → ℝ := fun u i ↦ if u = i then 1 else 0
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let s : Fin 2 → ℝ := fun _ ↦ 1
  have hx : UnitCommitment.IsBinaryMatrix (Matrix.of x) :=
    (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mpr fun u i ↦ by
      dsimp [x]; split_ifs <;> simp
  have hhb_val : hbTerm (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) x = 1 := by
    rw [hbTerm_top2_bot2]; norm_num [x]
  refine ⟨x, p, s, (isMcisMin_iff _ _ _ _ _ _ _ _).mpr ?_, ?_⟩
  · refine ⟨hx, (UnitCommitment.isBinaryVec_iff p).mpr fun _ ↦ Or.inr rfl,
      (UnitCommitment.isBinaryVec_iff s).mpr fun _ ↦ Or.inr rfl, ?_⟩
    intro x' p' s' hx' hp' hs'
    have hQx : quboMcis (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) 2 1 1 x p s = -1 := by
      rw [quboMcis_def, hhb_val, haMcis_def, hoTerm_def]
      simp [x, p, s]
      norm_num
    have hx00 := (UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 0 0
    have hx01 := (UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 0 1
    have hx10 := (UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 1 0
    have hx11 := (UnitCommitment.isBinaryMatrix_iff (Matrix.of x')).mp hx' 1 1
    simp only [Matrix.of_apply] at hx00 hx01 hx10 hx11
    have hr0 := sharp_beta_row_bound ((UnitCommitment.isBinaryVec_iff p').mp hp' 0) hx00 hx01
    have hr1 := sharp_beta_row_bound ((UnitCommitment.isBinaryVec_iff p').mp hp' 1) hx10 hx11
    have hc0 := sharp_beta_col_bound ((UnitCommitment.isBinaryVec_iff s').mp hs' 0) hx00 hx10
    have hc1 := sharp_beta_col_bound ((UnitCommitment.isBinaryVec_iff s').mp hs' 1) hx01 hx11
    have hq := sharp_beta_quad_bound hx00 hx01 hx10 hx11
    rw [hQx, quboMcis_def, haMcis_def, hoTerm_def, hbTerm_top2_bot2]
    simp only [Fin.sum_univ_two]
    linarith
  · intro h
    have hadj := (h.adj_iff (u := 0) (v := 1) (i := 0) (j := 1)
      (by simp [x]) (by simp [x])).mp (by decide)
    exact (by decide : ¬(⊥ : SimpleGraph (Fin 2)).Adj 0 1) hadj

end BenchmarkAndSharpness

end Papers.arxiv_2409_04476
