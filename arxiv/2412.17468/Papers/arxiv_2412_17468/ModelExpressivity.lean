module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2412_17468.LGVRModels
public import Papers.arxiv_2412_17468.LineGraphConstruction
public import Papers.arxiv_2412_17468.MultisetIntegration
public import Papers.arxiv_2412_17468.SetTransformerEncoder
public import Papers.arxiv_2412_17468.TopologicalEdgeDiagram
public import Papers.arxiv_2412_17468.WLAndGNN

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_17468.LineGraphRealization
import Papers.arxiv_2412_17468.UnboundedWL

/-!
# Model Frameworks (`C-LGVR`, `C-LGVR+`), Training Loss, and Expressivity (`cor:model`)

This module formalizes Section 6.2, Remark `\ref{rmk:integration_expressivity}`, and Section 6.3
(Corollary `\ref{cor:model}`) from Shin, Jeon, Cho, Cho, and Gwon (*Line Graph Vietoris-Rips
Persistence Diagram for Topological Graph Representation Learning*, `arXiv:2412.17468v1`), wired
end-to-end through the concrete `lgvrEdgeFiltration` pipeline of Algorithm `\ref{algo:lgvr_algo}`
and the concrete `DeepSetTransformerEncoder` / `CanonicalDeepSetTransformerEncoder` architecture of
Appendix C, under standard Lean axioms.

## Main declarations

- `exists_injective_diagramSetEncoder`, `exists_injective_deepSetTransformerEncoder_unbounded`:
  injectivity of `DiagramSetEncoder` on countable bounded-size persistence diagrams (via
  `prop_union`) and unbounded-size injectivity of positive-width
  `CanonicalDeepSetTransformerEncoder m m m` (`1 ≤ m`) on arbitrary finite persistence diagrams
  over countable point universes (via `exists_unbounded_multiset_sum_injective` and
  `deepSetTransformerEncoder_of_diagramSetEncoder`).
- `cLGVRRepr`, `cLGVRPlusRepr`, `totalTrainingLoss`, `totalTrainingLoss_nonneg`,
  `totalTrainingLoss_le_of_bounds`: the `C-LGVR` representation on `DeepSetTransformerEncoder`,
  the integrated `C-LGVR+` representation (`eq:plus`), and the joint training objective
  `∑ (L_task + λ * L_LGVR)` evaluated on `lgvrLoss` together with nonnegativity and `δ ^ 2`
  excess-loss bounds.
- `rmk_integration_expressivity_triple`, `rmk_integration_expressivity_plus`: formalizations of
  Remark `\ref{rmk:integration_expressivity}` in both the three-multiset form (direct application
  of `cor_union` on `Fin 3`) and the `eq:plus` form combining `DiagramSetEncoder` with graph
  pooling via `(1 + ε)`.
- `cor_model_gin_lgvr_uniform`, `cor_model_gin_lgvr_no_isolated`, `cor_model_gin_lgvr_plus`,
  `cor_model_ppgn_lgvr_plus`, `cor_model`, `cor_model_nonvacuous_witness`: Corollary
  `\ref{cor:model}` over arbitrary finite graph orders without vertex-count caps, establishing
  (1) strict `1-WL` superiority of `GIN-LGVR` under uniform initial node features or no isolated
  nodes, (2) unrestricted strict `1-WL` superiority of `GIN-LGVR+`, and (3) `3-WL` (and `2-FWL`)
  expressivity of `PPGN-LGVR+`, together with a concrete non-vacuity witness on genuine finite
  graphs.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 6.2: `exists_injective_diagramSetEncoder`,
  `exists_injective_deepSetTransformerEncoder_unbounded`, `cLGVRRepr`, `cLGVRPlusRepr`,
  `totalTrainingLoss`, `totalTrainingLoss_nonneg`, `totalTrainingLoss_le_of_bounds`,
  `rmk_integration_expressivity_triple`, `rmk_integration_expressivity_plus`.
- Section 6.3:
  `cor_model_gin_lgvr_uniform`, `cor_model_gin_lgvr_no_isolated`, `cor_model_gin_lgvr_plus`,
  `cor_model_ppgn_lgvr_plus`, `cor_model`, `cor_model_nonvacuous_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_17468

/-! ### Section 1: Persistence-Diagram Set-Encoder Injectivity (Remark 6.2 & Appendix C) -/

section SetEncoders

private lemma map_pmap_subtype_ite {α β : Type*} [Zero β] (U : Set α) [DecidablePred (· ∈ U)]
    (g : U → β) (M : Multiset α) (hM : ∀ x ∈ M, x ∈ U) :
    (M.pmap Subtype.mk hM).map g = M.map (fun x ↦ if hx : x ∈ U then g ⟨x, hx⟩ else 0) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [hM a (Multiset.mem_cons_self a s), ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)]

private lemma multiset_eq_of_pmap_subtype_eq {α : Type*} {U : Set α} {M N : Multiset α}
    {hM : ∀ x ∈ M, x ∈ U} {hN : ∀ x ∈ N, x ∈ U}
    (h : M.pmap Subtype.mk hM = N.pmap Subtype.mk hN) : M = N := by
  simpa [Multiset.map_pmap, Multiset.pmap_eq_map] using congrArg (Multiset.map Subtype.val) h

/-- Universal injectivity of `DiagramSetEncoder` on countable bounded-size persistence diagrams,
deduced from `prop_union`. -/
theorem exists_injective_diagramSetEncoder {U₀ U₁ : Set (ℝ × WithTop ℝ)}
    (hU₀ : U₀.Countable) (hU₁ : U₁.Countable) {m : ℕ} (hm : 1 ≤ m) (B : ℕ) :
    ∃ enc : DiagramSetEncoder m m m,
      enc.mlp = (fun p ↦ p.1 + p.2) ∧
      Set.InjOn enc.eval
        {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) |
          (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁) ∧ D.1.card ≤ B ∧ D.2.card ≤ B} := by
  classical
  let χ : Fin 2 → Type := fun i ↦ match i with | ⟨0, _⟩ => U₀ | ⟨1, _⟩ => U₁
  have hχ : ∀ i : Fin 2, Countable (χ i) := fun i ↦ by
    fin_cases i; exacts [hU₀.to_subtype, hU₁.to_subtype]
  obtain ⟨f, hf⟩ := prop_union (I := Fin 2) hm hχ B
  let enc : DiagramSetEncoder m m m :=
    { S₀ := fun x ↦ if hx : x ∈ U₀ then f 0 ⟨x, hx⟩ else 0
      S₁ := fun x ↦ if hx : x ∈ U₁ then f 1 ⟨x, hx⟩ else 0
      mlp := fun p ↦ p.1 + p.2 }
  refine ⟨enc, rfl, fun D hD E hE hDE ↦ ?_⟩
  let toX : ∀ (Z : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ)),
      (∀ x ∈ Z.1, x ∈ U₀) → (∀ x ∈ Z.2, x ∈ U₁) → ∀ i : Fin 2, Multiset (χ i) :=
    fun Z hZ0 hZ1 i ↦ match i with
      | ⟨0, _⟩ => Z.1.pmap Subtype.mk hZ0 | ⟨1, _⟩ => Z.2.pmap Subtype.mk hZ1
  have hcard : ∀ Z (hZ0 : ∀ x ∈ Z.1, x ∈ U₀) (hZ1 : ∀ x ∈ Z.2, x ∈ U₁),
      Z.1.card ≤ B → Z.2.card ≤ B → ∀ i : Fin 2, (toX Z hZ0 hZ1 i).card ≤ B :=
    fun Z hZ0 hZ1 b0 b1 i ↦ by fin_cases i <;> simpa [toX]
  have hsum : ∀ Z (hZ0 : ∀ x ∈ Z.1, x ∈ U₀) (hZ1 : ∀ x ∈ Z.2, x ∈ U₁),
      (∑ i : Fin 2, ((toX Z hZ0 hZ1 i).map (f i)).sum) = enc.eval Z := fun Z hZ0 hZ1 ↦ by
    rw [Fin.sum_univ_two, DiagramSetEncoder.eval_def]
    change ((Z.1.pmap Subtype.mk hZ0).map (f 0)).sum + ((Z.2.pmap Subtype.mk hZ1).map (f 1)).sum =
      (Z.1.map enc.S₀).sum + (Z.2.map enc.S₁).sum
    rw [map_pmap_subtype_ite U₀ (f 0) Z.1 hZ0, map_pmap_subtype_ite U₁ (f 1) Z.2 hZ1]
  have hXeq := hf (hcard D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2)
    (hcard E hE.1 hE.2.1 hE.2.2.1 hE.2.2.2) (by dsimp only; rw [hsum, hsum]; exact hDE)
  exact Prod.ext (multiset_eq_of_pmap_subtype_eq (congrFun hXeq 0))
    (multiset_eq_of_pmap_subtype_eq (congrFun hXeq 1))

/-- Unbounded-size injectivity of positive-width `CanonicalDeepSetTransformerEncoder m m m`
(`1 ≤ m`) on persistence-diagram pairs over countable point universes `(U₀, U₁)`, proved without
any multiset cardinality cap via `exists_unbounded_multiset_sum_injective` and
`deepSetTransformerEncoder_of_diagramSetEncoder`. -/
theorem exists_injective_deepSetTransformerEncoder_unbounded
    {U₀ U₁ : Set (ℝ × WithTop ℝ)} (hU₀ : U₀.Countable) (hU₁ : U₁.Countable)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ enc : CanonicalDeepSetTransformerEncoder m m m,
      Set.InjOn enc.eval
        {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) |
          (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁)} := by
  classical
  let χ : Fin 2 → Type := fun i ↦ match i with | ⟨0, _⟩ => U₀ | ⟨1, _⟩ => U₁
  have hχ : ∀ i : Fin 2, Countable (χ i) := fun i ↦ by
    fin_cases i; exacts [hU₀.to_subtype, hU₁.to_subtype]
  obtain ⟨f, hf⟩ := exists_unbounded_multiset_sum_injective (I := Fin 2) hm hχ
  let baseEnc : DiagramSetEncoder m m m :=
    { S₀ := fun x ↦ if hx : x ∈ U₀ then f 0 ⟨x, hx⟩ else 0
      S₁ := fun x ↦ if hx : x ∈ U₁ then f 1 ⟨x, hx⟩ else 0
      mlp := fun p ↦ p.1 + p.2 }
  refine ⟨deepSetTransformerEncoder_of_diagramSetEncoder baseEnc, fun D hD E hE hDE ↦ ?_⟩
  rw [eval_deepSetTransformerEncoder_of_diagramSetEncoder,
    eval_deepSetTransformerEncoder_of_diagramSetEncoder] at hDE
  let toX : ∀ (Z : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ)),
      (∀ x ∈ Z.1, x ∈ U₀) → (∀ x ∈ Z.2, x ∈ U₁) → ∀ i : Fin 2, Multiset (χ i) :=
    fun Z hZ0 hZ1 i ↦ match i with
      | ⟨0, _⟩ => Z.1.pmap Subtype.mk hZ0 | ⟨1, _⟩ => Z.2.pmap Subtype.mk hZ1
  have hsum : ∀ Z (hZ0 : ∀ x ∈ Z.1, x ∈ U₀) (hZ1 : ∀ x ∈ Z.2, x ∈ U₁),
      (∑ i : Fin 2, ((toX Z hZ0 hZ1 i).map (f i)).sum) = baseEnc.eval Z := fun Z hZ0 hZ1 ↦ by
    rw [Fin.sum_univ_two, DiagramSetEncoder.eval_def]
    change ((Z.1.pmap Subtype.mk hZ0).map (f 0)).sum + ((Z.2.pmap Subtype.mk hZ1).map (f 1)).sum =
      (Z.1.map baseEnc.S₀).sum + (Z.2.map baseEnc.S₁).sum
    rw [map_pmap_subtype_ite U₀ (f 0) Z.1 hZ0, map_pmap_subtype_ite U₁ (f 1) Z.2 hZ1]
  have hXeq : toX D hD.1 hD.2 = toX E hE.1 hE.2 := hf (by dsimp only; rw [hsum, hsum]; exact hDE)
  exact Prod.ext (multiset_eq_of_pmap_subtype_eq (congrFun hXeq 0))
    (multiset_eq_of_pmap_subtype_eq (congrFun hXeq 1))

end SetEncoders

/-! ### Section 2: `C-LGVR`, `C-LGVR+`, Training Objective, and Integration Remark -/

section ModelFrameworks

/-- `C-LGVR` graph representation: applies the concrete combined Deep Set + Set Transformer encoder
`enc` to the LGVR persistence diagram `lgvrDiagram c_tilde`. -/
noncomputable def cLGVRRepr {V : Type*} [Fintype V] [DecidableEq V]
    {m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁ h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m : ℕ}
    (enc : DeepSetTransformerEncoder m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁
      h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m)
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) : Fin m → ℝ :=
  enc.eval (lgvrDiagram c_tilde)

lemma cLGVRRepr_def {V : Type*} [Fintype V] [DecidableEq V]
    {m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁ h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m : ℕ}
    (enc : DeepSetTransformerEncoder m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁
      h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m)
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    cLGVRRepr enc c_tilde = enc.eval (lgvrDiagram c_tilde) := by rfl

/-- `C-LGVR+` graph representation: integrates `cLGVRRepr enc c_tilde` with the base GNN graph
pooling vector `pool` via `(C-LGVR representation) + (1 + ε) • pool`. -/
noncomputable def cLGVRPlusRepr {V : Type*} [Fintype V] [DecidableEq V]
    {m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁ h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m : ℕ}
    (enc : DeepSetTransformerEncoder m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁
      h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m)
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (ε : ℝ) (pool : Fin m → ℝ) : Fin m → ℝ :=
  cLGVRRepr enc c_tilde + (1 + ε) • pool

lemma cLGVRPlusRepr_def {V : Type*} [Fintype V] [DecidableEq V]
    {m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁ h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m : ℕ}
    (enc : DeepSetTransformerEncoder m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁
      h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m)
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (ε : ℝ) (pool : Fin m → ℝ) :
    cLGVRPlusRepr enc c_tilde ε pool = cLGVRRepr enc c_tilde + (1 + ε) • pool := by rfl

/-- End-to-end training objective
`∑_{i ∈ Gs} (L_task(y_i, pred_i) + λ * L_LGVR(G_i, c_tilde_i))` for `C-LGVR` and `C-LGVR+`,
wired directly through the Algorithm 1 edge-classification loss `lgvrLoss`. -/
noncomputable def totalTrainingLoss {ι Y : Type*} {d_out : ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Gs : Finset ι) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (y : ι → Y) (taskLoss : Y → (Fin d_out → ℝ) → ℝ) (pred : ι → (Fin d_out → ℝ))
    (c_tilde : ∀ i, (⊤ : SimpleGraph (V i)).edgeSet → ℝ) (lam : ℝ) : ℝ :=
  ∑ i ∈ Gs, (taskLoss (y i) (pred i) + lam * lgvrLoss (G i) (c_tilde i))

lemma totalTrainingLoss_def {ι Y : Type*} {d_out : ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Gs : Finset ι) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (y : ι → Y) (taskLoss : Y → (Fin d_out → ℝ) → ℝ) (pred : ι → (Fin d_out → ℝ))
    (c_tilde : ∀ i, (⊤ : SimpleGraph (V i)).edgeSet → ℝ) (lam : ℝ) :
    totalTrainingLoss Gs G y taskLoss pred c_tilde lam =
      ∑ i ∈ Gs, (taskLoss (y i) (pred i) + lam * lgvrLoss (G i) (c_tilde i)) := by rfl

/-- Whenever `0 ≤ lam` and each per-graph task loss `taskLoss (y i) (pred i)` is nonnegative on
`Gs`, `totalTrainingLoss` is nonnegative. -/
theorem totalTrainingLoss_nonneg {ι Y : Type*} {d_out : ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Gs : Finset ι) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (y : ι → Y) (taskLoss : Y → (Fin d_out → ℝ) → ℝ) (pred : ι → (Fin d_out → ℝ))
    (c_tilde : ∀ i, (⊤ : SimpleGraph (V i)).edgeSet → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (htask : ∀ i ∈ Gs, 0 ≤ taskLoss (y i) (pred i)) :
    0 ≤ totalTrainingLoss Gs G y taskLoss pred c_tilde lam := by
  rw [totalTrainingLoss_def]
  exact Finset.sum_nonneg fun i hi ↦
    add_nonneg (htask i hi) (mul_nonneg hlam (lgvrLoss_nonneg (G i) (c_tilde i)))

/-- Whenever `0 ≤ lam` and each edge filtration `c_tilde i` deviates by at most `δ` from `0` on
actual edges of `G i` and from `1` on virtual edges outside `G i`, `totalTrainingLoss` exceeds the
summed task loss by at most `lam * Gs.card * δ ^ 2`. -/
theorem totalTrainingLoss_le_of_bounds {ι Y : Type*} {d_out : ℕ} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Gs : Finset ι) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (y : ι → Y) (taskLoss : Y → (Fin d_out → ℝ) → ℝ) (pred : ι → (Fin d_out → ℝ))
    (c_tilde : ∀ i, (⊤ : SimpleGraph (V i)).edgeSet → ℝ) {lam δ : ℝ} (hlam : 0 ≤ lam)
    (hact : ∀ i ∈ Gs, ∀ e ∈ Set.range (completeLineEmbedding (G i)), |c_tilde i e| ≤ δ)
    (hvirt : ∀ i ∈ Gs, ∀ e ∉ Set.range (completeLineEmbedding (G i)), |c_tilde i e - 1| ≤ δ) :
    totalTrainingLoss Gs G y taskLoss pred c_tilde lam ≤
      (∑ i ∈ Gs, taskLoss (y i) (pred i)) + lam * (Gs.card : ℝ) * δ ^ 2 := by
  rw [totalTrainingLoss_def, Finset.sum_add_distrib]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (lgvrLoss_le_of_bounds (G i) (c_tilde i) (hact i hi) (hvirt i hi)) hlam).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma countable_diagrams {U₀ U₁ : Set (ℝ × WithTop ℝ)}
    (hU₀ : U₀.Countable) (hU₁ : U₁.Countable) :
    Countable {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
      (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁)} := by
  have : Countable U₀ := hU₀.to_subtype; have : Countable U₁ := hU₁.to_subtype
  have : Countable (Multiset U₀) := Quotient.countable
  have : Countable (Multiset U₁) := Quotient.countable
  let liftD : {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
      (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁)} → Multiset U₀ × Multiset U₁ :=
    fun D ↦ (D.1.1.pmap Subtype.mk D.2.1, D.1.2.pmap Subtype.mk D.2.2)
  refine Function.Injective.countable (f := liftD) fun D₁ D₂ h ↦ Subtype.ext (Prod.ext ?_ ?_)
  · exact multiset_eq_of_pmap_subtype_eq (congrArg Prod.fst h)
  · exact multiset_eq_of_pmap_subtype_eq (congrArg Prod.snd h)

private lemma countable_boundedDiagrams {U₀ U₁ : Set (ℝ × WithTop ℝ)}
    (hU₀ : U₀.Countable) (hU₁ : U₁.Countable) (B : ℕ) :
    Countable {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
      (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁) ∧ D.1.card ≤ B ∧ D.2.card ≤ B} := by
  let Unb := {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
    (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁)}
  have : Countable Unb := countable_diagrams hU₀ hU₁
  exact Function.Injective.countable
    (f := fun D : {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
        (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁) ∧ D.1.card ≤ B ∧ D.2.card ≤ B} ↦
      (⟨D.1, D.2.1, D.2.2.1⟩ : Unb))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma uncountable_good_epsilon_pair {α β : Type*} [Countable α] [Countable β] {m : ℕ}
    (g₀ : α → (Fin m → ℝ)) (g₁ : β → (Fin m → ℝ))
    (hg₀ : Function.Injective g₀) (hg₁ : Function.Injective g₁) :
    ¬ Set.Countable {ε : ℝ | Function.Injective (fun p : α × β ↦ g₀ p.1 + (1 + ε) • g₁ p.2)} := by
  let badPair : (α × β) × (α × β) → Set ℝ := fun q ↦
    {ε : ℝ | g₀ q.1.1 + (1 + ε) • g₁ q.1.2 = g₀ q.2.1 + (1 + ε) • g₁ q.2.2 ∧ q.1 ≠ q.2}
  have hbadPair : ∀ q : (α × β) × (α × β), (badPair q).Countable := fun q ↦ by
    by_cases h2 : q.1.2 = q.2.2
    · have hemp : badPair q = ∅ := by
        ext ε; simp only [badPair, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
          not_not]; intro heq; rw [h2] at heq; exact Prod.ext (hg₀ (add_right_cancel heq)) h2
      rw [hemp]; exact Set.countable_empty
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h ↦ h2 (hg₁ h) : g₁ q.1.2 ≠ g₁ q.2.2)
      let d : ℝ := g₁ q.1.2 k - g₁ q.2.2 k
      have hd : d ≠ 0 := sub_ne_zero.mpr hk
      refine (Set.countable_singleton ((g₀ q.2.1 k - g₀ q.1.1 k) / d - 1)).mono ?_
      intro ε hε
      have hk_eq := congrFun hε.1 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk_eq
      have hdiv : 1 + ε = (g₀ q.2.1 k - g₀ q.1.1 k) / d :=
        (eq_div_iff hd).mpr (by dsimp only [d]; linarith)
      simp only [Set.mem_singleton_iff]; linarith
  let bad : Set ℝ := ⋃ q : (α × β) × (α × β), badPair q
  have hsub : badᶜ ⊆ {ε : ℝ | Function.Injective (fun p : α × β ↦ g₀ p.1 + (1 + ε) • g₁ p.2)} := by
    intro ε hε p₁ p₂ hp
    exact by_contra fun hne ↦ hε (Set.mem_iUnion.mpr ⟨(p₁, p₂), hp, hne⟩)
  exact fun hgood ↦ Cardinal.not_countable_real <| by
    rw [← Set.union_compl_self bad]
    exact (Set.countable_iUnion hbadPair).union (hgood.mono hsub)

/-- Three-multiset integration form of the `C-LGVR+` expressivity remark: directly applies
`cor_union` to `(ph^0(G), ph^1(G), {{C(u) | u ∈ V(G)}})` with injective component set encoders,
showing uncountably many weight pairs make the weighted sum injective on bounded triples. -/
theorem rmk_integration_expressivity_triple.{u} {U₀ U₁ α : Type u}
    [Countable U₀] [Countable U₁] [Countable α] {m : ℕ} (B : ℕ)
    (S₀ : U₀ → (Fin m → ℝ)) (S₁ : U₁ → (Fin m → ℝ)) (fC : α → (Fin m → ℝ))
    (hS₀ : Set.InjOn (fun X : Multiset U₀ ↦ (X.map S₀).sum) {X | X.card ≤ B})
    (hS₁ : Set.InjOn (fun X : Multiset U₁ ↦ (X.map S₁).sum) {X | X.card ≤ B})
    (hfC : Set.InjOn (fun X : Multiset α ↦ (X.map fC).sum) {X | X.card ≤ B}) :
    let χ : Fin 3 → Type u := fun i ↦ match i with | ⟨0, _⟩ => U₀ | ⟨1, _⟩ => U₁ | ⟨2, _⟩ => α
    let f : ∀ i : Fin 3, χ i → (Fin m → ℝ) := fun i ↦ match i with
      | ⟨0, _⟩ => S₀ | ⟨1, _⟩ => S₁ | ⟨2, _⟩ => fC
    ¬ Set.Countable {ε : {i : Fin 3 // i ≠ 0} → ℝ |
      Set.InjOn (fun X : ∀ i : Fin 3, Multiset (χ i) ↦
        ((X 0).map (f 0)).sum +
          ∑ i : {i : Fin 3 // i ≠ 0}, (1 + ε i) • ((X i.1).map (f i.1)).sum)
        {X | ∀ i, (X i).card ≤ B}} := by
  intro χ f
  have hχ : ∀ i : Fin 3, Countable (χ i) := fun i ↦ by fin_cases i <;> infer_instance
  have hf : ∀ i : Fin 3,
      Set.InjOn (fun X : Multiset (χ i) ↦ (X.map (f i)).sum) {X | X.card ≤ B} := fun i ↦ by
    fin_cases i
    · exact hS₀
    · exact hS₁
    · exact hfC
  exact cor_union (I := Fin 3) (by decide : 2 ≤ Fintype.card (Fin 3)) 0 hχ B hf

/-- Equation-plus form of the `C-LGVR+` expressivity remark: given a `DiagramSetEncoder` injective
on bounded `(ph^0, ph^1)` diagrams in countable spaces `(U₀, U₁)` and a pooling map `fC` on a
countable color space `α` whose multiset sum is injective up to size `B`, uncountably many scalars
`ε : ℝ` make `(D, M) ↦ enc.eval D + (1 + ε) • (M.map fC).sum` injective on bounded triples
`(D.1, D.2, M)`. -/
theorem rmk_integration_expressivity_plus {U₀ U₁ : Set (ℝ × WithTop ℝ)} {α : Type*}
    (hU₀ : U₀.Countable) (hU₁ : U₁.Countable) [Countable α] {d₀ d₁ m : ℕ} (B : ℕ)
    (enc : DiagramSetEncoder d₀ d₁ m)
    (henc : Set.InjOn enc.eval
      {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) |
        (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁) ∧ D.1.card ≤ B ∧ D.2.card ≤ B})
    (fC : α → (Fin m → ℝ))
    (hfC : Set.InjOn (fun M : Multiset α ↦ (M.map fC).sum) {M | M.card ≤ B}) :
    ¬ Set.Countable {ε : ℝ |
      Set.InjOn (fun p : (Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ)) × Multiset α ↦
          enc.eval p.1 + (1 + ε) • (p.2.map fC).sum)
        {p | (∀ x ∈ p.1.1, x ∈ U₀) ∧ (∀ x ∈ p.1.2, x ∈ U₁) ∧
          p.1.1.card ≤ B ∧ p.1.2.card ≤ B ∧ p.2.card ≤ B}} := by
  let DomD := {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
    (∀ x ∈ D.1, x ∈ U₀) ∧ (∀ x ∈ D.2, x ∈ U₁) ∧ D.1.card ≤ B ∧ D.2.card ≤ B}
  let DomM := {M : Multiset α // M.card ≤ B}
  have _ : Countable DomD := countable_boundedDiagrams hU₀ hU₁ B
  have _ : Countable DomM := by have : Countable (Multiset α) := Quotient.countable; infer_instance
  have hunc := uncountable_good_epsilon_pair (fun D : DomD ↦ enc.eval D.1)
    (fun M : DomM ↦ (M.1.map fC).sum) (fun D₁ D₂ h ↦ Subtype.ext (henc D₁.2 D₂.2 h))
    (fun M₁ M₂ h ↦ Subtype.ext (hfC M₁.2 M₂.2 h))
  refine fun hcnt ↦ hunc (hcnt.mono ?_)
  intro ε hε p₁ hp₁ p₂ hp₂ hp
  have heq := hε
    (a₁ := (⟨p₁.1, hp₁.1, hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.1⟩, ⟨p₁.2, hp₁.2.2.2.2⟩))
    (a₂ := (⟨p₂.1, hp₂.1, hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2.1⟩, ⟨p₂.2, hp₂.2.2.2.2⟩)) hp
  exact Prod.ext (congrArg (fun q : DomD × DomM ↦ q.1.1) heq)
    (congrArg (fun q : DomD × DomM ↦ q.2.1) heq)

end ModelFrameworks

/-! ### Section 3: Expressivity of `GIN-LGVR`, `GIN-LGVR+`, and `PPGN-LGVR+` (`cor:model`) -/

section CorollaryModel

private lemma oneWLColor_congr_ulift.{w, r} {V : Type w} {α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph (ULift.{r} V)) [DecidableRel G'.Adj]
    (hG' : ∀ a b : ULift.{r} V, G'.Adj a b ↔ G.Adj a.down b.down)
    (x₀ : V → α) (k : ℕ) (v : V) :
    oneWLColor G' (x₀ ∘ ULift.down) k (ULift.up v) = oneWLColor G x₀ k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [oneWLColor_succ, oneWLColor_succ, ih v]
    congr 1
    let e : V ≃ ULift.{r} V := Equiv.ulift.symm
    have hfin : G'.neighborFinset (ULift.up v) = (G.neighborFinset v).map e.toEmbedding := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding, e,
        Equiv.ulift_symm_apply]
      exact ⟨fun hu ↦ ⟨u.down, (hG' _ _).mp hu, rfl⟩,
        fun ⟨w, hw, hwu⟩ ↦ hwu ▸ (hG' _ _).mpr hw⟩
    rw [hfin, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun w _ ↦ ih w

private lemma ginNet_evalAt_congr_ulift.{w, r} {N : ℕ} {V : Type w} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph (ULift.{r} V)) [DecidableRel G'.Adj]
    (hG' : ∀ a b : ULift.{r} V, G'.Adj a b ↔ G.Adj a.down b.down)
    (net : GINNet N) (x₀ : V → Fin N → ℝ) (k : ℕ) (hk : k ≤ net.depth) (v : V) :
    net.evalAt G' (x₀ ∘ ULift.down) k hk (ULift.up v) = net.evalAt G x₀ k hk v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [GINNet.evalAt_succ, GINNet.evalAt_succ, ih (Nat.le_of_lt hk) v]
    congr 2
    let e : V ≃ ULift.{r} V := Equiv.ulift.symm
    symm
    refine Finset.sum_equiv e (fun u ↦ ?_) (fun u _ ↦ (ih (Nat.le_of_lt hk) u).symm)
    simp only [SimpleGraph.mem_neighborFinset, e, Equiv.ulift_symm_apply]
    exact (hG' (ULift.up v) (ULift.up u)).symm

private lemma ginNet_eval_const_fin6.{u} {N : ℕ} {χ : Set (Fin N → ℝ)} (gin : GINNet N)
    (T : ℕ) (φ : OneWLColorType χ T → (Fin gin.outDim → ℝ))
    (heval₁ : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ),
      ∀ w, gin.eval G x₀ w = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T w))
    (F : SimpleGraph (Fin 6)) [DecidableRel F.Adj] (x₀ : Fin N → ℝ) (hx₀ : x₀ ∈ χ) (u : Fin 6) :
    gin.eval F (fun _ ↦ x₀) u = φ (oneWLColor F (fun _ ↦ (⟨x₀, hx₀⟩ : χ)) T u) := by
  let F' : SimpleGraph (ULift.{u} (Fin 6)) := SimpleGraph.comap ULift.down F
  have h1 := ginNet_evalAt_congr_ulift.{0, u} F F' (fun _ _ ↦ Iff.rfl)
    gin (fun _ ↦ x₀) gin.depth le_rfl u
  have h2 := heval₁ F' (fun _ ↦ x₀) (fun _ ↦ hx₀) (ULift.up u)
  have h3 := oneWLColor_congr_ulift.{0, u} F F' (fun _ _ ↦ Iff.rfl)
    (fun _ ↦ (⟨x₀, hx₀⟩ : χ)) T u
  exact h1.symm.trans (h2.trans (congrArg φ h3))

private def lgvrPointSetZero {N : ℕ} {χ : Set (Fin N → ℝ)} (ef : Sym2 χ → ℝ) :
    Set (ℝ × WithTop ℝ) :=
  {(0, ⊤)} ∪ Set.range (fun p : Sym2 χ ↦ (0, (ef p : WithTop ℝ)))

private def lgvrPointSetOne {N : ℕ} {χ : Set (Fin N → ℝ)} (ef : Sym2 χ → ℝ) :
    Set (ℝ × WithTop ℝ) :=
  Set.range (fun p : Sym2 χ ↦ (ef p, (⊤ : WithTop ℝ)))

private lemma lgvrPointSetZero_countable {N : ℕ} {χ : Set (Fin N → ℝ)} [Countable χ]
    (ef : Sym2 χ → ℝ) : (lgvrPointSetZero ef).Countable := by
  have : Countable (Sym2 χ) := Quotient.countable
  exact (Set.countable_singleton _).union (Set.countable_range _)

private lemma lgvrPointSetOne_countable {N : ℕ} {χ : Set (Fin N → ℝ)} [Countable χ]
    (ef : Sym2 χ → ℝ) : (lgvrPointSetOne ef).Countable := by
  have : Countable (Sym2 χ) := Quotient.countable
  exact Set.countable_range _

private lemma lgvrDiagram_mem_dom_unbounded {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    {χ : Set (Fin N → ℝ)} (ef : Sym2 χ → ℝ)
    (G : SimpleGraph V) (C : V → Fin N → ℝ) (hC : ∀ u, C u ∈ χ)
    (cG : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact_eq : ∀ e : G.edgeSet, cG (completeLineEmbedding G e) = ef (coloredEdgeSub G C hC e))
    (hact : ∀ e : G.edgeSet, 0 < cG (completeLineEmbedding G e) ∧
      cG (completeLineEmbedding G e) ≤ 1 / 2)
    (hvirt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e) :
    (∀ x ∈ (lgvrDiagram cG).1, x ∈ lgvrPointSetZero ef) ∧
    (∀ x ∈ (lgvrDiagram cG).2, x ∈ lgvrPointSetOne ef) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [lgvrDiagram_def] at hx
    rcases mem_lgvrPH_zero_eq_top_or_edge G cG hact hvirt hx with rfl | ⟨e, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨coloredEdgeSub G C hC e, by rw [hact_eq e]⟩
  · rw [lgvrDiagram_def] at hx
    obtain ⟨e, rfl⟩ := mem_lgvrPH_one_eq_edge G cG hact hvirt hx
    exact ⟨coloredEdgeSub G C hC e, by rw [hact_eq e]⟩

private def lgvrFiltrationSpec.{w} {d : ℕ} {χ_out : Set (Fin d → ℝ)}
    (m : (Fin d → ℝ) → (Fin d → ℝ)) (η ε₁ : ℝ)
    (mlp₁ : (Fin (2 * d) → ℝ) → (Fin 1 → ℝ)) (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (ef : Sym2 χ_out → ℝ) : Prop :=
  ∀ {V : Type w} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : V → Fin d → ℝ) (hC : ∀ u, C u ∈ χ_out),
    let cG := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
    (∀ e : G.edgeSet, cG (completeLineEmbedding G e) = ef (coloredEdgeSub G C hC e)) ∧
    (∀ e : G.edgeSet, 0 < cG (completeLineEmbedding G e) ∧
      cG (completeLineEmbedding G e) ≤ 1 / 2) ∧
    (∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e) ∧
    lgvrLoss G cG ≤ (1 / 4 : ℝ) ^ 2

private lemma lgvrDiagram_mem_of_spec.{w} {V : Type w} [Fintype V] [DecidableEq V] {d : ℕ}
    {χ_out : Set (Fin d → ℝ)} {m : (Fin d → ℝ) → (Fin d → ℝ)} {η ε₁ : ℝ}
    {mlp₁ : (Fin (2 * d) → ℝ) → (Fin 1 → ℝ)} {ε₂ : ℝ} {mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (ef : Sym2 χ_out → ℝ) (htr : lgvrFiltrationSpec.{w} m η ε₁ mlp₁ ε₂ mlp₂ ef)
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : V → Fin d → ℝ) (hC : ∀ u, C u ∈ χ_out) :
    let cG := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
    (∀ x ∈ (lgvrDiagram cG).1, x ∈ lgvrPointSetZero ef) ∧
    (∀ x ∈ (lgvrDiagram cG).2, x ∈ lgvrPointSetOne ef) :=
  lgvrDiagram_mem_dom_unbounded ef G C hC _ (htr G C hC).1 (htr G C hC).2.1 (htr G C hC).2.2.1

private lemma exists_lgvr_params_and_encoder_unbounded.{u, v} {d m_out : ℕ}
    (hm : 1 ≤ m_out) (χ_out : Set (Fin d → ℝ)) [Countable χ_out] :
    ∃ (m : (Fin d → ℝ) → (Fin d → ℝ)) (η ε₁ : ℝ) (mlp₁ : (Fin (2 * d) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (ef : Sym2 χ_out → ℝ)
      (enc : CanonicalDeepSetTransformerEncoder m_out m_out m_out),
      0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      Set.InjOn enc.eval
        {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) |
          (∀ x ∈ D.1, x ∈ lgvrPointSetZero ef) ∧ (∀ x ∈ D.2, x ∈ lgvrPointSetOne ef)} ∧
      lgvrFiltrationSpec.{u} m η ε₁ mlp₁ ε₂ mlp₂ ef ∧
      lgvrFiltrationSpec.{v} m η ε₁ mlp₁ ε₂ mlp₂ ef ∧
      lgvrFiltrationSpec.{0} m η ε₁ mlp₁ ε₂ mlp₂ ef ∧
      (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (CG : V → Fin d → ℝ) (CH : W → Fin d → ℝ),
        (∀ u, CG u ∈ χ_out) → (∀ w, CH w ∈ χ_out) →
        let cG := lgvrEdgeFiltration G CG m η ε₁ mlp₁ ε₂ mlp₂
        let cH := lgvrEdgeFiltration H CH m η ε₁ mlp₁ ε₂ mlp₂
        ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet),
          cG (completeLineEmbedding G e₁) = cH (completeLineEmbedding H e₂) →
          coloredEdge G CG e₁ = coloredEdge H CH e₂) := by
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
  obtain ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, hη_pos, hmlp₂_icc, hef_inj, hef_bounds, hspec⟩ :=
    exists_algo1_params_countable.{max u v} χ_out hδ
  have htrG := algo1_params_transfer.{u, v} hδ hef_inj hef_bounds hspec
  have htrH := algo1_params_transfer.{v, u} hδ hef_inj hef_bounds hspec
  have htr0 := algo1_params_transfer.{0, max u v} hδ hef_inj hef_bounds hspec
  obtain ⟨enc, henc_inj⟩ := exists_injective_deepSetTransformerEncoder_unbounded
    (lgvrPointSetZero_countable ef) (lgvrPointSetOne_countable ef) hm
  exact ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, enc, hη_pos, hmlp₂_icc, henc_inj,
    htrG.1, htrH.1, htr0.1, htrG.2⟩

private lemma strict_witness_lgvr_dom_unbounded {N d : ℕ} {χ_out : Set (Fin d → ℝ)}
    {m : (Fin d → ℝ) → (Fin d → ℝ)} {η ε₁ : ℝ} {mlp₁ : (Fin (2 * d) → ℝ) → (Fin 1 → ℝ)}
    {ε₂ : ℝ} {mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ)} (ef : Sym2 χ_out → ℝ)
    (htr0 : lgvrFiltrationSpec.{0} m η ε₁ mlp₁ ε₂ mlp₂ ef) (x₀ : Fin N → ℝ) (T : ℕ)
    (CG₆ CH₆ : Fin 6 → Fin d → ℝ) (hCG₆ : ∀ u, CG₆ u ∈ χ_out) (hCH₆ : ∀ w, CH₆ w ∈ χ_out) :
    let cG := lgvrEdgeFiltration cycleSixGraph CG₆ m η ε₁ mlp₁ ε₂ mlp₂
    let cH := lgvrEdgeFiltration twoTrianglesGraph CH₆ m η ε₁ mlp₁ ε₂ mlp₂
    (¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
      oneWLHist cycleSixGraph (fun _ ↦ x₀) T = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) T ∧
      lgvrDiagram cG ≠ lgvrDiagram cH) ∧
    ((∀ x ∈ (lgvrDiagram cG).1, x ∈ lgvrPointSetZero ef) ∧
      (∀ x ∈ (lgvrDiagram cG).2, x ∈ lgvrPointSetOne ef)) ∧
    ((∀ x ∈ (lgvrDiagram cH).1, x ∈ lgvrPointSetZero ef) ∧
      (∀ x ∈ (lgvrDiagram cH).2, x ∈ lgvrPointSetOne ef)) :=
  ⟨strict_witness_via_lgvr x₀ T _ _ (htr0 cycleSixGraph CG₆ hCG₆).2.1
      (htr0 cycleSixGraph CG₆ hCG₆).2.2.1 (htr0 twoTrianglesGraph CH₆ hCH₆).2.1
      (htr0 twoTrianglesGraph CH₆ hCH₆).2.2.1,
    lgvrDiagram_mem_of_spec ef htr0 cycleSixGraph CG₆ hCG₆,
    lgvrDiagram_mem_of_spec ef htr0 twoTrianglesGraph CH₆ hCH₆⟩

private def mapOneWLColor' {α β : Type*} (f : α → β) :
    (t : ℕ) → OneWLColorType α t → OneWLColorType β t
  | 0, x => f x
  | t + 1, p => (mapOneWLColor' f t p.1, p.2.map (mapOneWLColor' f t))

private lemma mapOneWLColor'_oneWLColor {V α β : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : α → β) (x₀ : V → α) (t : ℕ) (v : V) :
    mapOneWLColor' f t (oneWLColor G x₀ t v) = oneWLColor G (f ∘ x₀) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [oneWLColor_succ, mapOneWLColor', ih, Multiset.map_map, Function.comp_apply]; rfl

private lemma mapOneWLHist'_oneWLHist {V α β : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : α → β) (x₀ : V → α) (t : ℕ) :
    (oneWLHist G x₀ t).map (mapOneWLColor' f t) = oneWLHist G (f ∘ x₀) t := by
  simp only [oneWLHist_def, Multiset.map_map, Function.comp_apply]
  exact Multiset.map_congr rfl fun v _ ↦ mapOneWLColor'_oneWLColor G f x₀ t v

private lemma color_multiset_ne_of_oneWLHist_ne {V W : Type*} {N d T : ℕ}
    [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    {χ : Set (Fin N → ℝ)} {φ : OneWLColorType χ T → (Fin d → ℝ)} (hφ_inj : Function.Injective φ)
    {x₀ : V → Fin N → ℝ} {y₀ : W → Fin N → ℝ} (hx₀ : ∀ u, x₀ u ∈ χ) (hy₀ : ∀ w, y₀ w ∈ χ)
    {CG : V → Fin d → ℝ} {CH : W → Fin d → ℝ}
    (hCG_eq : ∀ u, CG u = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T u))
    (hCH_eq : ∀ w, CH w = φ (oneWLColor H (fun z ↦ ⟨y₀ z, hy₀ z⟩) T w))
    (hwl_ne : oneWLHist G x₀ T ≠ oneWLHist H y₀ T) :
    (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH := by
  intro heq
  have hsub : oneWLHist G (fun z ↦ (⟨x₀ z, hx₀ z⟩ : χ)) T =
      oneWLHist H (fun z ↦ (⟨y₀ z, hy₀ z⟩ : χ)) T := by
    apply Multiset.map_injective hφ_inj
    simp only [oneWLHist_def, Multiset.map_map, Function.comp_def]
    simpa only [hCG_eq, hCH_eq] using heq
  apply hwl_ne
  have hGmap := mapOneWLHist'_oneWLHist G (Subtype.val : χ → Fin N → ℝ)
    (fun z ↦ (⟨x₀ z, hx₀ z⟩ : χ)) T
  have hHmap := mapOneWLHist'_oneWLHist H (Subtype.val : χ → Fin N → ℝ)
    (fun z ↦ (⟨y₀ z, hy₀ z⟩ : χ)) T
  change oneWLHist G (Subtype.val ∘ fun z ↦ (⟨x₀ z, hx₀ z⟩ : χ)) T =
    oneWLHist H (Subtype.val ∘ fun z ↦ (⟨y₀ z, hy₀ z⟩ : χ)) T
  rw [← hGmap, ← hHmap, hsub]

/-- **Corollary `cor:model` (1a) — `GIN-LGVR` under Uniform Initial Node Features**:
for any uniform initial node feature `x₀ : Fin N → ℝ` and round count `T : ℕ`, there exist a
`T`-layer `GINNet` of output width `1`, 1-layer line-graph GIN parameters `(m, η, ε₁, mlp₁, ε₂,
mlp₂)` for `lgvrEdgeFiltration` with `0 < η` and `mlp₂` valued in `[0, 1]`, and a positive-width
`CanonicalDeepSetTransformerEncoder 1 1 1` such that `GIN-LGVR` distinguishes every pair of finite
graphs (of arbitrary finite order, including graphs with isolated nodes) distinguished by `T`-round
`1-WL`, and strictly separates the `1-WL`-indistinguishable non-isomorphic pair `C_6`
(`cycleSixGraph`) vs `K_3 ⊔ K_3` (`twoTrianglesGraph`). -/
theorem cor_model_gin_lgvr_uniform.{u, v} {N : ℕ} (x₀ : Fin N → ℝ) (T : ℕ) :
    ∃ (gin : GINNet N) (m : (Fin gin.outDim → ℝ) → (Fin gin.outDim → ℝ)) (η ε₁ : ℝ)
      (mlp₁ : (Fin (2 * gin.outDim) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (enc : CanonicalDeepSetTransformerEncoder 1 1 1),
      gin.depth = T ∧ gin.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj],
        oneWLHist G (fun _ ↦ x₀) T ≠ oneWLHist H (fun _ ↦ x₀) T →
        let cG := lgvrEdgeFiltration G (encGIN (gin.eval G (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
        let cH := lgvrEdgeFiltration H (encGIN (gin.eval H (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
        cLGVRRepr enc cG ≠ cLGVRRepr enc cH) ∧
      (¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
        oneWLHist cycleSixGraph (fun _ ↦ x₀) T = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) T ∧
        let cG := lgvrEdgeFiltration cycleSixGraph
          (encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
        let cH := lgvrEdgeFiltration twoTrianglesGraph
          (encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
        cLGVRRepr enc cG ≠ cLGVRRepr enc cH) := by
  classical
  let χ₀ : Set (Fin N → ℝ) := {x₀}
  have hχ₀ : Countable χ₀ := (Set.countable_singleton x₀).to_subtype
  obtain ⟨gin, φ, hdepth, hdim, _, hφ_inj, heval₁, heval₂, _, _⟩ :=
    exists_ginNet_simulates_oneWL_unbounded.{u, v} χ₀ T
  have _ : Countable (OneWLColorType χ₀ T) := countable_oneWLColorType hχ₀ T
  let χ_out : Set (Fin gin.outDim → ℝ) := Set.range φ
  have _ : Countable χ_out := (Set.countable_range φ).to_subtype
  obtain ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, enc, hη_pos, hmlp₂_icc, henc_inj,
      htrG, htrH, htr0, htrInj⟩ :=
    exists_lgvr_params_and_encoder_unbounded.{u, v} (le_refl 1) χ_out
  refine ⟨gin, m, η, ε₁, mlp₁, ε₂, mlp₂, enc, hdepth, hdim, hη_pos, hmlp₂_icc, ?_, ?_⟩
  · intro V W _ _ _ _ G _ H _ hwl_ne; dsimp only
    let CG := encGIN (gin.eval G (fun _ ↦ x₀)); let CH := encGIN (gin.eval H (fun _ ↦ x₀))
    have hCG_eq : ∀ u : V, CG u = φ (oneWLColor G (fun _ ↦ (⟨x₀, rfl⟩ : χ₀)) T u) :=
      fun u ↦ heval₁ G (fun _ ↦ x₀) (fun _ ↦ rfl) u
    have hCH_eq : ∀ w : W, CH w = φ (oneWLColor H (fun _ ↦ (⟨x₀, rfl⟩ : χ₀)) T w) :=
      fun w ↦ heval₂ H (fun _ ↦ x₀) (fun _ ↦ rfl) w
    have hCG : ∀ u, CG u ∈ χ_out := fun u ↦ ⟨_, (hCG_eq u).symm⟩
    have hCH : ∀ w, CH w ∈ χ_out := fun w ↦ ⟨_, (hCH_eq w).symm⟩
    have hdomG := lgvrDiagram_mem_of_spec ef htrG G CG hCG
    have hdomH := lgvrDiagram_mem_of_spec ef htrH H CH hCH
    intro hrepr
    have hlgvr := henc_inj hdomG hdomH hrepr
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · apply hwl_ne
      have hc := congrArg (fun d ↦ d.1.card) hlgvr
      rw [lgvrDiagram_def, lgvrDiagram_def,
        card_lgvrPH_zero G _ (htrG G CG hCG).2.1 (htrG G CG hCG).2.2.1,
        card_lgvrPH_zero H _ (htrH H CH hCH).2.1 (htrH H CH hCH).2.2.1,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
      have hG0 : oneWLHist G (fun _ ↦ x₀) 0 = Multiset.replicate (Fintype.card V) x₀ := by
        rw [oneWLHist_def]; change Multiset.map (fun _ : V ↦ x₀) Finset.univ.val = _
        rw [Multiset.map_const', Finset.card_val, Finset.card_univ]
      have hH0 : oneWLHist H (fun _ ↦ x₀) 0 = Multiset.replicate (Fintype.card W) x₀ := by
        rw [oneWLHist_def]; change Multiset.map (fun _ : W ↦ x₀) Finset.univ.val = _
        rw [Multiset.map_const', Finset.card_val, Finset.card_univ]
      rw [hG0, hH0, hc]
    · have hdeg_GH : ∀ u w, CG u = CH w → G.degree u = H.degree w := fun u w h ↦ by
        rw [hCG_eq u, hCH_eq w] at h
        exact oneWLColor_satisfiesDegreeAssumption G H (fun _ ↦ (⟨x₀, rfl⟩ : χ₀))
          (fun _ ↦ (⟨x₀, rfl⟩ : χ₀)) hT u w (hφ_inj h)
      have hdeg_GG : ∀ u₁ u₂, CG u₁ = CG u₂ → G.degree u₁ = G.degree u₂ := fun u₁ u₂ h ↦ by
        rw [hCG_eq u₁, hCG_eq u₂] at h
        exact oneWLColor_satisfiesDegreeAssumption G G (fun _ ↦ (⟨x₀, rfl⟩ : χ₀))
          (fun _ ↦ (⟨x₀, rfl⟩ : χ₀)) hT u₁ u₂ (hφ_inj h)
      have hiso : ∃ c_iso : Fin gin.outDim → ℝ,
          (∀ u : V, G.degree u = 0 ↔ CG u = c_iso) ∧ (∀ w : W, H.degree w = 0 ↔ CH w = c_iso) :=
        ⟨φ (isolatedWLColor (⟨x₀, rfl⟩ : χ₀) T),
          fun u ↦ by
            rw [hCG_eq u, hφ_inj.eq_iff]
            exact degree_eq_zero_iff_oneWLColor_eq_isolated G (⟨x₀, rfl⟩ : χ₀) hT u,
          fun w ↦ by
            rw [hCH_eq w, hφ_inj.eq_iff]
            exact degree_eq_zero_iff_oneWLColor_eq_isolated H (⟨x₀, rfl⟩ : χ₀) hT w⟩
      have hdiff := color_multiset_ne_of_oneWLHist_ne G H hφ_inj
        (fun _ ↦ (rfl : x₀ ∈ χ₀)) (fun _ ↦ (rfl : x₀ ∈ χ₀)) hCG_eq hCH_eq hwl_ne
      exact wl_distinguishes_via_lgvr G H CG CH hdeg_GH hdeg_GG hiso hdiff _ _
        (htrG G CG hCG).2.1 (htrG G CG hCG).2.2.1
        (htrH H CH hCH).2.1 (htrH H CH hCH).2.2.1 (htrInj G H CG CH hCG hCH) hlgvr
  · dsimp only
    have hmem6 : ∀ (F : SimpleGraph (Fin 6)) [DecidableRel F.Adj] (u : Fin 6),
        encGIN (gin.eval F (fun _ ↦ x₀)) u ∈ χ_out :=
      fun F _ u ↦ ⟨_, (ginNet_eval_const_fin6.{u} gin T φ heval₁ F x₀ rfl u).symm⟩
    obtain ⟨⟨hno_iso, hwl_eq, hdiag_ne⟩, hdomG, hdomH⟩ :=
      strict_witness_lgvr_dom_unbounded ef htr0 x₀ T _ _
        (hmem6 cycleSixGraph) (hmem6 twoTrianglesGraph)
    exact ⟨hno_iso, hwl_eq, fun hrepr ↦ hdiag_ne (henc_inj hdomG hdomH hrepr)⟩

/-- **Corollary `cor:model` (1b) — `GIN-LGVR` on Graphs Without Isolated Nodes**:
for any countable node-feature universe `χ : Set (Fin N → ℝ)` and round count `T ≥ 1`, there exist
a `T`-layer `GINNet` of output width `1`, 1-layer line-graph GIN parameters `(m, η, ε₁, mlp₁, ε₂,
mlp₂)` for `lgvrEdgeFiltration` with `0 < η` and `mlp₂` valued in `[0, 1]`, and a positive-width
`CanonicalDeepSetTransformerEncoder 1 1 1` such that `GIN-LGVR` distinguishes every pair of
isolated-node-free finite graphs (of arbitrary finite order) with features in `χ` distinguished by
`T`-round `1-WL`, and strictly separates `C_6` vs `K_3 ⊔ K_3` for any `x₀ ∈ χ`. -/
theorem cor_model_gin_lgvr_no_isolated.{u, v} {N : ℕ}
    (χ : Set (Fin N → ℝ)) [Countable χ] {T : ℕ} (hT : 1 ≤ T) :
    ∃ (gin : GINNet N) (m : (Fin gin.outDim → ℝ) → (Fin gin.outDim → ℝ)) (η ε₁ : ℝ)
      (mlp₁ : (Fin (2 * gin.outDim) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (enc : CanonicalDeepSetTransformerEncoder 1 1 1),
      gin.depth = T ∧ gin.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
        (∀ u : V, 0 < G.degree u) → (∀ w : W, 0 < H.degree w) →
        (∀ u, x₀ u ∈ χ) → (∀ w, y₀ w ∈ χ) →
        oneWLHist G x₀ T ≠ oneWLHist H y₀ T →
        let cG := lgvrEdgeFiltration G (encGIN (gin.eval G x₀)) m η ε₁ mlp₁ ε₂ mlp₂
        let cH := lgvrEdgeFiltration H (encGIN (gin.eval H y₀)) m η ε₁ mlp₁ ε₂ mlp₂
        cLGVRRepr enc cG ≠ cLGVRRepr enc cH) ∧
      (∀ x₀ ∈ χ,
        ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
        (∀ u : Fin 6, 0 < cycleSixGraph.degree u) ∧
        (∀ w : Fin 6, 0 < twoTrianglesGraph.degree w) ∧
        oneWLHist cycleSixGraph (fun _ ↦ x₀) T = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) T ∧
        let cG := lgvrEdgeFiltration cycleSixGraph
          (encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
        let cH := lgvrEdgeFiltration twoTrianglesGraph
          (encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
        cLGVRRepr enc cG ≠ cLGVRRepr enc cH) := by
  classical
  obtain ⟨gin, φ, hdepth, hdim, _, hφ_inj, heval₁, heval₂, _, hdeg_gin⟩ :=
    exists_ginNet_simulates_oneWL_unbounded.{u, v} χ T
  have _ : Countable (OneWLColorType χ T) := countable_oneWLColorType inferInstance T
  let χ_out : Set (Fin gin.outDim → ℝ) := Set.range φ
  have _ : Countable χ_out := (Set.countable_range φ).to_subtype
  obtain ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, enc, hη_pos, hmlp₂_icc, henc_inj,
      htrG, htrH, htr0, htrInj⟩ :=
    exists_lgvr_params_and_encoder_unbounded.{u, v} (le_refl 1) χ_out
  refine ⟨gin, m, η, ε₁, mlp₁, ε₂, mlp₂, enc, hdepth, hdim, hη_pos, hmlp₂_icc, ?_, ?_⟩
  · intro V W _ _ _ _ G _ H _ x₀ y₀ hG_no hH_no hx₀ hy₀ hwl_ne; dsimp only
    let CG := encGIN (gin.eval G x₀); let CH := encGIN (gin.eval H y₀)
    have hCG_eq : ∀ u : V, CG u = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T u) :=
      fun u ↦ heval₁ G x₀ hx₀ u
    have hCH_eq : ∀ w : W, CH w = φ (oneWLColor H (fun z ↦ ⟨y₀ z, hy₀ z⟩) T w) :=
      fun w ↦ heval₂ H y₀ hy₀ w
    have hCG : ∀ u, CG u ∈ χ_out := fun u ↦ ⟨_, (hCG_eq u).symm⟩
    have hCH : ∀ w, CH w ∈ χ_out := fun w ↦ ⟨_, (hCH_eq w).symm⟩
    have hdeg_GH : ∀ u w, CG u = CH w → G.degree u = H.degree w := fun u w h ↦
      hdeg_gin hT G H x₀ y₀ u w hx₀ hy₀ h
    have hdiff := color_multiset_ne_of_oneWLHist_ne G H hφ_inj hx₀ hy₀ hCG_eq hCH_eq hwl_ne
    have hdiag_ne := lem_core_from_lgvr G H hG_no hH_no CG CH hdeg_GH hdiff _ _
      (htrG G CG hCG).2.1 (htrG G CG hCG).2.2.1
      (htrH H CH hCH).2.1 (htrH H CH hCH).2.2.1 (htrInj G H CG CH hCG hCH)
    have hdomG := lgvrDiagram_mem_of_spec ef htrG G CG hCG
    have hdomH := lgvrDiagram_mem_of_spec ef htrH H CH hCH
    exact fun hrepr ↦ hdiag_ne (henc_inj hdomG hdomH hrepr)
  · intro x₀ hx₀; dsimp only
    have hmem6 : ∀ (F : SimpleGraph (Fin 6)) [DecidableRel F.Adj] (u : Fin 6),
        encGIN (gin.eval F (fun _ ↦ x₀)) u ∈ χ_out :=
      fun F _ u ↦ ⟨_, (ginNet_eval_const_fin6.{u} gin T φ heval₁ F x₀ hx₀ u).symm⟩
    obtain ⟨⟨hno_iso, hwl_eq, hdiag_ne⟩, hdomG, hdomH⟩ :=
      strict_witness_lgvr_dom_unbounded ef htr0 x₀ T _ _
        (hmem6 cycleSixGraph) (hmem6 twoTrianglesGraph)
    refine ⟨hno_iso, fun u ↦ by rw [cycleSixGraph_degree u]; norm_num,
      fun w ↦ by rw [twoTrianglesGraph_degree w]; norm_num, hwl_eq,
      fun hrepr ↦ hdiag_ne (henc_inj hdomG hdomH hrepr)⟩

private lemma ginGraphPool_mem_range {V : Type*} [Fintype V] {N T : ℕ} {χ : Set (Fin N → ℝ)}
    (G : SimpleGraph V) [DecidableRel G.Adj] (gin : GINNet N)
    (φ : OneWLColorType χ T → (Fin gin.outDim → ℝ))
    (x₀ : V → Fin N → ℝ) (hx₀ : ∀ u, x₀ u ∈ χ)
    (hev : ∀ u : V, gin.eval G x₀ u = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T u)) :
    ginGraphPool G gin x₀ ∈ Set.range (fun M : Multiset (OneWLColorType χ T) ↦ (M.map φ).sum) :=
  ⟨oneWLHist G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T, by
    dsimp only; rw [ginGraphPool_def, oneWLHist_def, Multiset.map_map, Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun u _ ↦ (hev u).symm)⟩

/-- **Corollary `cor:model` (2) — `GIN-LGVR+` is Strictly More Powerful than `1-WL`**:
for any countable node-feature universe `χ : Set (Fin N → ℝ)` and round count `T : ℕ` (with NO
isolated-node, uniform-coloring, or vertex-count restrictions), there exist a `T`-layer `GINNet`,
1-layer line-graph GIN parameters `(m, η, ε₁, mlp₁, ε₂, mlp₂)` for `lgvrEdgeFiltration`, and a
positive-width `CanonicalDeepSetTransformerEncoder` such that for uncountably many integration
weights `ε : ℝ`, `GIN-LGVR+` distinguishes every pair of finite graphs with features in `χ`
distinguished by `T`-round `1-WL`, and strictly separates `C_6` vs `K_3 ⊔ K_3` for any `x₀ ∈ χ`. -/
theorem cor_model_gin_lgvr_plus.{u, v} {N : ℕ}
    (χ : Set (Fin N → ℝ)) [Countable χ] (T : ℕ) :
    ∃ (gin : GINNet N) (m : (Fin gin.outDim → ℝ) → (Fin gin.outDim → ℝ)) (η ε₁ : ℝ)
      (mlp₁ : (Fin (2 * gin.outDim) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (enc : CanonicalDeepSetTransformerEncoder gin.outDim gin.outDim gin.outDim),
      gin.depth = T ∧ gin.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ Set.Countable {ε : ℝ |
        (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
          (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
          (∀ u, x₀ u ∈ χ) → (∀ w, y₀ w ∈ χ) →
          oneWLHist G x₀ T ≠ oneWLHist H y₀ T →
          let cG := lgvrEdgeFiltration G (encGIN (gin.eval G x₀)) m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration H (encGIN (gin.eval H y₀)) m η ε₁ mlp₁ ε₂ mlp₂
          cLGVRPlusRepr enc cG ε (ginGraphPool G gin x₀) ≠
            cLGVRPlusRepr enc cH ε (ginGraphPool H gin y₀)) ∧
        (∀ x₀ ∈ χ,
          ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
          oneWLHist cycleSixGraph (fun _ ↦ x₀) T = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) T ∧
          let cG := lgvrEdgeFiltration cycleSixGraph
            (encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration twoTrianglesGraph
            (encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          cLGVRPlusRepr enc cG ε (ginGraphPool cycleSixGraph gin (fun _ ↦ x₀)) ≠
            cLGVRPlusRepr enc cH ε (ginGraphPool twoTrianglesGraph gin (fun _ ↦ x₀)))} := by
  classical
  obtain ⟨gin, φ, hdepth, hdim, _, _, heval₁, heval₂, hpool_iff, _⟩ :=
    exists_ginNet_simulates_oneWL_unbounded.{u, v} χ T
  have _ : Countable (OneWLColorType χ T) := countable_oneWLColorType inferInstance T
  let χ_out : Set (Fin gin.outDim → ℝ) := Set.range φ
  have _ : Countable χ_out := (Set.countable_range φ).to_subtype
  obtain ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, enc, hη_pos, hmlp₂_icc, henc_inj, htrG, htrH, htr0, _⟩ :=
    exists_lgvr_params_and_encoder_unbounded.{u, v} (by omega : 1 ≤ gin.outDim) χ_out
  let DomD := {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
    (∀ x ∈ D.1, x ∈ lgvrPointSetZero ef) ∧ (∀ x ∈ D.2, x ∈ lgvrPointSetOne ef)}
  have _ : Countable DomD :=
    countable_diagrams (lgvrPointSetZero_countable ef) (lgvrPointSetOne_countable ef)
  let PoolSet : Set (Fin gin.outDim → ℝ) :=
    Set.range (fun M : Multiset (OneWLColorType χ T) ↦ (M.map φ).sum)
  have _ : Countable PoolSet := by
    have : Countable (Multiset (OneWLColorType χ T)) := Quotient.countable
    exact (Set.countable_range _).to_subtype
  have hunc := uncountable_good_epsilon_pair (fun D : DomD ↦ enc.eval D.1)
    (fun p : PoolSet ↦ p.1) (fun D₁ D₂ h ↦ Subtype.ext (henc_inj D₁.2 D₂.2 h)) Subtype.val_injective
  refine ⟨gin, m, η, ε₁, mlp₁, ε₂, mlp₂, enc, hdepth, hdim, hη_pos, hmlp₂_icc,
    fun hcnt ↦ hunc (hcnt.mono ?_)⟩
  intro ε hε; refine ⟨?_, ?_⟩
  · intro V W _ _ _ _ G _ H _ x₀ y₀ hx₀ hy₀ hwl_ne; dsimp only
    let CG := encGIN (gin.eval G x₀); let CH := encGIN (gin.eval H y₀)
    have hCG : ∀ u, CG u ∈ χ_out := fun u ↦ ⟨_, (heval₁ G x₀ hx₀ u).symm⟩
    have hCH : ∀ w, CH w ∈ χ_out := fun w ↦ ⟨_, (heval₂ H y₀ hy₀ w).symm⟩
    have hdomG := lgvrDiagram_mem_of_spec ef htrG G CG hCG
    have hdomH := lgvrDiagram_mem_of_spec ef htrH H CH hCH
    have hpoolG_mem : ginGraphPool G gin x₀ ∈ PoolSet :=
      ginGraphPool_mem_range G gin φ x₀ hx₀ (heval₁ G x₀ hx₀)
    have hpoolH_mem : ginGraphPool H gin y₀ ∈ PoolSet :=
      ginGraphPool_mem_range H gin φ y₀ hy₀ (heval₂ H y₀ hy₀)
    intro hplus
    have heq := hε (a₁ := (⟨_, hdomG⟩, ⟨_, hpoolG_mem⟩)) (a₂ := (⟨_, hdomH⟩, ⟨_, hpoolH_mem⟩)) hplus
    exact hwl_ne ((hpool_iff G H x₀ y₀ hx₀ hy₀).mp
      (congrArg (fun p : DomD × PoolSet ↦ p.2.1) heq))
  · intro x₀ hx₀; dsimp only
    have hev6 : ∀ (F : SimpleGraph (Fin 6)) [DecidableRel F.Adj] (u : Fin 6),
        gin.eval F (fun _ ↦ x₀) u = φ (oneWLColor F (fun _ ↦ (⟨x₀, hx₀⟩ : χ)) T u) :=
      fun F _ u ↦ ginNet_eval_const_fin6.{u} gin T φ heval₁ F x₀ hx₀ u
    have hCG₆ : ∀ u : Fin 6, encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀)) u ∈ χ_out :=
      fun u ↦ ⟨_, (hev6 cycleSixGraph u).symm⟩
    have hCH₆ : ∀ w : Fin 6, encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀)) w ∈ χ_out :=
      fun w ↦ ⟨_, (hev6 twoTrianglesGraph w).symm⟩
    obtain ⟨⟨hno_iso, hwl_eq, hdiag_ne⟩, hdomG, hdomH⟩ :=
      strict_witness_lgvr_dom_unbounded ef htr0 x₀ T _ _ hCG₆ hCH₆
    have hpoolG : ginGraphPool cycleSixGraph gin (fun _ ↦ x₀) ∈ PoolSet :=
      ginGraphPool_mem_range cycleSixGraph gin φ (fun _ ↦ x₀) (fun _ ↦ hx₀) (hev6 cycleSixGraph)
    have hpoolH : ginGraphPool twoTrianglesGraph gin (fun _ ↦ x₀) ∈ PoolSet :=
      ginGraphPool_mem_range twoTrianglesGraph gin φ (fun _ ↦ x₀) (fun _ ↦ hx₀)
        (hev6 twoTrianglesGraph)
    refine ⟨hno_iso, hwl_eq, fun hplus ↦ ?_⟩
    have heq := hε (a₁ := (⟨_, hdomG⟩, ⟨_, hpoolG⟩)) (a₂ := (⟨_, hdomH⟩, ⟨_, hpoolH⟩)) hplus
    exact hdiag_ne (congrArg (fun p : DomD × PoolSet ↦ p.1.1) heq)

private lemma ppgnGraphPool_mem_range {V : Type*} [Fintype V] [DecidableEq V] {N T : ℕ}
    {χ : Set (Fin N → ℝ)} (G : SimpleGraph V) [DecidableRel G.Adj] (ppgn : PPGNNet N)
    (φ : TwoFWLColorType χ T → (Fin ppgn.outDim → ℝ))
    (x₀ : V → Fin N → ℝ) (hx₀ : ∀ u, x₀ u ∈ χ)
    (hev : ∀ u v : V, ppgn.eval G x₀ u v = φ (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T (u, v))) :
    ppgnGraphPool G ppgn x₀ ∈ Set.range (fun M : Multiset (TwoFWLColorType χ T) ↦ (M.map φ).sum) :=
  ⟨twoFWLHist G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T, by
    dsimp only; rw [ppgnGraphPool_def, twoFWLHist_def, Multiset.map_map, ← Fintype.sum_prod_type',
      Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun q _ ↦ (hev q.1 q.2).symm)⟩

/-- **Corollary `cor:model` (3) — `PPGN-LGVR+` is at Least as Powerful as `3-WL`**:
for any countable node-feature universe `χ : Set (Fin N → ℝ)` and round count `t : ℕ` (across
finite graphs of arbitrary finite order), there exist a `(t + 1)`-block `PPGNNet`, 1-layer
line-graph GIN parameters `(m, η, ε₁, mlp₁, ε₂, mlp₂)` for `lgvrEdgeFiltration` acting on
`encPPGN (ppgn.eval G x₀)`, and a positive-width `CanonicalDeepSetTransformerEncoder` such that for
uncountably many integration weights `ε : ℝ`, `PPGN-LGVR+` distinguishes every pair of finite
graphs with features in `χ` distinguished by `t`-round `3-WL` (and in fact by `(t + 1)`-round
`2-FWL` or by `lgvrDiagram` itself). -/
theorem cor_model_ppgn_lgvr_plus.{u, v} {N : ℕ}
    (χ : Set (Fin N → ℝ)) [Countable χ] (t : ℕ) :
    ∃ (ppgn : PPGNNet N) (m : (Fin ppgn.outDim → ℝ) → (Fin ppgn.outDim → ℝ)) (η ε₁ : ℝ)
      (mlp₁ : (Fin (2 * ppgn.outDim) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (enc : CanonicalDeepSetTransformerEncoder ppgn.outDim ppgn.outDim ppgn.outDim),
      ppgn.depth = t + 1 ∧ ppgn.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ Set.Countable {ε : ℝ |
        ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
          (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
          (∀ u, x₀ u ∈ χ) → (∀ w, y₀ w ∈ χ) →
          let cG := lgvrEdgeFiltration G (encPPGN (ppgn.eval G x₀)) m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration H (encPPGN (ppgn.eval H y₀)) m η ε₁ mlp₁ ε₂ mlp₂
          (threeWLHist G x₀ t ≠ threeWLHist H y₀ t →
            cLGVRPlusRepr enc cG ε (ppgnGraphPool G ppgn x₀) ≠
              cLGVRPlusRepr enc cH ε (ppgnGraphPool H ppgn y₀)) ∧
          (twoFWLHist G x₀ (t + 1) ≠ twoFWLHist H y₀ (t + 1) →
            cLGVRPlusRepr enc cG ε (ppgnGraphPool G ppgn x₀) ≠
              cLGVRPlusRepr enc cH ε (ppgnGraphPool H ppgn y₀)) ∧
          (lgvrDiagram cG ≠ lgvrDiagram cH →
            cLGVRPlusRepr enc cG ε (ppgnGraphPool G ppgn x₀) ≠
              cLGVRPlusRepr enc cH ε (ppgnGraphPool H ppgn y₀))} := by
  classical
  obtain ⟨ppgn, φ, hdepth, hdim, _, heval₁, heval₂, hpool_iff, h3wl⟩ :=
    exists_ppgnNet_simulates_twoFWL_unbounded.{u, v} χ (t + 1)
  have _ : Countable (TwoFWLColorType χ (t + 1)) :=
    countable_twoFWLColorType inferInstance (t + 1)
  let χ_out : Set (Fin ppgn.outDim → ℝ) := Set.range φ
  have _ : Countable χ_out := (Set.countable_range φ).to_subtype
  obtain ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, enc, hη_pos, hmlp₂_icc, henc_inj, htrG, htrH, _, _⟩ :=
    exists_lgvr_params_and_encoder_unbounded.{u, v} (by omega : 1 ≤ ppgn.outDim) χ_out
  let DomD := {D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) //
    (∀ x ∈ D.1, x ∈ lgvrPointSetZero ef) ∧ (∀ x ∈ D.2, x ∈ lgvrPointSetOne ef)}
  have _ : Countable DomD :=
    countable_diagrams (lgvrPointSetZero_countable ef) (lgvrPointSetOne_countable ef)
  let PoolSet : Set (Fin ppgn.outDim → ℝ) :=
    Set.range (fun M : Multiset (TwoFWLColorType χ (t + 1)) ↦ (M.map φ).sum)
  have _ : Countable PoolSet := by
    have : Countable (Multiset (TwoFWLColorType χ (t + 1))) := Quotient.countable
    exact (Set.countable_range _).to_subtype
  have hunc := uncountable_good_epsilon_pair (fun D : DomD ↦ enc.eval D.1)
    (fun p : PoolSet ↦ p.1) (fun D₁ D₂ h ↦ Subtype.ext (henc_inj D₁.2 D₂.2 h)) Subtype.val_injective
  refine ⟨ppgn, m, η, ε₁, mlp₁, ε₂, mlp₂, enc, hdepth, hdim, hη_pos, hmlp₂_icc,
    fun hcnt ↦ hunc (hcnt.mono ?_)⟩
  intro ε hε V W _ _ _ _ G _ H _ x₀ y₀ hx₀ hy₀; dsimp only
  let CG := encPPGN (ppgn.eval G x₀); let CH := encPPGN (ppgn.eval H y₀)
  have hCG : ∀ u, CG u ∈ χ_out := fun u ↦ ⟨_, (heval₁ G x₀ hx₀ u u).symm⟩
  have hCH : ∀ w, CH w ∈ χ_out := fun w ↦ ⟨_, (heval₂ H y₀ hy₀ w w).symm⟩
  have hdomG := lgvrDiagram_mem_of_spec ef htrG G CG hCG
  have hdomH := lgvrDiagram_mem_of_spec ef htrH H CH hCH
  have hpoolG_mem : ppgnGraphPool G ppgn x₀ ∈ PoolSet :=
    ppgnGraphPool_mem_range G ppgn φ x₀ hx₀ (heval₁ G x₀ hx₀)
  have hpoolH_mem : ppgnGraphPool H ppgn y₀ ∈ PoolSet :=
    ppgnGraphPool_mem_range H ppgn φ y₀ hy₀ (heval₂ H y₀ hy₀)
  have hpair_eq : cLGVRPlusRepr enc
        (lgvrEdgeFiltration G CG m η ε₁ mlp₁ ε₂ mlp₂) ε (ppgnGraphPool G ppgn x₀) =
      cLGVRPlusRepr enc
        (lgvrEdgeFiltration H CH m η ε₁ mlp₁ ε₂ mlp₂) ε (ppgnGraphPool H ppgn y₀) →
      lgvrDiagram (lgvrEdgeFiltration G CG m η ε₁ mlp₁ ε₂ mlp₂) =
        lgvrDiagram (lgvrEdgeFiltration H CH m η ε₁ mlp₁ ε₂ mlp₂) ∧
      ppgnGraphPool G ppgn x₀ = ppgnGraphPool H ppgn y₀ := fun hplus ↦ by
    have heq := hε (a₁ := (⟨_, hdomG⟩, ⟨_, hpoolG_mem⟩)) (a₂ := (⟨_, hdomH⟩, ⟨_, hpoolH_mem⟩)) hplus
    exact ⟨congrArg (fun p : DomD × PoolSet ↦ p.1.1) heq,
      congrArg (fun p : DomD × PoolSet ↦ p.2.1) heq⟩
  refine ⟨fun h3 hplus ↦ h3wl t rfl G H x₀ y₀ hx₀ hy₀ h3 (hpair_eq hplus).2,
    fun h2 hplus ↦ h2 ((hpool_iff G H x₀ y₀ hx₀ hy₀).mp (hpair_eq hplus).2),
    fun hd hplus ↦ hd (hpair_eq hplus).1⟩

/-- **Combined Corollary `cor:model`**: for any countable node-feature universe
`χ : Set (Fin N → ℝ)`, bundles all three statements of Corollary `cor:model` across arbitrary
finite graph orders without vertex-count bounds:
(1a) `GIN-LGVR` under uniform initial node features is strictly more powerful than `1-WL`;
(1b) `GIN-LGVR` on isolated-node-free graphs is strictly more powerful than `1-WL`;
(2) `GIN-LGVR+` is strictly more powerful than `1-WL` without isolated-node restrictions;
(3) `PPGN-LGVR+` is at least as powerful as `3-WL` (and `2-FWL`). -/
theorem cor_model.{u, v} {N : ℕ} (χ : Set (Fin N → ℝ)) [Countable χ] :
    (∀ (x₀ : Fin N → ℝ) (T : ℕ),
      ∃ (gin : GINNet N) (m : (Fin gin.outDim → ℝ) → (Fin gin.outDim → ℝ)) (η ε₁ : ℝ)
        (mlp₁ : (Fin (2 * gin.outDim) → ℝ) → (Fin 1 → ℝ))
        (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (enc : CanonicalDeepSetTransformerEncoder 1 1 1),
        gin.depth = T ∧ gin.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj],
          oneWLHist G (fun _ ↦ x₀) T ≠ oneWLHist H (fun _ ↦ x₀) T →
          let cG := lgvrEdgeFiltration G (encGIN (gin.eval G (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration H (encGIN (gin.eval H (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          cLGVRRepr enc cG ≠ cLGVRRepr enc cH) ∧
        (¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
          oneWLHist cycleSixGraph (fun _ ↦ x₀) T = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) T ∧
          let cG := lgvrEdgeFiltration cycleSixGraph
            (encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration twoTrianglesGraph
            (encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          cLGVRRepr enc cG ≠ cLGVRRepr enc cH)) ∧
    (∀ (T : ℕ), 1 ≤ T →
      ∃ (gin : GINNet N) (m : (Fin gin.outDim → ℝ) → (Fin gin.outDim → ℝ)) (η ε₁ : ℝ)
        (mlp₁ : (Fin (2 * gin.outDim) → ℝ) → (Fin 1 → ℝ))
        (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (enc : CanonicalDeepSetTransformerEncoder 1 1 1),
        gin.depth = T ∧ gin.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
          (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
          (∀ u : V, 0 < G.degree u) → (∀ w : W, 0 < H.degree w) →
          (∀ u, x₀ u ∈ χ) → (∀ w, y₀ w ∈ χ) →
          oneWLHist G x₀ T ≠ oneWLHist H y₀ T →
          let cG := lgvrEdgeFiltration G (encGIN (gin.eval G x₀)) m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration H (encGIN (gin.eval H y₀)) m η ε₁ mlp₁ ε₂ mlp₂
          cLGVRRepr enc cG ≠ cLGVRRepr enc cH) ∧
        (∀ x₀ ∈ χ,
          ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
          (∀ u : Fin 6, 0 < cycleSixGraph.degree u) ∧
          (∀ w : Fin 6, 0 < twoTrianglesGraph.degree w) ∧
          oneWLHist cycleSixGraph (fun _ ↦ x₀) T = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) T ∧
          let cG := lgvrEdgeFiltration cycleSixGraph
            (encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration twoTrianglesGraph
            (encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
          cLGVRRepr enc cG ≠ cLGVRRepr enc cH)) ∧
    (∀ (T : ℕ),
      ∃ (gin : GINNet N) (m : (Fin gin.outDim → ℝ) → (Fin gin.outDim → ℝ)) (η ε₁ : ℝ)
        (mlp₁ : (Fin (2 * gin.outDim) → ℝ) → (Fin 1 → ℝ))
        (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (enc : CanonicalDeepSetTransformerEncoder gin.outDim gin.outDim gin.outDim),
        gin.depth = T ∧ gin.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
        ¬ Set.Countable {ε : ℝ |
          (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
            (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
            (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
            (∀ u, x₀ u ∈ χ) → (∀ w, y₀ w ∈ χ) →
            oneWLHist G x₀ T ≠ oneWLHist H y₀ T →
            let cG := lgvrEdgeFiltration G (encGIN (gin.eval G x₀)) m η ε₁ mlp₁ ε₂ mlp₂
            let cH := lgvrEdgeFiltration H (encGIN (gin.eval H y₀)) m η ε₁ mlp₁ ε₂ mlp₂
            cLGVRPlusRepr enc cG ε (ginGraphPool G gin x₀) ≠
              cLGVRPlusRepr enc cH ε (ginGraphPool H gin y₀)) ∧
          (∀ x₀ ∈ χ,
            ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
            oneWLHist cycleSixGraph (fun _ ↦ x₀) T = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) T ∧
            let cG := lgvrEdgeFiltration cycleSixGraph
              (encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
            let cH := lgvrEdgeFiltration twoTrianglesGraph
              (encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
            cLGVRPlusRepr enc cG ε (ginGraphPool cycleSixGraph gin (fun _ ↦ x₀)) ≠
              cLGVRPlusRepr enc cH ε (ginGraphPool twoTrianglesGraph gin (fun _ ↦ x₀)))}) ∧
    (∀ (t : ℕ),
      ∃ (ppgn : PPGNNet N) (m : (Fin ppgn.outDim → ℝ) → (Fin ppgn.outDim → ℝ)) (η ε₁ : ℝ)
        (mlp₁ : (Fin (2 * ppgn.outDim) → ℝ) → (Fin 1 → ℝ))
        (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
        (enc : CanonicalDeepSetTransformerEncoder ppgn.outDim ppgn.outDim ppgn.outDim),
        ppgn.depth = t + 1 ∧ ppgn.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
        ¬ Set.Countable {ε : ℝ |
          ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
            (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
            (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
            (∀ u, x₀ u ∈ χ) → (∀ w, y₀ w ∈ χ) →
            let cG := lgvrEdgeFiltration G (encPPGN (ppgn.eval G x₀)) m η ε₁ mlp₁ ε₂ mlp₂
            let cH := lgvrEdgeFiltration H (encPPGN (ppgn.eval H y₀)) m η ε₁ mlp₁ ε₂ mlp₂
            (threeWLHist G x₀ t ≠ threeWLHist H y₀ t →
              cLGVRPlusRepr enc cG ε (ppgnGraphPool G ppgn x₀) ≠
                cLGVRPlusRepr enc cH ε (ppgnGraphPool H ppgn y₀)) ∧
            (twoFWLHist G x₀ (t + 1) ≠ twoFWLHist H y₀ (t + 1) →
              cLGVRPlusRepr enc cG ε (ppgnGraphPool G ppgn x₀) ≠
                cLGVRPlusRepr enc cH ε (ppgnGraphPool H ppgn y₀)) ∧
            (lgvrDiagram cG ≠ lgvrDiagram cH →
              cLGVRPlusRepr enc cG ε (ppgnGraphPool G ppgn x₀) ≠
                cLGVRPlusRepr enc cH ε (ppgnGraphPool H ppgn y₀))}) :=
  ⟨cor_model_gin_lgvr_uniform.{u, v},
    fun _ hT ↦ cor_model_gin_lgvr_no_isolated.{u, v} χ hT,
    cor_model_gin_lgvr_plus.{u, v} χ,
    cor_model_ppgn_lgvr_plus.{u, v} χ⟩

private lemma nonempty_of_not_countable {S : Set ℝ} (hS : ¬ S.Countable) : S.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hS (hemp ▸ Set.countable_empty)

/-- Concrete non-vacuity witness on genuine finite graphs (`C_6` vs `K_3 ⊔ K_3`): instantiates
`cor_model_gin_lgvr_plus.{0, 0}` on the countable integer-valued feature space
`χ = Set.range (fun n : ℕ ↦ fun _ : Fin 1 ↦ (n : ℝ))` at `T = 1`, obtaining an explicit weight
`ε : ℝ`, `lgvrEdgeFiltration` parameters, and positive-width `CanonicalDeepSetTransformerEncoder`
whose `GIN-LGVR+` representation separates `cycleSixGraph` and `twoTrianglesGraph`. -/
theorem cor_model_nonvacuous_witness :
    let χ : Set (Fin 1 → ℝ) := Set.range (fun n : ℕ ↦ fun _ : Fin 1 ↦ (n : ℝ))
    let x₀ : Fin 1 → ℝ := fun _ ↦ 0
    ∃ (gin : GINNet 1) (m : (Fin gin.outDim → ℝ) → (Fin gin.outDim → ℝ)) (η ε₁ : ℝ)
      (mlp₁ : (Fin (2 * gin.outDim) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (ε : ℝ)
      (enc : CanonicalDeepSetTransformerEncoder gin.outDim gin.outDim gin.outDim),
      gin.depth = 1 ∧ gin.outDim = 1 ∧ 0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧ x₀ ∈ χ ∧
      ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
      oneWLHist cycleSixGraph (fun _ ↦ x₀) 1 = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) 1 ∧
      let cG := lgvrEdgeFiltration cycleSixGraph
        (encGIN (gin.eval cycleSixGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
      let cH := lgvrEdgeFiltration twoTrianglesGraph
        (encGIN (gin.eval twoTrianglesGraph (fun _ ↦ x₀))) m η ε₁ mlp₁ ε₂ mlp₂
      cLGVRPlusRepr enc cG ε (ginGraphPool cycleSixGraph gin (fun _ ↦ x₀)) ≠
        cLGVRPlusRepr enc cH ε (ginGraphPool twoTrianglesGraph gin (fun _ ↦ x₀)) := by
  intro χ x₀
  have _ : Countable χ := (Set.countable_range _).to_subtype
  have hx₀ : x₀ ∈ χ := ⟨0, by funext i; simp [x₀]⟩
  obtain ⟨gin, m, η, ε₁, mlp₁, ε₂, mlp₂, enc, hdepth, hdim, hη, hmlp₂, hunc⟩ :=
    cor_model_gin_lgvr_plus.{0, 0} χ 1
  obtain ⟨ε, hε⟩ := nonempty_of_not_countable hunc
  obtain ⟨hno, hwl, hsep⟩ := hε.2 x₀ hx₀
  exact ⟨gin, m, η, ε₁, mlp₁, ε₂, mlp₂, ε, enc, hdepth, hdim, hη, hmlp₂, hx₀, hno, hwl, hsep⟩

end CorollaryModel

end Papers.arxiv_2412_17468
