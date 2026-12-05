module

/- Source paper attribution (adapted work):
   Adapted from: N. M. Markovich and M. Vaičiulis, "Investigation of triangle counts in graphs
   evolved by uniform clustering attachment", arXiv:2401.11548 (arXiv:2401.11548v1),
   https://arxiv.org/abs/2401.11548. Copyright (c) 2024 N. M. Markovich and M. Vaičiulis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   disclaimer of warranties). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_11548.StepProbability
public import Papers.arxiv_2401_11548.TrajectoryMeasure

/-!
# Generalized Pólya–Eggenberger Urn Model for Uniform Clustering Attachment

Formalization of Section 6 (`\label{sec4}`, Algorithm 1 `\label{alg:1}`) of `arXiv:2401.11548v1`:
1. Urn representation `UrnState` (`white = #(Ẽ_n ∩ E_n)` white balls,
   `black = #(Ẽ_n \ (Ẽ_n ∩ E_n))` black balls), active-vertex recovery `urnActiveVertexNat` and
   `urnActiveVertexReal`, and graph extraction `caUrnOfGraph` / `caUrnAt`.
2. Algorithm 1 transitions `caUrnStepWhite`, `caUrnStepBlack`, `caUrnStep`, and
   triangle-count readout `caUrnTriangleCount` / `caUrnTriangleCountReal`.
3. Exact commutation of `caUrnAt` with `caAppendStep` on active vertex pairs and one-step
   distributional equivalence `caUrnStepPMF_eq_map_caStepPMF` with `caStepPMF`.
4. Compiling counterexample `urn_subscript_typo_counterexample` to the `#Ẽ_{n+1}` subscript typo
   in Algorithm 1 (`CA-08.tex:845`) and verification of the Table 1 initial
   triangle counts `ĉ₁ = 1, 680, 20825` for `K₃`, `K₁₇`, and `K₅₁`.

## Main declarations

- `Papers.arxiv_2401_11548.UrnState`, `Papers.arxiv_2401_11548.UrnState.total`,
  `Papers.arxiv_2401_11548.urnActiveVertexNat`, `Papers.arxiv_2401_11548.urnActiveVertexReal`
- `Papers.arxiv_2401_11548.caUrnOfGraph`, `Papers.arxiv_2401_11548.caUrnAt`,
  `Papers.arxiv_2401_11548.caUrnStepWhite`, `Papers.arxiv_2401_11548.caUrnStepBlack`,
  `Papers.arxiv_2401_11548.caUrnStep`, `Papers.arxiv_2401_11548.caUrnTriangleCount`
- `Papers.arxiv_2401_11548.caUrnAt_caAppendStep_pair_of_adj`,
  `Papers.arxiv_2401_11548.caUrnAt_caAppendStep_pair_of_not_adj`,
  `Papers.arxiv_2401_11548.caUrnStepPMF_eq_map_caStepPMF`
- `Papers.arxiv_2401_11548.urn_subscript_typo_counterexample`,
  `Papers.arxiv_2401_11548.card_cliqueFinset_complete_three`,
  `Papers.arxiv_2401_11548.card_cliqueFinset_complete_seventeen`,
  `Papers.arxiv_2401_11548.card_cliqueFinset_complete_fiftyone`

## Source correspondence (`CA-08.tex`, `arXiv:2401.11548v1`)

- Section 6 (`\label{sec4}`, lines 794–818): `UrnState`, `urnActiveVertexNat`,
  `urnActiveVertexReal`, `caUrnOfGraph`, `caUrnAt`.
- Algorithm 1 (`\label{alg:1}`, lines 822–853): `caUrnStepWhite`, `caUrnStepBlack`, `caUrnStep`,
  `caUrnTriangleCount`, `caUrnAt_caAppendStep_pair_of_adj`,
  `caUrnAt_caAppendStep_pair_of_not_adj`, `caUrnStepPMF_eq_map_caStepPMF`.
- Table 1 (`\label{tab1}`, lines 889–916): `card_cliqueFinset_complete_three`,
  `card_cliqueFinset_complete_seventeen`, `card_cliqueFinset_complete_fiftyone`.

## Formalization Notes

- Algorithm 1 (`\label{alg:1}`, `CA-08.tex:845`): the update formula writes `#Ẽ_{n+1}` inside the
  square root on the right-hand side instead of `#Ẽ_n`; `urn_subscript_typo_counterexample`
  demonstrates on `K₃` that `#Ẽ_n` gives `6` whereas `#Ẽ_{n+1}` gives `7`.
-/

@[expose] public section

namespace Papers.arxiv_2401_11548

open Finset ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

private lemma two_mul_triangular_div_two (v : ℕ) : 2 * (v * (v - 1) / 2) = v * (v - 1) := by
  rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring, Nat.mul_div_right _ (by omega)]
  · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring, Nat.mul_div_right _ (by omega)]

section UrnDefinition

/-- State of the generalized Pólya–Eggenberger urn model for uniform clustering attachment,
encoding `white = #(Ẽ_n ∩ E_n)` white balls and `black = #(Ẽ_n \ (Ẽ_n ∩ E_n))` black balls. -/
@[ext]
structure UrnState where
  /-- Number of white balls `#(Ẽ_n ∩ E_n)` (connected pairs of active vertices). -/
  white : ℕ
  /-- Number of black balls `#(Ẽ_n \ (Ẽ_n ∩ E_n))` (disconnected pairs of active vertices). -/
  black : ℕ
deriving DecidableEq

/-- Total number of balls `white + black` (`#Ẽ_n`) in the urn. -/
def UrnState.total (u : UrnState) : ℕ := u.white + u.black

/-- Definitional unfolding of `UrnState.total`. -/
@[simp, grind =] lemma UrnState.total_def (u : UrnState) : u.total = u.white + u.black := rfl

/-- Exact integer recovery `(1 + Nat.sqrt (1 + 8 * u.total)) / 2` of `#Ṽ_n` from `#Ẽ_n`. -/
def urnActiveVertexNat (u : UrnState) : ℕ := (1 + Nat.sqrt (1 + 8 * u.total)) / 2

/-- Definitional unfolding of `urnActiveVertexNat`. -/
lemma urnActiveVertexNat_def (u : UrnState) :
    urnActiveVertexNat u = (1 + Nat.sqrt (1 + 8 * u.total)) / 2 := rfl

/-- Real-valued recovery `(1 / 2) * (1 + Real.sqrt (1 + 8 * u.total))` of `#Ṽ_n` from `#Ẽ_n`. -/
noncomputable def urnActiveVertexReal (u : UrnState) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * (u.total : ℝ)))

/-- Definitional unfolding of `urnActiveVertexReal`. -/
lemma urnActiveVertexReal_def (u : UrnState) :
    urnActiveVertexReal u = (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * (u.total : ℝ))) := rfl

/-- When `u.total = v * (v - 1) / 2` with `1 ≤ v`, `urnActiveVertexNat u` equals `v`. -/
theorem urnActiveVertexNat_eq_of_total {u : UrnState} {v : ℕ} (hv : 1 ≤ v)
    (htot : u.total = v * (v - 1) / 2) : urnActiveVertexNat u = v := by
  have hsq : 1 + 8 * u.total = (2 * v - 1) * (2 * v - 1) := by
    have hmul : 8 * (v * (v - 1) / 2) = 4 * (v * (v - 1)) := by
      have := two_mul_triangular_div_two v; omega
    rw [htot, hmul]
    rcases v with _ | _ | k
    · omega
    · simp
    · rw [show k + 1 + 1 - 1 = k + 1 by omega, show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega]; ring
  rw [urnActiveVertexNat_def, hsq, Nat.sqrt_eq]; omega

/-- When `u.total = v * (v - 1) / 2` with `1 ≤ v`, `urnActiveVertexReal u` equals `(v : ℝ)`. -/
theorem urnActiveVertexReal_eq_of_total {u : UrnState} {v : ℕ} (hv : 1 ≤ v)
    (htot : u.total = v * (v - 1) / 2) : urnActiveVertexReal u = (v : ℝ) := by
  rw [urnActiveVertexReal_def, htot, half_one_add_sqrt_active_edges hv]

/-- Both integer and real active-vertex recoveries agree when `u.total = v * (v - 1) / 2`. -/
theorem urnActiveVertexReal_eq_nat {u : UrnState} {v : ℕ} (hv : 1 ≤ v)
    (htot : u.total = v * (v - 1) / 2) :
    urnActiveVertexReal u = (urnActiveVertexNat u : ℝ) := by
  rw [urnActiveVertexReal_eq_of_total hv htot, urnActiveVertexNat_eq_of_total hv htot]

/-- Extract `(white, black)` urn counts from a finite graph `G` under `uniformAttachmentFun`. -/
noncomputable def caUrnOfGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : UrnState where
  white := (completeEdgeFinset (activeVertexFinset G uniformAttachmentFun) ∩ G.edgeFinset).card
  black := (completeEdgeFinset (activeVertexFinset G uniformAttachmentFun) \ G.edgeFinset).card

/-- Extract `(white, black)` urn counts from `G : SimpleGraph (V₀ ⊕ ℕ)` at step `n`. -/
noncomputable def caUrnAt {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] : UrnState where
  white := (caActiveCompleteEdges V₀ uniformAttachmentFun n G ∩
    supportedEdgeFinset (caVertexFinset V₀ n) G).card
  black := (caActiveCompleteEdges V₀ uniformAttachmentFun n G \
    supportedEdgeFinset (caVertexFinset V₀ n) G).card

/-- Total urn ball count `(caUrnAt n G).total` equals `#Ẽ_n`. -/
theorem total_caUrnAt {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj] :
    (caUrnAt n G).total = (caActiveCompleteEdges V₀ uniformAttachmentFun n G).card := by
  simp only [UrnState.total_def, caUrnAt]
  exact Finset.card_inter_add_card_sdiff _ _

/-- At `n = 1`, `caUrnAt 1 (liftInitialGraph G₁)` equals `caUrnOfGraph G₁`. -/
theorem caUrnAt_liftInitialGraph {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj] :
    caUrnAt 1 (liftInitialGraph G₁) = caUrnOfGraph G₁ := by
  ext
  · exact card_inter_caActiveCompleteEdges_liftInitialGraph G₁ uniformAttachmentFun
  · have htot1 := total_caUrnAt 1 (liftInitialGraph G₁)
    rw [caActiveCompleteEdges_def, caActiveVertices_liftInitialGraph,
      show completeEdgeFinset ((activeVertexFinset G₁ uniformAttachmentFun).map
        Function.Embedding.inl) = (completeEdgeFinset
          (activeVertexFinset G₁ uniformAttachmentFun)).map
          Function.Embedding.inl.sym2Map by
        ext e; induction e using Sym2.ind with | _ a b =>
          simp only [mk_mem_completeEdgeFinset, Finset.mem_map, Function.Embedding.inl_apply,
            Function.Embedding.sym2Map_apply]
          refine ⟨fun ⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩, hab⟩ ↦
            ⟨s(x, y), mk_mem_completeEdgeFinset.mpr ⟨hx, hy,
              fun h ↦ hab (by simp [← hxa, ← hyb, h])⟩, by simp [hxa, hyb]⟩, ?_⟩
          rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ x y =>
            obtain ⟨hx, hy, hxy⟩ := mk_mem_completeEdgeFinset.mp he'
            rcases Sym2.eq_iff.mp (by simpa using heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, by simp [hxy]⟩
            · exact ⟨⟨y, hy, rfl⟩, ⟨x, hx, rfl⟩, by simp [hxy.symm]⟩,
      Finset.card_map] at htot1
    have hw1 := card_inter_caActiveCompleteEdges_liftInitialGraph G₁ uniformAttachmentFun
    have htot0 : (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩
        G₁.edgeFinset).card +
        (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) \
        G₁.edgeFinset).card =
        (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun)).card :=
      Finset.card_inter_add_card_sdiff _ _
    simp only [UrnState.total_def, caUrnAt, caUrnOfGraph] at htot1 ⊢
    omega

end UrnDefinition

section AlgorithmOne

/-- Urn transition when a white ball (`ξ ≤ u.white`) is drawn: add `2` white balls and
`urnActiveVertexNat u - 2` black balls (`#Ṽ_n` balls in total, since `2 + (#Ṽ_n - 2) = #Ṽ_n`). -/
def caUrnStepWhite (u : UrnState) : UrnState where
  white := u.white + 2
  black := u.black + (urnActiveVertexNat u - 2)

/-- Urn transition when a black ball (`u.white < ξ`) is drawn: urn contents are unchanged. -/
def caUrnStepBlack (u : UrnState) : UrnState := u

/-- Algorithm 1 one-step urn update for variate `ξ ∈ {1, ..., u.total}`. -/
def caUrnStep (u : UrnState) (ξ : ℕ) : UrnState :=
  if ξ ≤ u.white then caUrnStepWhite u else caUrnStepBlack u

/-- Definitional unfolding of `caUrnStep`. -/
lemma caUrnStep_def (u : UrnState) (ξ : ℕ) :
    caUrnStep u ξ = if ξ ≤ u.white then caUrnStepWhite u else caUrnStepBlack u := rfl

/-- Drawing a white ball strictly increases the white ball count
(`caUrnStepWhite u ≠ caUrnStepBlack u`). -/
theorem caUrnStepWhite_ne_caUrnStepBlack (u : UrnState) :
    caUrnStepWhite u ≠ caUrnStepBlack u := by
  intro h
  have hw := congrArg UrnState.white h
  simp only [caUrnStepWhite, caUrnStepBlack] at hw
  omega

/-- Total balls after `caUrnStepWhite` when `u.total = v * (v - 1) / 2` and `2 ≤ v`. -/
theorem total_caUrnStepWhite {u : UrnState} {v : ℕ} (hv : 2 ≤ v)
    (htot : u.total = v * (v - 1) / 2) :
    (caUrnStepWhite u).total = (v + 1) * v / 2 := by
  simp only [UrnState.total_def, caUrnStepWhite]
  rw [urnActiveVertexNat_eq_of_total (by omega) htot,
    show (v + 1) * v = (v + 1) * (v + 1 - 1) by simp]
  have h1 : u.white + u.black = v * (v - 1) / 2 := htot
  have h4 : (v + 1) * (v + 1 - 1) = v * (v - 1) + 2 * v := by
    cases v with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have h5 : (v + 1) * (v + 1 - 1) / 2 = v * (v - 1) / 2 + v := by
    rw [h4]; omega
  calc u.white + 2 + (u.black + (v - 2)) = u.white + u.black + v := by omega
    _ = v * (v - 1) / 2 + v := by rw [h1]
    _ = (v + 1) * (v + 1 - 1) / 2 := h5.symm

/-- Triangle count readout `Δ₁ + #Ṽ_n - #Ṽ₁` from the urn state. -/
def caUrnTriangleCount (Δ₁ v₁ : ℕ) (u : UrnState) : ℕ :=
  Δ₁ + urnActiveVertexNat u - v₁

/-- Real-valued triangle count formula `Δ₁ - #Ṽ₁ + (1 / 2) * (1 + √(1 + 8 #Ẽ_n))`. -/
noncomputable def caUrnTriangleCountReal (Δ₁ v₁ : ℕ) (u : UrnState) : ℝ :=
  (Δ₁ : ℝ) - (v₁ : ℝ) + urnActiveVertexReal u

/-- Agreement between integer and real urn triangle count readouts on valid states. -/
theorem caUrnTriangleCountReal_eq_nat {Δ₁ v₁ : ℕ} {u : UrnState} {v : ℕ} (hv : 1 ≤ v)
    (hv1 : v₁ ≤ Δ₁ + v) (htot : u.total = v * (v - 1) / 2) :
    caUrnTriangleCountReal Δ₁ v₁ u = (caUrnTriangleCount Δ₁ v₁ u : ℝ) := by
  rw [caUrnTriangleCountReal, urnActiveVertexReal_eq_of_total hv htot, caUrnTriangleCount,
    urnActiveVertexNat_eq_of_total hv htot, Nat.cast_sub hv1, Nat.cast_add]
  ring

section GraphCommutation
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

/-- Appending a new vertex to two adjacent active vertices commutes with `caUrnStepWhite`. -/
theorem caUrnAt_caAppendStep_pair_of_adj {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    [DecidableRel G.Adj] (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ}
    (huv : u ≠ v) (hu : u ∈ caActiveVertices V₀ uniformAttachmentFun n G)
    (hv : v ∈ caActiveVertices V₀ uniformAttachmentFun n G) (hadj : G.Adj u v) :
    caUrnAt (n + 1) (caAppendStep n G {u, v}) = caUrnStepWhite (caUrnAt n G) := by
  have hf := isZeroAtZeroPosOnIoc_uniformAttachmentFun
  have hv1 : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun n G).card :=
    Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
  have htot : (caUrnAt n G).total = (caActiveVertices V₀ uniformAttachmentFun n G).card *
      ((caActiveVertices V₀ uniformAttachmentFun n G).card - 1) / 2 := by
    rw [total_caUrnAt, caActiveCompleteEdges_def, card_completeEdgeFinset]
  have hw' := card_inter_caActiveCompleteEdges_caAppendStep_pair_of_adj hf hn hG huv hu hv hadj
  have htot' := total_caUrnAt (n + 1) (caAppendStep n G {u, v})
  have hnotMem : Sum.inr (n - 1) ∉ caActiveVertices V₀ uniformAttachmentFun n G := fun hm ↦
    inr_pred_notMem_caVertexFinset V₀ n (caActiveVertices_subset_caVertexFinset V₀ _ n G hm)
  rw [caActiveCompleteEdges_def,
    caActiveVertices_caAppendStep_pair_of_adj hf hn hG huv hu hv hadj,
    card_completeEdgeFinset, Finset.card_insert_of_notMem hnotMem, Nat.add_sub_cancel] at htot'
  have htotW := total_caUrnStepWhite hv1 htot
  ext
  · exact hw'
  · simp only [UrnState.total_def, caUrnAt, caUrnStepWhite] at htot' htotW hw' ⊢
    omega

/-- Appending a new vertex to two non-adjacent active vertices commutes with `caUrnStepBlack`. -/
theorem caUrnAt_caAppendStep_pair_of_not_adj {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (V₀ ⊕ ℕ)}
    [DecidableRel G.Adj] (hG : IsSupportedOn (caVertexFinset V₀ n) G) {u v : V₀ ⊕ ℕ}
    (huv : u ≠ v) (hu : u ∈ caActiveVertices V₀ uniformAttachmentFun n G)
    (hv : v ∈ caActiveVertices V₀ uniformAttachmentFun n G) (hnadj : ¬ G.Adj u v) :
    caUrnAt (n + 1) (caAppendStep n G {u, v}) = caUrnStepBlack (caUrnAt n G) := by
  have hf := isZeroAtZeroPosOnIoc_uniformAttachmentFun
  have hw' := inter_caActiveCompleteEdges_caAppendStep_pair_of_not_adj hf hn hG huv hu hv hnadj
  have htot' := total_caUrnAt (n + 1) (caAppendStep n G {u, v})
  rw [caActiveCompleteEdges_caAppendStep_pair_of_not_adj hf hn hG huv hu hv hnadj] at htot'
  have htot0 := total_caUrnAt n G
  ext
  · exact congrArg Finset.card hw'
  · simp only [UrnState.total_def, caUrnAt, caUrnStepBlack] at htot' htot0 ⊢
    have hw_eq : (caActiveCompleteEdges V₀ uniformAttachmentFun (n + 1)
        (caAppendStep n G {u, v}) ∩
        supportedEdgeFinset (caVertexFinset V₀ (n + 1)) (caAppendStep n G {u, v})).card =
        (caActiveCompleteEdges V₀ uniformAttachmentFun n G ∩
        supportedEdgeFinset (caVertexFinset V₀ n) G).card := congrArg Finset.card hw'
    omega

/-- Uniform one-step `PMF` on `UrnState` induced by Algorithm 1. -/
noncomputable def caUrnStepPMF (u : UrnState) (hu : 0 < u.total) : PMF UrnState := by
  classical
  have hsum : ∑ _ : ↥(Finset.Icc 1 u.total), (u.total : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hu.ne')
        (ENNReal.natCast_ne_top _)]
  exact (PMF.ofFintype (fun _ : ↥(Finset.Icc 1 u.total) ↦ (u.total : ℝ≥0∞)⁻¹) hsum).map
    fun ξ ↦ caUrnStep u ξ.1

/-- Pointwise evaluation of `caUrnStepPMF` on `caUrnStepWhite u` and `caUrnStepBlack u`. -/
theorem caUrnStepPMF_apply (u : UrnState) (hu : 0 < u.total) (hw : u.white ≤ u.total)
    (y : UrnState) :
    caUrnStepPMF u hu y =
      (if y = caUrnStepWhite u then ENNReal.ofReal ((u.white : ℝ) / (u.total : ℝ)) else 0) +
      (if y = caUrnStepBlack u then ENNReal.ofReal ((u.black : ℝ) / (u.total : ℝ)) else 0) := by
  let q : PMF ↥(Finset.Icc 1 u.total) :=
    PMF.ofFintype (fun _ : ↥(Finset.Icc 1 u.total) ↦ (u.total : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hu.ne')
          (ENNReal.natCast_ne_top _)])
  have hq : ∀ ξ : ↥(Finset.Icc 1 u.total), q ξ = (u.total : ℝ≥0∞)⁻¹ := fun _ ↦
    PMF.ofFintype_apply _ _
  have hmap : caUrnStepPMF u hu = q.map (fun ξ ↦ caUrnStep u ξ.1) := by
    simp only [caUrnStepPMF, q]
  rw [hmap, PMF.map_apply, tsum_fintype]
  simp_rw [hq]
  have hcard : Fintype.card ↥(Finset.Icc 1 u.total) = u.total := by
    rw [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]
  have hterm : ∀ ξ : ↥(Finset.Icc 1 u.total),
      (if y = caUrnStep u ξ.1 then (u.total : ℝ≥0∞)⁻¹ else 0) =
      (if ξ.1 ≤ u.white ∧ y = caUrnStepWhite u then (u.total : ℝ≥0∞)⁻¹ else 0) +
      (if ¬ ξ.1 ≤ u.white ∧ y = caUrnStepBlack u then (u.total : ℝ≥0∞)⁻¹ else 0) := fun ξ ↦ by
    by_cases hξ : ξ.1 ≤ u.white <;> simp [caUrnStep_def, hξ]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hw_count : ((Finset.univ.filter fun ξ : ↥(Finset.Icc 1 u.total) ↦
      ξ.1 ≤ u.white).card) = u.white := by
    have himg : (Finset.univ.filter fun ξ : ↥(Finset.Icc 1 u.total) ↦
        ξ.1 ≤ u.white).image Subtype.val = Finset.Icc 1 u.white := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, Finset.mem_Icc]
      exact ⟨fun ⟨_, ⟨h1, _⟩, h3, rfl⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h3⟩ ↦ ⟨x, ⟨h1, h3.trans hw⟩, h3, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, Nat.card_Icc]; omega
  have hb_count : ((Finset.univ.filter fun ξ : ↥(Finset.Icc 1 u.total) ↦
      ¬ ξ.1 ≤ u.white).card) = u.black := by
    rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
      hw_count]
    have htot := u.total_def; omega
  have h1 : (∑ ξ : ↥(Finset.Icc 1 u.total),
      if ξ.1 ≤ u.white ∧ y = caUrnStepWhite u then (u.total : ℝ≥0∞)⁻¹ else 0) =
      if y = caUrnStepWhite u then ENNReal.ofReal ((u.white : ℝ) / (u.total : ℝ)) else 0 := by
    by_cases hy : y = caUrnStepWhite u
    · simp only [hy, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, hw_count, nsmul_eq_mul,
        div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hu), ENNReal.ofReal_natCast]
    · simp [hy]
  have h2 : (∑ ξ : ↥(Finset.Icc 1 u.total),
      if ¬ ξ.1 ≤ u.white ∧ y = caUrnStepBlack u then (u.total : ℝ≥0∞)⁻¹ else 0) =
      if y = caUrnStepBlack u then ENNReal.ofReal ((u.black : ℝ) / (u.total : ℝ)) else 0 := by
    by_cases hy : y = caUrnStepBlack u
    · simp only [hy, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, hb_count, nsmul_eq_mul,
        div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hu), ENNReal.ofReal_natCast]
    · simp [hy]
  rw [h1, h2]

/-- One-step distributional equivalence between Algorithm 1 (`caUrnStepPMF`) and the CA graph
transition (`caStepPMF`) projected via `caUrnAt`. -/
theorem caUrnStepPMF_eq_map_caStepPMF {k : ℕ} (g : CAGraphState V₀ k) [DecidableRel g.1.Adj]
    (hact : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1).card) :
    (caStepPMF V₀ uniformAttachmentFun 0 2 k g).map
      (fun g' ↦ by classical exact caUrnAt (k + 2) g'.1) =
      caUrnStepPMF (caUrnAt (k + 1) g.1) (by
        rw [total_caUrnAt, caActiveCompleteEdges_def, card_completeEdgeFinset]
        set c := (caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1).card
        have := two_mul_triangular_div_two c
        have hc1 : 1 ≤ c - 1 := by omega
        have : 2 ≤ c * (c - 1) := Nat.mul_le_mul hact hc1
        omega) := by
  classical
  set A := caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1
  set u := caUrnAt (k + 1) g.1
  have hu_tot : u.total = A.card * (A.card - 1) / 2 := by
    rw [total_caUrnAt, caActiveCompleteEdges_def, card_completeEdgeFinset]
  have hu_pos : 0 < u.total := by
    rw [hu_tot]; have := two_mul_triangular_div_two A.card
    have hA1 : 1 ≤ A.card - 1 := by omega
    have : 2 ≤ A.card * (A.card - 1) := Nat.mul_le_mul hact hA1; omega
  have hw_le : u.white ≤ u.total := by simp [u, UrnState.total_def]
  have hf := isZeroAtZeroPosOnIoc_uniformAttachmentFun
  have hunif_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformAttachmentFun x := fun x _ ↦ by
    rw [uniformAttachmentFun_def]; split_ifs <;> norm_num
  have hfeas : (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformAttachmentFun x) ∧ (0 : ℝ) ≤ 0 ∧ 0 < (2 : ℕ) ∧
      2 ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
        0 < caNodeWeight (V₀ := V₀) uniformAttachmentFun 0 (k + 1) g.1 i).card :=
    ⟨hunif_nn, le_rfl, by decide,
      hact.trans (card_active_le_card_filter_pos_caNodeWeight hunif_nn le_rfl _ _)⟩
  set p := successiveSamplePMF hfeas.1 hfeas.2.1 (k + 1) g.1 hfeas.2.2.1 hfeas.2.2.2
  have hstep : caStepPMF V₀ uniformAttachmentFun 0 2 k g = p.map (caStepOfSample k g) := by
    rw [caStepPMF_def]; split_ifs with hc
    · congr 2
    · exfalso; apply hc; refine ⟨hunif_nn, le_rfl, by decide, ?_⟩
      convert hfeas.2.2.2 using 2; ext i
      simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      exact iff_of_eq
        (congrArg (fun d ↦ 0 < @caNodeWeight _ _ _ uniformAttachmentFun 0 (k + 1) g.1 d i)
          (Subsingleton.elim _ _))
  ext y
  rw [caUrnStepPMF_apply u hu_pos hw_le y, PMF.map_apply, hstep]
  simp_rw [PMF.map_apply]
  have h_assoc : (∑' a : CAGraphState V₀ (k + 1),
      if y = caUrnAt (k + 2) a.1 then
        (∑' t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)), if a = caStepOfSample k g t then p t else 0)
      else 0) =
      ∑ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
        if y = caUrnAt (k + 2) (caStepOfSample k g t).1 then p t else 0 := by
    have h1 : ∀ a : CAGraphState V₀ (k + 1),
        (if y = caUrnAt (k + 2) a.1 then
          (∑' t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)), if a = caStepOfSample k g t then p t else 0)
        else 0) =
        ∑' t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
          if a = caStepOfSample k g t then
            (if y = caUrnAt (k + 2) a.1 then p t else 0)
          else 0 := fun a ↦ by
      by_cases hy : y = caUrnAt (k + 2) a.1
      · simp [hy]
      · simp [hy]
    simp_rw [h1]
    rw [tsum_comm]
    have h2 : ∀ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
        (∑' a : CAGraphState V₀ (k + 1),
          if a = caStepOfSample k g t then
            (if y = caUrnAt (k + 2) a.1 then p t else 0)
          else 0) =
        if y = caUrnAt (k + 2) (caStepOfSample k g t).1 then p t else 0 := fun t ↦
      tsum_ite_eq (caStepOfSample k g t) fun a ↦ if y = caUrnAt (k + 2) a.1 then p t else 0
    simp_rw [h2, tsum_fintype]
  trans (∑ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
      if y = caUrnAt (k + 2) (caStepOfSample k g t).1 then p t else 0)
  · convert h_assoc
  let good (t : Fin 2 → ↥(caVertexFinset V₀ (k + 1))) : Prop :=
    t 0 ≠ t 1 ∧ (t 0).1 ∈ A ∧ (t 1).1 ∈ A
  have h_weight : ∀ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
      p t = if good t then ENNReal.ofReal ((1 : ℝ) / (2 * (u.total : ℝ))) else 0 := fun t ↦ by
    dsimp only [p]
    rw [successiveSamplePMF_apply, successiveSampleWeight_def]
    have hinj : Function.Injective (fun r : Fin 2 ↦ (t r).1) ↔ t 0 ≠ t 1 := by
      refine ⟨fun h h01 ↦ by have := h (congrArg Subtype.val h01); exact absurd this (by decide),
        fun h01 i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all
    by_cases hgood : good t
    · obtain ⟨hne, h0A, h1A⟩ := hgood
      have hgood' : good t := ⟨hne, h0A, h1A⟩
      have hinj' : Function.Injective (fun r : Fin 2 ↦ (t r).1) := hinj.mpr hne
      have hcond : Function.Injective (fun r : Fin 2 ↦ (t r).1) ∧
          ∀ r : Fin 2, (t r).1 ∈ caVertexFinset V₀ (k + 1) := ⟨hinj', fun r ↦ (t r).2⟩
      rw [ite_eq_left hgood', ite_eq_left hcond, Fin.prod_univ_two]
      have h0_filter : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by decide
      have h1_filter : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
      simp only [h0_filter, h1_filter, Finset.sum_empty, Finset.sum_singleton, sub_zero, div_one,
        caNodeWeight_uniform_zero, A, h0A, h1A, ↓reduceIte]
      have hA_ge3 : 3 ≤ A.card := by
        have heq := congrArg Finset.card
          (caActiveVertices_def V₀ uniformAttachmentFun (k + 1) g.1)
        rw [Finset.card_map] at heq
        have hact' : 2 ≤ (activeVertexFinset (induceFinset g.1 (caVertexFinset V₀ (k + 1)))
            uniformAttachmentFun).card := by dsimp only [A] at hact; omega
        have h3 := three_le_card_activeVertexFinset_of_two_le
          (induceFinset g.1 (caVertexFinset V₀ (k + 1))) hf hact'
        dsimp only [A]; omega
      have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
      have hA1_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_ge3
        linarith
      have htot_real : (u.total : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 := by
        have h2 : (2 : ℝ) * (u.total : ℝ) = ((A.card * (A.card - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by have := two_mul_triangular_div_two A.card; omega :
            2 * u.total = A.card * (A.card - 1))
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one] at h2; linarith
      congr 1; rw [htot_real]; dsimp only [A]; field_simp
    · have hnot : ¬ (Function.Injective (fun r : Fin 2 ↦ (t r).1) ∧
          ∀ r : Fin 2, (t r).1 ∈ caVertexFinset V₀ (k + 1)) ∨
          (∏ r : Fin 2, caNodeWeight (V₀ := V₀) uniformAttachmentFun 0 (k + 1) g.1 (t r).1 /
            (1 - ∑ s ∈ Finset.univ.filter (· < r),
              caNodeWeight (V₀ := V₀) uniformAttachmentFun 0 (k + 1) g.1 (t s).1)) = 0 := by
        by_cases hne : t 0 ≠ t 1
        · right; rw [Fin.prod_univ_two]
          have h0_filter : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by decide
          rw [h0_filter, Finset.sum_empty, sub_zero, div_one]
          by_cases h0A : (t 0).1 ∈ A
          · have h1A : (t 1).1 ∉ A := fun h1A ↦ hgood ⟨hne, h0A, h1A⟩
            simp only [caNodeWeight_uniform_zero, A, h1A, ↓reduceIte, zero_div, mul_zero]
          · simp only [caNodeWeight_uniform_zero, A, h0A, ↓reduceIte, zero_mul]
        · left; intro h; exact hne (hinj.mp h.1)
      rcases hnot with h1 | h2
      · simp only [h1, hgood, ↓reduceIte, ENNReal.ofReal_zero]
      · simp only [ite_eq_right_iff.mpr (fun _ ↦ h2), hgood, ↓reduceIte, ENNReal.ofReal_zero]
  simp_rw [h_weight]
  have h_image : ∀ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
      (Finset.univ.image fun r : Fin 2 ↦ (t r).1) = {(t 0).1, (t 1).1} := fun t ↦ by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  have h_urn_congr : ∀ (G : SimpleGraph (V₀ ⊕ ℕ)) (i1 i2 : DecidableRel G.Adj),
      @caUrnAt V₀ _ _ (k + 2) G i1 = @caUrnAt V₀ _ _ (k + 2) G i2 := fun G i1 i2 ↦
    congrArg (fun d ↦ @caUrnAt V₀ _ _ (k + 2) G d) (Subsingleton.elim i1 i2)
  have h_urn_good : ∀ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)), good t →
      caUrnAt (k + 2) (caStepOfSample k g t).1 =
        if g.1.Adj (t 0).1 (t 1).1 then caUrnStepWhite u else caUrnStepBlack u :=
    fun t ⟨hne, h0A, h1A⟩ ↦ by
      rw [caStepOfSample_coe, h_image]
      have hne' : (t 0).1 ≠ (t 1).1 := fun h ↦ hne (Subtype.ext h)
      by_cases hadj : g.1.Adj (t 0).1 (t 1).1
      · simp only [hadj, ↓reduceIte]
        exact (h_urn_congr _ _ _).trans
          (caUrnAt_caAppendStep_pair_of_adj (Nat.succ_pos k) g.2 hne' h0A h1A hadj)
      · simp only [hadj, ↓reduceIte]
        exact (h_urn_congr _ _ _).trans
          (caUrnAt_caAppendStep_pair_of_not_adj (Nat.succ_pos k) g.2 hne' h0A h1A hadj)
  let pairOf (t : Fin 2 → ↥(caVertexFinset V₀ (k + 1))) : Sym2 (V₀ ⊕ ℕ) := s((t 0).1, (t 1).1)
  have h_white_card : (Finset.univ.filter fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
      good t ∧ g.1.Adj (t 0).1 (t 1).1).card = 2 * u.white := by
    let W := caActiveCompleteEdges V₀ uniformAttachmentFun (k + 1) g.1 ∩
      supportedEdgeFinset (caVertexFinset V₀ (k + 1)) g.1
    have hmaps : ∀ t ∈ Finset.univ.filter (fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
        good t ∧ g.1.Adj (t 0).1 (t 1).1), pairOf t ∈ W := fun t ht ↦ by
      obtain ⟨⟨hne, h0A, h1A⟩, hadj⟩ := (Finset.mem_filter.mp ht).2
      refine Finset.mem_inter.mpr ⟨mk_mem_completeEdgeFinset.mpr
        ⟨h0A, h1A, fun h ↦ hne (Subtype.ext h)⟩,
        mk_mem_supportedEdgeFinset.mpr ⟨(t 0).2, (t 1).2, hadj⟩⟩
    have hfiber : ∀ e ∈ W, ((Finset.univ.filter fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
        good t ∧ g.1.Adj (t 0).1 (t 1).1).filter fun t ↦ pairOf t = e).card = 2 := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        obtain ⟨hE, hG⟩ := Finset.mem_inter.mp he
        obtain ⟨haA, hbA, hab⟩ := mk_mem_completeEdgeFinset.mp hE
        obtain ⟨haV, hbV, hadj⟩ := mk_mem_supportedEdgeFinset.mp hG
        let ta : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) := ![⟨a, haV⟩, ⟨b, hbV⟩]
        let tb : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) := ![⟨b, hbV⟩, ⟨a, haV⟩]
        have htab : ta ≠ tb := fun h ↦ hab (congrArg Subtype.val (congrFun h 0))
        have hset : ((Finset.univ.filter fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
            good t ∧ g.1.Adj (t 0).1 (t 1).1).filter fun t ↦ pairOf t = s(a, b)) = {ta, tb} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, pairOf, Sym2.eq_iff]
          refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · left; ext i; fin_cases i <;> simp [ta, h0, h1]
            · right; ext i; fin_cases i <;> simp [tb, h0, h1]
          · rcases h with rfl | rfl
            · exact ⟨⟨⟨fun h ↦ hab (congrArg Subtype.val h), haA, hbA⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨fun h ↦ hab (congrArg Subtype.val h).symm, hbA, haA⟩, hadj.symm⟩,
                Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair htab]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]; rfl
  have h_black_card : (Finset.univ.filter fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
      good t ∧ ¬ g.1.Adj (t 0).1 (t 1).1).card = 2 * u.black := by
    let B := caActiveCompleteEdges V₀ uniformAttachmentFun (k + 1) g.1 \
      supportedEdgeFinset (caVertexFinset V₀ (k + 1)) g.1
    have hmaps : ∀ t ∈ Finset.univ.filter (fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
        good t ∧ ¬ g.1.Adj (t 0).1 (t 1).1), pairOf t ∈ B := fun t ht ↦ by
      obtain ⟨⟨hne, h0A, h1A⟩, hnadj⟩ := (Finset.mem_filter.mp ht).2
      refine Finset.mem_sdiff.mpr ⟨mk_mem_completeEdgeFinset.mpr
        ⟨h0A, h1A, fun h ↦ hne (Subtype.ext h)⟩, fun hG ↦
        hnadj (mk_mem_supportedEdgeFinset.mp hG).2.2⟩
    have hfiber : ∀ e ∈ B, ((Finset.univ.filter fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
        good t ∧ ¬ g.1.Adj (t 0).1 (t 1).1).filter fun t ↦ pairOf t = e).card = 2 := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        obtain ⟨hE, hnG⟩ := Finset.mem_sdiff.mp he
        obtain ⟨haA, hbA, hab⟩ := mk_mem_completeEdgeFinset.mp hE
        have haV := caActiveVertices_subset_caVertexFinset V₀ uniformAttachmentFun (k + 1) g.1 haA
        have hbV := caActiveVertices_subset_caVertexFinset V₀ uniformAttachmentFun (k + 1) g.1 hbA
        have hnadj : ¬ g.1.Adj a b := fun hadj ↦
          hnG (mk_mem_supportedEdgeFinset.mpr ⟨haV, hbV, hadj⟩)
        let ta : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) := ![⟨a, haV⟩, ⟨b, hbV⟩]
        let tb : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) := ![⟨b, hbV⟩, ⟨a, haV⟩]
        have htab : ta ≠ tb := fun h ↦ hab (congrArg Subtype.val (congrFun h 0))
        have hset : ((Finset.univ.filter fun t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)) ↦
            good t ∧ ¬ g.1.Adj (t 0).1 (t 1).1).filter fun t ↦ pairOf t = s(a, b)) = {ta, tb} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, pairOf, Sym2.eq_iff]
          refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · left; ext i; fin_cases i <;> simp [ta, h0, h1]
            · right; ext i; fin_cases i <;> simp [tb, h0, h1]
          · rcases h with rfl | rfl
            · exact ⟨⟨⟨fun h ↦ hab (congrArg Subtype.val h), haA, hbA⟩, hnadj⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨fun h ↦ hab (congrArg Subtype.val h).symm, hbA, haA⟩,
                fun h ↦ hnadj h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair htab]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]; rfl
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 : ℝ) / (2 * (u.total : ℝ)))
  have hterm' : ∀ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
      (if y = caUrnAt (k + 2) (caStepOfSample k g t).1 then
        if good t then c else 0 else 0) =
      (if (good t ∧ g.1.Adj (t 0).1 (t 1).1) ∧ y = caUrnStepWhite u then c else 0) +
      (if (good t ∧ ¬ g.1.Adj (t 0).1 (t 1).1) ∧ y = caUrnStepBlack u then c else 0) := fun t ↦ by
    by_cases hgt : good t
    · rw [h_urn_good t hgt]
      by_cases hadj : g.1.Adj (t 0).1 (t 1).1 <;> simp [hgt, hadj]
    · simp [hgt]
  rw [Finset.sum_congr rfl (fun t _ ↦ by convert hterm' t), Finset.sum_add_distrib]
  have h_sum_w : (∑ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
      if (good t ∧ g.1.Adj (t 0).1 (t 1).1) ∧ y = caUrnStepWhite u then c else 0) =
      if y = caUrnStepWhite u then ENNReal.ofReal ((u.white : ℝ) / (u.total : ℝ)) else 0 := by
    by_cases hy : y = caUrnStepWhite u
    · simp only [hy, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, h_white_card, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast (2 * u.white), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; have : (0 : ℝ) < (u.total : ℝ) := Nat.cast_pos.mpr hu_pos; field_simp
    · simp [hy]
  have h_sum_b : (∑ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
      if (good t ∧ ¬ g.1.Adj (t 0).1 (t 1).1) ∧ y = caUrnStepBlack u then c else 0) =
      if y = caUrnStepBlack u then ENNReal.ofReal ((u.black : ℝ) / (u.total : ℝ)) else 0 := by
    by_cases hy : y = caUrnStepBlack u
    · simp only [hy, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, h_black_card, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast (2 * u.black), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; have : (0 : ℝ) < (u.total : ℝ) := Nat.cast_pos.mpr hu_pos; field_simp
    · simp [hy]
  rw [h_sum_w, h_sum_b]

end GraphCommutation

end AlgorithmOne

section ErratumAndTableOne

/-- Counterexample on `K₃` (`#Ẽ₁ = 3`, `#Ẽ₂ = 6`) showing that the Algorithm 1 update formula
(`CA-08.tex:845`) has a subscript typo `#Ẽ_{n+1}` inside the square root: evaluating with
`#Ẽ₁ = 3` gives `6`, whereas evaluating with `#Ẽ₂ = 6` gives `7 ≠ 6`. -/
theorem urn_subscript_typo_counterexample :
    (3 : ℝ) + (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * 3)) = 6 ∧
    (3 : ℝ) + (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * 6)) = 7 ∧
    ((3 : ℝ) + (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * 3))) ≠
      (3 : ℝ) + (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * 6)) := by
  have h1 : (1 + 8 * (3 : ℝ)) = 5 ^ 2 := by norm_num
  have h2 : (1 + 8 * (6 : ℝ)) = 7 ^ 2 := by norm_num
  rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num

private lemma card_cliqueFinset_top (n k : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).cliqueFinset k).card = Nat.choose n k := by
  have heq : (⊤ : SimpleGraph (Fin n)).cliqueFinset k = Finset.univ.powersetCard k := by
    ext s; simp [mem_cliqueFinset_iff, isNClique_iff, IsClique]
  rw [heq, Finset.card_powersetCard]; simp

/-- Table 1 initial triangle count `ĉ₁ = 1` for `G_{1,1} = K₃`. -/
theorem card_cliqueFinset_complete_three :
    ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3).card = 1 := by
  rw [card_cliqueFinset_top]; decide

/-- Table 1 initial triangle count `ĉ₁ = 680` for `G_{1,2} = K₁₇`. -/
theorem card_cliqueFinset_complete_seventeen :
    ((⊤ : SimpleGraph (Fin 17)).cliqueFinset 3).card = 680 := by
  rw [card_cliqueFinset_top]; decide

/-- Table 1 initial triangle count `ĉ₁ = 20825` for `G_{1,3} = K₅₁`. -/
theorem card_cliqueFinset_complete_fiftyone :
    ((⊤ : SimpleGraph (Fin 51)).cliqueFinset 3).card = 20825 := by
  rw [card_cliqueFinset_top]; decide

end ErratumAndTableOne

end Papers.arxiv_2401_11548
