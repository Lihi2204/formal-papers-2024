module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.ReLUNetworks
public import PaperLib.Analysis.SpecialFunctions.LogSumExpActivation.Activations

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Layer ReLU Networks, Metric-Jump Thresholds, and Leaky ReLU

This module formalizes multi-layer piecewise affine ReLU network partitions, within-piece
bidirectional fiber equivalences, the constant-chamber metric-jump threshold
(`al:SIMECnD_modified`), leaky ReLU hyperplane invariance
(`prop:relu_network_equivalence_classes`), and the Section 6.1 2D and 3D ReLU witnesses of
Alessandro Benfenati and Alessio Marta, "A singular Riemannian Geometry Approach to Deep Neural
Networks III. Piecewise Differentiable Layers and Random Walks on $n$-dimensional Classes"
(`arXiv:2404.06104`), directly on `Manifold.SingularRiemannianMetric` under standard Lean axioms.

## Main declarations

- `ReLUPiece.isOpen_region`, `ReLUPiece.convex_region`, `ReLUPiece.regionOpens`: open convex
  polyhedral piece regions for multi-layer ReLU decompositions.
- `reluChainSplit`, `reluANNPieces`, `reluANNNonSmoothLocus`, `contDiffOn_reluANN_compl`,
  `reluANN_piece_eq_iff_nullCurveEquiv`, `reluANN_pullback_partition_and_dim`: piecewise affine
  partition, measure-zero nonsmooth locus, pullback null-subspace dimensions, and bidirectional
  within-piece null-curve fiber characterization (`prop:relu_network_equivalence_classes`).
- `toMatrix_layerChamberPullback_relu_of_constDiag`, `relu_adjacent_chambers_metricJump_threshold`:
  explicit constant-diagonal pullback matrix formula and uniform positive metric-jump threshold
  separating adjacent ReLU chambers (`al:SIMECnD_modified`).
- `leakyRelu` (abbreviating `SpecialActivation.leakyReluFn`), `contDiffOn_leakyRelu_compl_zero`,
  `not_differentiableAt_leakyRelu_zero`, `strictMono_leakyRelu`,
  `leakyRelu_same_hyperplaneArrangement`, `contDiffOn_layerMap_leakyRelu_compl`,
  `eq_of_coordwise_isAdmissibleNullCurveOn_leakyRelu`: leaky ReLU smoothness and admissible
  null-curve invariance.
- `relu2DExampleLayer`, `relu2DExample_witness`, `relu3DExampleLayer`, `relu3DExample_witness`:
  Section 6.1 2D and 3D ReLU chamber, kernel-dimension, and fiber witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal BigOperators Finset Pointwise

noncomputable section

/-! ### Multi-Layer ReLU ANNs (`prop:relu_network_equivalence_classes`) -/

section MultiLayerReLU

/-- Every `ReLUPiece.region` is open in `ℝ^m`. -/
theorem ReLUPiece.isOpen_region {m n : ℕ} (P : ReLUPiece m n) : IsOpen P.region := by
  rw [ReLUPiece.region_def]
  induction P.constraints with
  | nil => simp
  | cons c cs ih =>
    rw [show {x : EuclideanSpace ℝ (Fin m) | ∀ d ∈ c :: cs, 0 < d.1.1 x + d.1.2} =
        {x | 0 < c.1.1 x + c.1.2} ∩ {x | ∀ d ∈ cs, 0 < d.1.1 x + d.1.2} by ext x; simp]
    exact (isOpen_lt continuous_const
      (c.1.1.toContinuousLinearMap.continuous.add continuous_const)).inter ih

/-- Every `ReLUPiece.region` is convex in `ℝ^m`. -/
theorem ReLUPiece.convex_region {m n : ℕ} (P : ReLUPiece m n) : Convex ℝ P.region := by
  intro x hx y hy a b ha hb hab
  rw [ReLUPiece.mem_region_iff] at hx hy ⊢
  intro c hc
  have hcomb : c.1.1 (a • x + b • y) + c.1.2 =
      a * (c.1.1 x + c.1.2) + b * (c.1.1 y + c.1.2) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * c.1.1 x + b * c.1.1 y + c.1.2 =
        a * c.1.1 x + b * c.1.1 y + (a + b) * c.1.2 := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hcomb]; rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy c hc
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx c hc)) (mul_nonneg hb (hy c hc).le)

/-- Open polyhedral region `P.region` packaged as a `TopologicalSpace.Opens`. -/
def ReLUPiece.regionOpens {m n : ℕ} (P : ReLUPiece m n) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)) :=
  ⟨P.region, P.isOpen_region⟩

@[simp]
lemma ReLUPiece.mem_regionOpens_iff {m n : ℕ} (P : ReLUPiece m n)
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ P.regionOpens ↔ x ∈ P.region := Iff.rfl

/-- Affine layer obtained by zeroing out inactive rows (`s j = false`) of `H`. -/
def activeAffineLayer {m r : ℕ} (H : NeuralNetwork.AffineLayer m r)
    (s : Fin r → Bool) : NeuralNetwork.AffineLayer m r where
  weight := Matrix.of fun j i ↦ if s j then H.weight j i else 0
  bias := fun j ↦ if s j then H.bias j else 0

/-- Splits coordinates `js` of `H` into open polyhedral pieces and proper hyperplane walls. -/
def splitCoords {m r : ℕ} (H : NeuralNetwork.AffineLayer m r) :
    List (Fin r) →
    List {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0} →
    (Fin r → Bool) →
    List (List {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0} × (Fin r → Bool)) ×
      List {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0}
  | [], cs, s => ([(cs, s)], [])
  | j :: js, cs, s =>
    let _ := Classical.propDecidable
    let α := layerRowFun H j
    let β := H.bias j
    if hα : α = 0 then
      splitCoords H js cs (Function.update s j (decide (0 < β)))
    else
      let cPos : {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0} := ⟨(α, β), hα⟩
      let cNeg : {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0} :=
        ⟨(-α, -β), neg_ne_zero.2 hα⟩
      let resPos := splitCoords H js (cPos :: cs) (Function.update s j true)
      let resNeg := splitCoords H js (cNeg :: cs) (Function.update s j false)
      (resPos.1 ++ resNeg.1, cPos :: (resPos.2 ++ resNeg.2))

private lemma splitCoords_spec {m r : ℕ} (H : NeuralNetwork.AffineLayer m r)
    {js : List (Fin r)} (hnd : js.Nodup)
    (cs : List {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0}) (s : Fin r → Bool)
    {cs' : List {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0}} {s' : Fin r → Bool}
    (hmem : (cs', s') ∈ (splitCoords H js cs s).1) :
    (∀ c ∈ cs, c ∈ cs') ∧ (∀ j ∉ js, s' j = s j) ∧
    (∀ j ∈ js, ∀ x : EuclideanSpace ℝ (Fin m), (∀ c ∈ cs', 0 < c.1.1 x + c.1.2) →
      (activeAffineLayer H s').eval x.ofLp j = NeuralNetwork.relu (H.eval x.ofLp j)) := by
  let _ := Classical.propDecidable
  induction js generalizing cs s with
  | nil =>
    simp only [splitCoords, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨fun _ h ↦ h, fun _ _ ↦ rfl, fun _ hj ↦ absurd hj List.not_mem_nil⟩
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    have hact_eval : ∀ (flag : Bool) (x : EuclideanSpace ℝ (Fin m)), s' j = flag →
        (activeAffineLayer H s').eval x.ofLp j = if flag then H.eval x.ofLp j else 0 :=
      fun flag x hsj ↦ by cases flag <;> simp [activeAffineLayer, hsj,
        NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have hmem_self : ∀ {k : Fin r}, k ∉ j :: js → k ≠ j := fun hk h ↦ hk (h ▸ List.mem_cons_self)
    dsimp only [splitCoords] at hmem
    split_ifs at hmem with hα
    · obtain ⟨hsub, hnot, hrest⟩ := ih hnd.2 cs (Function.update s j (decide (0 < H.bias j))) hmem
      refine ⟨hsub, fun k hk ↦ (hnot k fun h ↦ hk (List.mem_cons_of_mem _ h)).trans
        (Function.update_of_ne (hmem_self hk) _ s), fun k hk x hx' ↦ ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk'
      · have hs' : s' k = decide (0 < H.bias k) := (hnot k hnd.1).trans (Function.update_self k _ s)
        have hrow0 : ∀ i, H.weight k i = 0 := fun i ↦
          by_contra fun hne ↦ ((layerRowFun_ne_zero_iff H k).2 ⟨i, hne⟩) hα
        have hev : H.eval x.ofLp k = H.bias k := by
          simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hrow0]
        rw [hact_eval _ x hs', hev]
        rcases le_or_gt (H.bias k) 0 with hb | hb
        · simp [not_lt.2 hb, NeuralNetwork.relu_eq_zero_of_nonpos hb]
        · simp [hb, NeuralNetwork.relu_eq_self_of_nonneg hb.le]
      · exact hrest k hk' x hx'
    · rw [List.mem_append] at hmem; rcases hmem with hmem | hmem
      · obtain ⟨hsub, hnot, hrest⟩ :=
          ih hnd.2 (⟨(layerRowFun H j, H.bias j), hα⟩ :: cs) (Function.update s j true) hmem
        refine ⟨fun c hc ↦ hsub c (List.mem_cons_of_mem _ hc),
          fun k hk ↦ (hnot k fun h ↦ hk (List.mem_cons_of_mem _ h)).trans
            (Function.update_of_ne (hmem_self hk) _ s), fun k hk x hx' ↦ ?_⟩
        rcases List.mem_cons.1 hk with rfl | hk'
        · have hs' : s' k = true := (hnot k hnd.1).trans (Function.update_self k _ s)
          have hpos : 0 < H.eval x.ofLp k := hx' _ (hsub _ List.mem_cons_self)
          rw [hact_eval _ x hs', ite_eq_left_iff.2 fun h ↦ absurd rfl h,
            NeuralNetwork.relu_eq_self_of_nonneg hpos.le]
        · exact hrest k hk' x hx'
      · obtain ⟨hsub, hnot, hrest⟩ :=
          ih hnd.2 (⟨(-layerRowFun H j, -H.bias j), neg_ne_zero.2 hα⟩ :: cs)
            (Function.update s j false) hmem
        refine ⟨fun c hc ↦ hsub c (List.mem_cons_of_mem _ hc),
          fun k hk ↦ (hnot k fun h ↦ hk (List.mem_cons_of_mem _ h)).trans
            (Function.update_of_ne (hmem_self hk) _ s), fun k hk x hx' ↦ ?_⟩
        rcases List.mem_cons.1 hk with rfl | hk'
        · have hs' : s' k = false := (hnot k hnd.1).trans (Function.update_self k _ s)
          have hneg := hx' _ (hsub _ List.mem_cons_self)
          have hlt : H.eval x.ofLp k < 0 := by
            change (-layerRowFun H k) x + (-H.bias k) > 0 at hneg
            change layerRowFun H k x + H.bias k < 0
            simp only [LinearMap.neg_apply] at hneg; linarith
          rw [hact_eval _ x hs', ite_eq_right_iff.2 fun h ↦ absurd h Bool.false_ne_true,
            NeuralNetwork.relu_eq_zero_of_nonpos hlt.le]
        · exact hrest k hk' x hx'

private lemma splitCoords_cover {m r : ℕ} (H : NeuralNetwork.AffineLayer m r) (js : List (Fin r))
    (cs : List {c : (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0}) (s : Fin r → Bool)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ c ∈ cs, 0 < c.1.1 x + c.1.2) :
    (∃ w ∈ (splitCoords H js cs s).2, w.1.1 x + w.1.2 = 0) ∨
    (∃ p ∈ (splitCoords H js cs s).1, ∀ c ∈ p.1, 0 < c.1.1 x + c.1.2) := by
  let _ := Classical.propDecidable
  induction js generalizing cs s with
  | nil => exact Or.inr ⟨(cs, s), List.mem_singleton_self _, hx⟩
  | cons j js ih =>
    dsimp only [splitCoords]; split_ifs with hα
    · exact ih cs _ hx
    · rcases lt_trichotomy (layerRowFun H j x + H.bias j) 0 with hlt | heq | hgt
      · rcases ih (⟨(-layerRowFun H j, -H.bias j), neg_ne_zero.2 hα⟩ :: cs)
            (Function.update s j false) (fun c hc ↦ by
              rcases List.mem_cons.1 hc with rfl | hc'
              · simp only [LinearMap.neg_apply]; linarith
              · exact hx c hc') with ⟨w, hw, hw0⟩ | ⟨p, hp, hpx⟩
        · exact Or.inl ⟨w, List.mem_cons_of_mem _ (List.mem_append_right _ hw), hw0⟩
        · exact Or.inr ⟨p, List.mem_append_right _ hp, hpx⟩
      · exact Or.inl ⟨_, List.mem_cons_self, heq⟩
      · rcases ih (⟨(layerRowFun H j, H.bias j), hα⟩ :: cs) (Function.update s j true)
            (fun c hc ↦ by rcases List.mem_cons.1 hc with rfl | hc'; exacts [hgt, hx c hc']) with
          ⟨w, hw, hw0⟩ | ⟨p, hp, hpx⟩
        · exact Or.inl ⟨w, List.mem_cons_of_mem _ (List.mem_append_left _ hw), hw0⟩
        · exact Or.inr ⟨p, List.mem_append_left _ hp, hpx⟩

/-- Splits a ReLU `ANNChain` into finite open affine pieces and proper hyperplane walls. -/
def reluChainSplit {m₀ : ℕ} :
    {k n : ℕ} → NeuralNetwork.ANNChain k n →
    List {c : (EuclideanSpace ℝ (Fin m₀) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0} →
    NeuralNetwork.AffineLayer m₀ k →
    List (ReLUPiece m₀ n) × List {c : (EuclideanSpace ℝ (Fin m₀) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0}
  | _, _, .single L, cs, M => ([⟨cs, L.comp M⟩], [])
  | _, _, .cons (k := r) head tail, cs, M =>
    let H := head.comp M
    let split := splitCoords H (List.finRange r) cs (fun _ ↦ false)
    let children := split.1.map fun p ↦ reluChainSplit tail p.1 (activeAffineLayer H p.2)
    ((children.map Prod.fst).flatten, split.2 ++ (children.map Prod.snd).flatten)

private lemma reluChainSplit_spec {m₀ k n : ℕ} (c : NeuralNetwork.ANNChain k n)
    (cs : List {c : (EuclideanSpace ℝ (Fin m₀) →ₗ[ℝ] ℝ) × ℝ // c.1 ≠ 0})
    (M : NeuralNetwork.AffineLayer m₀ k) :
    (∀ P ∈ (reluChainSplit c cs M).1, (∀ c₀ ∈ cs, c₀ ∈ P.constraints) ∧
      ∀ x ∈ P.region, c.realize NeuralNetwork.relu (M.eval x.ofLp) = P.affine.eval x.ofLp) ∧
    (∀ x : EuclideanSpace ℝ (Fin m₀), (∀ c₀ ∈ cs, 0 < c₀.1.1 x + c₀.1.2) →
      (∃ w ∈ (reluChainSplit c cs M).2, w.1.1 x + w.1.2 = 0) ∨
      (∃ P ∈ (reluChainSplit c cs M).1, x ∈ P.region)) := by
  induction c generalizing cs with
  | single L =>
    refine ⟨fun P hP ↦ ?_, fun x hx ↦ Or.inr
      ⟨⟨cs, L.comp M⟩, List.mem_singleton_self _, (ReLUPiece.mem_region_iff _ _).2 hx⟩⟩
    rw [reluChainSplit, List.mem_singleton] at hP; subst hP
    exact ⟨fun _ h ↦ h, fun x _ ↦ by simp⟩
  | @cons k r n head tail ih =>
    dsimp only [reluChainSplit]; constructor
    · intro P hP
      simp only [List.mem_flatten, List.mem_map] at hP
      obtain ⟨_, ⟨_, ⟨⟨cs', s'⟩, hmem_sp, rfl⟩, rfl⟩, hPl⟩ := hP
      obtain ⟨hsub_sp, -, hact⟩ :=
        splitCoords_spec (head.comp M) (List.nodup_finRange r) cs (fun _ ↦ false) hmem_sp
      obtain ⟨hsub_tail, hreal_tail⟩ := (ih cs' (activeAffineLayer (head.comp M) s')).1 P hPl
      refine ⟨fun c₀ hc₀ ↦ hsub_tail c₀ (hsub_sp c₀ hc₀), fun x hx ↦ ?_⟩
      have heq_act : NeuralNetwork.multidimAct NeuralNetwork.relu (head.eval (M.eval x.ofLp)) =
          (activeAffineLayer (head.comp M) s').eval x.ofLp := by
        ext j; rw [NeuralNetwork.multidimAct_apply, ← NeuralNetwork.AffineLayer.eval_comp,
          ← hact j (List.mem_finRange j) x fun c₀ hc₀ ↦
            (ReLUPiece.mem_region_iff _ _).1 hx c₀ (hsub_tail c₀ hc₀)]
      rw [NeuralNetwork.ANNChain.realize_cons, heq_act]; exact hreal_tail x hx
    · intro x hx
      rcases splitCoords_cover (head.comp M) (List.finRange r) cs (fun _ ↦ false) hx with
        ⟨w, hw, hw0⟩ | ⟨⟨cs', s'⟩, hmem_sp, hcx'⟩
      · exact Or.inl ⟨w, List.mem_append_left _ hw, hw0⟩
      · rcases (ih cs' (activeAffineLayer (head.comp M) s')).2 x hcx' with
          ⟨w, hw, hw0⟩ | ⟨P, hP, hxP⟩
        · exact Or.inl ⟨w, List.mem_append_right _ (List.mem_flatten.2 ⟨_,
            List.mem_map.2 ⟨_, List.mem_map.2 ⟨(cs', s'), hmem_sp, rfl⟩, rfl⟩, hw⟩), hw0⟩
        · exact Or.inr ⟨P, List.mem_flatten.2 ⟨_,
            List.mem_map.2 ⟨_, List.mem_map.2 ⟨(cs', s'), hmem_sp, rfl⟩, rfl⟩, hP⟩, hxP⟩

/-- Finite list of open polyhedral affine pieces partitioning a multi-layer ReLU `ANN` `Φ`. -/
def reluANNPieces (Φ : NeuralNetwork.ANN) : List (ReLUPiece Φ.inDim Φ.outDim) :=
  (reluChainSplit Φ.chain [] ⟨1, 0⟩).1

/-- Closed union of proper activation hyperplanes outside which `Φ.realize relu` is smooth. -/
def reluANNNonSmoothLocus (Φ : NeuralNetwork.ANN) : Set (EuclideanSpace ℝ (Fin Φ.inDim)) :=
  ⋃ w ∈ (reluChainSplit Φ.chain [] ⟨1, 0⟩).2, {x | w.1.1 x + w.1.2 = 0}

lemma isClosed_reluANNNonSmoothLocus (Φ : NeuralNetwork.ANN) :
    IsClosed (reluANNNonSmoothLocus Φ) :=
  (List.finite_toSet _).isClosed_biUnion fun w _ ↦
    isClosed_singleton.preimage
      (w.1.1.toContinuousLinearMap.continuous.add (continuous_const (y := w.1.2)))

/-- The non-smooth hyperplane locus `reluANNNonSmoothLocus Φ` has Lebesgue measure zero. -/
theorem volume_reluANNNonSmoothLocus (Φ : NeuralNetwork.ANN) :
    volume (reluANNNonSmoothLocus Φ) = 0 :=
  (MeasureTheory.measure_biUnion_null_iff (List.finite_toSet _).countable).2 fun w _ ↦
    volume_affineHyperplane_eq_zero w.2 w.1.2

/-- `reluANNNonSmoothLocus Φ` has chartwise `Φ.inDim`-dimensional Hausdorff measure zero. -/
theorem isChartHausdorffMeasureZero_reluANNNonSmoothLocus (Φ : NeuralNetwork.ANN) :
    Manifold.IsChartHausdorffMeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin Φ.inDim)) Φ.inDim
      (reluANNNonSmoothLocus Φ) :=
  (Manifold.isChartHausdorffMeasureZero_euclideanSpace_iff_volume _).2
    (volume_reluANNNonSmoothLocus Φ)

/-- Every point outside `reluANNNonSmoothLocus Φ` lies in some `P ∈ reluANNPieces Φ`. -/
theorem exists_reluANNPiece_mem_of_not_mem (Φ : NeuralNetwork.ANN)
    {x : EuclideanSpace ℝ (Fin Φ.inDim)} (hx : x ∉ reluANNNonSmoothLocus Φ) :
    ∃ P ∈ reluANNPieces Φ, x ∈ P.region := by
  rcases (reluChainSplit_spec Φ.chain [] ⟨1, 0⟩).2 x (fun _ h ↦ absurd h List.not_mem_nil) with
    ⟨w, hw, hw0⟩ | ⟨P, hP, hxP⟩
  · exact absurd (Set.mem_iUnion₂.2 ⟨w, hw, hw0⟩) hx
  · exact ⟨P, hP, hxP⟩

/-- On `P ∈ reluANNPieces Φ`, `Φ.realize relu` equals `affineEuclidMap P.affine.weight _`. -/
theorem eqOn_reluANN_piece (Φ : NeuralNetwork.ANN) {P : ReLUPiece Φ.inDim Φ.outDim}
    (hP : P ∈ reluANNPieces Φ) :
    EqOn (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp))
      (affineEuclidMap P.affine.weight P.affine.bias) P.region := fun x hx ↦ by
  have hev : (⟨1, 0⟩ : NeuralNetwork.AffineLayer Φ.inDim Φ.inDim).eval x.ofLp = x.ofLp := by
    simp [NeuralNetwork.AffineLayer.eval_def]
  have hspec := (reluChainSplit_spec Φ.chain [] ⟨1, 0⟩).1 P hP |>.2 x hx
  rw [hev] at hspec; rw [affineEuclidMap_eq_toLp]; exact congrArg (WithLp.toLp 2) hspec

/-- On each open piece `P ∈ reluANNPieces Φ`, the Euclidean ReLU realization of `Φ` is `C^∞`. -/
theorem contDiffOn_reluANN_piece (Φ : NeuralNetwork.ANN) {P : ReLUPiece Φ.inDim Φ.outDim}
    (hP : P ∈ reluANNPieces Φ) :
    ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
      WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp)) P.region :=
  (contDiff_affineEuclidMap P.affine.weight P.affine.bias).contDiffOn.congr
    (eqOn_reluANN_piece Φ hP)

lemma contDiffOn_reluANN_pieceOpens (Φ : NeuralNetwork.ANN) {P : ReLUPiece Φ.inDim Φ.outDim}
    (hP : P ∈ reluANNPieces Φ) :
    ContDiffOn ℝ (0 + 1)
      (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp))
      P.regionOpens := by
  change ContDiffOn ℝ (0 + 1) _ P.region
  exact (contDiffOn_reluANN_piece Φ hP).of_le (by simp)

/-- Outside `reluANNNonSmoothLocus Φ`, the Euclidean ReLU realization of `Φ` is `C^∞`. -/
theorem contDiffOn_reluANN_compl (Φ : NeuralNetwork.ANN) :
    ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
      WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp)) (reluANNNonSmoothLocus Φ)ᶜ := fun _ hx ↦
  let ⟨P, hP, hxP⟩ := exists_reluANNPiece_mem_of_not_mem Φ hx
  ((contDiffOn_reluANN_piece Φ hP).contDiffAt (P.isOpen_region.mem_nhds hxP)).contDiffWithinAt

/-- Bidirectional within-piece fiber characterization for multi-layer ReLU ANNs: for
positive-definite `g`, two points in an open piece `P ∈ reluANNPieces Φ` map to the same network
output if and only if they are connected by a piecewise `C^1` null curve inside `P.regionOpens`. -/
theorem reluANN_piece_eq_iff_nullCurveEquiv (Φ : NeuralNetwork.ANN)
    {P : ReLUPiece Φ.inDim Φ.outDim} (hP : P ∈ reluANNPieces Φ)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin Φ.outDim)) 0
      (EuclideanSpace ℝ (Fin Φ.outDim))) (hg : g.IsPosDef)
    (x y : P.regionOpens) :
    Φ.realize NeuralNetwork.relu x.1.ofLp = Φ.realize NeuralNetwork.relu y.1.ofLp ↔
      NullCurveEquiv (pullbackFromAmbient P.regionOpens
        (fun z : EuclideanSpace ℝ (Fin Φ.inDim) ↦
          WithLp.toLp 2 (Φ.realize NeuralNetwork.relu z.ofLp))
        (contDiffOn_reluANN_pieceOpens Φ hP) g) x y := by
  have heqOn : EqOn (fun z : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        WithLp.toLp 2 (Φ.realize NeuralNetwork.relu z.ofLp))
      (affineEuclidMap P.affine.weight P.affine.bias) P.regionOpens := by
    change EqOn _ _ P.region
    exact eqOn_reluANN_piece Φ hP
  have hconv : Convex ℝ (P.regionOpens : Set (EuclideanSpace ℝ (Fin Φ.inDim))) := by
    change Convex ℝ P.region
    exact P.convex_region
  have hiff := nullCurveEquiv_pullbackFromAmbient_iff_of_eqOn_affine P.regionOpens
    hconv _ (contDiffOn_reluANN_pieceOpens Φ hP) P.affine.weight P.affine.bias heqOn g hg x y
  rw [← hiff]
  exact ⟨fun h ↦ congrArg (WithLp.toLp 2) h, fun h ↦ congrArg WithLp.ofLp h⟩

private lemma mem_le_foldr_max {l : List ℕ} {d : ℕ} (hd : d ∈ l) : d ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd hd List.not_mem_nil
  | cons a t ih =>
    rcases List.mem_cons.1 hd with rfl | ht
    exacts [le_max_left _ _, (ih ht).trans (le_max_right _ _)]

/-- Piecewise smoothness, measure-zero locus, pullback kernel bounds (`≤ Φ.inDim ≤ max_i d_i`),
and bidirectional within-piece affine/null-curve fiber characterization for multi-layer ReLU
ANNs. -/
theorem reluANN_pullback_partition_and_dim (Φ : NeuralNetwork.ANN)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin Φ.outDim)) 0
      (EuclideanSpace ℝ (Fin Φ.outDim))) :
    IsClosed (reluANNNonSmoothLocus Φ) ∧ volume (reluANNNonSmoothLocus Φ) = 0 ∧
    Manifold.IsChartHausdorffMeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin Φ.inDim)) Φ.inDim
      (reluANNNonSmoothLocus Φ) ∧
    ((reluANNNonSmoothLocus Φ)ᶜ ⊆ ⋃ P ∈ reluANNPieces Φ, P.region) ∧
    ∀ P (hP : P ∈ reluANNPieces Φ),
      let F : EuclideanSpace ℝ (Fin Φ.inDim) → EuclideanSpace ℝ (Fin Φ.outDim) :=
        fun x ↦ WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp)
      let gP : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin Φ.inDim)) 0
          P.regionOpens :=
        pullbackFromAmbient P.regionOpens F (contDiffOn_reluANN_pieceOpens Φ hP) g
      IsOpen P.region ∧ Convex ℝ P.region ∧ ContDiffOn ℝ ⊤ F P.region ∧
      (∀ p : P.regionOpens,
        Module.finrank ℝ (gP.nullSubspace p) ≤ Φ.inDim ∧
        Φ.inDim ≤ Φ.dims.foldr max 0) ∧
      (g.IsPosDef →
        (∀ p : P.regionOpens,
          Submodule.map (tangentToAmbient p).toLinearMap (gP.nullSubspace p) =
            (affineEuclidLinear P.affine.weight).ker ∧
          Module.finrank ℝ (gP.nullSubspace p) + Matrix.rank P.affine.weight = Φ.inDim ∧
          {y ∈ P.region | Φ.realize NeuralNetwork.relu y.ofLp =
            Φ.realize NeuralNetwork.relu p.1.ofLp} =
            P.region ∩ (p.1 +ᵥ ((affineEuclidLinear P.affine.weight).ker : Set _))) ∧
        ∀ x y : P.regionOpens,
          (Φ.realize NeuralNetwork.relu x.1.ofLp = Φ.realize NeuralNetwork.relu y.1.ofLp ↔
            NullCurveEquiv gP x y)) := by
  have hin_le : Φ.inDim ≤ Φ.dims.foldr max 0 :=
    mem_le_foldr_max (Φ.chain.head_dims ▸ List.head_mem Φ.dims_ne_nil)
  refine ⟨isClosed_reluANNNonSmoothLocus Φ, volume_reluANNNonSmoothLocus Φ,
    isChartHausdorffMeasureZero_reluANNNonSmoothLocus Φ,
    fun x hx ↦ let ⟨P, hP, hxP⟩ := exists_reluANNPiece_mem_of_not_mem Φ hx
      Set.mem_iUnion₂.2 ⟨P, hP, hxP⟩,
    fun P hP ↦ ⟨P.isOpen_region, P.convex_region, contDiffOn_reluANN_piece Φ hP,
      fun p ↦ ⟨(Submodule.finrank_le _).trans_eq
        ((tangentToAmbient p).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin), hin_le⟩,
      fun hg ↦ ⟨fun p ↦ ?_, reluANN_piece_eq_iff_nullCurveEquiv Φ hP g hg⟩⟩⟩
  have hp : p.1 ∈ P.region := p.2
  have hfd : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp)) p.1 =
      affineEuclidLinear P.affine.weight :=
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (P.isOpen_region.mem_nhds hp)
      (eqOn_reluANN_piece Φ hP))).trans (fderiv_affineEuclidMap _ _ _)
  have hker := nullSubspace_pullbackFromAmbient_eq_ker_fderiv P.regionOpens
    (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
      WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp))
    (contDiffOn_reluANN_pieceOpens Φ hP) g hg p
  rw [hfd] at hker
  have hdim : Module.finrank ℝ ((pullbackFromAmbient P.regionOpens
      (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        WithLp.toLp 2 (Φ.realize NeuralNetwork.relu x.ofLp))
      (contDiffOn_reluANN_pieceOpens Φ hP) g).nullSubspace p) =
      Module.finrank ℝ (affineEuclidLinear P.affine.weight).toLinearMap.ker := by
    rw [← LinearEquiv.finrank_map_eq (tangentToAmbient p).toLinearEquiv]
    exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin Φ.inDim)) ↦
      Module.finrank ℝ S) hker
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (affineEuclidLinear P.affine.weight).toLinearMap
  rw [finrank_euclideanSpace_fin, finrank_range_affineEuclidLinear] at hrn
  refine ⟨hker, by dsimp; rw [hdim]; omega, ?_⟩
  ext y; simp only [mem_ofPred_eq, mem_inter_iff, mem_vadd_set, vadd_eq_add, SetLike.mem_coe,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨hy, heq⟩; refine ⟨hy, y - p.1, ?_, add_sub_cancel p.1 y⟩
    have h3 : affineEuclidMap P.affine.weight P.affine.bias y =
        affineEuclidMap P.affine.weight P.affine.bias p.1 :=
      (eqOn_reluANN_piece Φ hP hy).symm.trans
        ((congrArg (WithLp.toLp 2) heq).trans (eqOn_reluANN_piece Φ hP hp))
    rw [map_sub, sub_eq_zero]; simpa [affineEuclidMap_apply] using h3
  · rintro ⟨hy, v, hv, rfl⟩; refine ⟨hy, congrArg WithLp.ofLp
      ((eqOn_reluANN_piece Φ hP hy).trans ((by simp [affineEuclidMap_apply, map_add, hv] :
        affineEuclidMap P.affine.weight P.affine.bias (p.1 + v) =
          affineEuclidMap P.affine.weight P.affine.bias p.1).trans
        (eqOn_reluANN_piece Φ hP hp).symm))⟩

end MultiLayerReLU

/-! ### Constant-Chamber Metric-Jump Threshold (`al:SIMECnD_modified`) -/

section MetricJumpThreshold

/-- Explicit pullback matrix formula on an open ReLU chamber for any constant-diagonal ambient
metric `g`. -/
lemma toMatrix_layerChamberPullback_relu_of_constDiag {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n)))
    (hdiag : ∀ y : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n, i ≠ j → toMatrixAmbient g y i j = 0)
    (hconst : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ∀ k : Fin n,
      toMatrixAmbient g y₁ k k = toMatrixAmbient g y₂ k k)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (p : layerChamberOpens L 0 F) (r c : Fin m) :
    toMatrix (layerChamberPullback L 0 id contDiffOn_id g F) p r c =
      ∑ k : Fin n,
        if HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 k = 1
        then toMatrixAmbient g 0 k k * L.weight k r * L.weight k c else 0 := by
  rw [layerChamberPullback_def, pullback_coord_entry]
  rw [fderiv_layerMap_relu_chamber L F p.2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k
      (fun s _ hs ↦ by rw [hdiag _ k s hs.symm, mul_zero, zero_mul])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    hconst _ 0 k, affineEuclidLinear_apply, affineEuclidLinear_apply]
  simp_rw [Matrix.of_apply, PiLp.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hk1 : HyperplaneArrangement.signOfFace (layerArrangement L 0) F.1 k = 1
  · simp only [hk1, ↓reduceIte]; ring
  · simp only [hk1, ↓reduceIte]

/-- On any single ReLU chamber `F` with constant-diagonal `g`, the pullback metric matrix is
constant throughout `F`. -/
theorem toMatrix_layerChamberPullback_relu_const_of_constDiag {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n)))
    (hdiag : ∀ y : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n, i ≠ j → toMatrixAmbient g y i j = 0)
    (hconst : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ∀ k : Fin n,
      toMatrixAmbient g y₁ k k = toMatrixAmbient g y₂ k k)
    (F : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (p₁ p₂ : layerChamberOpens L 0 F) :
    toMatrix (layerChamberPullback L 0 id contDiffOn_id g F) p₁ =
      toMatrix (layerChamberPullback L 0 id contDiffOn_id g F) p₂ := by
  ext r c
  rw [toMatrix_layerChamberPullback_relu_of_constDiag L g hdiag hconst F p₁ r c,
    toMatrix_layerChamberPullback_relu_of_constDiag L g hdiag hconst F p₂ r c]

/-- Constant-chamber metric-jump threshold theorem (`al:SIMECnD_modified`,
`manuscript.tex:900-921`): for any ReLU layer `L` and positive-definite constant-diagonal metric
`g`, across any adjacent full-dimensional open chambers `F₁, F₂` differing at nonzero row `j₀`,
the explicit threshold `τ = toMatrixAmbient g 0 j₀ j₀ * (∑ i, L.weight j₀ i ^ 2) / (2 * m) > 0`
(independent of `p₁, p₂`) strictly bounds from below the maximal entrywise jump between
`toMatrix ... p₁` and `toMatrix ... p₂`, and the trace jump equals
`toMatrixAmbient g 0 j₀ j₀ * ∑ i, L.weight j₀ i ^ 2`. -/
theorem relu_adjacent_chambers_metricJump_threshold {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n)
    (g : Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 0
      (EuclideanSpace ℝ (Fin n))) (hg : g.IsPosDef)
    (hdiag : ∀ y : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n, i ≠ j → toMatrixAmbient g y i j = 0)
    (hconst : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ∀ k : Fin n,
      toMatrixAmbient g y₁ k k = toMatrixAmbient g y₂ k k)
    (F₁ F₂ : HyperplaneArrangement.FaceOfDim (layerArrangement L 0)
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))))
    (j₀ : Fin n) (hj₀_row : ∃ i, L.weight j₀ i ≠ 0)
    (hadj : ∀ k : Fin n, k ≠ j₀ →
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 k =
        HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 k)
    (hdiff : HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1 j₀ ≠
      HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1 j₀) :
    let τ : ℝ := toMatrixAmbient g 0 j₀ j₀ * (∑ i : Fin m, L.weight j₀ i ^ 2) / (2 * m)
    0 < τ ∧
    ∀ (p₁ : layerChamberOpens L 0 F₁) (p₂ : layerChamberOpens L 0 F₂),
      (∀ r c : Fin m,
        |(toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
          toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) r c| =
          toMatrixAmbient g 0 j₀ j₀ * |L.weight j₀ r * L.weight j₀ c|) ∧
      |Matrix.trace
        (toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
          toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂)| =
        toMatrixAmbient g 0 j₀ j₀ * (∑ i : Fin m, L.weight j₀ i ^ 2) ∧
      (∃ i j : Fin m,
        τ < |(toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
          toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) i j|) ∧
      ¬ (∀ i j : Fin m,
        |(toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
          toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) i j| ≤ τ) := by
  intro τ
  obtain ⟨i₀, hi₀⟩ := hj₀_row
  have hm_pos : 0 < m := i₀.pos
  have hg0 : 0 < toMatrixAmbient g 0 j₀ j₀ := by
    rw [toMatrixAmbient_apply]
    exact (g.isPosDef_iff.mp hg) 0 _ fun h0 ↦ by
      have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin n) ↦ f j₀)
        (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n))) h0)
      simp at h1
  have hsum_pos : 0 < ∑ i : Fin m, L.weight j₀ i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.2 hi₀⟩
  have hτ_pos : 0 < τ := by
    dsimp only [τ]
    positivity
  refine ⟨hτ_pos, fun p₁ p₂ ↦ ?_⟩
  let σ₁ := HyperplaneArrangement.signOfFace (layerArrangement L 0) F₁.1
  let σ₂ := HyperplaneArrangement.signOfFace (layerArrangement L 0) F₂.1
  have hnz₁ := signOfFace_ne_zero_of_row_ne L F₁ ⟨i₀, hi₀⟩ p₁.2
  have hnz₂ := signOfFace_ne_zero_of_row_ne L F₂ ⟨i₀, hi₀⟩ p₂.2
  have hdiff_entry : ∀ r c : Fin m,
      (toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
        toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) r c =
        ((if σ₁ j₀ = 1 then (1 : ℝ) else 0) - (if σ₂ j₀ = 1 then (1 : ℝ) else 0)) *
          (toMatrixAmbient g 0 j₀ j₀ * L.weight j₀ r * L.weight j₀ c) := by
    intro r c
    rw [Matrix.sub_apply,
      toMatrix_layerChamberPullback_relu_of_constDiag L g hdiag hconst F₁ p₁ r c,
      toMatrix_layerChamberPullback_relu_of_constDiag L g hdiag hconst F₂ p₂ r c,
      ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest : ∑ k ∈ Finset.univ.erase j₀,
        ((if σ₁ k = 1 then toMatrixAmbient g 0 k k * L.weight k r * L.weight k c else 0) -
          (if σ₂ k = 1 then toMatrixAmbient g 0 k k * L.weight k r * L.weight k c else 0)) =
        0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [σ₁, σ₂, hadj k (Finset.mem_erase.1 hk).1, sub_self]
    rw [hrest, add_zero]
    split_ifs <;> ring
  have hsign_abs : |(if σ₁ j₀ = 1 then (1 : ℝ) else 0) - (if σ₂ j₀ = 1 then (1 : ℝ) else 0)| =
    1 := by
    by_cases h1 : σ₁ j₀ = 1
    · have h2 : σ₂ j₀ ≠ 1 := fun h2 ↦ hdiff (h1.trans h2.symm)
      simp [h1, h2]
    · have h2 : σ₂ j₀ = 1 := by
        cases hs1 : σ₁ j₀ <;> cases hs2 : σ₂ j₀ <;>
          first | exact absurd hs1 hnz₁ | exact absurd hs2 hnz₂ |
            exact absurd (hs1.trans hs2.symm) hdiff | exact absurd hs1 h1 | rfl
      simp [h1, h2]
  have habs : ∀ r c : Fin m,
      |(toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
        toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) r c| =
        toMatrixAmbient g 0 j₀ j₀ * |L.weight j₀ r * L.weight j₀ c| := by
    intro r c
    rw [hdiff_entry r c, abs_mul, hsign_abs, one_mul, mul_assoc, abs_mul, abs_of_pos hg0]
  have htrace_eq :
      |Matrix.trace (toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
        toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂)| =
        toMatrixAmbient g 0 j₀ j₀ * (∑ i : Fin m, L.weight j₀ i ^ 2) := by
    change |∑ i : Fin m, (toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
        toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) i i| = _
    simp_rw [hdiff_entry, ← Finset.mul_sum, abs_mul, hsign_abs, one_mul, mul_assoc, ← sq,
      ← Finset.mul_sum, abs_mul, abs_of_pos hg0, abs_of_pos hsum_pos]
  have hsum_diag : ∑ i : Fin m,
      |(toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
        toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) i i| =
      toMatrixAmbient g 0 j₀ j₀ * (∑ i : Fin m, L.weight j₀ i ^ 2) := by
    simp_rw [habs, ← sq, abs_sq, ← Finset.mul_sum]
  have hex : ∃ i : Fin m,
      τ < |(toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
        toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) i i| := by
    have hsum_le : ∑ _i : Fin m, (2 * τ) ≤ ∑ i : Fin m,
        |(toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₁) p₁ -
          toMatrix (layerChamberPullback L 0 id contDiffOn_id g F₂) p₂) i i| := by
      rw [hsum_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [τ]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
      field_simp [hm_ne]
      rfl
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le ⟨i₀, Finset.mem_univ i₀⟩ hsum_le
    exact ⟨i, lt_of_lt_of_le (by linarith) hi⟩
  obtain ⟨i, hi⟩ := hex
  exact ⟨habs, htrace_eq, ⟨i, i, hi⟩, fun hle ↦ not_lt.2 (hle i i) hi⟩

end MetricJumpThreshold

/-! ### Leaky ReLU Hyperplane Equivalence (`prop:relu_network_equivalence_classes`) -/

section LeakyReLU

/-- Leaky ReLU scalar activation with negative slope `c : ℝ` and positive slope `1`,
abbreviating `SpecialActivation.leakyReluFn`. -/
noncomputable abbrev leakyRelu (c x : ℝ) : ℝ := SpecialActivation.leakyReluFn c x

lemma leakyRelu_def (c x : ℝ) : leakyRelu c x = if 0 ≤ x then x else c * x :=
  SpecialActivation.leakyReluFn_def c x

lemma leakyRelu_eq_ite_lt (c x : ℝ) : leakyRelu c x = if x < 0 then c * x else x := by
  rw [leakyRelu_def]
  split_ifs with h1 h2 h2
  · exact absurd h2 (not_lt.2 h1)
  · rfl
  · rfl
  · exact absurd (not_lt.1 h2) h1

lemma contDiffOn_leakyRelu_compl_zero (c : ℝ) : ContDiffOn ℝ ⊤ (leakyRelu c) ({(0 : ℝ)}ᶜ) := by
  intro x hx; rcases lt_or_gt_of_ne (by simpa using hx) with hn | hp
  · exact ((contDiffAt_const (c := c)).mul contDiffAt_id).contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hn)) fun _ hy ↦
        SpecialActivation.leakyReluFn_of_neg c hy)
      (SpecialActivation.leakyReluFn_of_neg c hn)
  · exact contDiffAt_id.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hp)) fun _ hy ↦
        SpecialActivation.leakyReluFn_of_nonneg c hy.le)
      (SpecialActivation.leakyReluFn_of_nonneg c hp.le)

lemma not_differentiableAt_leakyRelu_zero {c : ℝ} (hc : c ≠ 1) :
    ¬ DifferentiableAt ℝ (leakyRelu c) 0 :=
  SpecialActivation.not_differentiableAt_leakyReluFn_zero hc

lemma strictMono_leakyRelu {c : ℝ} (hc : 0 < c) : StrictMono (leakyRelu c) :=
  SpecialActivation.strictMono_leakyReluFn hc

/-- Leaky ReLU shares `layerArrangement L 0` and `layerNonDiffLocus L 0` with ReLU. -/
theorem leakyRelu_same_hyperplaneArrangement {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (∀ j x, HyperplaneArrangement.eval (layerArrangement L 0 j) x = L.eval x.ofLp j) ∧
    (∀ x, x ∈ layerNonDiffLocus L 0 ↔ ∃ j : Fin n, (∃ i, L.weight j i ≠ 0) ∧ L.eval x.ofLp j = 0) :=
  ⟨fun j x ↦ by simp, fun x ↦ by simp [mem_layerNonDiffLocus_iff]⟩

/-- For any slope `c`, `layerMap L (leakyRelu c)` is `C^∞` on `(layerNonDiffLocus L 0)ᶜ`. -/
theorem contDiffOn_layerMap_leakyRelu_compl {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (c : ℝ) : ContDiffOn ℝ ⊤ (layerMap L (leakyRelu c)) (layerNonDiffLocus L 0)ᶜ := by
  intro x hx
  have hpi : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin m) ↦
      fun j : Fin n ↦ leakyRelu c (L.eval y.ofLp j)) x := contDiffAt_pi.2 fun j ↦ by
    by_cases hj : ∃ i, L.weight j i ≠ 0
    · refine ((contDiffOn_leakyRelu_compl_zero c).contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds fun h0 ↦
          hx (Set.mem_biUnion hj (by simpa [eval_layerArrangement] using h0)))).comp x
        ((layerRowFun L j).toContinuousLinearMap.contDiff.add contDiff_const).contDiffAt
    · push Not at hj
      rw [show (fun y : EuclideanSpace ℝ (Fin m) ↦ leakyRelu c (L.eval y.ofLp j)) =
          fun _ ↦ leakyRelu c (L.bias j) from funext fun y ↦ by
        simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hj]]
      exact contDiffAt_const
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
    x hpi).contDiffWithinAt

private lemma isConst_of_piecewise_deriv_zero_away {ψ : ℝ → ℝ} {u₀ u₁ b : ℝ}
    (hu : u₀ < u₁) (hψ_cont : ContinuousOn ψ (Icc u₀ u₁))
    {k : ℕ} {τ : Fin (k + 2) → ℝ} (hτ0 : τ 0 = u₀) (hτlast : τ (Fin.last (k + 1)) = u₁)
    (hpieces : ∀ i : Fin (k + 1), DifferentiableOn ℝ ψ (Ioo (τ i.castSucc) (τ i.succ)))
    (hderiv : ∀ i : Fin (k + 1), ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ), ψ s ≠ b → deriv ψ s = 0) :
    ∀ s ∈ Icc u₀ u₁, ψ s = ψ u₀ := by
  intro s hs; by_contra hne
  obtain ⟨y, hy_oo, hy_not⟩ :=
    ((Ioo_infinite (min_lt_max.2 (Ne.symm hne))).sdiff (Set.finite_singleton b)).nonempty
  have hyb : y ≠ b := by simpa using hy_not
  have hy_hit : ∃ s₁ ∈ Icc u₀ u₁, ψ s₁ = y := by
    have hsub := hψ_cont.mono (Icc_subset_Icc_right hs.2)
    rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hlt
    · obtain ⟨s₁, hs₁, heq⟩ := intermediate_value_Icc hs.1 hsub
        ⟨(min_eq_left hlt.le).symm.trans_lt hy_oo.1 |>.le,
          (hy_oo.2.trans_eq (max_eq_right hlt.le)).le⟩
      exact ⟨s₁, Icc_subset_Icc_right hs.2 hs₁, heq⟩
    · obtain ⟨s₁, hs₁, heq⟩ := intermediate_value_Icc' hs.1 hsub
        ⟨(min_eq_right hlt.le).symm.trans_lt hy_oo.1 |>.le,
          (hy_oo.2.trans_eq (max_eq_left hlt.le)).le⟩
      exact ⟨s₁, Icc_subset_Icc_right hs.2 hs₁, heq⟩
  let S : Set (Icc u₀ u₁) := {t | ψ t.1 = y}
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.1 hψ_cont)
  have hseg : ∀ p q : ℝ, p < q → Icc p q ⊆ Icc u₀ u₁ → (∀ r : Fin (k + 2), τ r ∉ Ioo p q) →
      (∀ w ∈ Icc p q, ψ w ≠ b) → ψ p = ψ q := fun p q hpq hsub hno hnb ↦ by
    obtain ⟨i, _, _⟩ := mem_iUnion_Icc_of_partition hτ0 hτlast
      (hsub (⟨by linarith, by linarith⟩ : (p + q) / 2 ∈ Icc p q))
    have hi_sub : Ioo p q ⊆ Ioo (τ i.castSucc) (τ i.succ) := fun r hr ↦
      ⟨by_contra fun hle ↦ hno i.castSucc ⟨lt_of_lt_of_le hr.1 (not_lt.1 hle), by linarith [hr.2]⟩,
       by_contra fun hle ↦ hno i.succ ⟨by linarith [hr.1], lt_of_le_of_lt (not_lt.1 hle) hr.2⟩⟩
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ 0) hpq (hψ_cont.mono hsub)
      fun w hw ↦ by
        have hd := ((hpieces i).differentiableAt (isOpen_Ioo.mem_nhds (hi_sub hw))).hasDerivAt
        rwa [hderiv i w (hi_sub hw) (hnb w (Ioo_subset_Icc_self hw))] at hd
    rcases div_eq_zero_iff.1 hc.symm with h0 | h0
    exacts [by linarith, absurd h0 (sub_ne_zero.2 hpq.ne')]
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t ht; have hψt : ψ t.1 = y := ht
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1
      (hψ_cont t.1 t.2 (isClosed_singleton.isOpen_compl.mem_nhds (hψt ▸ hyb)))
    let P : Finset (Fin (k + 2)) := Finset.univ.filter fun j ↦ τ j ≠ t.1
    let δ : ℝ := if hP : P.Nonempty then min δ₁ (P.inf' hP fun j ↦ |τ j - t.1|) else δ₁
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs with hP
      · exact lt_min hδ₁ ((Finset.lt_inf'_iff hP).2 fun j hj ↦
          abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hj).2))
      · exact hδ₁
    have hno_part : ∀ j, τ j ∈ Ioo (t.1 - δ) (t.1 + δ) → τ j = t.1 := fun j hj ↦
      by_contra fun h ↦ have hjP : j ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        have hinf : δ ≤ |τ j - t.1| := by
          dsimp only [δ]; split_ifs with hP
          exacts [(min_le_right _ _).trans (Finset.inf'_le _ hjP), absurd ⟨j, hjP⟩ hP]
        not_lt.2 hinf (abs_lt.2 ⟨by linarith [hj.1], by linarith [hj.2]⟩)
    have hnb : ∀ w ∈ Icc u₀ u₁ ∩ Ioo (t.1 - δ) (t.1 + δ), ψ w ≠ b := fun w ⟨hw1, hw2⟩ ↦
      have hδ_le : δ ≤ δ₁ := by dsimp only [δ]; split_ifs; exacts [min_le_left _ _, le_rfl]
      hball₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hw2.1, hw2.2], hw1⟩
    refine Filter.mem_of_superset (((isOpen_Ioo (a := t.1 - δ) (b := t.1 + δ)).preimage
      continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩) fun r hr ↦ ?_
    rcases lt_trichotomy r.1 t.1 with h | he | h
    · exact (hseg r.1 t.1 h (Icc_subset_Icc r.2.1 t.2.2)
        (fun j hj ↦ absurd (hno_part j ⟨hr.1.trans hj.1, hj.2.trans (by linarith)⟩) hj.2.ne)
        fun w hw ↦ hnb w ⟨Icc_subset_Icc r.2.1 t.2.2 hw, by linarith [hr.1, hw.1],
          by linarith [hw.2]⟩).trans hψt
    · change ψ r.1 = y; rw [he, hψt]
    · exact (hseg t.1 r.1 h (Icc_subset_Icc t.2.1 r.2.2)
        (fun j hj ↦ absurd (hno_part j ⟨by linarith [hj.1], hj.2.trans hr.2⟩) hj.1.ne')
        fun w hw ↦ hnb w ⟨Icc_subset_Icc t.2.1 r.2.2 hw, by linarith [hw.1],
          by linarith [hw.2, hr.2]⟩).symm.trans hψt
  rcases @isClopen_iff _ _ (Subtype.preconnectedSpace isPreconnected_Icc) S |>.1
      ⟨hS_closed, hS_open⟩ with hE | hU_all
  · obtain ⟨s₁, hs₁, hψ₁⟩ := hy_hit
    exact absurd (hE ▸ hψ₁ : (⟨s₁, hs₁⟩ : Icc u₀ u₁) ∈ (∅ : Set (Icc u₀ u₁))) (notMem_empty _)
  · have hu0_eq : ψ u₀ = y := (by rw [hU_all]; trivial : (⟨u₀, left_mem_Icc.2 hu.le⟩ : _) ∈ S)
    rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hlt
    · have : ψ u₀ < y := (min_eq_left hlt.le).symm.trans_lt hy_oo.1; linarith
    · have : y < ψ u₀ := hy_oo.2.trans_eq (max_eq_left hlt.le); linarith

/-- For `c ≠ 0`, any coordinatewise admissible null curve keeps `layerMap L (leakyRelu c)` const. -/
theorem eq_of_coordwise_isAdmissibleNullCurveOn_leakyRelu {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) {c : ℝ} (hc : c ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} {u₀ u₁ : ℝ}
    (hγ : ∀ j : Fin n, IsAdmissibleNullCurveOn (layerRowFun L j)
      (fun t ↦ leakyRelu c (t + L.bias j)) γ u₀ u₁) :
    ∀ s ∈ Icc u₀ u₁, layerMap L (leakyRelu c) (γ s) = layerMap L (leakyRelu c) (γ u₀) := by
  intro s hs; ext j
  rcases hγ j with ⟨hγ_pc, k, τ, hτ0, hτlast, _, hpieces⟩
  have hψ_cont : ContinuousOn (layerRowFun L j ∘ γ) (Icc u₀ u₁) :=
    (layerRowFun L j).toContinuousLinearMap.continuous.comp_continuousOn hγ_pc.continuousOn
  have hψ_diff : ∀ i : Fin (k + 1),
      DifferentiableOn ℝ (layerRowFun L j ∘ γ) (Ioo (τ i.castSucc) (τ i.succ)) := fun i t ht ↦
    ((layerRowFun L j).toContinuousLinearMap.differentiableAt.comp t
      (((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero)).differentiableWithinAt
  have hderiv : ∀ i : Fin (k + 1), ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ),
      (layerRowFun L j ∘ γ) t ≠ -L.bias j → deriv (layerRowFun L j ∘ γ) t = 0 := by
    intro i t ht hne
    have hnz : layerRowFun L j (γ t) + L.bias j ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
    let σ : ℝ → ℝ := fun z ↦ leakyRelu c (z + L.bias j)
    have hσ_diff : DifferentiableAt ℝ σ (layerRowFun L j (γ t)) :=
      DifferentiableAt.comp (g := leakyRelu c) (f := fun z ↦ z + L.bias j) (layerRowFun L j (γ t))
        (((contDiffOn_leakyRelu_compl_zero c).contDiffAt
          (isClosed_singleton.isOpen_compl.mem_nhds hnz)).differentiableAt (by simp))
        (differentiableAt_id.add_const (L.bias j))
    have hγt := ((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    have h0 := (hpieces i).2 t ht hσ_diff
    rw [deriv_comp_eq_mul_deriv (layerRowFun L j) hγt hσ_diff] at h0
    have hσ_ne : deriv σ (layerRowFun L j (γ t)) ≠ 0 := by
      rcases lt_or_gt_of_ne hnz with hlt | hgt
      · have hnhds : σ =ᶠ[𝓝 (layerRowFun L j (γ t))] fun z ↦ c * (z + L.bias j) := by
          filter_upwards [Iio_mem_nhds (show layerRowFun L j (γ t) < -L.bias j by linarith)]
            with z hz; exact SpecialActivation.leakyReluFn_of_neg c (by linarith [mem_Iio.1 hz])
        rw [hnhds.deriv_eq]; simp [hc]
      · have hnhds : σ =ᶠ[𝓝 (layerRowFun L j (γ t))] fun z ↦ z + L.bias j := by
          filter_upwards [Ioi_mem_nhds (show -L.bias j < layerRowFun L j (γ t) by linarith)]
            with z hz
          exact SpecialActivation.leakyReluFn_of_nonneg c (by linarith [mem_Ioi.1 hz])
        rw [hnhds.deriv_eq]; simp
    exact (mul_eq_zero.1 h0).resolve_left hσ_ne
  have hconst := isConst_of_piecewise_deriv_zero_away
    hγ_pc.lt hψ_cont hτ0 hτlast hψ_diff hderiv s hs
  change leakyRelu c ((layerRowFun L j ∘ γ) s + L.bias j) =
    leakyRelu c ((layerRowFun L j ∘ γ) u₀ + L.bias j)
  rw [hconst]

end LeakyReLU

/-! ### Section 6.1 Witnesses for 2D and 3D ReLU Layers -/

section Sec61Witnesses

private lemma faceOfDimAt {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (a : ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∉ layerNonDiffLocus L a) :
    ∃ F : HyperplaneArrangement.FaceOfDim (layerArrangement L a)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))),
      p ∈ F.1.1 := by
  let F₀ := HyperplaneArrangement.faceAt (layerArrangement L a) p
  have hopen : IsOpen F₀.1 := by
    rw [show F₀.1 = ⋂ j : Fin n,
        {x | SignType.sign (HyperplaneArrangement.eval (layerArrangement L a j) x) =
          HyperplaneArrangement.signVector (layerArrangement L a) p j} by
      ext x; simp [F₀, funext_iff]]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        HyperplaneArrangement.eval (layerArrangement L a j) x :=
      (layerRowFun L j).toContinuousLinearMap.continuous.sub continuous_const
    by_cases hj : ∃ i, L.weight j i ≠ 0
    · have hne : HyperplaneArrangement.eval (layerArrangement L a j) p ≠ 0 := fun h0 ↦
        hp (Set.mem_biUnion hj h0)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp_rw [HyperplaneArrangement.signVector_apply, sign_neg hlt, sign_eq_neg_one_iff]
        exact isOpen_lt hcont continuous_const
      · simp_rw [HyperplaneArrangement.signVector_apply, sign_pos hgt, sign_eq_one_iff]
        exact isOpen_lt continuous_const hcont
    · push Not at hj
      have hconst : ∀ x, HyperplaneArrangement.eval (layerArrangement L a j) x = L.bias j - a := by
        intro x
        simp [eval_layerArrangement, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
          dotProduct, hj]
      simp_rw [HyperplaneArrangement.signVector_apply, hconst]
      simp
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 hopen p (HyperplaneArrangement.self_mem_faceOfPoint _ p)
  have hdim : HyperplaneArrangement.faceDim F₀.1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [HyperplaneArrangement.faceDim_def, finrank_euclideanSpace_fin]
    exact finrank_vectorSpan_eq_of_ball_subset hr hball
  exact ⟨⟨F₀, hdim⟩, HyperplaneArrangement.self_mem_faceOfPoint _ p⟩

private lemma rank_single_row_eq_one {m : ℕ} (L : NeuralNetwork.AffineLayer m 1)
    {i₀ : Fin m} (hi₀ : L.weight 0 i₀ ≠ 0) : L.weight.rank = 1 := by
  rw [← finrank_range_affineEuclidLinear]
  have htop : LinearMap.range (affineEuclidLinear L.weight).toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨(y 0 / L.weight 0 i₀) • EuclideanSpace.single i₀ 1, ?_⟩
    change affineEuclidLinear L.weight ((y 0 / L.weight 0 i₀) • EuclideanSpace.single i₀ 1) = y
    apply PiLp.ext
    intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, affineEuclidLinear_apply]
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact div_mul_cancel₀ _ hi₀
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- 2D single-neuron ReLU layer `f(x, y) = relu(x - y)` from Section 6.1 (`A = !![1, -1]`). -/
def relu2DExampleLayer : NeuralNetwork.AffineLayer 2 1 where
  weight := !![1, -1]
  bias := 0

/-- Section 6.1 2D ReLU witness (`A = !![1, -1]`): active points `(-0.98, -2.45)` and
`(0.02, -1.45)` share a `1`-dimensional fiber (`NullCurveEquiv`) with pullback matrix
`!![1, -1; -1, 1]`; inactive points `(-1.45, 1.30)` and `(0.2, 1)` lie in a `2`-dimensional null
chamber with zero pullback matrix; and the two chambers are separated by both metric matrices and
layer outputs. -/
theorem relu2DExample_witness :
    let gEuc := ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0
    let pAct₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-0.98, -2.45]
    let pAct₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.02, -1.45]
    let pInact₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1.45, 1.30]
    let pInact₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.2, 1]
    ∃ (FAct FInact : HyperplaneArrangement.FaceOfDim (layerArrangement relu2DExampleLayer 0)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
      (hA₁ : pAct₁ ∈ FAct.1.1) (hA₂ : pAct₂ ∈ FAct.1.1)
      (hI₁ : pInact₁ ∈ FInact.1.1) (hI₂ : pInact₂ ∈ FInact.1.1),
      Module.finrank ℝ
        ((layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct).nullSubspace
          ⟨pAct₁, hA₁⟩) = 1 ∧
      Module.finrank ℝ
        ((layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact).nullSubspace
          ⟨pInact₁, hI₁⟩) = 2 ∧
      NullCurveEquiv (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct)
        ⟨pAct₁, hA₁⟩ ⟨pAct₂, hA₂⟩ ∧
      NullCurveEquiv (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact)
        ⟨pInact₁, hI₁⟩ ⟨pInact₂, hI₂⟩ ∧
      toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ =
        !![1, -1; -1, 1] ∧
      toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact) ⟨pInact₁,
        hI₁⟩ = 0 ∧
      toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ ≠
        toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact) ⟨pInact₁,
          hI₁⟩ ∧
      layerMap relu2DExampleLayer (halfZeroAct 0 id) pAct₁ ≠
        layerMap relu2DExampleLayer (halfZeroAct 0 id) pInact₁ := by
  intro gEuc pAct₁ pAct₂ pInact₁ pInact₂
  have hev : ∀ (x : EuclideanSpace ℝ (Fin 2)), relu2DExampleLayer.eval x.ofLp 0 = x 0 - x 1 := by
    intro x
    simp [relu2DExampleLayer, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  have hnot_A₁ : pAct₁ ∉ layerNonDiffLocus relu2DExampleLayer 0 := by
    simp only [mem_layerNonDiffLocus_iff, eval_layerArrangement, sub_zero, not_exists, not_and]
    intro j _ h0
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [hev] at h0; simp [pAct₁] at h0; norm_num at h0
  have hnot_I₁ : pInact₁ ∉ layerNonDiffLocus relu2DExampleLayer 0 := by
    simp only [mem_layerNonDiffLocus_iff, eval_layerArrangement, sub_zero, not_exists, not_and]
    intro j _ h0
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [hev] at h0; simp [pInact₁] at h0; norm_num at h0
  obtain ⟨FAct, hA₁⟩ := faceOfDimAt relu2DExampleLayer 0 hnot_A₁
  obtain ⟨FInact, hI₁⟩ := faceOfDimAt relu2DExampleLayer 0 hnot_I₁
  have hs_A : HyperplaneArrangement.signOfFace (layerArrangement relu2DExampleLayer 0) FAct.1 0 =
    1 := by
    rw [congrFun (HyperplaneArrangement.signOfFace_eq_signVector hA₁) 0,
      HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero]
    exact sign_pos (by simp [pAct₁]; norm_num)
  have hs_I :
      HyperplaneArrangement.signOfFace (layerArrangement relu2DExampleLayer 0) FInact.1 0 = -1 := by
    rw [congrFun (HyperplaneArrangement.signOfFace_eq_signVector hI₁) 0,
      HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero]
    exact sign_neg (by simp [pInact₁]; norm_num)
  have hA₂ : pAct₂ ∈ FAct.1.1 := by
    rw [← HyperplaneArrangement.faceOfSign_signOfFace _ FAct.1,
      HyperplaneArrangement.mem_faceOfSign_iff]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero, hs_A]
    exact sign_pos (by simp [pAct₂]; norm_num)
  have hI₂ : pInact₂ ∈ FInact.1.1 := by
    rw [← HyperplaneArrangement.faceOfSign_signOfFace _ FInact.1,
      HyperplaneArrangement.mem_faceOfSign_iff]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero, hs_I]
    exact sign_neg (by simp [pInact₂]; norm_num)
  have hrank : relu2DExampleLayer.weight.rank = 1 :=
    rank_single_row_eq_one relu2DExampleLayer (i₀ := 0) (by simp [relu2DExampleLayer])
  have hdimA :
      Module.finrank ℝ
        ((layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct).nullSubspace
          ⟨pAct₁, hA₁⟩) = 1 := by
    have h1 := finrank_ker_pullback_relu_allActive relu2DExampleLayer gEuc (isPosDef_ofEuclidean 0)
      FAct ⟨pAct₁, hA₁⟩ fun j ↦ by
        obtain rfl : j = 0 := Fin.eq_zero j; rw [hev]; simp [pAct₁]; norm_num
    rw [hrank] at h1; omega
  have hdimI :
      Module.finrank ℝ
        ((layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact).nullSubspace
          ⟨pInact₁, hI₁⟩) = 2 := by
    have h1 := finrank_ker_pullback_chamber_eq_of_isPosDef relu2DExampleLayer 0 id contDiffOn_id
      gEuc (isPosDef_ofEuclidean 0) FInact ⟨pInact₁, hI₁⟩
    have hfd0 : fderiv ℝ (layerMap relu2DExampleLayer (halfZeroAct 0 id)) pInact₁ = 0 := by
      rw [fderiv_layerMap_relu_chamber relu2DExampleLayer FInact hI₁]
      ext v j; obtain rfl : j = 0 := Fin.eq_zero j
      simp [affineEuclidLinear_apply, hs_I]
    rw [hfd0] at h1
    have hbot : LinearMap.range (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 1)).toLinearMap = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun y ⟨v, hv⟩ ↦ hv.symm
    rw [hbot, finrank_bot, add_zero] at h1; exact h1
  have hncA : NullCurveEquiv
      (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct)
      ⟨pAct₁, hA₁⟩ ⟨pAct₂, hA₂⟩ := by
    rw [← layerMap_relu_eq_iff_nullCurveEquiv_chamber relu2DExampleLayer gEuc
      (isPosDef_ofEuclidean 0) FAct ⟨pAct₁, hA₁⟩ ⟨pAct₂, hA₂⟩]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [layerMap_apply, layerMap_apply, hev, hev,
      halfZeroAct_of_gt (by simp [pAct₁]; norm_num),
      halfZeroAct_of_gt (by simp [pAct₂]; norm_num)]
    simp [pAct₁, pAct₂]; norm_num
  have hncI : NullCurveEquiv
      (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact)
      ⟨pInact₁, hI₁⟩ ⟨pInact₂, hI₂⟩ := by
    rw [← layerMap_relu_eq_iff_nullCurveEquiv_chamber relu2DExampleLayer gEuc
      (isPosDef_ofEuclidean 0) FInact ⟨pInact₁, hI₁⟩ ⟨pInact₂, hI₂⟩]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [layerMap_apply, layerMap_apply, hev, hev,
      halfZeroAct_of_le (by simp [pInact₁]; norm_num),
      halfZeroAct_of_le (by simp [pInact₂]; norm_num)]
  have hmatA :
      toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ =
        !![1, -1; -1, 1] := by
    ext r c
    rw [toMatrix_layerChamberPullback_relu_of_constDiag relu2DExampleLayer gEuc
      (fun _ i j hij ↦ by
        simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form, PiLp.inner_apply,
          PiLp.single_apply, hij])
      (fun _ _ k ↦ by simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form])
      FAct ⟨pAct₁, hA₁⟩ r c]
    have hg00 : toMatrixAmbient gEuc 0 0 0 = 1 := by
      simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hs_A, ↓reduceIte,
      hg00, one_mul]
    fin_cases r <;> fin_cases c <;> simp [relu2DExampleLayer]
  have hmatI :
      toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact) ⟨pInact₁,
        hI₁⟩ =
        0 := by
    ext r c
    rw [toMatrix_layerChamberPullback_relu_of_constDiag relu2DExampleLayer gEuc
      (fun _ i j hij ↦ by
        simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form, PiLp.inner_apply,
          PiLp.single_apply, hij])
      (fun _ _ k ↦ by simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form])
      FInact ⟨pInact₁, hI₁⟩ r c]
    simp [hs_I]
  have hmat_ne :
      toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ ≠
        toMatrix (layerChamberPullback relu2DExampleLayer 0 id contDiffOn_id gEuc FInact)
          ⟨pInact₁, hI₁⟩ := by
    rw [hmatA, hmatI]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    norm_num at h00
  have hout_ne :
      layerMap relu2DExampleLayer (halfZeroAct 0 id) pAct₁ ≠
        layerMap relu2DExampleLayer (halfZeroAct 0 id) pInact₁ := by
    intro h0
    have hcomp := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
    rw [layerMap_apply, layerMap_apply, hev, hev,
      halfZeroAct_of_gt (by simp [pAct₁]; norm_num),
      halfZeroAct_of_le (by simp [pInact₁]; norm_num)] at hcomp
    simp [pAct₁] at hcomp; norm_num at hcomp
  exact ⟨FAct, FInact, hA₁, hA₂, hI₁, hI₂, hdimA, hdimI, hncA, hncI, hmatA, hmatI,
    hmat_ne, hout_ne⟩

/-- 3D single-neuron ReLU layer `f(x, y, z) = relu(x - y + z)` from Section 6.1
(`A = !![1, -1, 1]`). -/
def relu3DExampleLayer : NeuralNetwork.AffineLayer 3 1 where
  weight := !![1, -1, 1]
  bias := 0

/-- Section 6.1 3D ReLU witness (`A = !![1, -1, 1]`): active points `(1.85, 1.30, 1.50)` and
`(1, 1, 2.05)` lie on the plane `x - y + z = 2.05` (`NullCurveEquiv`) with `2`-dimensional null
subspace and pullback matrix `!![1, -1, 1; -1, 1, -1; 1, -1, 1]`; inactive points `(1.85, 1.3, -1)`
and `(0, 1, 0)` lie in the `3`-dimensional null chamber with zero pullback matrix; and the two
chambers are separated by both metric matrices and layer outputs. -/
theorem relu3DExample_witness :
    let gEuc := ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0
    let pAct₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1.85, 1.30, 1.50]
    let pAct₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 2.05]
    let pInact₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1.85, 1.3, -1]
    let pInact₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    ∃ (FAct FInact : HyperplaneArrangement.FaceOfDim (layerArrangement relu3DExampleLayer 0)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (hA₁ : pAct₁ ∈ FAct.1.1) (hA₂ : pAct₂ ∈ FAct.1.1)
      (hI₁ : pInact₁ ∈ FInact.1.1) (hI₂ : pInact₂ ∈ FInact.1.1),
      Module.finrank ℝ
        ((layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct).nullSubspace
          ⟨pAct₁, hA₁⟩) = 2 ∧
      Module.finrank ℝ
        ((layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact).nullSubspace
          ⟨pInact₁, hI₁⟩) = 3 ∧
      NullCurveEquiv (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct)
        ⟨pAct₁, hA₁⟩ ⟨pAct₂, hA₂⟩ ∧
      NullCurveEquiv (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact)
        ⟨pInact₁, hI₁⟩ ⟨pInact₂, hI₂⟩ ∧
      toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ =
        !![1, -1, 1; -1, 1, -1; 1, -1, 1] ∧
      toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact) ⟨pInact₁,
        hI₁⟩ = 0 ∧
      toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ ≠
        toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact) ⟨pInact₁,
          hI₁⟩ ∧
      layerMap relu3DExampleLayer (halfZeroAct 0 id) pAct₁ ≠
        layerMap relu3DExampleLayer (halfZeroAct 0 id) pInact₁ := by
  intro gEuc pAct₁ pAct₂ pInact₁ pInact₂
  have hev : ∀ (x : EuclideanSpace ℝ (Fin 3)),
      relu3DExampleLayer.eval x.ofLp 0 = x 0 - x 1 + x 2 := by
    intro x
    simp [relu3DExampleLayer, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have hnot_A₁ : pAct₁ ∉ layerNonDiffLocus relu3DExampleLayer 0 := by
    simp only [mem_layerNonDiffLocus_iff, eval_layerArrangement, sub_zero, not_exists, not_and]
    intro j _ h0
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [hev] at h0; simp [pAct₁] at h0; norm_num at h0
  have hnot_I₁ : pInact₁ ∉ layerNonDiffLocus relu3DExampleLayer 0 := by
    simp only [mem_layerNonDiffLocus_iff, eval_layerArrangement, sub_zero, not_exists, not_and]
    intro j _ h0
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [hev] at h0; simp [pInact₁] at h0; norm_num at h0
  obtain ⟨FAct, hA₁⟩ := faceOfDimAt relu3DExampleLayer 0 hnot_A₁
  obtain ⟨FInact, hI₁⟩ := faceOfDimAt relu3DExampleLayer 0 hnot_I₁
  have hs_A : HyperplaneArrangement.signOfFace (layerArrangement relu3DExampleLayer 0) FAct.1 0 =
    1 := by
    rw [congrFun (HyperplaneArrangement.signOfFace_eq_signVector hA₁) 0,
      HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero]
    exact sign_pos (by simp [pAct₁]; norm_num)
  have hs_I :
      HyperplaneArrangement.signOfFace (layerArrangement relu3DExampleLayer 0) FInact.1 0 = -1 := by
    rw [congrFun (HyperplaneArrangement.signOfFace_eq_signVector hI₁) 0,
      HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero]
    exact sign_neg (by simp [pInact₁]; norm_num)
  have hA₂ : pAct₂ ∈ FAct.1.1 := by
    rw [← HyperplaneArrangement.faceOfSign_signOfFace _ FAct.1,
      HyperplaneArrangement.mem_faceOfSign_iff]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero, hs_A]
    exact sign_pos (by simp [pAct₂]; norm_num)
  have hI₂ : pInact₂ ∈ FInact.1.1 := by
    rw [← HyperplaneArrangement.faceOfSign_signOfFace _ FInact.1,
      HyperplaneArrangement.mem_faceOfSign_iff]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [HyperplaneArrangement.signVector_apply, eval_layerArrangement, hev, sub_zero, hs_I]
    exact sign_neg (by simp [pInact₂])
  have hrank : relu3DExampleLayer.weight.rank = 1 :=
    rank_single_row_eq_one relu3DExampleLayer (i₀ := 0) (by simp [relu3DExampleLayer])
  have hdimA :
      Module.finrank ℝ
        ((layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct).nullSubspace
          ⟨pAct₁, hA₁⟩) = 2 := by
    have h1 := finrank_ker_pullback_relu_allActive relu3DExampleLayer gEuc (isPosDef_ofEuclidean 0)
      FAct ⟨pAct₁, hA₁⟩ fun j ↦ by
        obtain rfl : j = 0 := Fin.eq_zero j; rw [hev]; simp [pAct₁]; norm_num
    rw [hrank] at h1; omega
  have hdimI :
      Module.finrank ℝ
        ((layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact).nullSubspace
          ⟨pInact₁, hI₁⟩) = 3 := by
    have h1 := finrank_ker_pullback_chamber_eq_of_isPosDef relu3DExampleLayer 0 id contDiffOn_id
      gEuc (isPosDef_ofEuclidean 0) FInact ⟨pInact₁, hI₁⟩
    have hfd0 : fderiv ℝ (layerMap relu3DExampleLayer (halfZeroAct 0 id)) pInact₁ = 0 := by
      rw [fderiv_layerMap_relu_chamber relu3DExampleLayer FInact hI₁]
      ext v j; obtain rfl : j = 0 := Fin.eq_zero j
      simp [affineEuclidLinear_apply, hs_I]
    rw [hfd0] at h1
    have hbot : LinearMap.range (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 1)).toLinearMap = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun y ⟨v, hv⟩ ↦ hv.symm
    rw [hbot, finrank_bot, add_zero] at h1; exact h1
  have hncA : NullCurveEquiv
      (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct)
      ⟨pAct₁, hA₁⟩ ⟨pAct₂, hA₂⟩ := by
    rw [← layerMap_relu_eq_iff_nullCurveEquiv_chamber relu3DExampleLayer gEuc
      (isPosDef_ofEuclidean 0) FAct ⟨pAct₁, hA₁⟩ ⟨pAct₂, hA₂⟩]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [layerMap_apply, layerMap_apply, hev, hev,
      halfZeroAct_of_gt (by simp [pAct₁]; norm_num),
      halfZeroAct_of_gt (by simp [pAct₂]; norm_num)]
    simp [pAct₁, pAct₂]; norm_num
  have hncI : NullCurveEquiv
      (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact)
      ⟨pInact₁, hI₁⟩ ⟨pInact₂, hI₂⟩ := by
    rw [← layerMap_relu_eq_iff_nullCurveEquiv_chamber relu3DExampleLayer gEuc
      (isPosDef_ofEuclidean 0) FInact ⟨pInact₁, hI₁⟩ ⟨pInact₂, hI₂⟩]
    ext j; obtain rfl : j = 0 := Fin.eq_zero j
    rw [layerMap_apply, layerMap_apply, hev, hev,
      halfZeroAct_of_le (by simp [pInact₁]; norm_num),
      halfZeroAct_of_le (by simp [pInact₂])]
  have hmatA :
      toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ =
        !![1, -1, 1; -1, 1, -1; 1, -1, 1] := by
    ext r c
    rw [toMatrix_layerChamberPullback_relu_of_constDiag relu3DExampleLayer gEuc
      (fun _ i j hij ↦ by
        simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form, PiLp.inner_apply,
          PiLp.single_apply, hij])
      (fun _ _ k ↦ by simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form])
      FAct ⟨pAct₁, hA₁⟩ r c]
    have hg00 : toMatrixAmbient gEuc 0 0 0 = 1 := by
      simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hs_A, ↓reduceIte,
      hg00, one_mul]
    fin_cases r <;> fin_cases c <;> simp [relu3DExampleLayer]
  have hmatI :
      toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact) ⟨pInact₁,
        hI₁⟩ =
        0 := by
    ext r c
    rw [toMatrix_layerChamberPullback_relu_of_constDiag relu3DExampleLayer gEuc
      (fun _ i j hij ↦ by
        simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form, PiLp.inner_apply,
          PiLp.single_apply, hij])
      (fun _ _ k ↦ by simp [gEuc, toMatrixAmbient_apply, ofEuclidean_form])
      FInact ⟨pInact₁, hI₁⟩ r c]
    simp [hs_I]
  have hmat_ne :
      toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FAct) ⟨pAct₁, hA₁⟩ ≠
        toMatrix (layerChamberPullback relu3DExampleLayer 0 id contDiffOn_id gEuc FInact)
          ⟨pInact₁, hI₁⟩ := by
    rw [hmatA, hmatI]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h0
    norm_num at h00
  have hout_ne :
      layerMap relu3DExampleLayer (halfZeroAct 0 id) pAct₁ ≠
        layerMap relu3DExampleLayer (halfZeroAct 0 id) pInact₁ := by
    intro h0
    have hcomp := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
    rw [layerMap_apply, layerMap_apply, hev, hev,
      halfZeroAct_of_gt (by simp [pAct₁]; norm_num),
      halfZeroAct_of_le (by simp [pInact₁]; norm_num)] at hcomp
    simp [pAct₁] at hcomp; norm_num at hcomp
  exact ⟨FAct, FInact, hA₁, hA₂, hI₁, hI₂, hdimA, hdimI, hncA, hncI, hmatA, hmatI,
    hmat_ne, hout_ne⟩

end Sec61Witnesses

end

end Papers.arxiv_2404_06104
