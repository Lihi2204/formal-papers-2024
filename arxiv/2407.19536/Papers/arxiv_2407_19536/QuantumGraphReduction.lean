module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.UnitaryProperties
public import Papers.arxiv_2407_19536.QuantumGraphs
public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantum Graph Reduction, Theorem 4, and Block Schur Formula

Formalizes Section 3 of the paper: Definition 3 (`reducedMetricGraph`), Theorem 4
(`graphScattering_reducedMetricGraph`), sequential pairing order-independence (`CombIso`,
`graphScattering_reducedSequential_*`), block Schur `(3.12)` (`eq:2.12`) for operators and
unitary matrices, and the 5-to-3 reduction example of Figure 3 (`FIG3.pdf`).

## Main declarations

* `Papers.arxiv_2407_19536.reducedMetricGraph`,
  `Papers.arxiv_2407_19536.reducedMetricGraph_card_ray` — reduced metric graph (`df:3`).
* `Papers.arxiv_2407_19536.graphScattering_reducedMetricGraph` — Theorem 4 (`th:5`):
  `S' = Ω · S` via Helmholtz wavefunction continuity.
* `Papers.arxiv_2407_19536.reducedMetricGraph_seq₁₂_combIso_sim`,
  `Papers.arxiv_2407_19536.reducedMetricGraph_seq₁₂_combIso_seq₂₁`,
  `Papers.arxiv_2407_19536.graphScattering_reducedSequential_eq_simultaneous`,
  `Papers.arxiv_2407_19536.graphScattering_reducedSequential_comm` —
  sequential pairing order-independence.
* `Papers.arxiv_2407_19536.unitaryReduction_toContinuousLinearMap_eq_blockSchur`,
  `Papers.arxiv_2407_19536.schurReductionMatrix`,
  `Papers.arxiv_2407_19536.unitaryReduction_matrix_eq_schur`,
  `Papers.arxiv_2407_19536.schurReductionMatrix_mem_unitaryGroup` — block Schur `(3.12)`
  (`eq:2.12`).
* `Papers.arxiv_2407_19536.fig3RayEquiv`, `Papers.arxiv_2407_19536.fig3PairingMatrix`,
  `Papers.arxiv_2407_19536.fig3_reducedScattering_schur` — 5-to-3 graph reduction (`FIG3.pdf`).

## Source correspondence

* `paper.v2.tex` Section 3: Def. 3 (`df:3`, lines 1725-1735), order independence (1737-1740), `Ω`
  (1742-1786), Theorem 4 (`th:5`, lines 1790-1844), `FIG3.pdf` (1846-1856), and `(3.12)`
  (`eq:2.12`, lines 1858-1888), `arXiv:2407.19536v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open Matrix
open scoped ComplexOrder InnerProductSpace Papers.arxiv_2407_19536

section GraphReductionDef

section MetricReduction

variable {V BEdge Ray Ray' Pair : Type*} (G : MetricGraph V BEdge Ray)
  (eRay : Ray ≃ Ray' ⊕ (Pair × Bool)) (len : Pair → ℝ) (hlen : ∀ p, 0 < len p)

/-- Reduced metric multigraph `G'` obtained from `G` by pairing external rays
`eRay.symm (.inr (p, false))` and `eRay.symm (.inr (p, true))` into internal bounded edges
`.inr p` of positive length `len p` (`df:3`, L1725-1735). -/
@[expose] def reducedMetricGraph : MetricGraph V (BEdge ⊕ Pair) Ray' where
  src := Sum.elim G.src (fun p ↦ G.rayOrigin (eRay.symm (.inr (p, false))))
  tgt := Sum.elim G.tgt (fun p ↦ G.rayOrigin (eRay.symm (.inr (p, true))))
  edgeLenPos := Sum.elim G.edgeLenPos (fun p ↦ ⟨len p, hlen p⟩)
  rayOrigin := fun r' ↦ G.rayOrigin (eRay.symm (.inl r'))

@[simp] theorem reducedMetricGraph_src_inl (e : BEdge) :
    (reducedMetricGraph G eRay len hlen).src (.inl e) = G.src e := by rfl
@[simp] theorem reducedMetricGraph_src_inr (p : Pair) : (reducedMetricGraph G eRay len hlen).src
    (.inr p) = G.rayOrigin (eRay.symm (.inr (p, false))) := by rfl
@[simp] theorem reducedMetricGraph_tgt_inl (e : BEdge) :
    (reducedMetricGraph G eRay len hlen).tgt (.inl e) = G.tgt e := by rfl
@[simp] theorem reducedMetricGraph_tgt_inr (p : Pair) : (reducedMetricGraph G eRay len hlen).tgt
    (.inr p) = G.rayOrigin (eRay.symm (.inr (p, true))) := by rfl
@[simp] theorem reducedMetricGraph_edgeLen_inl (e : BEdge) :
    (reducedMetricGraph G eRay len hlen).edgeLen (.inl e) = G.edgeLen e := by rfl
@[simp] theorem reducedMetricGraph_edgeLen_inr (p : Pair) :
    (reducedMetricGraph G eRay len hlen).edgeLen (.inr p) = len p := by rfl
@[simp] theorem reducedMetricGraph_rayOrigin (r' : Ray') :
    (reducedMetricGraph G eRay len hlen).rayOrigin r' = G.rayOrigin (eRay.symm (.inl r')) := by rfl

end MetricReduction

/-- Ray-count identity `|Ray| = |Ray'| + 2 |Pair|` under external-line pairing (`df:3`). -/
theorem reducedMetricGraph_card_ray {Ray Ray' Pair : Type*} [Fintype Ray] [Fintype Ray']
    [Fintype Pair] (eRay : Ray ≃ Ray' ⊕ (Pair × Bool)) :
    Fintype.card Ray = Fintype.card Ray' + 2 * Fintype.card Pair := by
  rw [Fintype.card_congr eRay, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, mul_comm]

section MetricIncid

variable {V BEdge Ray Ray' Pair : Type*} (G : MetricGraph V BEdge Ray)
  (eRay : Ray ≃ Ray' ⊕ (Pair × Bool)) (len : Pair → ℝ) (hlen : ∀ p, 0 < len p)

private lemma incidHalfEdge_ray_congr {R : Type*} {G₀ : MetricGraph V BEdge R} {a b : R}
    (h : a = b) {v : V} (ha : G₀.rayOrigin a = v) (hb : G₀.rayOrigin b = v) :
    (MetricGraph.IncidHalfEdge.ray a ha : G₀.IncidHalfEdge v) = .ray b hb := by subst h; rfl

private def reducedHalfEdgeOfRay {v : V} (r : Ray) (hr : G.rayOrigin r = v) :
    (reducedMetricGraph G eRay len hlen).IncidHalfEdge v :=
  match h : eRay r with
  | .inl r' => .ray r' (by rw [reducedMetricGraph_rayOrigin, ← h, eRay.symm_apply_apply, hr])
  | .inr (p, false) => .outEdge (.inr p)
      (by rw [reducedMetricGraph_src_inr, ← h, eRay.symm_apply_apply, hr])
  | .inr (p, true) => .inEdge (.inr p)
      (by rw [reducedMetricGraph_tgt_inr, ← h, eRay.symm_apply_apply, hr])

private lemma reducedHalfEdgeOfRay_inl {v : V} {r : Ray} (hr : G.rayOrigin r = v) {r' : Ray'}
    (h : eRay r = .inl r') : reducedHalfEdgeOfRay G eRay len hlen r hr =
      .ray r' (by rw [reducedMetricGraph_rayOrigin, ← h, eRay.symm_apply_apply, hr]) := by
  dsimp only [reducedHalfEdgeOfRay]; split
  · next h' => obtain rfl := Sum.inl.inj (h.symm.trans h'); rfl
  all_goals exact absurd (h.symm.trans ‹_›) (by simp)

private lemma reducedHalfEdgeOfRay_inr_false {v : V} {r : Ray} (hr : G.rayOrigin r = v)
    {p : Pair} (h : eRay r = .inr (p, false)) : reducedHalfEdgeOfRay G eRay len hlen r hr =
      .outEdge (.inr p)
        (by rw [reducedMetricGraph_src_inr, ← h, eRay.symm_apply_apply, hr]) := by
  dsimp only [reducedHalfEdgeOfRay]; split <;> first
    | (obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inr.inj (h.symm.trans ‹_›)); rfl)
    | exact absurd (h.symm.trans ‹_›) (by simp)

private lemma reducedHalfEdgeOfRay_inr_true {v : V} {r : Ray} (hr : G.rayOrigin r = v)
    {p : Pair} (h : eRay r = .inr (p, true)) : reducedHalfEdgeOfRay G eRay len hlen r hr =
      .inEdge (.inr p)
        (by rw [reducedMetricGraph_tgt_inr, ← h, eRay.symm_apply_apply, hr]) := by
  dsimp only [reducedHalfEdgeOfRay]; split <;> first
    | (obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inr.inj (h.symm.trans ‹_›)); rfl)
    | exact absurd (h.symm.trans ‹_›) (by simp)

/-- Canonical bijection between incident half-edges at `v` in `G` and in
`reducedMetricGraph G eRay len hlen`. -/
def reducedIncidHalfEdgeEquiv (v : V) :
    G.IncidHalfEdge v ≃ (reducedMetricGraph G eRay len hlen).IncidHalfEdge v where
  toFun | .outEdge e he => .outEdge (.inl e) he | .inEdge e he => .inEdge (.inl e) he
        | .ray r hr => reducedHalfEdgeOfRay G eRay len hlen r hr
  invFun | .outEdge (.inl e) he => .outEdge e he
         | .outEdge (.inr p) hp => .ray (eRay.symm (.inr (p, false))) hp
         | .inEdge (.inl e) he => .inEdge e he
         | .inEdge (.inr p) hp => .ray (eRay.symm (.inr (p, true))) hp
         | .ray r' hr' => .ray (eRay.symm (.inl r')) hr'
  left_inv
    | .outEdge _ _ | .inEdge _ _ => rfl
    | .ray r hr => by
      dsimp only; rcases h : eRay r with r' | ⟨p, b⟩
      · rw [reducedHalfEdgeOfRay_inl G eRay len hlen hr h]
        exact incidHalfEdge_ray_congr (eRay.symm_apply_eq.mpr h.symm) _ hr
      · cases b <;> [rw [reducedHalfEdgeOfRay_inr_false G eRay len hlen hr h];
          rw [reducedHalfEdgeOfRay_inr_true G eRay len hlen hr h]] <;>
          exact incidHalfEdge_ray_congr (eRay.symm_apply_eq.mpr h.symm) _ hr
  right_inv
    | .outEdge (.inl _) _ | .inEdge (.inl _) _ => rfl
    | .outEdge (.inr _) hp =>
      reducedHalfEdgeOfRay_inr_false G eRay len hlen hp (eRay.apply_symm_apply _)
    | .inEdge (.inr _) hp =>
      reducedHalfEdgeOfRay_inr_true G eRay len hlen hp (eRay.apply_symm_apply _)
    | .ray _ hr' => reducedHalfEdgeOfRay_inl G eRay len hlen hr' (eRay.apply_symm_apply _)

@[simp] theorem reducedIncidHalfEdgeEquiv_symm_outEdge_inl {v : V} (e : BEdge) (he : G.src e = v) :
    (reducedIncidHalfEdgeEquiv G eRay len hlen v).symm (.outEdge (.inl e) he) =
      .outEdge e he := by rfl
@[simp] theorem reducedIncidHalfEdgeEquiv_symm_outEdge_inr {v : V} (p : Pair)
    (hp : (reducedMetricGraph G eRay len hlen).src (.inr p) = v) :
    (reducedIncidHalfEdgeEquiv G eRay len hlen v).symm (.outEdge (.inr p) hp) =
      .ray (eRay.symm (.inr (p, false))) hp := by rfl
@[simp] theorem reducedIncidHalfEdgeEquiv_symm_inEdge_inl {v : V} (e : BEdge) (he : G.tgt e = v) :
    (reducedIncidHalfEdgeEquiv G eRay len hlen v).symm (.inEdge (.inl e) he) =
      .inEdge e he := by rfl
@[simp] theorem reducedIncidHalfEdgeEquiv_symm_inEdge_inr {v : V} (p : Pair)
    (hp : (reducedMetricGraph G eRay len hlen).tgt (.inr p) = v) :
    (reducedIncidHalfEdgeEquiv G eRay len hlen v).symm (.inEdge (.inr p) hp) =
      .ray (eRay.symm (.inr (p, true))) hp := by rfl
@[simp] theorem reducedIncidHalfEdgeEquiv_symm_ray {v : V} (r' : Ray')
    (hr' : (reducedMetricGraph G eRay len hlen).rayOrigin r' = v) :
    (reducedIncidHalfEdgeEquiv G eRay len hlen v).symm (.ray r' hr') =
      .ray (eRay.symm (.inl r')) hr' := by rfl

/-- Reduction preserves the vertex degree at every vertex `v`. -/
theorem reducedMetricGraph_vertexDegree_eq (v : V) :
    (reducedMetricGraph G eRay len hlen).vertexDegree v = G.vertexDegree v :=
  Nat.card_congr (reducedIncidHalfEdgeEquiv G eRay len hlen v).symm

end MetricIncid

section RayPairingSubspace

variable {Ray Ray' Pair : Type*} (eRay : Ray ≃ Ray' ⊕ (Pair × Bool))

/-- Internal paired-ray subspace `H₁ = F₁ ⊆ EuclideanSpace ℂ Ray` consisting of vectors supported
on the rays mapped to `Pair × Bool` by `eRay`. -/
def pairedRaySubspace : Submodule ℂ (EuclideanSpace ℂ Ray) where
  carrier := {x : EuclideanSpace ℂ Ray | ∀ r' : Ray', x (eRay.symm (.inl r')) = 0}
  zero_mem' _ := rfl; add_mem' hx hy r' := by simp [hx r', hy r']
  smul_mem' _ _ hx r' := by simp [hx r']

theorem mem_pairedRaySubspace_iff (x : EuclideanSpace ℂ Ray) :
    x ∈ pairedRaySubspace eRay ↔ ∀ r' : Ray', x (eRay.symm (.inl r')) = 0 := Iff.rfl

variable [Fintype Ray]

theorem mem_pairedRaySubspace_orthogonal_iff (x : EuclideanSpace ℂ Ray) :
    x ∈ (pairedRaySubspace eRay)ᗮ ↔ ∀ p : Pair × Bool, x (eRay.symm (.inr p)) = 0 := by
  classical
  have := Finite.of_equiv Ray eRay
  have := Finite.of_injective (Sum.inl : Ray' → Ray' ⊕ Pair × Bool) Sum.inl_injective
  have := Finite.of_injective (fun p : Pair ↦ (Sum.inr (p, false) : Ray' ⊕ Pair × Bool))
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1
  have := Fintype.ofFinite Ray'; have := Fintype.ofFinite Pair
  rw [Submodule.mem_orthogonal]; refine ⟨fun hx p ↦ ?_, fun hx y hy ↦ ?_⟩
  · simpa [EuclideanSpace.inner_single_left] using
      hx (EuclideanSpace.single (eRay.symm (.inr p)) 1) fun r' ↦ by
        simp [EuclideanSpace.single, show eRay.symm (.inl r') ≠ eRay.symm (.inr p) from
          fun h ↦ absurd (eRay.symm.injective h) (by simp)]
  · rw [PiLp.inner_apply, ← Equiv.sum_comp eRay.symm, Fintype.sum_sum_type]
    simp only [RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_eq_zero fun r' _ ↦ by simp [hy r'],
      Finset.sum_eq_zero fun p _ ↦ by simp [hx p], add_zero]

section EquivsAndConn

variable [Fintype Ray'] [Fintype Pair]

/-- Canonical equivalence `EuclideanSpace ℂ Ray' ≃ₗᵢ[ℂ] ↥(pairedRaySubspace eRay)ᗮ`. -/
noncomputable def unreducedRayEquiv : EuclideanSpace ℂ Ray' ≃ₗᵢ[ℂ] ↥(pairedRaySubspace eRay)ᗮ where
  toFun u := ⟨WithLp.toLp 2 (Sum.elim u.ofLp (fun _ : Pair × Bool ↦ 0) ∘ eRay),
    (mem_pairedRaySubspace_orthogonal_iff eRay _).mpr fun p ↦ by simp⟩
  invFun x := WithLp.toLp 2 (fun r' ↦ (x : EuclideanSpace ℂ Ray) (eRay.symm (.inl r')))
  left_inv u := by ext r'; simp
  right_inv x := by
    ext1; ext r; have hx := (mem_pairedRaySubspace_orthogonal_iff eRay x.1).mp x.2
    rcases h : eRay r with r' | p <;> have hr := eRay.symm_apply_eq.mpr h.symm
    · simp [h, hr]
    · simpa [h] using (hr ▸ hx p).symm
  map_add' _ _ := by ext1; ext r; rcases h : eRay r with _ | _ <;> simp [h]
  map_smul' _ _ := by ext1; ext r; rcases h : eRay r with _ | _ <;> simp [h]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (Sum.elim u.ofLp (fun _ ↦ 0) ∘ eRay)‖ ^ 2 = ‖u‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eRay.symm,
      Fintype.sum_sum_type]; simp

@[simp] theorem coe_unreducedRayEquiv_inl (u : EuclideanSpace ℂ Ray') (r' : Ray') :
    (unreducedRayEquiv eRay u : EuclideanSpace ℂ Ray) (eRay.symm (.inl r')) = u r' := by
  change Sum.elim u.ofLp (fun _ : Pair × Bool ↦ 0) (eRay (eRay.symm (.inl r'))) = u r'; simp
@[simp] theorem coe_unreducedRayEquiv_inr (u : EuclideanSpace ℂ Ray') (p : Pair × Bool) :
    (unreducedRayEquiv eRay u : EuclideanSpace ℂ Ray) (eRay.symm (.inr p)) = 0 := by
  change Sum.elim u.ofLp (fun _ : Pair × Bool ↦ 0) (eRay (eRay.symm (.inr p))) = 0; simp
@[simp] theorem unreducedRayEquiv_symm_apply (x : ↥(pairedRaySubspace eRay)ᗮ) (r' : Ray') :
    (unreducedRayEquiv eRay).symm x r' = (x : EuclideanSpace ℂ Ray) (eRay.symm (.inl r')) := by rfl

/-- Canonical equivalence `EuclideanSpace ℂ (Pair × Bool) ≃ₗᵢ[ℂ] ↥(pairedRaySubspace eRay)`. -/
noncomputable def pairedRayEquiv :
    EuclideanSpace ℂ (Pair × Bool) ≃ₗᵢ[ℂ] ↥(pairedRaySubspace eRay) where
  toFun w := ⟨WithLp.toLp 2 (Sum.elim (fun _ : Ray' ↦ 0) w.ofLp ∘ eRay), fun r' ↦ by simp⟩
  invFun y := WithLp.toLp 2 (fun p ↦ (y : EuclideanSpace ℂ Ray) (eRay.symm (.inr p)))
  left_inv w := by ext p; simp
  right_inv y := by
    ext1; ext r; rcases h : eRay r with r' | p <;> have hr := eRay.symm_apply_eq.mpr h.symm
    · simpa [h] using (hr ▸ y.2 r').symm
    · simp [h, hr]
  map_add' _ _ := by ext1; ext r; rcases h : eRay r with _ | _ <;> simp [h]
  map_smul' _ _ := by ext1; ext r; rcases h : eRay r with _ | _ <;> simp [h]
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) w.ofLp ∘ eRay)‖ ^ 2 = ‖w‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eRay.symm,
      Fintype.sum_sum_type]; simp

@[simp] theorem coe_pairedRayEquiv_inl (w : EuclideanSpace ℂ (Pair × Bool)) (r' : Ray') :
    (pairedRayEquiv eRay w : EuclideanSpace ℂ Ray) (eRay.symm (.inl r')) = 0 := by
  change Sum.elim (fun _ : Ray' ↦ 0) w.ofLp (eRay (eRay.symm (.inl r'))) = 0; simp
@[simp] theorem coe_pairedRayEquiv_inr (w : EuclideanSpace ℂ (Pair × Bool)) (p : Pair × Bool) :
    (pairedRayEquiv eRay w : EuclideanSpace ℂ Ray) (eRay.symm (.inr p)) = w p := by
  change Sum.elim (fun _ : Ray' ↦ 0) w.ofLp (eRay (eRay.symm (.inr p))) = w p; simp
@[simp] theorem pairedRayEquiv_symm_apply (y : ↥(pairedRaySubspace eRay)) (p : Pair × Bool) :
    (pairedRayEquiv eRay).symm y p = (y : EuclideanSpace ℂ Ray) (eRay.symm (.inr p)) := by rfl

omit [Fintype Ray] [Fintype Ray'] in
/-- `2 × 2` block-swap phase operator `⨁ (0, e^{ikl_p}; e^{ikl_p}, 0)` on
`EuclideanSpace ℂ (Pair × Bool)` (L1762-1786). -/
noncomputable def rayPairingSwapPhase (k : ℝ) (len : Pair → ℝ) :
    EuclideanSpace ℂ (Pair × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Pair × Bool) where
  toFun w := WithLp.toLp 2 fun p ↦
    Complex.exp (Complex.I * (k : ℂ) * (len p.1 : ℂ)) * w (p.1, !p.2)
  invFun w := WithLp.toLp 2 fun p ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (len p.1 : ℂ))) * w (p.1, !p.2)
  left_inv w := by ext ⟨p, b⟩; simp [← mul_assoc, ← Complex.exp_add]
  right_inv w := by ext ⟨p, b⟩; simp [← mul_assoc, ← Complex.exp_add]
  map_add' _ _ := by ext ⟨p, b⟩; simp [mul_add]
  map_smul' _ _ := by ext ⟨p, b⟩; simp [mul_left_comm]
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv (Equiv.prodCongrRight fun _ ↦
        ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩) _ _ fun ⟨p, b⟩ ↦ ?_
    change ‖Complex.exp (Complex.I * (k : ℂ) * (len p : ℂ)) * w (p, !b)‖ ^ 2 = ‖w (p, !b)‖ ^ 2
    rw [norm_mul, show ‖Complex.exp (Complex.I * (k : ℂ) * (len p : ℂ))‖ = 1 by
      rw [show Complex.I * (k : ℂ) * (len p : ℂ) = ((k * len p : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _, one_mul]

omit [Fintype Ray] [Fintype Ray'] in
@[simp] theorem rayPairingSwapPhase_apply (k : ℝ) (len : Pair → ℝ)
    (w : EuclideanSpace ℂ (Pair × Bool)) (p : Pair) (b : Bool) : rayPairingSwapPhase k len w
      (p, b) = Complex.exp (Complex.I * (k : ℂ) * (len p : ℂ)) * w (p, !b) := by rfl

/-- Unitary pairing connection `Ω : pairedRaySubspace eRay ≃ₗᵢ[ℂ] pairedRaySubspace eRay`
implementing `b_{j_p} = e^{ikl_p} a_{m_p}` and `b_{m_p} = e^{ikl_p} a_{j_p}` (L1762-1786). -/
noncomputable def rayPairingConnection (k : ℝ) (len : Pair → ℝ) :
    ↥(pairedRaySubspace eRay) ≃ₗᵢ[ℂ] ↥(pairedRaySubspace eRay) :=
  (pairedRayEquiv eRay).symm.trans ((rayPairingSwapPhase k len).trans (pairedRayEquiv eRay))

theorem rayPairingConnection_def (k : ℝ) (len : Pair → ℝ) : rayPairingConnection eRay k len =
    (pairedRayEquiv eRay).symm.trans ((rayPairingSwapPhase k len).trans (pairedRayEquiv eRay)) :=
  by rfl

@[simp] theorem coe_rayPairingConnection_inr (k : ℝ) (len : Pair → ℝ)
    (y : ↥(pairedRaySubspace eRay)) (p : Pair) (b : Bool) :
    (rayPairingConnection eRay k len y : EuclideanSpace ℂ Ray) (eRay.symm (.inr (p, b))) =
      Complex.exp (Complex.I * (k : ℂ) * (len p : ℂ)) *
        (y : EuclideanSpace ℂ Ray) (eRay.symm (.inr (p, !b))) := by
  rw [rayPairingConnection_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    coe_pairedRayEquiv_inr, rayPairingSwapPhase_apply, pairedRayEquiv_symm_apply]

end EquivsAndConn

end RayPairingSubspace

section UnitaryCongr

/-- Conjugation compatibility of `unitaryReduction` along linear isometry equivalences
identifying ambient spaces and internal subspaces. -/
theorem unitaryReduction_congr {H F H' F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F'] (U : H ≃ₗᵢ[ℂ] F)
    (U' : H' ≃ₗᵢ[ℂ] F') {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F} {H₁' : Submodule ℂ H'}
    {F₁' : Submodule ℂ F'} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (Ω' : F₁' ≃ₗᵢ[ℂ] H₁') (eH : H ≃ₗᵢ[ℂ] H')
    (eF : F ≃ₗᵢ[ℂ] F') (hU : eH.symm.trans (U.trans eF) = U')
    (hH₁ : H₁' = H₁.map eH.toLinearMap) (hF₁ : F₁' = F₁.map eF.toLinearMap)
    (hΩ : ∀ φ₁ : F₁, eH (Ω φ₁ : H) = (Ω' ⟨eF (φ₁ : F), hF₁ ▸ ⟨_, φ₁.2, rfl⟩⟩ : H'))
    (ψ₀ : ↥H₁ᗮ) (hψ₀ : eH (ψ₀ : H) ∈ H₁'ᗮ) :
    eF (unitaryReduction U Ω ψ₀ : F) = (unitaryReduction U' Ω' ⟨eH (ψ₀ : H), hψ₀⟩ : F') := by
  obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec U Ω ψ₀
  obtain ⟨heq, hψ⟩ := (reductionSystem_def U Ω ψ₀ ψ₁ (unitaryReduction U Ω ψ₀) φ₁).mp hsys
  let ψ₁' : H₁' := ⟨eH (ψ₁ : H), hH₁ ▸ ⟨_, ψ₁.2, rfl⟩⟩
  let φ₁' : F₁' := ⟨eF (φ₁ : F), hF₁ ▸ ⟨_, φ₁.2, rfl⟩⟩
  have hφ₀_orth : eF (unitaryReduction U Ω ψ₀ : F) ∈ F₁'ᗮ := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hF₁ ▸ hy; change ⟪eF z, eF (unitaryReduction U Ω ψ₀ : F)⟫_ℂ = 0
    rw [eF.inner_map_map]; exact (unitaryReduction U Ω ψ₀).2 z hz
  refine congrArg Subtype.val <| eq_unitaryReduction_of_reductionSystem (φ₀ := ⟨_, hφ₀_orth⟩)
    ((reductionSystem_def U' Ω' ⟨eH (ψ₀ : H), hψ₀⟩ ψ₁' ⟨_, hφ₀_orth⟩ φ₁').mpr ⟨?_, ?_⟩)
  · rw [show eF (unitaryReduction U Ω ψ₀ : F) + (φ₁' : F') =
        eF ((unitaryReduction U Ω ψ₀ : F) + (φ₁ : F)) from (map_add eF _ _).symm, heq, ← hU]
    simp [LinearIsometryEquiv.trans_apply, map_add, ψ₁']
  · change eH (ψ₁ : H) = (Ω' φ₁' : H'); rw [hψ, hΩ φ₁]

end UnitaryCongr

end GraphReductionDef

section Theorem5

private theorem starScattering_bc_of_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {A B : Matrix ι ι ℂ} {k : ℝ} {a' b' : κ → ℂ} {a b : ι → ℂ} (ha : ∀ h, a h = a' (e h))
    (hb : ∀ h, b h = b' (e h)) (hbc' : A.reindex e e *ᵥ (a' + b') +
      (Complex.I * (k : ℂ)) • (B.reindex e e *ᵥ (a' - b')) = 0) :
    A *ᵥ (a + b) + (Complex.I * (k : ℂ)) • (B *ᵥ (a - b)) = 0 := by
  ext h; have h0 := congrFun hbc' (e h)
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h0
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, ha, hb]
  rwa [Fintype.sum_equiv e _ (fun x ↦ A h (e.symm x) * (a' x + b' x)) (fun _ ↦ by simp),
    Fintype.sum_equiv e _ (fun x ↦ B h (e.symm x) * (a' x - b' x)) (fun _ ↦ by simp)]

section Theorem5Decls

variable {V BEdge Ray Ray' Pair : Type*} [Fintype V] [Fintype BEdge] [Fintype Ray] [Fintype Ray']
  [Fintype Pair] (G : MetricGraph V BEdge Ray) (eRay : Ray ≃ Ray' ⊕ (Pair × Bool))
  (len : Pair → ℝ) (hlen : ∀ p, 0 < len p)
  {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
  (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
  (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k)

/-- **Theorem 4 (`th:5`, L1790-1844)**: reducing a quantum graph `(G, A, B)` by pairing external
lines via `eRay` and edge lengths `len` produces a reduced quantum graph whose scattering operator
coincides with the unitary reduction `rayPairingConnection eRay k len · graphScattering ...`. -/
theorem graphScattering_reducedMetricGraph (u₀ : EuclideanSpace ℂ Ray') :
    let G' := reducedMetricGraph G eRay len hlen
    let A' : ∀ v : V, Matrix (G'.IncidHalfEdge v) (G'.IncidHalfEdge v) ℂ := fun v ↦
      (A v).reindex (reducedIncidHalfEdgeEquiv G eRay len hlen v)
        (reducedIncidHalfEdgeEquiv G eRay len hlen v)
    let B' : ∀ v : V, Matrix (G'.IncidHalfEdge v) (G'.IncidHalfEdge v) ℂ := fun v ↦
      (B v).reindex (reducedIncidHalfEdgeEquiv G eRay len hlen v)
        (reducedIncidHalfEdgeEquiv G eRay len hlen v)
    have hrank' : ∀ v, (Matrix.fromCols (A' v) (B' v)).rank = Fintype.card (G'.IncidHalfEdge v) :=
      fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (reducedIncidHalfEdgeEquiv G eRay len hlen v)
    have hherm' : ∀ v, (A' v * (B' v)ᴴ).IsHermitian := fun v ↦
      isHermitian_reindex_mul_conjTranspose (hherm v) (reducedIncidHalfEdgeEquiv G eRay len hlen v)
    unitaryReduction (graphScattering hrank hherm hk) (rayPairingConnection eRay k len)
        (unreducedRayEquiv eRay u₀) =
      unreducedRayEquiv eRay (graphScattering hrank' hherm' hk u₀) := by
  intro G' A' B' hrank' hherm'; set a₀ := graphScattering hrank' hherm' hk u₀
  obtain ⟨a'_out, b'_out, a'_in, b'_in, hbc', hcont'⟩ :=
    (graphScattering_eq_iff_exists_helmholtz hrank' hherm' hk u₀ a₀).mp rfl
  let w_φ : EuclideanSpace ℂ (Pair × Bool) := WithLp.toLp 2 fun q ↦
    if q.2 then a'_in (.inr q.1) else a'_out (.inr q.1)
  let w_ψ : EuclideanSpace ℂ (Pair × Bool) := WithLp.toLp 2 fun q ↦
    if q.2 then b'_in (.inr q.1) else b'_out (.inr q.1)
  let φ₁ := pairedRayEquiv eRay w_φ; let ψ₁ := pairedRayEquiv eRay w_ψ
  refine (unitaryReduction_apply_eq_iff _ _ _ _).mpr ⟨ψ₁, φ₁,
    (reductionSystem_def _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · symm; refine (graphScattering_eq_iff_exists_helmholtz hrank hherm hk _ _).mpr
      ⟨a'_out ∘ .inl, b'_out ∘ .inl, a'_in ∘ .inl, b'_in ∘ .inl, fun v ↦ ?_,
        fun e x ↦ hcont' (.inl e) x⟩
    let eV := reducedIncidHalfEdgeEquiv G eRay len hlen v
    have hamp (cRay' : Ray' → ℂ) (cRay : Ray → ℂ) (cOut cIn : BEdge ⊕ Pair → ℂ)
        (hInl : ∀ r', cRay (eRay.symm (.inl r')) = cRay' r')
        (hInrF : ∀ p, cRay (eRay.symm (.inr (p, false))) = cOut (.inr p))
        (hInrT : ∀ p, cRay (eRay.symm (.inr (p, true))) = cIn (.inr p))
        (h : G.IncidHalfEdge v) : halfEdgeVecOfAmps G cRay (cOut ∘ .inl) (cIn ∘ .inl) ⟨v, h⟩ =
          halfEdgeVecOfAmps G' cRay' cOut cIn ⟨v, eV h⟩ := by
      obtain ⟨y, rfl⟩ := eV.symm.surjective h; rw [eV.apply_symm_apply y]
      cases y with
      | outEdge e he => cases e with
        | inl e₀ =>
          have he' : G.src e₀ = v := he
          rw [show eV.symm (.outEdge (.inl e₀) he) = .outEdge e₀ he' from rfl,
            halfEdgeVecOfAmps_outEdge, halfEdgeVecOfAmps_outEdge]; rfl
        | inr p =>
          have hp : G.rayOrigin (eRay.symm (.inr (p, false))) = v := he
          rw [show eV.symm (.outEdge (.inr p) he) = .ray _ hp from rfl,
            halfEdgeVecOfAmps_ray, halfEdgeVecOfAmps_outEdge, hInrF p]
      | inEdge e he => cases e with
        | inl e₀ =>
          have he' : G.tgt e₀ = v := he
          rw [show eV.symm (.inEdge (.inl e₀) he) = .inEdge e₀ he' from rfl,
            halfEdgeVecOfAmps_inEdge, halfEdgeVecOfAmps_inEdge]; rfl
        | inr p =>
          have hp : G.rayOrigin (eRay.symm (.inr (p, true))) = v := he
          rw [show eV.symm (.inEdge (.inr p) he) = .ray _ hp from rfl,
            halfEdgeVecOfAmps_ray, halfEdgeVecOfAmps_inEdge, hInrT p]
      | ray r' hr' =>
        have hr'' : G.rayOrigin (eRay.symm (.inl r')) = v := hr'
        rw [show eV.symm (.ray r' hr') = .ray _ hr'' from rfl,
          halfEdgeVecOfAmps_ray, halfEdgeVecOfAmps_ray, hInl r']
    refine starScattering_bc_of_reindex eV (hamp a₀ _ a'_out a'_in (fun _ ↦ by simp [φ₁])
      (fun _ ↦ by simp [φ₁, w_φ]) (fun _ ↦ by simp [φ₁, w_φ])) (hamp u₀ _ b'_out b'_in
      (fun _ ↦ by simp [ψ₁]) (fun _ ↦ by simp [ψ₁, w_ψ]) (fun _ ↦ by simp [ψ₁, w_ψ])) (hbc' v)
  · ext r; obtain ⟨s, rfl⟩ := eRay.symm.surjective r; rcases s with r' | ⟨p, b⟩
    · simp [ψ₁, (rayPairingConnection eRay k len φ₁).2 r']
    · have hc := (helmholtzEdge_continuity_iff hk (len p) (a'_out (.inr p)) (b'_out (.inr p))
        (a'_in (.inr p)) (b'_in (.inr p))).mp (hcont' (.inr p))
      cases b <;> [simpa [ψ₁, φ₁, w_φ, w_ψ] using hc.1; simpa [ψ₁, φ₁, w_φ, w_ψ] using hc.2]

/-- Linear isometry equivalence formulation of Theorem 4 (`th:5`). -/
theorem graphScattering_reducedMetricGraph_equiv :
    let eV := reducedIncidHalfEdgeEquiv G eRay len hlen
    (unreducedRayEquiv eRay).trans ((unitaryReduction (graphScattering hrank hherm hk)
      (rayPairingConnection eRay k len)).trans (unreducedRayEquiv eRay).symm) =
      graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (eV v))
        (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eV v)) hk := by
  ext1 u₀; simp only [LinearIsometryEquiv.trans_apply]
  rw [graphScattering_reducedMetricGraph, (unreducedRayEquiv eRay).symm_apply_apply]

/-- Inverse compatibility of Theorem 4 (`th:5`) via `unitaryReduction_symm`. -/
theorem graphScattering_reducedMetricGraph_symm :
    let eV := reducedIncidHalfEdgeEquiv G eRay len hlen
    (graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (eV v))
      (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eV v)) hk).symm =
      (unreducedRayEquiv eRay).trans ((unitaryReduction (graphScattering hrank hherm hk).symm
        (rayPairingConnection eRay k len).symm).trans (unreducedRayEquiv eRay).symm) := by
  intro eV; rw [← graphScattering_reducedMetricGraph_equiv G eRay len hlen hrank hherm hk]
  ext1 x; simp [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    unitaryReduction_symm]

end Theorem5Decls

end Theorem5

section SequentialOrderIndependence

section CombinatorialEquiv

/-- Partition `(Ray₀ ⊕ (Pair₂ × Bool)) ⊕ (Pair₁ × Bool)` induced by pairing `Pair₁` first and
`Pair₂` second from a 3-way partition `eRay : Ray ≃ Ray₀ ⊕ (Pair₁ × Bool) ⊕ (Pair₂ × Bool)`. -/
@[expose] def seqPart₁₂ {Ray Ray₀ Pair₁ Pair₂ : Type*}
    (eRay : Ray ≃ Ray₀ ⊕ (Pair₁ × Bool) ⊕ (Pair₂ × Bool)) :
    Ray ≃ (Ray₀ ⊕ (Pair₂ × Bool)) ⊕ (Pair₁ × Bool) :=
  eRay.trans
    { toFun | .inl r₀ => .inl (.inl r₀) | .inr (.inl q) => .inr q | .inr (.inr q) => .inl (.inr q)
      invFun | .inl (.inl r₀) => .inl r₀ | .inl (.inr q) => .inr (.inr q) | .inr q => .inr (.inl q)
      left_inv | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
      right_inv | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl }

/-- Partition `(Ray₀ ⊕ (Pair₁ × Bool)) ⊕ (Pair₂ × Bool)` induced by pairing `Pair₂` first and
`Pair₁` second from `eRay`. -/
@[expose] def seqPart₂₁ {Ray Ray₀ Pair₁ Pair₂ : Type*}
    (eRay : Ray ≃ Ray₀ ⊕ (Pair₁ × Bool) ⊕ (Pair₂ × Bool)) :
    Ray ≃ (Ray₀ ⊕ (Pair₁ × Bool)) ⊕ (Pair₂ × Bool) :=
  eRay.trans (Equiv.sumAssoc Ray₀ (Pair₁ × Bool) (Pair₂ × Bool)).symm

/-- Simultaneous partition `Ray ≃ Ray₀ ⊕ ((Pair₁ ⊕ Pair₂) × Bool)` induced by `eRay`. -/
@[expose] def simPart {Ray Ray₀ Pair₁ Pair₂ : Type*} (eRay :
    Ray ≃ Ray₀ ⊕ (Pair₁ × Bool) ⊕ (Pair₂ × Bool)) : Ray ≃ Ray₀ ⊕ ((Pair₁ ⊕ Pair₂) × Bool) :=
  eRay.trans (Equiv.sumCongr (Equiv.refl Ray₀) (Equiv.sumProdDistrib Pair₁ Pair₂ Bool).symm)

@[simp] private lemma simPart_symm_inl {Ray Ray₀ P₁ P₂ : Type*} (e : Ray ≃ Ray₀ ⊕ (P₁ × Bool) ⊕
    (P₂ × Bool)) (r₀ : Ray₀) : (simPart e).symm (.inl r₀) = e.symm (.inl r₀) := rfl
@[simp] private lemma simPart_symm_inr_inl {Ray Ray₀ P₁ P₂ : Type*}
    (e : Ray ≃ Ray₀ ⊕ (P₁ × Bool) ⊕ (P₂ × Bool)) (p₁ : P₁) (b : Bool) :
    (simPart e).symm (.inr (.inl p₁, b)) = e.symm (.inr (.inl (p₁, b))) := rfl
@[simp] private lemma simPart_symm_inr_inr {Ray Ray₀ P₁ P₂ : Type*}
    (e : Ray ≃ Ray₀ ⊕ (P₁ × Bool) ⊕ (P₂ × Bool)) (p₂ : P₂) (b : Bool) :
    (simPart e).symm (.inr (.inr p₂, b)) = e.symm (.inr (.inr (p₂, b))) := rfl

section CombIsoDefs

variable {V BEdge Ray Ray₀ Pair₁ Pair₂ : Type*} (G : MetricGraph V BEdge Ray)
  (eRay : Ray ≃ Ray₀ ⊕ (Pair₁ × Bool) ⊕ (Pair₂ × Bool)) (len₁ : Pair₁ → ℝ)
  (hlen₁ : ∀ p, 0 < len₁ p) (len₂ : Pair₂ → ℝ) (hlen₂ : ∀ p, 0 < len₂ p)

/-- Combinatorial isomorphism between sequential reduction (`Pair₁` then `Pair₂`) and simultaneous
reduction (`Pair₁ ⊕ Pair₂`) (L1737-1740). -/
def reducedMetricGraph_seq₁₂_combIso_sim :
    (reducedMetricGraph (reducedMetricGraph G (seqPart₁₂ eRay) len₁ hlen₁)
        (Equiv.refl (Ray₀ ⊕ (Pair₂ × Bool))) len₂ hlen₂).CombIso
      (reducedMetricGraph G (simPart eRay) (Sum.elim len₁ len₂)
        fun | .inl p => hlen₁ p | .inr p => hlen₂ p) where
  vEquiv := Equiv.refl V; bEdgeEquiv := Equiv.sumAssoc BEdge Pair₁ Pair₂
  rayEquiv := Equiv.refl Ray₀; rayOrigin_eq _ := rfl
  edgeLen_eq | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
  endpoints_eq | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl

/-- Combinatorial isomorphism between reverse sequential reduction (`Pair₂` then `Pair₁`) and
simultaneous reduction (`Pair₁ ⊕ Pair₂`) (L1737-1740). -/
def reducedMetricGraph_seq₂₁_combIso_sim :
    (reducedMetricGraph (reducedMetricGraph G (seqPart₂₁ eRay) len₂ hlen₂)
        (Equiv.refl (Ray₀ ⊕ (Pair₁ × Bool))) len₁ hlen₁).CombIso
      (reducedMetricGraph G (simPart eRay) (Sum.elim len₁ len₂)
        fun | .inl p => hlen₁ p | .inr p => hlen₂ p) where
  vEquiv := Equiv.refl V; rayEquiv := Equiv.refl Ray₀; rayOrigin_eq _ := rfl
  bEdgeEquiv := (Equiv.sumAssoc BEdge Pair₂ Pair₁).trans
    (Equiv.sumCongr (Equiv.refl BEdge) (Equiv.sumComm Pair₂ Pair₁))
  edgeLen_eq | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
  endpoints_eq | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl

/-- Order-independence combinatorial isomorphism between `(Pair₁` then `Pair₂)` and
`(Pair₂` then `Pair₁)` (L1737-1740). -/
def reducedMetricGraph_seq₁₂_combIso_seq₂₁ :
    (reducedMetricGraph (reducedMetricGraph G (seqPart₁₂ eRay) len₁ hlen₁)
        (Equiv.refl (Ray₀ ⊕ (Pair₂ × Bool))) len₂ hlen₂).CombIso
      (reducedMetricGraph (reducedMetricGraph G (seqPart₂₁ eRay) len₂ hlen₂)
        (Equiv.refl (Ray₀ ⊕ (Pair₁ × Bool))) len₁ hlen₁) :=
  (reducedMetricGraph_seq₁₂_combIso_sim G eRay len₁ hlen₁ len₂ hlen₂).trans
    (reducedMetricGraph_seq₂₁_combIso_sim G eRay len₁ hlen₁ len₂ hlen₂).symm

end CombIsoDefs

/-- Reversing the orientation `false ↔ true` of paired external lines produces a combinatorially
isomorphic reduced graph (`df:3` unordered pairs, L1737). -/
def reducedMetricGraph_swapOrientation_combIso {V BEdge Ray Ray' Pair : Type*}
    (G : MetricGraph V BEdge Ray) (eRay : Ray ≃ Ray' ⊕ (Pair × Bool))
    (len : Pair → ℝ) (hlen : ∀ p, 0 < len p) :
    (reducedMetricGraph G eRay len hlen).CombIso (reducedMetricGraph G
      (eRay.trans (Equiv.sumCongr (Equiv.refl Ray')
        (Equiv.prodCongrRight fun _ ↦ ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩)))
      len hlen) where
  vEquiv := Equiv.refl V; bEdgeEquiv := Equiv.refl (BEdge ⊕ Pair); rayEquiv := Equiv.refl Ray'
  edgeLen_eq _ := rfl; rayOrigin_eq _ := rfl
  endpoints_eq | .inl _ => rfl | .inr _ => by simp [reducedMetricGraph, Sym2.eq_swap]

end CombinatorialEquiv

section SequentialScattering

private theorem pairedRaySubspace_seq_ortho_and_sup {Ray Ray₀ P₁ P₂ : Type*} [Fintype Ray]
    [Finite Ray₀] [Finite P₁] [Finite P₂] (e₁ : Ray ≃ (Ray₀ ⊕ (P₂ × Bool)) ⊕ (P₁ × Bool))
    (e₂ : Ray ≃ (Ray₀ ⊕ (P₁ × Bool)) ⊕ (P₂ × Bool)) (esim : Ray ≃ Ray₀ ⊕ ((P₁ ⊕ P₂) × Bool))
    (h1_inl_inl : ∀ r₀, e₁.symm (.inl (.inl r₀)) = esim.symm (.inl r₀))
    (h1_inl_inr : ∀ q, e₁.symm (.inl (.inr q)) = esim.symm (.inr (.inr q.1, q.2)))
    (h1_inr : ∀ q, e₁.symm (.inr q) = esim.symm (.inr (.inl q.1, q.2)))
    (h2_inl_inl : ∀ r₀, e₂.symm (.inl (.inl r₀)) = esim.symm (.inl r₀))
    (h2_inl_inr : ∀ q, e₂.symm (.inl (.inr q)) = esim.symm (.inr (.inl q.1, q.2)))
    (h2_inr : ∀ q, e₂.symm (.inr q) = esim.symm (.inr (.inr q.1, q.2))) :
    pairedRaySubspace e₂ ⟂ pairedRaySubspace e₁ ∧
      pairedRaySubspace e₂ ⊔ pairedRaySubspace e₁ = pairedRaySubspace esim := by
  have := Fintype.ofFinite Ray₀; have := Fintype.ofFinite P₁; have := Fintype.ofFinite P₂
  refine ⟨?_, le_antisymm (sup_le (fun x hx r₀ ↦ by rw [← h2_inl_inl]; exact hx (.inl r₀))
    (fun y hy r₀ ↦ by rw [← h1_inl_inl]; exact hy (.inl r₀))) ?_⟩
  · rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
    rw [PiLp.inner_apply, ← Equiv.sum_comp esim.symm, Fintype.sum_sum_type,
      ← Equiv.sum_comp (Equiv.sumProdDistrib P₁ P₂ Bool).symm, Fintype.sum_sum_type]
    simp only [RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_eq_zero fun r₀ _ ↦ by
          have h := hy (.inl r₀)
          change y (e₁.symm (.inl (.inl r₀))) = 0 at h; rw [h1_inl_inl] at h; simp [h],
        Finset.sum_eq_zero fun ⟨p, b⟩ _ ↦ by
          have h := hx (.inr (p, b))
          change x (e₂.symm (.inl (.inr (p, b)))) = 0 at h
          rw [h2_inl_inr] at h; simp [Equiv.sumProdDistrib, h],
        Finset.sum_eq_zero fun ⟨p, b⟩ _ ↦ by
          have h := hy (.inr (p, b))
          change y (e₁.symm (.inl (.inr (p, b)))) = 0 at h
          rw [h1_inl_inr] at h; simp [Equiv.sumProdDistrib, h],
        add_zero, add_zero]
  · intro z hz
    let x := pairedRayEquiv e₂ (WithLp.toLp 2 fun q ↦ z (e₂.symm (.inr q)))
    let y := pairedRayEquiv e₁ (WithLp.toLp 2 fun q ↦ z (e₁.symm (.inr q)))
    have hzy : z = (x : EuclideanSpace ℂ Ray) + (y : EuclideanSpace ℂ Ray) := by
      ext r; obtain ⟨s, rfl⟩ := esim.symm.surjective r; rcases s with r₀ | ⟨p₁ | p₂, b⟩
      · rw [PiLp.add_apply, ← h2_inl_inl r₀, coe_pairedRayEquiv_inl, h2_inl_inl r₀,
          ← h1_inl_inl r₀, coe_pairedRayEquiv_inl, h1_inl_inl r₀, hz r₀, add_zero]
      · rw [PiLp.add_apply, show (x : EuclideanSpace ℂ Ray) (esim.symm (.inr (.inl p₁, b))) = 0
            by rw [← h2_inl_inr (p₁, b), coe_pairedRayEquiv_inl],
          show (y : EuclideanSpace ℂ Ray) (esim.symm (.inr (.inl p₁, b))) =
            z (esim.symm (.inr (.inl p₁, b))) by rw [← h1_inr (p₁, b), coe_pairedRayEquiv_inr],
          zero_add]
      · rw [PiLp.add_apply, show (x : EuclideanSpace ℂ Ray) (esim.symm (.inr (.inr p₂, b))) =
            z (esim.symm (.inr (.inr p₂, b))) by rw [← h2_inr (p₂, b), coe_pairedRayEquiv_inr],
          show (y : EuclideanSpace ℂ Ray) (esim.symm (.inr (.inr p₂, b))) = 0
            by rw [← h1_inl_inr (p₂, b), coe_pairedRayEquiv_inl],
          add_zero]
    rw [hzy]; exact Submodule.add_mem _ (Submodule.mem_sup_left x.2) (Submodule.mem_sup_right y.2)

private theorem reducedSequential_step_eq {Ray Ray₀ P₁ P₂ : Type*} [Fintype Ray] [Fintype Ray₀]
    [Fintype P₁] [Fintype P₂] (S₀ : EuclideanSpace ℂ Ray ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ray)
    (S₁ : EuclideanSpace ℂ (Ray₀ ⊕ (P₂ × Bool)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ray₀ ⊕ (P₂ × Bool)))
    (S₁₂ Ssim : EuclideanSpace ℂ Ray₀ ≃ₗᵢ[ℂ] EuclideanSpace ℂ Ray₀)
    (e₁ : Ray ≃ (Ray₀ ⊕ (P₂ × Bool)) ⊕ (P₁ × Bool)) (e₂ : Ray ≃ (Ray₀ ⊕ (P₁ × Bool)) ⊕
      (P₂ × Bool)) (esim : Ray ≃ Ray₀ ⊕ ((P₁ ⊕ P₂) × Bool))
    (h1_inl_inl : ∀ r₀, e₁.symm (.inl (.inl r₀)) = esim.symm (.inl r₀))
    (h1_inl_inr : ∀ q, e₁.symm (.inl (.inr q)) = esim.symm (.inr (.inr q.1, q.2)))
    (h1_inr : ∀ q, e₁.symm (.inr q) = esim.symm (.inr (.inl q.1, q.2)))
    (h2_inl_inl : ∀ r₀, e₂.symm (.inl (.inl r₀)) = esim.symm (.inl r₀))
    (h2_inl_inr : ∀ q, e₂.symm (.inl (.inr q)) = esim.symm (.inr (.inl q.1, q.2)))
    (h2_inr : ∀ q, e₂.symm (.inr q) = esim.symm (.inr (.inr q.1, q.2)))
    {k : ℝ} (l₁ : P₁ → ℝ) (l₂ : P₂ → ℝ) (lsim : P₁ ⊕ P₂ → ℝ) (hl1 : ∀ p, lsim (.inl p) = l₁ p)
    (hl2 : ∀ p, lsim (.inr p) = l₂ p) (hS₁ : (unreducedRayEquiv e₁).trans ((unitaryReduction S₀
      (rayPairingConnection e₁ k l₁)).trans (unreducedRayEquiv e₁).symm) = S₁)
    (hS₁₂ : (unreducedRayEquiv (Equiv.refl (Ray₀ ⊕ (P₂ × Bool)))).trans ((unitaryReduction S₁
      (rayPairingConnection (Equiv.refl _) k l₂)).trans (unreducedRayEquiv (Equiv.refl _)).symm) =
      S₁₂) (hSsim : (unreducedRayEquiv esim).trans ((unitaryReduction S₀
      (rayPairingConnection esim k lsim)).trans (unreducedRayEquiv esim).symm) = Ssim) :
    S₁₂ = Ssim := by
  let H₁ := pairedRaySubspace e₂; let H₂ := pairedRaySubspace e₁
  obtain ⟨hOrtho, hSup⟩ := pairedRaySubspace_seq_ortho_and_sup e₁ e₂ esim
    h1_inl_inl h1_inl_inr h1_inr h2_inl_inl h2_inl_inr h2_inr
  have hH12 : H₁ ≤ H₂ᗮ := fun _ hx _ hy ↦ hOrtho hx _ hy
  let eH₁ := comapSubtypeEquiv hH12; let Ω₁ := rayPairingConnection e₂ k l₂
  let Ω₂ := rayPairingConnection e₁ k l₁; let Ω₁' := eH₁.symm.trans (Ω₁.trans eH₁)
  let eH₀ := orthogonalComapOrthogonalEquiv H₂ H₁ hH12; let e₂orth := unreducedRayEquiv e₁
  let K₁ := pairedRaySubspace (Equiv.refl (Ray₀ ⊕ (P₂ × Bool)))
  let Ω₁_refl := rayPairingConnection (Equiv.refl (Ray₀ ⊕ (P₂ × Bool))) k l₂
  have hK₁ : K₁ = (H₁.comap H₂ᗮ.subtype).map e₂orth.symm.toLinearMap := by
    ext u; refine ⟨fun hu ↦ ⟨e₂orth u, fun r' ↦ ?_, e₂orth.symm_apply_apply u⟩, ?_⟩
    · rcases r' with r₀ | q <;> [rw [h2_inl_inl, ← h1_inl_inl]; rw [h2_inl_inr, ← h1_inr]]
      · exact (coe_unreducedRayEquiv_inl e₁ u (.inl r₀)).trans (hu r₀)
      · exact coe_unreducedRayEquiv_inr e₁ u q
    · rintro ⟨y, hy, rfl⟩ r₀; have hy0 := hy (.inl r₀)
      change (y : EuclideanSpace ℂ Ray) (e₂.symm (.inl (.inl r₀))) = 0 at hy0
      rw [h2_inl_inl, ← h1_inl_inl] at hy0; simpa [e₂orth] using hy0
  ext1 u₀; rw [← hS₁₂, ← hSsim]; simp only [LinearIsometryEquiv.trans_apply]
  let ψ₀sup : ↥(H₁ ⊔ H₂)ᗮ := ⟨(unreducedRayEquiv esim u₀ : EuclideanSpace ℂ Ray),
    hSup.symm ▸ (unreducedRayEquiv esim u₀).2⟩
  have hu₀_mem : e₂orth.symm (eH₀ ψ₀sup) ∈ K₁ᗮ := by
    rw [mem_pairedRaySubspace_orthogonal_iff]; intro q; simp [e₂orth, eH₀, ψ₀sup, h1_inl_inr]
  have hcongr1 := unitaryReduction_congr (unitaryReduction S₀ Ω₂) S₁ Ω₁' Ω₁_refl
    e₂orth.symm e₂orth.symm (by simpa [e₂orth] using hS₁) hK₁ hK₁ (fun φ₁ ↦ by
      have hφ_mem : e₂orth.symm φ₁ ∈ K₁ := by rw [hK₁]; exact ⟨φ₁, φ₁.2, rfl⟩
      ext s; rcases s with r₀ | ⟨p₂, b⟩
      · have hL := (Ω₁' φ₁).2 (.inl r₀)
        change ((Ω₁' φ₁ : ↥H₂ᗮ) : EuclideanSpace ℂ Ray) (e₂.symm (.inl (.inl r₀))) = 0 at hL
        rw [h2_inl_inl, ← h1_inl_inl] at hL
        simpa [e₂orth, hL] using ((Ω₁_refl ⟨e₂orth.symm φ₁, hφ_mem⟩).2 r₀).symm
      · have hL : (e₂orth.symm (Ω₁' φ₁) : EuclideanSpace ℂ (Ray₀ ⊕ (P₂ × Bool))) (.inr (p₂, b)) =
            (Ω₁ (eH₁.symm φ₁) : EuclideanSpace ℂ Ray) (e₂.symm (.inr (p₂, b))) := by
          dsimp only [e₂orth, Ω₁']
          rw [unreducedRayEquiv_symm_apply, LinearIsometryEquiv.trans_apply,
            LinearIsometryEquiv.trans_apply, coe_comapSubtypeEquiv, h1_inl_inr, ← h2_inr]
        have hR := coe_rayPairingConnection_inr (Equiv.refl (Ray₀ ⊕ (P₂ × Bool))) k l₂
          ⟨e₂orth.symm φ₁, hφ_mem⟩ p₂ b
        simp only [Equiv.refl_symm, Equiv.refl_apply, e₂orth, unreducedRayEquiv_symm_apply,
          h1_inl_inr (p₂, !b), ← h2_inr (p₂, !b)] at hR
        rw [hL, coe_rayPairingConnection_inr, coe_comapSubtypeEquiv_symm]; exact hR.symm)
    (eH₀ ψ₀sup) hu₀_mem
  have hu₀_eq : (⟨e₂orth.symm (eH₀ ψ₀sup), hu₀_mem⟩ : ↥K₁ᗮ) =
      unreducedRayEquiv (Equiv.refl (Ray₀ ⊕ (P₂ × Bool))) u₀ := by
    ext s; rcases s with r₀ | q
    · simpa [e₂orth, eH₀, ψ₀sup, h1_inl_inl] using
        (coe_unreducedRayEquiv_inl (Equiv.refl _) u₀ r₀).symm
    · simpa [e₂orth, eH₀, ψ₀sup, h1_inl_inr] using
        (coe_unreducedRayEquiv_inr (Equiv.refl _) u₀ q).symm
  rw [hu₀_eq] at hcongr1
  have hSup_map : pairedRaySubspace esim = (pairedRaySubspace e₂ ⊔ pairedRaySubspace e₁).map
      (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Ray)).toLinearMap := by ext z; simp [hSup]
  have hcongr2 := unitaryReduction_congr S₀ S₀ (orthoSupIsometryEquiv hOrtho hOrtho Ω₁ Ω₂)
    (rayPairingConnection esim k lsim) (LinearIsometryEquiv.refl ℂ _)
    (LinearIsometryEquiv.refl ℂ _) (by ext1; rfl) hSup_map hSup_map (fun φ₁ ↦ by
      simp only [LinearIsometryEquiv.coe_refl, id_eq]
      obtain ⟨x₁, hx₁, x₂, hx₂, hφ⟩ := Submodule.mem_sup.mp φ₁.2
      have hLHS : (orthoSupIsometryEquiv hOrtho hOrtho Ω₁ Ω₂ φ₁ : EuclideanSpace ℂ Ray) =
          (Ω₁ ⟨x₁, hx₁⟩ : EuclideanSpace ℂ Ray) + (Ω₂ ⟨x₂, hx₂⟩ : EuclideanSpace ℂ Ray) := by
        rw [show φ₁ = ⟨x₁ + x₂, Submodule.add_mem _ (Submodule.mem_sup_left hx₁)
          (Submodule.mem_sup_right hx₂)⟩ from Subtype.ext hφ.symm,
          coe_orthoSupIsometryEquiv_add hOrtho hOrtho Ω₁ Ω₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩]
      have hφ_mem : (φ₁ : EuclideanSpace ℂ Ray) ∈ pairedRaySubspace esim := hSup ▸ φ₁.2
      ext r; obtain ⟨s, rfl⟩ := esim.symm.surjective r; rcases s with r₀ | ⟨p₁ | p₂, b⟩
      · have h1 := (Ω₁ ⟨x₁, hx₁⟩).2 (.inl r₀); have h2 := (Ω₂ ⟨x₂, hx₂⟩).2 (.inl r₀)
        simp only [h2_inl_inl, h1_inl_inl] at h1 h2
        exact (by rw [hLHS, PiLp.add_apply, h1, h2, add_zero] : _ = (0 : ℂ)).trans
          ((rayPairingConnection esim k lsim _).2 r₀).symm
      · have h1 := (Ω₁ ⟨x₁, hx₁⟩).2 (.inr (p₁, b)); have hx1 := hx₁ (.inr (p₁, !b))
        have h2 := coe_rayPairingConnection_inr e₁ k l₁ ⟨x₂, hx₂⟩ p₁ b
        have hR := coe_rayPairingConnection_inr esim k lsim ⟨↑φ₁, hφ_mem⟩ (.inl p₁) b
        simp only [h2_inl_inr, h1_inr] at h1 hx1 h2
        conv_rhs at hR => dsimp only; rw [← hφ, PiLp.add_apply, hx1, zero_add, hl1 p₁]
        rw [hLHS, PiLp.add_apply, h1, h2, zero_add]; exact hR.symm
      · have h2 := (Ω₂ ⟨x₂, hx₂⟩).2 (.inr (p₂, b)); have hx2 := hx₂ (.inr (p₂, !b))
        have h1 := coe_rayPairingConnection_inr e₂ k l₂ ⟨x₁, hx₁⟩ p₂ b
        have hR := coe_rayPairingConnection_inr esim k lsim ⟨↑φ₁, hφ_mem⟩ (.inr p₂) b
        simp only [h1_inl_inr, h2_inr] at h2 hx2 h1
        conv_rhs at hR => dsimp only; rw [← hφ, PiLp.add_apply, hx2, add_zero, hl2 p₂]
        rw [hLHS, PiLp.add_apply, h1, h2, add_zero]; exact hR.symm)
    ψ₀sup (by simp [ψ₀sup])
  have hseq := unitaryReduction_sequential S₀ hOrtho hOrtho Ω₁ Ω₂ ψ₀sup; ext r₀
  have hval := congrArg (fun v : EuclideanSpace ℂ Ray ↦ v (esim.symm (.inl r₀)))
    ((congrArg (fun z : ↥H₂ᗮ ↦ (z : EuclideanSpace ℂ Ray))
      (e₂orth.symm_apply_eq.mp hcongr1).symm).trans (hseq.trans hcongr2))
  dsimp only [e₂orth, Ω₁_refl, ψ₀sup] at hval
  simp only [LinearIsometryEquiv.coe_refl, id_eq, Subtype.coe_eta] at hval
  conv_lhs at hval => rw [← h1_inl_inl r₀, coe_unreducedRayEquiv_inl]
  simpa [unreducedRayEquiv_symm_apply] using hval

variable {V BEdge Ray Ray₀ Pair₁ Pair₂ : Type*} [Fintype V] [Fintype BEdge] [Finite Ray]
  [Fintype Ray₀] [Fintype Pair₁] [Fintype Pair₂] (G : MetricGraph V BEdge Ray)
  (eRay : Ray ≃ Ray₀ ⊕ (Pair₁ × Bool) ⊕ (Pair₂ × Bool)) (len₁ : Pair₁ → ℝ)
  (hlen₁ : ∀ p, 0 < len₁ p) (len₂ : Pair₂ → ℝ) (hlen₂ : ∀ p, 0 < len₂ p)
  {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
  (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
  (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k)

/-- Sequential reduction `Pair₁` then `Pair₂` yields the exact same scattering operator on
`EuclideanSpace ℂ Ray₀` as simultaneous reduction `Pair₁ ⊕ Pair₂` (L1737-1740). -/
theorem graphScattering_reducedSequential_eq_simultaneous :
    let eV₁ := reducedIncidHalfEdgeEquiv G (seqPart₁₂ eRay) len₁ hlen₁
    let G₁ := reducedMetricGraph G (seqPart₁₂ eRay) len₁ hlen₁
    let eV₁₂ := reducedIncidHalfEdgeEquiv G₁ (Equiv.refl (Ray₀ ⊕ (Pair₂ × Bool))) len₂ hlen₂
    let eVsim := reducedIncidHalfEdgeEquiv G (simPart eRay) (Sum.elim len₁ len₂)
      fun | .inl p => hlen₁ p | .inr p => hlen₂ p
    graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (fromCols_reindex_rank_eq_card (hrank v)
        (eV₁ v)) (eV₁₂ v)) (fun v ↦ isHermitian_reindex_mul_conjTranspose
        (isHermitian_reindex_mul_conjTranspose (hherm v) (eV₁ v)) (eV₁₂ v)) hk =
      graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (eVsim v))
        (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eVsim v)) hk := by
  have := Fintype.ofFinite Ray; intro eV₁ G₁ eV₁₂ eVsim
  exact reducedSequential_step_eq (graphScattering hrank hherm hk)
    (graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (eV₁ v))
      (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eV₁ v)) hk)
    _ _ (seqPart₁₂ eRay) (seqPart₂₁ eRay) (simPart eRay) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) len₁ len₂ (Sum.elim len₁ len₂)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (graphScattering_reducedMetricGraph_equiv G (seqPart₁₂ eRay) len₁ hlen₁ hrank hherm hk)
    (graphScattering_reducedMetricGraph_equiv G₁ (Equiv.refl _) len₂ hlen₂ _ _ hk)
    (graphScattering_reducedMetricGraph_equiv G (simPart eRay) _ _ hrank hherm hk)

/-- Reverse sequential reduction `Pair₂` then `Pair₁` yields the exact same scattering operator as
simultaneous reduction `Pair₁ ⊕ Pair₂` (L1737-1740). -/
theorem graphScattering_reducedSequential_rev_eq_simultaneous :
    let eV₂ := reducedIncidHalfEdgeEquiv G (seqPart₂₁ eRay) len₂ hlen₂
    let G₂ := reducedMetricGraph G (seqPart₂₁ eRay) len₂ hlen₂
    let eV₂₁ := reducedIncidHalfEdgeEquiv G₂ (Equiv.refl (Ray₀ ⊕ (Pair₁ × Bool))) len₁ hlen₁
    let eVsim := reducedIncidHalfEdgeEquiv G (simPart eRay) (Sum.elim len₁ len₂)
      fun | .inl p => hlen₁ p | .inr p => hlen₂ p
    graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (fromCols_reindex_rank_eq_card (hrank v)
        (eV₂ v)) (eV₂₁ v)) (fun v ↦ isHermitian_reindex_mul_conjTranspose
        (isHermitian_reindex_mul_conjTranspose (hherm v) (eV₂ v)) (eV₂₁ v)) hk =
      graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (eVsim v))
        (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eVsim v)) hk := by
  have := Fintype.ofFinite Ray; intro eV₂ G₂ eV₂₁ eVsim
  let esim' := simPart (eRay.trans (Equiv.sumCongr (Equiv.refl Ray₀)
    (Equiv.sumComm (Pair₁ × Bool) (Pair₂ × Bool))))
  let S₀ := graphScattering hrank hherm hk
  let Ssim' := (unreducedRayEquiv esim').trans ((unitaryReduction S₀
    (rayPairingConnection esim' k (Sum.elim len₂ len₁))).trans (unreducedRayEquiv esim').symm)
  refine (reducedSequential_step_eq S₀ (graphScattering (fun v ↦ fromCols_reindex_rank_eq_card
      (hrank v) (eV₂ v)) (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eV₂ v)) hk)
    _ Ssim' (seqPart₂₁ eRay) (seqPart₁₂ eRay) esim' (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) len₂ len₁ (Sum.elim len₂ len₁) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (graphScattering_reducedMetricGraph_equiv G (seqPart₂₁ eRay) len₂ hlen₂ hrank
      hherm hk) (graphScattering_reducedMetricGraph_equiv G₂ (Equiv.refl _) len₁ hlen₁ _ _ hk)
    rfl).trans ?_
  have hsub : pairedRaySubspace (simPart eRay) =
      (pairedRaySubspace esim').map (LinearIsometryEquiv.refl ℂ _).toLinearMap := by
    ext x; exact ⟨fun hx ↦ ⟨x, fun r₀ ↦ hx r₀, rfl⟩, fun ⟨y, hy, hyx⟩ r₀ ↦ hyx ▸ hy r₀⟩
  ext1 u₀; rw [← graphScattering_reducedMetricGraph_equiv G (simPart eRay) _ _ hrank hherm hk]
  simp only [Ssim', LinearIsometryEquiv.trans_apply]
  have hu_vec : (unreducedRayEquiv esim' u₀ : EuclideanSpace ℂ Ray) =
      (unreducedRayEquiv (simPart eRay) u₀ : EuclideanSpace ℂ Ray) := by
    ext r; obtain ⟨s, rfl⟩ := (simPart eRay).symm.surjective r; rcases s with r₀ | ⟨p₁ | p₂, b⟩
    · exact (coe_unreducedRayEquiv_inl esim' u₀ r₀).trans
        (coe_unreducedRayEquiv_inl (simPart eRay) u₀ r₀).symm
    · exact (coe_unreducedRayEquiv_inr esim' u₀ (.inr p₁, b)).trans
        (coe_unreducedRayEquiv_inr (simPart eRay) u₀ (.inl p₁, b)).symm
    · exact (coe_unreducedRayEquiv_inr esim' u₀ (.inl p₂, b)).trans
        (coe_unreducedRayEquiv_inr (simPart eRay) u₀ (.inr p₂, b)).symm
  have hu_mem : (unreducedRayEquiv esim' u₀ : EuclideanSpace ℂ Ray) ∈
      (pairedRaySubspace (simPart eRay))ᗮ := hu_vec ▸ (unreducedRayEquiv (simPart eRay) u₀).2
  have hcongr := unitaryReduction_congr S₀ S₀ (rayPairingConnection esim' k (Sum.elim len₂ len₁))
    (rayPairingConnection (simPart eRay) k (Sum.elim len₁ len₂)) (LinearIsometryEquiv.refl ℂ _)
    (LinearIsometryEquiv.refl ℂ _) (by ext1; rfl) hsub hsub (fun φ₁ ↦ by
      simp only [LinearIsometryEquiv.coe_refl, id_eq]
      have hφ_mem : (φ₁ : EuclideanSpace ℂ Ray) ∈ pairedRaySubspace (simPart eRay) :=
        fun r₀ ↦ φ₁.2 r₀
      ext r; obtain ⟨s, rfl⟩ := (simPart eRay).symm.surjective r; rcases s with r₀ | ⟨p₁ | p₂, b⟩
      · exact ((rayPairingConnection esim' k (Sum.elim len₂ len₁) φ₁).2 r₀).trans
          ((rayPairingConnection (simPart eRay) k (Sum.elim len₁ len₂) _).2 r₀).symm
      · have hL := coe_rayPairingConnection_inr esim' k (Sum.elim len₂ len₁) φ₁ (.inr p₁) b
        have hR := coe_rayPairingConnection_inr (simPart eRay) k (Sum.elim len₁ len₂)
          ⟨↑φ₁, hφ_mem⟩ (.inl p₁) b
        simp only [Sum.elim_inr, Sum.elim_inl] at hL hR; exact hL.trans hR.symm
      · have hL := coe_rayPairingConnection_inr esim' k (Sum.elim len₂ len₁) φ₁ (.inl p₂) b
        have hR := coe_rayPairingConnection_inr (simPart eRay) k (Sum.elim len₁ len₂)
          ⟨↑φ₁, hφ_mem⟩ (.inr p₂) b
        simp only [Sum.elim_inl, Sum.elim_inr] at hL hR; exact hL.trans hR.symm)
    (unreducedRayEquiv esim' u₀) hu_mem
  simp only [LinearIsometryEquiv.coe_refl, id_eq] at hcongr
  rw [show (⟨(unreducedRayEquiv esim' u₀ : EuclideanSpace ℂ Ray), hu_mem⟩ :
    ↥(pairedRaySubspace (simPart eRay))ᗮ) = unreducedRayEquiv (simPart eRay) u₀ from
    Subtype.ext hu_vec] at hcongr
  ext r₀; exact congrArg (fun z : EuclideanSpace ℂ Ray ↦ z ((simPart eRay).symm (.inl r₀))) hcongr

/-- Order-independence of quantum-graph scattering under sequential external-ray reductions
(`Pair₁` then `Pair₂` equals `Pair₂` then `Pair₁`, L1737-1740). -/
theorem graphScattering_reducedSequential_comm :
    let eV₁ := reducedIncidHalfEdgeEquiv G (seqPart₁₂ eRay) len₁ hlen₁
    let G₁ := reducedMetricGraph G (seqPart₁₂ eRay) len₁ hlen₁
    let eV₁₂ := reducedIncidHalfEdgeEquiv G₁ (Equiv.refl (Ray₀ ⊕ (Pair₂ × Bool))) len₂ hlen₂
    let eV₂ := reducedIncidHalfEdgeEquiv G (seqPart₂₁ eRay) len₂ hlen₂
    let G₂ := reducedMetricGraph G (seqPart₂₁ eRay) len₂ hlen₂
    let eV₂₁ := reducedIncidHalfEdgeEquiv G₂ (Equiv.refl (Ray₀ ⊕ (Pair₁ × Bool))) len₁ hlen₁
    graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (fromCols_reindex_rank_eq_card (hrank v)
        (eV₁ v)) (eV₁₂ v)) (fun v ↦ isHermitian_reindex_mul_conjTranspose
        (isHermitian_reindex_mul_conjTranspose (hherm v) (eV₁ v)) (eV₁₂ v)) hk =
      graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (fromCols_reindex_rank_eq_card
          (hrank v) (eV₂ v)) (eV₂₁ v)) (fun v ↦ isHermitian_reindex_mul_conjTranspose
          (isHermitian_reindex_mul_conjTranspose (hherm v) (eV₂ v)) (eV₂₁ v)) hk :=
  (graphScattering_reducedSequential_eq_simultaneous G eRay len₁ hlen₁ len₂ hlen₂ hrank hherm
    hk).trans (graphScattering_reducedSequential_rev_eq_simultaneous G eRay len₁ hlen₁ len₂ hlen₂
      hrank hherm hk).symm

end SequentialScattering

end SequentialOrderIndependence

section BlockSchurFormula

section OperatorSchur

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

section Blocks

variable (U : H ≃ₗᵢ[ℂ] F) (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)

/-- External-to-external block `S_EE = F₀ U H₀` of `U : H ≃ₗᵢ[ℂ] F`. -/
noncomputable def scatteringBlock_EE : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ :=
  F₁ᗮ.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL)
theorem scatteringBlock_EE_def : scatteringBlock_EE U H₁ F₁ =
    F₁ᗮ.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL) := by rfl
@[simp] theorem scatteringBlock_EE_apply (x : ↥H₁ᗮ) :
    scatteringBlock_EE U H₁ F₁ x = F₁ᗮ.orthogonalProjectionOnto (U (x : H)) := by rfl

/-- Internal-to-external block `S_EI = F₀ U H₁` of `U : H ≃ₗᵢ[ℂ] F`. -/
noncomputable def scatteringBlock_EI : H₁ →L[ℂ] ↥F₁ᗮ :=
  F₁ᗮ.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁.subtypeL)
theorem scatteringBlock_EI_def : scatteringBlock_EI U H₁ F₁ =
    F₁ᗮ.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁.subtypeL) := by rfl
@[simp] theorem scatteringBlock_EI_apply (x : H₁) :
    scatteringBlock_EI U H₁ F₁ x = F₁ᗮ.orthogonalProjectionOnto (U (x : H)) := by rfl

/-- External-to-internal block `S_IE = F₁ U H₀` of `U : H ≃ₗᵢ[ℂ] F`. -/
noncomputable def scatteringBlock_IE : ↥H₁ᗮ →L[ℂ] F₁ :=
  F₁.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL)
theorem scatteringBlock_IE_def : scatteringBlock_IE U H₁ F₁ =
    F₁.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁ᗮ.subtypeL) := by rfl
@[simp] theorem scatteringBlock_IE_apply (x : ↥H₁ᗮ) :
    scatteringBlock_IE U H₁ F₁ x = F₁.orthogonalProjectionOnto (U (x : H)) := by rfl

/-- Internal-to-internal block `S_II = F₁ U H₁` of `U : H ≃ₗᵢ[ℂ] F`. -/
noncomputable def scatteringBlock_II : H₁ →L[ℂ] F₁ :=
  F₁.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁.subtypeL)
theorem scatteringBlock_II_def : scatteringBlock_II U H₁ F₁ =
    F₁.orthogonalProjectionOnto.comp ((U : H →L[ℂ] F).comp H₁.subtypeL) := by rfl
@[simp] theorem scatteringBlock_II_apply (x : H₁) :
    scatteringBlock_II U H₁ F₁ x = F₁.orthogonalProjectionOnto (U (x : H)) := by rfl

end Blocks

variable [FiniteDimensional ℂ H]

private theorem isUnit_of_ker_eq_bot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) (hker : LinearMap.ker T.toLinearMap = ⊥) :
    IsUnit T :=
  let hinj := LinearMap.ker_eq_bot.mp hker
  let e := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  ⟨⟨T, e.symm, ContinuousLinearMap.ext e.apply_symm_apply,
    ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩

/-- Invertibility of `Ω⁻¹ - S_II` on `H₁` is equivalent to `fixedSubspace U Ω = ⊥`. -/
theorem isUnit_inv_sub_scatteringBlock_II_iff_fixedSubspace_eq_bot (U : H ≃ₗᵢ[ℂ] H)
    (H₁ : Submodule ℂ H) (Ω : H₁ ≃ₗᵢ[ℂ] H₁) :
    IsUnit (Ω.symm.toContinuousLinearMap - scatteringBlock_II U H₁ H₁) ↔
      fixedSubspace U Ω = ⊥ := by
  let A : H₁ →L[ℂ] H₁ := Ω.symm.toContinuousLinearMap - scatteringBlock_II U H₁ H₁
  have hprod : A * Ω.toContinuousLinearMap = ContinuousLinearMap.id ℂ H₁ - block11 U Ω := by
    ext1 x; simp [A]
  let uΩ : (H₁ →L[ℂ] H₁)ˣ := ⟨Ω.toContinuousLinearMap, Ω.symm.toContinuousLinearMap,
    ContinuousLinearMap.ext Ω.apply_symm_apply, ContinuousLinearMap.ext Ω.symm_apply_apply⟩
  have hA_iff : IsUnit A ↔ IsUnit (A * uΩ) := ⟨(·.mul uΩ.isUnit),
    fun h ↦ by simpa [mul_assoc] using h.mul uΩ⁻¹.isUnit⟩
  rw [hA_iff]; change IsUnit (A * Ω.toContinuousLinearMap) ↔ _; rw [hprod]
  refine ⟨fun ⟨u, hu⟩ ↦ eq_bot_iff.mpr fun x hx ↦ ?_,
    fun h ↦ isUnit_of_ker_eq_bot _ (by simpa [fixedSubspace_def, block11_def] using h)⟩
  have hkx : (u : H₁ →L[ℂ] H₁) x = 0 := by simpa [hu, fixedSubspace_def, block11_def] using hx
  have h1 : ((u⁻¹ * u : Units (H₁ →L[ℂ] H₁)) : H₁ →L[ℂ] H₁) x = 0 := by
    rw [Units.val_mul, mul_apply_eq_comp, hkx, map_zero]
  rw [inv_mul_cancel, Units.val_one] at h1; exact h1

/-- Block Schur reduction formula `(2.45)`/`(3.12)` (`eq:1.10`/`eq:2.12`) for `U : H ≃ₗᵢ[ℂ] H`
when `V₁ = ⊥`: `(Ω · U) = S_EE + S_EI (Ω⁻¹ - S_II)⁻¹ S_IE`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_blockSchur (U : H ≃ₗᵢ[ℂ] H)
    (H₁ : Submodule ℂ H) (Ω : H₁ ≃ₗᵢ[ℂ] H₁) (hbot : fixedSubspace U Ω = ⊥) :
    (unitaryReduction U Ω).toContinuousLinearMap = scatteringBlock_EE U H₁ H₁ +
      scatteringBlock_EI U H₁ H₁ ∘L
        Ring.inverse (Ω.symm.toContinuousLinearMap - scatteringBlock_II U H₁ H₁) ∘L
        scatteringBlock_IE U H₁ H₁ := by
  let T : H₁ →L[ℂ] H₁ := Ω.symm.toContinuousLinearMap - scatteringBlock_II U H₁ H₁
  obtain ⟨uT, huT⟩ := (isUnit_inv_sub_scatteringBlock_II_iff_fixedSubspace_eq_bot U H₁ Ω).mpr hbot
  ext1 ψ₀; let φ₁ : H₁ := Ω.symm (Ring.inverse T (scatteringBlock_IE U H₁ H₁ ψ₀))
  have hφ₁ : (ContinuousLinearMap.id ℂ H₁ - loopOp U Ω) φ₁ = block10 U H₁ H₁ ψ₀ := by
    simpa [T, φ₁, mul_apply_eq_comp, Ω.apply_symm_apply] using DFunLike.congr_fun
      (show T * Ring.inverse T = 1 by dsimp only [T]; rw [← huT, Ring.inverse_unit, uT.mul_inv])
      (block10 U H₁ H₁ ψ₀)
  simpa [φ₁, T, block00_def, block01_def, scatteringBlock_EE_def, scatteringBlock_EI_def] using
    unitaryReduction_apply_eq_block U Ω ψ₀ hφ₁

/-- Invertibility-conditioned block Schur `(3.12)` (`eq:2.12`) for `U : H ≃ₗᵢ[ℂ] H`. -/
theorem unitaryReduction_toContinuousLinearMap_eq_blockSchur_of_isUnit (U : H ≃ₗᵢ[ℂ] H)
    (H₁ : Submodule ℂ H) (Ω : H₁ ≃ₗᵢ[ℂ] H₁)
    (hinv : IsUnit (Ω.symm.toContinuousLinearMap - scatteringBlock_II U H₁ H₁)) :
    (unitaryReduction U Ω).toContinuousLinearMap = scatteringBlock_EE U H₁ H₁ +
      scatteringBlock_EI U H₁ H₁ ∘L
        Ring.inverse (Ω.symm.toContinuousLinearMap - scatteringBlock_II U H₁ H₁) ∘L
        scatteringBlock_IE U H₁ H₁ :=
  unitaryReduction_toContinuousLinearMap_eq_blockSchur U H₁ Ω
    ((isUnit_inv_sub_scatteringBlock_II_iff_fixedSubspace_eq_bot U H₁ Ω).mp hinv)

end OperatorSchur

section MatrixSchur

variable {Ray₀ I : Type*} [Fintype I] [DecidableEq I]

/-- Block Schur matrix `S' = S_EE + S_EI (Ω⁻¹ - S_II)⁻¹ S_IE` (`(3.12)` / `eq:2.12`, L1876). -/
noncomputable def schurReductionMatrix (S : Matrix (Ray₀ ⊕ I) (Ray₀ ⊕ I) ℂ)
    (Ω : Matrix I I ℂ) : Matrix Ray₀ Ray₀ ℂ :=
  S.toBlocks₁₁ + S.toBlocks₁₂ * (Ω⁻¹ - S.toBlocks₂₂)⁻¹ * S.toBlocks₂₁

theorem schurReductionMatrix_def (S : Matrix (Ray₀ ⊕ I) (Ray₀ ⊕ I) ℂ) (Ω : Matrix I I ℂ) :
    schurReductionMatrix S Ω =
      S.toBlocks₁₁ + S.toBlocks₁₂ * (Ω⁻¹ - S.toBlocks₂₂)⁻¹ * S.toBlocks₂₁ := by rfl

variable [Fintype Ray₀] [DecidableEq Ray₀]

/-- Unitary reduction of a block unitary matrix `S : Matrix (Ray₀ ⊕ I) (Ray₀ ⊕ I) ℂ` by a unitary
matrix `Ω : Matrix I I ℂ` acts on `EuclideanSpace ℂ Ray₀` via `schurReductionMatrix S Ω`
(`(3.12)` / `eq:2.12`). -/
theorem unitaryReduction_matrix_eq_schur {S : Matrix (Ray₀ ⊕ I) (Ray₀ ⊕ I) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Ray₀ ⊕ I) ℂ) {Ω : Matrix I I ℂ}
    (hΩ : Ω ∈ Matrix.unitaryGroup I ℂ) (hinv : IsUnit (Ω⁻¹ - S.toBlocks₂₂))
    (x : EuclideanSpace ℂ Ray₀) :
    let U := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨S, hS⟩
    let Ωop := (sumRightEquiv Ray₀ I).symm.trans
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Ω, hΩ⟩).trans (sumRightEquiv Ray₀ I))
    (sumLeftEquiv Ray₀ I).symm (unitaryReduction U Ωop (sumLeftEquiv Ray₀ I x)) =
      WithLp.toLp 2 (schurReductionMatrix S Ω *ᵥ x.ofLp) := by
  intro U Ωop
  have hΩdet : IsUnit Ω.det := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hΩ
    exact isUnit_iff_exists_inv.mpr ⟨Ωᴴ.det, by rw [← Matrix.det_mul, hΩ, Matrix.det_one]⟩
  have hinv_det := (Matrix.isUnit_iff_isUnit_det _).mp hinv
  let ψ₁_v := (Ω⁻¹ - S.toBlocks₂₂)⁻¹ *ᵥ (S.toBlocks₂₁ *ᵥ x.ofLp); let φ₁_v := Ω⁻¹ *ᵥ ψ₁_v
  let ψ₀ := sumLeftEquiv Ray₀ I x; let ψ₁ := sumRightEquiv Ray₀ I (WithLp.toLp 2 ψ₁_v)
  let φ₀ := sumLeftEquiv Ray₀ I (WithLp.toLp 2 (schurReductionMatrix S Ω *ᵥ x.ofLp))
  let φ₁ := sumRightEquiv Ray₀ I (WithLp.toLp 2 φ₁_v)
  have hsys : ReductionSystem U Ωop ψ₀ ψ₁ φ₀ φ₁ := by
    rw [reductionSystem_def]; refine ⟨?_, ?_⟩
    · ext s; have hsum : ((ψ₀ : EuclideanSpace ℂ (Ray₀ ⊕ I)) + (ψ₁ : _)).ofLp =
          Sum.elim x.ofLp ψ₁_v := by ext t; cases t <;> simp [ψ₀, ψ₁]
      dsimp [U]; rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, hsum]
      cases s with
      | inl i =>
        have hmul : schurReductionMatrix S Ω *ᵥ x.ofLp =
            S.toBlocks₁₁ *ᵥ x.ofLp + S.toBlocks₁₂ *ᵥ ψ₁_v := by
          simp [schurReductionMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, ψ₁_v]
        simp [φ₀, φ₁, hmul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
      | inr j =>
        have heq_j := congrFun (show (Ω⁻¹ - S.toBlocks₂₂) *ᵥ ψ₁_v = S.toBlocks₂₁ *ᵥ x.ofLp by
          dsimp [ψ₁_v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv_det,
            Matrix.one_mulVec]) j
        rw [Matrix.sub_mulVec, Pi.sub_apply, sub_eq_iff_eq_add] at heq_j
        simp only [φ₀, φ₁, coe_sumLeftEquiv_inr, coe_sumRightEquiv_inr, zero_add, φ₁_v]
        rw [heq_j]; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁,
          Matrix.toBlocks₂₂, add_comm]
    · ext s; cases s with
      | inl i => simp [ψ₁, Ωop]
      | inr j =>
        simp only [ψ₁, φ₁, Ωop, LinearIsometryEquiv.trans_apply, coe_sumRightEquiv_inr,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, (sumRightEquiv Ray₀ I).symm_apply_apply]
        change ψ₁_v j = (Ω *ᵥ φ₁_v) j
        rw [show Ω *ᵥ φ₁_v = ψ₁_v from by dsimp [φ₁_v]; rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hΩdet, Matrix.one_mulVec]]
  rw [← eq_unitaryReduction_of_reductionSystem hsys]; ext i; simp [φ₀]

/-- Unitarity of the block Schur reduction matrix `S' = S_EE + S_EI (Ω⁻¹ - S_II)⁻¹ S_IE`
(`(3.12)` / `eq:2.12`). -/
theorem schurReductionMatrix_mem_unitaryGroup {S : Matrix (Ray₀ ⊕ I) (Ray₀ ⊕ I) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Ray₀ ⊕ I) ℂ) {Ω : Matrix I I ℂ}
    (hΩ : Ω ∈ Matrix.unitaryGroup I ℂ) (hinv : IsUnit (Ω⁻¹ - S.toBlocks₂₂)) :
    schurReductionMatrix S Ω ∈ Matrix.unitaryGroup Ray₀ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]; intro x y
  have hm (z : EuclideanSpace ℂ Ray₀) : Matrix.toEuclideanCLM (n := Ray₀) (𝕜 := ℂ)
      (schurReductionMatrix S Ω) z = (sumLeftEquiv Ray₀ I).symm (unitaryReduction
        (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨S, hS⟩)
        ((sumRightEquiv Ray₀ I).symm.trans ((Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨Ω, hΩ⟩).trans (sumRightEquiv Ray₀ I))) (sumLeftEquiv Ray₀ I z)) :=
    (unitaryReduction_matrix_eq_schur hS hΩ hinv z).symm
  simp only [hm, LinearIsometryEquiv.inner_map_map]

end MatrixSchur

end BlockSchurFormula

section Fig3Reduction

/-- External-ray partition `Fin 5 ≃ Fin 3 ⊕ (Unit × Bool)` of Figure 3 (`FIG3.pdf`, L1846-1878):
lines `0, 1, 2` (labels `1, 2, 3`) remain external (`E`) while lines `3, 4` (labels `4, 5`) are
paired into one internal line (`I`). -/
@[expose] def fig3RayEquiv : Fin 5 ≃ Fin 3 ⊕ (Unit × Bool) where
  toFun | ⟨0, _⟩ => .inl 0 | ⟨1, _⟩ => .inl 1 | ⟨2, _⟩ => .inl 2
        | ⟨3, _⟩ => .inr ((), false) | ⟨4, _⟩ => .inr ((), true)
  invFun | .inl ⟨0, _⟩ => 0 | .inl ⟨1, _⟩ => 1 | .inl ⟨2, _⟩ => 2
         | .inr ((), false) => 3 | .inr ((), true) => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv | .inl r => by fin_cases r <;> rfl | .inr ((), b) => by cases b <;> rfl

theorem fig3RayEquiv_symm_inl (r : Fin 3) : fig3RayEquiv.symm (.inl r) = ⟨r.1, by omega⟩ := by
  fin_cases r <;> rfl
theorem fig3RayEquiv_symm_inr_false : fig3RayEquiv.symm (.inr ((), false)) = 3 := rfl
theorem fig3RayEquiv_symm_inr_true : fig3RayEquiv.symm (.inr ((), true)) = 4 := rfl

/-- Canonical equivalence `Unit × Bool ≃ Fin 2` identifying the two reduced lines `(4, 5)` of
Figure 3 (`FIG3.pdf`). -/
@[expose] def unitProdBoolEquivFin2 : Unit × Bool ≃ Fin 2 where
  toFun | ((), false) => 0 | ((), true) => 1
  invFun | ⟨0, _⟩ => ((), false) | ⟨1, _⟩ => ((), true)
  left_inv | ((), false) | ((), true) => rfl
  right_inv i := by fin_cases i <;> rfl

/-- External-ray count `5 = 3 + 2 * 1` in the `5 → 3` reduction of Figure 3 (`FIG3.pdf`). -/
theorem fig3_card_ray : Fintype.card (Fin 5) = Fintype.card (Fin 3) + 2 * Fintype.card Unit :=
  reducedMetricGraph_card_ray fig3RayEquiv

/-- The `2 × 2` pairing matrix `Ω = [[0, e^{ikl}], [e^{ikl}, 0]]` of Figure 3 (`FIG3.pdf`). -/
noncomputable def fig3PairingMatrix (k l : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.exp (Complex.I * (k : ℂ) * (l : ℂ));
     Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)), 0]

theorem fig3PairingMatrix_def (k l : ℝ) : fig3PairingMatrix k l =
    !![0, Complex.exp (Complex.I * (k : ℂ) * (l : ℂ));
       Complex.exp (Complex.I * (k : ℂ) * (l : ℂ)), 0] := by rfl

/-- Unitarity of the `2 × 2` pairing matrix `fig3PairingMatrix k l`. -/
theorem fig3PairingMatrix_mem_unitaryGroup (k l : ℝ) :
    fig3PairingMatrix k l ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, fig3PairingMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

private noncomputable def fig3FullRayEquiv : Fin 5 ≃ Fin 3 ⊕ Fin 2 :=
  fig3RayEquiv.trans (Equiv.sumCongr (Equiv.refl (Fin 3)) unitProdBoolEquivFin2)
private lemma fig3FullRayEquiv_symm_inl (r : Fin 3) :
    fig3FullRayEquiv.symm (.inl r) = fig3RayEquiv.symm (.inl r) := rfl
private lemma fig3FullRayEquiv_symm_inr_zero :
    fig3FullRayEquiv.symm (.inr 0) = fig3RayEquiv.symm (.inr ((), false)) := rfl
private lemma fig3FullRayEquiv_symm_inr_one :
    fig3FullRayEquiv.symm (.inr 1) = fig3RayEquiv.symm (.inr ((), true)) := rfl

section Fig3Matrix

variable {V BEdge : Type*} [Fintype V] [Fintype BEdge]

/-- The `(Fin 3 ⊕ Fin 2) × (Fin 3 ⊕ Fin 2)` block scattering matrix of a `5`-ray quantum graph
(`FIG3.pdf`). -/
noncomputable def fig3ScatteringMatrix {G : MetricGraph V BEdge (Fin 5)}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ :=
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ fig3FullRayEquiv
  (Matrix.toEuclideanCLM (n := Fin 3 ⊕ Fin 2) (𝕜 := ℂ)).symm
    ((P.symm.trans ((graphScattering hrank hherm hk).trans P)).toContinuousLinearMap)

private lemma fig3ScatteringMatrix_toEuclideanCLM {G : MetricGraph V BEdge (Fin 5)}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    Matrix.toEuclideanCLM (n := Fin 3 ⊕ Fin 2) (𝕜 := ℂ) (fig3ScatteringMatrix hrank hherm hk) =
      let P := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ fig3FullRayEquiv
      (P.symm.trans ((graphScattering hrank hherm hk).trans P)).toContinuousLinearMap := by
  dsimp only [fig3ScatteringMatrix]
  exact (Matrix.toEuclideanCLM (n := Fin 3 ⊕ Fin 2) (𝕜 := ℂ)).apply_symm_apply _

/-- Unitarity of `fig3ScatteringMatrix`. -/
theorem fig3ScatteringMatrix_mem_unitaryGroup {G : MetricGraph V BEdge (Fin 5)}
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k) :
    fig3ScatteringMatrix hrank hherm hk ∈ Matrix.unitaryGroup (Fin 3 ⊕ Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM, fig3ScatteringMatrix_toEuclideanCLM]
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ fig3FullRayEquiv
  exact fun x y ↦ (P.symm.trans ((graphScattering hrank hherm hk).trans P)).inner_map_map x y

/-- Theorem 4 instantiated on the `5 → 3` graph reduction of Figure 3 (`FIG3.pdf`, L1846-1878). -/
theorem fig3_reducedScattering_eq (G : MetricGraph V BEdge (Fin 5)) (l : ℝ) (hl : 0 < l)
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k)
    (u₀ : EuclideanSpace ℂ (Fin 3)) :
    let eV := reducedIncidHalfEdgeEquiv G fig3RayEquiv (fun _ ↦ l) (fun _ ↦ hl)
    unitaryReduction (graphScattering hrank hherm hk)
        (rayPairingConnection fig3RayEquiv k (fun _ ↦ l)) (unreducedRayEquiv fig3RayEquiv u₀) =
      unreducedRayEquiv fig3RayEquiv (graphScattering
        (fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (eV v))
        (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eV v)) hk u₀) :=
  graphScattering_reducedMetricGraph G fig3RayEquiv (fun _ ↦ l) (fun _ ↦ hl) hrank hherm hk u₀

/-- Figure 3 (`FIG3.pdf`, `(3.12)` / `eq:2.12`): the `3 × 3` scattering operator of the `5 → 3`
reduced quantum graph equals `S_EE + S_EI (Ω⁻¹ - S_II)⁻¹ S_IE` with
`Ω = fig3PairingMatrix k l`. -/
theorem fig3_reducedScattering_schur (G : MetricGraph V BEdge (Fin 5)) (l : ℝ) (hl : 0 < l)
    {A B : ∀ v : V, Matrix (G.IncidHalfEdge v) (G.IncidHalfEdge v) ℂ}
    (hrank : ∀ v, (Matrix.fromCols (A v) (B v)).rank = Fintype.card (G.IncidHalfEdge v))
    (hherm : ∀ v, (A v * (B v)ᴴ).IsHermitian) {k : ℝ} (hk : 0 < k)
    (hinv : IsUnit ((fig3PairingMatrix k l)⁻¹ - (fig3ScatteringMatrix hrank hherm hk).toBlocks₂₂))
    (x : EuclideanSpace ℂ (Fin 3)) :
    let eV := reducedIncidHalfEdgeEquiv G fig3RayEquiv (fun _ ↦ l) (fun _ ↦ hl)
    let S := fig3ScatteringMatrix hrank hherm hk
    graphScattering (fun v ↦ fromCols_reindex_rank_eq_card (hrank v) (eV v))
      (fun v ↦ isHermitian_reindex_mul_conjTranspose (hherm v) (eV v)) hk x =
      WithLp.toLp 2 ((S.toBlocks₁₁ + S.toBlocks₁₂ *
        ((fig3PairingMatrix k l)⁻¹ - S.toBlocks₂₂)⁻¹ * S.toBlocks₂₁) *ᵥ x.ofLp) := by
  intro eV S
  have hS := fig3ScatteringMatrix_mem_unitaryGroup hrank hherm hk
  have hΩ := fig3PairingMatrix_mem_unitaryGroup k l
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ fig3FullRayEquiv
  let U' := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨S, hS⟩
  let Ωop := (sumRightEquiv (Fin 3) (Fin 2)).symm.trans
    ((Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨fig3PairingMatrix k l, hΩ⟩).trans
      (sumRightEquiv (Fin 3) (Fin 2)))
  have hU' : P.symm.trans ((graphScattering hrank hherm hk).trans P) = U' := by
    ext1 v
    have h1 := DFunLike.congr_fun (fig3ScatteringMatrix_toEuclideanCLM hrank hherm hk).symm v
    rw [Matrix.toEuclideanCLM_apply] at h1
    change _ = Matrix.toLpLin 2 2 S v at h1; rw [Matrix.toLpLin_apply] at h1
    exact h1.trans (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨S, hS⟩ v).symm
  have hsub : sumRightSubspace (Fin 3) (Fin 2) =
      (pairedRaySubspace fig3RayEquiv).map P.toLinearMap := by
    ext v; refine ⟨fun hv ↦ ⟨P.symm v, fun r ↦ ?_, P.apply_symm_apply v⟩,
      fun ⟨w, hw, hwv⟩ ↦ hwv ▸ (mem_sumRightSubspace_iff _).mpr fun r ↦ ?_⟩
    · simpa [P, fig3FullRayEquiv] using (mem_sumRightSubspace_iff v).mp hv r
    · simpa [P, fig3FullRayEquiv_symm_inl] using hw r
  have hP_unred (y : EuclideanSpace ℂ (Fin 3)) :
      P (unreducedRayEquiv fig3RayEquiv y : EuclideanSpace ℂ (Fin 5)) =
        (sumLeftEquiv (Fin 3) (Fin 2) y : EuclideanSpace ℂ (Fin 3 ⊕ Fin 2)) := by
    ext s; rw [LinearIsometryEquiv.piLpCongrLeft_apply]; rcases s with r | j
    · simp [fig3FullRayEquiv_symm_inl]
    · fin_cases j <;> simp [fig3FullRayEquiv_symm_inr_zero, fig3FullRayEquiv_symm_inr_one]
  have hcongr := unitaryReduction_congr (graphScattering hrank hherm hk) U'
    (rayPairingConnection fig3RayEquiv k (fun _ ↦ l)) Ωop P P hU' hsub hsub (fun φ₁ ↦ by
      ext s; rcases s with r | j
      · rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          fig3FullRayEquiv_symm_inl]
        exact ((rayPairingConnection fig3RayEquiv k (fun _ ↦ l) φ₁).2 r).trans
          ((mem_sumRightSubspace_iff _).mp (Ωop _).2 r).symm
      · rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]; fin_cases j
        · rw [show fig3FullRayEquiv.symm (.inr ⟨0, by decide⟩) =
              fig3RayEquiv.symm (.inr ((), false)) from rfl, coe_rayPairingConnection_inr]
          simp [Ωop, fig3PairingMatrix, dotProduct, Fin.sum_univ_two, P,
            fig3FullRayEquiv_symm_inr_one]
        · rw [show fig3FullRayEquiv.symm (.inr ⟨1, by decide⟩) =
              fig3RayEquiv.symm (.inr ((), true)) from rfl, coe_rayPairingConnection_inr]
          simp [Ωop, fig3PairingMatrix, dotProduct, Fin.sum_univ_two, P,
            fig3FullRayEquiv_symm_inr_zero])
    (unreducedRayEquiv fig3RayEquiv x) (by rw [hP_unred x]; exact (sumLeftEquiv _ _ x).2)
  rw [show (⟨P (unreducedRayEquiv fig3RayEquiv x : EuclideanSpace ℂ (Fin 5)), by
      rw [hP_unred x]; exact (sumLeftEquiv (Fin 3) (Fin 2) x).2⟩ :
      ↥(sumRightSubspace (Fin 3) (Fin 2))ᗮ) = sumLeftEquiv (Fin 3) (Fin 2) x from
    Subtype.ext (hP_unred x), fig3_reducedScattering_eq G l hl hrank hherm hk x,
    hP_unred] at hcongr
  ext r; have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3 ⊕ Fin 2) ↦ v (.inl r)) hcongr
  have h2 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u r)
    (unitaryReduction_matrix_eq_schur hS hΩ hinv x)
  dsimp only [U', Ωop, S] at h1; rw [sumLeftEquiv_symm_apply] at h2
  simpa [schurReductionMatrix_def] using h1.trans h2

end Fig3Matrix

end Fig3Reduction

end Papers.arxiv_2407_19536
