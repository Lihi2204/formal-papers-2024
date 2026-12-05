module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.HemispherePolygonHolonomy
public import PaperLib.Probability.StatisticalMechanics.KacWard.Basic
public import Papers.arxiv_2409_19639.Defs

import PaperLib.Geometry.Polygon.EarClipping
import PaperLib.Probability.StatisticalMechanics.KacWard.Formula
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Triangulation Helpers and Regular Tetrahedron Witness

This module provides shared finite-triangulation, trigonometric, polygon-rotation, and vertex-fan
holonomy helpers together with the concrete three-dimensional regular tetrahedron witness (`K₄` on
`Fin 4`) for `arXiv:2409.19639` (*Zeros of Planar Ising Models via Flat SU(2) Connections* by
Marcin Lis) under standard Lean axioms:

1. **Shared helpers**: `mkFiniteTriangulation`, `isTriangulation_of_side_inj`,
   `isConsistentOrientation_of_outgoing_inj`, `eulerChar_eq_of_cards`,
   `linkLen_and_revDart_shift`, `tan_half_arccos_eq`, `exp_half_orientedDihedralAngle_eq`,
   `hemisphere_cond_of_shift`, `isSimple_triangle_of_det_ne_zero`, `evenSubgraphPartition_iso`,
   `fanHolonomy_cast`, `fanHolonomy_comp_finRotate_iterate`, and `isSimple_squareDiamond`.
2. **Regular tetrahedron witness (`K₄` on `Fin 4`)**: `tetrahedronSurfaceEmbedding`,
   `tetrahedronVertices`, `tetrahedronNormals`, `isHemisphereLinkEmbedding_tetrahedron`, exact
   evaluation `livineBonzomDartWeight_tetrahedron = (1 + I * √2) / 3` on every dual dart, and
   direct verification `evenSubgraphPartition_tetrahedron = 0` (`1 + 4 * y ^ 3 + 3 * y ^ 4 = 0`).

## Source correspondence

* `3d.tex`, lines 128–137: regular tetrahedron Livine–Bonzom zero
  witness and critical weight `y = (1 + i √2) / 3`.
-/

public section

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

/-! ### 0. Internal combinatorial, trigonometric, and polygon helpers -/

theorem mkFiniteTriangulation_hasSurfaceLink {Vn Fn deg : ℕ}
    [NeZero deg] (G : SimpleGraph (Fin Vn))
    (sideFn : Fin Fn → Fin 3 → G.Dart)
    (invFn : G.Dart → Fin Fn × Fin 3)
    (revCycle : Fin Vn → Fin deg → G.Dart)
    (htgt : ∀ (f : Fin Fn) (i : Fin 3), (sideFn f i).snd = (sideFn f (finRotate 3 i)).fst)
    (hleft : ∀ (f : Fin Fn) (i : Fin 3), invFn (sideFn f i) = (f, i))
    (hright : ∀ d : G.Dart, sideFn (invFn d).1 (invFn d).2 = d)
    (hrev_fst : ∀ (v : Fin Vn) (m : Fin deg), (revCycle v m).fst = v)
    (hrev_step : ∀ (v : Fin Vn) (m : Fin deg), ∃ (f : Fin Fn) (i : Fin 3),
      sideFn f i = revCycle v m ∧
        (sideFn f ((finRotate 3).symm i)).symm = revCycle v (finRotate deg m))
    (hrev_surj : ∀ d : G.Dart, ∃ m : Fin deg, revCycle d.fst m = d) :
    let C : TauCeti.PolygonalComplex.{0, 0, 0} :=
      { graph := G.toSerreGraph
        Face := Fin Fn
        sides := fun _ ↦ 3
        sides_pos := fun _ ↦ by decide
        side := sideFn
        tgt_side := htgt }
    (∀ v : C.graph.V, C.HasSurfaceLink v) ∧ ∀ e : C.graph.E, C.linkDegree e = 2 := by
  intro C
  have hbij : Function.Bijective C.outgoing := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun d ↦ ⟨(invFn d).1, (invFn d).2⟩, ?_, ?_⟩
    · rintro ⟨f, i⟩
      rw [C.outgoing_def]
      have h := hleft f i
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
    · intro d
      rw [C.outgoing_def]
      exact hright d
  have hsc : ∀ d : C.graph.E, C.sideCount d = 1 := fun d ↦ by
    rw [C.sideCount_def]
    obtain ⟨c, hc⟩ := hbij.2 d
    have _ : Unique {x : C.Corner // C.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  refine ⟨fun v ↦ ?_, ?_⟩
  · have _ : Finite C.Corner := inferInstance
    rw [C.hasSurfaceLink_iff]
    refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
      rw [C.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]⟩
    let node : Fin deg → (C.vertexLink v).V := fun m ↦ ⟨revCycle v m, hrev_fst v m⟩
    have hstep1 : ∀ m : Fin deg,
        Nonempty ((C.vertexLink v).Path (node m) (node (finRotate deg m))) := fun m ↦ by
      obtain ⟨f, i, h1, h2⟩ := hrev_step v m
      have hsrc : C.cornerVertex ⟨f, i⟩ = v :=
        (C.src_outgoing ⟨f, i⟩).symm.trans
          ((congrArg C.graph.src (C.outgoing_def ⟨f, i⟩)).trans
            ((congrArg (fun d : G.Dart ↦ d.fst) h1).trans (hrev_fst v m)))
      exact C.nonempty_vertexLink_path ⟨⟨f, i⟩, hsrc⟩
        (h1.symm.trans (C.outgoing_def ⟨f, i⟩).symm)
        (h2.symm.trans (congrArg C.graph.rev (C.incoming_def ⟨f, i⟩).symm))
    have hiter : ∀ k : ℕ,
        Nonempty ((C.vertexLink v).Path (node 0) (node ((finRotate deg)^[k] 0))) := fun k ↦ by
      induction k with
      | zero => exact ⟨@Quiver.Path.nil _ (C.vertexLink v).toQuiver (node 0)⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨ih.some.comp (hstep1 ((finRotate deg)^[k] 0)).some⟩
    have hrot_iter : ∀ (k : ℕ) (hk : k < deg), (finRotate deg)^[k] 0 = ⟨k, hk⟩ := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        ext
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        exact Nat.mod_eq_of_lt hk
    refine ((C.vertexLink v).connected_iff).mpr ⟨⟨node 0⟩,
      (C.vertexLink v).preconnected_of_forall_nonempty_path (node 0) fun ⟨d, hd⟩ ↦ ?_⟩
    have hdf : (d : G.Dart).fst = v := hd
    obtain ⟨m, hm⟩ := hrev_surj d
    have hnode : (⟨d, hd⟩ : (C.vertexLink v).V) = node ((finRotate deg)^[m.1] 0) := by
      rw [hrot_iter m.1 m.2]
      exact Subtype.ext (hm.symm.trans (by subst hdf; rfl))
    rw [hnode]
    exact hiter m.1
  · intro e
    have _ : Finite C.Corner := inferInstance
    rw [C.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]

/-- Explicit finite-graph constructor for consistently oriented triangular surface embeddings with
`Face := Fin Fn` and constant cyclic vertex links `revCycle`. -/
@[expose] def mkFiniteTriangulation {Vn Fn deg : ℕ} [NeZero deg]
    (G : SimpleGraph (Fin Vn))
    (sideFn : Fin Fn → Fin 3 → G.Dart)
    (invFn : G.Dart → Fin Fn × Fin 3)
    (revCycle : Fin Vn → Fin deg → G.Dart)
    (htgt : ∀ (f : Fin Fn) (i : Fin 3), (sideFn f i).snd = (sideFn f (finRotate 3 i)).fst)
    (hleft : ∀ (f : Fin Fn) (i : Fin 3), invFn (sideFn f i) = (f, i))
    (hright : ∀ d : G.Dart, sideFn (invFn d).1 (invFn d).2 = d)
    (hconn : G.Connected)
    (hrev_fst : ∀ (v : Fin Vn) (m : Fin deg), (revCycle v m).fst = v)
    (hrev_step : ∀ (v : Fin Vn) (m : Fin deg), ∃ (f : Fin Fn) (i : Fin 3),
      sideFn f i = revCycle v m ∧
        (sideFn f ((finRotate 3).symm i)).symm = revCycle v (finRotate deg m))
    (hrev_surj : ∀ d : G.Dart, ∃ m : Fin deg, revCycle d.fst m = d) :
    G.SurfaceEmbedding.{0, 0} :=
  { Face := Fin Fn
    sides := fun _ ↦ 3
    sides_pos := fun _ ↦ by decide
    side := sideFn
    tgt_side := htgt
    connected := SimpleGraph.toSerreGraph_connected_of_connected hconn
    hasSurfaceLink := (mkFiniteTriangulation_hasSurfaceLink G sideFn invFn revCycle
      htgt hleft hright hrev_fst hrev_step hrev_surj).1
    isClosed := TauCeti.SurfaceModel.isClosed_iff_forall_linkDegree_eq_two.mpr
      (mkFiniteTriangulation_hasSurfaceLink G sideFn invFn revCycle
        htgt hleft hright hrev_fst hrev_step hrev_surj).2 }

theorem isTriangulation_of_side_inj {Vn : ℕ} {G : SimpleGraph (Fin Vn)}
    {Φ : G.SurfaceEmbedding.{0, 0}} (hsides : ∀ f, Φ.sides f = 3)
    (hinj : ∀ (f : Φ.Face) (i j : Fin (Φ.sides f)),
      (Φ.side f i).fst = (Φ.side f j).fst → i = j) :
    Φ.IsTriangulation :=
  Φ.isTriangulation_iff.mpr
    ⟨Φ.isStrong_iff.mpr fun f ↦ ⟨hsides f ▸ le_rfl, fun i j hij ↦ hinj f i j hij⟩, hsides⟩

theorem isConsistentOrientation_of_outgoing_inj {Vn : ℕ} {G : SimpleGraph (Fin Vn)}
    {Φ : G.SurfaceEmbedding.{0, 0}}
    (hinj : Function.Injective Φ.toSurfaceModel.outgoing) :
    Φ.IsConsistentOrientation := by
  rw [Φ.isConsistentOrientation_iff]
  intro c₁ c₂ hne hgeom
  let e₁ : G.toSerreGraph.E := Φ.toSurfaceModel.outgoing c₁
  let e₂ : G.toSerreGraph.E := Φ.toSurfaceModel.outgoing c₂
  change G.toSerreGraph.toGeomEdge e₁ = G.toSerreGraph.toGeomEdge e₂ at hgeom
  rw [TauCeti.SerreGraph.toGeomEdge_eq_toGeomEdge_iff] at hgeom
  rcases hgeom with heq | hrev
  · exact (hne (hinj heq.symm)).elim
  · exact hrev

theorem eulerChar_eq_of_cards {Vn Fn E : ℕ} {G : SimpleGraph (Fin Vn)}
    [DecidableRel G.Adj] {Φ : G.SurfaceEmbedding.{0, 0}}
    (hF : Nat.card Φ.Face = Fn) (hE : G.edgeFinset.card = E) :
    Φ.eulerChar = (Vn : ℤ) - (E : ℤ) + (Fn : ℤ) := by
  rw [SurfaceEmbedding.eulerChar_def, TauCeti.PolygonalComplex.eulerChar_def]
  have hV : Nat.card G.toSerreGraph.V = Vn := Nat.card_fin Vn
  have hEg : Nat.card G.toSerreGraph.GeomEdge = E := by
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset, hE]
  change (Nat.card G.toSerreGraph.V : ℤ) - Nat.card G.toSerreGraph.GeomEdge +
    Nat.card Φ.Face = (Vn : ℤ) - (E : ℤ) + (Fn : ℤ)
  rw [hV, hEg, hF]

theorem linkLen_and_revDart_shift {Vn deg : ℕ}
    {G : SimpleGraph (Fin Vn)} {Φ : G.SurfaceEmbedding.{0, 0}}
    (ho : Φ.IsConsistentOrientation)
    (revCycle : Fin Vn → Fin deg → G.Dart)
    (hrev_fst : ∀ (v : Fin Vn) (m : Fin deg), (revCycle v m).fst = v)
    (hrev_inj : ∀ (v : Fin Vn) (m₁ m₂ : Fin deg), revCycle v m₁ = revCycle v m₂ → m₁ = m₂)
    (hrev_surj : ∀ d : G.Dart, ∃ m : Fin deg, revCycle d.fst m = d)
    (hrev_step : ∀ (v : Fin Vn) (m : Fin deg), ∃ (f : Φ.Face) (i : Fin (Φ.sides f)),
      Φ.side f i = revCycle v m ∧
        (Φ.side f ((finRotate (Φ.sides f)).symm i)).symm = revCycle v (finRotate deg m))
    (v : Fin Vn) :
    ∃ (hlen : Φ.linkLen v = deg) (s : Fin deg),
      ∀ m : Fin deg,
        vertexLinkRevDart Φ ho v (Fin.cast hlen.symm m) =
          revCycle v ((finRotate deg)^[m.1] s) := by
  have hbij : Function.Bijective
      (fun m : Fin deg ↦ (⟨revCycle v m, hrev_fst v m⟩ : {d : G.Dart // d.fst = v})) := by
    refine ⟨fun m₁ m₂ h ↦ hrev_inj v m₁ m₂ (congrArg Subtype.val h), fun ⟨d, hd⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hrev_surj d
    subst hd
    exact ⟨m, Subtype.ext hm⟩
  have hlen : Φ.linkLen v = deg := by
    rw [Φ.linkLen_def, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]
  refine ⟨hlen, ?_⟩
  have hrot_step : ∀ a : Fin deg,
      (Φ.vertexRotPerm ho).symm (revCycle v a) = revCycle v (finRotate deg a) := fun a ↦ by
    obtain ⟨f, i, h1, h2⟩ := hrev_step v a
    rw [← h1, Φ.vertexRotPerm_symm_apply, Φ.cornerOfDart_side ho f i,
      TauCeti.PolygonalComplex.incoming_def]
    exact h2
  obtain ⟨s, hs⟩ := hbij.2 ⟨vertexLinkRevDart Φ ho v 0, vertexLinkRevDart_fst Φ ho v 0⟩
  have hs0 : vertexLinkRevDart Φ ho v 0 = revCycle v s := (congrArg Subtype.val hs).symm
  refine ⟨s, fun m ↦ ?_⟩
  have hind : ∀ (k : ℕ) (hk : k < deg),
      vertexLinkRevDart Φ ho v ⟨k, hlen ▸ hk⟩ = revCycle v ((finRotate deg)^[k] s) := by
    intro k hk
    induction k with
    | zero =>
      have hz : (⟨0, hlen ▸ hk⟩ : Fin (Φ.linkLen v)) = 0 := Fin.ext rfl
      rw [hz, hs0]; rfl
    | succ k ih =>
      have hrot_fin : finRotate (Φ.linkLen v) ⟨k, by omega⟩ = ⟨k + 1, hlen ▸ hk⟩ := by
        ext
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_mk,
          Fin.val_mk, hlen]
        exact Nat.mod_eq_of_lt hk
      rw [← hrot_fin, vertexLinkRevDart_finRotate, ih (by omega), hrot_step,
        Function.iterate_succ_apply']
  exact hind m.1 m.2

theorem tan_half_arccos_eq {c t : ℝ} (hc1 : -1 < c) (hc2 : c < 1) (ht : 0 ≤ t)
    (heq : (1 + c) * t ^ 2 = 1 - c) :
    Real.tan (Real.arccos c / 2) = t := by
  set φ := Real.arccos c
  have hφ0 : 0 < φ := Real.arccos_pos.mpr hc2
  have hφpi : φ < π := Real.arccos_lt_pi.mpr hc1
  have hcosφ : Real.cos φ = c := Real.cos_arccos hc1.le hc2.le
  have hcos_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan (φ / 2) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hsq := Real.sin_sq_add_cos_sq (φ / 2)
  have h2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (φ / 2)
    rwa [show 2 * (φ / 2) = φ by ring] at this
  have hsin2 : 2 * Real.sin (φ / 2) ^ 2 = 1 - c := by linarith
  have hcos2 : 2 * Real.cos (φ / 2) ^ 2 = 1 + c := by linarith
  have htan_sq : (1 + c) * Real.tan (φ / 2) ^ 2 = 1 - c := by
    rw [Real.tan_eq_sin_div_cos, div_pow, ← hcos2, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero 2 hcos_pos.ne'), hsin2]
  have hdiff : (1 + c) * (Real.tan (φ / 2) ^ 2 - t ^ 2) = 0 := by linarith
  have hsq_eq : Real.tan (φ / 2) ^ 2 = t ^ 2 := by
    have : Real.tan (φ / 2) ^ 2 - t ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by linarith)
    linarith
  nlinarith [sq_nonneg (Real.tan (φ / 2) - t)]

theorem exp_half_orientedDihedralAngle_eq {axis n₁ n₂ : Fin 3 → ℝ}
    (ha : axis ⬝ᵥ axis = 1) (h1 : n₁ ⬝ᵥ n₁ = 1) (h2 : n₂ ⬝ᵥ n₂ = 1)
    (ha1 : axis ⬝ᵥ n₁ = 0) (ha2 : axis ⬝ᵥ n₂ = 0)
    {a b : ℝ} (ha_pos : 0 < a) (hre : a ^ 2 - b ^ 2 = n₁ ⬝ᵥ n₂)
    (him : 2 * a * b = (axis ⨯₃ n₁) ⬝ᵥ n₂) :
    Complex.exp (Complex.I * (EuclideanGeometry.orientedDihedralAngle axis n₁ n₂ : ℂ) / 2) =
      (a : ℂ) + Complex.I * (b : ℂ) := by
  obtain ⟨hcos, hsin⟩ := EuclideanGeometry.cos_sin_orientedDihedralAngle ha h1 h2 ha1 ha2
  obtain ⟨hgt, hle⟩ := EuclideanGeometry.orientedDihedralAngle_mem_Ioc axis n₁ n₂
  set ϑ := EuclideanGeometry.orientedDihedralAngle axis n₁ n₂
  have hlt : ϑ < π := lt_of_le_of_ne hle fun hpi ↦ by
    have hcpi : Real.cos ϑ = -1 := by rw [hpi, Real.cos_pi]
    have hspi : Real.sin ϑ = 0 := by rw [hpi, Real.sin_pi]
    have hb0 : b = 0 := by nlinarith
    nlinarith [sq_nonneg a]
  have hcos_half : 0 < Real.cos (ϑ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set z₁ : ℂ := Complex.exp (Complex.I * (ϑ : ℂ) / 2)
  set z₂ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hz₁_eq : z₁ = (Real.cos (ϑ / 2) : ℂ) + (Real.sin (ϑ / 2) : ℂ) * Complex.I := by
    have hexp : Complex.I * (ϑ : ℂ) / 2 = ((ϑ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show z₁ = Complex.exp (Complex.I * (ϑ : ℂ) / 2) from rfl, hexp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq_eq : z₁ ^ 2 = z₂ ^ 2 := by
    have hz₁2 : z₁ ^ 2 = Complex.exp (((ϑ : ℂ) * Complex.I)) := by
      dsimp only [z₁]
      rw [sq, ← Complex.exp_add]
      congr 1; ring
    rw [hz₁2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · dsimp only [z₂]
      simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith
    · dsimp only [z₂]
      simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith
  have hmul : (z₁ - z₂) * (z₁ + z₂) = 0 := by linear_combination hsq_eq
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre_add := congrArg Complex.re hadd
    rw [hz₁_eq] at hre_add
    dsimp only [z₂] at hre_add
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at hre_add
    linarith

private lemma polygon_ext {P : Type*} {n : ℕ} {p q : Polygon P n}
    (h : ∀ i, p i = q i) : p = q := by
  cases p; cases q; congr; exact funext h

private lemma isSimple_iterate_rotate {k : ℕ} {poly : Polygon ℂ k}
    (h : poly.IsSimple ℝ) (s : ℕ) : (Polygon.rotate^[s] poly).IsSimple ℝ := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact (Polygon.isSimple_rotate_iff _).mpr ih

private lemma iterate_rotate_apply {k : ℕ} (poly : Polygon ℂ k) (s : ℕ) (m : Fin k) :
    (Polygon.rotate^[s] poly) m = poly ((finRotate k)^[s] m) := by
  induction s generalizing m with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih,
      ← Function.iterate_succ_apply (finRotate k) s m]

theorem hemisphere_cond_of_shift {L k : ℕ} [NeZero k] (hk : L = k)
    {r : Fin L → Fin 3 → ℝ} {r₀ : Fin k → Fin 3 → ℝ}
    {F : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {s : ℕ}
    (hshift : ∀ m : Fin k, r (Fin.cast hk.symm m) = r₀ ((finRotate k)^[s] m))
    (hz₀ : ∀ m : Fin k, 0 < (F.1 *ᵥ r₀ m) 2)
    (hsimp₀ : (EuclideanGeometry.gnomonicPolygonZ (fun m ↦ F.1 *ᵥ r₀ m)).IsSimple ℝ) :
    (∀ m : Fin L, 0 < (F.1 *ᵥ r m) 2) ∧
      (Polygon.mk fun m : Fin L ↦
        (⟨(F.1 *ᵥ r m) 0 / (F.1 *ᵥ r m) 2,
          (F.1 *ᵥ r m) 1 / (F.1 *ᵥ r m) 2⟩ : ℂ)).IsSimple ℝ := by
  subst hk
  refine ⟨fun m ↦ by rw [show r m = r₀ ((finRotate L)^[s] m) from hshift m]; exact hz₀ _, ?_⟩
  have hpoly : (Polygon.mk fun m : Fin L ↦
      (⟨(F.1 *ᵥ r m) 0 / (F.1 *ᵥ r m) 2,
        (F.1 *ᵥ r m) 1 / (F.1 *ᵥ r m) 2⟩ : ℂ)) =
      Polygon.rotate^[s] (EuclideanGeometry.gnomonicPolygonZ (fun m ↦ F.1 *ᵥ r₀ m)) := by
    apply polygon_ext; intro m
    rw [iterate_rotate_apply, EuclideanGeometry.gnomonicPolygonZ_apply,
      EuclideanGeometry.gnomonicProjZ_def]
    have hm : r m = r₀ ((finRotate L)^[s] m) := hshift m
    simp [hm]
  rw [hpoly]
  exact isSimple_iterate_rotate hsimp₀ s

theorem isSimple_triangle_of_det_ne_zero (p : Fin 3 → ℂ)
    (hdet : (p 1 - p 0).re * (p 2 - p 0).im - (p 1 - p 0).im * (p 2 - p 0).re ≠ 0) :
    (Polygon.mk p).IsSimple ℝ := by
  have hind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hre := congrArg Complex.re hg
    have him := congrArg Complex.im hg
    change (g i₁ • (p 1 - p 0) + g i₂ • (p 2 - p 0)).re = 0 at hre
    change (g i₁ • (p 1 - p 0) + g i₂ • (p 2 - p 0)).im = 0 at him
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hmul1 : g i₁ * ((p 1 - p 0).re * (p 2 - p 0).im -
        (p 1 - p 0).im * (p 2 - p 0).re) = 0 := by
      linear_combination (p 2 - p 0).im * hre - (p 2 - p 0).re * him
    have hmul2 : g i₂ * ((p 1 - p 0).re * (p 2 - p 0).im -
        (p 1 - p 0).im * (p 2 - p 0).re) = 0 := by
      linear_combination -(p 1 - p 0).im * hre + (p 1 - p 0).re * him
    have hg1 : g i₁ = 0 := (mul_eq_zero.mp hmul1).resolve_right hdet
    have hg2 : g i₂ = 0 := (mul_eq_zero.mp hmul2).resolve_right hdet
    have hi_mem : i ∈ ({i₁, i₂} : Finset {x : Fin 3 // x ≠ 0}) := huniv ▸ Finset.mem_univ i
    rcases Finset.mem_insert.mp hi_mem with rfl | h2
    · exact hg1
    · rw [Finset.mem_singleton.mp h2]; exact hg2
  exact Affine.Triangle.toPolygon_isSimple ⟨p, hind⟩

theorem evenSubgraphPartition_iso {V₁ V₂ R : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [CommSemiring R]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (iso : G₁ ≃g G₂) (x : Sym2 V₂ → R) :
    G₂.evenSubgraphPartition x = G₁.evenSubgraphPartition (fun e ↦ x (Sym2.map iso e)) := by
  rw [evenSubgraphPartition_def, evenSubgraphPartition_def]
  let fEmb : Sym2 V₁ ↪ Sym2 V₂ := ⟨Sym2.map iso, Sym2.map.injective iso.injective⟩
  let gEmb : Sym2 V₂ ↪ Sym2 V₁ := ⟨Sym2.map iso.symm, Sym2.map.injective iso.symm.injective⟩
  have hfilter : ∀ (ω : Finset (Sym2 V₁)) (v : V₂),
      ((ω.map fEmb).filter (v ∈ ·)).card = (ω.filter (iso.symm v ∈ ·)).card := by
    intro ω v
    refine Finset.card_bij (fun s _ ↦ Sym2.map iso.symm s)
      (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ (Sym2.map.injective iso.symm.injective) h) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_map] at hs
      rcases hs with ⟨⟨e, he, rfl⟩, hv⟩
      refine Finset.mem_filter.mpr ⟨by simpa [fEmb, Sym2.map_map] using he, ?_⟩
      simpa [fEmb, Sym2.map_map] using (Sym2.mem_map (f := iso.symm)).mpr ⟨v, hv, by simp⟩
    · rw [Finset.mem_filter] at hs
      exact ⟨fEmb s, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨s, hs.1, rfl⟩,
        (Sym2.mem_map (f := iso)).mpr ⟨iso.symm v, hs.2, by simp⟩⟩, by simp [fEmb, Sym2.map_map]⟩
  have hfilter_inv : ∀ (ω' : Finset (Sym2 V₂)) (v : V₁),
      ((ω'.map gEmb).filter (v ∈ ·)).card = (ω'.filter (iso v ∈ ·)).card := by
    intro ω' v
    refine Finset.card_bij (fun s _ ↦ Sym2.map iso s)
      (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ (Sym2.map.injective iso.injective) h) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_map] at hs
      rcases hs with ⟨⟨e, he, rfl⟩, hv⟩
      refine Finset.mem_filter.mpr ⟨by simpa [gEmb, Sym2.map_map] using he, ?_⟩
      simpa [gEmb, Sym2.map_map] using (Sym2.mem_map (f := iso)).mpr ⟨v, hv, by simp⟩
    · rw [Finset.mem_filter] at hs
      exact ⟨gEmb s, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨s, hs.1, rfl⟩,
        (Sym2.mem_map (f := iso.symm)).mpr ⟨iso v, hs.2, by simp⟩⟩, by simp [gEmb, Sym2.map_map]⟩
  refine (Finset.sum_bij (fun ω _ ↦ ω.map fEmb) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective fEmb h) (fun ω' hω' ↦ ?_) (fun ω _ ↦ ?_)).symm
  · rw [mem_evenSubgraphs_iff] at hω ⊢
    refine ⟨fun s hs ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hs
      rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with | _ a b =>
      exact iso.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp (hω.1 he))
    · rw [hfilter]; exact hω.2 (iso.symm v)
  · rw [mem_evenSubgraphs_iff] at hω'
    refine ⟨ω'.map gEmb, (mem_evenSubgraphs_iff G₁).mpr ⟨fun s hs ↦ ?_, fun v ↦ ?_⟩, ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hs
      rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with | _ a b =>
      exact iso.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp (hω'.1 he))
    · rw [hfilter_inv]; exact hω'.2 (iso v)
    · ext s
      simp only [Finset.mem_map, fEmb, gEmb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨e, ⟨a, ha, rfl⟩, rfl⟩; simpa [Sym2.map_map] using ha
      · intro hs; exact ⟨Sym2.map iso.symm s, ⟨s, hs, rfl⟩, by simp [Sym2.map_map]⟩
  · simp [Finset.prod_map, fEmb]

private lemma even_card_filter_three_iff {α : Type*} [DecidableEq α]
    {T : Finset α} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hsub : T ⊆ {a, b, c}) :
    Even T.card ↔ decide (a ∈ T) = xor (decide (b ∈ T)) (decide (c ∈ T)) := by
  have h1 : T = (if a ∈ T then {a} else ∅) ∪
      ((if b ∈ T then {b} else ∅) ∪ (if c ∈ T then {c} else ∅)) := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · intro hx
      have hx' := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · left; simp [hx]
      · right; left; simp [hx]
      · right; right; simp [hx]
    · rintro (h | h | h) <;> split_ifs at h with hm <;>
        simp only [Finset.mem_singleton, Finset.notMem_empty] at h <;> rwa [h]
  have hc : T.card = (if a ∈ T then 1 else 0) +
      ((if b ∈ T then 1 else 0) + (if c ∈ T then 1 else 0)) := by
    nth_rw 1 [h1]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [hbc]
    · split_ifs <;> simp [hab, hac]
  rw [hc]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> by_cases hcc : c ∈ T <;>
    simp only [ha, hb, hcc, ite_true, ite_false] <;> decide

theorem fanHolonomy_cast {k l : ℕ} (h : k = l) (r : Fin k → Fin 3 → ℝ) :
    EuclideanGeometry.fanHolonomy r =
      EuclideanGeometry.fanHolonomy (fun m : Fin l ↦ r (Fin.cast h.symm m)) := by
  subst h; rfl

theorem fanHolonomy_comp_finRotate_iterate {k : ℕ} {r : Fin k → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hnc : ∀ m, r m ⨯₃ r (finRotate k m) ≠ 0) (s : ℕ) :
    EuclideanGeometry.fanHolonomy (fun m ↦ r ((finRotate k)^[s] m)) =
      EuclideanGeometry.fanHolonomy r := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hcomp : (fun m ↦ r ((finRotate k)^[s + 1] m)) =
        (fun m ↦ r ((finRotate k)^[s] m)) ∘ finRotate k := by
      ext m; simp [Function.iterate_succ_apply]
    rw [hcomp, EuclideanGeometry.fanHolonomy_comp_finRotate]
    · exact ih
    · intro m; exact hunit _
    · intro m
      have hr : (finRotate k)^[s] (finRotate k m) = finRotate k ((finRotate k)^[s] m) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      rw [hr]; exact hnc _

theorem isSimple_squareDiamond :
    (Polygon.mk ![1, -Complex.I, -1, Complex.I]).IsSimple ℝ := by
  let f : ℂ →ᵃ[ℝ] ℂ :=
    { toFun := fun z ↦ (-1 + Complex.I) * z + 1
      linear :=
        { toFun := fun z ↦ (-1 + Complex.I) * z
          map_add' := fun x y ↦ mul_add _ _ _
          map_smul' := fun r z ↦ by
            simp only [RingHom.id_apply, Complex.real_smul]; ring }
      map_vadd' := fun p v ↦ by
        change (-1 + Complex.I) * (v + p) + 1 =
          ((-1 + Complex.I) * v) + ((-1 + Complex.I) * p + 1)
        ring }
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hc : (-1 + Complex.I : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
    exact mul_left_cancel₀ hc (add_right_cancel hxy)
  have hpoly : Polygon.mk ![1, -Complex.I, -1, Complex.I] =
      Polygon.unitSquareComplex.reverse.map f := by
    apply polygon_ext; intro i
    have hmap : (Polygon.unitSquareComplex.reverse.map f).vertices i =
        f (Polygon.unitSquareComplex (-i)) := by
      rw [Polygon.map_apply, Polygon.reverse_apply]
    change (![1, -Complex.I, -1, Complex.I] : Fin 4 → ℂ) i =
      (Polygon.unitSquareComplex.reverse.map f).vertices i
    rw [hmap]
    fin_cases i
    · change (1 : ℂ) = f (Polygon.unitSquareComplex 0)
      rw [Polygon.unitSquareComplex_zero]; simp [f]
    · change (-Complex.I : ℂ) = f (Polygon.unitSquareComplex 3)
      rw [Polygon.unitSquareComplex_three]; apply Complex.ext <;> simp [f]
    · change (-1 : ℂ) = f (Polygon.unitSquareComplex 2)
      rw [Polygon.unitSquareComplex_two]; apply Complex.ext <;> simp [f]
    · change (Complex.I : ℂ) = f (Polygon.unitSquareComplex 1)
      rw [Polygon.unitSquareComplex_one]; dsimp [f]; ring
  rw [hpoly]
  exact Polygon.isSimple_unitSquareComplex.reverse.map hf_inj

/-! ### 1. Positive Witness 1: Regular Tetrahedron (`K₄` on `Fin 4`) -/

/-- Boundary dart table around each face of the regular tetrahedron. -/
@[expose] def tetSideFn : Fin 4 → Fin 3 → (⊤ : SimpleGraph (Fin 4)).Dart
  | 0, 0 => ⟨(1, 2), by decide⟩ | 0, 1 => ⟨(2, 3), by decide⟩ | 0, 2 => ⟨(3, 1), by decide⟩
  | 1, 0 => ⟨(0, 3), by decide⟩ | 1, 1 => ⟨(3, 2), by decide⟩ | 1, 2 => ⟨(2, 0), by decide⟩
  | 2, 0 => ⟨(0, 1), by decide⟩ | 2, 1 => ⟨(1, 3), by decide⟩ | 2, 2 => ⟨(3, 0), by decide⟩
  | 3, 0 => ⟨(0, 2), by decide⟩ | 3, 1 => ⟨(2, 1), by decide⟩ | 3, 2 => ⟨(1, 0), by decide⟩

/-- Inverse lookup from darts of `K₄` to `(face, cornerIndex)` in `tetSideFn`. -/
@[expose] def tetInvFn : (⊤ : SimpleGraph (Fin 4)).Dart → Fin 4 × Fin 3
  | ⟨(1, 2), _⟩ => (0, 0) | ⟨(2, 3), _⟩ => (0, 1) | ⟨(3, 1), _⟩ => (0, 2)
  | ⟨(0, 3), _⟩ => (1, 0) | ⟨(3, 2), _⟩ => (1, 1) | ⟨(2, 0), _⟩ => (1, 2)
  | ⟨(0, 1), _⟩ => (2, 0) | ⟨(1, 3), _⟩ => (2, 1) | ⟨(3, 0), _⟩ => (2, 2)
  | ⟨(0, 2), _⟩ => (3, 0) | ⟨(2, 1), _⟩ => (3, 1) | ⟨(1, 0), _⟩ => (3, 2)
  | ⟨(0, 0), h⟩ => (h rfl).elim | ⟨(1, 1), h⟩ => (h rfl).elim
  | ⟨(2, 2), h⟩ => (h rfl).elim | ⟨(3, 3), h⟩ => (h rfl).elim

/-- Cyclic clockwise list of outgoing primal darts around each vertex of `K₄`. -/
@[expose] def tetRevCycle : Fin 4 → Fin 3 → (⊤ : SimpleGraph (Fin 4)).Dart
  | 0, 0 => ⟨(0, 1), by decide⟩ | 0, 1 => ⟨(0, 3), by decide⟩ | 0, 2 => ⟨(0, 2), by decide⟩
  | 1, 0 => ⟨(1, 2), by decide⟩ | 1, 1 => ⟨(1, 3), by decide⟩ | 1, 2 => ⟨(1, 0), by decide⟩
  | 2, 0 => ⟨(2, 3), by decide⟩ | 2, 1 => ⟨(2, 1), by decide⟩ | 2, 2 => ⟨(2, 0), by decide⟩
  | 3, 0 => ⟨(3, 1), by decide⟩ | 3, 1 => ⟨(3, 2), by decide⟩ | 3, 2 => ⟨(3, 0), by decide⟩

theorem tetSideFn_tgt :
    ∀ (f : Fin 4) (i : Fin 3), (tetSideFn f i).snd = (tetSideFn f (finRotate 3 i)).fst := by
  decide

/-- Canonical consistently oriented planar triangulation of `K₄ = (⊤ : SimpleGraph (Fin 4))` with
four triangular faces indexed by the opposite primal vertex in `Fin 4`. -/
@[expose] def tetrahedronSurfaceEmbedding : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0} :=
  mkFiniteTriangulation (⊤ : SimpleGraph (Fin 4)) tetSideFn tetInvFn tetRevCycle
    tetSideFn_tgt (by decide) (by decide) SimpleGraph.connected_top
    (by decide) (by decide) (by decide)

/-- `Equiv` identifying `tetrahedronSurfaceEmbedding.Face` with `Fin 4` (the opposite vertex). -/
@[expose] def tetrahedronFaceEquiv : tetrahedronSurfaceEmbedding.Face ≃ Fin 4 :=
  Equiv.refl (Fin 4)

theorem tetrahedronFaceEquiv_def :
    tetrahedronFaceEquiv = Equiv.refl (Fin 4) := by rfl

instance instFintypeTetrahedronFace : Fintype tetrahedronSurfaceEmbedding.Face :=
  inferInstanceAs (Fintype (Fin 4))

instance instDecidableEqTetrahedronFace : DecidableEq tetrahedronSurfaceEmbedding.Face :=
  inferInstanceAs (DecidableEq (Fin 4))

private lemma tet_sides_eq (u : Fin 4) :
    tetrahedronSurfaceEmbedding.sides (tetrahedronFaceEquiv.symm u) = 3 := rfl

private lemma tet_side_eq (u : Fin 4) (i : Fin 3) :
    tetrahedronSurfaceEmbedding.side (tetrahedronFaceEquiv.symm u)
      (Fin.cast (tet_sides_eq u).symm i) = tetSideFn u i := rfl

theorem isTriangulation_tetrahedronSurfaceEmbedding :
    tetrahedronSurfaceEmbedding.IsTriangulation :=
  isTriangulation_of_side_inj (fun _ ↦ rfl) (fun (f : Fin 4) i j hij ↦ by
    have hij' : (tetSideFn f i).fst = (tetSideFn f j).fst := hij
    fin_cases f <;> fin_cases i <;> fin_cases j <;> first | rfl | cases hij')

theorem isConsistentOrientation_tetrahedronSurfaceEmbedding :
    tetrahedronSurfaceEmbedding.IsConsistentOrientation := by
  refine isConsistentOrientation_of_outgoing_inj fun c₁ c₂ heq ↦ ?_
  rcases c₁ with ⟨(f₁ : Fin 4), (i₁ : Fin 3)⟩
  rcases c₂ with ⟨(f₂ : Fin 4), (i₂ : Fin 3)⟩
  have heq' : tetSideFn f₁ i₁ = tetSideFn f₂ i₂ := by
    rw [TauCeti.PolygonalComplex.outgoing_def, TauCeti.PolygonalComplex.outgoing_def] at heq
    exact heq
  have h := congrArg tetInvFn heq'
  have hl : ∀ (u : Fin 4) (i : Fin 3), tetInvFn (tetSideFn u i) = (u, i) := by decide
  rw [hl f₁ i₁, hl f₂ i₂] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

theorem eulerChar_tetrahedronSurfaceEmbedding :
    tetrahedronSurfaceEmbedding.eulerChar = 2 :=
  eulerChar_eq_of_cards (G := (⊤ : SimpleGraph (Fin 4))) (Φ := tetrahedronSurfaceEmbedding)
    (Fn := 4) (E := 6) (Nat.card_fin 4) (by decide)

theorem isOrientedPlanarTriangulation_tetrahedronSurfaceEmbedding :
    tetrahedronSurfaceEmbedding.IsOrientedPlanarTriangulation :=
  tetrahedronSurfaceEmbedding.isOrientedPlanarTriangulation_iff.mpr
    ⟨isTriangulation_tetrahedronSurfaceEmbedding,
      isConsistentOrientation_tetrahedronSurfaceEmbedding,
      eulerChar_tetrahedronSurfaceEmbedding⟩

theorem isSimpleDual_tetrahedronSurfaceEmbedding :
    tetrahedronSurfaceEmbedding.IsSimpleDual :=
  tetrahedronSurfaceEmbedding.isSimpleDual_of_four_le_card
    isTriangulation_tetrahedronSurfaceEmbedding (by rw [Nat.card_fin])

/-- Vertex coordinates in `ℝ³` of the regular tetrahedron `K₄` inscribed in `[-1, 1]³`. -/
def tetrahedronVertices : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem tetrahedronVertices_def :
    tetrahedronVertices = ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] := by rfl

@[simp, grind =]
theorem tetrahedronVertices_apply (v : Fin 4) :
    tetrahedronVertices v =
      ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] v := by rfl

/-- Clockwise unit face normals of the regular tetrahedron (`-x(v) / √3` on the face opposite
vertex `v`), matching `IsOrientedImmersion` on `tetrahedronSurfaceEmbedding`. -/
noncomputable def tetrahedronNormals : tetrahedronSurfaceEmbedding.Face → Fin 3 → ℝ :=
  fun u ↦ (√3)⁻¹ • (-tetrahedronVertices (tetrahedronFaceEquiv u))

theorem tetrahedronNormals_def :
    tetrahedronNormals = fun u ↦ (√3)⁻¹ • (-tetrahedronVertices (tetrahedronFaceEquiv u)) := by
  rfl

@[simp, grind =]
theorem tetrahedronNormals_apply (u : tetrahedronSurfaceEmbedding.Face) :
    tetrahedronNormals u = (√3)⁻¹ • (-tetrahedronVertices (tetrahedronFaceEquiv u)) := by rfl

private lemma tet_triVert_eq (u : Fin 4) (i : Fin 3) :
    triVert tetrahedronSurfaceEmbedding isTriangulation_tetrahedronSurfaceEmbedding
        (tetrahedronFaceEquiv.symm u) i =
      (tetSideFn u i).fst := by
  rw [triVert_def, SimpleGraph.SurfaceEmbedding.faceVertex_def]
  exact congrArg (fun d : (⊤ : SimpleGraph (Fin 4)).Dart ↦ d.fst) (tet_side_eq u i)

private lemma tet_cross_eval (u : Fin 4) :
    let htri := isTriangulation_tetrahedronSurfaceEmbedding
    let f := tetrahedronFaceEquiv.symm u
    (tetrahedronVertices (triVert tetrahedronSurfaceEmbedding htri f 1) -
      tetrahedronVertices (triVert tetrahedronSurfaceEmbedding htri f 0)) ⨯₃
      (tetrahedronVertices (triVert tetrahedronSurfaceEmbedding htri f 2) -
        tetrahedronVertices (triVert tetrahedronSurfaceEmbedding htri f 0)) =
      (-4 : ℝ) • (-tetrahedronVertices u) := by
  fin_cases u <;> ext j <;> fin_cases j <;>
    simp [tet_triVert_eq, tetSideFn, tetrahedronVertices, cross_apply] <;> norm_num

theorem isOrientedImmersion_tetrahedron :
    IsOrientedImmersion tetrahedronSurfaceEmbedding isTriangulation_tetrahedronSurfaceEmbedding
      isConsistentOrientation_tetrahedronSurfaceEmbedding
      tetrahedronVertices tetrahedronNormals := by
  rw [isOrientedImmersion_iff]
  intro f
  obtain ⟨u, rfl⟩ := tetrahedronFaceEquiv.symm.surjective f
  have hcr := tet_cross_eval u
  have hcr_ne : (tetrahedronVertices (triVert tetrahedronSurfaceEmbedding
        isTriangulation_tetrahedronSurfaceEmbedding (tetrahedronFaceEquiv.symm u) 1) -
      tetrahedronVertices (triVert tetrahedronSurfaceEmbedding
        isTriangulation_tetrahedronSurfaceEmbedding (tetrahedronFaceEquiv.symm u) 0)) ⨯₃
      (tetrahedronVertices (triVert tetrahedronSurfaceEmbedding
        isTriangulation_tetrahedronSurfaceEmbedding (tetrahedronFaceEquiv.symm u) 2) -
      tetrahedronVertices (triVert tetrahedronSurfaceEmbedding
        isTriangulation_tetrahedronSurfaceEmbedding (tetrahedronFaceEquiv.symm u) 0)) ≠ 0 := by
    rw [hcr]
    refine smul_ne_zero (by norm_num) ?_
    intro h0
    have h00 := congrFun h0 0
    fin_cases u <;> simp [tetrahedronVertices] at h00
  refine ⟨hcr_ne, ?_⟩
  rw [EuclideanGeometry.unitVecCrossNorm_def, ← cross_anticomm, hcr, smul_neg, neg_smul, neg_neg,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdot : (-tetrahedronVertices u) ⬝ᵥ (-tetrahedronVertices u) = 3 := by
    fin_cases u <;> simp [tetrahedronVertices, dotProduct, Fin.sum_univ_three] <;> norm_num
  rw [hdot, show (4 : ℝ) * ((4 : ℝ) * 3) = (4 * √3) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity),
    tetrahedronNormals_apply, Equiv.apply_symm_apply]
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, mul_inv]
  ring

theorem isOpenTriangleDisjointEmbedding_tetrahedron :
    IsOpenTriangleDisjointEmbedding tetrahedronSurfaceEmbedding
      isTriangulation_tetrahedronSurfaceEmbedding
      isConsistentOrientation_tetrahedronSurfaceEmbedding
      tetrahedronVertices tetrahedronNormals := by
  refine isOpenTriangleDisjointEmbedding_iff.mpr ⟨isOrientedImmersion_tetrahedron, ?_⟩
  intro f f' hne
  obtain ⟨u, rfl⟩ := tetrahedronFaceEquiv.symm.surjective f
  obtain ⟨u', rfl⟩ := tetrahedronFaceEquiv.symm.surjective f'
  have hu_ne : u ≠ u' := fun h ↦ hne (congrArg tetrahedronFaceEquiv.symm h)
  rw [Set.disjoint_left]
  intro q hqu hqu'
  rw [mem_faceTriangle_iff, mem_openTriangle3D_iff] at hqu hqu'
  rcases hqu with ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum, rfl⟩
  rcases hqu' with ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsum', hqeq⟩
  have hdot_ne : ∀ v w : Fin 4, v ≠ w →
      tetrahedronVertices v ⬝ᵥ tetrahedronVertices w = -1 := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;>
      simp [tetrahedronVertices, dotProduct, Fin.sum_univ_three] at hvw ⊢
  have hdot_eq : ∀ v : Fin 4, tetrahedronVertices v ⬝ᵥ tetrahedronVertices v = 3 := by
    intro v; fin_cases v <;> simp [tetrahedronVertices, dotProduct, Fin.sum_univ_three] <;> norm_num
  have htv_ne : ∀ (g : Fin 4) (i : Fin 3),
      triVert tetrahedronSurfaceEmbedding isTriangulation_tetrahedronSurfaceEmbedding
        (tetrahedronFaceEquiv.symm g) i ≠ g :=
    fun g i ↦ by rw [tet_triVert_eq]; fin_cases g <;> fin_cases i <;> decide
  have hlhs : tetrahedronVertices u ⬝ᵥ
      (a₁ • tetrahedronVertices (triVert _ isTriangulation_tetrahedronSurfaceEmbedding
          (tetrahedronFaceEquiv.symm u) 0) +
       a₂ • tetrahedronVertices (triVert _ isTriangulation_tetrahedronSurfaceEmbedding
          (tetrahedronFaceEquiv.symm u) 1) +
       a₃ • tetrahedronVertices (triVert _ isTriangulation_tetrahedronSurfaceEmbedding
          (tetrahedronFaceEquiv.symm u) 2)) = -1 := by
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hdot_ne u _ (htv_ne u 0).symm, hdot_ne u _ (htv_ne u 1).symm,
      hdot_ne u _ (htv_ne u 2).symm]
    simp only [smul_eq_mul]; linarith
  have htv_mem : u = triVert _ isTriangulation_tetrahedronSurfaceEmbedding
        (tetrahedronFaceEquiv.symm u') 0 ∨
      u = triVert _ isTriangulation_tetrahedronSurfaceEmbedding
        (tetrahedronFaceEquiv.symm u') 1 ∨
      u = triVert _ isTriangulation_tetrahedronSurfaceEmbedding
        (tetrahedronFaceEquiv.symm u') 2 := by
    simp only [tet_triVert_eq]; revert hu_ne; fin_cases u <;> fin_cases u' <;> decide
  have hrhs_gt : -1 < tetrahedronVertices u ⬝ᵥ
      (b₁ • tetrahedronVertices (triVert _ isTriangulation_tetrahedronSurfaceEmbedding
          (tetrahedronFaceEquiv.symm u') 0) +
       b₂ • tetrahedronVertices (triVert _ isTriangulation_tetrahedronSurfaceEmbedding
          (tetrahedronFaceEquiv.symm u') 1) +
       b₃ • tetrahedronVertices (triVert _ isTriangulation_tetrahedronSurfaceEmbedding
          (tetrahedronFaceEquiv.symm u') 2)) := by
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    rcases htv_mem with h0 | h1 | h2
    · rw [← h0, hdot_eq u,
        hdot_ne u _ (by rw [h0]; exact (triVert_injective _ _ _).ne (by decide)),
        hdot_ne u _ (by rw [h0]; exact (triVert_injective _ _ _).ne (by decide))]
      linarith
    · rw [← h1, hdot_eq u,
        hdot_ne u _ (by rw [h1]; exact (triVert_injective _ _ _).ne (by decide)),
        hdot_ne u _ (by rw [h1]; exact (triVert_injective _ _ _).ne (by decide))]
      linarith
    · rw [← h2, hdot_eq u,
        hdot_ne u _ (by rw [h2]; exact (triVert_injective _ _ _).ne (by decide)),
        hdot_ne u _ (by rw [h2]; exact (triVert_injective _ _ _).ne (by decide))]
      linarith
  have := congrArg (tetrahedronVertices u ⬝ᵥ ·) hqeq
  linarith

private noncomputable def tetFrame0Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (3 : ℝ)⁻¹ * ![![2, -1, -2], ![1, -2, 2], ![-2, -2, -1]] i j

private lemma tetFrame0Mat_mem_SO3 :
    tetFrame0Mat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tetFrame0Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tetFrame0Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · change Matrix.det tetFrame0Mat = 1
    have hsmul : tetFrame0Mat =
        (3 : ℝ)⁻¹ • (Matrix.of ![![2, -1, -2], ![1, -2, 2], ![-2, -2, -1]] :
          Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [tetFrame0Mat]
    rw [hsmul, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three]
    norm_num

private noncomputable def tetDiagSign : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.diagonal ![1, 1, 1]
  | 1 => Matrix.diagonal ![1, -1, -1]
  | 2 => Matrix.diagonal ![-1, 1, -1]
  | 3 => Matrix.diagonal ![-1, -1, 1]

private lemma tetDiagSign_mem_SO3 (v : Fin 4) :
    tetDiagSign v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  fin_cases v <;> refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals
    first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [tetDiagSign, Matrix.mul_apply, Fin.sum_univ_three])
    | (change Matrix.det (tetDiagSign _) = 1
       simp only [tetDiagSign, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num)

private noncomputable def tetFrame (v : Fin 4) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨tetFrame0Mat, tetFrame0Mat_mem_SO3⟩ * ⟨tetDiagSign v, tetDiagSign_mem_SO3 v⟩

private noncomputable def tetBaseRay (v : Fin 4) (m : Fin 3) : Fin 3 → ℝ :=
  let w := tetrahedronVertices (tetRevCycle v m).snd - tetrahedronVertices v
  (√(w ⬝ᵥ w))⁻¹ • w

private lemma tetBaseRay_pos_z (v : Fin 4) (m : Fin 3) :
    0 < ((tetFrame v).1 *ᵥ tetBaseRay v m) 2 := by
  have h8 : 0 < (√8 : ℝ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hnorm_eq : ∀ (u : Fin 4) (k : Fin 3),
      ((tetrahedronVertices (tetRevCycle u k).snd - tetrahedronVertices u) ⬝ᵥ
        (tetrahedronVertices (tetRevCycle u k).snd - tetrahedronVertices u)) = 8 := by
    intro u k
    fin_cases u <;> fin_cases k <;>
      simp [tetRevCycle, tetrahedronVertices, dotProduct, Fin.sum_univ_three] <;> norm_num
  fin_cases v <;> fin_cases m
  all_goals
    rw [tetBaseRay, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hnorm_eq]
    refine mul_pos h8 ?_
    simp only [tetFrame, tetFrame0Mat, tetDiagSign, tetRevCycle, tetrahedronVertices,
      Submonoid.coe_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num

private lemma tetBaseRay_isSimple (v : Fin 4) :
    (EuclideanGeometry.gnomonicPolygonZ (fun m ↦ (tetFrame v).1 *ᵥ tetBaseRay v m)).IsSimple ℝ := by
  refine isSimple_triangle_of_det_ne_zero _ ?_
  have hnorm_eq : ∀ (u : Fin 4) (k : Fin 3),
      ((tetrahedronVertices (tetRevCycle u k).snd - tetrahedronVertices u) ⬝ᵥ
        (tetrahedronVertices (tetRevCycle u k).snd - tetrahedronVertices u)) = 8 := by
    intro u k
    fin_cases u <;> fin_cases k <;>
      simp [tetRevCycle, tetrahedronVertices, dotProduct, Fin.sum_univ_three] <;> norm_num
  have h8_ne : (√8 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hgnom : ∀ (u : Fin 4) (k : Fin 3),
      EuclideanGeometry.gnomonicPolygonZ (fun m ↦ (tetFrame u).1 *ᵥ tetBaseRay u m) k =
        EuclideanGeometry.gnomonicProjZ ((tetFrame u).1 *ᵥ
          (tetrahedronVertices (tetRevCycle u k).snd - tetrahedronVertices u)) := by
    intro u k
    rw [EuclideanGeometry.gnomonicPolygonZ_apply, tetBaseRay]
    rw [hnorm_eq u k, Matrix.mulVec_smul]
    exact EuclideanGeometry.gnomonicProjZ_smul h8_ne _
  rw [hgnom v 0, hgnom v 1, hgnom v 2]
  fin_cases v <;>
    simp only [Complex.sub_re, Complex.sub_im, EuclideanGeometry.gnomonicProjZ_re,
      EuclideanGeometry.gnomonicProjZ_im, tetFrame, tetFrame0Mat, tetDiagSign, tetRevCycle,
      tetrahedronVertices, Submonoid.coe_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    norm_num

theorem isHemisphereLinkEmbedding_tetrahedron :
    IsHemisphereLinkEmbedding tetrahedronSurfaceEmbedding
      isTriangulation_tetrahedronSurfaceEmbedding
      isConsistentOrientation_tetrahedronSurfaceEmbedding
      tetrahedronVertices tetrahedronNormals := by
  refine isHemisphereLinkEmbedding_iff.mpr ⟨isOpenTriangleDisjointEmbedding_tetrahedron, fun v ↦ ?_⟩
  have hstep : ∀ (u : Fin 4) (m : Fin 3), ∃ (f : Fin 4) (i : Fin 3),
      tetSideFn f i = tetRevCycle u m ∧
        (tetSideFn f ((finRotate 3).symm i)).symm = tetRevCycle u (finRotate 3 m) := by
    intro u m
    fin_cases u <;> fin_cases m
    · exact ⟨2, 0, rfl, rfl⟩
    · exact ⟨1, 0, rfl, rfl⟩
    · exact ⟨3, 0, rfl, rfl⟩
    · exact ⟨0, 0, rfl, rfl⟩
    · exact ⟨2, 1, rfl, rfl⟩
    · exact ⟨3, 2, rfl, rfl⟩
    · exact ⟨0, 1, rfl, rfl⟩
    · exact ⟨3, 1, rfl, rfl⟩
    · exact ⟨1, 2, rfl, rfl⟩
    · exact ⟨0, 2, rfl, rfl⟩
    · exact ⟨1, 1, rfl, rfl⟩
    · exact ⟨2, 2, rfl, rfl⟩
  obtain ⟨hlen, s, hshift⟩ := linkLen_and_revDart_shift
    isConsistentOrientation_tetrahedronSurfaceEmbedding tetRevCycle
    (by decide) (by decide) (by decide)
    (fun u m ↦ by
      obtain ⟨f, i, h1, h2⟩ := hstep u m
      exact ⟨tetrahedronFaceEquiv.symm f, i, h1, h2⟩) v
  refine ⟨tetFrame v, hemisphere_cond_of_shift (s := s.1) hlen (fun m ↦ ?_) (tetBaseRay_pos_z v)
    (tetBaseRay_isSimple v)⟩
  rw [vertexFan_def]
  have hd : vertexLinkRevDart tetrahedronSurfaceEmbedding
      isConsistentOrientation_tetrahedronSurfaceEmbedding v (Fin.cast hlen.symm m) =
      tetRevCycle v ((finRotate 3)^[m.1] s) := hshift m
  have hcomm : (finRotate 3)^[m.1] s = (finRotate 3)^[s.1] m := by
    fin_cases s <;> fin_cases m <;> decide
  dsimp only
  rw [hd, hcomm]; rfl

theorem livineBonzomDartWeight_tetrahedron
    (e : tetrahedronSurfaceEmbedding.dualGraph.Dart) :
    livineBonzomDartWeight tetrahedronSurfaceEmbedding
      isTriangulation_tetrahedronSurfaceEmbedding
      isConsistentOrientation_tetrahedronSurfaceEmbedding
      isSimpleDual_tetrahedronSurfaceEmbedding
      tetrahedronVertices tetrahedronNormals e =
      (1 + Complex.I * (√2 : ℝ)) / 3 := by
  have htri := isTriangulation_tetrahedronSurfaceEmbedding
  have hstr := (tetrahedronSurfaceEmbedding.isTriangulation_iff.mp htri).1
  have ho := isConsistentOrientation_tetrahedronSurfaceEmbedding
  have hsd := isSimpleDual_tetrahedronSurfaceEmbedding
  have hori := isOrientedImmersion_tetrahedron
  set d := tetrahedronSurfaceEmbedding.dualDartEquiv hstr ho hsd e
  have hd_side : ∀ a b : Fin 4, a ≠ b →
      (tetrahedronVertices a - tetrahedronVertices b) ⬝ᵥ
        (tetrahedronVertices a - tetrahedronVertices b) = 8 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [tetrahedronVertices, dotProduct, Fin.sum_univ_three] at hab ⊢ <;> norm_num
  have hd_opp : ∀ d' : (⊤ : SimpleGraph (Fin 4)).Dart,
      ((tetrahedronVertices d'.fst - tetrahedronVertices (oppositeVertex
          tetrahedronSurfaceEmbedding htri ho d')) ⬝ᵥ
        (tetrahedronVertices d'.snd - tetrahedronVertices (oppositeVertex
          tetrahedronSurfaceEmbedding htri ho d'))) = 4 := by
    intro d'
    have h1 := oppositeVertex_ne_fst tetrahedronSurfaceEmbedding htri ho d'
    have h2 := oppositeVertex_ne_snd tetrahedronSurfaceEmbedding htri ho d'
    have h3 := d'.adj.ne
    generalize oppositeVertex tetrahedronSurfaceEmbedding htri ho d' = v₃ at h1 h2
    rcases d' with ⟨⟨u, w⟩, hne⟩
    fin_cases u <;> fin_cases w <;> fin_cases v₃ <;>
      simp [tetrahedronVertices, dotProduct, Fin.sum_univ_three] at h1 h2 h3 ⊢ <;> norm_num
  have hphi_tan : ∀ e' : tetrahedronSurfaceEmbedding.dualGraph.Dart,
      Real.tan (oppositeFaceAngle tetrahedronSurfaceEmbedding htri ho hsd
        tetrahedronVertices e' / 2) = (√3 : ℝ)⁻¹ := by
    intro e'
    rw [oppositeFaceAngle_def]
    set d' := tetrahedronSurfaceEmbedding.dualDartEquiv hstr ho hsd e'
    set v₃ := oppositeVertex tetrahedronSurfaceEmbedding htri ho d'
    set w₁ := tetrahedronVertices d'.fst - tetrahedronVertices v₃
    set w₂ := tetrahedronVertices d'.snd - tetrahedronVertices v₃
    have hw₁ : w₁ ⬝ᵥ w₁ = 8 :=
      hd_side d'.fst v₃ (oppositeVertex_ne_fst tetrahedronSurfaceEmbedding htri ho d').symm
    have hw₂ : w₂ ⬝ᵥ w₂ = 8 :=
      hd_side d'.snd v₃ (oppositeVertex_ne_snd tetrahedronSurfaceEmbedding htri ho d').symm
    have hw₁₂ : w₁ ⬝ᵥ w₂ = 4 := hd_opp d'
    have hcos_eq : ((√(w₁ ⬝ᵥ w₁))⁻¹ • w₁) ⬝ᵥ ((√(w₂ ⬝ᵥ w₂))⁻¹ • w₂) = 1 / 2 := by
      rw [smul_dotProduct, dotProduct_smul, hw₁, hw₂, hw₁₂, smul_eq_mul, smul_eq_mul]
      have h8 : (√8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      have h8ne : (√8 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h8ne]
      linarith
    dsimp only
    rw [hcos_eq]
    refine tan_half_arccos_eq (by norm_num) (by norm_num) (by positivity) ?_
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [inv_pow, h3]; norm_num
  have ha : dualDartAxisVec tetrahedronSurfaceEmbedding hstr ho hsd tetrahedronVertices e ⬝ᵥ
      dualDartAxisVec tetrahedronSurfaceEmbedding hstr ho hsd tetrahedronVertices e = 1 :=
    hori.dualDartAxisVec_dot_self hsd e
  have h1 : tetrahedronNormals e.fst ⬝ᵥ tetrahedronNormals e.fst = 1 := hori.dot_self_normal e.fst
  have h2 : tetrahedronNormals e.snd ⬝ᵥ tetrahedronNormals e.snd = 1 := hori.dot_self_normal e.snd
  have ha1 : dualDartAxisVec tetrahedronSurfaceEmbedding hstr ho hsd tetrahedronVertices e ⬝ᵥ
      tetrahedronNormals e.fst = 0 := hori.dualDartAxisVec_dot_normal_fst hsd e
  have ha2 : dualDartAxisVec tetrahedronSurfaceEmbedding hstr ho hsd tetrahedronVertices e ⬝ᵥ
      tetrahedronNormals e.snd = 0 := hori.dualDartAxisVec_dot_normal_snd hsd e
  let u₁ : Fin 4 := tetrahedronFaceEquiv e.fst
  let u₂ : Fin 4 := tetrahedronFaceEquiv e.snd
  have hne_f : u₁ ≠ u₂ := fun h ↦ e.adj.ne (tetrahedronFaceEquiv.injective h)
  have hndot : tetrahedronNormals e.fst ⬝ᵥ tetrahedronNormals e.snd = -1 / 3 := by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdot_ne_4 : ∀ a b : Fin 4, a ≠ b →
        tetrahedronVertices a ⬝ᵥ tetrahedronVertices b = -1 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [tetrahedronVertices, dotProduct, Fin.sum_univ_three] at hab ⊢
    have hdot_diff : tetrahedronVertices u₁ ⬝ᵥ tetrahedronVertices u₂ = -1 :=
      hdot_ne_4 u₁ u₂ hne_f
    rw [tetrahedronNormals_apply e.fst, tetrahedronNormals_apply e.snd, smul_dotProduct,
      dotProduct_smul, neg_dotProduct, dotProduct_neg, neg_neg, show tetrahedronFaceEquiv e.fst =
        u₁ from rfl, show tetrahedronFaceEquiv e.snd = u₂ from rfl, hdot_diff,
      smul_eq_mul, smul_eq_mul]
    have h3ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3ne]
    nlinarith [h3]
  have hf_fst : e.fst = tetrahedronSurfaceEmbedding.faceOfDart ho d :=
    (tetrahedronSurfaceEmbedding.faceOfDart_dualDartEquiv hstr ho hsd e).symm
  have hf_snd : e.snd = tetrahedronSurfaceEmbedding.faceOfDart ho d.symm :=
    (tetrahedronSurfaceEmbedding.faceOfDart_dualDartEquiv_symm hstr ho hsd e).symm
  have hcross_dot : (dualDartAxisVec tetrahedronSurfaceEmbedding hstr ho hsd
      tetrahedronVertices e ⨯₃ tetrahedronNormals e.fst) ⬝ᵥ tetrahedronNormals e.snd =
      2 * √2 / 3 := by
    have hc_of_tet : ∀ f₁ f₂ : Fin 4, ∀ d₀ : (⊤ : SimpleGraph (Fin 4)).Dart,
        tetrahedronSurfaceEmbedding.faceOfDart ho d₀ = tetrahedronFaceEquiv.symm f₁ →
        tetrahedronSurfaceEmbedding.faceOfDart ho d₀.symm = tetrahedronFaceEquiv.symm f₂ →
        ((tetrahedronVertices d₀.fst - tetrahedronVertices d₀.snd) ⨯₃
          (-tetrahedronVertices f₁)) ⬝ᵥ (-tetrahedronVertices f₂) = 8 := by
      intro f₁ f₂ d₀ hd1 hd2
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, tetSideFn f₁ i = d₀ := by
        let c := tetrahedronSurfaceEmbedding.cornerOfDart ho d₀
        have hc_fst : c.1 = tetrahedronFaceEquiv.symm f₁ := hd1
        let i' : Fin 3 := Fin.cast (tet_sides_eq f₁)
          (Fin.cast (congrArg tetrahedronSurfaceEmbedding.sides hc_fst) c.2)
        refine ⟨i', ?_⟩
        rw [← tet_side_eq f₁ i']
        let c' : tetrahedronSurfaceEmbedding.toSurfaceModel.Corner :=
          ⟨tetrahedronFaceEquiv.symm f₁, Fin.cast (tet_sides_eq f₁).symm i'⟩
        have hc : c' = c := by
          refine Sigma.ext hc_fst.symm ?_
          exact (Fin.heq_ext_iff (congrArg tetrahedronSurfaceEmbedding.sides hc_fst.symm)).mpr rfl
        have hout : tetrahedronSurfaceEmbedding.toSurfaceModel.side c'.1 c'.2 =
            tetrahedronSurfaceEmbedding.toSurfaceModel.outgoing c' :=
          (TauCeti.PolygonalComplex.outgoing_def
            tetrahedronSurfaceEmbedding.toSurfaceModel.toPolygonalComplex c').symm
        exact hout.trans ((congrArg tetrahedronSurfaceEmbedding.toSurfaceModel.outgoing hc).trans
          (tetrahedronSurfaceEmbedding.outgoing_cornerOfDart ho d₀))
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, tetSideFn f₂ j = d₀.symm := by
        let c := tetrahedronSurfaceEmbedding.cornerOfDart ho d₀.symm
        have hc_fst : c.1 = tetrahedronFaceEquiv.symm f₂ := hd2
        let j' : Fin 3 := Fin.cast (tet_sides_eq f₂)
          (Fin.cast (congrArg tetrahedronSurfaceEmbedding.sides hc_fst) c.2)
        refine ⟨j', ?_⟩
        rw [← tet_side_eq f₂ j']
        let c' : tetrahedronSurfaceEmbedding.toSurfaceModel.Corner :=
          ⟨tetrahedronFaceEquiv.symm f₂, Fin.cast (tet_sides_eq f₂).symm j'⟩
        have hc : c' = c := by
          refine Sigma.ext hc_fst.symm ?_
          exact (Fin.heq_ext_iff (congrArg tetrahedronSurfaceEmbedding.sides hc_fst.symm)).mpr rfl
        have hout : tetrahedronSurfaceEmbedding.toSurfaceModel.side c'.1 c'.2 =
            tetrahedronSurfaceEmbedding.toSurfaceModel.outgoing c' :=
          (TauCeti.PolygonalComplex.outgoing_def
            tetrahedronSurfaceEmbedding.toSurfaceModel.toPolygonalComplex c').symm
        exact hout.trans ((congrArg tetrahedronSurfaceEmbedding.toSurfaceModel.outgoing hc).trans
          (tetrahedronSurfaceEmbedding.outgoing_cornerOfDart ho d₀.symm))
      rw [← hi] at hj ⊢
      have hs : (tetSideFn f₁ i).symm = tetSideFn f₂ j := hj.symm
      fin_cases f₁ <;> fin_cases i <;> fin_cases f₂ <;> fin_cases j <;>
        first
        | (exfalso; revert hs; decide)
        | (simp only [tetSideFn, tetrahedronVertices, cross_apply, dotProduct,
            Fin.sum_univ_three]; norm_num)
    have hnum : ((tetrahedronVertices d.fst - tetrahedronVertices d.snd) ⨯₃
        (-tetrahedronVertices u₁)) ⬝ᵥ (-tetrahedronVertices u₂) = 8 :=
      hc_of_tet u₁ u₂ d
        (hf_fst.symm.trans (tetrahedronFaceEquiv.symm_apply_apply e.fst).symm)
        (hf_snd.symm.trans (tetrahedronFaceEquiv.symm_apply_apply e.snd).symm)
    have haxis_w : (tetrahedronVertices d.fst - tetrahedronVertices d.snd) ⬝ᵥ
        (tetrahedronVertices d.fst - tetrahedronVertices d.snd) = 8 :=
      hd_side d.fst d.snd d.adj.ne
    rw [dualDartAxisVec_def]
    dsimp only
    rw [show tetrahedronSurfaceEmbedding.dualDartEquiv hstr ho hsd e = d from rfl, haxis_w]
    rw [tetrahedronNormals_apply e.fst, tetrahedronNormals_apply e.snd,
      show tetrahedronFaceEquiv e.fst = u₁ from rfl,
      show tetrahedronFaceEquiv e.snd = u₂ from rfl,
      LinearMap.map_smul₂, map_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hnum]
    have h8eq : √8 = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h8eq,
      show (2 * √2 : ℝ)⁻¹ * ((√3 : ℝ)⁻¹ * ((√3 : ℝ)⁻¹ * 8)) =
        ((2 * √2 : ℝ)⁻¹ * 8) * ((√3 : ℝ)⁻¹ * (√3 : ℝ)⁻¹) by ring,
      show (√3 : ℝ)⁻¹ * (√3 : ℝ)⁻¹ = 3⁻¹ by rw [← mul_inv, ← sq, h3sq],
      show (2 * √2 : ℝ)⁻¹ = √2 / 4 by field_simp [h2ne]; linarith [h2sq]]
    ring
  have hexp_eq : Complex.exp (Complex.I * (dihedralAngle tetrahedronSurfaceEmbedding hstr ho hsd
      tetrahedronVertices tetrahedronNormals e : ℂ) / 2) =
      ((√3 : ℝ)⁻¹ : ℂ) + Complex.I * ((√6 / 3 : ℝ) : ℂ) := by
    rw [dihedralAngle_def]
    simpa [Complex.ofReal_inv] using exp_half_orientedDihedralAngle_eq ha h1 h2 ha1 ha2
      (a := (√3 : ℝ)⁻¹) (b := √6 / 3)
      (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
      (by
        have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        rw [hndot, inv_pow, div_pow, h3, h6]; norm_num)
      (by
        have h23 : √2 * √3 = √6 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [hcross_dot]
        have h3ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [h3ne]
        linarith [h23, h3])
  have hlbw : livineBonzomDartWeight tetrahedronSurfaceEmbedding htri ho hsd
      tetrahedronVertices tetrahedronNormals e =
      Complex.exp (Complex.I * (dihedralAngle tetrahedronSurfaceEmbedding hstr ho hsd
        tetrahedronVertices tetrahedronNormals e : ℂ) / 2) *
        ((√(Real.tan (oppositeFaceAngle tetrahedronSurfaceEmbedding htri ho hsd
          tetrahedronVertices e / 2) * Real.tan (oppositeFaceAngle tetrahedronSurfaceEmbedding htri
          ho hsd tetrahedronVertices e.symm / 2)) : ℝ) : ℂ) := by
    rw [livineBonzomDartWeight_def]
  rw [hlbw, hexp_eq, hphi_tan e, hphi_tan e.symm]
  have hsqrt_tan : √((√3 : ℝ)⁻¹ * (√3 : ℝ)⁻¹) = (√3 : ℝ)⁻¹ :=
    Real.sqrt_mul_self (by positivity)
  rw [hsqrt_tan]
  have h3c : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have h6eq : ((√6 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) := by
    norm_cast; rw [← Real.sqrt_mul (by norm_num)]; norm_num
  push_cast
  rw [h6eq]
  field_simp [h3c]
  rw [h3sq]; ring

private def tetEvenSub : Bool × Bool × Bool → Finset (Sym2 (Fin 4))
  | ⟨b₁, b₂, b₃⟩ =>
    (if xor b₁ b₃ then {s((0 : Fin 4), 1)} else ∅) ∪
      ((if xor b₁ b₂ then {s((0 : Fin 4), 2)} else ∅) ∪
       ((if xor b₂ b₃ then {s((0 : Fin 4), 3)} else ∅) ∪
        ((if b₁ then {s((1 : Fin 4), 2)} else ∅) ∪
         ((if b₂ then {s((2 : Fin 4), 3)} else ∅) ∪
          (if b₃ then {s((1 : Fin 4), 3)} else ∅)))))

private lemma tetEvenSub_prod (b₁ b₂ b₃ : Bool) (y : ℂ) :
    (∏ _e ∈ tetEvenSub (b₁, b₂, b₃), y) =
      (if xor b₁ b₃ then y else 1) * (if xor b₁ b₂ then y else 1) *
      (if xor b₂ b₃ then y else 1) * (if b₁ then y else 1) *
      (if b₂ then y else 1) * (if b₃ then y else 1) := by
  rw [Finset.prod_const]
  cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [tetEvenSub, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false, Finset.empty_union, Finset.union_empty,
      Finset.singleton_union] <;>
    first
    | (rw [Finset.card_empty]; norm_num)
    | (rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
        Finset.card_insert_of_notMem (by decide), Finset.card_singleton]; norm_num; ring)
    | (rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
        Finset.card_singleton]; norm_num; ring)

private lemma tetEvenSub_sum_eq (y : ℂ) :
    (∑ b : Bool × Bool × Bool, ∏ _e ∈ tetEvenSub b, y) =
      (y ^ 2 - (2 : ℂ) / 3 * y + 1 / 3) * (3 * y ^ 2 + 6 * y + 3) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, tetEvenSub_prod, Bool.true_xor,
    Bool.false_xor, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  ring

theorem tet_hadj_iff (u v : Fin 4) :
    tetrahedronSurfaceEmbedding.dualGraph.Adj (tetrahedronFaceEquiv.symm u)
      (tetrahedronFaceEquiv.symm v) ↔ u ≠ v := by
  constructor
  · intro huv heq; subst heq; exact huv.ne rfl
  · intro huv
    rw [tetrahedronSurfaceEmbedding.dualGraph_adj_iff_exists_dart
      isConsistentOrientation_tetrahedronSurfaceEmbedding]
    refine ⟨fun heq ↦ huv (tetrahedronFaceEquiv.symm.injective heq), ?_⟩
    have hpair : ∃ (i : Fin 3) (j : Fin 3), (tetSideFn u i).symm = tetSideFn v j := by
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · exact ⟨1, 1, rfl⟩
      · exact ⟨2, 1, rfl⟩
      · exact ⟨0, 1, rfl⟩
      · exact ⟨1, 1, rfl⟩
      · exact (huv rfl).elim
      · exact ⟨0, 2, rfl⟩
      · exact ⟨2, 0, rfl⟩
      · exact ⟨1, 2, rfl⟩
      · exact ⟨2, 0, rfl⟩
      · exact (huv rfl).elim
      · exact ⟨0, 2, rfl⟩
      · exact ⟨1, 0, rfl⟩
      · exact ⟨0, 2, rfl⟩
      · exact ⟨2, 0, rfl⟩
      · exact (huv rfl).elim
    rcases hpair with ⟨i, j, hij⟩
    refine ⟨tetSideFn u i, ?_, ?_⟩
    · rw [← tet_side_eq u i, tetrahedronSurfaceEmbedding.faceOfDart_side]
    · rw [hij, ← tet_side_eq v j, tetrahedronSurfaceEmbedding.faceOfDart_side]


instance instDecidableRelTetrahedronDualAdj :
    DecidableRel tetrahedronSurfaceEmbedding.dualGraph.Adj :=
  fun u v ↦ decidable_of_iff (tetrahedronFaceEquiv u ≠ tetrahedronFaceEquiv v)
    (by simpa using (tet_hadj_iff (tetrahedronFaceEquiv u) (tetrahedronFaceEquiv v)).symm)

private lemma mem_tetEvenSub_iff (b₁ b₂ b₃ : Bool) (s : Sym2 (Fin 4)) :
    s ∈ tetEvenSub (b₁, b₂, b₃) ↔
      (s = s(0, 1) ∧ xor b₁ b₃ = true) ∨ (s = s(0, 2) ∧ xor b₁ b₂ = true) ∨
      (s = s(0, 3) ∧ xor b₂ b₃ = true) ∨ (s = s(1, 2) ∧ b₁ = true) ∨
      (s = s(2, 3) ∧ b₂ = true) ∨ (s = s(1, 3) ∧ b₃ = true) := by
  simp only [tetEvenSub, Finset.mem_union]
  constructor
  · rintro (h | h | h | h | h | h) <;> split_ifs at h with hx <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at h
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr (Or.inl ⟨h, hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hx⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hx⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hx⟩))))
  · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · left; simp [hx]
    · right; left; simp [hx]
    · right; right; left; simp [hx]
    · right; right; right; left; simp [hx]
    · right; right; right; right; left; simp [hx]
    · right; right; right; right; right; simp [hx]

private lemma tetEvenSub_mem_evenSubgraphs (b : Bool × Bool × Bool) :
    tetEvenSub b ∈ (⊤ : SimpleGraph (Fin 4)).evenSubgraphs := by
  rcases b with ⟨b₁, b₂, b₃⟩
  rw [mem_evenSubgraphs_iff]
  refine ⟨fun s hs ↦ ?_, fun v ↦ ?_⟩
  · rcases (mem_tetEvenSub_iff b₁ b₂ b₃ s).mp hs with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · cases b₁ <;> cases b₂ <;> cases b₃ <;> fin_cases v <;> decide

private lemma tet_evenSubgraphs_sum_bij (y₀ : ℂ) :
    (∑ ω ∈ (⊤ : SimpleGraph (Fin 4)).evenSubgraphs, ∏ _e ∈ ω, y₀) =
      ∑ b : Bool × Bool × Bool, ∏ _e ∈ tetEvenSub b, y₀ := by
  refine (Finset.sum_bij (fun b _ ↦ tetEvenSub b) (fun b _ ↦ tetEvenSub_mem_evenSubgraphs b)
    ?_ ?_ (fun _ _ ↦ rfl)).symm
  · rintro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ hab
    have h12 := congrArg (s((1 : Fin 4), 2) ∈ ·) hab
    have h23 := congrArg (s((2 : Fin 4), 3) ∈ ·) hab
    have h13 := congrArg (s((1 : Fin 4), 3) ∈ ·) hab
    rw [mem_tetEvenSub_iff, mem_tetEvenSub_iff] at h12 h23 h13
    have h12' : a₁ = b₁ := by
      have : a₁ = true ↔ b₁ = true := by simpa using h12
      cases a₁ <;> cases b₁ <;> simp_all
    have h23' : a₂ = b₂ := by
      have : a₂ = true ↔ b₂ = true := by simpa using h23
      cases a₂ <;> cases b₂ <;> simp_all
    have h13' : a₃ = b₃ := by
      have : a₃ = true ↔ b₃ = true := by simpa using h13
      cases a₃ <;> cases b₃ <;> simp_all
    subst h12'; subst h23'; subst h13'; rfl
  · intro ω hω
    rw [mem_evenSubgraphs_iff] at hω
    refine ⟨(decide (s((1 : Fin 4), 2) ∈ ω), decide (s((2 : Fin 4), 3) ∈ ω),
      decide (s((1 : Fin 4), 3) ∈ ω)), Finset.mem_univ _, ?_⟩
    have hedge_mem : ∀ s ∈ ω, s = s((0 : Fin 4), 1) ∨ s = s(0, 2) ∨ s = s(0, 3) ∨
        s = s(1, 2) ∨ s = s(2, 3) ∨ s = s(1, 3) := by
      intro s hs
      have he := SimpleGraph.mem_edgeFinset.mp (hω.1 hs)
      induction s using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> simp at he ⊢
    have hsub1 : ω.filter ((1 : Fin 4) ∈ ·) ⊆ {s(0, 1), s(1, 2), s(1, 3)} := by
      intro s hs; rw [Finset.mem_filter] at hs
      rcases hedge_mem s hs.1 with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd hs.2 (by decide)
      · exact absurd hs.2 (by decide)
      · simp
      · exact absurd hs.2 (by decide)
      · simp
    have hsub2 : ω.filter ((2 : Fin 4) ∈ ·) ⊆ {s(0, 2), s(1, 2), s(2, 3)} := by
      intro s hs; rw [Finset.mem_filter] at hs
      rcases hedge_mem s hs.1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hs.2 (by decide)
      · simp
      · exact absurd hs.2 (by decide)
      · simp
      · simp
      · exact absurd hs.2 (by decide)
    have hsub3 : ω.filter ((3 : Fin 4) ∈ ·) ⊆ {s(0, 3), s(2, 3), s(1, 3)} := by
      intro s hs; rw [Finset.mem_filter] at hs
      rcases hedge_mem s hs.1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hs.2 (by decide)
      · exact absurd hs.2 (by decide)
      · simp
      · exact absurd hs.2 (by decide)
      · simp
      · simp
    have he1 := (even_card_filter_three_iff (by decide : s((0 : Fin 4), 1) ≠ s(1, 2))
      (by decide : s((1 : Fin 4), 2) ≠ s(1, 3))
      (by decide : s((0 : Fin 4), 1) ≠ s(1, 3)) hsub1).mp (hω.2 1)
    have he2 := (even_card_filter_three_iff (by decide : s((0 : Fin 4), 2) ≠ s(1, 2))
      (by decide : s((1 : Fin 4), 2) ≠ s(2, 3))
      (by decide : s((0 : Fin 4), 2) ≠ s(2, 3)) hsub2).mp (hω.2 2)
    have he3 := (even_card_filter_three_iff (by decide : s((0 : Fin 4), 3) ≠ s(2, 3))
      (by decide : s((2 : Fin 4), 3) ≠ s(1, 3))
      (by decide : s((0 : Fin 4), 3) ≠ s(1, 3)) hsub3).mp (hω.2 3)
    simp only [Finset.mem_filter, Sym2.mem_iff, true_or, or_true, and_true] at he1 he2 he3
    ext s
    rw [mem_tetEvenSub_iff]
    constructor
    · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
      · rw [← he1] at hx; exact of_decide_eq_true hx
      · rw [← he2] at hx; exact of_decide_eq_true hx
      · rw [← he3] at hx; exact of_decide_eq_true hx
      · exact of_decide_eq_true hx
      · exact of_decide_eq_true hx
      · exact of_decide_eq_true hx
    · intro hs
      rcases hedge_mem s hs with rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact ⟨rfl, he1.symm ▸ decide_eq_true hs⟩
      · right; left; exact ⟨rfl, he2.symm ▸ decide_eq_true hs⟩
      · right; right; left; exact ⟨rfl, he3.symm ▸ decide_eq_true hs⟩
      · right; right; right; left; exact ⟨rfl, decide_eq_true hs⟩
      · right; right; right; right; left; exact ⟨rfl, decide_eq_true hs⟩
      · right; right; right; right; right; exact ⟨rfl, decide_eq_true hs⟩

theorem evenSubgraphPartition_tetrahedron :
    tetrahedronSurfaceEmbedding.dualGraph.evenSubgraphPartition
      (livineBonzomWeight tetrahedronSurfaceEmbedding
        isTriangulation_tetrahedronSurfaceEmbedding
        isConsistentOrientation_tetrahedronSurfaceEmbedding
        isSimpleDual_tetrahedronSurfaceEmbedding
        tetrahedronVertices tetrahedronNormals) = 0 := by
  let y₀ : ℂ := (1 + Complex.I * (√2 : ℝ)) / 3
  have hw_const : ∀ s ∈ tetrahedronSurfaceEmbedding.dualGraph.edgeFinset,
      livineBonzomWeight tetrahedronSurfaceEmbedding
        isTriangulation_tetrahedronSurfaceEmbedding
        isConsistentOrientation_tetrahedronSurfaceEmbedding
        isSimpleDual_tetrahedronSurfaceEmbedding
        tetrahedronVertices tetrahedronNormals s = y₀ := by
    intro s hs
    rw [SimpleGraph.mem_edgeFinset] at hs
    induction s using Sym2.ind with | _ u v =>
    have hadj : tetrahedronSurfaceEmbedding.dualGraph.Adj u v := hs
    let e : tetrahedronSurfaceEmbedding.dualGraph.Dart := ⟨(u, v), hadj⟩
    change livineBonzomWeight tetrahedronSurfaceEmbedding
      isTriangulation_tetrahedronSurfaceEmbedding
      isConsistentOrientation_tetrahedronSurfaceEmbedding
      isSimpleDual_tetrahedronSurfaceEmbedding
      tetrahedronVertices tetrahedronNormals e.edge = y₀
    rw [livineBonzomWeight_dart_edge, livineBonzomDartWeight_tetrahedron]
  rw [evenSubgraphPartition_congr _ hw_const]
  let iso : (⊤ : SimpleGraph (Fin 4)) ≃g tetrahedronSurfaceEmbedding.dualGraph :=
    { toEquiv := tetrahedronFaceEquiv.symm
      map_rel_iff' := fun {a b} ↦ tet_hadj_iff a b }
  rw [evenSubgraphPartition_iso iso, evenSubgraphPartition_def, tet_evenSubgraphs_sum_bij y₀]
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hy_root : y₀ ^ 2 - (2 : ℂ) / 3 * y₀ + 1 / 3 = 0 := by
    dsimp only [y₀]; ring_nf; rw [Complex.I_sq, h2]; ring
  rw [tetEvenSub_sum_eq y₀, hy_root, zero_mul]

end Papers.arxiv_2409_19639
