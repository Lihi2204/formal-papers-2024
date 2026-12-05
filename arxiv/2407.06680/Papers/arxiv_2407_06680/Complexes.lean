module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia S. Dergacheva and Anton A. Klyachko, "Forester's lattices and small non-Leighton
complexes", arXiv:2407.06680, https://arxiv.org/abs/2407.06680 (DOI: 10.1142/S1793525324500547).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PolygonalComplex.Cover
public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar

import Mathlib.Tactic.Group

/-!
# Combinatorial Two-Complexes for Forester's Lattices and Non-Leighton Pairs

This module constructs the four finite two-dimensional polygonal complexes $\bar{K}$, $K$, $L$,
and $\bar{L}$ on `TauCeti.PolygonalComplex`, establishes their cell counts and path-connectedness,
identifies $\pi_1(\bar{K})$ and $\pi_1(K)$ with the Baumslag--Solitar group $\mathrm{BS}(2, 4)$,
and computes the fundamental group $\pi_1(L)$ via spanning-tree contraction and Tietze
simplification to the three-generator two-relator presentation
$\langle c_\circ, y, t \mid [y, c_\circ^2] = 1,\; t^{-1} c_\circ^2 t = c_\circ^8 \rangle$.

## Main declarations

- `KBarGen`, `complexKBar`, `card_complexKBar_vertices`, `card_complexKBar_geomEdges`,
  `card_complexKBar_faces`, `isPathConnected_complexKBar`, `complexKBarFundamentalGroupEquiv`:
  one-vertex, two-edge, one-face presentation complex $\bar{K}$ of $\mathrm{BS}(2, 4)$.
- `KGen`, `KFace`, `complexK`, `card_complexK_vertices`, `card_complexK_geomEdges`,
  `card_complexK_faces`, `isPathConnected_complexK`, `complexKFundamentalGroupEquiv`:
  one-vertex, three-edge, two-face subdivided complex $K$ with $\pi_1(K) \cong \mathrm{BS}(2, 4)$.
- `LVertex`, `LEdge`, `LFace`, `complexL`, `card_complexL_vertices`, `card_complexL_geomEdges`,
  `card_complexL_faces`, `isPathConnected_complexL`: two-vertex, six-edge, four-face complex $L$.
- `LBarEdge`, `LBarFace`, `complexLBar`, `card_complexLBar_vertices`,
  `card_complexLBar_geomEdges`, `card_complexLBar_faces`, `isPathConnected_complexLBar`:
  two-vertex, five-edge, three-face merged complex $\bar{L}$.
- `Pi1LFull`, `Pi1L`, `complexLFundamentalGroupFullEquiv`, `pi1LFullEquivPi1L`,
  `complexLFundamentalGroupEquiv`: fundamental group of $L$ and its Tietze simplification.

## Source correspondence

- `arXiv:2407.06680`, Sections 2 and 3: constructions of $\bar{K}$, $K$, $L$, $\bar{L}$,
  identification $\pi_1(\bar{K}) \cong \pi_1(K) \cong \mathrm{BS}(2, 4)$, and the spanning-tree
  and Tietze computation of $\pi_1(L)$.
-/

public section

namespace Papers.arxiv_2407_06680

open TauCeti TauCeti.PolygonalComplex

/-! ### 1. Auxiliary Helpers -/

private theorem zpow_two_eq {G : Type*} [Group G] (g : G) : g ^ (2 : ℤ) = g * g := by
  rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq]

private def presDart {S : Type*} (e : S ⊕ S) : (presentationGraph S).E := e

private def presentationGraphGeomEdgeEquiv (S : Type*) :
    (presentationGraph S).GeomEdge ≃ S where
  toFun := SerreGraph.GeomEdge.lift (presentationGraph S)
    (fun d : (presentationGraph S).E ↦ Sum.elim id id d) fun d ↦ by cases d <;> rfl
  invFun s := (presentationGraph S).toGeomEdge (presDart (.inl s))
  left_inv x := by
    obtain ⟨e, rfl⟩ := (presentationGraph S).toGeomEdge_surjective x
    rw [SerreGraph.GeomEdge.lift_toGeomEdge]
    refine ((presentationGraph S).toGeomEdge_eq_toGeomEdge_iff).2 ?_
    cases e with
    | inl s => exact Or.inl rfl
    | inr s => exact Or.inr rfl
  right_inv s :=
    SerreGraph.GeomEdge.lift_toGeomEdge (presentationGraph S)
      (fun d : (presentationGraph S).E ↦ Sum.elim id id d) _ (presDart (.inl s))

private def boolPairedGeomEdgeEquiv {Γ : SerreGraph} {α : Type*} (e : Γ.E ≃ α × Bool)
    (hrev : ∀ d, e (Γ.rev d) = ((e d).1, !(e d).2)) : Γ.GeomEdge ≃ α where
  toFun := SerreGraph.GeomEdge.lift Γ (fun d ↦ (e d).1) fun d ↦ by rw [hrev]
  invFun a := Γ.toGeomEdge (e.symm (a, false))
  left_inv x := by
    obtain ⟨d, rfl⟩ := Γ.toGeomEdge_surjective x
    rw [SerreGraph.GeomEdge.lift_toGeomEdge]
    refine (Γ.toGeomEdge_eq_toGeomEdge_iff).2 ?_
    rcases hd : e d with ⟨a, b⟩
    have hdeq : d = e.symm (a, b) := by rw [← hd, Equiv.symm_apply_apply]
    cases b with
    | false => exact Or.inl hdeq
    | true =>
        refine Or.inr ?_
        apply e.injective
        rw [hrev, Equiv.apply_symm_apply, hd]
        rfl
  right_inv a := by rw [SerreGraph.GeomEdge.lift_toGeomEdge, Equiv.apply_symm_apply]

/-! ### 2. The One-Face Complex $\bar{K}$ -/

/-- The two geometric edge generators `c` and `d` of the presentation complex `complexKBar`. -/
inductive KBarGen : Type
  /-- The generator $c$. -/
  | c
  /-- The generator $d$. -/
  | d
  deriving DecidableEq

/-- Equivalence identifying `KBarGen` with `Fin 2`. -/
def kBarGenEquivFin2 : KBarGen ≃ Fin 2 where
  toFun | .c => 0 | .d => 1
  invFun | ⟨0, _⟩ => .c | ⟨1, _⟩ => .d
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The single attaching relator word $d^{-1} c^2 d c^{-4}$ of `complexKBar`. -/
@[expose] def kBarRelator : Unit → List (KBarGen ⊕ KBarGen)
  | () => [.inr .d, .inl .c, .inl .c, .inl .d, .inr .c, .inr .c, .inr .c, .inr .c]

/-- Unfolding equation for `kBarRelator`. -/
theorem kBarRelator_def :
    kBarRelator () = [.inr .d, .inl .c, .inl .c, .inl .d, .inr .c, .inr .c, .inr .c, .inr .c] :=
  rfl

/-- The defining relator word of `complexKBar` is nonempty. -/
theorem kBarRelator_ne_nil : ∀ i : Unit, kBarRelator i ≠ [] := fun () ↦ by simp [kBarRelator]

/-- The standard one-vertex, two-edge, one-face presentation complex $\bar{K}$ of
$\mathrm{BS}(2, 4) = \langle c, d \mid d^{-1} c^2 d = c^4 \rangle$. -/
@[expose] def complexKBar : PolygonalComplex.{0, 0, 0} :=
  presentationComplex KBarGen kBarRelator kBarRelator_ne_nil

/-- Unfolding equation for `complexKBar`. -/
theorem complexKBar_def :
    complexKBar = presentationComplex KBarGen kBarRelator kBarRelator_ne_nil := rfl

/-- Group instance on `complexKBar.FundamentalGroup ()` with explicit `Unit` basepoint. -/
instance instGroupComplexKBarFundamentalGroup : Group (complexKBar.FundamentalGroup ()) :=
  instGroupFundamentalGroup complexKBar ()

/-- `complexKBar` has `1` vertex. -/
theorem card_complexKBar_vertices : Nat.card complexKBar.graph.V = 1 :=
  (Nat.card_congr (Equiv.refl Unit)).trans Nat.card_unique

/-- `complexKBar` has `2` geometric edges. -/
theorem card_complexKBar_geomEdges : Nat.card complexKBar.graph.GeomEdge = 2 :=
  (Nat.card_congr ((presentationGraphGeomEdgeEquiv KBarGen).trans kBarGenEquivFin2)).trans
    (Nat.card_fin 2)

/-- `complexKBar` has `1` face. -/
theorem card_complexKBar_faces : Nat.card complexKBar.Face = 1 :=
  (Nat.card_congr (Equiv.refl Unit)).trans Nat.card_unique

/-- `complexKBar` is path-connected. -/
theorem isPathConnected_complexKBar : complexKBar.IsPathConnected :=
  ⟨⟨()⟩, fun () () ↦ ⟨.nil⟩⟩

private def kBarPresentedGroupEquivBS24 :
    PresentedGroup (Set.range fun i : Unit ↦ relatorWordToFreeGroup KBarGen (kBarRelator i)) ≃*
      BaumslagSolitar 2 4 := by
  let rels : Set (FreeGroup KBarGen) :=
    Set.range fun i : Unit ↦ relatorWordToFreeGroup KBarGen (kBarRelator i)
  let a := BaumslagSolitar.a 2 4
  let t := BaumslagSolitar.t 2 4
  have hbs : t * a ^ (2 : ℤ) * t⁻¹ = a ^ (4 : ℤ) := BaumslagSolitar.conj_t_a_zpow 2 4
  let fwd : PresentedGroup rels →* BaumslagSolitar 2 4 :=
    PresentedGroup.toGroup (f := fun g : KBarGen ↦ match g with | .c => a | .d => t⁻¹) fun r hr ↦ by
      rcases hr with ⟨⟨⟩, rfl⟩
      rw [lift_relatorWordToFreeGroup]
      simp only [kBarRelator, evalRelatorWord_def, List.map_cons, List.map_nil, evalSignedGen_inr,
        evalSignedGen_inl, inv_inv, List.prod_cons, List.prod_nil, mul_one]
      calc t * (a * (a * (t⁻¹ * (a⁻¹ * (a⁻¹ * (a⁻¹ * a⁻¹))))))
          = (t * a ^ (2 : ℤ) * t⁻¹) * a ^ (-4 : ℤ) := by rw [zpow_two_eq]; group
        _ = 1 := by rw [hbs]; group
  have hrelK : (PresentedGroup.of (rels := rels) KBarGen.d)⁻¹ *
      (PresentedGroup.of (rels := rels) KBarGen.c) ^ (2 : ℤ) *
      ((PresentedGroup.of (rels := rels) KBarGen.d)⁻¹)⁻¹ =
      (PresentedGroup.of (rels := rels) KBarGen.c) ^ (4 : ℤ) := by
    have hone : PresentedGroup.mk rels (relatorWordToFreeGroup KBarGen (kBarRelator ())) = 1 :=
      PresentedGroup.one_of_mem ⟨(), rfl⟩
    have hof (x : KBarGen) : PresentedGroup.mk rels (FreeGroup.of x) = PresentedGroup.of x := rfl
    simp only [kBarRelator, relatorWordToFreeGroup_def, evalRelatorWord_def, List.map_cons,
      List.map_nil, evalSignedGen_inr, evalSignedGen_inl, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_inv, hof] at hone
    apply eq_of_mul_inv_eq_one
    calc (PresentedGroup.of (rels := rels) KBarGen.d)⁻¹ *
            (PresentedGroup.of KBarGen.c) ^ (2 : ℤ) *
            ((PresentedGroup.of KBarGen.d)⁻¹)⁻¹ *
            ((PresentedGroup.of KBarGen.c) ^ (4 : ℤ))⁻¹
        = (PresentedGroup.of KBarGen.d)⁻¹ * (PresentedGroup.of KBarGen.c *
            (PresentedGroup.of KBarGen.c * (PresentedGroup.of KBarGen.d *
            ((PresentedGroup.of KBarGen.c)⁻¹ * ((PresentedGroup.of KBarGen.c)⁻¹ *
            ((PresentedGroup.of KBarGen.c)⁻¹ * (PresentedGroup.of KBarGen.c)⁻¹)))))) := by
            rw [zpow_two_eq]; group
      _ = 1 := hone
  let bwd : BaumslagSolitar 2 4 →* PresentedGroup rels :=
    BaumslagSolitar.lift (PresentedGroup.of KBarGen.c) (PresentedGroup.of KBarGen.d)⁻¹ hrelK
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · refine PresentedGroup.ext fun g ↦ ?_
    cases g <;> simp [fwd, bwd, a, t]
  · refine BaumslagSolitar.hom_ext ?_ ?_ <;> simp [fwd, bwd, a, t]

/-- Group isomorphism $\pi_1(\bar{K}, ()) \cong \mathrm{BS}(2, 4)$. -/
noncomputable def complexKBarFundamentalGroupEquiv :
    complexKBar.FundamentalGroup () ≃* BaumslagSolitar 2 4 :=
  (presentationFundamentalGroupMulEquiv KBarGen kBarRelator kBarRelator_ne_nil).trans
    kBarPresentedGroupEquivBS24

/-! ### 3. The Subdivided Two-Face Complex $K$ -/

/-- The three geometric edge generators `c`, `d`, and `z` of the subdivided complex `complexK`. -/
inductive KGen : Type
  /-- The generator $c$. -/
  | c
  /-- The generator $d$. -/
  | d
  /-- The generator $z$. -/
  | z
  deriving DecidableEq

/-- Equivalence identifying `KGen` with `Fin 3`. -/
def kGenEquivFin3 : KGen ≃ Fin 3 where
  toFun | .c => 0 | .d => 1 | .z => 2
  invFun | ⟨0, _⟩ => .c | ⟨1, _⟩ => .d | ⟨2, _⟩ => .z
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The two faces of `complexK`, corresponding to the relators $d^{-1} c z c^{-2}$ and
$z^{-1} c d c^{-2}$. -/
inductive KFace : Type
  /-- Face with boundary $d^{-1} c z c^{-2}$. -/
  | face0
  /-- Face with boundary $z^{-1} c d c^{-2}$. -/
  | face1
  deriving DecidableEq

/-- Equivalence identifying `KFace` with `Fin 2`. -/
def kFaceEquivFin2 : KFace ≃ Fin 2 where
  toFun | .face0 => 0 | .face1 => 1
  invFun | ⟨0, _⟩ => .face0 | ⟨1, _⟩ => .face1
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The two attaching relator words $d^{-1} c z c^{-2}$ and $z^{-1} c d c^{-2}$ of `complexK`. -/
@[expose] def kRelators : KFace → List (KGen ⊕ KGen)
  | .face0 => [.inr .d, .inl .c, .inl .z, .inr .c, .inr .c]
  | .face1 => [.inr .z, .inl .c, .inl .d, .inr .c, .inr .c]

@[simp] theorem kRelators_face0 :
    kRelators .face0 = [.inr .d, .inl .c, .inl .z, .inr .c, .inr .c] := rfl

@[simp] theorem kRelators_face1 :
    kRelators .face1 = [.inr .z, .inl .c, .inl .d, .inr .c, .inr .c] := rfl

/-- Every relator word of `complexK` is nonempty. -/
theorem kRelators_ne_nil : ∀ f : KFace, kRelators f ≠ [] := fun f ↦ by cases f <;> simp [kRelators]

/-- The one-vertex, three-edge, two-face presentation complex $K$ for
$\langle c, d, z \mid c^{-1} d c^2 = z = c d c^{-2} \rangle$. -/
@[expose] def complexK : PolygonalComplex.{0, 0, 0} :=
  presentationComplex KGen kRelators kRelators_ne_nil

/-- Unfolding equation for `complexK`. -/
theorem complexK_def : complexK = presentationComplex KGen kRelators kRelators_ne_nil := rfl

/-- Group instance on `complexK.FundamentalGroup ()` with explicit `Unit` basepoint. -/
instance instGroupComplexKFundamentalGroup : Group (complexK.FundamentalGroup ()) :=
  instGroupFundamentalGroup complexK ()

@[simp] theorem complexK_graph_src (d : complexK.graph.E) : complexK.graph.src d = () := rfl
@[simp] theorem complexK_graph_rev (d : KGen ⊕ KGen) : complexK.graph.rev d = d.swap := rfl
@[simp] theorem complexK_graph_tgt (d : complexK.graph.E) : complexK.graph.tgt d = () := rfl

@[simp] theorem complexK_sides (f : complexK.Face) : complexK.sides f = 5 := by cases f <;> rfl

@[simp] theorem complexK_side_face0 (i : Fin 5) :
    complexK.side KFace.face0 i =
      ([.inr .d, .inl .c, .inl .z, .inr .c, .inr .c] : List (KGen ⊕ KGen))[i.1] := rfl

@[simp] theorem complexK_side_face1 (i : Fin 5) :
    complexK.side KFace.face1 i =
      ([.inr .z, .inl .c, .inl .d, .inr .c, .inr .c] : List (KGen ⊕ KGen))[i.1] := rfl

/-- `complexK` has `1` vertex. -/
theorem card_complexK_vertices : Nat.card complexK.graph.V = 1 :=
  (Nat.card_congr (Equiv.refl Unit)).trans Nat.card_unique

/-- `complexK` has `3` geometric edges. -/
theorem card_complexK_geomEdges : Nat.card complexK.graph.GeomEdge = 3 :=
  (Nat.card_congr ((presentationGraphGeomEdgeEquiv KGen).trans kGenEquivFin3)).trans
    (Nat.card_fin 3)

/-- `complexK` has `2` faces. -/
theorem card_complexK_faces : Nat.card complexK.Face = 2 :=
  (Nat.card_congr kFaceEquivFin2).trans (Nat.card_fin 2)

/-- `complexK` is path-connected. -/
theorem isPathConnected_complexK : complexK.IsPathConnected :=
  ⟨⟨()⟩, fun () () ↦ ⟨.nil⟩⟩

private def kPresentedGroupEquivBS24 :
    PresentedGroup (Set.range fun f : KFace ↦ relatorWordToFreeGroup KGen (kRelators f)) ≃*
      BaumslagSolitar 2 4 := by
  let rels : Set (FreeGroup KGen) :=
    Set.range fun f : KFace ↦ relatorWordToFreeGroup KGen (kRelators f)
  let a := BaumslagSolitar.a 2 4
  let t := BaumslagSolitar.t 2 4
  have hbs : t * a ^ (2 : ℤ) * t⁻¹ = a ^ (4 : ℤ) := BaumslagSolitar.conj_t_a_zpow 2 4
  let fwd : PresentedGroup rels →* BaumslagSolitar 2 4 :=
    PresentedGroup.toGroup (f := fun g : KGen ↦ match g with
      | .c => a | .d => t⁻¹ | .z => a⁻¹ * t⁻¹ * a * a) fun r hr ↦ by
      rcases hr with ⟨f, rfl⟩
      rw [lift_relatorWordToFreeGroup]
      cases f with
      | face0 =>
          simp only [kRelators_face0, evalRelatorWord_def, List.map_cons, List.map_nil,
            evalSignedGen_inr, evalSignedGen_inl, List.prod_cons, List.prod_nil, mul_one]
          group
      | face1 =>
          simp only [kRelators_face1, evalRelatorWord_def, List.map_cons, List.map_nil,
            evalSignedGen_inr, evalSignedGen_inl, List.prod_cons, List.prod_nil, mul_one]
          calc (a⁻¹ * t⁻¹ * a * a)⁻¹ * (a * (t⁻¹ * (a⁻¹ * a⁻¹)))
              = a ^ (-2 : ℤ) * (t * a ^ (2 : ℤ) * t⁻¹) * a ^ (-2 : ℤ) := by
                  rw [zpow_two_eq]; group
            _ = 1 := by rw [hbs]; group
  have hof (x : KGen) : PresentedGroup.mk rels (FreeGroup.of x) = PresentedGroup.of x := rfl
  have hface0 : (PresentedGroup.of (rels := rels) KGen.d)⁻¹ * PresentedGroup.of KGen.c *
      PresentedGroup.of KGen.z * (PresentedGroup.of KGen.c)⁻¹ *
      (PresentedGroup.of KGen.c)⁻¹ = 1 := by
    have hone : PresentedGroup.mk rels (relatorWordToFreeGroup KGen (kRelators .face0)) = 1 :=
      PresentedGroup.one_of_mem ⟨.face0, rfl⟩
    simp only [kRelators_face0, relatorWordToFreeGroup_def, evalRelatorWord_def, List.map_cons,
      List.map_nil, evalSignedGen_inr, evalSignedGen_inl, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_inv, hof] at hone
    simpa only [mul_assoc] using hone
  have hface1 : (PresentedGroup.of (rels := rels) KGen.z)⁻¹ * PresentedGroup.of KGen.c *
      PresentedGroup.of KGen.d * (PresentedGroup.of KGen.c)⁻¹ *
      (PresentedGroup.of KGen.c)⁻¹ = 1 := by
    have hone : PresentedGroup.mk rels (relatorWordToFreeGroup KGen (kRelators .face1)) = 1 :=
      PresentedGroup.one_of_mem ⟨.face1, rfl⟩
    simp only [kRelators_face1, relatorWordToFreeGroup_def, evalRelatorWord_def, List.map_cons,
      List.map_nil, evalSignedGen_inr, evalSignedGen_inl, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_inv, hof] at hone
    simpa only [mul_assoc] using hone
  have hz_eq : PresentedGroup.of (rels := rels) KGen.z =
      (PresentedGroup.of KGen.c)⁻¹ * PresentedGroup.of KGen.d *
        PresentedGroup.of KGen.c * PresentedGroup.of KGen.c := by
    apply eq_of_mul_inv_eq_one
    calc PresentedGroup.of (rels := rels) KGen.z *
            ((PresentedGroup.of KGen.c)⁻¹ * PresentedGroup.of KGen.d *
              PresentedGroup.of KGen.c * PresentedGroup.of KGen.c)⁻¹
        = (PresentedGroup.of KGen.c)⁻¹ * PresentedGroup.of KGen.d *
            ((PresentedGroup.of KGen.d)⁻¹ * PresentedGroup.of KGen.c *
              PresentedGroup.of KGen.z * (PresentedGroup.of KGen.c)⁻¹ *
              (PresentedGroup.of KGen.c)⁻¹) *
            (PresentedGroup.of KGen.d)⁻¹ * PresentedGroup.of KGen.c := by group
      _ = 1 := by rw [hface0]; group
  have hrelK : (PresentedGroup.of (rels := rels) KGen.d)⁻¹ *
      (PresentedGroup.of (rels := rels) KGen.c) ^ (2 : ℤ) *
      ((PresentedGroup.of (rels := rels) KGen.d)⁻¹)⁻¹ =
      (PresentedGroup.of (rels := rels) KGen.c) ^ (4 : ℤ) := by
    rw [hz_eq] at hface1
    apply eq_of_mul_inv_eq_one
    calc (PresentedGroup.of (rels := rels) KGen.d)⁻¹ *
            (PresentedGroup.of KGen.c) ^ (2 : ℤ) *
            ((PresentedGroup.of KGen.d)⁻¹)⁻¹ *
            ((PresentedGroup.of KGen.c) ^ (4 : ℤ))⁻¹
        = PresentedGroup.of KGen.c * PresentedGroup.of KGen.c *
            (((PresentedGroup.of KGen.c)⁻¹ * PresentedGroup.of KGen.d *
              PresentedGroup.of KGen.c * PresentedGroup.of KGen.c)⁻¹ *
              PresentedGroup.of KGen.c * PresentedGroup.of KGen.d *
              (PresentedGroup.of KGen.c)⁻¹ * (PresentedGroup.of KGen.c)⁻¹) *
            (PresentedGroup.of KGen.c)⁻¹ * (PresentedGroup.of KGen.c)⁻¹ := by
            rw [zpow_two_eq]; group
      _ = 1 := by rw [hface1]; group
  let bwd : BaumslagSolitar 2 4 →* PresentedGroup rels :=
    BaumslagSolitar.lift (PresentedGroup.of KGen.c) (PresentedGroup.of KGen.d)⁻¹ hrelK
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · refine PresentedGroup.ext fun g ↦ ?_
    cases g with
    | c => simp [fwd, bwd, a]
    | d => simp [fwd, bwd, t]
    | z =>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, PresentedGroup.toGroup.of,
          map_mul, map_inv, bwd, a, t, BaumslagSolitar.lift_a, BaumslagSolitar.lift_t, inv_inv,
          hz_eq]
  · refine BaumslagSolitar.hom_ext ?_ ?_ <;> simp [fwd, bwd, a, t]

/-- Group isomorphism $\pi_1(K, ()) \cong \mathrm{BS}(2, 4)$. -/
noncomputable def complexKFundamentalGroupEquiv :
    complexK.FundamentalGroup () ≃* BaumslagSolitar 2 4 :=
  (presentationFundamentalGroupMulEquiv KGen kRelators kRelators_ne_nil).trans
    kPresentedGroupEquivBS24

/-! ### 4. The Four-Face Complex $L$ -/

/-- The two vertices (`black` and `white`) of `complexL` and `complexLBar`. -/
inductive LVertex : Type
  /-- The black vertex $\bullet$. -/
  | black
  /-- The white vertex $\circ$. -/
  | white
  deriving DecidableEq

/-- Equivalence identifying `LVertex` with `Fin 2`. -/
def lVertexEquivFin2 : LVertex ≃ Fin 2 where
  toFun | .black => 0 | .white => 1
  invFun | ⟨0, _⟩ => .black | ⟨1, _⟩ => .white
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The six directed geometric edges of `complexL`: loops `cBlack`, `cWhite`, edges `y`, `z`
from `black` to `white`, and edges `t`, `t1` from `white` to `black`. -/
inductive LEdge : Type
  /-- Loop $c_\bullet$ at `black`. -/
  | cBlack
  /-- Loop $c_\circ$ at `white`. -/
  | cWhite
  /-- Edge $y$ from `black` to `white`. -/
  | y
  /-- Edge $z$ from `black` to `white`. -/
  | z
  /-- Edge $t$ from `white` to `black`. -/
  | t
  /-- Edge $t_1$ from `white` to `black`. -/
  | t1
  deriving DecidableEq

/-- Equivalence identifying `LEdge` with `Fin 6`. -/
def lEdgeEquivFin6 : LEdge ≃ Fin 6 where
  toFun | .cBlack => 0 | .cWhite => 1 | .y => 2 | .z => 3 | .t => 4 | .t1 => 5
  invFun
    | ⟨0, _⟩ => .cBlack | ⟨1, _⟩ => .cWhite | ⟨2, _⟩ => .y
    | ⟨3, _⟩ => .z | ⟨4, _⟩ => .t | ⟨5, _⟩ => .t1
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Initial vertex of each forward directed edge of `complexL`. -/
@[expose] def lEdgeSrc : LEdge → LVertex
  | .cBlack => .black | .cWhite => .white
  | .y => .black | .z => .black
  | .t => .white | .t1 => .white

/-- Terminal vertex of each forward directed edge of `complexL`. -/
@[expose] def lEdgeTgt : LEdge → LVertex
  | .cBlack => .black | .cWhite => .white
  | .y => .white | .z => .white
  | .t => .black | .t1 => .black

@[simp] theorem lEdgeSrc_cBlack : lEdgeSrc .cBlack = .black := rfl
@[simp] theorem lEdgeSrc_cWhite : lEdgeSrc .cWhite = .white := rfl
@[simp] theorem lEdgeSrc_y : lEdgeSrc .y = .black := rfl
@[simp] theorem lEdgeSrc_z : lEdgeSrc .z = .black := rfl
@[simp] theorem lEdgeSrc_t : lEdgeSrc .t = .white := rfl
@[simp] theorem lEdgeSrc_t1 : lEdgeSrc .t1 = .white := rfl

@[simp] theorem lEdgeTgt_cBlack : lEdgeTgt .cBlack = .black := rfl
@[simp] theorem lEdgeTgt_cWhite : lEdgeTgt .cWhite = .white := rfl
@[simp] theorem lEdgeTgt_y : lEdgeTgt .y = .white := rfl
@[simp] theorem lEdgeTgt_z : lEdgeTgt .z = .white := rfl
@[simp] theorem lEdgeTgt_t : lEdgeTgt .t = .black := rfl
@[simp] theorem lEdgeTgt_t1 : lEdgeTgt .t1 = .black := rfl

/-- The $1$-skeleton Serre graph of `complexL`, with darts `LEdge × Bool` (`false` forward,
`true` reverse). -/
@[expose] def graphL : SerreGraph.{0, 0} where
  V := LVertex
  E := LEdge × Bool
  src d := if d.2 then lEdgeTgt d.1 else lEdgeSrc d.1
  rev d := (d.1, !d.2)
  rev_rev d := by rcases d with ⟨e, b⟩; cases b <;> rfl
  rev_ne d := by rcases d with ⟨e, b⟩; cases b <;> simp

/-- The four faces `A`, `B`, `C`, and `D` of `complexL`. -/
inductive LFace : Type
  /-- Face $A$ with boundary $y^{-1} c_\bullet y c_\circ^{-2}$. -/
  | A
  /-- Face $B$ with boundary $z^{-1} c_\bullet z c_\circ^{-2}$. -/
  | B
  /-- Face $C$ with boundary $t_1^{-1} c_\circ t c_\bullet^{-2}$. -/
  | C
  /-- Face $D$ with boundary $t^{-1} c_\circ t_1 c_\bullet^{-2}$. -/
  | D
  deriving DecidableEq

/-- Equivalence identifying `LFace` with `Fin 4`. -/
def lFaceEquivFin4 : LFace ≃ Fin 4 where
  toFun | .A => 0 | .B => 1 | .C => 2 | .D => 3
  invFun | ⟨0, _⟩ => .A | ⟨1, _⟩ => .B | ⟨2, _⟩ => .C | ⟨3, _⟩ => .D
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Boundary dart list of each face of `complexL`. -/
@[expose] def lFaceDarts : LFace → List (LEdge × Bool)
  | .A => [(.y, true), (.cBlack, false), (.y, false), (.cWhite, true), (.cWhite, true)]
  | .B => [(.z, true), (.cBlack, false), (.z, false), (.cWhite, true), (.cWhite, true)]
  | .C => [(.t1, true), (.cWhite, false), (.t, false), (.cBlack, true), (.cBlack, true)]
  | .D => [(.t, true), (.cWhite, false), (.t1, false), (.cBlack, true), (.cBlack, true)]

@[simp] theorem lFaceDarts_A : lFaceDarts .A =
    [(.y, true), (.cBlack, false), (.y, false), (.cWhite, true), (.cWhite, true)] := rfl
@[simp] theorem lFaceDarts_B : lFaceDarts .B =
    [(.z, true), (.cBlack, false), (.z, false), (.cWhite, true), (.cWhite, true)] := rfl
@[simp] theorem lFaceDarts_C : lFaceDarts .C =
    [(.t1, true), (.cWhite, false), (.t, false), (.cBlack, true), (.cBlack, true)] := rfl
@[simp] theorem lFaceDarts_D : lFaceDarts .D =
    [(.t, true), (.cWhite, false), (.t1, false), (.cBlack, true), (.cBlack, true)] := rfl

/-- The two-vertex, six-edge, four-face polygonal complex $L$. -/
@[expose] def complexL : PolygonalComplex.{0, 0, 0} where
  graph := graphL
  Face := LFace
  sides _ := 5
  sides_pos _ := by decide
  side f i := (lFaceDarts f)[i.1]'(by cases f <;> exact i.2)
  tgt_side f i := by cases f <;> fin_cases i <;> rfl

/-- Group instance on `complexL.FundamentalGroup v` for `v : LVertex`. -/
instance instGroupComplexLFundamentalGroup (v : LVertex) :
    Group (complexL.FundamentalGroup v) :=
  instGroupFundamentalGroup complexL v

@[simp] theorem complexL_graph_src (e : LEdge) (b : Bool) :
    complexL.graph.src (e, b) = if b then lEdgeTgt e else lEdgeSrc e := rfl
@[simp] theorem complexL_graph_rev (e : LEdge) (b : Bool) :
    complexL.graph.rev (e, b) = (e, !b) := rfl
@[simp] theorem complexL_graph_tgt (e : LEdge) (b : Bool) :
    complexL.graph.tgt (e, b) = if b then lEdgeSrc e else lEdgeTgt e := by cases b <;> rfl
@[simp] theorem complexL_sides (f : complexL.Face) : complexL.sides f = 5 := rfl
@[simp] theorem complexL_side (f : LFace) (i : Fin 5) :
    complexL.side f i = (lFaceDarts f)[i.1]'(by cases f <;> exact i.2) := rfl

/-- `complexL` has `2` vertices. -/
theorem card_complexL_vertices : Nat.card complexL.graph.V = 2 :=
  (Nat.card_congr lVertexEquivFin2).trans (Nat.card_fin 2)

/-- `complexL` has `6` geometric edges. -/
theorem card_complexL_geomEdges : Nat.card complexL.graph.GeomEdge = 6 := by
  have he : complexL.graph.GeomEdge ≃ LEdge :=
    boolPairedGeomEdgeEquiv (Equiv.refl (LEdge × Bool)) fun _ ↦ rfl
  exact (Nat.card_congr (he.trans lEdgeEquivFin6)).trans (Nat.card_fin 6)

/-- `complexL` has `4` faces. -/
theorem card_complexL_faces : Nat.card complexL.Face = 4 :=
  (Nat.card_congr lFaceEquivFin4).trans (Nat.card_fin 4)

/-- `complexL` is path-connected. -/
theorem isPathConnected_complexL : complexL.IsPathConnected := by
  refine ⟨⟨.white⟩, fun u v ↦ ?_⟩
  cases u <;> cases v
  · exact ⟨.nil⟩
  · exact ⟨complexL.dartPath (.z, false) rfl rfl⟩
  · exact ⟨complexL.dartPath (.z, true) rfl rfl⟩
  · exact ⟨.nil⟩

/-! ### 5. The Merged Three-Face Complex $\bar{L}$ -/

/-- The five geometric edges of `complexLBar`, obtained by erasing the interior edge `t1`. -/
inductive LBarEdge : Type
  /-- Loop $c_\bullet$ at `black`. -/
  | cBlack
  /-- Loop $c_\circ$ at `white`. -/
  | cWhite
  /-- Edge $y$ from `black` to `white`. -/
  | y
  /-- Edge $z$ from `black` to `white`. -/
  | z
  /-- Edge $t$ from `white` to `black`. -/
  | t
  deriving DecidableEq

/-- Equivalence identifying `LBarEdge` with `Fin 5`. -/
def lBarEdgeEquivFin5 : LBarEdge ≃ Fin 5 where
  toFun | .cBlack => 0 | .cWhite => 1 | .y => 2 | .z => 3 | .t => 4
  invFun | ⟨0, _⟩ => .cBlack | ⟨1, _⟩ => .cWhite | ⟨2, _⟩ => .y | ⟨3, _⟩ => .z | ⟨4, _⟩ => .t
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Initial vertex of each forward directed edge of `complexLBar`. -/
@[expose] def lBarEdgeSrc : LBarEdge → LVertex
  | .cBlack => .black | .cWhite => .white | .y => .black | .z => .black | .t => .white

/-- Terminal vertex of each forward directed edge of `complexLBar`. -/
@[expose] def lBarEdgeTgt : LBarEdge → LVertex
  | .cBlack => .black | .cWhite => .white | .y => .white | .z => .white | .t => .black

/-- The $1$-skeleton Serre graph of `complexLBar`, with darts `LBarEdge × Bool`. -/
@[expose] def graphLBar : SerreGraph.{0, 0} where
  V := LVertex
  E := LBarEdge × Bool
  src d := if d.2 then lBarEdgeTgt d.1 else lBarEdgeSrc d.1
  rev d := (d.1, !d.2)
  rev_rev d := by rcases d with ⟨e, b⟩; cases b <;> rfl
  rev_ne d := by rcases d with ⟨e, b⟩; cases b <;> simp

/-- The three faces `A`, `B`, and `CD` of `complexLBar`. -/
inductive LBarFace : Type
  /-- Face $A$ with boundary $y^{-1} c_\bullet y c_\circ^{-2}$. -/
  | A
  /-- Face $B$ with boundary $z^{-1} c_\bullet z c_\circ^{-2}$. -/
  | B
  /-- Merged face $CD$ with boundary $t^{-1} c_\circ^2 t c_\bullet^{-4}$. -/
  | CD
  deriving DecidableEq

/-- Equivalence identifying `LBarFace` with `Fin 3`. -/
def lBarFaceEquivFin3 : LBarFace ≃ Fin 3 where
  toFun | .A => 0 | .B => 1 | .CD => 2
  invFun | ⟨0, _⟩ => .A | ⟨1, _⟩ => .B | ⟨2, _⟩ => .CD
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Boundary dart list of each face of `complexLBar`. -/
@[expose] def lBarFaceDarts : LBarFace → List (LBarEdge × Bool)
  | .A => [(.y, true), (.cBlack, false), (.y, false), (.cWhite, true), (.cWhite, true)]
  | .B => [(.z, true), (.cBlack, false), (.z, false), (.cWhite, true), (.cWhite, true)]
  | .CD => [(.t, true), (.cWhite, false), (.cWhite, false), (.t, false),
      (.cBlack, true), (.cBlack, true), (.cBlack, true), (.cBlack, true)]

/-- The two-vertex, five-edge, three-face complex $\bar{L}$ obtained from $L$ by merging faces
`C` and `D` along the interior edge `t1`. -/
@[expose] def complexLBar : PolygonalComplex.{0, 0, 0} where
  graph := graphLBar
  Face := LBarFace
  sides f := (lBarFaceDarts f).length
  sides_pos f := by cases f <;> decide
  side f i := (lBarFaceDarts f)[i.1]'i.2
  tgt_side f i := by cases f <;> fin_cases i <;> rfl

/-- `complexLBar` has `2` vertices. -/
theorem card_complexLBar_vertices : Nat.card complexLBar.graph.V = 2 :=
  (Nat.card_congr lVertexEquivFin2).trans (Nat.card_fin 2)

/-- `complexLBar` has `5` geometric edges. -/
theorem card_complexLBar_geomEdges : Nat.card complexLBar.graph.GeomEdge = 5 := by
  have he : complexLBar.graph.GeomEdge ≃ LBarEdge :=
    boolPairedGeomEdgeEquiv (Equiv.refl (LBarEdge × Bool)) fun _ ↦ rfl
  exact (Nat.card_congr (he.trans lBarEdgeEquivFin5)).trans (Nat.card_fin 5)

/-- `complexLBar` has `3` faces. -/
theorem card_complexLBar_faces : Nat.card complexLBar.Face = 3 :=
  (Nat.card_congr lBarFaceEquivFin3).trans (Nat.card_fin 3)

/-- `complexLBar` is path-connected. -/
theorem isPathConnected_complexLBar : complexLBar.IsPathConnected := by
  refine ⟨⟨.white⟩, fun u v ↦ ?_⟩
  cases u <;> cases v
  · exact ⟨.nil⟩
  · exact ⟨complexLBar.dartPath (.z, false) rfl rfl⟩
  · exact ⟨complexLBar.dartPath (.z, true) rfl rfl⟩
  · exact ⟨.nil⟩

/-! ### 6. Fundamental Group of $L$ and Tietze Simplification -/

/-- Relator $y^{-1} c_\bullet y c_\circ^{-2}$ in `FreeGroup LEdge`. -/
@[expose] def pi1LFullRelA : FreeGroup LEdge :=
  (FreeGroup.of .y)⁻¹ * FreeGroup.of .cBlack * FreeGroup.of .y *
    (FreeGroup.of .cWhite)⁻¹ * (FreeGroup.of .cWhite)⁻¹

/-- Relator $z^{-1} c_\bullet z c_\circ^{-2}$ in `FreeGroup LEdge`. -/
@[expose] def pi1LFullRelB : FreeGroup LEdge :=
  (FreeGroup.of .z)⁻¹ * FreeGroup.of .cBlack * FreeGroup.of .z *
    (FreeGroup.of .cWhite)⁻¹ * (FreeGroup.of .cWhite)⁻¹

/-- Relator $t_1^{-1} c_\circ t c_\bullet^{-2}$ in `FreeGroup LEdge`. -/
@[expose] def pi1LFullRelC : FreeGroup LEdge :=
  (FreeGroup.of .t1)⁻¹ * FreeGroup.of .cWhite * FreeGroup.of .t *
    (FreeGroup.of .cBlack)⁻¹ * (FreeGroup.of .cBlack)⁻¹

/-- Relator $t^{-1} c_\circ t_1 c_\bullet^{-2}$ in `FreeGroup LEdge`. -/
@[expose] def pi1LFullRelD : FreeGroup LEdge :=
  (FreeGroup.of .t)⁻¹ * FreeGroup.of .cWhite * FreeGroup.of .t1 *
    (FreeGroup.of .cBlack)⁻¹ * (FreeGroup.of .cBlack)⁻¹

/-- Spanning-tree contraction relator $z$ in `FreeGroup LEdge`. -/
@[expose] def pi1LFullRelZ : FreeGroup LEdge := FreeGroup.of .z

/-- The five-relator set for the unsimplified presentation of $\pi_1(L)$. -/
@[expose] def pi1LFullRels : Set (FreeGroup LEdge) :=
  {pi1LFullRelA, pi1LFullRelB, pi1LFullRelC, pi1LFullRelD, pi1LFullRelZ}

/-- The six-generator, five-relator presented group for $\pi_1(L)$ obtained by contracting the
spanning tree edge $z$. -/
abbrev Pi1LFull : Type := PresentedGroup pi1LFullRels

/-- First defining relator $[y, c_\circ^2] = y^{-1} c_\circ^{-2} y c_\circ^2$ of `Pi1L` on
`Fin 3` (`0 = c_\circ`, `1 = y`, `2 = t`). -/
@[expose] def pi1LRel1 : FreeGroup (Fin 3) :=
  (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-2 : ℤ) * FreeGroup.of 1 * (FreeGroup.of 0) ^ (2 : ℤ)

/-- Second defining relator $t^{-1} c_\circ^2 t c_\circ^{-8}$ of `Pi1L` on `Fin 3`. -/
@[expose] def pi1LRel2 : FreeGroup (Fin 3) :=
  (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0) ^ (2 : ℤ) * FreeGroup.of 2 * (FreeGroup.of 0) ^ (-8 : ℤ)

/-- Unfolding equation for `pi1LRel1`. -/
theorem pi1LRel1_def :
    pi1LRel1 =
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-2 : ℤ) * FreeGroup.of 1 *
        (FreeGroup.of 0) ^ (2 : ℤ) := rfl

/-- Unfolding equation for `pi1LRel2`. -/
theorem pi1LRel2_def :
    pi1LRel2 =
      (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0) ^ (2 : ℤ) * FreeGroup.of 2 *
        (FreeGroup.of 0) ^ (-8 : ℤ) := rfl

/-- The simplified three-generator, two-relator presented group
$\langle c_\circ, y, t \mid [y, c_\circ^2] = 1,\; t^{-1} c_\circ^2 t = c_\circ^8 \rangle$ on
`Fin 3` (`0 = c_\circ`, `1 = y`, `2 = t`). -/
abbrev Pi1L : Type := PresentedGroup ({pi1LRel1, pi1LRel2} : Set (FreeGroup (Fin 3)))

namespace Pi1L

/-- Generator $c_\circ$ (`0 : Fin 3`) of `Pi1L`. -/
@[expose] def cWhite : Pi1L := PresentedGroup.of 0

/-- Generator $y$ (`1 : Fin 3`) of `Pi1L`. -/
@[expose] def y : Pi1L := PresentedGroup.of 1

/-- Generator $t$ (`2 : Fin 3`) of `Pi1L`. -/
@[expose] def t : Pi1L := PresentedGroup.of 2

/-- Unfolding equation for `Pi1L.cWhite`. -/
theorem cWhite_def : cWhite = PresentedGroup.of 0 := rfl

/-- Unfolding equation for `Pi1L.y`. -/
theorem y_def : y = PresentedGroup.of 1 := rfl

/-- Unfolding equation for `Pi1L.t`. -/
theorem t_def : t = PresentedGroup.of 2 := rfl

/-- Defining commutator relation $y^{-1} c_\circ^{-2} y c_\circ^2 = 1$ in `Pi1L`. -/
theorem comm_y_cWhite_sq : y⁻¹ * cWhite ^ (-2 : ℤ) * y * cWhite ^ (2 : ℤ) = 1 := by
  have hone : PresentedGroup.mk ({pi1LRel1, pi1LRel2} : Set (FreeGroup (Fin 3))) pi1LRel1 = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert _ _)
  rw [pi1LRel1_def] at hone
  simp only [map_mul, map_inv, map_zpow] at hone
  exact hone

/-- Conjugation form $y^{-1} c_\circ^2 y = c_\circ^2$ of the first defining relation of `Pi1L`. -/
theorem conj_y_inv_cWhite_sq : y⁻¹ * cWhite ^ (2 : ℤ) * y = cWhite ^ (2 : ℤ) := by
  have h := comm_y_cWhite_sq
  calc y⁻¹ * cWhite ^ (2 : ℤ) * y
      = y⁻¹ * cWhite ^ (2 : ℤ) * y * (y⁻¹ * cWhite ^ (-2 : ℤ) * y * cWhite ^ (2 : ℤ)) := by
          rw [h, mul_one]
    _ = cWhite ^ (2 : ℤ) := by group

/-- Defining conjugation relation $t^{-1} c_\circ^2 t = c_\circ^8$ in `Pi1L`. -/
theorem conj_t_inv_cWhite_sq : t⁻¹ * cWhite ^ (2 : ℤ) * t = cWhite ^ (8 : ℤ) := by
  have hone : PresentedGroup.mk ({pi1LRel1, pi1LRel2} : Set (FreeGroup (Fin 3))) pi1LRel2 = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [pi1LRel2_def] at hone
  simp only [map_mul, map_inv, map_zpow, zpow_neg] at hone
  exact eq_of_mul_inv_eq_one hone

/-- Universal homomorphism out of `Pi1L` determined by images `(gc, gy, gt)` satisfying the two
defining relations. -/
def lift {G : Type*} [Group G] (gc gy gt : G)
    (h1 : gy⁻¹ * gc ^ (2 : ℤ) * gy = gc ^ (2 : ℤ))
    (h2 : gt⁻¹ * gc ^ (2 : ℤ) * gt = gc ^ (8 : ℤ)) : Pi1L →* G :=
  PresentedGroup.toGroup (f := ![gc, gy, gt]) fun r hr ↦ by
    rcases hr with rfl | rfl
    · simp only [pi1LRel1, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg]
      calc gy⁻¹ * (gc ^ (2 : ℤ))⁻¹ * gy * gc ^ (2 : ℤ)
          = (gy⁻¹ * gc ^ (2 : ℤ) * gy)⁻¹ * gc ^ (2 : ℤ) := by group
        _ = 1 := by rw [h1, inv_mul_cancel]
    · simp only [pi1LRel2, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zpow_neg]
      rw [h2, mul_inv_cancel]

@[simp] theorem lift_cWhite {G : Type*} [Group G] (gc gy gt : G)
    (h1 : gy⁻¹ * gc ^ (2 : ℤ) * gy = gc ^ (2 : ℤ))
    (h2 : gt⁻¹ * gc ^ (2 : ℤ) * gt = gc ^ (8 : ℤ)) : lift gc gy gt h1 h2 cWhite = gc :=
  (PresentedGroup.toGroup.of (f := ![gc, gy, gt]) _ (x := 0)).trans rfl

@[simp] theorem lift_y {G : Type*} [Group G] (gc gy gt : G)
    (h1 : gy⁻¹ * gc ^ (2 : ℤ) * gy = gc ^ (2 : ℤ))
    (h2 : gt⁻¹ * gc ^ (2 : ℤ) * gt = gc ^ (8 : ℤ)) : lift gc gy gt h1 h2 y = gy :=
  (PresentedGroup.toGroup.of (f := ![gc, gy, gt]) _ (x := 1)).trans rfl

@[simp] theorem lift_t {G : Type*} [Group G] (gc gy gt : G)
    (h1 : gy⁻¹ * gc ^ (2 : ℤ) * gy = gc ^ (2 : ℤ))
    (h2 : gt⁻¹ * gc ^ (2 : ℤ) * gt = gc ^ (8 : ℤ)) : lift gc gy gt h1 h2 t = gt :=
  (PresentedGroup.toGroup.of (f := ![gc, gy, gt]) _ (x := 2)).trans rfl

/-- Two homomorphisms out of `Pi1L` agree if they agree on `cWhite`, `y`, and `t`. -/
@[ext] theorem hom_ext {G : Type*} [Group G] {φ ψ : Pi1L →* G}
    (hc : φ cWhite = ψ cWhite) (hy : φ y = ψ y) (ht : φ t = ψ t) : φ = ψ :=
  PresentedGroup.ext fun i ↦ by fin_cases i <;> assumption

end Pi1L

private def lVert (v : LVertex) : complexL.graph.V := v
private def lDart (e : LEdge) (b : Bool) : complexL.graph.E := (e, b)
private def lFace (f : LFace) : complexL.Face := f

private def lTreePath : (v : complexL.graph.V) → complexL.graph.Path (lVert .white) v
  | .white => .nil
  | .black => complexL.dartPath (lDart .z true) rfl rfl

private def lDartLoop (d : complexL.graph.E) : complexL.FundamentalGroup (lVert .white) :=
  PathClass.mk (C := complexL)
    (((lTreePath (complexL.graph.src d)).comp (complexL.dartPath d rfl rfl)).comp
      (lTreePath (complexL.graph.tgt d)).reverse)

private def lEdgeLoop (e : LEdge) : complexL.FundamentalGroup (lVert .white) :=
  lDartLoop (lDart e false)

private theorem lDartLoop_rev (d : complexL.graph.E) :
    lDartLoop (complexL.graph.rev d) = (lDartLoop d)⁻¹ := by
  change PathClass.mk (C := complexL) _ = PathClass.inv (PathClass.mk (C := complexL) _)
  rw [PathClass.inv_mk]
  refine congrArg (PathClass.mk (C := complexL)) (serrePath_eq_of_darts_eq ?_)
  have hrev_rev (l : List complexL.graph.E) :
      (l.reverse.map complexL.graph.rev).reverse.map complexL.graph.rev = l := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    exact List.map_id'' (fun e ↦ complexL.graph.rev_rev e) l
  rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_reverse,
    SerreGraph.Path.darts_reverse, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp,
    SerreGraph.Path.darts_reverse, darts_dartPath, darts_dartPath,
    List.reverse_append, List.reverse_append, List.reverse_singleton, List.map_append,
    List.map_append, List.map_singleton, hrev_rev, List.append_assoc,
    complexL.graph.src_rev, complexL.graph.tgt_rev]

private theorem lDartLoop_prod_path {u v : complexL.graph.V} (p : complexL.graph.Path u v) :
    ((SerreGraph.Path.darts complexL.graph p).map lDartLoop).prod =
      PathClass.mk (C := complexL) (((lTreePath u).comp p).comp (lTreePath v).reverse) := by
  induction p with
  | nil =>
      simp only [SerreGraph.Path.darts_nil, List.map_nil, List.prod_nil]
      exact ((PathClass.mk_eq_mk_iff (C := complexL)).mpr
        (PathHomotopic.comp_reverse_self (C := complexL) (lTreePath u))).symm
  | @cons b c p e ih =>
      rcases e with ⟨d, rfl, rfl⟩
      rw [SerreGraph.Path.darts_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, lDartLoop]
      refine (PathClass.mk_eq_mk_iff (C := complexL)).mpr ?_
      change complexL.PathHomotopic
        ((((lTreePath u).comp p).comp (lTreePath (complexL.graph.src d)).reverse).comp
          (((lTreePath (complexL.graph.src d)).comp (complexL.dartPath d rfl rfl)).comp
            (lTreePath (complexL.graph.tgt d)).reverse))
        (((lTreePath u).comp (p.cons ⟨d, rfl, rfl⟩)).comp
          (lTreePath (complexL.graph.tgt d)).reverse)
      have hmid : complexL.PathHomotopic
          ((lTreePath (complexL.graph.src d)).reverse.comp (lTreePath (complexL.graph.src d)))
          .nil :=
        PathHomotopic.reverse_comp_self (C := complexL) _
      have h1 := ((hmid.comp_left ((lTreePath u).comp p)).comp_right
        ((complexL.dartPath d rfl rfl).comp (lTreePath (complexL.graph.tgt d)).reverse))
      simp only [Quiver.Path.comp_assoc, Quiver.Path.comp_nil] at h1 ⊢
      let arr : @Quiver.Hom complexL.graph.V complexL.graph.toQuiver
          (complexL.graph.src d) (complexL.graph.tgt d) := ⟨d, rfl, rfl⟩
      have hcons : (complexL.dartPath d rfl rfl : complexL.graph.Path _ _) = arr.toPath := rfl
      rw [← Quiver.Path.comp_toPath_eq_cons p arr, ← hcons]
      simpa only [Quiver.Path.comp_assoc] using h1

private theorem lFullCocycle_relZ : (PresentedGroup.of (rels := pi1LFullRels) LEdge.z) = 1 :=
  PresentedGroup.one_of_mem (by simp [pi1LFullRels, pi1LFullRelZ])

private def lFullCochain : Cochain1 complexL Pi1LFull where
  toFun d := if d.2 then (PresentedGroup.of d.1)⁻¹ else PresentedGroup.of d.1
  map_rev' d := by rcases d with ⟨e, b⟩; cases b <;> simp

private theorem lFullCochain_apply (e : LEdge) (b : Bool) :
    lFullCochain (lDart e b) = if b then (PresentedGroup.of e)⁻¹ else PresentedGroup.of e := rfl

private theorem darts_faceBoundary_complexL (f : LFace) :
    SerreGraph.Path.darts complexL.graph (complexL.faceBoundary (lFace f)) =
      (lFaceDarts f).map (fun p ↦ lDart p.1 p.2) := by
  rw [complexL.darts_faceBoundary]
  cases f <;> rfl

private theorem isCocycle1_lFullCochain : IsCocycle1 lFullCochain := by
  intro f
  rw [coboundary1_def, evalPath_eq_prod_darts]
  have hof (x : LEdge) :
      PresentedGroup.mk pi1LFullRels (FreeGroup.of x) = PresentedGroup.of x := rfl
  have hcheck : ∀ f' : LFace,
      ((SerreGraph.Path.darts complexL.graph (complexL.faceBoundary (lFace f'))).map
        lFullCochain).prod = 1 := fun f' ↦ by
    rw [darts_faceBoundary_complexL]
    cases f' with
    | A =>
        have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelA = 1 :=
          PresentedGroup.one_of_mem (by simp [pi1LFullRels])
        simp only [pi1LFullRelA, map_mul, map_inv, hof, mul_assoc] at hone
        simpa only [lFaceDarts_A, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, lFullCochain_apply, Bool.false_eq_true, ↓reduceIte] using hone
    | B =>
        have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelB = 1 :=
          PresentedGroup.one_of_mem (by simp [pi1LFullRels])
        simp only [pi1LFullRelB, map_mul, map_inv, hof, mul_assoc] at hone
        simpa only [lFaceDarts_B, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, lFullCochain_apply, Bool.false_eq_true, ↓reduceIte] using hone
    | C =>
        have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelC = 1 :=
          PresentedGroup.one_of_mem (by simp [pi1LFullRels])
        simp only [pi1LFullRelC, map_mul, map_inv, hof, mul_assoc] at hone
        simpa only [lFaceDarts_C, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, lFullCochain_apply, Bool.false_eq_true, ↓reduceIte] using hone
    | D =>
        have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelD = 1 :=
          PresentedGroup.one_of_mem (by simp [pi1LFullRels])
        simp only [pi1LFullRelD, map_mul, map_inv, hof, mul_assoc] at hone
        simpa only [lFaceDarts_D, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, lFullCochain_apply, Bool.false_eq_true, ↓reduceIte] using hone
  exact hcheck f

private theorem evalPath_lFullCochain_lTreePath (v : complexL.graph.V) :
    evalPath lFullCochain (lTreePath v) = 1 := by
  cases v with
  | white => exact evalPath_nil lFullCochain (lVert .white)
  | black =>
      change evalPath lFullCochain (complexL.dartPath (lDart .z true) rfl rfl) = 1
      rw [evalPath_dartPath, lFullCochain_apply]
      simp [lFullCocycle_relZ]

/-- Group isomorphism $\pi_1(L, \circ) \cong \mathrm{Pi1LFull}$ via contraction of the spanning
tree edge $z$. -/
noncomputable def complexLFundamentalGroupFullEquiv :
    complexL.FundamentalGroup LVertex.white ≃* Pi1LFull := by
  let fwd : complexL.FundamentalGroup (lVert .white) →* Pi1LFull :=
    isCocycle1_lFullCochain.fundamentalGroupHom (lVert .white)
  have hfaceRel : ∀ f : LFace,
      (((lFaceDarts f).map (fun p ↦ lDart p.1 p.2)).map lDartLoop).prod = 1 := fun f ↦ by
    rw [← darts_faceBoundary_complexL f, lDartLoop_prod_path]
    refine (PathClass.mk_eq_mk_iff (C := complexL)).mpr ?_
    exact (PathHomotopic.cancel_face (C := complexL) (lFace f)
      (lTreePath _) (lTreePath _).reverse).trans
      (PathHomotopic.comp_reverse_self (C := complexL) _)
  have hfwdLoop (e : LEdge) : lDartLoop (lDart e false) = lEdgeLoop e := rfl
  have hrevLoop (e : LEdge) : lDartLoop (lDart e true) = (lEdgeLoop e)⁻¹ :=
    lDartLoop_rev (lDart e false)
  have hrel : ∀ r ∈ pi1LFullRels, FreeGroup.lift lEdgeLoop r = 1 := by
    rintro r (rfl | rfl | rfl | rfl | rfl)
    · have h := hfaceRel .A
      simp only [lFaceDarts_A, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hfwdLoop, hrevLoop] at h
      simpa only [pi1LFullRelA, map_mul, map_inv, FreeGroup.lift_apply_of, mul_assoc] using h
    · have h := hfaceRel .B
      simp only [lFaceDarts_B, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hfwdLoop, hrevLoop] at h
      simpa only [pi1LFullRelB, map_mul, map_inv, FreeGroup.lift_apply_of, mul_assoc] using h
    · have h := hfaceRel .C
      simp only [lFaceDarts_C, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hfwdLoop, hrevLoop] at h
      simpa only [pi1LFullRelC, map_mul, map_inv, FreeGroup.lift_apply_of, mul_assoc] using h
    · have h := hfaceRel .D
      simp only [lFaceDarts_D, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hfwdLoop, hrevLoop] at h
      simpa only [pi1LFullRelD, map_mul, map_inv, FreeGroup.lift_apply_of, mul_assoc] using h
    · rw [pi1LFullRelZ, FreeGroup.lift_apply_of]
      refine (PathClass.mk_eq_mk_iff (C := complexL)).mpr ?_
      let hsrcF : complexL.graph.src (lDart .z false) = lVert .black := rfl
      let htgtF : complexL.graph.tgt (lDart .z false) = lVert .white := rfl
      let hsrcT : complexL.graph.src (lDart .z true) = lVert .white := rfl
      let htgtT : complexL.graph.tgt (lDart .z true) = lVert .black := rfl
      let pz : complexL.graph.Path (lVert .white) (lVert .black) :=
        complexL.dartPath (lDart .z true) hsrcT htgtT
      have hpath : ((lTreePath (lVert .black)).comp
          (complexL.dartPath (lDart .z false) hsrcF htgtF) :
          complexL.graph.Path (lVert .white) (lVert .white)) = pz.comp pz.reverse :=
        serrePath_eq_of_darts_eq <| by
          have hpz : SerreGraph.Path.darts complexL.graph pz = [lDart .z true] :=
            darts_dartPath complexL (lDart .z true) hsrcT htgtT
          have htree : SerreGraph.Path.darts complexL.graph (lTreePath (lVert .black)) =
              [lDart .z true] := hpz
          rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp,
            SerreGraph.Path.darts_reverse, darts_dartPath complexL (lDart .z false) hsrcF htgtF,
            hpz, htree]
          rfl
      change complexL.PathHomotopic
        (((lTreePath (lVert .black)).comp
          (complexL.dartPath (lDart .z false) hsrcF htgtF)).comp Quiver.Path.nil) .nil
      rw [Quiver.Path.comp_nil, hpath]
      exact PathHomotopic.comp_reverse_self (C := complexL) pz
  let bwd : Pi1LFull →* complexL.FundamentalGroup (lVert .white) :=
    PresentedGroup.toGroup hrel
  have hbwd_dart : ∀ d : complexL.graph.E, bwd (lFullCochain d) = lDartLoop d := by
    rintro ⟨e, b⟩
    change bwd (lFullCochain (lDart e b)) = lDartLoop (lDart e b)
    rw [lFullCochain_apply]
    cases b with
    | false => exact PresentedGroup.toGroup.of hrel
    | true =>
        rw [ite_eq_left rfl, map_inv, PresentedGroup.toGroup.of hrel]
        exact (hrevLoop e).symm
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · refine MonoidHom.ext fun γ ↦ ?_
    obtain ⟨p, rfl⟩ : ∃ p : complexL.graph.Path (lVert .white) (lVert .white),
        PathClass.mk (C := complexL) p = γ :=
      Quotient.inductionOn γ fun p ↦ ⟨p, rfl⟩
    change bwd (evalPath lFullCochain p) = PathClass.mk (C := complexL) p
    rw [evalPath_eq_prod_darts, map_list_prod, List.map_map]
    have hfn : (bwd ∘ lFullCochain) = lDartLoop := funext hbwd_dart
    rw [hfn, lDartLoop_prod_path]
    change PathClass.mk (C := complexL) ((Quiver.Path.nil.comp p).comp Quiver.Path.nil) = _
    rw [Quiver.Path.nil_comp, Quiver.Path.comp_nil]
  · refine PresentedGroup.ext fun e ↦ ?_
    change evalPath lFullCochain
      (((lTreePath (complexL.graph.src (lDart e false))).comp
        (complexL.dartPath (lDart e false) rfl rfl)).comp
        (lTreePath (complexL.graph.tgt (lDart e false))).reverse) = PresentedGroup.of e
    rw [evalPath_comp, evalPath_comp, evalPath_reverse, evalPath_lFullCochain_lTreePath,
      evalPath_lFullCochain_lTreePath, inv_one, one_mul, mul_one, evalPath_dartPath,
      lFullCochain_apply]
    rfl

/-- Tietze simplification isomorphism `Pi1LFull ≃* Pi1L`. -/
def pi1LFullEquivPi1L : Pi1LFull ≃* Pi1L := by
  let c0 := Pi1L.cWhite
  let y0 := Pi1L.y
  let t0 := Pi1L.t
  have hy_rel : y0⁻¹ * c0 ^ (2 : ℤ) * y0 = c0 ^ (2 : ℤ) := Pi1L.conj_y_inv_cWhite_sq
  have ht_rel : t0⁻¹ * c0 ^ (2 : ℤ) * t0 = c0 ^ (8 : ℤ) := Pi1L.conj_t_inv_cWhite_sq
  let fwd : Pi1LFull →* Pi1L :=
    PresentedGroup.toGroup (f := fun e : LEdge ↦ match e with
      | .cBlack => c0 ^ (2 : ℤ)
      | .cWhite => c0
      | .y => y0
      | .z => 1
      | .t => t0
      | .t1 => c0⁻¹ * t0 * c0 ^ (4 : ℤ)) fun r hr ↦ by
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp only [pi1LFullRelA, map_mul, map_inv, FreeGroup.lift_apply_of]
        calc y0⁻¹ * c0 ^ (2 : ℤ) * y0 * c0⁻¹ * c0⁻¹
            = (y0⁻¹ * c0 ^ (2 : ℤ) * y0) * c0 ^ (-2 : ℤ) := by group
          _ = 1 := by rw [hy_rel]; group
      · simp only [pi1LFullRelB, map_mul, map_inv, FreeGroup.lift_apply_of]; group
      · simp only [pi1LFullRelC, map_mul, map_inv, FreeGroup.lift_apply_of]
        calc (c0⁻¹ * t0 * c0 ^ (4 : ℤ))⁻¹ * c0 * t0 * (c0 ^ (2 : ℤ))⁻¹ * (c0 ^ (2 : ℤ))⁻¹
            = c0 ^ (-4 : ℤ) * (t0⁻¹ * c0 ^ (2 : ℤ) * t0) * c0 ^ (-4 : ℤ) := by
                rw [zpow_two_eq]; group
          _ = 1 := by rw [ht_rel]; group
      · simp only [pi1LFullRelD, map_mul, map_inv, FreeGroup.lift_apply_of]; group
      · simp only [pi1LFullRelZ, FreeGroup.lift_apply_of]
  let gc : Pi1LFull := PresentedGroup.of .cWhite
  let gb : Pi1LFull := PresentedGroup.of .cBlack
  let gy : Pi1LFull := PresentedGroup.of .y
  let gz : Pi1LFull := PresentedGroup.of .z
  let gt : Pi1LFull := PresentedGroup.of .t
  let gt1 : Pi1LFull := PresentedGroup.of .t1
  have hof (x : LEdge) :
      PresentedGroup.mk pi1LFullRels (FreeGroup.of x) = PresentedGroup.of x := rfl
  have hA : gy⁻¹ * gb * gy * gc⁻¹ * gc⁻¹ = 1 := by
    have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelA = 1 :=
      PresentedGroup.one_of_mem (by simp [pi1LFullRels])
    simpa only [pi1LFullRelA, map_mul, map_inv, hof] using hone
  have hB : gz⁻¹ * gb * gz * gc⁻¹ * gc⁻¹ = 1 := by
    have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelB = 1 :=
      PresentedGroup.one_of_mem (by simp [pi1LFullRels])
    simpa only [pi1LFullRelB, map_mul, map_inv, hof] using hone
  have hC : gt1⁻¹ * gc * gt * gb⁻¹ * gb⁻¹ = 1 := by
    have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelC = 1 :=
      PresentedGroup.one_of_mem (by simp [pi1LFullRels])
    simpa only [pi1LFullRelC, map_mul, map_inv, hof] using hone
  have hD : gt⁻¹ * gc * gt1 * gb⁻¹ * gb⁻¹ = 1 := by
    have hone : PresentedGroup.mk pi1LFullRels pi1LFullRelD = 1 :=
      PresentedGroup.one_of_mem (by simp [pi1LFullRels])
    simpa only [pi1LFullRelD, map_mul, map_inv, hof] using hone
  have hZ : gz = 1 := lFullCocycle_relZ
  have hgb : gb = gc ^ (2 : ℤ) := by
    rw [hZ] at hB
    apply eq_of_mul_inv_eq_one
    calc gb * (gc ^ (2 : ℤ))⁻¹ = 1⁻¹ * gb * 1 * gc⁻¹ * gc⁻¹ := by group
      _ = 1 := hB
  have hgt1 : gt1 = gc⁻¹ * gt * gc ^ (4 : ℤ) := by
    rw [hgb] at hD
    apply eq_of_mul_inv_eq_one
    calc gt1 * (gc⁻¹ * gt * gc ^ (4 : ℤ))⁻¹
        = gc⁻¹ * gt * (gt⁻¹ * gc * gt1 * (gc ^ (2 : ℤ))⁻¹ * (gc ^ (2 : ℤ))⁻¹) * gt⁻¹ * gc := by
            group
      _ = 1 := by rw [hD]; group
  have hrel1 : gy⁻¹ * gc ^ (2 : ℤ) * gy = gc ^ (2 : ℤ) := by
    rw [hgb] at hA
    apply eq_of_mul_inv_eq_one
    calc gy⁻¹ * gc ^ (2 : ℤ) * gy * (gc ^ (2 : ℤ))⁻¹ = gy⁻¹ * gc ^ (2 : ℤ) * gy * gc⁻¹ * gc⁻¹ := by
          group
      _ = 1 := hA
  have hrel2 : gt⁻¹ * gc ^ (2 : ℤ) * gt = gc ^ (8 : ℤ) := by
    rw [hgb, hgt1] at hC
    apply eq_of_mul_inv_eq_one
    calc gt⁻¹ * gc ^ (2 : ℤ) * gt * (gc ^ (8 : ℤ))⁻¹
        = gc ^ (4 : ℤ) *
            ((gc⁻¹ * gt * gc ^ (4 : ℤ))⁻¹ * gc * gt * (gc ^ (2 : ℤ))⁻¹ * (gc ^ (2 : ℤ))⁻¹) *
            gc ^ (-4 : ℤ) := by rw [zpow_two_eq]; group
      _ = 1 := by rw [hC]; group
  let bwd : Pi1L →* Pi1LFull := Pi1L.lift gc gy gt hrel1 hrel2
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · refine PresentedGroup.ext fun e ↦ ?_
    cases e with
    | cBlack =>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, PresentedGroup.toGroup.of,
          map_zpow, bwd, Pi1L.lift_cWhite, c0]
        exact hgb.symm
    | cWhite => simp [fwd, bwd, c0, gc]
    | y => simp [fwd, bwd, y0, gy]
    | z =>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, PresentedGroup.toGroup.of,
          map_one]
        exact hZ.symm
    | t => simp [fwd, bwd, t0, gt]
    | t1 =>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, PresentedGroup.toGroup.of,
          map_mul, map_inv, map_zpow, bwd, Pi1L.lift_cWhite, Pi1L.lift_t, c0, t0]
        exact hgt1.symm
  · refine Pi1L.hom_ext ?_ ?_ ?_
    · simp [fwd, bwd, gc, c0]
    · simp [fwd, bwd, gy, y0]
    · simp [fwd, bwd, gt, t0]

/-- Group isomorphism
$\pi_1(L, \circ) \cong \langle c_\circ, y, t \mid [y, c_\circ^2] = 1,\;
t^{-1} c_\circ^2 t = c_\circ^8 \rangle$. -/
noncomputable def complexLFundamentalGroupEquiv :
    complexL.FundamentalGroup LVertex.white ≃* Pi1L :=
  complexLFundamentalGroupFullEquiv.trans pi1LFullEquivPi1L

end Papers.arxiv_2407_06680
