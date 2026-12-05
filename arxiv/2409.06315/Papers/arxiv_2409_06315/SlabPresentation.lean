module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06315.SlabRetraction

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Downward Slab Retraction, Triangle Cube Collapse, and Kernel Presentation Theorems

Completes the downward homotopy-equivalence step lemmas, $3$-cube triangle collapse, and main
kernel presentation theorems (`slabCyclePresentationEquiv`, `slabFinitePresentationEquiv`,
`isFinitelyPresented_ker_of_nonneg`) on top of `Papers.arxiv_2409_06315.SlabRetraction`.

## Main declarations

* `stepRetractDownFG_mem_normalClosure`, `mk_incl_stepRetractDownFG`: downward homotopy-equivalence
  step lemmas under `IsOneDominating`.
* `mk_pushUpFG_eq_one_of_isRelSimplyConnected`, `mk_pushDownFG_eq_one_of_isRelSimplyConnected`:
  $3$-cube triangle collapse and triviality of closed-walk push words under relative simple
  connectedness with respect to triangles (`c.IsCycle ∧ c.length ≤ 3`).
* `slabCyclePresentationEquiv`, `slabFinitePresentationEquiv`,
  `isFinitelyPresented_ker_of_nonneg`: cycle-relator presentation, finite presentation, and finite
  presentability of `φ.ker` for nonnegative weights.

## Source correspondence

Anchors refer to `main.tex`:

* `\label{thm:presentation}` (lines 797--908): `stepRetractDownFG_mem_normalClosure`,
  `slabCyclePresentationEquiv`.
* `\label{thm:finite_presentation}` (lines 910--950):
  `mk_pushUpFG_eq_one_of_isRelSimplyConnected`, `mk_pushDownFG_eq_one_of_isRelSimplyConnected`,
  `slabFinitePresentationEquiv`, `isFinitelyPresented_ker_of_nonneg`.
-/

@[expose] public section

namespace Papers.arxiv_2409_06315

open TauCeti SimpleGraph SimpleGraph.RightAngledArtinGroup

section StepSoundness

variable {V : Type*} [Fintype V]

/-- In `PresentedGroup (slabRelators ... (a - 1) b)`, `slabInclFG (elbowDownFG a (x ~ y))` equals
`e(a - 1, x)⁻¹ * e(a - 1, y)`. -/
lemma mk_incl_elbowDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ}
    (hadj : (livingGraph Γ φ).Adj x y) :
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb)
      (slabInclFG (by omega) (le_refl b) (elbowDownFG D ha hb hadj)) =
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb)
      ((FreeGroup.of (mkSlabEdge (a - 1) x.1 (le_refl _)
          (by have := natCast_le_maxWeight n x.1; omega)))⁻¹ *
        FreeGroup.of (mkSlabEdge (a - 1) y.1 (le_refl _)
          (by have := natCast_le_maxWeight n y.1; omega))) := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  have hsq : PresentedGroup.mk R
      (slabSquareWord (a - 1) x.1 y.1 (le_refl _) (by omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨a - 1, x.1, y.1, _, _, livingGraph_adj.mp hadj, rfl⟩)
  rw [slabSquareWord_def] at hsq
  rw [elbowDownFG_def]
  simp only [map_mul, map_inv, slabInclFG_of, slabEdgeIncl_mkSlabEdge] at hsq ⊢
  set ex := PresentedGroup.of (mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1) x.1 (le_refl _)
    (by omega))
  set ey := PresentedGroup.of (mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1) y.1 (le_refl _)
    (by omega))
  set exy := PresentedGroup.of (mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1 + (n x.1 : ℤ)) y.1
    (by omega) (by omega))
  set eyx := PresentedGroup.of (mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1 + (n y.1 : ℤ)) x.1
    (by omega) (by omega))
  change ex * exy * eyx⁻¹ * ey⁻¹ = 1 at hsq
  change exy * eyx⁻¹ = ex⁻¹ * ey
  calc
    exy * eyx⁻¹ = ex⁻¹ * (ex * exy * eyx⁻¹ * ey⁻¹) * ey := by group
    _ = ex⁻¹ * ey := by rw [hsq, mul_one]

/-- Telescoping of `slabInclFG (pushDownFG a w)` along any walk `w : u → v` in `livingGraph Γ φ`
inside `PresentedGroup (slabRelators ... (a - 1) b)`. -/
theorem mk_incl_pushDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v : livingVerts Γ φ}
    (w : (livingGraph Γ φ).Walk u v) :
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb)
      (slabInclFG (by omega) (le_refl b) (pushDownFG D ha hb w)) =
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb)
      ((FreeGroup.of (mkSlabEdge (a - 1) u.1 (le_refl _)
          (by have := natCast_le_maxWeight n u.1; omega)))⁻¹ *
        FreeGroup.of (mkSlabEdge (a - 1) v.1 (le_refl _)
          (by have := natCast_le_maxWeight n v.1; omega))) := by
  induction w with
  | nil => simp
  | @cons u x v hadj p ih =>
    rw [pushDownFG_cons, map_mul, map_mul, mk_incl_elbowDownFG D ha hb hadj, ih]
    simp only [← map_mul]; group

/-- Right-inverse homotopy identity `slabInclFG ∘ stepRetractDownFG = id` in
`PresentedGroup (slabRelators ... (a - 1) b)`. -/
theorem mk_incl_stepRetractDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (w : FreeGroup (SlabEdge n (a - 1) b)) :
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb)
      (slabInclFG (by omega) (le_refl b) (stepRetractDownFG D ha hb w)) =
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb) w := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb
  have hc : (PresentedGroup.mk R).comp
      ((slabInclFG (by omega) (le_refl b)).comp (stepRetractDownFG D ha hb)) =
      PresentedGroup.mk R := by
    apply FreeGroup.ext_hom; intro e
    simp only [MonoidHom.comp_apply]
    by_cases hold : a ≤ e.1.1
    · rw [stepRetractDownFG_of_old D ha hb e hold, slabInclFG_of]
      exact congrArg (PresentedGroup.mk R ∘ FreeGroup.of) (Subtype.ext rfl)
    · have hbot : e.1.1 = a - 1 := by have := e.2.1; omega
      have htree_u₀ : PresentedGroup.mk R
          (FreeGroup.of (mkSlabEdge (a - 1) D.u₀.1 (le_refl _)
            (by have := natCast_le_maxWeight n D.u₀.1; omega))) = 1 :=
        PresentedGroup.one_of_mem (Or.inl ⟨_, Or.inr ⟨⟨a - 1, le_rfl, by omega⟩, rfl⟩, rfl⟩)
      by_cases hpos : 0 < n e.1.2
      · rw [stepRetractDownFG_of_living D ha hb e hold hpos, map_inv, map_inv,
          mk_incl_pushDownFG D ha hb]
        have he_eq : mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1) e.1.2 (le_refl _)
            (by have := natCast_le_maxWeight n e.1.2; omega) = e := by
          apply Subtype.ext; apply Prod.ext
          · simp only [mkSlabEdge_val]; omega
          · rfl
        rw [map_mul, map_inv, htree_u₀, mul_one, inv_inv, he_eq]
      · rw [stepRetractDownFG_of_dead D ha hb e hold hpos]
        dsimp only
        have hn0 : n e.1.2 = 0 := by omega
        let hd : e.1.2 ∉ livingVerts Γ φ := fun hm ↦ hpos (D.pos_of_living ⟨e.1.2, hm⟩)
        let u_d := D.deadNeighbor e.1.2 hd
        have hadj_d : Γ.Adj u_d.1 e.1.2 := (D.adj_deadNeighbor e.1.2 hd).symm
        simp only [map_mul, map_inv]
        rw [mk_incl_pushDownFG D ha hb (D.pathToBase u_d), slabInclFG_of, slabEdgeIncl_mkSlabEdge]
        simp only [map_mul, map_inv]
        change (_ * PresentedGroup.mk R (FreeGroup.of (mkSlabEdge (a - 1) D.u₀.1 _ _)))⁻¹ * _ *
            (_ * PresentedGroup.mk R (FreeGroup.of (mkSlabEdge (a - 1) D.u₀.1 _ _))) = _
        rw [htree_u₀, mul_one]
        have hsq : PresentedGroup.mk R
            (slabSquareWord (a - 1) u_d.1 e.1.2 (le_refl _)
              (by have := natCast_le_maxWeight n u_d.1; omega)) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨a - 1, u_d.1, e.1.2, _, _, hadj_d, rfl⟩)
        rw [slabSquareWord_def] at hsq
        have he1 : mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1) e.1.2 (le_refl _)
            (by omega) = e := by
          apply Subtype.ext; apply Prod.ext
          · simp only [mkSlabEdge_val]; omega
          · rfl
        have he2 : mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1 + (n e.1.2 : ℤ)) u_d.1
            (by omega) (by have := natCast_le_maxWeight n u_d.1; omega) =
            mkSlabEdge (n := n) (a - 1) u_d.1 (le_refl _)
              (by have := natCast_le_maxWeight n u_d.1; omega) := by
          apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
          · rfl
        rw [he1, he2] at hsq; simp only [map_mul, map_inv] at hsq
        set eu := PresentedGroup.of (mkSlabEdge (n := n) (a := a - 1) (b := b) (a - 1) u_d.1
          (le_refl _) (by have := natCast_le_maxWeight n u_d.1; omega))
        set ed_hi := PresentedGroup.of (mkSlabEdge (n := n) (a := a - 1) (b := b)
          (a - 1 + (n u_d.1 : ℤ)) e.1.2 (by have := D.pos_of_living u_d; omega)
          (by have := natCast_le_maxWeight n u_d.1; omega))
        change eu * ed_hi * eu⁻¹ * (PresentedGroup.of e)⁻¹ = 1 at hsq
        change (eu⁻¹)⁻¹ * ed_hi * eu⁻¹ = PresentedGroup.of e
        calc (eu⁻¹)⁻¹ * ed_hi * eu⁻¹ =
            (eu * ed_hi * eu⁻¹ * (PresentedGroup.of e)⁻¹) * PresentedGroup.of e := by group
          _ = PresentedGroup.of e := by rw [hsq, one_mul]
  exact DFunLike.congr_fun hc w

/-- Transport of a dead-vertex edge `e(a - 1 + n x, d)` along a single edge `x ~ y` in the living
link of `d` inside `PresentedGroup (slabRelators ... a b)`. -/
lemma mk_dead_edge_shift_down_step {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {d : V} (hd0 : n d = 0)
    {x y : livingVerts Γ φ} (hadj : (livingGraph Γ φ).Adj x y)
    (hdx : Γ.Adj d x.1) (hdy : Γ.Adj d y.1) :
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (FreeGroup.of (mkSlabEdge (a - 1 + (n x.1 : ℤ)) d
        (by have := D.pos_of_living x; omega)
        (by have := natCast_le_maxWeight n x.1; omega))) =
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (elbowDownFG D ha hb hadj *
        FreeGroup.of (mkSlabEdge (a - 1 + (n y.1 : ℤ)) d
          (by have := D.pos_of_living y; omega)
          (by have := natCast_le_maxWeight n y.1; omega)) *
        (elbowDownFG D ha hb hadj)⁻¹) := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  have hnd : (n d : ℤ) = 0 := by exact_mod_cast hd0
  have hsq_x : PresentedGroup.mk R
      (slabSquareWord (a - 1 + (n y.1 : ℤ)) x.1 d (by omega) (by omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨_, x.1, d, _, _, hdx.symm, rfl⟩)
  have hsq_y : PresentedGroup.mk R
      (slabSquareWord (a - 1 + (n x.1 : ℤ)) y.1 d (by omega) (by omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨_, y.1, d, _, _, hdy.symm, rfl⟩)
  rw [slabSquareWord_def] at hsq_x hsq_y
  have htop_xy : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n y.1 : ℤ) + (n x.1 : ℤ)) d
      (by omega) (by omega) =
      mkSlabEdge (n := n) (a - 1 + (n x.1 : ℤ) + (n y.1 : ℤ)) d (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  have hx_same : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n y.1 : ℤ) + (n d : ℤ)) x.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (a - 1 + (n y.1 : ℤ)) x.1 (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  have hy_same : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n x.1 : ℤ) + (n d : ℤ)) y.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (a - 1 + (n x.1 : ℤ)) y.1 (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  rw [htop_xy, hx_same] at hsq_x; rw [hy_same] at hsq_y
  rw [elbowDownFG_def]
  simp only [map_mul, map_inv] at hsq_x hsq_y ⊢
  set eyx := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n y.1 : ℤ)) x.1
    (by omega) (by omega))
  set exy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n x.1 : ℤ)) y.1
    (by omega) (by omega))
  set edx := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n x.1 : ℤ)) d
    (by omega) (by omega))
  set edy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n y.1 : ℤ)) d
    (by omega) (by omega))
  set ed_hi := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b)
    (a - 1 + (n x.1 : ℤ) + (n y.1 : ℤ)) d (by omega) (by omega))
  change eyx * ed_hi * eyx⁻¹ * edy⁻¹ = 1 at hsq_x
  change exy * ed_hi * exy⁻¹ * edx⁻¹ = 1 at hsq_y
  change edx = exy * eyx⁻¹ * edy * (exy * eyx⁻¹)⁻¹
  have h1 : ed_hi = eyx⁻¹ * edy * eyx := by
    calc ed_hi = eyx⁻¹ * (eyx * ed_hi * eyx⁻¹ * edy⁻¹) * edy * eyx := by group
      _ = eyx⁻¹ * edy * eyx := by rw [hsq_x, mul_one]
  calc
    edx = (exy * ed_hi * exy⁻¹ * edx⁻¹)⁻¹ * exy * ed_hi * exy⁻¹ := by group
    _ = exy * ed_hi * exy⁻¹ := by rw [hsq_y, inv_one, one_mul]
    _ = exy * eyx⁻¹ * edy * (exy * eyx⁻¹)⁻¹ := by rw [h1]; group

/-- Transport of `e(a - 1 + n u, d)` along a living-link walk from `u` to `v`. -/
lemma exists_dead_edge_shift_down {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {d : V} (hd : d ∉ livingVerts Γ φ)
    (u v : livingVerts Γ φ) (hdu : Γ.Adj d u.1) (hdv : Γ.Adj d v.1) :
    ∃ q : (livingGraph Γ φ).Walk u v,
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (FreeGroup.of (mkSlabEdge (a - 1 + (n u.1 : ℤ)) d
          (by have := D.pos_of_living u; omega)
          (by have := natCast_le_maxWeight n u.1;
              have hd0 : n d = 0 := by
                by_contra hne; exact hd (D.mem_livingVerts_iff_pos.mpr (by omega))
              omega))) =
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushDownFG D ha hb q *
          FreeGroup.of (mkSlabEdge (a - 1 + (n v.1 : ℤ)) d
            (by have := D.pos_of_living v; omega)
            (by have := natCast_le_maxWeight n v.1;
                have hd0 : n d = 0 := by
                  by_contra hne; exact hd (D.mem_livingVerts_iff_pos.mpr (by omega))
                omega)) *
          (pushDownFG D ha hb q)⁻¹) := by
  have hd0 : n d = 0 := by
    by_contra hne; exact hd (D.mem_livingVerts_iff_pos.mpr (by omega))
  obtain ⟨w_lk⟩ := (isOneDominating_iff.mp hdom d hd).1.preconnected ⟨u.1, u.2, hdu⟩ ⟨v.1, v.2, hdv⟩
  let inclLk : Γ.induce {w ∈ livingVerts Γ φ | Γ.Adj d w} →g livingGraph Γ φ :=
    { toFun := fun z ↦ ⟨z.1, z.2.1⟩
      map_rel' := fun hadj ↦ livingGraph_adj.mpr hadj }
  have hwalk : ∀ {x y : {w ∈ livingVerts Γ φ | Γ.Adj d w}}
      (p : (Γ.induce {w ∈ livingVerts Γ φ | Γ.Adj d w}).Walk x y),
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (FreeGroup.of (mkSlabEdge (a - 1 + (n x.1 : ℤ)) d
          (by have h := D.pos_of_living ⟨x.1, x.2.1⟩; dsimp at h; omega)
          (by have := natCast_le_maxWeight n x.1; omega))) =
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushDownFG D ha hb (p.map inclLk) *
          FreeGroup.of (mkSlabEdge (a - 1 + (n y.1 : ℤ)) d
            (by have h := D.pos_of_living ⟨y.1, y.2.1⟩; dsimp at h; omega)
            (by have := natCast_le_maxWeight n y.1; omega)) *
          (pushDownFG D ha hb (p.map inclLk))⁻¹) := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x y z hadj p ih =>
      have hadjL : (livingGraph Γ φ).Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := livingGraph_adj.mpr hadj
      rw [Walk.map_cons, pushDownFG_cons,
        mk_dead_edge_shift_down_step D ha hb hd0 hadjL x.2.2 y.2.2]
      simp only [map_mul, map_inv] at ih ⊢; rw [ih]; group
  exact ⟨w_lk.map inclLk, hwalk w_lk⟩

/-- **Core lower step-retraction soundness**: into any group presentation `PresentedGroup R'` on
`SlabEdge n a b` that contains `slabRelators ... a b` and kills `pushDownFG D ha hb c` for all
closed walks `c` in `livingGraph Γ φ`, `stepRetractDownFG D ha hb` kills every relator in
`slabRelators ... (a - 1) b` (hence also its normal closure). -/
theorem stepRetractDownFG_mem_normalClosure {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {R' : Set (FreeGroup (SlabEdge n a b))}
    (hR_sub : slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb ⊆
      Subgroup.normalClosure R')
    (hR_cyc : ∀ (u : livingVerts Γ φ) (c : (livingGraph Γ φ).Walk u u),
      pushDownFG D ha hb c ∈ Subgroup.normalClosure R')
    {x : FreeGroup (SlabEdge n (a - 1) b)}
    (hx : x ∈ Subgroup.normalClosure
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb)) :
    stepRetractDownFG D ha hb x ∈ Subgroup.normalClosure R' := by
  set R_ab := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb
  have hproj : ∀ {w₁ w₂ : FreeGroup (SlabEdge n a b)},
      PresentedGroup.mk R_ab w₁ = PresentedGroup.mk R_ab w₂ →
      PresentedGroup.mk R' w₁ = PresentedGroup.mk R' w₂ := fun {w₁ w₂} h ↦ by
    have hd : w₁⁻¹ * w₂ ∈ Subgroup.normalClosure R_ab := QuotientGroup.eq.mp h
    exact QuotientGroup.eq.mpr ((Subgroup.normalClosure_le_normal hR_sub) hd)
  have hkill_cyc : ∀ {u : livingVerts Γ φ} (c : (livingGraph Γ φ).Walk u u),
      PresentedGroup.mk R' (pushDownFG D ha hb c) = 1 := fun c ↦
    (QuotientGroup.eq_one_iff _).mpr (hR_cyc _ c)
  suffices hrel : ∀ r ∈ slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b
      (by omega) hb, PresentedGroup.mk R' (stepRetractDownFG D ha hb r) = 1 by
    have hsub : (stepRetractDownFG D ha hb) ''
        slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb ⊆
        Subgroup.normalClosure R' := by
      rintro _ ⟨r, hr, rfl⟩; exact (QuotientGroup.eq_one_iff _).mp (hrel r hr)
    exact (Subgroup.normalClosure_le_normal hsub)
      (Subgroup.comap_normalClosure_image_ge _ (stepRetractDownFG D ha hb) hx)
  intro r hr
  rcases hr with ⟨e, he, rfl⟩ | ⟨m, u, v, hlo, hhi, hadj, rfl⟩
  · rcases he with (⟨e₀, he₀, rfl⟩ | ⟨⟨k, hk1, hk2⟩, rfl⟩) | ⟨⟨k, hk1, hk2⟩, rfl⟩
    · have hold : a ≤ (slabEdgeIncl (by omega : a - 1 ≤ 0) hb e₀).1.1 := le_trans ha e₀.2.1
      rw [stepRetractDownFG_of_old D ha hb _ hold]
      exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inl
        ⟨_, Or.inl (Or.inl ⟨e₀, he₀, Subtype.ext rfl⟩), rfl⟩))
    · have hold : a ≤ k - (n D.u₀.1 : ℤ) := by have := natCast_le_maxWeight n D.u₀.1; omega
      rw [stepRetractDownFG_of_old D ha hb _ (by simpa [mkSlabEdge_val] using hold)]
      exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inl
        ⟨_, Or.inl (Or.inr ⟨⟨k, hk1, hk2⟩, Subtype.ext rfl⟩), rfl⟩))
    · by_cases hka : a ≤ k
      · rw [stepRetractDownFG_of_old D ha hb _ (by simp [mkSlabEdge_val]; omega)]
        exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inl
          ⟨_, Or.inr ⟨⟨k, hka, hk2⟩, Subtype.ext rfl⟩, rfl⟩))
      · have hk_eq : k = a - 1 := by omega
        subst hk_eq
        have hpos : 0 < n D.u₀.1 := D.pos_of_living D.u₀
        rw [stepRetractDownFG_of_living D ha hb _ (by simp [mkSlabEdge_val])
          (by simpa [mkSlabEdge_val] using hpos)]
        have hu_eq : (⟨D.u₀.1, D.mem_livingVerts_iff_pos.mpr hpos⟩ : livingVerts Γ φ) = D.u₀ :=
          Subtype.ext rfl
        change PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase
          ⟨D.u₀.1, D.mem_livingVerts_iff_pos.mpr hpos⟩))⁻¹ = 1
        rw [hu_eq, D.pathToBase_u₀, pushDownFG_nil, inv_one, map_one]
  · by_cases hold_sq : a ≤ m
    · have hsq_eq : stepRetractDownFG D ha hb (slabSquareWord m u v hlo hhi) =
          slabSquareWord m u v hold_sq hhi := by
        rw [← slabInclFG_slabSquareWord (by omega : a - 1 ≤ a) (le_refl b) m u v hold_sq hhi,
          stepRetractDownFG_slabInclFG]
      rw [hsq_eq]
      exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inr ⟨m, u, v, hold_sq, hhi, hadj, rfl⟩))
    · have hm_eq : m = a - 1 := by omega
      have hLD : ∀ {m' : ℤ} {u' v' : V} (hlo' : a - 1 ≤ m')
          (hhi' : m' + (n u' : ℤ) + (n v' : ℤ) ≤ b),
          m' = a - 1 → Γ.Adj u' v' → 0 < n u' → n v' = 0 →
          PresentedGroup.mk R'
            (stepRetractDownFG D ha hb (slabSquareWord m' u' v' hlo' hhi')) = 1 := by
        intro m' u' v' hlo' hhi' hm'_eq hadj' hu_pos hv0
        let uL : livingVerts Γ φ := ⟨u', D.mem_livingVerts_iff_pos.mpr hu_pos⟩
        have hv_dead : v' ∉ livingVerts Γ φ := fun hm ↦ by
          have := D.pos_of_living ⟨v', hm⟩; dsimp at this; omega
        let u_d := D.deadNeighbor v' hv_dead
        obtain ⟨q, hq⟩ := exists_dead_edge_shift_down D hdom ha hb hv_dead uL u_d
          hadj'.symm (D.adj_deadNeighbor v' hv_dead)
        have he1_new : ¬ (a ≤ m') := by omega
        have he2_old : a ≤ m' + (n u' : ℤ) := by omega
        have he3_new : ¬ (a ≤ m' + (n v' : ℤ)) := by omega
        have he4_npos : ¬ (0 < n v') := by omega
        rw [slabSquareWord_def]
        simp only [map_mul, map_inv]
        rw [stepRetractDownFG_of_living D ha hb _ (by simpa [mkSlabEdge_val] using he1_new)
              (by simpa [mkSlabEdge_val] using hu_pos),
            stepRetractDownFG_of_old D ha hb _ (by simpa [mkSlabEdge_val] using he2_old),
            stepRetractDownFG_of_living D ha hb _ (by simpa [mkSlabEdge_val] using he3_new)
              (by simpa [mkSlabEdge_val] using hu_pos),
            stepRetractDownFG_of_dead D ha hb _ (by simpa [mkSlabEdge_val] using he1_new)
              (by simpa [mkSlabEdge_val] using he4_npos)]
        dsimp only
        have he2_eq : mkSlabEdge (n := n) (a := a) (b := b) (m' + (n u' : ℤ)) v' he2_old hhi' =
            mkSlabEdge (n := n) (a - 1 + (n uL.1 : ℤ)) v'
              (by have := D.pos_of_living uL; omega)
              (by have := natCast_le_maxWeight n uL.1; omega) := by
          apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, uL]; omega
          · rfl
        simp only [mkSlabEdge_val]
        rw [he2_eq, hproj hq]; simp only [map_mul, map_inv]
        set pu := PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase uL))
        set pd := PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase u_d))
        set pq := PresentedGroup.mk R' (pushDownFG D ha hb q)
        set ed := PresentedGroup.mk R'
          (FreeGroup.of (mkSlabEdge (n := n) (a - 1 + (n u_d.1 : ℤ)) v'
            (by have := D.pos_of_living u_d; omega)
            (by have := natCast_le_maxWeight n u_d.1; omega)))
        let cyc : (livingGraph Γ φ).Walk uL uL :=
          q.append ((D.pathToBase u_d).append (D.pathToBase uL).reverse)
        have hcyc_one : pq * (pd * pu⁻¹) = 1 := by
          simpa [cyc, pushDownFG_append, pushDownFG_reverse, map_mul, map_inv] using hkill_cyc cyc
        have hpq_eq : pq = pu * pd⁻¹ := by
          calc pq = pq * (pd * pu⁻¹) * (pu * pd⁻¹) := by group
            _ = pu * pd⁻¹ := by rw [hcyc_one, one_mul]
        calc
          pu⁻¹ * (pq * ed * pq⁻¹) * pu⁻¹⁻¹ * (pd⁻¹ * ed * pd)⁻¹
            = pu⁻¹ * (pu * pd⁻¹ * ed * (pu * pd⁻¹)⁻¹) * pu * (pd⁻¹ * ed * pd)⁻¹ := by
                rw [hpq_eq, inv_inv]
          _ = 1 := by group
      by_cases hu_pos : 0 < n u
      · by_cases hv_pos : 0 < n v
        · let uL : livingVerts Γ φ := ⟨u, D.mem_livingVerts_iff_pos.mpr hu_pos⟩
          let vL : livingVerts Γ φ := ⟨v, D.mem_livingVerts_iff_pos.mpr hv_pos⟩
          have hadjL : (livingGraph Γ φ).Adj uL vL := livingGraph_adj.mpr hadj
          have he1_new : ¬ (a ≤ m) := by omega
          have he2_old : a ≤ m + (n u : ℤ) := by omega
          have he3_old : a ≤ m + (n v : ℤ) := by omega
          have he4_new : ¬ (a ≤ m) := by omega
          rw [slabSquareWord_def]
          simp only [map_mul, map_inv]
          rw [stepRetractDownFG_of_living D ha hb _ (by simpa [mkSlabEdge_val] using he1_new)
                (by simpa [mkSlabEdge_val] using hu_pos),
              stepRetractDownFG_of_old D ha hb _ (by simpa [mkSlabEdge_val] using he2_old),
              stepRetractDownFG_of_old D ha hb _ (by simpa [mkSlabEdge_val] using he3_old),
              stepRetractDownFG_of_living D ha hb _ (by simpa [mkSlabEdge_val] using he4_new)
                (by simpa [mkSlabEdge_val] using hv_pos)]
          simp only [map_inv]
          have helb : FreeGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (m + (n u : ℤ)) v
                he2_old hhi) *
              (FreeGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (m + (n v : ℤ)) u he3_old
                (by omega)))⁻¹ =
              elbowDownFG D ha hb hadjL := by
            rw [elbowDownFG_def]
            have h1 : mkSlabEdge (n := n) (a := a) (b := b) (m + (n u : ℤ)) v he2_old hhi =
                mkSlabEdge (n := n) (a - 1 + (n uL.1 : ℤ)) vL.1
                  (by have := D.pos_of_living uL; omega)
                  (by have := natCast_le_maxWeight n uL.1;
                      have := natCast_le_maxWeight n vL.1; omega) := by
              apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, uL]; omega
              · rfl
            have h2 : mkSlabEdge (n := n) (a := a) (b := b) (m + (n v : ℤ)) u he3_old (by omega) =
                mkSlabEdge (n := n) (a - 1 + (n vL.1 : ℤ)) uL.1
                  (by have := D.pos_of_living vL; omega)
                  (by have := natCast_le_maxWeight n uL.1;
                      have := natCast_le_maxWeight n vL.1; omega) := by
              apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, vL]; omega
              · rfl
            rw [h1, h2]
          let cyc : (livingGraph Γ φ).Walk uL uL :=
            (Walk.cons hadjL (D.pathToBase vL)).append (D.pathToBase uL).reverse
          have hcyc := hkill_cyc cyc
          rw [pushDownFG_append, pushDownFG_cons, pushDownFG_reverse, ← helb] at hcyc
          simp only [map_mul, map_inv] at hcyc
          set exy := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (m + (n u : ℤ)) v he2_old hhi))
          set eyx := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (m + (n v : ℤ)) u he3_old
              (by omega)))
          set pu := PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase uL))
          set pv := PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase vL))
          calc
            pu⁻¹ * exy * eyx⁻¹ * pv⁻¹⁻¹
              = pu⁻¹ * (exy * eyx⁻¹ * pv * pu⁻¹) * pu := by group
            _ = 1 := by rw [hcyc, mul_one, inv_mul_cancel]
        · exact hLD hlo hhi hm_eq hadj hu_pos (by omega)
      · by_cases hv_pos : 0 < n v
        · rw [← inv_eq_one, ← map_inv, ← map_inv, inv_slabSquareWord]
          exact hLD hlo (by omega) hm_eq hadj.symm hv_pos (by omega)
        · have hu0 : n u = 0 := by omega
          have hv0 : n v = 0 := by omega
          have hu_dead : u ∉ livingVerts Γ φ := fun hm ↦ hu_pos (D.pos_of_living ⟨u, hm⟩)
          have hv_dead : v ∉ livingVerts Γ φ := fun hm ↦ hv_pos (D.pos_of_living ⟨v, hm⟩)
          obtain ⟨w_common, hw_mem, hwu, hwv⟩ :=
            (isOneDominating_iff.mp hdom u hu_dead).2 v hadj hv_dead
          let wL : livingVerts Γ φ := ⟨w_common, hw_mem⟩
          let u_du := D.deadNeighbor u hu_dead
          let u_dv := D.deadNeighbor v hv_dead
          obtain ⟨qu, hqu⟩ := exists_dead_edge_shift_down D hdom ha hb hu_dead wL u_du
            hwu (D.adj_deadNeighbor u hu_dead)
          obtain ⟨qv, hqv⟩ := exists_dead_edge_shift_down D hdom ha hb hv_dead wL u_dv
            hwv (D.adj_deadNeighbor v hv_dead)
          have hnot_u : ¬ (a ≤ m) := by omega
          have hnot_uv : ¬ (a ≤ m + (n u : ℤ)) := by omega
          have hnot_vu : ¬ (a ≤ m + (n v : ℤ)) := by omega
          rw [slabSquareWord_def]
          simp only [map_mul, map_inv]
          rw [stepRetractDownFG_of_dead D ha hb _ (by simpa [mkSlabEdge_val] using hnot_u)
                (by simpa [mkSlabEdge_val] using hu_pos),
              stepRetractDownFG_of_dead D ha hb _ (by simpa [mkSlabEdge_val] using hnot_uv)
                (by simpa [mkSlabEdge_val] using hv_pos),
              stepRetractDownFG_of_dead D ha hb _ (by simpa [mkSlabEdge_val] using hnot_vu)
                (by simpa [mkSlabEdge_val] using hu_pos),
              stepRetractDownFG_of_dead D ha hb _ (by simpa [mkSlabEdge_val] using hnot_u)
                (by simpa [mkSlabEdge_val] using hv_pos)]
          dsimp only; simp only [map_mul, map_inv]
          let cyc_u : (livingGraph Γ φ).Walk wL wL :=
            qu.append ((D.pathToBase u_du).append (D.pathToBase wL).reverse)
          let cyc_v : (livingGraph Γ φ).Walk wL wL :=
            qv.append ((D.pathToBase u_dv).append (D.pathToBase wL).reverse)
          set pw := PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase wL))
          set pdu := PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase u_du))
          set pdv := PresentedGroup.mk R' (pushDownFG D ha hb (D.pathToBase u_dv))
          set pqu := PresentedGroup.mk R' (pushDownFG D ha hb qu)
          set pqv := PresentedGroup.mk R' (pushDownFG D ha hb qv)
          set edu := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a - 1 + (n u_du.1 : ℤ)) u
              (by have := D.pos_of_living u_du; omega)
              (by have := natCast_le_maxWeight n u_du.1; omega)))
          set edv := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a - 1 + (n u_dv.1 : ℤ)) v
              (by have := D.pos_of_living u_dv; omega)
              (by have := natCast_le_maxWeight n u_dv.1; omega)))
          set ewu := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a - 1 + (n wL.1 : ℤ)) u
              (by have := D.pos_of_living wL; omega)
              (by have := natCast_le_maxWeight n wL.1; omega)))
          set ewv := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a - 1 + (n wL.1 : ℤ)) v
              (by have := D.pos_of_living wL; omega)
              (by have := natCast_le_maxWeight n wL.1; omega)))
          have hqu' : ewu = pqu * edu * pqu⁻¹ := by simpa [map_mul, map_inv] using hproj hqu
          have hqv' : ewv = pqv * edv * pqv⁻¹ := by simpa [map_mul, map_inv] using hproj hqv
          have hcu : pqu * (pdu * pw⁻¹) = 1 := by
            simpa [cyc_u, pushDownFG_append, pushDownFG_reverse, map_mul, map_inv] using
              hkill_cyc cyc_u
          have hcv : pqv * (pdv * pw⁻¹) = 1 := by
            simpa [cyc_v, pushDownFG_append, pushDownFG_reverse, map_mul, map_inv] using
              hkill_cyc cyc_v
          have hpdu_eq : pdu⁻¹ = pw⁻¹ * pqu := by
            calc pdu⁻¹ = pw⁻¹ * (pqu * (pdu * pw⁻¹))⁻¹ * pqu := by group
              _ = pw⁻¹ * pqu := by rw [hcu, inv_one, mul_one]
          have hpdv_eq : pdv⁻¹ = pw⁻¹ * pqv := by
            calc pdv⁻¹ = pw⁻¹ * (pqv * (pdv * pw⁻¹))⁻¹ * pqv := by group
              _ = pw⁻¹ * pqv := by rw [hcv, inv_one, mul_one]
          have hconj_u : pdu⁻¹ * edu * pdu = pw⁻¹ * ewu * pw := by
            have hpdu2 : pdu = pqu⁻¹ * pw := by
              calc pdu = (pdu⁻¹)⁻¹ := by group
                _ = (pw⁻¹ * pqu)⁻¹ := by rw [hpdu_eq]
                _ = pqu⁻¹ * pw := by group
            rw [hpdu_eq, hpdu2, hqu']; group
          have hconj_v : pdv⁻¹ * edv * pdv = pw⁻¹ * ewv * pw := by
            have hpdv2 : pdv = pqv⁻¹ * pw := by
              calc pdv = (pdv⁻¹)⁻¹ := by group
                _ = (pw⁻¹ * pqv)⁻¹ := by rw [hpdv_eq]
                _ = pqv⁻¹ * pw := by group
            rw [hpdv_eq, hpdv2, hqv']; group
          have hsq_w : PresentedGroup.mk R'
              (slabSquareWord (a - 1 + (n wL.1 : ℤ)) u v
                (by have := D.pos_of_living wL; omega)
                (by have := natCast_le_maxWeight n wL.1; omega)) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inr ⟨_, u, v, _, _, hadj, rfl⟩))
          rw [slabSquareWord_def] at hsq_w
          have hw1 : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n wL.1 : ℤ) + (n u : ℤ)) v
              (by have := D.pos_of_living wL; omega)
              (by have := natCast_le_maxWeight n wL.1; omega) =
              mkSlabEdge (n := n) (a - 1 + (n wL.1 : ℤ)) v
                (by have := D.pos_of_living wL; omega)
                (by have := natCast_le_maxWeight n wL.1; omega) := by
            apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
            · rfl
          have hw2 : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n wL.1 : ℤ) + (n v : ℤ)) u
              (by have := D.pos_of_living wL; omega)
              (by have := natCast_le_maxWeight n wL.1; omega) =
              mkSlabEdge (n := n) (a - 1 + (n wL.1 : ℤ)) u
                (by have := D.pos_of_living wL; omega)
                (by have := natCast_le_maxWeight n wL.1; omega) := by
            apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
            · rfl
          rw [hw1, hw2] at hsq_w; simp only [map_mul, map_inv] at hsq_w
          change ewu * ewv * ewu⁻¹ * ewv⁻¹ = 1 at hsq_w
          change (pdu⁻¹ * edu * pdu) * (pdv⁻¹ * edv * pdv) *
            (pdu⁻¹ * edu * pdu)⁻¹ * (pdv⁻¹ * edv * pdv)⁻¹ = 1
          rw [hconj_u, hconj_v]
          calc
            (pw⁻¹ * ewu * pw) * (pw⁻¹ * ewv * pw) *
                (pw⁻¹ * ewu * pw)⁻¹ * (pw⁻¹ * ewv * pw)⁻¹
              = pw⁻¹ * (ewu * ewv * ewu⁻¹ * ewv⁻¹) * pw := by group
            _ = 1 := by rw [hsq_w, mul_one, inv_mul_cancel]

end StepSoundness

/-! ### 3. Three-square cube triangle collapse under simple connectedness -/

section TriangleCollapse

variable {V : Type*} [Fintype V]

/-- Three-square cube collapse for `pushUpFG` around any $3$-cycle `x ~ y ~ z ~ x` in
`livingGraph Γ φ`. -/
lemma mk_pushUpFG_triangle {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y z : livingVerts Γ φ}
    (hxy : (livingGraph Γ φ).Adj x y) (hyz : (livingGraph Γ φ).Adj y z)
    (hzx : (livingGraph Γ φ).Adj z x) :
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (pushUpFG D ha hb (.cons hxy (.cons hyz (.cons hzx .nil)))) = 1 := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y; have hz1 := D.pos_of_living z
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  have hzM := natCast_le_maxWeight n z.1
  let c := b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ) - (n z.1 : ℤ)
  have hsq1 : PresentedGroup.mk R
      (slabSquareWord c x.1 y.1 (by dsimp [c]; omega) (by dsimp [c]; omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨c, x.1, y.1, _, _, livingGraph_adj.mp hxy, rfl⟩)
  have hsq2 : PresentedGroup.mk R
      (slabSquareWord c y.1 z.1 (by dsimp [c]; omega) (by dsimp [c]; omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨c, y.1, z.1, _, _, livingGraph_adj.mp hyz, rfl⟩)
  have hsq3 : PresentedGroup.mk R
      (slabSquareWord c z.1 x.1 (by dsimp [c]; omega) (by dsimp [c]; omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨c, z.1, x.1, _, _, livingGraph_adj.mp hzx, rfl⟩)
  rw [slabSquareWord_def] at hsq1 hsq2 hsq3
  simp only [map_mul, map_inv] at hsq1 hsq2 hsq3
  simp only [pushUpFG_cons, pushUpFG_nil, mul_one, elbowUpFG_def, map_mul, map_inv]
  set X0 := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) c x.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Y0 := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) c y.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Z0 := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) c z.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Xy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (c + (n y.1 : ℤ)) x.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Xz := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (c + (n z.1 : ℤ)) x.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Yx := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (c + (n x.1 : ℤ)) y.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Yz := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (c + (n z.1 : ℤ)) y.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Zx := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (c + (n x.1 : ℤ)) z.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  set Zy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (c + (n y.1 : ℤ)) z.1
    (by dsimp [c]; omega) (by dsimp [c]; omega))
  have hyz_eq : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) y.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (c + (n z.1 : ℤ)) y.1 (by dsimp [c]; omega) (by dsimp [c]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, c]; omega
    · rfl
  have hxz_eq : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) x.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (c + (n z.1 : ℤ)) x.1 (by dsimp [c]; omega) (by dsimp [c]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, c]; omega
    · rfl
  have hzx_eq : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n y.1 : ℤ) - (n z.1 : ℤ)) z.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (c + (n x.1 : ℤ)) z.1 (by dsimp [c]; omega) (by dsimp [c]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, c]; omega
    · rfl
  have hyx_eq : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n y.1 : ℤ) - (n z.1 : ℤ)) y.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (c + (n x.1 : ℤ)) y.1 (by dsimp [c]; omega) (by dsimp [c]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, c]; omega
    · rfl
  have hxy_eq : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n z.1 : ℤ) - (n x.1 : ℤ)) x.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (c + (n y.1 : ℤ)) x.1 (by dsimp [c]; omega) (by dsimp [c]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, c]; omega
    · rfl
  have hzy_eq : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n z.1 : ℤ) - (n x.1 : ℤ)) z.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (c + (n y.1 : ℤ)) z.1 (by dsimp [c]; omega) (by dsimp [c]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, c]; omega
    · rfl
  rw [hyz_eq, hxz_eq, hzx_eq, hyx_eq, hxy_eq, hzy_eq]
  change X0 * Yx * Xy⁻¹ * Y0⁻¹ = 1 at hsq1
  change Y0 * Zy * Yz⁻¹ * Z0⁻¹ = 1 at hsq2
  change Z0 * Xz * Zx⁻¹ * X0⁻¹ = 1 at hsq3
  change (Yz⁻¹ * Xz) * (Zx⁻¹ * Yx) * (Xy⁻¹ * Zy) = 1
  have h1 : Yx = X0⁻¹ * Y0 * Xy := by
    calc Yx = X0⁻¹ * (X0 * Yx * Xy⁻¹ * Y0⁻¹) * Y0 * Xy := by group
      _ = X0⁻¹ * Y0 * Xy := by rw [hsq1, mul_one]
  have h2 : Xz * Zx⁻¹ = Z0⁻¹ * X0 := by
    calc Xz * Zx⁻¹ = Z0⁻¹ * (Z0 * Xz * Zx⁻¹ * X0⁻¹) * X0 := by group
      _ = Z0⁻¹ * X0 := by rw [hsq3, mul_one]
  calc
    (Yz⁻¹ * Xz) * (Zx⁻¹ * Yx) * (Xy⁻¹ * Zy)
      = Yz⁻¹ * (Xz * Zx⁻¹) * Yx * Xy⁻¹ * Zy := by group
    _ = Yz⁻¹ * (Z0⁻¹ * X0) * (X0⁻¹ * Y0 * Xy) * Xy⁻¹ * Zy := by rw [h2, h1]
    _ = Yz⁻¹ * Z0⁻¹ * (Y0 * Zy * Yz⁻¹ * Z0⁻¹) * Z0 * Yz := by group
    _ = 1 := by rw [hsq2, mul_one]; group

/-- Three-square cube collapse for `pushDownFG` around any $3$-cycle `x ~ y ~ z ~ x` in
`livingGraph Γ φ`. -/
lemma mk_pushDownFG_triangle {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y z : livingVerts Γ φ}
    (hxy : (livingGraph Γ φ).Adj x y) (hyz : (livingGraph Γ φ).Adj y z)
    (hzx : (livingGraph Γ φ).Adj z x) :
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (pushDownFG D ha hb (.cons hxy (.cons hyz (.cons hzx .nil)))) = 1 := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y; have hz1 := D.pos_of_living z
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  have hzM := natCast_le_maxWeight n z.1
  have hsq2 : PresentedGroup.mk R
      (slabSquareWord (a - 1 + (n z.1 : ℤ)) x.1 y.1 (by omega) (by omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨_, x.1, y.1, _, _, livingGraph_adj.mp hxy, rfl⟩)
  have hsq4 : PresentedGroup.mk R
      (slabSquareWord (a - 1 + (n x.1 : ℤ)) y.1 z.1 (by omega) (by omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨_, y.1, z.1, _, _, livingGraph_adj.mp hyz, rfl⟩)
  have hsq6 : PresentedGroup.mk R
      (slabSquareWord (a - 1 + (n y.1 : ℤ)) z.1 x.1 (by omega) (by omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨_, z.1, x.1, _, _, livingGraph_adj.mp hzx, rfl⟩)
  rw [slabSquareWord_def] at hsq2 hsq4 hsq6
  have he_yx : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n z.1 : ℤ) + (n x.1 : ℤ)) y.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (a - 1 + (n x.1 : ℤ) + (n z.1 : ℤ)) y.1 (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  have he_xy : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n z.1 : ℤ) + (n y.1 : ℤ)) x.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (a - 1 + (n y.1 : ℤ) + (n z.1 : ℤ)) x.1 (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  have he_zy : mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n x.1 : ℤ) + (n y.1 : ℤ)) z.1
      (by omega) (by omega) =
      mkSlabEdge (n := n) (a - 1 + (n y.1 : ℤ) + (n x.1 : ℤ)) z.1 (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  rw [he_yx, he_xy] at hsq2; rw [he_zy] at hsq4
  simp only [map_mul, map_inv] at hsq2 hsq4 hsq6
  simp only [pushDownFG_cons, pushDownFG_nil, mul_one, elbowDownFG_def, map_mul, map_inv]
  set Xy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n y.1 : ℤ)) x.1
    (by omega) (by omega))
  set Xz := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n z.1 : ℤ)) x.1
    (by omega) (by omega))
  set Yx := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n x.1 : ℤ)) y.1
    (by omega) (by omega))
  set Yz := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n z.1 : ℤ)) y.1
    (by omega) (by omega))
  set Zx := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n x.1 : ℤ)) z.1
    (by omega) (by omega))
  set Zy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (a - 1 + (n y.1 : ℤ)) z.1
    (by omega) (by omega))
  set Xyz := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b)
    (a - 1 + (n y.1 : ℤ) + (n z.1 : ℤ)) x.1 (by omega) (by omega))
  set Yxz := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b)
    (a - 1 + (n x.1 : ℤ) + (n z.1 : ℤ)) y.1 (by omega) (by omega))
  set Zxy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b)
    (a - 1 + (n y.1 : ℤ) + (n x.1 : ℤ)) z.1 (by omega) (by omega))
  change Xz * Yxz * Xyz⁻¹ * Yz⁻¹ = 1 at hsq2
  change Yx * Zxy * Yxz⁻¹ * Zx⁻¹ = 1 at hsq4
  change Zy * Xyz * Zxy⁻¹ * Xy⁻¹ = 1 at hsq6
  change (Yx * Xy⁻¹) * (Zy * Yz⁻¹) * (Xz * Zx⁻¹) = 1
  have h1 : Yz⁻¹ * Xz = Xyz * Yxz⁻¹ := by
    calc Yz⁻¹ * Xz = Yz⁻¹ * (Xz * Yxz * Xyz⁻¹ * Yz⁻¹)⁻¹ * Xz := by rw [hsq2, inv_one, mul_one]
      _ = Xyz * Yxz⁻¹ := by group
  have h2 : Zx⁻¹ * Yx = Yxz * Zxy⁻¹ := by
    calc Zx⁻¹ * Yx = Zx⁻¹ * (Yx * Zxy * Yxz⁻¹ * Zx⁻¹)⁻¹ * Yx := by rw [hsq4, inv_one, mul_one]
      _ = Yxz * Zxy⁻¹ := by group
  have h3 : Xy⁻¹ * Zy = Zxy * Xyz⁻¹ := by
    calc Xy⁻¹ * Zy = Xy⁻¹ * (Zy * Xyz * Zxy⁻¹ * Xy⁻¹)⁻¹ * Zy := by rw [hsq6, inv_one, mul_one]
      _ = Zxy * Xyz⁻¹ := by group
  calc
    (Yx * Xy⁻¹) * (Zy * Yz⁻¹) * (Xz * Zx⁻¹)
      = Zx * ((Zx⁻¹ * Yx) * (Xy⁻¹ * Zy) * (Yz⁻¹ * Xz)) * Zx⁻¹ := by group
    _ = Zx * ((Yxz * Zxy⁻¹) * (Zxy * Xyz⁻¹) * (Xyz * Yxz⁻¹)) * Zx⁻¹ := by rw [h1, h2, h3]
    _ = 1 := by group

/-- Every cycle of length `≤ 3` in `livingGraph Γ φ` has trivial `pushUpFG` and `pushDownFG` in
`PresentedGroup (slabRelators ... a b)`. -/
lemma mk_push_cycle_le_three {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u : livingVerts Γ φ}
    (c : (livingGraph Γ φ).Walk u u) (hc : c.IsCycle ∧ c.length ≤ 3) :
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (pushUpFG D ha hb c) = 1 ∧
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (pushDownFG D ha hb c) = 1 := by
  have h3 := hc.1.three_le_length
  have hlen : c.length = 3 := by have := hc.2; omega
  match c with
  | .nil => simp at h3
  | .cons h1 .nil => simp at h3
  | .cons h1 (.cons h2 .nil) => simp at h3
  | .cons h1 (.cons h2 (.cons h3' .nil)) =>
    exact ⟨mk_pushUpFG_triangle D ha hb h1 h2 h3', mk_pushDownFG_triangle D ha hb h1 h2 h3'⟩
  | .cons h1 (.cons h2 (.cons h3' (.cons h4 p))) => simp at hlen

/-- When `livingGraph Γ φ` is relatively simply connected with respect to triangles, every closed
walk `c` in `livingGraph Γ φ` has trivial `pushUpFG` in `PresentedGroup (slabRelators ... a b)`. -/
theorem mk_pushUpFG_eq_one_of_isRelSimplyConnected {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3))
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u : livingVerts Γ φ}
    (c : (livingGraph Γ φ).Walk u u) :
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (pushUpFG D ha hb c) = 1 := by
  have hhom : ∀ {x y : livingVerts Γ φ} {w₁ w₂ : (livingGraph Γ φ).Walk x y},
      w₁.RelHomotopic (fun d ↦ d.IsCycle ∧ d.length ≤ 3) w₂ →
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushUpFG D ha hb w₁) =
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushUpFG D ha hb w₂) := by
    intro x y w₁ w₂ h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cancel_backtrack p hadj q =>
      rw [pushUpFG_append, pushUpFG_cons, pushUpFG_cons, elbowUpFG_symm D ha hb hadj,
        map_mul, map_mul, map_mul, map_inv, pushUpFG_append, map_mul]
      group
    | cell p hc q =>
      simp only [pushUpFG_append, map_mul, (mk_push_cycle_le_three D ha hb _ hc).1, one_mul]
  simpa using hhom (hsimp.relHomotopic_nil c)

/-- When `livingGraph Γ φ` is relatively simply connected with respect to triangles, every closed
walk `c` in `livingGraph Γ φ` has trivial `pushDownFG` in
`PresentedGroup (slabRelators ... a b)`. -/
theorem mk_pushDownFG_eq_one_of_isRelSimplyConnected {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3))
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u : livingVerts Γ φ}
    (c : (livingGraph Γ φ).Walk u u) :
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (pushDownFG D ha hb c) = 1 := by
  have hhom : ∀ {x y : livingVerts Γ φ} {w₁ w₂ : (livingGraph Γ φ).Walk x y},
      w₁.RelHomotopic (fun d ↦ d.IsCycle ∧ d.length ≤ 3) w₂ →
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushDownFG D ha hb w₁) =
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushDownFG D ha hb w₂) := by
    intro x y w₁ w₂ h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cancel_backtrack p hadj q =>
      rw [pushDownFG_append, pushDownFG_cons, pushDownFG_cons, elbowDownFG_symm D ha hb hadj,
        map_mul, map_mul, map_mul, map_inv, pushDownFG_append, map_mul]
      group
    | cell p hc q =>
      simp only [pushDownFG_append, map_mul, (mk_push_cycle_le_three D ha hb _ hc).2, one_mul]
  simpa using hhom (hsimp.relHomotopic_nil c)

end TriangleCollapse

/-! ### 4. Main presentation isomorphisms and finite presentability -/

section MainPresentations

variable {V : Type*} [Fintype V]

/-- Every closed-walk push word `pushUpFG` vanishes in `PresentedGroup (infRelators ...)`. -/
lemma mk_infRelators_pushUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u : livingVerts Γ φ}
    (c : (livingGraph Γ φ).Walk u u) :
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
      (slabToInfFG (pushUpFG D ha hb c)) = 1 := by
  set R_inf := infRelators Γ D.tree D.u₀.1
  set R_up := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega)
  have hproj : ∀ z : FreeGroup (SlabEdge n a (b + 1)),
      PresentedGroup.mk R_up z = 1 → PresentedGroup.mk R_inf (slabToInfFG z) = 1 := fun z hz ↦ by
    have hmem : z ∈ Subgroup.normalClosure R_up := (QuotientGroup.eq_one_iff _).mp hz
    have hsub : slabToInfFG '' R_up ⊆ Subgroup.normalClosure R_inf := by
      rintro _ ⟨r, hr, rfl⟩
      exact Subgroup.subset_normalClosure
        (slabToInfFG_mem_infRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) ha (by omega) hr)
    exact (QuotientGroup.eq_one_iff _).mpr ((Subgroup.normalClosure_le_normal hsub)
      (Subgroup.comap_normalClosure_image_ge R_up slabToInfFG hmem))
  have htel := mk_incl_pushUpFG D ha hb c
  rw [map_mul, map_inv, mul_inv_cancel] at htel
  rw [← slabToInfFG_slabInclFG (le_refl a) (by omega : b ≤ b + 1)]
  exact hproj _ htel

/-- Every closed-walk push word `pushDownFG` vanishes in `PresentedGroup (infRelators ...)`. -/
lemma mk_infRelators_pushDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u : livingVerts Γ φ}
    (c : (livingGraph Γ φ).Walk u u) :
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
      (slabToInfFG (pushDownFG D ha hb c)) = 1 := by
  set R_inf := infRelators Γ D.tree D.u₀.1
  set R_dn := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb
  have hproj : ∀ z : FreeGroup (SlabEdge n (a - 1) b),
      PresentedGroup.mk R_dn z = 1 → PresentedGroup.mk R_inf (slabToInfFG z) = 1 := fun z hz ↦ by
    have hmem : z ∈ Subgroup.normalClosure R_dn := (QuotientGroup.eq_one_iff _).mp hz
    have hsub : slabToInfFG '' R_dn ⊆ Subgroup.normalClosure R_inf := by
      rintro _ ⟨r, hr, rfl⟩
      exact Subgroup.subset_normalClosure
        (slabToInfFG_mem_infRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (by omega) hb hr)
    exact (QuotientGroup.eq_one_iff _).mpr ((Subgroup.normalClosure_le_normal hsub)
      (Subgroup.comap_normalClosure_image_ge R_dn slabToInfFG hmem))
  have htel := mk_incl_pushDownFG D ha hb c
  rw [map_mul, map_inv, inv_mul_cancel] at htel
  rw [← slabToInfFG_slabInclFG (by omega : a - 1 ≤ a) (le_refl b)]
  exact hproj _ htel

/-- `slabToInfFG` preserves `PresentedGroup.mk (infRelators ...)` under `stepRetractUpFG`. -/
lemma mk_infRelators_stepRetractUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (w : FreeGroup (SlabEdge n a (b + 1))) :
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
      (slabToInfFG (stepRetractUpFG D ha hb w)) =
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG w) := by
  set R_inf := infRelators Γ D.tree D.u₀.1
  set R_up := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega)
  have h := mk_incl_stepRetractUpFG D ha hb w
  have hmem : (slabInclFG (le_refl a) (by omega) (stepRetractUpFG D ha hb w))⁻¹ * w ∈
      Subgroup.normalClosure R_up := QuotientGroup.eq.mp h
  have hsub : slabToInfFG '' R_up ⊆ Subgroup.normalClosure R_inf := by
    rintro _ ⟨r, hr, rfl⟩
    exact Subgroup.subset_normalClosure
      (slabToInfFG_mem_infRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) ha (by omega) hr)
  have hmem' := (Subgroup.normalClosure_le_normal hsub)
    (Subgroup.comap_normalClosure_image_ge R_up slabToInfFG hmem)
  rw [map_mul, map_inv, slabToInfFG_slabInclFG] at hmem'
  exact QuotientGroup.eq.mpr hmem'

/-- `slabToInfFG` preserves `PresentedGroup.mk (infRelators ...)` under `stepRetractDownFG`. -/
lemma mk_infRelators_stepRetractDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (w : FreeGroup (SlabEdge n (a - 1) b)) :
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
      (slabToInfFG (stepRetractDownFG D ha hb w)) =
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG w) := by
  set R_inf := infRelators Γ D.tree D.u₀.1
  set R_dn := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (a - 1) b (by omega) hb
  have h := mk_incl_stepRetractDownFG D ha hb w
  have hmem : (slabInclFG (by omega) (le_refl b) (stepRetractDownFG D ha hb w))⁻¹ * w ∈
      Subgroup.normalClosure R_dn := QuotientGroup.eq.mp h
  have hsub : slabToInfFG '' R_dn ⊆ Subgroup.normalClosure R_inf := by
    rintro _ ⟨r, hr, rfl⟩
    exact Subgroup.subset_normalClosure
      (slabToInfFG_mem_infRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) (by omega) hb hr)
  have hmem' := (Subgroup.normalClosure_le_normal hsub)
    (Subgroup.comap_normalClosure_image_ge R_dn slabToInfFG hmem)
  rw [map_mul, map_inv, slabToInfFG_slabInclFG] at hmem'
  exact QuotientGroup.eq.mpr hmem'

/-- `slabToInfFG` preserves `PresentedGroup.mk (infRelators ...)` under `slabRetractUpFromFG`. -/
lemma mk_infRelators_slabRetractUpFromFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (a : ℤ) (ha : a ≤ 0) (k : ℕ)
    (z : FreeGroup (SlabEdge n a (3 * (maxWeight n : ℤ) + k))) :
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
      (slabToInfFG (slabRetractUpFromFG D a ha k z)) =
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG z) := by
  induction k with
  | zero => rw [slabRetractUpFromFG_zero, slabToInfFG_slabInclFG]
  | succ k ih =>
    rw [slabRetractUpFromFG_succ, ih, mk_infRelators_stepRetractUpFG, slabToInfFG_slabInclFG]

/-- `slabToInfFG` preserves `PresentedGroup.mk (infRelators ...)` under `slabRetractDownFG`. -/
lemma mk_infRelators_slabRetractDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k : ℕ) (z : FreeGroup (SlabEdge n (-(k : ℤ)) (3 * (maxWeight n : ℤ)))) :
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
      (slabToInfFG (slabRetractDownFG D k z)) =
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG z) := by
  induction k with
  | zero => rw [slabRetractDownFG_zero, slabToInfFG_slabInclFG]
  | succ k ih =>
    rw [slabRetractDownFG_succ, ih, mk_infRelators_stepRetractDownFG, slabToInfFG_slabInclFG]

/-- `slabToInfFG` preserves `PresentedGroup.mk (infRelators ...)` under `slabRetractFG`. -/
lemma mk_infRelators_slabRetractFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k₁ k₂ : ℕ) (w : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂))) :
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
      (slabToInfFG (slabRetractFG D k₁ k₂ w)) =
    PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG w) := by
  rw [slabRetractFG_apply, mk_infRelators_slabRetractDownFG, mk_infRelators_slabRetractUpFromFG]

/-- Normal subgroup pullback along a group homomorphism equals its own normal closure. -/
lemma normalClosure_comap {G H : Type*} [Group G] [Group H]
    (f : G →* H) (N : Subgroup H) [N.Normal] :
    Subgroup.normalClosure ((N.comap f : Subgroup G) : Set G) = N.comap f := by
  have hnorm : (N.comap f).Normal :=
    ⟨fun x hx g ↦ by
      simp only [Subgroup.mem_comap, map_mul, map_inv] at hx ⊢
      exact ‹N.Normal›.conj_mem (f x) hx (f g)⟩
  exact le_antisymm (@Subgroup.normalClosure_le_normal _ _ _ (N.comap f) hnorm fun _ hx ↦ hx)
    (fun _ hx ↦ Subgroup.subset_normalClosure hx)

/-- Iterated soundness of `slabRetractFG`: every element in
`Subgroup.normalClosure (slabRelators ... (-k₁) (3 * M + k₂))` retracts into
`Subgroup.normalClosure (slabCycleRelators D)`. -/
lemma slabRetractFG_mem_normalClosure_cycle {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) (k₁ k₂ : ℕ)
    {x : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂))}
    (hx : x ∈ Subgroup.normalClosure
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
        (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂) (by omega) (by omega))) :
    slabRetractFG D k₁ k₂ x ∈ Subgroup.normalClosure (slabCycleRelators D) := by
  let N_cyc := Subgroup.normalClosure (slabCycleRelators D)
  have hdn : ∀ (l : ℕ) {z : FreeGroup (SlabEdge n (-(l : ℤ)) (3 * (maxWeight n : ℤ)))},
      z ∈ Subgroup.normalClosure
        (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
          (-(l : ℤ)) (3 * (maxWeight n : ℤ)) (by omega) (le_refl _)) →
      slabRetractDownFG D l z ∈ N_cyc := by
    intro l; induction l with
    | zero =>
      intro z hz
      rw [slabRetractDownFG_zero]
      have hsub : (slabInclFG (n := n) (by omega) (le_refl _)) ''
          slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
            (-(0 : ℕ) : ℤ) (3 * (maxWeight n : ℤ)) (by omega) (le_refl _) ⊆
          slabCycleRelators D := by
        rintro _ ⟨r, hr, rfl⟩
        exact Or.inl (Or.inl (slabInclFG_mem_slabRelators Γ D.tree D.u₀.1
          (D.pos_of_living D.u₀) (by omega) (le_refl _) (by omega) (le_refl _) hr))
      exact Subgroup.normalClosure_mono hsub
        (Subgroup.comap_normalClosure_image_ge _ (slabInclFG (by omega) (le_refl _)) hz)
    | succ l ih =>
      intro z hz
      rw [slabRetractDownFG_succ]
      let R' : Subgroup (FreeGroup (SlabEdge n (-(l : ℤ)) (3 * (maxWeight n : ℤ)))) :=
        N_cyc.comap (slabRetractDownFG D l)
      have hnorm_eq : Subgroup.normalClosure (R' : Set _) = R' :=
        normalClosure_comap (slabRetractDownFG D l) N_cyc
      have hz1 : slabInclFG (by omega : -(l : ℤ) - 1 ≤ -((l + 1 : ℕ) : ℤ)) (le_refl _) z ∈
          Subgroup.normalClosure
            (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              (-(l : ℤ) - 1) (3 * (maxWeight n : ℤ)) (by omega) (le_refl _)) :=
        slabInclFG_mem_normalClosure_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
          (by omega) (le_refl _) (by omega) (le_refl _) hz
      have hstep := stepRetractDownFG_mem_normalClosure D hdom (by omega) (le_refl _)
        (R' := (R' : Set _))
        (fun r hr ↦ by rw [hnorm_eq]; exact ih (Subgroup.subset_normalClosure hr))
        (fun u c ↦ by
          rw [hnorm_eq]; exact Subgroup.subset_normalClosure (Or.inr ⟨l, u, c, rfl⟩))
        hz1
      rw [hnorm_eq] at hstep; exact hstep
  have hup : ∀ (k : ℕ) {z : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k))},
      z ∈ Subgroup.normalClosure
        (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
          (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k) (by omega) (by omega)) →
      slabRetractFG D k₁ k z ∈ N_cyc := by
    intro k; induction k with
    | zero =>
      intro z hz
      rw [slabRetractFG_apply, slabRetractUpFromFG_zero]
      apply hdn k₁
      exact slabInclFG_mem_normalClosure_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
        (by omega) (by omega) (le_refl _) (by omega) hz
    | succ k ih =>
      intro z hz
      rw [slabRetractFG_apply, slabRetractUpFromFG_succ]
      let R' : Subgroup (FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k))) :=
        N_cyc.comap ((slabRetractDownFG D k₁).comp (slabRetractUpFromFG D (-(k₁ : ℤ)) (by omega) k))
      have hnorm_eq : Subgroup.normalClosure (R' : Set _) = R' :=
        normalClosure_comap _ N_cyc
      have hz1 : slabInclFG (le_refl (-(k₁ : ℤ)))
          (by omega : 3 * (maxWeight n : ℤ) + (k + 1 : ℕ) ≤ 3 * (maxWeight n : ℤ) + k + 1) z ∈
          Subgroup.normalClosure
            (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k + 1) (by omega) (by omega)) :=
        slabInclFG_mem_normalClosure_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
          (by omega) (by omega) (le_refl _) (by omega) hz
      have hstep := stepRetractUpFG_mem_normalClosure D hdom (by omega) (by omega)
        (R' := (R' : Set _))
        (fun r hr ↦ by rw [hnorm_eq]; exact ih (Subgroup.subset_normalClosure hr))
        (fun u c ↦ by
          rw [hnorm_eq]
          change slabRetractDownFG D k₁
            (slabRetractUpFromFG D (-(k₁ : ℤ)) (by omega) k
              (pushUpFG D (a := -(k₁ : ℤ)) (b := 3 * (maxWeight n : ℤ) + k)
                (by omega) (by omega) c)) ∈ N_cyc
          have hpush_eq : pushUpFG D (a := -(k₁ : ℤ)) (b := 3 * (maxWeight n : ℤ) + k)
              (by omega) (by omega) c =
              slabInclFG (by omega : -(k₁ : ℤ) ≤ 0) (le_refl _)
                (pushUpFG D (a := 0) (b := 3 * (maxWeight n : ℤ) + k) (le_refl 0) (by omega) c) :=
            (slabInclFG_pushUpFG D (le_refl 0) (by omega) (by omega) c).symm
          rw [hpush_eq, ← slabInclFG_slabRetractUpFromFG D (le_refl 0) (by omega) k,
            slabRetractDownFG_slabInclFG]
          exact Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨k, u, c, rfl⟩)))
        hz1
      rw [hnorm_eq] at hstep; exact hstep
  exact hup k₂ hx

/-- **Cycle-relator slab presentation equivalence**: when `φ` is surjective with nonnegative
weights `n : V → ℕ`, `(livingGraph Γ φ).Connected`, and `IsOneDominating Γ (livingVerts Γ φ)`,
`PresentedGroup (slabCycleRelators D)` is canonically isomorphic to `φ.ker`. -/
noncomputable def slabCyclePresentationEquiv {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) (hdom : IsOneDominating Γ (livingVerts Γ φ)) :
    PresentedGroup (slabCycleRelators D) ≃* φ.ker := by
  have hkill_cyc : ∀ r ∈ slabCycleRelators D,
      PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG r) = 1 := by
    intro r hr
    rcases hr with (hr_fin | ⟨k, u, c, rfl⟩) | ⟨k, u, c, rfl⟩
    · exact PresentedGroup.one_of_mem
        (slabToInfFG_mem_infRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
          (le_refl 0) (le_refl _) hr_fin)
    · rw [slabRetractUpFG_def, mk_infRelators_slabRetractUpFromFG, mk_infRelators_pushUpFG]
    · rw [mk_infRelators_slabRetractDownFG, mk_infRelators_pushDownFG]
  let fToInf : SlabEdge n 0 (3 * (maxWeight n : ℤ)) →
      PresentedGroup (infRelators Γ D.tree D.u₀.1) :=
    fun e ↦ PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG (FreeGroup.of e))
  have hlift_toInf : ∀ w : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ))),
      FreeGroup.lift fToInf w =
        PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG w) := by
    intro w
    have hc : FreeGroup.lift fToInf =
        (PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)).comp slabToInfFG := by
      apply FreeGroup.ext_hom; intro e; simp [fToInf]
    exact DFunLike.congr_fun hc w
  let toInf : PresentedGroup (slabCycleRelators D) →*
      PresentedGroup (infRelators Γ D.tree D.u₀.1) :=
    PresentedGroup.toGroup (f := fToInf) fun r hr ↦ by rw [hlift_toInf]; exact hkill_cyc r hr
  have htoInf_mk : ∀ w : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ))),
      toInf (PresentedGroup.mk (slabCycleRelators D) w) =
        PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG w) := by
    intro w
    have hc : toInf.comp (PresentedGroup.mk (slabCycleRelators D)) =
        (PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)).comp slabToInfFG := by
      apply FreeGroup.ext_hom; intro e
      change toInf (PresentedGroup.of e) =
        PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (slabToInfFG (FreeGroup.of e))
      dsimp [toInf]
      rw [PresentedGroup.toGroup.of]
    exact DFunLike.congr_fun hc w
  let genToSlab : ℤ × V → PresentedGroup (slabCycleRelators D) := fun p ↦
    let k₁ : ℕ := (-p.1).toNat
    let k₂ : ℕ := (p.1 + (n p.2 : ℤ) - 3 * (maxWeight n : ℤ)).toNat
    PresentedGroup.mk (slabCycleRelators D)
      (slabRetractFG D k₁ k₂
        (FreeGroup.of (mkSlabEdge p.1 p.2 (by dsimp [k₁]; omega) (by dsimp [k₂]; omega))))
  have hgen_independent : ∀ (k₁ k₂ l₁ l₂ : ℕ) (p : ℤ × V)
      (hlo1 : -(k₁ : ℤ) ≤ p.1) (hhi1 : p.1 + (n p.2 : ℤ) ≤ 3 * (maxWeight n : ℤ) + k₂)
      (hlo2 : -(l₁ : ℤ) ≤ p.1) (hhi2 : p.1 + (n p.2 : ℤ) ≤ 3 * (maxWeight n : ℤ) + l₂),
      PresentedGroup.mk (slabCycleRelators D)
        (slabRetractFG D k₁ k₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo1 hhi1))) =
      PresentedGroup.mk (slabCycleRelators D)
        (slabRetractFG D l₁ l₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo2 hhi2))) := by
    intro k₁ k₂ l₁ l₂ p hlo1 hhi1 hlo2 hhi2
    have hinf_eq : PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
        (slabToInfFG (slabRetractFG D k₁ k₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo1 hhi1)))) =
      PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)
        (slabToInfFG (slabRetractFG D l₁ l₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo2 hhi2)))) := by
      rw [mk_infRelators_slabRetractFG, mk_infRelators_slabRetractFG, slabToInfFG_of,
        slabToInfFG_of, mkSlabEdge_val, mkSlabEdge_val]
    have hmem_inf :
        (slabToInfFG (slabRetractFG D k₁ k₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo1 hhi1))))⁻¹ *
        slabToInfFG (slabRetractFG D l₁ l₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo2 hhi2))) ∈
        Subgroup.normalClosure (infRelators Γ D.tree D.u₀.1) := QuotientGroup.eq.mp hinf_eq
    obtain ⟨m₁, m₂, x₀, hx₀, hx₀_eq⟩ :=
      exists_slab_normalClosure_of_mem_inf_normalClosure Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
        hmem_inf
    have hret := slabRetractFG_mem_normalClosure_cycle D hdom m₁ m₂ hx₀
    have hbase_eq : slabToInfFG (slabInclFG (a' := -(m₁ : ℤ)) (b' := 3 * (maxWeight n : ℤ) + m₂)
        (by omega) (by omega)
        ((slabRetractFG D k₁ k₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo1 hhi1)))⁻¹ *
          slabRetractFG D l₁ l₂ (FreeGroup.of (mkSlabEdge p.1 p.2 hlo2 hhi2)))) =
        slabToInfFG x₀ := by
      rw [slabToInfFG_slabInclFG, map_mul, map_inv, hx₀_eq]
    have hleft_inv : ∀ w : FreeGroup (SlabEdge n (-(m₁ : ℤ)) (3 * (maxWeight n : ℤ) + m₂)),
        FreeGroup.lift (fun q : ℤ × V ↦
          if h : -(m₁ : ℤ) ≤ q.1 ∧ q.1 + (n q.2 : ℤ) ≤ 3 * (maxWeight n : ℤ) + m₂
          then FreeGroup.of (⟨q, h⟩ : SlabEdge n (-(m₁ : ℤ)) (3 * (maxWeight n : ℤ) + m₂))
          else 1) (slabToInfFG w) = w := by
      intro w
      have hc : (FreeGroup.lift fun q : ℤ × V ↦
          if h : -(m₁ : ℤ) ≤ q.1 ∧ q.1 + (n q.2 : ℤ) ≤ 3 * (maxWeight n : ℤ) + m₂
          then FreeGroup.of (⟨q, h⟩ : SlabEdge n (-(m₁ : ℤ)) (3 * (maxWeight n : ℤ) + m₂))
          else 1).comp slabToInfFG = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro e
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, slabToInfFG_of,
          FreeGroup.lift_apply_of]
        rw [dite_eq_left e.2]
      exact DFunLike.congr_fun hc w
    have hinj : Function.Injective (slabToInfFG (n := n) (a := -(m₁ : ℤ))
        (b := 3 * (maxWeight n : ℤ) + m₂)) := fun w₁ w₂ h ↦ by
      rw [← hleft_inv w₁, ← hleft_inv w₂, h]
    have hret_eq := congrArg (slabRetractFG D m₁ m₂) (hinj hbase_eq)
    rw [slabRetractFG_slabInclFG_base] at hret_eq
    rw [← hret_eq] at hret
    exact QuotientGroup.eq.mpr hret
  have hlift_slab : ∀ (k₁ k₂ : ℕ)
      (z : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂))),
      FreeGroup.lift genToSlab (slabToInfFG z) =
        PresentedGroup.mk (slabCycleRelators D) (slabRetractFG D k₁ k₂ z) := by
    intro k₁ k₂ z
    have hc : (FreeGroup.lift genToSlab).comp slabToInfFG =
        (PresentedGroup.mk (slabCycleRelators D)).comp (slabRetractFG D k₁ k₂) := by
      apply FreeGroup.ext_hom; intro e
      simp only [MonoidHom.comp_apply, slabToInfFG_of, FreeGroup.lift_apply_of]
      dsimp [genToSlab]
      exact hgen_independent _ _ k₁ k₂ e.1 _ _ e.2.1 e.2.2
    exact DFunLike.congr_fun hc z
  let fromInf : PresentedGroup (infRelators Γ D.tree D.u₀.1) →*
      PresentedGroup (slabCycleRelators D) :=
    PresentedGroup.toGroup (f := genToSlab) fun r hr ↦ by
      obtain ⟨k₁, k₂, r₀, hr₀, rfl⟩ :=
        exists_slabRelator_of_mem_infRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) hr
      rw [hlift_slab]
      exact (QuotientGroup.eq_one_iff _).mpr
        (slabRetractFG_mem_normalClosure_cycle D hdom k₁ k₂ (Subgroup.subset_normalClosure hr₀))
  have hfromInf_mk : ∀ g : FreeGroup (ℤ × V),
      fromInf (PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) g) = FreeGroup.lift genToSlab g := by
    intro g
    have hc : fromInf.comp (PresentedGroup.mk (infRelators Γ D.tree D.u₀.1)) =
        FreeGroup.lift genToSlab := by
      apply FreeGroup.ext_hom; intro p
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      change fromInf (PresentedGroup.of p) = genToSlab p
      dsimp [fromInf]
      rw [PresentedGroup.toGroup.of]
    exact DFunLike.congr_fun hc g
  let equivInf : PresentedGroup (slabCycleRelators D) ≃*
      PresentedGroup (infRelators Γ D.tree D.u₀.1) :=
    MonoidHom.toMulEquiv toInf fromInf
      (by
        apply PresentedGroup.ext; intro e
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        change fromInf (toInf (PresentedGroup.mk (slabCycleRelators D) (FreeGroup.of e))) =
          PresentedGroup.mk (slabCycleRelators D) (FreeGroup.of e)
        rw [htoInf_mk, hfromInf_mk]
        rw [← slabToInfFG_slabInclFG (a := 0) (b := 3 * (maxWeight n : ℤ))
          (a' := -(0 : ℕ)) (b' := 3 * (maxWeight n : ℤ) + (0 : ℕ)) (by omega) (by omega),
          hlift_slab, slabRetractFG_slabInclFG_base])
      (by
        apply PresentedGroup.ext; intro p
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        change toInf (fromInf (PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (FreeGroup.of p))) =
          PresentedGroup.mk (infRelators Γ D.tree D.u₀.1) (FreeGroup.of p)
        rw [hfromInf_mk, FreeGroup.lift_apply_of]
        dsimp [genToSlab]
        rw [htoInf_mk, mk_infRelators_slabRetractFG, slabToInfFG_of, mkSlabEdge_val])
  exact equivInf.trans
    (infSlabPresentationEquiv Γ φ D.weight_eq D.tree D.u₀.1 (D.pos_of_living D.u₀))

/-- **Finite slab presentation equivalence**: when `(livingGraph Γ φ).IsRelSimplyConnected
(fun c ↦ c.IsCycle ∧ c.length ≤ 3)` and `IsOneDominating Γ (livingVerts Γ φ)`, the finite
presentation `PresentedGroup (slabFiniteRelators D)` is canonically isomorphic to `φ.ker`. -/
noncomputable def slabFinitePresentationEquiv {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) (hdom : IsOneDominating Γ (livingVerts Γ φ))
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3)) :
    PresentedGroup (slabFiniteRelators D) ≃* φ.ker := by
  have hcyc_sub : slabCycleRelators D ⊆ Subgroup.normalClosure (slabFiniteRelators D) := by
    rintro r ((hr | ⟨k, u, c, rfl⟩) | ⟨k, u, c, rfl⟩)
    · exact Subgroup.subset_normalClosure hr
    · have hup_ncl : ∀ (l : ℕ) {z : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ) + l))},
          z ∈ Subgroup.normalClosure
            (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              0 (3 * (maxWeight n : ℤ) + l) (le_refl 0) (by omega)) →
          slabRetractUpFG D l z ∈ Subgroup.normalClosure (slabFiniteRelators D) := by
        intro l; induction l with
        | zero =>
          intro z hz
          rw [slabRetractUpFG_def, slabRetractUpFromFG_zero]
          have hsub : (slabInclFG (n := n) (le_refl 0) (by omega)) ''
              slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
                0 (3 * (maxWeight n : ℤ) + (0 : ℕ)) (le_refl 0) (by omega) ⊆
              slabFiniteRelators D := by
            rintro _ ⟨r₀, hr₀, rfl⟩
            exact slabInclFG_mem_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              (le_refl 0) (by omega) (le_refl 0) (by omega) hr₀
          exact Subgroup.normalClosure_mono hsub
            (Subgroup.comap_normalClosure_image_ge _ (slabInclFG (le_refl 0) (by omega)) hz)
        | succ l ih =>
          intro z hz
          rw [slabRetractUpFG_def, slabRetractUpFromFG_succ]
          let N_fin := Subgroup.normalClosure (slabFiniteRelators D)
          let R' : Subgroup (FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ) + l))) :=
            N_fin.comap (slabRetractUpFG D l)
          have hnorm_eq : Subgroup.normalClosure (R' : Set _) = R' :=
            normalClosure_comap (slabRetractUpFG D l) N_fin
          have hz1 : slabInclFG (le_refl 0)
              (by omega : 3 * (maxWeight n : ℤ) + (l + 1 : ℕ) ≤ 3 * (maxWeight n : ℤ) + l + 1) z ∈
              Subgroup.normalClosure
                (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
                  0 (3 * (maxWeight n : ℤ) + l + 1) (le_refl 0) (by omega)) :=
            slabInclFG_mem_normalClosure_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              (le_refl 0) (by omega) (le_refl 0) (by omega) hz
          have hstep := stepRetractUpFG_mem_normalClosure D hdom (le_refl 0) (by omega)
            (R' := (R' : Set _))
            (fun r₀ hr₀ ↦ by rw [hnorm_eq]; exact ih (Subgroup.subset_normalClosure hr₀))
            (fun u' c' ↦ by
              rw [hnorm_eq]
              exact ih ((QuotientGroup.eq_one_iff _).mp
                (mk_pushUpFG_eq_one_of_isRelSimplyConnected D hsimp (le_refl 0) (by omega) c')))
            hz1
          rw [hnorm_eq] at hstep; exact hstep
      exact hup_ncl k ((QuotientGroup.eq_one_iff _).mp
        (mk_pushUpFG_eq_one_of_isRelSimplyConnected D hsimp (le_refl 0) (by omega) c))
    · have hdn_ncl : ∀ (l : ℕ) {z : FreeGroup (SlabEdge n (-(l : ℤ)) (3 * (maxWeight n : ℤ)))},
          z ∈ Subgroup.normalClosure
            (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              (-(l : ℤ)) (3 * (maxWeight n : ℤ)) (by omega) (le_refl _)) →
          slabRetractDownFG D l z ∈ Subgroup.normalClosure (slabFiniteRelators D) := by
        intro l; induction l with
        | zero =>
          intro z hz
          rw [slabRetractDownFG_zero]
          have hsub : (slabInclFG (n := n) (by omega) (le_refl _)) ''
              slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
                (-(0 : ℕ) : ℤ) (3 * (maxWeight n : ℤ)) (by omega) (le_refl _) ⊆
              slabFiniteRelators D := by
            rintro _ ⟨r₀, hr₀, rfl⟩
            exact slabInclFG_mem_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              (by omega) (le_refl _) (by omega) (le_refl _) hr₀
          exact Subgroup.normalClosure_mono hsub
            (Subgroup.comap_normalClosure_image_ge _ (slabInclFG (by omega) (le_refl _)) hz)
        | succ l ih =>
          intro z hz
          rw [slabRetractDownFG_succ]
          let N_fin := Subgroup.normalClosure (slabFiniteRelators D)
          let R' : Subgroup (FreeGroup (SlabEdge n (-(l : ℤ)) (3 * (maxWeight n : ℤ)))) :=
            N_fin.comap (slabRetractDownFG D l)
          have hnorm_eq : Subgroup.normalClosure (R' : Set _) = R' :=
            normalClosure_comap (slabRetractDownFG D l) N_fin
          have hz1 : slabInclFG (by omega : -(l : ℤ) - 1 ≤ -((l + 1 : ℕ) : ℤ)) (le_refl _) z ∈
              Subgroup.normalClosure
                (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
                  (-(l : ℤ) - 1) (3 * (maxWeight n : ℤ)) (by omega) (le_refl _)) :=
            slabInclFG_mem_normalClosure_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀)
              (by omega) (le_refl _) (by omega) (le_refl _) hz
          have hstep := stepRetractDownFG_mem_normalClosure D hdom (by omega) (le_refl _)
            (R' := (R' : Set _))
            (fun r₀ hr₀ ↦ by rw [hnorm_eq]; exact ih (Subgroup.subset_normalClosure hr₀))
            (fun u' c' ↦ by
              rw [hnorm_eq]
              exact ih ((QuotientGroup.eq_one_iff _).mp
                (mk_pushDownFG_eq_one_of_isRelSimplyConnected D hsimp (by omega) (le_refl _) c')))
            hz1
          rw [hnorm_eq] at hstep; exact hstep
      exact hdn_ncl k ((QuotientGroup.eq_one_iff _).mp
        (mk_pushDownFG_eq_one_of_isRelSimplyConnected D hsimp (by omega) (le_refl _) c))
  have hfin_sub : slabFiniteRelators D ⊆ Subgroup.normalClosure (slabCycleRelators D) :=
    fun _ hr ↦ Subgroup.subset_normalClosure (Or.inl (Or.inl hr))
  have hlift_of : ∀ (S : Set (FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ)))))
      (w : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ)))),
      FreeGroup.lift (PresentedGroup.of (rels := S)) w = PresentedGroup.mk S w := fun S w ↦ by
    have hc : FreeGroup.lift (PresentedGroup.of (rels := S)) = PresentedGroup.mk S := by
      apply FreeGroup.ext_hom; intro e; rfl
    exact DFunLike.congr_fun hc w
  let finToCyc : PresentedGroup (slabFiniteRelators D) →* PresentedGroup (slabCycleRelators D) :=
    PresentedGroup.toGroup (f := PresentedGroup.of) fun r hr ↦ by
      rw [hlift_of]; exact (QuotientGroup.eq_one_iff _).mpr (hfin_sub hr)
  let cycToFin : PresentedGroup (slabCycleRelators D) →* PresentedGroup (slabFiniteRelators D) :=
    PresentedGroup.toGroup (f := PresentedGroup.of) fun r hr ↦ by
      rw [hlift_of]; exact (QuotientGroup.eq_one_iff _).mpr (hcyc_sub hr)
  let eqFinCyc : PresentedGroup (slabFiniteRelators D) ≃* PresentedGroup (slabCycleRelators D) :=
    MonoidHom.toMulEquiv finToCyc cycToFin
      (by apply PresentedGroup.ext; intro e; simp [finToCyc, cycToFin])
      (by apply PresentedGroup.ext; intro e; simp [finToCyc, cycToFin])
  exact eqFinCyc.trans (slabCyclePresentationEquiv D hdom)

end MainPresentations

/-- **Finite presentability of rational character kernels (nonnegative weights)**:
if `Γ` is a finite graph, `φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ` is surjective with
nonnegative vertex weights, `livingGraph Γ φ` is relatively simply connected with respect to
triangles (`c.IsCycle ∧ c.length ≤ 3`), and `livingVerts Γ φ` is $1$-dominating in `Γ`, then
`φ.ker` is finitely presented. -/
theorem isFinitelyPresented_ker_of_nonneg {V : Type*} [Finite V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)
    (hsurj : Function.Surjective φ) (hnonneg : ∀ v, 0 ≤ vertexWeight Γ φ v)
    (hsimp : (livingGraph Γ φ).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3))
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) :
    Group.IsFinitelyPresented φ.ker := by
  let _ : Fintype V := Fintype.ofFinite V
  let n : V → ℕ := fun v ↦ (vertexWeight Γ φ v).toNat
  have hn : ∀ v, vertexWeight Γ φ v = (n v : ℤ) := fun v ↦ by
    dsimp [n]; exact (Int.toNat_of_nonneg (hnonneg v)).symm
  obtain ⟨D⟩ := exists_slabRetractionFrame Γ φ hsurj hn hsimp.connected
    (isZeroDominating_of_isOneDominating hdom)
  have hfin : Finite (slabFiniteRelators D) := Set.Finite.to_subtype (finite_slabFiniteRelators D)
  exact Group.IsFinitelyPresented.equiv (slabFinitePresentationEquiv D hdom hsimp)

end Papers.arxiv_2409_06315
