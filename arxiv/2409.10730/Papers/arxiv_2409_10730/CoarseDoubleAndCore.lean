module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10730.CoarseNGroupoid
public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory

/-!
# Coarse Double Groupoids on 2-Faces and the Core Groupoid

This module formalizes the 2-face extraction and `CategoryTheory.StrictDoubleCategory` double
groupoid structure on `ObjectiveSkeleton` for $n = 2$, together with the core groupoid of a
coarse $n$-groupoid and concrete non-vacuity witnesses, from Marcelo Epstein, *Hypercubes,
$n$-groupoids, and mixtures* (`arXiv:2409.10730`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_10730.twoFaceGroupoids`, `Papers.arxiv_2409_10730.twoFaceVertex`,
  `Papers.arxiv_2409_10730.ObjectiveSkeleton.twoFace`,
  `Papers.arxiv_2409_10730.ObjectiveSkeleton.twoFaceSq`: extraction of any `(I, J)` 2-face
  (`I ≠ J`) from an objective $n$-skeleton as a 2-skeleton and double-category square.
- `Papers.arxiv_2409_10730.CoarseDoubleObj`,
  `Papers.arxiv_2409_10730.CoarseDoubleObj.instStrictDoubleCategory`,
  `Papers.arxiv_2409_10730.CoarseDoubleObj.vInvSq`,
  `Papers.arxiv_2409_10730.CoarseDoubleObj.hInvSq`,
  `Papers.arxiv_2409_10730.CoarseDoubleObj.isGroupoid_coarseDoubleObj`,
  `Papers.arxiv_2409_10730.CoarseDoubleObj.instIsGroupoidTransposeCoarseDouble`,
  `Papers.arxiv_2409_10730.CoarseDoubleObj.instIsGroupoidHorHom`,
  `Papers.arxiv_2409_10730.CoarseDoubleObj.instIsGroupoidVerHom`: strict double groupoid
  structure on coarse 2-skeletons with vertical and horizontal compositions via `compAlong`.
- `Papers.arxiv_2409_10730.IsCoreSkeleton`,
  `Papers.arxiv_2409_10730.IsCoreSkeleton.vertex_eq_onesVertex`,
  `Papers.arxiv_2409_10730.CoreSkeleton.mk`,
  `Papers.arxiv_2409_10730.CoreGroupoidObj`,
  `Papers.arxiv_2409_10730.CoreGroupoidObj.homMk`,
  `Papers.arxiv_2409_10730.CoreGroupoidObj.coreArrow`,
  `Papers.arxiv_2409_10730.CoreGroupoidObj.instGroupoid`: core skeletons, core groupoid
  structure for `[NeZero n]`, and non-vacuity witnesses.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`):
`\label{sec:objective}` and `\label{sec:composition}`. Errata: none.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2409_10730

universe v u

section DoubleGroupoidTwoFaces

/-- Pair of groupoids `(Z I, Z J)` indexing a 2-face along directions `I` and `J`. -/
abbrev twoFaceGroupoids {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I J : Fin n) :
    Fin 2 → Groupoid.{v, u} B :=
  fun k ↦ if k = 0 then Z I else Z J

/-- Vertex embedding of a 2-cube vertex `p : Fin 2 → Bool` into `Fin n → Bool` along coordinates
`I` and `J` with remaining coordinates fixed to `x₀`. -/
def twoFaceVertex {n : ℕ} (I J : Fin n) (x₀ : Fin n → Bool) (p : Fin 2 → Bool) :
    Fin n → Bool :=
  fun k ↦ if k = I then p 0 else if k = J then p 1 else x₀ k

private lemma twoFaceVertex_update_zero {n : ℕ} {I J : Fin n} (hIJ : I ≠ J)
    (x₀ : Fin n → Bool) (p : Fin 2 → Bool) :
    twoFaceVertex I J x₀ (Function.update p 0 true) =
      Function.update (twoFaceVertex I J x₀ p) I true := by
  ext k
  by_cases hkI : k = I
  · subst hkI; simp [twoFaceVertex]
  · by_cases hkJ : k = J
    · subst hkJ; simp [twoFaceVertex, hIJ.symm]
    · simp [twoFaceVertex, hkI, hkJ]

private lemma twoFaceVertex_update_one {n : ℕ} {I J : Fin n} (hIJ : I ≠ J)
    (x₀ : Fin n → Bool) (p : Fin 2 → Bool) :
    twoFaceVertex I J x₀ (Function.update p 1 true) =
      Function.update (twoFaceVertex I J x₀ p) J true := by
  ext k
  by_cases hkI : k = I
  · subst hkI; simp [twoFaceVertex, hIJ]
  · by_cases hkJ : k = J
    · subst hkJ; simp [twoFaceVertex, hkI]
    · simp [twoFaceVertex, hkI, hkJ]

/-- Extract the 2-face of an objective $n$-skeleton `s` in directions `I ≠ J` with remaining
coordinates fixed by `x₀`. -/
def ObjectiveSkeleton.twoFace {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool) :
    ObjectiveSkeleton (twoFaceGroupoids Z I J) where
  vertex p := s.vertex (twoFaceVertex I J x₀ p)
  edge k p hp :=
    match k with
    | ⟨0, _⟩ =>
      zComp Z I (s.edge I (twoFaceVertex I J x₀ p) (by simpa [twoFaceVertex] using hp))
        (zEqToHom Z I (congrArg s.vertex (twoFaceVertex_update_zero hIJ x₀ p).symm))
    | ⟨1, _⟩ =>
      zComp Z J (s.edge J (twoFaceVertex I J x₀ p)
          (by simpa [twoFaceVertex, hIJ.symm] using hp))
        (zEqToHom Z J (congrArg s.vertex (twoFaceVertex_update_one hIJ x₀ p).symm))
    | ⟨_ + 2, h⟩ => absurd h (by omega)

@[simp]
theorem ObjectiveSkeleton.twoFace_vertex {B : Type u} {n : ℕ}
    {Z : Fin n → Groupoid.{v, u} B} (s : ObjectiveSkeleton Z) {I J : Fin n} (hIJ : I ≠ J)
    (x₀ : Fin n → Bool) (p : Fin 2 → Bool) :
    (s.twoFace hIJ x₀).vertex p = s.vertex (twoFaceVertex I J x₀ p) := by rfl

/-- Object wrapper for the strict double category `CoarseDoubleObj Z` associated with a pair of
groupoids `Z : Fin 2 → Groupoid B`. -/
@[ext]
structure CoarseDoubleObj {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B) : Type u where
  /-- Underlying base object in `B`. -/
  as : B

namespace CoarseDoubleObj

/-- Vertical groupoid structure on `CoarseDoubleObj Z` along coordinate `0`. -/
instance instGroupoid {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B) :
    Groupoid.{v, u} (CoarseDoubleObj Z) where
  Hom a b := zHom Z 0 a.as b.as
  id a := zId Z 0 a.as
  comp f g := zComp Z 0 f g
  id_comp f := zId_comp Z 0 f
  comp_id f := zComp_id Z 0 f
  assoc f g h := zComp_assoc Z 0 f g h
  inv f := zInv Z 0 f
  inv_comp f := zInv_comp Z 0 f
  comp_inv f := zComp_inv Z 0 f

/-- Bottom-left corner `(false, false)` of the 2-cube. -/
abbrev twoCorner00 : Fin 2 → Bool := fun _ ↦ false

/-- Top-left / upper-left corner `(false, true)` of the 2-cube. -/
abbrev twoCorner01 : Fin 2 → Bool := fun i ↦ decide (i = 1)

/-- Bottom-right / lower-right corner `(true, false)` of the 2-cube. -/
abbrev twoCorner10 : Fin 2 → Bool := fun i ↦ decide (i = 0)

/-- Opposite corner `(true, true)` of the 2-cube. -/
abbrev twoCorner11 : Fin 2 → Bool := fun _ ↦ true

private lemma update_twoCorner00_zero :
    Function.update twoCorner00 0 true = twoCorner10 := by
  ext i; fin_cases i <;> rfl

private lemma update_twoCorner01_zero :
    Function.update twoCorner01 0 true = twoCorner11 := by
  ext i; fin_cases i <;> rfl

private lemma update_twoCorner00_one :
    Function.update twoCorner00 1 true = twoCorner01 := by
  ext i; fin_cases i <;> rfl

private lemma update_twoCorner10_one :
    Function.update twoCorner10 1 true = twoCorner11 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner00_zero :
    Function.update twoCorner00 0 (!twoCorner00 0) = twoCorner10 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner01_zero :
    Function.update twoCorner01 0 (!twoCorner01 0) = twoCorner11 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner10_zero :
    Function.update twoCorner10 0 (!twoCorner10 0) = twoCorner00 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner11_zero :
    Function.update twoCorner11 0 (!twoCorner11 0) = twoCorner01 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner00_one :
    Function.update twoCorner00 1 (!twoCorner00 1) = twoCorner01 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner01_one :
    Function.update twoCorner01 1 (!twoCorner01 1) = twoCorner00 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner10_one :
    Function.update twoCorner10 1 (!twoCorner10 1) = twoCorner11 := by
  ext i; fin_cases i <;> rfl

private lemma flip_twoCorner11_one :
    Function.update twoCorner11 1 (!twoCorner11 1) = twoCorner10 := by
  ext i; fin_cases i <;> rfl

/-- Boundary-matching predicate for a coarse 2-skeleton `s : ObjectiveSkeleton Z` to form a
square with top proarrow `M`, left vertical `u`, right vertical `v`, and bottom proarrow `M'`. -/
def IsDoubleSq {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B) {a b a' b' : CoarseDoubleObj Z}
    (M : zHom Z 1 a.as b.as) (u : a ⟶ a') (v : b ⟶ b') (M' : zHom Z 1 a'.as b'.as)
    (s : ObjectiveSkeleton Z) : Prop :=
  s.vertex twoCorner00 = a.as ∧ s.vertex twoCorner01 = b.as ∧
    s.vertex twoCorner10 = a'.as ∧ s.vertex twoCorner11 = b'.as ∧
    HEq (s.edge 1 twoCorner00 rfl) M ∧ HEq (s.edge 0 twoCorner00 rfl) u ∧
    HEq (s.edge 0 twoCorner01 rfl) v ∧ HEq (s.edge 1 twoCorner10 rfl) M'

/-- At most one coarse 2-skeleton realizes any prescribed boundary square `(M, u, v, M')`. -/
instance instSubsingletonSq {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B)
    {a b a' b' : CoarseDoubleObj Z} (M : zHom Z 1 a.as b.as) (u : a ⟶ a') (v : b ⟶ b')
    (M' : zHom Z 1 a'.as b'.as) :
    Subsingleton {s : ObjectiveSkeleton Z // IsDoubleSq Z M u v M' s} := by
  refine ⟨fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦ Subtype.ext (ObjectiveSkeleton.ext_heq (fun p ↦ ?_)
    (fun I p hp ↦ ?_))⟩
  · cases hp0 : p 0 <;> cases hp1 : p 1
    · have hp' : p = twoCorner00 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
      subst hp'; exact h₁.1.trans h₂.1.symm
    · have hp' : p = twoCorner01 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
      subst hp'; exact h₁.2.1.trans h₂.2.1.symm
    · have hp' : p = twoCorner10 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
      subst hp'; exact h₁.2.2.1.trans h₂.2.2.1.symm
    · have hp' : p = twoCorner11 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
      subst hp'; exact h₁.2.2.2.1.trans h₂.2.2.2.1.symm
  · fin_cases I
    · have hp0 : p 0 = false := hp
      cases hp1 : p 1
      · have hp' : p = twoCorner00 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
        exact (ObjectiveSkeleton.edge_congr_heq s₁ rfl hp' hp rfl).trans
          (h₁.2.2.2.2.2.1.trans (h₂.2.2.2.2.2.1.symm.trans
            (ObjectiveSkeleton.edge_congr_heq s₂ rfl hp' hp rfl).symm))
      · have hp' : p = twoCorner01 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
        exact (ObjectiveSkeleton.edge_congr_heq s₁ rfl hp' hp rfl).trans
          (h₁.2.2.2.2.2.2.1.trans (h₂.2.2.2.2.2.2.1.symm.trans
            (ObjectiveSkeleton.edge_congr_heq s₂ rfl hp' hp rfl).symm))
    · have hp1 : p 1 = false := hp
      cases hp0 : p 0
      · have hp' : p = twoCorner00 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
        exact (ObjectiveSkeleton.edge_congr_heq s₁ rfl hp' hp rfl).trans
          (h₁.2.2.2.2.1.trans (h₂.2.2.2.2.1.symm.trans
            (ObjectiveSkeleton.edge_congr_heq s₂ rfl hp' hp rfl).symm))
      · have hp' : p = twoCorner10 := funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
        exact (ObjectiveSkeleton.edge_congr_heq s₁ rfl hp' hp rfl).trans
          (h₁.2.2.2.2.2.2.2.trans (h₂.2.2.2.2.2.2.2.symm.trans
            (ObjectiveSkeleton.edge_congr_heq s₂ rfl hp' hp rfl).symm))

/-- Heterogeneous equality of boundary-matched square subtypes under equal boundary 1-cells. -/
theorem sq_heq_of_eq {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B}
    {a b a' b' : CoarseDoubleObj Z}
    {M₁ M₂ : zHom Z 1 a.as b.as} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    {M₁' M₂' : zHom Z 1 a'.as b'.as}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    (α : {s : ObjectiveSkeleton Z // IsDoubleSq Z M₁ u₁ v₁ M₁' s})
    (β : {s : ObjectiveSkeleton Z // IsDoubleSq Z M₂ u₂ v₂ M₂' s}) :
    HEq α β := by
  subst hM hu hv hM'
  exact heq_of_eq (Subsingleton.elim α β)

private def mkSqVtx {B : Type u} (a b a' b' : B) (p : Fin 2 → Bool) : B :=
  if p 0 = false then (if p 1 = false then a else b)
  else (if p 1 = false then a' else b')

/-- Construct the unique boundary-matched coarse 2-skeleton from four boundary 1-cells. -/
def mkSqSkeleton {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B)
    {a b a' b' : CoarseDoubleObj Z} (M : zHom Z 1 a.as b.as) (u : a ⟶ a') (v : b ⟶ b')
    (M' : zHom Z 1 a'.as b'.as) : {s : ObjectiveSkeleton Z // IsDoubleSq Z M u v M' s} :=
  let vtx := mkSqVtx a.as b.as a'.as b'.as
  let s : ObjectiveSkeleton Z :=
    { vertex := vtx
      edge := fun I p hp ↦
        match I with
        | ⟨0, _⟩ =>
          have hp0 : p 0 = false := hp
          if hp1 : p 1 = false then
            zComp Z 0 (zEqToHom Z 0 (by simp [vtx, mkSqVtx, hp0, hp1]))
              (zComp Z 0 u (zEqToHom Z 0 (by simp [vtx, mkSqVtx, hp1])))
          else
            zComp Z 0 (zEqToHom Z 0 (by simp [vtx, mkSqVtx, hp0, hp1]))
              (zComp Z 0 v (zEqToHom Z 0 (by simp [vtx, mkSqVtx, hp1])))
        | ⟨1, _⟩ =>
          have hp1 : p 1 = false := hp
          if hp0 : p 0 = false then
            zComp Z 1 (zEqToHom Z 1 (by simp [vtx, mkSqVtx, hp0, hp1]))
              (zComp Z 1 M (zEqToHom Z 1 (by simp [vtx, mkSqVtx, hp0])))
          else
            zComp Z 1 (zEqToHom Z 1 (by simp [vtx, mkSqVtx, hp0, hp1]))
              (zComp Z 1 M' (zEqToHom Z 1 (by simp [vtx, mkSqVtx, hp0])))
        | ⟨_ + 2, h⟩ => absurd h (by omega) }
  ⟨s, rfl, rfl, rfl, rfl,
    by
      dsimp only [s]
      change HEq (if hp0 : twoCorner00 0 = false then _ else _) M
      rw [dite_eq_left rfl]; exact zEqToHom_sandwich_heq Z 1 rfl rfl M,
    by
      dsimp only [s]
      change HEq (if hp1 : twoCorner00 1 = false then _ else _) u
      rw [dite_eq_left rfl]; exact zEqToHom_sandwich_heq Z 0 rfl rfl u,
    by
      dsimp only [s]
      change HEq (if hp1 : twoCorner01 1 = false then _ else _) v
      rw [dite_eq_right (by decide)]; exact zEqToHom_sandwich_heq Z 0 rfl rfl v,
    by
      dsimp only [s]
      change HEq (if hp0 : twoCorner10 0 = false then _ else _) M'
      rw [dite_eq_right (by decide)]; exact zEqToHom_sandwich_heq Z 1 rfl rfl M'⟩

private lemma insertCoord_zero_bool (b b' : Bool) :
    insertCoord (0 : Fin 2) b (fun _ ↦ b') =
      match b, b' with
      | false, false => twoCorner00
      | false, true => twoCorner01
      | true, false => twoCorner10
      | true, true => twoCorner11 := by
  ext i
  fin_cases i
  · change insertCoord 0 b (fun _ ↦ b') 0 = _
    rw [insertCoord_apply_self]; cases b <;> cases b' <;> rfl
  · change insertCoord 0 b (fun _ ↦ b') ((0 : Fin 2).succAbove 0) = _
    rw [insertCoord_apply_succAbove]; cases b <;> cases b' <;> rfl

private lemma insertCoord_one_bool (b b' : Bool) :
    insertCoord (1 : Fin 2) b (fun _ ↦ b') =
      match b', b with
      | false, false => twoCorner00
      | false, true => twoCorner01
      | true, false => twoCorner10
      | true, true => twoCorner11 := by
  ext i
  fin_cases i
  · change insertCoord 1 b (fun _ ↦ b') ((1 : Fin 2).succAbove 0) = _
    rw [insertCoord_apply_succAbove]; cases b <;> cases b' <;> rfl
  · change insertCoord 1 b (fun _ ↦ b') 1 = _
    rw [insertCoord_apply_self]; cases b <;> cases b' <;> rfl

/-- Matching vertical `0`-facets for two vertically adjacent double squares. -/
theorem tildeBeta_zero_eq_tildeAlpha_zero {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B}
    {a b a' b' a'' b'' : CoarseDoubleObj Z}
    {M : zHom Z 1 a.as b.as} {M' : zHom Z 1 a'.as b'.as} {M'' : zHom Z 1 a''.as b''.as}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    {s₁ s₂ : ObjectiveSkeleton Z} (h₁ : IsDoubleSq Z M u v M' s₁)
    (h₂ : IsDoubleSq Z M' u' v' M'' s₂) :
    tildeBeta 0 s₁ = tildeAlpha 0 s₂ := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ ?_) (fun k x hx ↦ ?_)
  · have hsub : x = fun _ ↦ x 0 := funext fun j ↦ by fin_cases j; rfl
    rw [hsub]; cases hx0 : x 0
    · simp only [tildeBeta_vertex, tildeAlpha_vertex, insertCoord_zero_bool]
      exact h₁.2.2.1.trans h₂.1.symm
    · simp only [tildeBeta_vertex, tildeAlpha_vertex, insertCoord_zero_bool]
      exact h₁.2.2.2.1.trans h₂.2.1.symm
  · have hk : k = 0 := Fin.eq_zero k
    have hx0 : x 0 = false := hk ▸ hx
    have hsub : x = fun _ ↦ false := funext fun j ↦ by fin_cases j; exact hx0
    have hk1 : (0 : Fin 2).succAbove k = 1 := by rw [hk]; rfl
    have h1 := tildeBeta_edge_heq 0 s₁ k x hx
    have h2 := tildeAlpha_edge_heq 0 s₂ k x hx
    have hu1 : insertCoord 0 true x = twoCorner10 := by rw [hsub, insertCoord_zero_bool]
    have hu2 : insertCoord 0 false x = twoCorner00 := by rw [hsub, insertCoord_zero_bool]
    have h1' := ObjectiveSkeleton.edge_congr_heq s₁ hk1 hu1
      (by rw [insertCoord_apply_succAbove]; exact hx) (rfl : twoCorner10 1 = false)
    have h2' := ObjectiveSkeleton.edge_congr_heq s₂ hk1 hu2
      (by rw [insertCoord_apply_succAbove]; exact hx) (rfl : twoCorner00 1 = false)
    exact h1.trans (h1'.trans ((h₁.2.2.2.2.2.2.2.trans h₂.2.2.2.2.1.symm).trans
      (h2'.symm.trans h2.symm)))

/-- Matching horizontal `1`-facets for two horizontally adjacent double squares. -/
theorem tildeBeta_one_eq_tildeAlpha_one {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B}
    {a b c a' b' c' : CoarseDoubleObj Z}
    {M : zHom Z 1 a.as b.as} {N : zHom Z 1 b.as c.as}
    {M' : zHom Z 1 a'.as b'.as} {N' : zHom Z 1 b'.as c'.as}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {s₁ s₂ : ObjectiveSkeleton Z} (h₁ : IsDoubleSq Z M u v M' s₁)
    (h₂ : IsDoubleSq Z N v w N' s₂) :
    tildeBeta 1 s₁ = tildeAlpha 1 s₂ := by
  refine ObjectiveSkeleton.ext_heq (fun x ↦ ?_) (fun k x hx ↦ ?_)
  · have hsub : x = fun _ ↦ x 0 := funext fun j ↦ by fin_cases j; rfl
    rw [hsub]; cases hx0 : x 0
    · simp only [tildeBeta_vertex, tildeAlpha_vertex, insertCoord_one_bool]
      exact h₁.2.1.trans h₂.1.symm
    · simp only [tildeBeta_vertex, tildeAlpha_vertex, insertCoord_one_bool]
      exact h₁.2.2.2.1.trans h₂.2.2.1.symm
  · have hk : k = 0 := Fin.eq_zero k
    have hx0 : x 0 = false := hk ▸ hx
    have hsub : x = fun _ ↦ false := funext fun j ↦ by fin_cases j; exact hx0
    have hk0 : (1 : Fin 2).succAbove k = 0 := by rw [hk]; rfl
    have h1 := tildeBeta_edge_heq 1 s₁ k x hx
    have h2 := tildeAlpha_edge_heq 1 s₂ k x hx
    have hu1 : insertCoord 1 true x = twoCorner01 := by rw [hsub, insertCoord_one_bool]
    have hu2 : insertCoord 1 false x = twoCorner00 := by rw [hsub, insertCoord_one_bool]
    have h1' := ObjectiveSkeleton.edge_congr_heq s₁ hk0 hu1
      (by rw [insertCoord_apply_succAbove]; exact hx) (rfl : twoCorner01 0 = false)
    have h2' := ObjectiveSkeleton.edge_congr_heq s₂ hk0 hu2
      (by rw [insertCoord_apply_succAbove]; exact hx) (rfl : twoCorner00 0 = false)
    exact h1.trans (h1'.trans ((h₁.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1.symm).trans
      (h2'.symm.trans h2.symm)))

/-- Vertical composition `compAlong 0` preserves `IsDoubleSq`. -/
theorem vComp_doubleSq {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B}
    {a b a' b' a'' b'' : CoarseDoubleObj Z}
    {M : zHom Z 1 a.as b.as} {M' : zHom Z 1 a'.as b'.as} {M'' : zHom Z 1 a''.as b''.as}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    {s₁ s₂ : ObjectiveSkeleton Z} (h₁ : IsDoubleSq Z M u v M' s₁)
    (h₂ : IsDoubleSq Z M' u' v' M'' s₂) :
    IsDoubleSq Z M (u ≫ u') (v ≫ v') M''
      (compAlong 0 s₂ s₁ (tildeBeta_zero_eq_tildeAlpha_zero h₁ h₂)) := by
  rcases h₁ with ⟨h₁_00, h₁_01, h₁_10, h₁_11, h₁_M, h₁_u, h₁_v, h₁_M'⟩
  rcases h₂ with ⟨h₂_00, h₂_01, h₂_10, h₂_11, h₂_M', h₂_u', h₂_v', h₂_M''⟩
  refine ⟨(compAlong_vertex 0 s₂ s₁ _ twoCorner00).trans (by simp [twoCorner00, h₁_00]),
    (compAlong_vertex 0 s₂ s₁ _ twoCorner01).trans (by simp [twoCorner01, h₁_01]),
    (compAlong_vertex 0 s₂ s₁ _ twoCorner10).trans (by simp [twoCorner10, h₂_10]),
    (compAlong_vertex 0 s₂ s₁ _ twoCorner11).trans (by simp [twoCorner11, h₂_11]),
    ?_, ?_, ?_, ?_⟩
  · exact (compAlong_edge_ne_false_heq 0 s₂ s₁ _ (by decide) rfl rfl).trans h₁_M
  · have h₁_10' : s₁.vertex (Function.update twoCorner00 0 true) = a'.as := by
      rw [update_twoCorner00_zero]; exact h₁_10
    have h₂_10' : s₂.vertex (Function.update twoCorner00 0 true) = a''.as := by
      rw [update_twoCorner00_zero]; exact h₂_10
    exact (compAlong_edge_eq_heq 0 s₂ s₁ _ rfl twoCorner00 rfl).trans
      (zComp_eqToHom_heq Z 0 h₁_00 h₁_10' h₂_10' _ h₁_u h₂_u')
  · have h₁_11' : s₁.vertex (Function.update twoCorner01 0 true) = b'.as := by
      rw [update_twoCorner01_zero]; exact h₁_11
    have h₂_11' : s₂.vertex (Function.update twoCorner01 0 true) = b''.as := by
      rw [update_twoCorner01_zero]; exact h₂_11
    exact (compAlong_edge_eq_heq 0 s₂ s₁ _ rfl twoCorner01 rfl).trans
      (zComp_eqToHom_heq Z 0 h₁_01 h₁_11' h₂_11' _ h₁_v h₂_v')
  · exact (compAlong_edge_ne_true_heq 0 s₂ s₁ _ (by decide) rfl (by decide)).trans h₂_M''

/-- Horizontal composition `compAlong 1` preserves `IsDoubleSq`. -/
theorem hComp_doubleSq {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B}
    {a b c a' b' c' : CoarseDoubleObj Z}
    {M : zHom Z 1 a.as b.as} {N : zHom Z 1 b.as c.as}
    {M' : zHom Z 1 a'.as b'.as} {N' : zHom Z 1 b'.as c'.as}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {s₁ s₂ : ObjectiveSkeleton Z} (h₁ : IsDoubleSq Z M u v M' s₁)
    (h₂ : IsDoubleSq Z N v w N' s₂) :
    IsDoubleSq Z (zComp Z 1 M N) u w (zComp Z 1 M' N')
      (compAlong 1 s₂ s₁ (tildeBeta_one_eq_tildeAlpha_one h₁ h₂)) := by
  rcases h₁ with ⟨h₁_00, h₁_01, h₁_10, h₁_11, h₁_M, h₁_u, h₁_v, h₁_M'⟩
  rcases h₂ with ⟨h₂_00, h₂_01, h₂_10, h₂_11, h₂_N, h₂_v', h₂_w, h₂_N'⟩
  refine ⟨(compAlong_vertex 1 s₂ s₁ _ twoCorner00).trans (by simp [twoCorner00, h₁_00]),
    (compAlong_vertex 1 s₂ s₁ _ twoCorner01).trans (by simp [twoCorner01, h₂_01]),
    (compAlong_vertex 1 s₂ s₁ _ twoCorner10).trans (by simp [twoCorner10, h₁_10]),
    (compAlong_vertex 1 s₂ s₁ _ twoCorner11).trans (by simp [twoCorner11, h₂_11]),
    ?_, ?_, ?_, ?_⟩
  · have h₁_01' : s₁.vertex (Function.update twoCorner00 1 true) = b.as := by
      rw [update_twoCorner00_one]; exact h₁_01
    have h₂_01' : s₂.vertex (Function.update twoCorner00 1 true) = c.as := by
      rw [update_twoCorner00_one]; exact h₂_01
    exact (compAlong_edge_eq_heq 1 s₂ s₁ _ rfl twoCorner00 rfl).trans
      (zComp_eqToHom_heq Z 1 h₁_00 h₁_01' h₂_01' _ h₁_M h₂_N)
  · exact (compAlong_edge_ne_false_heq 1 s₂ s₁ _ (by decide) rfl rfl).trans h₁_u
  · exact (compAlong_edge_ne_true_heq 1 s₂ s₁ _ (by decide) rfl (by decide)).trans h₂_w
  · have h₁_11' : s₁.vertex (Function.update twoCorner10 1 true) = b'.as := by
      rw [update_twoCorner10_one]; exact h₁_11
    have h₂_11' : s₂.vertex (Function.update twoCorner10 1 true) = c'.as := by
      rw [update_twoCorner10_one]; exact h₂_11
    exact (compAlong_edge_eq_heq 1 s₂ s₁ _ rfl twoCorner10 rfl).trans
      (zComp_eqToHom_heq Z 1 h₁_10 h₁_11' h₂_11' _ h₁_M' h₂_N')

/-- Strict double category structure on `CoarseDoubleObj Z` for `Z : Fin 2 → Groupoid B`, whose
vertical morphisms are `Z 0`, horizontal proarrows are `Z 1`, and squares are coarse
2-skeletons matching the four boundary edges. -/
instance instStrictDoubleCategory {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B) :
    StrictDoubleCategory.{max u v, v, v} (CoarseDoubleObj Z) where
  Pro a b := zHom Z 1 a.as b.as
  hId a := zId Z 1 a.as
  hComp M N := zComp Z 1 M N
  hId_hComp M := zId_comp Z 1 M
  hComp_hId M := zComp_id Z 1 M
  hComp_assoc M N P := zComp_assoc Z 1 M N P
  Sq M u v M' := {s : ObjectiveSkeleton Z // IsDoubleSq Z M u v M' s}
  vIdSq M := mkSqSkeleton Z M (𝟙 _) (𝟙 _) M
  vCompSq α β := ⟨compAlong 0 β.1 α.1 (tildeBeta_zero_eq_tildeAlpha_zero α.2 β.2),
    vComp_doubleSq α.2 β.2⟩
  vIdSq_vCompSq α := sq_heq_of_eq rfl (Category.id_comp _) (Category.id_comp _) rfl _ _
  vCompSq_vIdSq α := sq_heq_of_eq rfl (Category.comp_id _) (Category.comp_id _) rfl _ _
  vCompSq_assoc α β γ := sq_heq_of_eq rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl _ _
  hIdSq u := mkSqSkeleton Z (zId Z 1 _) u u (zId Z 1 _)
  hIdSq_id _ := Subsingleton.elim _ _
  hIdSq_comp _ _ := Subsingleton.elim _ _
  hCompSq α γ := ⟨compAlong 1 γ.1 α.1 (tildeBeta_one_eq_tildeAlpha_one α.2 γ.2),
    hComp_doubleSq α.2 γ.2⟩
  hIdSq_hCompSq α := sq_heq_of_eq (zId_comp Z 1 _) rfl rfl (zId_comp Z 1 _) _ _
  hCompSq_hIdSq α := sq_heq_of_eq (zComp_id Z 1 _) rfl rfl (zComp_id Z 1 _) _ _
  hCompSq_assoc α β γ := sq_heq_of_eq (zComp_assoc Z 1 _ _ _) rfl rfl
    (zComp_assoc Z 1 _ _ _) _ _
  hCompSq_vIdSq _ _ := Subsingleton.elim _ _
  interchange α₁ α₂ γ₁ γ₂ := Subtype.ext (compAlong_interchange_eq (by decide : (0 : Fin 2) ≠ 1)
    γ₂.1 γ₁.1 α₂.1 α₁.1 _ _ _ _ _ _)

/-- Two squares with identical boundary edges in `CoarseDoubleObj Z` are equal. -/
theorem sq_eq {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B} {a b a' b' : CoarseDoubleObj Z}
    {M : StrictDoubleCategory.Pro a b} {u : a ⟶ a'} {v : b ⟶ b'}
    {M' : StrictDoubleCategory.Pro a' b'}
    (α β : StrictDoubleCategory.Sq M u v M') : α = β :=
  @Subsingleton.elim {s : ObjectiveSkeleton Z // IsDoubleSq Z M u v M' s}
    (instSubsingletonSq Z M u v M') α β

private lemma zInv_heq {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (I : Fin n)
    {x₁ x₂ y₁ y₂ : B} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f : zHom Z I x₁ y₁} {g : zHom Z I x₂ y₂} (hfg : HEq f g) :
    HEq (zInv Z I f) (zInv Z I g) := by
  subst hx hy; cases hfg; rfl

/-- Vertical groupoid inverse of a square in `CoarseDoubleObj Z`, defined via `invAlong 0`. -/
def vInvSq {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B} {a b a' b' : CoarseDoubleObj Z}
    {M : StrictDoubleCategory.Pro a b} {u : a ⟶ a'} {v : b ⟶ b'}
    {M' : StrictDoubleCategory.Pro a' b'} (α : StrictDoubleCategory.Sq M u v M') :
    StrictDoubleCategory.Sq M' (Groupoid.inv u) (Groupoid.inv v) M := by
  rcases α.2 with ⟨hv00, hv01, hv10, hv11, hM, hu, hv, hM'⟩
  refine ⟨invAlong 0 α.1,
    (invAlong_vertex 0 α.1 twoCorner00).trans (by rw [flip_twoCorner00_zero]; exact hv10),
    (invAlong_vertex 0 α.1 twoCorner01).trans (by rw [flip_twoCorner01_zero]; exact hv11),
    (invAlong_vertex 0 α.1 twoCorner10).trans (by rw [flip_twoCorner10_zero]; exact hv00),
    (invAlong_vertex 0 α.1 twoCorner11).trans (by rw [flip_twoCorner11_zero]; exact hv01),
    ?_, ?_, ?_, ?_⟩
  · have h1 := invAlong_edge_ne_heq 0 α.1 (by decide : (1 : Fin 2) ≠ 0) twoCorner00 rfl
    have h2 := ObjectiveSkeleton.edge_congr_heq α.1 rfl flip_twoCorner00_zero
      (by rw [flip_twoCorner00_zero]; rfl) (rfl : twoCorner10 1 = false)
    exact h1.trans (h2.trans hM')
  · have hv10' : α.1.vertex (Function.update twoCorner00 0 true) = a'.as := by
      rw [update_twoCorner00_zero]; exact hv10
    exact (invAlong_edge_eq_heq 0 α.1 rfl twoCorner00 rfl).trans (zInv_heq Z 0 hv00 hv10' hu)
  · have hv11' : α.1.vertex (Function.update twoCorner01 0 true) = b'.as := by
      rw [update_twoCorner01_zero]; exact hv11
    exact (invAlong_edge_eq_heq 0 α.1 rfl twoCorner01 rfl).trans (zInv_heq Z 0 hv01 hv11' hv)
  · have h1 := invAlong_edge_ne_heq 0 α.1 (by decide : (1 : Fin 2) ≠ 0) twoCorner10 rfl
    have h2 := ObjectiveSkeleton.edge_congr_heq α.1 rfl flip_twoCorner10_zero
      (by rw [flip_twoCorner10_zero]) (rfl : twoCorner00 1 = false)
    exact h1.trans (h2.trans hM)

/-- Horizontal groupoid inverse of a square in `CoarseDoubleObj Z`, defined via `invAlong 1`. -/
def hInvSq {B : Type u} {Z : Fin 2 → Groupoid.{v, u} B} {a b a' b' : CoarseDoubleObj Z}
    {M : StrictDoubleCategory.Pro a b} {u : a ⟶ a'} {v : b ⟶ b'}
    {M' : StrictDoubleCategory.Pro a' b'} (α : StrictDoubleCategory.Sq M u v M') :
    StrictDoubleCategory.Sq (zInv Z 1 M) v u (zInv Z 1 M') := by
  rcases α.2 with ⟨hv00, hv01, hv10, hv11, hM, hu, hv, hM'⟩
  refine ⟨invAlong 1 α.1,
    (invAlong_vertex 1 α.1 twoCorner00).trans (by rw [flip_twoCorner00_one]; exact hv01),
    (invAlong_vertex 1 α.1 twoCorner01).trans (by rw [flip_twoCorner01_one]; exact hv00),
    (invAlong_vertex 1 α.1 twoCorner10).trans (by rw [flip_twoCorner10_one]; exact hv11),
    (invAlong_vertex 1 α.1 twoCorner11).trans (by rw [flip_twoCorner11_one]; exact hv10),
    ?_, ?_, ?_, ?_⟩
  · have hv01' : α.1.vertex (Function.update twoCorner00 1 true) = b.as := by
      rw [update_twoCorner00_one]; exact hv01
    exact (invAlong_edge_eq_heq 1 α.1 rfl twoCorner00 rfl).trans (zInv_heq Z 1 hv00 hv01' hM)
  · have h1 := invAlong_edge_ne_heq 1 α.1 (by decide : (0 : Fin 2) ≠ 1) twoCorner00 rfl
    have h2 := ObjectiveSkeleton.edge_congr_heq α.1 rfl flip_twoCorner00_one
      (by rw [flip_twoCorner00_one]; rfl) (rfl : twoCorner01 0 = false)
    exact h1.trans (h2.trans hv)
  · have h1 := invAlong_edge_ne_heq 1 α.1 (by decide : (0 : Fin 2) ≠ 1) twoCorner01 rfl
    have h2 := ObjectiveSkeleton.edge_congr_heq α.1 rfl flip_twoCorner01_one
      (by rw [flip_twoCorner01_one]) (rfl : twoCorner00 0 = false)
    exact h1.trans (h2.trans hu)
  · have hv11' : α.1.vertex (Function.update twoCorner10 1 true) = b'.as := by
      rw [update_twoCorner10_one]; exact hv11
    exact (invAlong_edge_eq_heq 1 α.1 rfl twoCorner10 rfl).trans (zInv_heq Z 1 hv10 hv11' hM')

/-- The vertical category of `CoarseDoubleObj Z` is a groupoid (`CategoryTheory.IsGroupoid`). -/
theorem isGroupoid_coarseDoubleObj {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B) :
    IsGroupoid (CoarseDoubleObj Z) :=
  inferInstance

/-- The horizontal category `TransposeDouble (CoarseDoubleObj Z)` is a groupoid
(`CategoryTheory.IsGroupoid`). -/
instance instIsGroupoidTransposeCoarseDouble {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B) :
    IsGroupoid (TransposeDouble (CoarseDoubleObj Z)) where
  all_isIso M := ⟨⟨zInv Z 1 M, zComp_inv Z 1 M, zInv_comp Z 1 M⟩⟩

/-- Every horizontal hom-category of globular 2-cells in `HorBicat (CoarseDoubleObj Z)` is a
groupoid. -/
instance instIsGroupoidHorHom {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B)
    (a b : HorBicat (CoarseDoubleObj Z)) : IsGroupoid (a ⟶ b) where
  all_isIso {M M'} α := by
    have hinv : M' ⟶ M := by
      have hv := vInvSq α
      change StrictDoubleCategory.Sq (D := CoarseDoubleObj Z) M' (zInv Z 0 (zId Z 0 a.as.as))
        (zInv Z 0 (zId Z 0 b.as.as)) M at hv
      rwa [zInv_zId, zInv_zId] at hv
    exact ⟨⟨hinv, sq_eq (α ≫ hinv) (𝟙 M), sq_eq (hinv ≫ α) (𝟙 M')⟩⟩

/-- Every vertical hom-category of globular 2-cells in `VerBicat (CoarseDoubleObj Z)` is a
groupoid. -/
instance instIsGroupoidVerHom {B : Type u} (Z : Fin 2 → Groupoid.{v, u} B)
    (a b : VerBicat (CoarseDoubleObj Z)) : IsGroupoid (a ⟶ b) where
  all_isIso {u v} α := by
    have α' : StrictDoubleCategory.Sq (D := CoarseDoubleObj Z)
        (zId Z 1 a.as.as.as) (u : a.as.as ⟶ b.as.as) (v : a.as.as ⟶ b.as.as)
        (zId Z 1 b.as.as.as) := α
    have hinv : v ⟶ u := by
      have hh := hInvSq α'
      rwa [zInv_zId, zInv_zId] at hh
    exact ⟨⟨hinv, sq_eq (α ≫ hinv) (𝟙 u), sq_eq (hinv ≫ α) (𝟙 v)⟩⟩

end CoarseDoubleObj

private lemma zComp_right_eqToHom_heq_local {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x y₁ y₂ : B} (hy : y₁ = y₂) (f : zHom Z I x y₁) :
    HEq (zComp Z I f (zEqToHom Z I hy)) f := by
  subst hy; simp

/-- Top proarrow of the `(I, J)` 2-face `s.twoFace hIJ x₀`. -/
def ObjectiveSkeleton.twoFaceTopEdge {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool) :
    StrictDoubleCategory.Pro
      (D := CoarseDoubleObj (twoFaceGroupoids Z I J))
      (CoarseDoubleObj.mk ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner00))
      (CoarseDoubleObj.mk ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner01)) :=
  zComp (twoFaceGroupoids Z I J) 1
    ((s.twoFace hIJ x₀).edge 1 CoarseDoubleObj.twoCorner00 rfl)
    (zEqToHom (twoFaceGroupoids Z I J) 1
      (congrArg (s.twoFace hIJ x₀).vertex CoarseDoubleObj.update_twoCorner00_one))

/-- Left vertical arrow of the `(I, J)` 2-face `s.twoFace hIJ x₀`. -/
def ObjectiveSkeleton.twoFaceLeftEdge {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool) :
    CoarseDoubleObj.mk (Z := twoFaceGroupoids Z I J)
        ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner00) ⟶
      CoarseDoubleObj.mk (Z := twoFaceGroupoids Z I J)
        ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner10) :=
  zComp (twoFaceGroupoids Z I J) 0
    ((s.twoFace hIJ x₀).edge 0 CoarseDoubleObj.twoCorner00 rfl)
    (zEqToHom (twoFaceGroupoids Z I J) 0
      (congrArg (s.twoFace hIJ x₀).vertex CoarseDoubleObj.update_twoCorner00_zero))

/-- Right vertical arrow of the `(I, J)` 2-face `s.twoFace hIJ x₀`. -/
def ObjectiveSkeleton.twoFaceRightEdge {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool) :
    CoarseDoubleObj.mk (Z := twoFaceGroupoids Z I J)
        ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner01) ⟶
      CoarseDoubleObj.mk (Z := twoFaceGroupoids Z I J)
        ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner11) :=
  zComp (twoFaceGroupoids Z I J) 0
    ((s.twoFace hIJ x₀).edge 0 CoarseDoubleObj.twoCorner01 rfl)
    (zEqToHom (twoFaceGroupoids Z I J) 0
      (congrArg (s.twoFace hIJ x₀).vertex CoarseDoubleObj.update_twoCorner01_zero))

/-- Bottom proarrow of the `(I, J)` 2-face `s.twoFace hIJ x₀`. -/
def ObjectiveSkeleton.twoFaceBottomEdge {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool) :
    StrictDoubleCategory.Pro
      (D := CoarseDoubleObj (twoFaceGroupoids Z I J))
      (CoarseDoubleObj.mk ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner10))
      (CoarseDoubleObj.mk ((s.twoFace hIJ x₀).vertex CoarseDoubleObj.twoCorner11)) :=
  zComp (twoFaceGroupoids Z I J) 1
    ((s.twoFace hIJ x₀).edge 1 CoarseDoubleObj.twoCorner10 rfl)
    (zEqToHom (twoFaceGroupoids Z I J) 1
      (congrArg (s.twoFace hIJ x₀).vertex CoarseDoubleObj.update_twoCorner10_one))

/-- Package any 2-face `s.twoFace hIJ x₀` (`I ≠ J`) as a square in the strict double groupoid
`CoarseDoubleObj (twoFaceGroupoids Z I J)`. -/
def ObjectiveSkeleton.twoFaceSq {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool) :
    StrictDoubleCategory.Sq
      (D := CoarseDoubleObj (twoFaceGroupoids Z I J))
      (s.twoFaceTopEdge hIJ x₀) (s.twoFaceLeftEdge hIJ x₀)
      (s.twoFaceRightEdge hIJ x₀) (s.twoFaceBottomEdge hIJ x₀) :=
  ⟨s.twoFace hIJ x₀, rfl, rfl, rfl, rfl,
    (zComp_right_eqToHom_heq_local _ 1 _ _).symm,
    (zComp_right_eqToHom_heq_local _ 0 _ _).symm,
    (zComp_right_eqToHom_heq_local _ 0 _ _).symm,
    (zComp_right_eqToHom_heq_local _ 1 _ _).symm⟩

end DoubleGroupoidTwoFaces

section CoreGroupoid

/-- Core-skeleton condition: every edge `(J, u, hu)` whose source vertex `u` is not
`originVertex n` collapses its endpoints and equals the identity arrow `@CategoryStruct.id`. -/
def IsCoreSkeleton {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) : Prop :=
  ∀ (J : Fin n) (u : Fin n → Bool) (hu : u J = false), u ≠ originVertex n →
    s.vertex u = s.vertex (Function.update u J true) ∧
      HEq (s.edge J u hu) (@CategoryStruct.id B (Z J).toCategoryStruct (s.vertex u))

/-- Definitional expansion of `IsCoreSkeleton`. -/
theorem isCoreSkeleton_def {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    (s : ObjectiveSkeleton Z) :
    IsCoreSkeleton s =
      (∀ (J : Fin n) (u : Fin n → Bool) (hu : u J = false), u ≠ originVertex n →
        s.vertex u = s.vertex (Function.update u J true) ∧
          HEq (s.edge J u hu) (@CategoryStruct.id B (Z J).toCategoryStruct (s.vertex u))) := by
  rfl

@[simp]
theorem isCoreSkeleton_iff {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {s : ObjectiveSkeleton Z} :
    IsCoreSkeleton s ↔
      ∀ (J : Fin n) (u : Fin n → Bool) (hu : u J = false), u ≠ originVertex n →
        s.vertex u = s.vertex (Function.update u J true) ∧
          HEq (s.edge J u hu) (@CategoryStruct.id B (Z J).toCategoryStruct (s.vertex u)) :=
  Iff.rfl

private lemma update_ne_originVertex {n : ℕ} (u : Fin n → Bool) (J : Fin n) :
    Function.update u J true ≠ originVertex n := by
  intro h
  have hJ := congrFun h J
  rw [Function.update_self, originVertex_apply] at hJ
  exact Bool.false_ne_true.symm hJ

private lemma isCoreSkeleton_vertex_aux {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {s : ObjectiveSkeleton Z} (hs : IsCoreSkeleton s) :
    ∀ (k : ℕ) (u : Fin n → Bool),
      u ≠ originVertex n →
      (Finset.univ.filter fun J : Fin n ↦ u J = false).card = k →
      s.vertex u = s.vertex (onesVertex n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu_ne hcard
    by_cases hk : k = 0
    · subst hk
      have hall : u = onesVertex n := by
        ext J
        rw [onesVertex_apply]
        by_contra hfalse
        have huf : u J = false := Bool.eq_false_of_not_eq_true hfalse
        have hmem : J ∈ Finset.univ.filter fun K : Fin n ↦ u K = false :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ J, huf⟩
        have hpos : 0 < (Finset.univ.filter fun K : Fin n ↦ u K = false).card :=
          Finset.card_pos.mpr ⟨J, hmem⟩
        omega
      rw [hall]
    · have hpos : 0 < (Finset.univ.filter fun K : Fin n ↦ u K = false).card := by omega
      obtain ⟨J, hJ⟩ := Finset.card_pos.mp hpos
      have huJ : u J = false := (Finset.mem_filter.mp hJ).2
      let u' := Function.update u J true
      have hcard_lt : (Finset.univ.filter fun K : Fin n ↦ u' K = false).card < k := by
        rw [← hcard]
        have hsub : (Finset.univ.filter fun K : Fin n ↦ u' K = false) =
            (Finset.univ.filter fun K : Fin n ↦ u K = false).erase J := by
          ext K
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
          by_cases hKJ : K = J
          · subst hKJ; simp
          · simp [hKJ, Function.update_of_ne]
        rw [hsub]
        exact Finset.card_erase_lt_of_mem hJ
      exact (hs J u huJ hu_ne).1.trans
        (ih _ hcard_lt u' (update_ne_originVertex u J) rfl)

/-- Every vertex of a core skeleton other than `originVertex n` evaluates to `s.vertex
(onesVertex n)`. -/
theorem IsCoreSkeleton.vertex_eq_onesVertex {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {s : ObjectiveSkeleton Z} (hs : IsCoreSkeleton s) {u : Fin n → Bool}
    (hu : u ≠ originVertex n) : s.vertex u = s.vertex (onesVertex n) :=
  isCoreSkeleton_vertex_aux hs _ u hu rfl

private lemma id_heq_of_eq {B : Type u} (G : Groupoid.{v, u} B) {x y : B} (h : x = y) :
    HEq (@CategoryStruct.id B G.toCategoryStruct x)
      (@CategoryStruct.id B G.toCategoryStruct y) := by
  subst h; rfl

/-- Two core skeletons with the same endpoints and `originVertex` outgoing arrows are equal. -/
theorem IsCoreSkeleton.ext {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {s t : ObjectiveSkeleton Z} (hs : IsCoreSkeleton s) (ht : IsCoreSkeleton t)
    (h0 : s.vertex (originVertex n) = t.vertex (originVertex n))
    (h1 : s.vertex (onesVertex n) = t.vertex (onesVertex n))
    (he : ∀ J : Fin n,
      HEq (s.edge J (originVertex n) (originVertex_apply n J))
        (t.edge J (originVertex n) (originVertex_apply n J))) :
    s = t := by
  refine ObjectiveSkeleton.ext_heq (fun u ↦ ?_) (fun J u hJu ↦ ?_)
  · by_cases hu : u = originVertex n
    · subst hu; exact h0
    · exact (hs.vertex_eq_onesVertex hu).trans (h1.trans (ht.vertex_eq_onesVertex hu).symm)
  · by_cases hu : u = originVertex n
    · subst hu; exact he J
    · have hv : s.vertex u = t.vertex u :=
        (hs.vertex_eq_onesVertex hu).trans (h1.trans (ht.vertex_eq_onesVertex hu).symm)
      have hid := id_heq_of_eq (Z J) hv
      exact (hs J u hJu hu).2.trans (hid.trans (ht J u hJu hu).2.symm)

namespace CoreSkeleton

/-- Construct a core skeleton between `X` and `Y` from an `n`-tuple of arrows out of
`originVertex n`. -/
def mk {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (X Y : B)
    (f : ∀ J : Fin n, zHom Z J X Y) : ObjectiveSkeleton Z where
  vertex u := if u = originVertex n then X else Y
  edge J u _ :=
    if hu0 : u = originVertex n then
      zComp Z J (zEqToHom Z J (ite_eq_left hu0))
        (zComp Z J (f J) (zEqToHom Z J (ite_eq_right (update_ne_originVertex u J)).symm))
    else
      zEqToHom Z J ((ite_eq_right hu0).trans (ite_eq_right (update_ne_originVertex u J)).symm)

@[simp]
theorem mk_vertex_originVertex {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (X Y : B)
    (f : ∀ J : Fin n, zHom Z J X Y) :
    (mk Z X Y f).vertex (originVertex n) = X := by
  dsimp only [mk]; rw [ite_eq_left rfl]

@[simp]
theorem mk_vertex_of_ne_originVertex {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (X Y : B) (f : ∀ J : Fin n, zHom Z J X Y) {u : Fin n → Bool}
    (hu : u ≠ originVertex n) :
    (mk Z X Y f).vertex u = Y := by
  dsimp only [mk]; rw [ite_eq_right hu]

@[simp]
theorem mk_vertex_onesVertex {B : Type u} {n : ℕ} [NeZero n] (Z : Fin n → Groupoid.{v, u} B)
    (X Y : B) (f : ∀ J : Fin n, zHom Z J X Y) :
    (mk Z X Y f).vertex (onesVertex n) = Y := by
  refine mk_vertex_of_ne_originVertex Z X Y f fun h ↦ ?_
  have h0 := congrFun h 0
  rw [onesVertex_apply, originVertex_apply] at h0
  exact Bool.false_ne_true.symm h0

private lemma zEqToHom_heq_id_local {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B)
    (I : Fin n) {x y : B} (h : x = y) :
    HEq (zEqToHom Z I h) (@CategoryStruct.id B (Z I).toCategoryStruct x) := by
  subst h; rw [zEqToHom_refl, zId_def]

/-- Every skeleton constructed by `CoreSkeleton.mk` satisfies `IsCoreSkeleton`. -/
theorem isCoreSkeleton_mk {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) (X Y : B)
    (f : ∀ J : Fin n, zHom Z J X Y) : IsCoreSkeleton (mk Z X Y f) := by
  intro J u hu hu0
  refine ⟨?_, ?_⟩
  · simp [mk_vertex_of_ne_originVertex Z X Y f hu0,
      mk_vertex_of_ne_originVertex Z X Y f (update_ne_originVertex u J)]
  · dsimp only [mk]
    rw [dite_eq_right hu0]
    exact zEqToHom_heq_id_local Z J _

end CoreSkeleton

/-- Object wrapper for the core groupoid of a coarse $n$-groupoid on base `B`. -/
@[ext]
structure CoreGroupoidObj {B : Type u} {n : ℕ} (Z : Fin n → Groupoid.{v, u} B) : Type u where
  /-- Underlying base object in `B`. -/
  as : B

namespace CoreGroupoidObj

/-- Construct a core skeleton morphism `X ⟶ Y` from an `n`-tuple of arrows out of `originVertex n`.
-/
def homMk {B : Type u} {n : ℕ} [NeZero n] {Z : Fin n → Groupoid.{v, u} B}
    {X Y : CoreGroupoidObj Z} (f : ∀ J : Fin n, zHom Z J X.as Y.as) :
    {s : ObjectiveSkeleton Z // IsCoreSkeleton s ∧
      s.vertex (originVertex n) = X.as ∧ s.vertex (onesVertex n) = Y.as} :=
  ⟨CoreSkeleton.mk Z X.as Y.as f,
    CoreSkeleton.isCoreSkeleton_mk Z X.as Y.as f,
    CoreSkeleton.mk_vertex_originVertex Z X.as Y.as f,
    CoreSkeleton.mk_vertex_onesVertex Z X.as Y.as f⟩

/-- Extract the `J`-th outgoing arrow from `originVertex n` in a core skeleton morphism. -/
def coreArrow {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {X Y : CoreGroupoidObj Z}
    (s : {s : ObjectiveSkeleton Z // IsCoreSkeleton s ∧
      s.vertex (originVertex n) = X.as ∧ s.vertex (onesVertex n) = Y.as})
    (J : Fin n) : zHom Z J X.as Y.as :=
  zComp Z J (zEqToHom Z J s.2.2.1.symm)
    (zComp Z J (s.1.edge J (originVertex n) (originVertex_apply n J))
      (zEqToHom Z J ((s.2.1.vertex_eq_onesVertex (update_ne_originVertex _ J)).trans
        s.2.2.2)))

/-- `coreArrow s J` is heterogeneously equal to `s.1.edge J (originVertex n) _`. -/
theorem coreArrow_heq {B : Type u} {n : ℕ} {Z : Fin n → Groupoid.{v, u} B}
    {X Y : CoreGroupoidObj Z}
    (s : {s : ObjectiveSkeleton Z // IsCoreSkeleton s ∧
      s.vertex (originVertex n) = X.as ∧ s.vertex (onesVertex n) = Y.as})
    (J : Fin n) :
    HEq (coreArrow s J) (s.1.edge J (originVertex n) (originVertex_apply n J)) :=
  zEqToHom_sandwich_heq Z J s.2.2.1.symm _ _

/-- Evaluating `coreArrow` on a core skeleton constructed via `homMk` recovers `f J`. -/
@[simp]
theorem coreArrow_homMk {B : Type u} {n : ℕ} [NeZero n] {Z : Fin n → Groupoid.{v, u} B}
    {X Y : CoreGroupoidObj Z} (f : ∀ J : Fin n, zHom Z J X.as Y.as) (J : Fin n) :
    coreArrow (homMk f) J = f J := by
  refine eq_of_heq ((coreArrow_heq _ J).trans ?_)
  dsimp only [homMk, CoreSkeleton.mk]
  rw [dite_eq_left rfl]
  exact zEqToHom_sandwich_heq Z J _ _ (f J)

/-- Every core skeleton morphism `s` equals `homMk (coreArrow s)`. -/
theorem homMk_coreArrow {B : Type u} {n : ℕ} [NeZero n] {Z : Fin n → Groupoid.{v, u} B}
    {X Y : CoreGroupoidObj Z}
    (s : {s : ObjectiveSkeleton Z // IsCoreSkeleton s ∧
      s.vertex (originVertex n) = X.as ∧ s.vertex (onesVertex n) = Y.as}) :
    homMk (coreArrow s) = s := by
  refine Subtype.ext <| IsCoreSkeleton.ext (homMk (coreArrow s)).2.1 s.2.1
    ((homMk (coreArrow s)).2.2.1.trans s.2.2.1.symm)
    ((homMk (coreArrow s)).2.2.2.trans s.2.2.2.symm) fun J ↦ ?_
  have h1 := coreArrow_heq (homMk (coreArrow s)) J
  rw [coreArrow_homMk] at h1
  exact h1.symm.trans (coreArrow_heq s J)

/-- Two core skeleton morphisms with equal `coreArrow`s are equal. -/
theorem eq_of_coreArrow_eq {B : Type u} {n : ℕ} [NeZero n] {Z : Fin n → Groupoid.{v, u} B}
    {X Y : CoreGroupoidObj Z}
    {s t : {s : ObjectiveSkeleton Z // IsCoreSkeleton s ∧
      s.vertex (originVertex n) = X.as ∧ s.vertex (onesVertex n) = Y.as}}
    (h : ∀ J : Fin n, coreArrow s J = coreArrow t J) : s = t := by
  rw [← homMk_coreArrow s, ← homMk_coreArrow t]
  exact congrArg homMk (funext h)

/-- Core `CategoryTheory.Groupoid` instance for `[NeZero n]` whose morphisms `X ⟶ Y` are
core skeletons with source vertex `X.as` and remaining vertices equal to `Y.as`. -/
instance instGroupoid {B : Type u} {n : ℕ} [NeZero n] (Z : Fin n → Groupoid.{v, u} B) :
    Groupoid.{max u v, u} (CoreGroupoidObj Z) where
  Hom X Y := {s : ObjectiveSkeleton Z // IsCoreSkeleton s ∧
    s.vertex (originVertex n) = X.as ∧ s.vertex (onesVertex n) = Y.as}
  id X := homMk (fun J ↦ zId Z J X.as)
  comp s t := homMk (fun J ↦ zComp Z J (coreArrow s J) (coreArrow t J))
  inv s := homMk (fun J ↦ zInv Z J (coreArrow s J))
  id_comp s := eq_of_coreArrow_eq fun J ↦ by simp [coreArrow_homMk]
  comp_id s := eq_of_coreArrow_eq fun J ↦ by simp [coreArrow_homMk]
  assoc s t r := eq_of_coreArrow_eq fun J ↦ by simp [coreArrow_homMk, zComp_assoc]
  inv_comp s := eq_of_coreArrow_eq fun J ↦ by simp [coreArrow_homMk]
  comp_inv s := eq_of_coreArrow_eq fun J ↦ by simp [coreArrow_homMk]

/-- Composition in the core groupoid acts by `zComp` on `coreArrow`. -/
@[simp]
theorem coreArrow_comp {B : Type u} {n : ℕ} [NeZero n] {Z : Fin n → Groupoid.{v, u} B}
    {X Y W : CoreGroupoidObj Z} (s : X ⟶ Y) (t : Y ⟶ W) (J : Fin n) :
    coreArrow (s ≫ t) J = zComp Z J (coreArrow s J) (coreArrow t J) :=
  coreArrow_homMk (fun K ↦ zComp Z K (coreArrow s K) (coreArrow t K)) J

end CoreGroupoidObj

section NonVacuityWitnesses

/-- Concrete non-trivial two-object non-abelian groupoid witness on
`InducedCategory (SingleObj (Equiv.Perm (Fin 3))) (fun _ : Bool ↦ SingleObj.star _)`:
the core groupoid `CoreGroupoidObj` has distinct objects (`false ≠ true`) and non-commuting
endomorphisms at `false`. -/
theorem exists_coreGroupoid_nontrivial_perm_fin_three :
    let B := InducedCategory (SingleObj (Equiv.Perm (Fin 3))) (fun _ : Bool ↦ SingleObj.star _)
    let Z : Fin 2 → Groupoid.{0, 0} B := fun _ ↦ inferInstance
    ∃ (X Y : CoreGroupoidObj Z) (f g : X ⟶ X), X ≠ Y ∧ f ≫ g ≠ g ≫ f := by
  let B := InducedCategory (SingleObj (Equiv.Perm (Fin 3))) (fun _ : Bool ↦ SingleObj.star _)
  let Z : Fin 2 → Groupoid.{0, 0} B := fun _ ↦ inferInstance
  let X : CoreGroupoidObj Z := CoreGroupoidObj.mk (false : B)
  let Y : CoreGroupoidObj Z := CoreGroupoidObj.mk (true : B)
  let σ₁ : zHom Z 0 (false : B) (false : B) := ⟨Equiv.swap (0 : Fin 3) 1⟩
  let σ₂ : zHom Z 0 (false : B) (false : B) := ⟨Equiv.swap (1 : Fin 3) 2⟩
  let f : X ⟶ X := CoreGroupoidObj.homMk (fun J ↦ if J = 0 then σ₁ else zId Z J X.as)
  let g : X ⟶ X := CoreGroupoidObj.homMk (fun J ↦ if J = 0 then σ₂ else zId Z J X.as)
  refine ⟨X, Y, f, g, fun h ↦ Bool.false_ne_true (congrArg CoreGroupoidObj.as h), fun heq ↦ ?_⟩
  have h0 := congrArg (fun m : X ⟶ X ↦ CoreGroupoidObj.coreArrow m 0) heq
  simp only [CoreGroupoidObj.coreArrow_comp, CoreGroupoidObj.coreArrow_homMk, zComp_def,
    ↓reduceIte, f, g] at h0
  have heval : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 0) =
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) :=
    Equiv.Perm.ext_iff.mp (congrArg InducedCategory.Hom.hom h0) 0
  revert heval
  decide

/-- Concrete non-vacuity witness for `exists_tuple_not_objectiveSkeleton_of_not_isPreconnected`
on `Discrete Bool`. -/
theorem exists_tuple_not_objectiveSkeleton_discrete_bool :
    ∃ W : Fin (2 ^ 1) → Discrete Bool,
      ∀ s : ObjectiveSkeleton (fun _ : Fin 1 ↦ (inferInstance : Groupoid (Discrete Bool))),
        s.tuple ≠ W := by
  refine exists_tuple_not_objectiveSkeleton_of_not_isPreconnected
    (fun _ : Fin 1 ↦ (inferInstance : Groupoid (Discrete Bool))) ⟨0, fun hpre ↦ ?_⟩
  obtain ⟨f⟩ := (Groupoid.isPreconnected_iff_forall_nonempty_hom (Discrete Bool)).mp hpre
    (Discrete.mk false) (Discrete.mk true)
  exact Bool.false_ne_true (Discrete.eq_of_hom f)

end NonVacuityWitnesses

end CoreGroupoid

end Papers.arxiv_2409_10730
