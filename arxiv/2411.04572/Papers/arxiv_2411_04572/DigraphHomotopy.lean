module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04572.CompleteDigraphHomology
public import Papers.arxiv_2411_04572.OSCHomotopy
public import Papers.arxiv_2411_04572.PathHomotopy
import Mathlib.Tactic.Abel

/-!
# Homotopy Systems on Directed Graphs via Allowed Paths and Directed Flag Complexes

Pull-back systems of one-step homotopies on simple directed graphs along `allowedWkFunctor` and
`dFlTcFunctor`, box and cross cylinder digraphs, reciprocal-edge obstructions, and homology
non-equivalence (`arXiv:2411.04572v1`, Sections 5.1–5.2, lines 1455–1894), proved
under standard Lean axioms.

## Main declarations

- `unitIntervalDigraph`, `boxProduct`, `allowedPathComplex_boxProduct_unitInterval`,
  `exists_isOneStepHomotopy_allowedWkFunctor_iff`, `wkDgrCylFunctor`, `sysAllowed`,
  `sysAllowed_eq_pullback`, `sysAllowed_oneStep_iff_forall_adjOrEq`.
- `crossProduct`, `oscCyl_dFl_not_le_dFl_boxProduct`, `oscCyl_dFl_le_dFl_crossProduct_unitInterval`,
  `crossProduct_unitInterval_le_of_cylinder_dFl_le`, `recipCylTriples`,
  `dFl_crossProduct_simplices_two_sdiff_oscCyl`, `exists_recipCylTriple_isFace_of_mem_sdiff`,
  `oscCyl_dFl_eq_dFl_crossProduct_iff_isOriented`.
- `isZero_dFl_crossProduct_completeDigraph_finTwo_homology_one`,
  `exists_digraph_cyl_dFl_not_homotopyEquiv_crossProduct`.
- `exists_isOneStepHomotopy_dFlTcFunctor_iff`, `IsDFlOneStep`, `sysDFl`, `sysDFl_eq_pullback`,
  `isTransitive_sysDFl`, `sysDFl_homotopic_imp_sysAllowed`, `oriented_oneStep_iff_crossProduct_tc`.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory Limits

universe u v w

private lemma fin_succAbove_val {n : ℕ} (m : Fin (n + 1)) (j : Fin n) :
    (m.succAbove j).1 = if j.1 < m.1 then j.1 else j.1 + 1 := by
  by_cases h : j.1 < m.1
  · rw [Fin.succAbove_of_castSucc_lt m j h, Fin.val_castSucc]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc m j (Nat.le_of_not_lt h), Fin.val_succ]; simp [h]

private lemma finTwo_monotone_cases {k : ℕ} (β : Fin (k + 1) → Fin 2)
    (hβ : ∀ i : Fin k, β i.castSucc ≤ β i.succ) :
    (∀ j, β j = 0) ∨ (∀ j, β j = 1) ∨
      ∃ i : Fin k, ∀ j : Fin (k + 1), β j = if j.1 ≤ i.1 then 0 else 1 := by
  induction k with
  | zero =>
    match h : β 0 with
    | 0 => exact .inl fun j ↦ Fin.eq_zero j ▸ h
    | 1 => exact .inr (.inl fun j ↦ Fin.eq_zero j ▸ h)
  | succ k ih =>
    rcases ih (fun j ↦ β j.castSucc) (fun i ↦ hβ i.castSucc) with hz | ho | ⟨i, hi⟩
    · match hl : β (Fin.last (k + 1)) with
      | 0 => exact .inl (Fin.lastCases hl hz)
      | 1 => exact .inr (.inr ⟨Fin.last k, Fin.lastCases (by simp [hl])
          fun j ↦ by simp [hz j, Nat.le_of_lt_succ j.isLt]⟩)
    · have h := hβ (Fin.last k); rw [ho (Fin.last k), Fin.succ_last] at h
      have hl : β (Fin.last (k + 1)) = 1 := by
        match hx : β (Fin.last (k + 1)) with
        | 1 => rfl | 0 => rw [hx] at h; exact absurd h (by decide)
      exact .inr (.inl (Fin.lastCases hl ho))
    · have h := hβ (Fin.last k)
      have hk : β (Fin.last k).castSucc = 1 := by rw [hi (Fin.last k)]; simp [Nat.not_le.mpr i.isLt]
      rw [hk, Fin.succ_last] at h
      have hl : β (Fin.last (k + 1)) = 1 := by
        match hx : β (Fin.last (k + 1)) with
        | 1 => rfl | 0 => rw [hx] at h; exact absurd h (by decide)
      refine .inr (.inr ⟨i.castSucc, Fin.lastCases ?_ fun j ↦ by simpa using hi j⟩)
      simp [hl, Nat.not_le.mpr (lt_trans i.isLt (Nat.lt_succ_self k))]

private lemma eq_deleteVertex_cylStep {V : Type u} {l : ℕ} (q : ElementaryPath (V × Fin 2) (l + 1))
    (i₀ : Fin (l + 1)) (hsnd : ∀ j : Fin (l + 2), (q j).2 = if j.1 ≤ i₀.1 then 0 else 1)
    (hmid : (q i₀.castSucc).1 = (q i₀.succ).1) :
    q = ((q.map Prod.fst).deleteVertex i₀.succ).cylStep ⟨i₀.1, i₀.isLt⟩ :=
  ElementaryPath.ext fun j ↦ Prod.ext
    (by
      dsimp only [ElementaryPath.cylStep_apply, ElementaryPath.deleteVertex_apply,
        ElementaryPath.map_apply]
      by_cases hj : j.1 ≤ i₀.1
      · simp only [hj, ↓reduceIte]; exact congrArg (fun r ↦ (q r).1)
          (Fin.ext (by simp only [fin_succAbove_val, Fin.val_succ]; split_ifs <;> omega))
      · simp only [hj, ↓reduceIte]
        by_cases hjeq : j.1 = i₀.1 + 1
        · rw [show i₀.succ.succAbove ⟨j.1 - 1, _⟩ = i₀.castSucc from Fin.ext
            (by simp only [fin_succAbove_val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega),
            show j = i₀.succ from Fin.ext hjeq]; exact hmid.symm
        · exact congrArg (fun r ↦ (q r).1)
            (Fin.ext (by simp only [fin_succAbove_val, Fin.val_succ]; split_ifs <;> omega)))
    (hsnd j)

/-! ### Section 5.1: Standard unit interval, box product, and allowed path homotopy -/

/-- The standard unit interval digraph `I` on `Fin 2` whose unique directed edge is `0 → 1`. -/
@[expose] def unitIntervalDigraph : Digraph (Fin 2) where Adj x y := x = 0 ∧ y = 1
lemma unitIntervalDigraph_def : unitIntervalDigraph = ⟨fun x y : Fin 2 ↦ x = 0 ∧ y = 1⟩ := rfl
@[simp, grind =] theorem unitIntervalDigraph_adj {x y : Fin 2} :
    unitIntervalDigraph.Adj x y ↔ x = 0 ∧ y = 1 := .rfl
/-- `unitIntervalDigraph` has no self-loops. -/
theorem isLoopless_unitIntervalDigraph : unitIntervalDigraph.IsLoopless :=
  fun _ ⟨h0, h1⟩ ↦ Fin.zero_ne_one (h0.symm.trans h1)
/-- `unitIntervalDigraph` is oriented (contains no reciprocal edges). -/
theorem isOriented_unitIntervalDigraph : unitIntervalDigraph.IsOriented :=
  isOriented_iff_not_hasReciprocalEdge.mpr fun _ _ ⟨⟨h0, _⟩, ⟨_, h1⟩⟩ ↦
    Fin.zero_ne_one (h0.symm.trans h1)
theorem adjOrEq_unitIntervalDigraph_iff {x y : Fin 2} :
    adjOrEq unitIntervalDigraph x y ↔ x ≤ y := by
  rw [adjOrEq_iff, unitIntervalDigraph_adj]; match x, y with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide

/-- Box product `G ⊡ H` of two digraphs on `V × W`. -/
@[expose] def boxProduct {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) :
    Digraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)
lemma boxProduct_def {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) :
    boxProduct G H =
      ⟨fun p q : V × W ↦ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)⟩ := rfl
@[simp, grind =] theorem boxProduct_adj {V : Type u} {W : Type v} {G : Digraph V} {H : Digraph W}
    {p q : V × W} :
    (boxProduct G H).Adj p q ↔ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2) := .rfl
/-- The box product of two loopless digraphs is loopless. -/
theorem IsLoopless.boxProduct {V : Type u} {W : Type v} {G : Digraph V} {H : Digraph W}
    (hG : G.IsLoopless) (hH : H.IsLoopless) : (boxProduct G H).IsLoopless :=
  fun p hp ↦ hp.elim (fun h ↦ hH p.2 h.2) (fun h ↦ hG p.1 h.1)

/-- Weak digraph maps are functorial with respect to `boxProduct`. -/
theorem IsWeakDigraphMap.boxProduct {V₁ V₂ W₁ W₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {H₁ : Digraph W₁} {H₂ : Digraph W₂} {f : V₁ → V₂} {g : W₁ → W₂}
    (hf : IsWeakDigraphMap G₁ G₂ f) (hg : IsWeakDigraphMap H₁ H₂ g) :
    IsWeakDigraphMap (Papers.arxiv_2411_04572.boxProduct G₁ H₁)
      (Papers.arxiv_2411_04572.boxProduct G₂ H₂) (Prod.map f g) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · exact (hg hy).elim (fun hgy ↦ .inl (Prod.ext (congrArg f hx) hgy))
      (fun hgy ↦ .inr (.inl ⟨congrArg f hx, hgy⟩))
  · exact (hf hx).elim (fun hfx ↦ .inl (Prod.ext hfx (congrArg g hy)))
      (fun hfx ↦ .inr (.inr ⟨hfx, congrArg g hy⟩))

/-- Strong digraph maps are functorial with respect to `boxProduct`. -/
theorem IsStrongDigraphMap.boxProduct {V₁ V₂ W₁ W₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {H₁ : Digraph W₁} {H₂ : Digraph W₂} {f : V₁ → V₂} {g : W₁ → W₂}
    (hf : IsStrongDigraphMap G₁ G₂ f) (hg : IsStrongDigraphMap H₁ H₂ g) :
    IsStrongDigraphMap (Papers.arxiv_2411_04572.boxProduct G₁ H₁)
      (Papers.arxiv_2411_04572.boxProduct G₂ H₂) (Prod.map f g) :=
  fun _ _ h ↦ h.imp (fun ⟨hx, hy⟩ ↦ ⟨congrArg f hx, hg hy⟩)
    (fun ⟨hx, hy⟩ ↦ ⟨hf hx, congrArg g hy⟩)

/-- Zero-endpoint inclusion `cylIn₀` is a strong digraph map into `boxProduct G I`. -/
theorem isStrongDigraphMap_cylIn₀ {V : Type u} (G : Digraph V) :
    IsStrongDigraphMap G (boxProduct G unitIntervalDigraph) cylIn₀ := fun _ _ huv ↦ .inr ⟨huv, rfl⟩
/-- One-endpoint inclusion `cylIn₁` is a strong digraph map into `boxProduct G I`. -/
theorem isStrongDigraphMap_cylIn₁ {V : Type u} (G : Digraph V) :
    IsStrongDigraphMap G (boxProduct G unitIntervalDigraph) cylIn₁ := fun _ _ huv ↦ .inr ⟨huv, rfl⟩
/-- Projection `cylProj` from `boxProduct G unitIntervalDigraph` to `G` is a weak digraph map. -/
theorem isWeakDigraphMap_cylProj {V : Type u} (G : Digraph V) :
    IsWeakDigraphMap (boxProduct G unitIntervalDigraph) G cylProj :=
  fun _ _ h ↦ h.elim (fun ⟨hx, _⟩ ↦ .inl hx) (fun ⟨hx, _⟩ ↦ .inr hx)

/-- `allowedPathComplex (boxProduct G unitIntervalDigraph) = (allowedPathComplex G).cylinder`. -/
theorem allowedPathComplex_boxProduct_unitInterval {V : Type u} (G : Digraph V) :
    allowedPathComplex (boxProduct G unitIntervalDigraph) = (allowedPathComplex G).cylinder := by
  refine le_antisymm (fun k q hq ↦ ?_) (fun k q hq ↦ ?_)
  · have hstep_snd : ∀ i : Fin k, (q i.castSucc).2 ≤ (q i.succ).2 := fun i ↦ by
      rcases hq i with ⟨-, h0, h1⟩ | ⟨-, heq⟩; · rw [h0, h1]; decide
      · rw [heq]
    rcases finTwo_monotone_cases (fun j ↦ (q j).2) hstep_snd with hz | ho | ⟨i₀, hsnd⟩
    · have hp : q.map Prod.fst ∈ (allowedPathComplex G).paths k := fun i ↦
        ((hq i).resolve_left fun ⟨_, _, h1⟩ ↦ Fin.zero_ne_one ((hz _).symm.trans h1)).1
      have hq_eq : q = (q.map Prod.fst).cylLeft := ElementaryPath.ext fun j ↦ Prod.ext rfl (hz j)
      exact hq_eq ▸ PathComplex.CylinderPath.left hp
    · have hp : q.map Prod.fst ∈ (allowedPathComplex G).paths k := fun i ↦
        ((hq i).resolve_left fun ⟨_, h0, _⟩ ↦ Fin.zero_ne_one (h0.symm.trans (ho _))).1
      have hq_eq : q = (q.map Prod.fst).cylRight := ElementaryPath.ext fun j ↦ Prod.ext rfl (ho j)
      exact hq_eq ▸ PathComplex.CylinderPath.right hp
    · cases k with
      | zero => exact Fin.elim0 i₀
      | succ l =>
        have hmid : (q i₀.castSucc).1 = (q i₀.succ).1 :=
          ((hq i₀).resolve_right fun ⟨_, heq⟩ ↦ by
            simp [hsnd, show ¬ i₀.1 + 1 ≤ i₀.1 by omega] at heq).1
        have hadj_ne : ∀ m : Fin (l + 1), m ≠ i₀ → G.Adj (q m.castSucc).1 (q m.succ).1 :=
          fun m hm ↦ ((hq m).resolve_left fun ⟨_, h0, h1⟩ ↦ hm (Fin.ext (by
            have h0' := hsnd m.castSucc; have h1' := hsnd m.succ
            rw [h0] at h0'; rw [h1] at h1'; dsimp at h0' h1'
            split_ifs at h0' h1' <;> omega))).1
        have hp' : (q.map Prod.fst).deleteVertex i₀.succ ∈ (allowedPathComplex G).paths l :=
          fun r ↦ by
            dsimp only [ElementaryPath.deleteVertex_apply, ElementaryPath.map_apply]
            by_cases hr : r.1 < i₀.1
            · convert hadj_ne ⟨r.1, by omega⟩
                (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) using 1 <;>
                exact congrArg (fun x ↦ (q x).1)
                  (Fin.ext (by rw [fin_succAbove_val]; dsimp; split_ifs <;> omega))
            · have hr1 := hadj_ne ⟨r.1 + 1, by omega⟩
                (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              by_cases hreq : r.1 = i₀.1
              · rw [show i₀.succ.succAbove r.castSucc = i₀.castSucc from
                  Fin.ext (by rw [fin_succAbove_val]; dsimp; split_ifs <;> omega), hmid]
                convert hr1 using 1 <;> exact congrArg (fun x ↦ (q x).1)
                  (Fin.ext (by (try rw [fin_succAbove_val]); dsimp; (try split_ifs) <;> omega))
              · convert hr1 using 1 <;> exact congrArg (fun x ↦ (q x).1)
                  (Fin.ext (by rw [fin_succAbove_val]; dsimp; split_ifs <;> omega))
        exact eq_deleteVertex_cylStep q i₀ hsnd hmid ▸
          PathComplex.CylinderPath.step hp' ⟨i₀.1, i₀.isLt⟩
  · cases hq with
    | left hp | right hp => exact fun i ↦ .inr ⟨hp i, rfl⟩
    | @step m p hp s =>
      intro j; by_cases hj1 : j.1 + 1 ≤ s.1
      · refine .inr ⟨?_, by simp [ElementaryPath.cylStep_apply, hj1, show j.1 ≤ s.1 by omega]⟩
        convert hp ⟨j.1, by have := s.isLt; omega⟩ using 2 <;>
          simp [ElementaryPath.cylStep_apply, hj1, show j.1 ≤ s.1 by omega]
      · by_cases hj0 : j.1 = s.1
        · obtain rfl : j = s := Fin.ext hj0
          rw [boxProduct_adj, ElementaryPath.cylStep_castSucc_self,
            ElementaryPath.cylStep_succ_self]; exact .inl ⟨rfl, rfl, rfl⟩
        · have hgt : s.1 < j.1 := by omega
          have hgt1 : s.1 < j.1 + 1 := by omega
          refine .inr ⟨?_, by
            simp [ElementaryPath.cylStep_apply, Nat.not_le.mpr hgt, Nat.not_le.mpr hgt1]⟩
          convert hp ⟨j.1 - 1, by have := j.isLt; omega⟩ using 1 <;>
            (dsimp only [ElementaryPath.cylStep_apply, Fin.val_castSucc, Fin.val_succ]
             split_ifs <;> first | omega | rfl | exact congrArg p (Fin.ext (by dsimp; omega)))

/-- Characterization of one-step `sysWkRPC`-homotopies between `allowedWkFunctor` images. -/
theorem exists_isOneStepHomotopy_allowedWkFunctor_iff {X Y : WkDgr.{u}} (f g : X ⟶ Y)
    (F : X.V × Fin 2 → Y.V) :
    (∃ H : wkRPCCylFunctor.cyl.obj (allowedWkFunctor.obj X) ⟶ allowedWkFunctor.obj Y,
        H.toFun = F ∧
          wkRPCCylFunctor.IsOneStepHomotopy (allowedWkFunctor.map f) (allowedWkFunctor.map g) H) ↔
      IsWeakDigraphMap (boxProduct X.digraph unitIntervalDigraph) Y.digraph F ∧
        (∀ v, F (v, 0) = f.toFun v) ∧ (∀ v, F (v, 1) = g.toFun v) := by
  rw [isWeakDigraphMap_iff_isWeakPathMorphism_allowedPathComplex,
    allowedPathComplex_boxProduct_unitInterval]
  exact ⟨fun ⟨H, hHF, h0, h1⟩ ↦ hHF ▸ ⟨H.isWeakPathMorphism,
      fun v ↦ congrFun (congrArg WkRPC.Hom.toFun h0) v,
      fun v ↦ congrFun (congrArg WkRPC.Hom.toFun h1) v⟩,
    fun ⟨hF, h0, h1⟩ ↦ ⟨⟨F, hF⟩, rfl, WkRPC.Hom.ext (funext h0), WkRPC.Hom.ext (funext h1)⟩⟩

/-- Box-product cylinder functor `X ↦ X ⊡ I` on `WkDgr`. -/
def wkDgrCylFunctor : CylinderFunctor WkDgr.{u} where
  cyl :=
    { obj := fun X ↦ ⟨X.V × Fin 2, boxProduct X.digraph unitIntervalDigraph,
        IsLoopless.boxProduct X.isLoopless isLoopless_unitIntervalDigraph⟩
      map := fun f ↦ ⟨Prod.map f.toFun id,
        f.isWeakDigraphMap.boxProduct (isWeakDigraphMap_id unitIntervalDigraph)⟩
      map_id := fun _ ↦ WkDgr.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl)
      map_comp := fun _ _ ↦ WkDgr.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl) }
  ι₀ := { app := fun X ↦ ⟨cylIn₀, (isStrongDigraphMap_cylIn₀ X.digraph).isWeakDigraphMap⟩ }
  ι₁ := { app := fun X ↦ ⟨cylIn₁, (isStrongDigraphMap_cylIn₁ X.digraph).isWeakDigraphMap⟩ }
  ρ := { app := fun X ↦ ⟨cylProj, isWeakDigraphMap_cylProj X.digraph⟩ }
  ι₀_ρ := NatTrans.ext (funext fun _ ↦ WkDgr.Hom.ext (funext fun _ ↦ rfl))
  ι₁_ρ := NatTrans.ext (funext fun _ ↦ WkDgr.Hom.ext (funext fun _ ↦ rfl))

/-- System of one-step homotopies `Sys[𝒜]` on `WkDgr` induced by `wkDgrCylFunctor`. -/
def sysAllowed : OneStepSystem WkDgr.{u} := wkDgrCylFunctor.toOneStepSystem
/-- `sysAllowed` is a transitive system of one-step homotopies on `WkDgr`. -/
theorem isTransitive_sysAllowed : sysAllowed.{u}.IsTransitive :=
  wkDgrCylFunctor.isTransitive_toOneStepSystem

/-- The pull-back of `sysWkRPC` along `allowedWkFunctor` coincides with `sysAllowed`. -/
theorem sysAllowed_eq_pullback : sysWkRPC.{u}.pullback allowedWkFunctor = sysAllowed.{u} := by
  apply OneStepSystem.ext_oneStep; intro X Y f g
  rw [OneStepSystem.pullback_oneStep_iff_of_refl
    (S := sysWkRPC) (fun ⦃_ _⦄ ↦ wkRPCCylFunctor.oneStep_refl)]
  change (∃ H, wkRPCCylFunctor.IsOneStepHomotopy _ _ H) ↔
    ∃ F, wkDgrCylFunctor.IsOneStepHomotopy f g F
  exact ⟨fun ⟨H, hH⟩ ↦ let ⟨hF, h0, h1⟩ :=
      (exists_isOneStepHomotopy_allowedWkFunctor_iff f g H.toFun).mp ⟨H, rfl, hH⟩
    ⟨⟨H.toFun, hF⟩, WkDgr.Hom.ext (funext h0), WkDgr.Hom.ext (funext h1)⟩,
    fun ⟨F, h0, h1⟩ ↦ let ⟨H, _, hH⟩ := (exists_isOneStepHomotopy_allowedWkFunctor_iff
      f g F.toFun).mpr ⟨F.isWeakDigraphMap, fun v ↦ congrFun (congrArg WkDgr.Hom.toFun h0) v,
        fun v ↦ congrFun (congrArg WkDgr.Hom.toFun h1) v⟩; ⟨H, hH⟩⟩

/-- Pointwise characterization of one-step `sysAllowed`-homotopies. -/
theorem sysAllowed_oneStep_iff_forall_adjOrEq {X Y : WkDgr.{u}} {f g : X ⟶ Y} :
    sysAllowed.OneStep f g ↔ ∀ x : X.V, adjOrEq Y.digraph (f.toFun x) (g.toFun x) := by
  change (∃ F, wkDgrCylFunctor.IsOneStepHomotopy f g F) ↔ _
  refine ⟨fun ⟨F, h0, h1⟩ x ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : F.toFun (x, 0) = f.toFun x := congrFun (congrArg WkDgr.Hom.toFun h0) x
    have hx1 : F.toFun (x, 1) = g.toFun x := congrFun (congrArg WkDgr.Hom.toFun h1) x
    exact hx0 ▸ hx1 ▸ F.isWeakDigraphMap (.inl ⟨rfl, rfl, rfl⟩)
  · refine ⟨⟨fun ⟨x, b⟩ ↦ match b with | 0 => f.toFun x | 1 => g.toFun x, ?_⟩,
      WkDgr.Hom.ext (funext fun _ ↦ rfl), WkDgr.Hom.ext (funext fun _ ↦ rfl)⟩
    rintro ⟨u, a⟩ ⟨v, b⟩ (⟨huv, ha, hb⟩ | ⟨huv, hab⟩)
    · subst huv ha hb; exact h u
    · subst hab
      match a with | 0 => exact f.isWeakDigraphMap huv | 1 => exact g.isWeakDigraphMap huv

/-- `sysAllowed`-homotopic weak digraph maps induce identical maps on path homology. -/
theorem sysAllowed_homology_map_eq (𝔽 : Type v) [Field 𝔽] {X Y : WkDgr.{u}} {f g : X ⟶ Y}
    (h : sysAllowed.Homotopic f g) (k : ℕ) :
    (allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 k).map f =
      (allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 k).map g :=
  pullback_sysWkRPC_homology_map_eq 𝔽 allowedWkFunctor (sysAllowed_eq_pullback ▸ h) k

/-- `sysAllowed`-homotopy equivalent digraphs have isomorphic path homology in every degree. -/
theorem sysAllowed_homology_iso (𝔽 : Type v) [Field 𝔽] {X Y : WkDgr.{u}}
    (h : sysAllowed.ObjHomotopyEquiv X Y) (k : ℕ) :
    Nonempty (((allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 k).obj X) ≅
      ((allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 k).obj Y)) :=
  pullback_sysWkRPC_homology_iso 𝔽 allowedWkFunctor (sysAllowed_eq_pullback ▸ h) k

/-! ### Section 5.2: Cross product, minimal cylinder containment, and reciprocal-edge obstruction -/

/-- Whenever `G` has an edge `u → v` with `u ≠ v`, `oscCyl (dFl G) ≤ dFl (G ⊡ I)` fails. -/
theorem oscCyl_dFl_not_le_dFl_boxProduct {V : Type u} {G : Digraph V} {u v : V}
    (huv : G.Adj u v) (hne : u ≠ v) :
    ElementaryPath.pair (u, 0) (v, 1) ∈
        (oscCyl (dFl G)).simplices 1 \ (dFl (boxProduct G unitIntervalDigraph)).simplices 1 ∧
      ¬ (oscCyl (dFl G) ≤ dFl (boxProduct G unitIntervalDigraph)) := by
  have hj : (ElementaryPath.pair u v).cylJump 0 = ElementaryPath.pair (u, 0) (v, 1) :=
    ElementaryPath.ext fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ | 1, _ => rfl
  have hmem : ElementaryPath.pair (u, 0) (v, 1) ∈
      (oscCyl (dFl G)).simplices 1 \ (dFl (boxProduct G unitIntervalDigraph)).simplices 1 :=
    ⟨hj ▸ cylJump_mem_oscCyl (pair_mem_dFl_iff.mpr ⟨hne, huv⟩) 0,
      fun h ↦ (pair_mem_dFl_iff.mp h).2.elim (fun c ↦ hne c.1) fun c ↦ Fin.zero_ne_one c.2⟩
  exact ⟨hmem, fun hle ↦ hmem.2 (hle 1 _ hmem.1)⟩

/-- Cross product `G × H` of two digraphs on `V × W`. -/
@[expose] def crossProduct {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) :
    Digraph (V × W) where
  Adj p q := adjOrEq G p.1 q.1 ∧ adjOrEq H p.2 q.2 ∧ p ≠ q
lemma crossProduct_def {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) :
    crossProduct G H = ⟨fun p q : V × W ↦ adjOrEq G p.1 q.1 ∧ adjOrEq H p.2 q.2 ∧ p ≠ q⟩ := rfl
@[simp, grind =] theorem crossProduct_adj {V : Type u} {W : Type v} {G : Digraph V} {H : Digraph W}
    {p q : V × W} :
    (crossProduct G H).Adj p q ↔ adjOrEq G p.1 q.1 ∧ adjOrEq H p.2 q.2 ∧ p ≠ q := .rfl
/-- `crossProduct G H` is unconditionally loopless for all digraphs `G` and `H`. -/
theorem isLoopless_crossProduct {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) :
    (crossProduct G H).IsLoopless := fun _ h ↦ h.2.2 rfl

theorem adjOrEq_crossProduct_iff {V : Type u} {W : Type v} {G : Digraph V} {H : Digraph W}
    {p q : V × W} :
    adjOrEq (crossProduct G H) p q ↔ adjOrEq G p.1 q.1 ∧ adjOrEq H p.2 q.2 := by
  refine ⟨fun h ↦ h.elim (fun e ↦ e ▸ ⟨adjOrEq_refl _ _, adjOrEq_refl _ _⟩)
    fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  by_cases hpq : p = q; · exact .inl hpq
  · exact .inr ⟨h1, h2, hpq⟩

/-- On loopless digraphs `G` and `H`, `boxProduct G H ≤ crossProduct G H`. -/
theorem boxProduct_le_crossProduct {V : Type u} {W : Type v} {G : Digraph V} {H : Digraph W}
    (hG : G.IsLoopless) (hH : H.IsLoopless) : boxProduct G H ≤ crossProduct G H :=
  fun _ _ h ↦ h.elim
    (fun ⟨hx, hy⟩ ↦ ⟨.inl hx, .inr hy, fun e ↦ hH.ne_of_adj hy (congrArg Prod.snd e)⟩)
    fun ⟨hx, hy⟩ ↦ ⟨.inr hx, .inl hy, fun e ↦ hG.ne_of_adj hx (congrArg Prod.fst e)⟩

/-- Weak digraph maps are functorial with respect to `crossProduct`. -/
theorem IsWeakDigraphMap.crossProduct {V₁ V₂ W₁ W₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {H₁ : Digraph W₁} {H₂ : Digraph W₂} {f : V₁ → V₂} {g : W₁ → W₂}
    (hf : IsWeakDigraphMap G₁ G₂ f) (hg : IsWeakDigraphMap H₁ H₂ g) :
    IsWeakDigraphMap (Papers.arxiv_2411_04572.crossProduct G₁ H₁)
      (Papers.arxiv_2411_04572.crossProduct G₂ H₂) (Prod.map f g) :=
  fun _ _ h ↦ adjOrEq_crossProduct_iff.mpr ⟨hf.adjOrEq h.1, hg.adjOrEq h.2.1⟩

/-- Inclusion `(dFl G).toPathComplex.cylinder ≤ (oscCyl (dFl G)).toPathComplex`. -/
theorem cylinder_dFl_le_oscCyl_dFl {V : Type u} (G : Digraph V) :
    (dFl G).toPathComplex.cylinder ≤ (oscCyl (dFl G)).toPathComplex := le_oscCyl (dFl G)

/-- For every digraph `G`, `oscCyl (dFl G) ≤ dFl (crossProduct G unitIntervalDigraph)`. -/
theorem oscCyl_dFl_le_dFl_crossProduct_unitInterval {V : Type u} (G : Digraph V) :
    oscCyl (dFl G) ≤ dFl (crossProduct G unitIntervalDigraph) := by
  rw [oscCyl_le_iff]; intro k q hq
  refine (mem_dFl_simplices_of_isLoopless (isLoopless_crossProduct G unitIntervalDigraph)).mpr ?_
  have hsim := (dFl G).isPreSimplicial_cylinder hq
  cases hq with
  | left hp | right hp =>
    exact fun a b hab ↦ ⟨.inr (hp.2 hab), adjOrEq_refl _ _, fun h ↦ hab.ne (hsim h)⟩
  | @step m p hp s =>
    intro a b hab; have hab' : a.1 < b.1 := hab
    refine ⟨?_, adjOrEq_unitIntervalDigraph_iff.mpr ?_, fun h ↦ hab.ne (hsim h)⟩
    · dsimp only [ElementaryPath.cylStep_apply]
      set ia : Fin (m + 1) := ⟨if a.1 ≤ s.1 then a.1 else a.1 - 1, by split_ifs <;> omega⟩
      set ib : Fin (m + 1) := ⟨if b.1 ≤ s.1 then b.1 else b.1 - 1, by split_ifs <;> omega⟩
      have hle : ia ≤ ib := by change ia.1 ≤ ib.1; dsimp [ia, ib]; split_ifs <;> omega
      exact (eq_or_lt_of_le hle).elim (.inl ∘ congrArg p) (.inr ∘ @hp.2 _ _)
    · dsimp only [ElementaryPath.cylStep_apply]; split_ifs <;> first | decide | omega

/-- The `1`-skeleton of `dFl (crossProduct G unitIntervalDigraph)` lies in `oscCyl (dFl G)`. -/
theorem dFl_crossProduct_unitInterval_skeleton_one_le_oscCyl {V : Type u} (G : Digraph V) :
    (dFl (crossProduct G unitIntervalDigraph)).skeleton 1 ≤ oscCyl (dFl G) := by
  rintro k q ⟨hq, hk⟩; match k with
  | 0 => exact (oscCyl (dFl G)).zero_mem q
  | _ + 2 => omega
  | 1 =>
    rw [q.eq_pair] at hq ⊢; generalize q 0 = x at hq ⊢; generalize q 1 = y at hq ⊢
    rcases x with ⟨u, a⟩; rcases y with ⟨v, b⟩
    obtain ⟨huv, hab, hne⟩ := (pair_mem_dFl_iff.mp hq).2
    have hab' : a ≤ b := adjOrEq_unitIntervalDigraph_iff.mp hab
    by_cases huv_eq : u = v
    · subst huv_eq; match a, b with
      | 0, 0 | 1, 1 => exact absurd rfl hne
      | 1, 0 => exact absurd hab' (by decide)
      | 0, 1 =>
        have hs : (ElementaryPath.singleton u).cylStep 0 = ElementaryPath.pair (u, 0) (u, 1) :=
          ElementaryPath.ext fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ | 1, _ => rfl
        exact hs ▸ le_oscCyl (dFl G) 1 _ (PathComplex.CylinderPath.step (singleton_mem_dFl G u) 0)
    · have hp := pair_mem_dFl_iff.mpr ⟨huv_eq, huv.resolve_left huv_eq⟩
      match a, b with
      | 0, 0 =>
        have hl : (ElementaryPath.pair u v).cylLeft = ElementaryPath.pair (u, 0) (v, 0) :=
          ElementaryPath.map_pair (·, 0) u v
        exact hl ▸ le_oscCyl (dFl G) 1 _ (PathComplex.CylinderPath.left hp)
      | 1, 1 =>
        have hr : (ElementaryPath.pair u v).cylRight = ElementaryPath.pair (u, 1) (v, 1) :=
          ElementaryPath.map_pair (·, 1) u v
        exact hr ▸ le_oscCyl (dFl G) 1 _ (PathComplex.CylinderPath.right hp)
      | 0, 1 =>
        have hj : (ElementaryPath.pair u v).cylJump 0 = ElementaryPath.pair (u, 0) (v, 1) :=
          ElementaryPath.ext fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ | 1, _ => rfl
        exact hj ▸ cylJump_mem_oscCyl hp 0
      | 1, 0 => exact absurd hab' (by decide)

/-- Minimality of `crossProduct G unitIntervalDigraph`:
`(dFl G).toPathComplex.cylinder ≤ (dFl H).toPathComplex` implies `G × I ≤ H`. -/
theorem crossProduct_unitInterval_le_of_cylinder_dFl_le {V : Type u} {G : Digraph V}
    {H : Digraph (V × Fin 2)} (h : (dFl G).toPathComplex.cylinder ≤ (dFl H).toPathComplex) :
    crossProduct G unitIntervalDigraph ≤ H :=
  fun _ _ hpq ↦ (pair_mem_dFl_iff.mp (oscCyl_le_iff.mpr h 1 _
    (dFl_crossProduct_unitInterval_skeleton_one_le_oscCyl G 1 _
      ⟨pair_mem_dFl_iff.mpr ⟨hpq.2.2, hpq⟩, le_rfl⟩))).2

/-- Equivalence `oscCyl (dFl G) ≤ dFl H ↔ crossProduct G unitIntervalDigraph ≤ H`. -/
theorem oscCyl_dFl_le_dFl_iff {V : Type u} {G : Digraph V} {H : Digraph (V × Fin 2)} :
    oscCyl (dFl G) ≤ dFl H ↔ crossProduct G unitIntervalDigraph ≤ H :=
  ⟨fun h ↦ crossProduct_unitInterval_le_of_cylinder_dFl_le (oscCyl_le_iff.mp h),
    fun hle ↦ (oscCyl_dFl_le_dFl_crossProduct_unitInterval G).trans
      fun _ _ hp ↦ ⟨hp.1, fun _ _ hij ↦ hle (hp.2 hij)⟩⟩

/-! ### Reciprocal-edge obstruction between `oscCyl (dFl G)` and `dFl (G × I)` -/

/-- Set `ℜ` of `2`-simplices `(v₀, 0)(v₁, α)(v₀, 1)` arising from reciprocal edges `v₀ ↔ v₁`
between distinct vertices of `G`. -/
def recipCylTriples {V : Type u} (G : Digraph V) : Set (ElementaryPath (V × Fin 2) 2) :=
  {q | ∃ (v₀ v₁ : V) (α : Fin 2),
    v₀ ≠ v₁ ∧ HasReciprocalEdge G v₀ v₁ ∧ q = ElementaryPath.triple (v₀, 0) (v₁, α) (v₀, 1)}
@[grind =] theorem mem_recipCylTriples_iff {V : Type u} {G : Digraph V}
    {q : ElementaryPath (V × Fin 2) 2} :
    q ∈ recipCylTriples G ↔ ∃ (v₀ v₁ : V) (α : Fin 2),
      v₀ ≠ v₁ ∧ HasReciprocalEdge G v₀ v₁ ∧
        q = ElementaryPath.triple (v₀, 0) (v₁, α) (v₀, 1) := .rfl

/-- On a loopless digraph `G`, `v₀ ≠ v₁` is automatic from `HasReciprocalEdge G v₀ v₁`. -/
theorem mem_recipCylTriples_iff_of_isLoopless {V : Type u} {G : Digraph V} (hG : G.IsLoopless)
    {q : ElementaryPath (V × Fin 2) 2} :
    q ∈ recipCylTriples G ↔ ∃ (v₀ v₁ : V) (α : Fin 2),
      HasReciprocalEdge G v₀ v₁ ∧ q = ElementaryPath.triple (v₀, 0) (v₁, α) (v₀, 1) :=
  ⟨fun ⟨v₀, v₁, α, _, hrec, hq⟩ ↦ ⟨v₀, v₁, α, hrec, hq⟩,
    fun ⟨v₀, v₁, α, hrec, hq⟩ ↦ ⟨v₀, v₁, α, hG.ne_of_adj hrec.1, hrec, hq⟩⟩

private lemma triple_isFace_of_lt {W : Type*} {k : ℕ} (q : ElementaryPath W k)
    {a m b : Fin (k + 1)} (ham : a < m) (hmb : m < b) :
    (ElementaryPath.triple (q a) (q m) (q b)).IsFace q := by
  refine ⟨OrderEmbedding.ofStrictMono (ElementaryPath.triple a m b) fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_,
    ElementaryPath.ext fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ | 1, _ | 2, _ => rfl⟩
  have hij' : i < j := hij
  match i, hi, j, hj with
  | 0, _, 1, _ => exact ham | 0, _, 2, _ => exact ham.trans hmb | 1, _, 2, _ => exact hmb
  | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => omega

/-- Every simplex in `dFl (crossProduct G unitIntervalDigraph) \ oscCyl (dFl G)` contains at least
one `2`-simplex from `recipCylTriples G` as a face. -/
theorem exists_recipCylTriple_isFace_of_mem_sdiff {V : Type u} {G : Digraph V} {k : ℕ}
    {q : ElementaryPath (V × Fin 2) k}
    (hq : q ∈ (dFl (crossProduct G unitIntervalDigraph)).simplices k \
      (oscCyl (dFl G)).simplices k) :
    ∃ r ∈ recipCylTriples G, r.IsFace q := by
  rcases hq with ⟨hq, hnot⟩; let p : ElementaryPath V k := q.map Prod.fst
  have hp_dFl (hsim : p.IsSimplicial) : p ∈ (dFl G).simplices k :=
    ⟨hsim, fun _ _ hxy ↦ (hq.2 hxy).1.resolve_left fun heq ↦ hxy.ne (hsim heq)⟩
  have hstep_snd : ∀ i : Fin k, (q i.castSucc).2 ≤ (q i.succ).2 :=
    fun i ↦ adjOrEq_unitIntervalDigraph_iff.mp (hq.2 Fin.castSucc_lt_succ).2.1
  rcases finTwo_monotone_cases (fun j ↦ (q j).2) hstep_snd with hz | ho | ⟨i₀, hsnd⟩
  · have hsim : p.IsSimplicial := fun x y hxy ↦ hq.1 (Prod.ext hxy ((hz x).trans (hz y).symm))
    have hq_eq : q = p.cylLeft := ElementaryPath.ext fun j ↦ Prod.ext rfl (hz j)
    exact False.elim
      (hnot (hq_eq ▸ le_oscCyl (dFl G) k _ (PathComplex.CylinderPath.left (hp_dFl hsim))))
  · have hsim : p.IsSimplicial := fun x y hxy ↦ hq.1 (Prod.ext hxy ((ho x).trans (ho y).symm))
    have hq_eq : q = p.cylRight := ElementaryPath.ext fun j ↦ Prod.ext rfl (ho j)
    exact False.elim
      (hnot (hq_eq ▸ le_oscCyl (dFl G) k _ (PathComplex.CylinderPath.right (hp_dFl hsim))))
  · obtain ⟨a, b, hab, hpab, hne_mid⟩ :
        ∃ a b : Fin (k + 1), a < b ∧ p a = p b ∧ ¬ (a = i₀.castSucc ∧ b = i₀.succ) := by
      by_contra honly; push Not at honly
      have hsim_of_ne {m : ℕ} {r : ElementaryPath V m} (hne : ∀ x y, x < y → r x ≠ r y) :
          r.IsSimplicial := fun x y hxy ↦ (lt_trichotomy x y).elim (fun h ↦ absurd hxy (hne x y h))
        (·.elim id fun h ↦ absurd hxy.symm (hne y x h))
      by_cases hmid : p i₀.castSucc = p i₀.succ
      · cases k with
        | zero => exact Fin.elim0 i₀
        | succ l =>
          let p' : ElementaryPath V l := p.deleteVertex i₀.succ
          have hp'_ne : ∀ x y : Fin (l + 1), x < y → p' x ≠ p' y := fun x y hxy heq ↦
            Fin.succAbove_ne i₀.succ y (honly _ _ (Fin.strictMono_succAbove i₀.succ hxy) heq).2
          have hp'_dFl : p' ∈ (dFl G).simplices l := ⟨hsim_of_ne hp'_ne, fun x y hxy ↦
            (hq.2 (Fin.strictMono_succAbove i₀.succ hxy)).1.resolve_left (hp'_ne x y hxy)⟩
          exact hnot (eq_deleteVertex_cylStep q i₀ hsnd hmid ▸
            le_oscCyl (dFl G) (l + 1) _ (PathComplex.CylinderPath.step hp'_dFl ⟨i₀.1, i₀.isLt⟩))
      · have hp_ne : ∀ x y : Fin (k + 1), x < y → p x ≠ p y := fun x y hxy heq ↦ by
          obtain ⟨rfl, rfl⟩ := honly x y hxy heq; exact hmid heq
        have hq_eq : q = p.cylJump i₀ := ElementaryPath.ext fun j ↦ Prod.ext rfl (hsnd j)
        exact hnot (hq_eq ▸ cylJump_mem_oscCyl (hp_dFl (hsim_of_ne hp_ne)) i₀)
    have ha_le : a ≤ i₀.castSucc := by
      by_contra hgt; have hgt' : i₀.1 < a.1 := not_le.mp hgt
      exact hab.ne (hq.1 (Prod.ext hpab
        (by simp [hsnd, Nat.not_le.mpr hgt', Nat.not_le.mpr (lt_trans hgt' hab)])))
    have hb_ge : i₀.succ ≤ b := by
      by_contra hlt; have hlt' : b.1 ≤ i₀.1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
      have ha' : a.1 ≤ i₀.1 := by have : a.1 < b.1 := hab; omega
      exact hab.ne (hq.1 (Prod.ext hpab (by simp [hsnd, ha', hlt'])))
    have mk_triple {x m y : Fin (k + 1)} (hxm : x < m) (hmy : m < y) {v₀ v₁ : V} {α : Fin 2}
        (hx : q x = (v₀, 0)) (hm : q m = (v₁, α)) (hy : q y = (v₀, 1)) :
        ∃ r ∈ recipCylTriples G, r.IsFace q := by
      have hface := triple_isFace_of_lt q hxm hmy
      have hmem := (dFl (crossProduct G unitIntervalDigraph)).mem_of_isFace hq hface
      rw [hx, hm, hy] at hface hmem
      obtain ⟨hne01, -, hne12, ⟨hadj01, -⟩, -, ⟨hadj12, -⟩⟩ := triple_mem_dFl_iff.mp hmem
      have hvne : v₀ ≠ v₁ := fun h ↦ by
        subst h; match α with | 0 => exact hne01 rfl | 1 => exact hne12 rfl
      exact ⟨_, ⟨v₀, v₁, α, hvne, ⟨hadj01.resolve_left hvne, hadj12.resolve_left hvne.symm⟩, rfl⟩,
        hface⟩
    rcases lt_or_eq_of_le ha_le with ha_lt | rfl
    · exact mk_triple ha_lt (lt_of_lt_of_le Fin.castSucc_lt_succ hb_ge)
        (Prod.ext rfl (by simp [hsnd, show a.1 ≤ i₀.1 from le_of_lt ha_lt]))
        (Prod.ext rfl (by simp [hsnd]))
        (Prod.ext hpab.symm (by simp [hsnd, Nat.not_le.mpr (show i₀.1 < b.1 from hb_ge)]))
    · have hb_lt : i₀.succ < b := lt_of_le_of_ne hb_ge fun h ↦ hne_mid ⟨rfl, h.symm⟩
      exact mk_triple Fin.castSucc_lt_succ hb_lt
        (Prod.ext rfl (by simp [hsnd]))
        (Prod.ext rfl (by simp [hsnd, show ¬ i₀.1 + 1 ≤ i₀.1 by omega]))
        (Prod.ext hpab.symm (by simp [hsnd, Nat.not_le.mpr (show i₀.1 < b.1 from le_of_lt hb_lt)]))

/-- Exact characterization of `(dFl (G × I)).simplices 2 \ (oscCyl (dFl G)).simplices 2`. -/
theorem dFl_crossProduct_simplices_two_sdiff_oscCyl {V : Type u} (G : Digraph V) :
    (dFl (crossProduct G unitIntervalDigraph)).simplices 2 \ (oscCyl (dFl G)).simplices 2 =
      recipCylTriples G := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) ?_
  · obtain ⟨r, hr, α, rfl⟩ := exists_recipCylTriple_isFace_of_mem_sdiff hq
    have h01 : (α 0).1 < (α 1).1 := α.strictMono (show (0 : Fin 3) < 1 by decide)
    have h12 : (α 1).1 < (α 2).1 := α.strictMono (show (1 : Fin 3) < 2 by decide)
    have h2lt := (α 2).isLt
    have hqr : (⟨q ∘ α⟩ : ElementaryPath (V × Fin 2) 2) = q := ElementaryPath.ext fun ⟨j, hj⟩ ↦
      congrArg q (Fin.ext (by match j, hj with | 0, _ | 1, _ | 2, _ => dsimp; omega))
    exact hqr ▸ hr
  · rintro _ ⟨v₀, v₁, α, hne, ⟨h01, h10⟩, rfl⟩
    exact ⟨triple_mem_dFl_iff.mpr
      ⟨fun h ↦ hne (congrArg Prod.fst h), fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h),
        fun h ↦ hne.symm (congrArg Prod.fst h),
        ⟨.inr h01, adjOrEq_unitIntervalDigraph_iff.mpr (Fin.zero_le α),
          fun h ↦ hne (congrArg Prod.fst h)⟩,
        ⟨.inl rfl, .inr ⟨rfl, rfl⟩, fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)⟩,
        ⟨.inr h10, adjOrEq_unitIntervalDigraph_iff.mpr (Fin.le_last α),
          fun h ↦ hne.symm (congrArg Prod.fst h)⟩⟩,
      fun hosc ↦ ne_of_triple_mem_oscCyl hosc rfl⟩

/-- For loopless `G`, `oscCyl (dFl G) = dFl (crossProduct G unitIntervalDigraph) ↔ G.IsOriented`. -/
theorem oscCyl_dFl_eq_dFl_crossProduct_iff_isOriented {V : Type u} {G : Digraph V}
    (hG : G.IsLoopless) :
    oscCyl (dFl G) = dFl (crossProduct G unitIntervalDigraph) ↔ G.IsOriented := by
  rw [isOriented_iff_not_hasReciprocalEdge]
  refine ⟨fun heq u v hrec ↦ ?_, fun hor ↦ le_antisymm
    (oscCyl_dFl_le_dFl_crossProduct_unitInterval G) fun k q hq ↦ ?_⟩
  · have hmem : ElementaryPath.triple (u, 0) (v, 0) (u, 1) ∈ recipCylTriples G :=
      ⟨u, v, 0, hG.ne_of_adj hrec.1, hrec, rfl⟩
    rw [← dFl_crossProduct_simplices_two_sdiff_oscCyl G, ← heq, Set.sdiff_self] at hmem; exact hmem
  · by_contra hnot
    obtain ⟨_, ⟨v₀, v₁, _, _, hrec, -⟩, -⟩ := exists_recipCylTriple_isFace_of_mem_sdiff ⟨hq, hnot⟩
    exact hor v₀ v₁ hrec

/-! ### Proposition 5.11: Homotopy non-equivalence of `dFl (G × I)` and cylinders -/

private def cylMaxMap {V : Type u} (x : (V × Fin 2) × Fin 2) : V × Fin 2 := (x.1.1, max x.1.2 x.2)
private lemma cylMaxMap_zero {V : Type u} (x : V × Fin 2) : cylMaxMap (x, 0) = x := by
  rcases x with ⟨_, b⟩; match b with | 0 | 1 => rfl
private lemma cylMaxMap_one {V : Type u} (x : V × Fin 2) : cylMaxMap (x, 1) = (x.1, 1) := by
  rcases x with ⟨_, b⟩; match b with | 0 | 1 => rfl

private lemma isWeakPathMorphism_cylMaxMap_cylinder {V : Type u} (P : PathComplex V) :
    IsWeakPathMorphism P.cylinder.cylinder P.cylinder cylMaxMap := by
  intro m R hR; cases hR with
  | @left _ q hq =>
    rw [show q.cylLeft.map cylMaxMap = q from ElementaryPath.ext fun j ↦ cylMaxMap_zero (q j)]
    exact .inr hq
  | @right _ q hq =>
    rw [show q.cylRight.map cylMaxMap = q.map (cylIn₁ ∘ cylProj) from
      ElementaryPath.ext fun j ↦ cylMaxMap_one (q j)]
    exact ((isStrongPathMorphism_cylIn₁ P).isWeakPathMorphism.comp
      (isWeakPathMorphism_cylProj P)) m q hq
  | @step l q hq t =>
    cases hq with
    | @left _ p hp =>
      rw [show (p.cylLeft.cylStep t).map cylMaxMap = p.cylStep t from ElementaryPath.ext fun j ↦ by
        simp only [ElementaryPath.map_apply, ElementaryPath.cylStep_apply,
          ElementaryPath.cylLeft_apply, cylMaxMap]; split_ifs <;> rfl]
      exact .inr (PathComplex.CylinderPath.step hp t)
    | @right _ p _ =>
      refine .inl ⟨t.1, t.isLt, ?_⟩
      change cylMaxMap (p.cylRight.cylStep t t.castSucc) = cylMaxMap (p.cylRight.cylStep t t.succ)
      rw [ElementaryPath.cylStep_castSucc_self, ElementaryPath.cylStep_succ_self]; rfl
    | @step n p _ s =>
      by_cases hst : s.1 < t.1
      · refine .inl ⟨t.1, t.isLt, ?_⟩
        change cylMaxMap ((p.cylStep s).cylStep t t.castSucc) =
          cylMaxMap ((p.cylStep s).cylStep t t.succ)
        rw [ElementaryPath.cylStep_castSucc_self, ElementaryPath.cylStep_succ_self,
          cylMaxMap_zero, cylMaxMap_one]; simp [ElementaryPath.cylStep_apply, Nat.not_le.mpr hst]
      · refine .inl ⟨s.1 + 1, by have := s.isLt; omega, ?_⟩
        simp only [ElementaryPath.map_apply, ElementaryPath.cylStep_apply, cylMaxMap,
          show ¬ s.1 + 1 ≤ t.1 by omega, show ¬ s.1 + 1 + 1 ≤ t.1 by omega, ↓reduceIte,
          show s.1 + 1 - 1 = s.1 by omega, show s.1 + 1 + 1 - 1 = s.1 + 1 by omega, le_rfl,
          show ¬ s.1 + 1 ≤ s.1 by omega]; rfl

private lemma isWeakPathMorphism_cylMaxMap_oscCyl {V : Type u} (K : OrderedSimplicialComplex V) :
    IsWeakPathMorphism (oscCyl K).toPathComplex.cylinder (oscCyl K).toPathComplex cylMaxMap := by
  intro m R hR; cases hR with
  | @left _ q hq =>
    rw [show q.cylLeft.map cylMaxMap = q from ElementaryPath.ext fun j ↦ cylMaxMap_zero (q j)]
    exact .inr hq
  | @right _ q hq =>
    rw [show q.cylRight.map cylMaxMap = q.map (cylIn₁ ∘ cylProj) from
      ElementaryPath.ext fun j ↦ cylMaxMap_one (q j)]
    have htc := (isStrongSimplicialMorphism_cylIn₁_oscCyl K).isTriangleCollapsingSimplicialMorphism
      |>.comp (isTriangleCollapsingSimplicialMorphism_cylProj_oscCyl K)
    exact (isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr htc)
      m q hq
  | @step l q hq t =>
    rcases mem_oscCyl_iff.mp hq with hcyl | ⟨p, hp, s, rfl⟩
    · exact (isWeakPathMorphism_cylMaxMap_cylinder K.toPathComplex (l + 1) _
        (PathComplex.CylinderPath.step hcyl t)).imp id (le_oscCyl K (l + 1) _)
    · by_cases hst : s.1 < t.1
      · refine .inl ⟨t.1, t.isLt, ?_⟩
        change cylMaxMap ((p.cylJump s).cylStep t t.castSucc) =
          cylMaxMap ((p.cylJump s).cylStep t t.succ)
        rw [ElementaryPath.cylStep_castSucc_self, ElementaryPath.cylStep_succ_self,
          cylMaxMap_zero, cylMaxMap_one]; simp [ElementaryPath.cylJump_apply, Nat.not_le.mpr hst]
      · rw [show ((p.cylJump s).cylStep t).map cylMaxMap = p.cylStep t from
          ElementaryPath.ext fun j ↦ by
            simp only [ElementaryPath.map_apply, ElementaryPath.cylStep_apply,
              ElementaryPath.cylJump_apply, cylMaxMap]
            by_cases hj : j.1 ≤ t.1
            · simp [hj, show j.1 ≤ s.1 by omega]
            · simp only [hj, ↓reduceIte]; exact Prod.ext rfl (by
                generalize (if j.1 - 1 ≤ s.1 then (0 : Fin 2) else 1) = c
                match c with | 0 | 1 => rfl)]
        exact .inr (le_oscCyl K (l + 1) _ (PathComplex.CylinderPath.step hp t))

private lemma sysWkPathC_cylinder_objHomotopyEquiv {V : Type u} (P : PathComplex V) :
    sysWkPathC.ObjHomotopyEquiv (wkPathCCylFunctor.cyl.obj ⟨V, P⟩) ⟨V, P⟩ := by
  let X : WkPathC.{u} := ⟨V, P⟩
  have hs : sysWkPathC.OneStep (𝟙 (wkPathCCylFunctor.cyl.obj X))
      (wkPathCCylFunctor.ρ.app X ≫ wkPathCCylFunctor.ι₁.app X) :=
    ⟨⟨cylMaxMap, isWeakPathMorphism_cylMaxMap_cylinder P⟩,
      WkPathC.Hom.ext (funext cylMaxMap_zero), WkPathC.Hom.ext (funext cylMaxMap_one)⟩
  exact ⟨wkPathCCylFunctor.ρ.app X, wkPathCCylFunctor.ι₁.app X, hs.homotopic.symm,
    wkPathCCylFunctor.ι₁_app_ρ_app X ▸ .refl _⟩

private lemma sysTcOSC_oscCyl_objHomotopyEquiv {V : Type u} (K : OrderedSimplicialComplex V) :
    sysTcOSC.ObjHomotopyEquiv (oscCylFunctor.cyl.obj ⟨V, K⟩) ⟨V, K⟩ := by
  let X : TcOSC.{u} := ⟨V, K⟩
  have hs : sysTcOSC.OneStep (𝟙 (oscCylFunctor.cyl.obj X))
      (oscCylFunctor.ρ.app X ≫ oscCylFunctor.ι₁.app X) :=
    ⟨⟨cylMaxMap, isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl.mp
        (isWeakPathMorphism_cylMaxMap_oscCyl K)⟩,
      TcOSC.Hom.ext (funext cylMaxMap_zero), TcOSC.Hom.ext (funext cylMaxMap_one)⟩
  exact ⟨oscCylFunctor.ρ.app X, oscCylFunctor.ι₁.app X, hs.homotopic.symm,
    oscCylFunctor.ι₁_app_ρ_app X ▸ .refl _⟩

private lemma isZero_omegaHomology_succ_of_retract (𝔽 : Type v) [Field 𝔽]
    {V₁ : Type*} {V₂ : Type*} {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    (hP₂ : P₂.IsRegular) {f : V₁ → V₂} {g : V₂ → V₁}
    (hf : IsWeakPathMorphism P₁ P₂ f) (hg : IsWeakPathMorphism P₂ P₁ g)
    (hfg : f ∘ g = id) (m : ℕ) (h₁ : IsZero ((omegaChainComplex 𝔽 P₁).homology (m + 1))) :
    IsZero ((omegaChainComplex 𝔽 P₂).homology (m + 1)) := by
  rw [isZero_omegaHomology_succ_iff] at h₁ ⊢
  have hid : (omegaComponentMap 𝔽 hf (m + 1)).comp (omegaComponentMap 𝔽 hg (m + 1)) =
      LinearMap.id := LinearMap.ext fun c ↦ Subtype.ext <| by
    have hc := LinearMap.congr_fun (regPushforward_comp 𝔽 f g (m + 1)) c.1
    dsimp at hc; rw [LinearMap.comp_apply, LinearMap.id_apply, coe_omegaComponentMap_apply,
      coe_omegaComponentMap_apply, hc, hfg]
    exact regPushforward_id_apply_of_mem 𝔽 (allowedSubmodule_le_regPathSubmodule 𝔽 hP₂ (m + 1)
      (omegaSubmodule_le_allowedSubmodule 𝔽 P₂ (m + 1) c.2))
  intro z hz
  have hz' : omegaComponentMap 𝔽 hg (m + 1) z ∈ LinearMap.ker (omegaBoundary 𝔽 P₁ m) := by
    have hc := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hg m) z
    rw [LinearMap.mem_ker]; dsimp at hc; rw [hc, LinearMap.mem_ker.mp hz, map_zero]
  rcases h₁ hz' with ⟨y, hy⟩; refine ⟨omegaComponentMap 𝔽 hf (m + 2) y, ?_⟩
  have hc := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hf (m + 1)) y
  dsimp at hc; rw [hc, hy]; exact LinearMap.congr_fun hid z

/-- Degree-`1` directed flag homology of `crossProduct (completeDigraph (Fin 2)) I` vanishes. -/
theorem isZero_dFl_crossProduct_completeDigraph_finTwo_homology_one (𝔽 : Type v) [Field 𝔽] :
    IsZero ((omegaChainComplex 𝔽
      (dFl (crossProduct (completeDigraph (Fin 2)) unitIntervalDigraph)).toPathComplex).homology
      1) := by
  set K := dFl (crossProduct (completeDigraph (Fin 2)) unitIntervalDigraph)
  rw [isZero_omegaHomology_succ_iff]; intro z hz
  let B := LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1)
  let a : Fin 2 × Fin 2 := (0, 0); let b : Fin 2 × Fin 2 := (1, 0)
  let a' : Fin 2 × Fin 2 := (0, 1); let b' : Fin 2 × Fin 2 := (1, 1)
  have h1 {x y : Fin 2 × Fin 2} (hle : x.2 ≤ y.2) (hne : x ≠ y) :
      ElementaryPath.pair x y ∈ K.simplices 1 :=
    pair_mem_dFl_iff.mpr ⟨hne, eq_or_ne x.1 y.1, adjOrEq_unitIntervalDigraph_iff.mpr hle, hne⟩
  have h2 {x y w : Fin 2 × Fin 2} (hxy : x.2 ≤ y.2) (hyw : y.2 ≤ w.2)
      (c1 : x ≠ y) (c2 : x ≠ w) (c3 : y ≠ w) : ElementaryPath.triple x y w ∈ K.simplices 2 :=
    triple_mem_dFl_iff.mpr ⟨c1, c2, c3,
      ⟨eq_or_ne _ _, adjOrEq_unitIntervalDigraph_iff.mpr hxy, c1⟩,
      ⟨eq_or_ne _ _, adjOrEq_unitIntervalDigraph_iff.mpr (hxy.trans hyw), c2⟩,
      ⟨eq_or_ne _ _, adjOrEq_unitIntervalDigraph_iff.mpr hyw, c3⟩⟩
  let e (x y : Fin 2 × Fin 2) (hle : x.2 ≤ y.2 := by decide) (hne : x ≠ y := by decide) :=
    oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair x y, h1 hle hne⟩
  let tr (x y w : Fin 2 × Fin 2) (hxy : x.2 ≤ y.2 := by decide) (hyw : y.2 ≤ w.2 := by decide)
      (c1 : x ≠ y := by decide) (c2 : x ≠ w := by decide) (c3 : y ≠ w := by decide) :=
    oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple x y w, h2 hxy hyw c1 c2 c3⟩
  let eab := e a b; let eba := e b a; let ea'b' := e a' b'; let eb'a' := e b' a'
  let eaa' := e a a'; let ebb' := e b b'; let eab' := e a b'; let eba' := e b a'
  let M : Submodule 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 1) :=
    { carrier := {x | ∃ α β γ : 𝔽, x - (α • eab + β • eaa' + γ • ea'b') ∈ B}
      zero_mem' := ⟨0, 0, 0, by simp⟩
      add_mem' := @fun _ _ ⟨α₁, β₁, γ₁, d₁⟩ ⟨α₂, β₂, γ₂, d₂⟩ ↦
        ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, by convert B.add_mem d₁ d₂ using 1; simp [add_smul]; abel⟩
      smul_mem' := @fun c _ ⟨α, β, γ, d⟩ ↦
        ⟨c * α, c * β, c * γ, by
          convert B.smul_mem c d using 1; simp [mul_smul, smul_sub, smul_add]⟩ }
  have hBM {x} (hx : x ∈ B) : x ∈ M := ⟨0, 0, 0, by simpa using hx⟩
  have heab : eab ∈ M := ⟨1, 0, 0, by simp⟩
  have heaa' : eaa' ∈ M := ⟨0, 1, 0, by simp⟩
  have hea'b' : ea'b' ∈ M := ⟨0, 0, 1, by simp⟩
  have heba : eba ∈ M := by
    have hb : eba + eab ∈ B := ⟨tr a b a' + tr b a a', by
      dsimp [tr, eba, eab, e]
      rw [map_add, omegaBoundary_oscOmegaBasis_triple, omegaBoundary_oscOmegaBasis_triple]; abel⟩
    convert M.sub_mem (hBM hb) heab using 1; abel
  have heb'a' : eb'a' ∈ M := by
    have hb : eb'a' + ea'b' ∈ B := ⟨tr a b' a' + tr a a' b', by
      dsimp [tr, eb'a', ea'b', e]
      rw [map_add, omegaBoundary_oscOmegaBasis_triple, omegaBoundary_oscOmegaBasis_triple]; abel⟩
    convert M.sub_mem (hBM hb) hea'b' using 1; abel
  have heba' : eba' ∈ M := by
    have hb : eba' - eaa' + eab ∈ B := ⟨tr a b a', by
      dsimp [tr, eba', eaa', eab, e]; rw [omegaBoundary_oscOmegaBasis_triple]⟩
    convert M.sub_mem (M.add_mem (hBM hb) heaa') heab using 1; abel
  have heab' : eab' ∈ M := by
    have hb : ea'b' - eab' + eaa' ∈ B := ⟨tr a a' b', by
      dsimp [tr, ea'b', eab', eaa', e]; rw [omegaBoundary_oscOmegaBasis_triple]⟩
    convert M.sub_mem (M.add_mem hea'b' heaa') (hBM hb) using 1; abel
  have hebb' : ebb' ∈ M := by
    have hb : ebb' - eab' + eab ∈ B := ⟨tr a b b', by
      dsimp [tr, ebb', eab', eab, e]; rw [omegaBoundary_oscOmegaBasis_triple]⟩
    convert M.sub_mem (M.add_mem (hBM hb) heab') heab using 1; abel
  have htop : (⊤ : Submodule 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 1)) ≤ M := by
    rw [← (oscOmegaBasis 𝔽 K 1).span_eq, Submodule.span_le]; rintro _ ⟨⟨p, hp⟩, rfl⟩
    rcases x_eq : p 0 with ⟨i₀, j₀⟩; rcases y_eq : p 1 with ⟨i₁, j₁⟩
    have hp' : ElementaryPath.pair (i₀, j₀) (i₁, j₁) ∈ K.simplices 1 := by
      simpa [← x_eq, ← y_eq, ← p.eq_pair] using hp
    rw [show (⟨p, hp⟩ : K.simplices 1) = ⟨ElementaryPath.pair (i₀, j₀) (i₁, j₁), hp'⟩ from
      Subtype.ext (by simp [← x_eq, ← y_eq, ← p.eq_pair])]
    have bad {u v : Fin 2 × Fin 2} (h : ElementaryPath.pair u v ∈ K.simplices 1)
        (hn : ¬ (u ≠ v ∧ (u.1 = v.1 ∨ u.1 ≠ v.1) ∧ (u.2 = v.2 ∨ u.2 = 0 ∧ v.2 = 1) ∧ u ≠ v)) :
        False := hn (by simpa [K, pair_mem_dFl_iff, adjOrEq_iff] using h)
    match i₀, j₀, i₁, j₁ with
    | 0, 0, 1, 0 => exact heab | 1, 0, 0, 0 => exact heba
    | 0, 1, 1, 1 => exact hea'b' | 1, 1, 0, 1 => exact heb'a'
    | 0, 0, 0, 1 => exact heaa' | 1, 0, 1, 1 => exact hebb'
    | 0, 0, 1, 1 => exact heab' | 1, 0, 0, 1 => exact heba'
    | 0, 0, 0, 0 | 1, 0, 1, 0 | 0, 1, 0, 1 | 1, 1, 1, 1
    | 0, 1, 0, 0 | 0, 1, 1, 0 | 1, 1, 0, 0 | 1, 1, 1, 0 => exact (bad hp' (by decide)).elim
  obtain ⟨α, β, γ, hdiff⟩ := htop Submodule.mem_top (x := z)
  have hrem := omegaBoundary_rem_eq_zero 𝔽 K.toPathComplex hz hdiff
  dsimp only [eab, eaa', ea'b', e] at hrem
  simp only [map_add, map_smul, omegaBoundary_oscOmegaBasis_pair] at hrem
  have eval0 (u : Fin 2 × Fin 2) := by
    have h := congrArg (evalSingleton 𝔽 K u) hrem
    simp only [map_add, map_smul, map_sub, map_zero, evalSingleton_basis, smul_eq_mul] at h; exact h
  have hα : α = 0 := by simpa [a, b, a', b'] using eval0 b
  have hγ : γ = 0 := by simpa [a, b, a', b'] using eval0 b'
  have hβ : β = 0 := by simpa [hγ, a, b, a', b'] using eval0 a'
  exact (by simpa [hα, hβ, hγ] using hdiff : z ∈ B)

/-- There exists a simple digraph `G` in universe `u` such that neither `(dFl G).cylinder` nor
`oscCyl (dFl G)` is homotopy equivalent to `dFl (G × I)` in `sysWkPathC`, `sysWkRPC`, or
`sysTcOSC`. -/
theorem exists_digraph_cyl_dFl_not_homotopyEquiv_crossProduct :
    ∃ (V : Type u) (G : Digraph V), G.IsLoopless ∧
      ¬ sysWkPathC.ObjHomotopyEquiv ⟨V × Fin 2, (dFl G).toPathComplex.cylinder⟩
          ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex⟩ ∧
      ¬ sysWkRPC.ObjHomotopyEquiv
          ⟨V × Fin 2, (dFl G).toPathComplex.cylinder, (dFl G).isRegular_toPathComplex.cylinder⟩
          ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex,
            (dFl (crossProduct G unitIntervalDigraph)).isRegular_toPathComplex⟩ ∧
      ¬ sysTcOSC.ObjHomotopyEquiv ⟨V × Fin 2, oscCyl (dFl G)⟩
          ⟨V × Fin 2, dFl (crossProduct G unitIntervalDigraph)⟩ ∧
      ¬ sysWkRPC.ObjHomotopyEquiv
          ⟨V × Fin 2, (oscCyl (dFl G)).toPathComplex, (oscCyl (dFl G)).isRegular_toPathComplex⟩
          ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex,
            (dFl (crossProduct G unitIntervalDigraph)).isRegular_toPathComplex⟩ ∧
      ¬ sysWkPathC.ObjHomotopyEquiv ⟨V × Fin 2, (oscCyl (dFl G)).toPathComplex⟩
          ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex⟩ := by
  let V : Type u := ULift.{u} (Fin 2)
  let G : Digraph V := completeDigraph V; let G₀ : Digraph (Fin 2) := completeDigraph (Fin 2)
  have hstG_f : IsStrongPathMorphism (dFl G₀).toPathComplex (dFl G).toPathComplex ULift.up :=
    IsStrongDigraphMap.isStrongSimplicialMorphism_dFl (isLoopless_completeDigraph V)
      fun _ _ h ↦ ULift.up_injective.ne h
  have hstG_g : IsStrongPathMorphism (dFl G).toPathComplex (dFl G₀).toPathComplex ULift.down :=
    IsStrongDigraphMap.isStrongSimplicialMorphism_dFl (isLoopless_completeDigraph (Fin 2))
      fun _ _ h ↦ ULift.down_injective.ne h
  have hnot_zero : ¬ IsZero ((omegaChainComplex ℚ (dFl G).toPathComplex).homology 1) :=
    fun hz ↦ not_isZero_dFl_completeDigraph_finTwo_homology_one ℚ
      (isZero_omegaHomology_succ_of_retract ℚ (dFl G₀).isRegular_toPathComplex
        hstG_g.isWeakPathMorphism hstG_f.isWeakPathMorphism rfl 0 hz)
  have hstC_f : IsStrongPathMorphism (dFl (crossProduct G₀ unitIntervalDigraph)).toPathComplex
      (dFl (crossProduct G unitIntervalDigraph)).toPathComplex (Prod.map ULift.up id) :=
    IsStrongDigraphMap.isStrongSimplicialMorphism_dFl
      (isLoopless_crossProduct G unitIntervalDigraph) fun _ _ ⟨h1, h2, hne⟩ ↦
        ⟨h1.imp (congrArg ULift.up) (ULift.up_injective.ne ·), h2,
          (Prod.map_injective.mpr ⟨ULift.up_injective, Function.injective_id⟩).ne hne⟩
  have hstC_g : IsStrongPathMorphism (dFl (crossProduct G unitIntervalDigraph)).toPathComplex
      (dFl (crossProduct G₀ unitIntervalDigraph)).toPathComplex (Prod.map ULift.down id) :=
    IsStrongDigraphMap.isStrongSimplicialMorphism_dFl
      (isLoopless_crossProduct G₀ unitIntervalDigraph) fun _ _ ⟨h1, h2, hne⟩ ↦
        ⟨h1.imp (congrArg ULift.down) (ULift.down_injective.ne ·), h2,
          (Prod.map_injective.mpr ⟨ULift.down_injective, Function.injective_id⟩).ne hne⟩
  have hzero : IsZero ((omegaChainComplex ℚ
      (dFl (crossProduct G unitIntervalDigraph)).toPathComplex).homology 1) :=
    isZero_omegaHomology_succ_of_retract ℚ
      (dFl (crossProduct G unitIntervalDigraph)).isRegular_toPathComplex
      hstC_f.isWeakPathMorphism hstC_g.isWeakPathMorphism rfl 0
      (isZero_dFl_crossProduct_completeDigraph_finTwo_homology_one ℚ)
  have hbase_not : ¬ sysWkPathC.ObjHomotopyEquiv ⟨V, (dFl G).toPathComplex⟩
      ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex⟩ := fun heq ↦ by
    obtain ⟨iso⟩ := wkPathCHomologyFunctor_iso_of_objHomotopyEquiv ℚ heq 1
    change ((omegaChainComplex ℚ (dFl G).toPathComplex.regularize).homology 1 ≅
      (omegaChainComplex ℚ
        (dFl (crossProduct G unitIntervalDigraph)).toPathComplex.regularize).homology 1) at iso
    rw [(dFl G).isRegular_toPathComplex.regularize_eq,
      (dFl (crossProduct G unitIntervalDigraph)).isRegular_toPathComplex.regularize_eq] at iso
    exact hnot_zero (hzero.of_iso iso)
  have hnot_cyl_wk : ¬ sysWkPathC.ObjHomotopyEquiv ⟨V × Fin 2, (dFl G).toPathComplex.cylinder⟩
      ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex⟩ := fun h ↦
    hbase_not (wkPathCCylFunctor.isTransitive_toOneStepSystem.objHomotopyEquiv_trans
      (sysWkPathC_cylinder_objHomotopyEquiv (dFl G).toPathComplex).symm h)
  have hosc_wk : sysWkPathC.ObjHomotopyEquiv
      ⟨V × Fin 2, (oscCyl (dFl G)).toPathComplex⟩ ⟨V, (dFl G).toPathComplex⟩ :=
    (sysWkRPC_eq_pullback ▸ (sysTcOSC_eq_pullback ▸
      sysTcOSC_oscCyl_objHomotopyEquiv (dFl G)).map_of_pullback).map_of_pullback
  have hnot_osc_wk : ¬ sysWkPathC.ObjHomotopyEquiv ⟨V × Fin 2, (oscCyl (dFl G)).toPathComplex⟩
      ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex⟩ := fun h ↦
    hbase_not (wkPathCCylFunctor.isTransitive_toOneStepSystem.objHomotopyEquiv_trans
      hosc_wk.symm h)
  have hnot_osc_rpc : ¬ sysWkRPC.ObjHomotopyEquiv
      ⟨V × Fin 2, (oscCyl (dFl G)).toPathComplex, (oscCyl (dFl G)).isRegular_toPathComplex⟩
      ⟨V × Fin 2, (dFl (crossProduct G unitIntervalDigraph)).toPathComplex,
        (dFl (crossProduct G unitIntervalDigraph)).isRegular_toPathComplex⟩ := fun h ↦
    hnot_osc_wk (sysWkRPC_eq_pullback ▸ h).map_of_pullback
  exact ⟨V, G, isLoopless_completeDigraph V, hnot_cyl_wk,
    fun h ↦ hnot_cyl_wk (sysWkRPC_eq_pullback ▸ h).map_of_pullback,
    fun h ↦ hnot_osc_rpc (sysTcOSC_eq_pullback ▸ h).map_of_pullback, hnot_osc_rpc, hnot_osc_wk⟩

/-! ### Intrinsic `TcDgr` one-step homotopy system `sysDFl` -/

/-- Edge-based characterization of one-step `sysTcOSC`-homotopies between `dFlTcFunctor` images. -/
theorem exists_isOneStepHomotopy_dFlTcFunctor_iff {G H : TcDgr.{u}} (f g : G ⟶ H)
    (F : G.V × Fin 2 → H.V) :
    (∃ Φ : oscCylFunctor.cyl.obj (dFlTcFunctor.obj G) ⟶ dFlTcFunctor.obj H,
        Φ.toFun = F ∧
          oscCylFunctor.IsOneStepHomotopy (dFlTcFunctor.map f) (dFlTcFunctor.map g) Φ) ↔
      (∀ x y : G.V, adjOrEq G.digraph x y → adjOrEq H.digraph (f.toFun x) (g.toFun y)) ∧
        (∀ x y : G.V, G.digraph.Adj x y → f.toFun x = g.toFun y →
          f.toFun x = f.toFun y ∧ f.toFun y = g.toFun x ∧ g.toFun x = g.toFun y) ∧
        (∀ x : G.V, F (x, 0) = f.toFun x) ∧ (∀ x : G.V, F (x, 1) = g.toFun x) := by
  have hbase :
      (∃ Φ : oscCylFunctor.cyl.obj (dFlTcFunctor.obj G) ⟶ dFlTcFunctor.obj H,
          Φ.toFun = F ∧
            oscCylFunctor.IsOneStepHomotopy (dFlTcFunctor.map f) (dFlTcFunctor.map g) Φ) ↔
        IsTriangleCollapsingSimplicialMorphism (oscCyl (dFl G.digraph)) (dFl H.digraph) F ∧
          ((∀ x : G.V, F (x, 0) = f.toFun x) ∧ (∀ x : G.V, F (x, 1) = g.toFun x)) :=
    ⟨fun ⟨Φ, hΦF, h0, h1⟩ ↦ hΦF ▸ ⟨Φ.isTriangleCollapsingSimplicialMorphism,
        fun x ↦ congrFun (congrArg TcOSC.Hom.toFun h0) x,
        fun x ↦ congrFun (congrArg TcOSC.Hom.toFun h1) x⟩,
      fun ⟨hF, h0, h1⟩ ↦ ⟨⟨F, hF⟩, rfl, TcOSC.Hom.ext (funext h0), TcOSC.Hom.ext (funext h1)⟩⟩
  suffices hinner : ∀ (h0 : ∀ x, F (x, 0) = f.toFun x) (h1 : ∀ x, F (x, 1) = g.toFun x),
      IsTriangleCollapsingSimplicialMorphism (oscCyl (dFl G.digraph)) (dFl H.digraph) F ↔
        (∀ x y : G.V, adjOrEq G.digraph x y → adjOrEq H.digraph (f.toFun x) (g.toFun y)) ∧
          ∀ x y : G.V, G.digraph.Adj x y → f.toFun x = g.toFun y →
            f.toFun x = f.toFun y ∧ f.toFun y = g.toFun x ∧ g.toFun x = g.toFun y from
    hbase.trans ⟨fun ⟨hF, h0, h1⟩ ↦ let ⟨c1, c2⟩ := (hinner h0 h1).mp hF; ⟨c1, c2, h0, h1⟩,
      fun ⟨c1, c2, h0, h1⟩ ↦ ⟨(hinner h0 h1).mpr ⟨c1, c2⟩, h0, h1⟩⟩
  intro h0 h1
  have hf_tc : IsTriangleCollapsingSimplicialMorphism (dFl G.digraph) (dFl H.digraph)
      (fun v ↦ F (v, 0)) := by
    simpa [funext h0] using
      isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl.mp
        f.isTriangleCollapsingDigraphMap
  have hg_tc : IsTriangleCollapsingSimplicialMorphism (dFl G.digraph) (dFl H.digraph)
      (fun v ↦ F (v, 1)) := by
    simpa [funext h1] using
      isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl.mp
        g.isTriangleCollapsingDigraphMap
  have hskel := isWeakDigraphMap_iff_isWeakSimplicialMorphism_of_skeleton_le (H := H.digraph)
    (dFl_crossProduct_unitInterval_skeleton_one_le_oscCyl G.digraph)
    (oscCyl_dFl_le_dFl_crossProduct_unitInterval G.digraph) (f := F)
  refine ⟨fun hF ↦ ?_, fun ⟨hc1, hc2⟩ ↦ ?_⟩
  · have hwk := hskel.mpr hF.1
    have hcond := (isTriangleCollapsingSimplicialMorphism_oscCyl_iff hF.1 hf_tc hg_tc).mp hF
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy hfgy ↦ ?_⟩
    · rw [← h0 x, ← h1 y]
      exact hwk ⟨hxy, .inr ⟨rfl, rfl⟩, fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)⟩
    · have hc := hcond x y ((pair_mem_dFl_iff_of_isLoopless G.isLoopless).mpr hxy)
        ((h0 x).trans (hfgy.trans (h1 y).symm))
      rwa [h0 x, h0 y, h1 x, h1 y] at hc
  · have hwk : IsWeakDigraphMap (crossProduct G.digraph unitIntervalDigraph) H.digraph F := by
      rintro ⟨x, a⟩ ⟨y, b⟩ ⟨hxy, hab, -⟩
      have hab' : a ≤ b := adjOrEq_unitIntervalDigraph_iff.mp hab
      match a, b with
      | 0, 0 => rw [h0 x, h0 y]; exact f.isTriangleCollapsingDigraphMap.isWeakDigraphMap.adjOrEq hxy
      | 1, 1 => rw [h1 x, h1 y]; exact g.isTriangleCollapsingDigraphMap.isWeakDigraphMap.adjOrEq hxy
      | 0, 1 => rw [h0 x, h1 y]; exact hc1 x y hxy
      | 1, 0 => exact absurd hab' (by decide)
    refine (isTriangleCollapsingSimplicialMorphism_oscCyl_iff (hskel.mp hwk) hf_tc hg_tc).mpr
      fun x y hxy hfgy ↦ ?_
    rw [h0 x, h1 y] at hfgy; rw [h0 x, h0 y, h1 x, h1 y]
    exact hc2 x y ((pair_mem_dFl_iff_of_isLoopless G.isLoopless).mp hxy) hfgy

/-- Intrinsic edge-based relation characterizing directional one-step `sysDFl`-homotopies. -/
@[expose] def IsDFlOneStep {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (f g : V → W) : Prop :=
  (∀ x y : V, adjOrEq G x y → adjOrEq H (f x) (g y)) ∧
    ∀ x y : V, G.Adj x y → f x = g y → f x = f y ∧ f y = g x ∧ g x = g y
lemma isDFlOneStep_def {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) (f g : V → W) :
    IsDFlOneStep G H f g =
      ((∀ x y : V, adjOrEq G x y → adjOrEq H (f x) (g y)) ∧
        ∀ x y : V, G.Adj x y → f x = g y → f x = f y ∧ f y = g x ∧ g x = g y) := rfl
@[grind =] theorem isDFlOneStep_iff {V : Type u} {W : Type v} {G : Digraph V} {H : Digraph W}
    {f g : V → W} :
    IsDFlOneStep G H f g ↔
      (∀ x y : V, adjOrEq G x y → adjOrEq H (f x) (g y)) ∧
        ∀ x y : V, G.Adj x y → f x = g y → f x = f y ∧ f y = g x ∧ g x = g y := .rfl

/-- Intrinsic system of one-step homotopies `Sys[dFl]` on `TcDgr`. -/
@[expose] def sysDFl : OneStepSystem TcDgr.{u} where
  homDigraph G H := ⟨fun f g ↦ IsDFlOneStep G.digraph H.digraph f.toFun g.toFun⟩
lemma sysDFl_def :
    sysDFl.{u} = ⟨fun G H ↦ ⟨fun f g ↦ IsDFlOneStep G.digraph H.digraph f.toFun g.toFun⟩⟩ := rfl
@[simp, grind =] theorem sysDFl_oneStep_iff {G H : TcDgr.{u}} {f g : G ⟶ H} :
    sysDFl.OneStep f g ↔ IsDFlOneStep G.digraph H.digraph f.toFun g.toFun := .rfl

/-- The pull-back of `sysTcOSC` along `dFlTcFunctor` coincides with `sysDFl`. -/
theorem sysDFl_eq_pullback : sysTcOSC.{u}.pullback dFlTcFunctor = sysDFl.{u} := by
  apply OneStepSystem.ext_oneStep; intro G H f g
  rw [sysDFl_oneStep_iff, isDFlOneStep_iff,
    OneStepSystem.pullback_oneStep_iff_of_refl
      (S := sysTcOSC) (fun ⦃_ _⦄ ↦ oscCylFunctor.oneStep_refl)]
  change (∃ Φ, oscCylFunctor.IsOneStepHomotopy _ _ Φ) ↔ _
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ?_, fun ⟨hc1, hc2⟩ ↦ ?_⟩
  · obtain ⟨hc1, hc2, -, -⟩ :=
      (exists_isOneStepHomotopy_dFlTcFunctor_iff f g Φ.toFun).mp ⟨Φ, rfl, hΦ⟩
    exact ⟨hc1, hc2⟩
  · obtain ⟨Φ, _, hΦ⟩ := (exists_isOneStepHomotopy_dFlTcFunctor_iff f g
        (fun ⟨x, b⟩ ↦ match b with | 0 => f.toFun x | 1 => g.toFun x)).mpr
      ⟨hc1, hc2, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ⟨Φ, hΦ⟩

/-- `sysDFl` also equals the pull-back of `sysWkRPC` along `dFlTcFunctor ⋙ tcOSCToWkRPC`. -/
theorem sysDFl_eq_pullback_wkRPC :
    sysWkRPC.{u}.pullback (dFlTcFunctor ⋙ tcOSCToWkRPC) = sysDFl.{u} := by
  rw [OneStepSystem.pullback_comp, sysTcOSC_eq_pullback, sysDFl_eq_pullback]

/-- `sysDFl` is a transitive system of one-step homotopies on `TcDgr`. -/
theorem isTransitive_sysDFl : sysDFl.{u}.IsTransitive :=
  sysDFl_eq_pullback ▸ oscCylFunctor.isTransitive_toOneStepSystem.pullback dFlTcFunctor

/-- `sysDFl`-homotopic maps induce identical maps on directed flag homology in every degree. -/
theorem sysDFl_homology_map_eq (𝔽 : Type v) [Field 𝔽] {G H : TcDgr.{u}} {f g : G ⟶ H}
    (h : sysDFl.Homotopic f g) (k : ℕ) :
    (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k).map f =
      (dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k).map g :=
  pullback_sysWkRPC_homology_map_eq 𝔽 (dFlTcFunctor ⋙ tcOSCToWkRPC)
    (sysDFl_eq_pullback_wkRPC ▸ h) k

/-- `sysDFl`-homotopy equivalent digraphs have isomorphic directed flag homology in every
degree. -/
theorem sysDFl_homology_iso (𝔽 : Type v) [Field 𝔽] {G H : TcDgr.{u}}
    (h : sysDFl.ObjHomotopyEquiv G H) (k : ℕ) :
    Nonempty (((dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k).obj G) ≅
      ((dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k).obj H)) :=
  pullback_sysWkRPC_homology_iso 𝔽 (dFlTcFunctor ⋙ tcOSCToWkRPC)
    (sysDFl_eq_pullback_wkRPC ▸ h) k

/-- Every one-step `sysDFl`-homotopy is a one-step `sysAllowed`-homotopy along `tcDgrToWkDgr`. -/
theorem sysDFl_oneStep_imp_sysAllowed {G H : TcDgr.{u}} {f g : G ⟶ H}
    (h : sysDFl.OneStep f g) : sysAllowed.OneStep (tcDgrToWkDgr.map f) (tcDgrToWkDgr.map g) :=
  sysAllowed_oneStep_iff_forall_adjOrEq.mpr fun x ↦ h.1 x x (adjOrEq_refl G.digraph x)

/-- `sysDFl`-homotopic triangle-collapsing digraph maps are `sysAllowed`-homotopic in `WkDgr`. -/
theorem sysDFl_homotopic_imp_sysAllowed {G H : TcDgr.{u}} {f g : G ⟶ H}
    (h : sysDFl.Homotopic f g) :
    sysAllowed.Homotopic (tcDgrToWkDgr.map f) (tcDgrToWkDgr.map g) := by
  induction h with
  | rel _ _ hs => exact (sysDFl_oneStep_imp_sysAllowed hs).homotopic
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `sysDFl`-homotopy equivalent digraphs in `TcDgr` are `sysAllowed`-homotopy equivalent in
`WkDgr`. -/
theorem sysDFl_objHomotopyEquiv_imp_sysAllowed {G H : TcDgr.{u}}
    (h : sysDFl.ObjHomotopyEquiv G H) :
    sysAllowed.ObjHomotopyEquiv (tcDgrToWkDgr.obj G) (tcDgrToWkDgr.obj H) := by
  obtain ⟨f, g, hfg, hgf⟩ := h
  exact ⟨tcDgrToWkDgr.map f, tcDgrToWkDgr.map g,
    by simpa [tcDgrToWkDgr.map_comp, tcDgrToWkDgr.map_id] using sysDFl_homotopic_imp_sysAllowed hfg,
    by simpa [tcDgrToWkDgr.map_comp, tcDgrToWkDgr.map_id] using sysDFl_homotopic_imp_sysAllowed hgf⟩

/-- When `G` is oriented, one-step `sysTcOSC`-homotopies between `dFlTcFunctor` images correspond to
triangle-collapsing digraph maps out of `crossProduct G.digraph unitIntervalDigraph`. -/
theorem oriented_oneStep_iff_crossProduct_tc {G H : TcDgr.{u}} (hOr : G.digraph.IsOriented)
    (f g : G ⟶ H) (F : G.V × Fin 2 → H.V) :
    (∃ Φ : oscCylFunctor.cyl.obj (dFlTcFunctor.obj G) ⟶ dFlTcFunctor.obj H,
        Φ.toFun = F ∧
          oscCylFunctor.IsOneStepHomotopy (dFlTcFunctor.map f) (dFlTcFunctor.map g) Φ) ↔
      IsTriangleCollapsingDigraphMap
          (crossProduct G.digraph unitIntervalDigraph) H.digraph F ∧
        (∀ x : G.V, F (x, 0) = f.toFun x) ∧ (∀ x : G.V, F (x, 1) = g.toFun x) := by
  have heq := (oscCyl_dFl_eq_dFl_crossProduct_iff_isOriented G.isLoopless).mpr hOr
  rw [isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl, ← heq]
  exact ⟨fun ⟨Φ, hΦF, h0, h1⟩ ↦ hΦF ▸ ⟨Φ.isTriangleCollapsingSimplicialMorphism,
      fun x ↦ congrFun (congrArg TcOSC.Hom.toFun h0) x,
      fun x ↦ congrFun (congrArg TcOSC.Hom.toFun h1) x⟩,
    fun ⟨hF, h0, h1⟩ ↦ ⟨⟨F, hF⟩, rfl, TcOSC.Hom.ext (funext h0), TcOSC.Hom.ext (funext h1)⟩⟩

end Papers.arxiv_2411_04572
