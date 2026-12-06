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

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Papers.arxiv_2411_04572.OSCHomotopy

/-!
# Mapping Cylinders for Path and Ordered Simplicial Complexes

Combinatorial mapping cylinders of weak path morphisms and triangle-collapsing simplicial
morphisms, regularity and pre-simpliciality criteria, pushout universal properties in `WkPathC`,
`WkRPC`, and `TcOSC`, and deformation-retraction homotopy equivalences under standard Lean axioms.

## Main declarations

- `ElementaryPath.mapCylLeft`, `mapCylRight`, `mapCylStep`, `mapCylJump`,
  `PathComplex.MappingCylinderLiteralPath`, `not_dropFirst_closed_mappingCylinderLiteralPath`,
  `PathComplex.MappingCylinderPath`, `PathComplex.mappingCylinder`,
  `mappingCylinder_eq_sInf_literal`, `isRegular_mappingCylinder_iff`.
- `wkMapCylObj`, `mappingCylinderIdIsoCylinder`, `isPushout_wkMapCyl`, `wkRPCMapCylObj`,
  `isPushout_wkRPCMapCyl`, `mapCylRetract`, `mapCylDeform`, `sysWkPathC_objHomotopyEquiv_mapCyl`,
  `sysWkRPC_objHomotopyEquiv_mapCyl`, `sysWkPathC_objHomotopyEquiv_cyl`,
  `sysWkRPC_objHomotopyEquiv_cyl`.
- `isPreSimplicial_mappingCylinder_iff`, `not_isPreSimplicial_mappingCylinder_collapse`,
  `isPreSimplicial_regularize_mappingCylinder`, `oscMapCyl`, `oscMapCylObj`, `isPushout_oscMapCyl`,
  `sysTcOSC_objHomotopyEquiv_oscMapCyl`, `sysTcOSC_objHomotopyEquiv_oscCyl`.

## Source correspondence

- `arXiv:2411.04572v1`, Appendix A (Mapping cylinders, `ms.tex` lines 2922–3094).
- Definition A.1 (lines 2924–2930): for general weak `f`, truncating `(x₀, 0)` from
  `(x₀, 0)(f x₀, 1) … (f xₖ, 1)` leaves `(f x₀, 1) … (f xₖ, 1)`, which need not lie in `P₂`
  (`not_dropFirst_closed_mappingCylinderLiteralPath`). Adding `MappingCylinderPath.mapRight` gives
  the minimal path complex containing the literal clauses (`mappingCylinder_eq_sInf_literal`).
- Proposition A.5 (lines 3086–3093): `MapCyl(f)` is pre-simplicial iff `f` is strong
  (`isPreSimplicial_mappingCylinder_iff`, `not_isPreSimplicial_mappingCylinder_collapse`), whereas
  its regularisation is always pre-simplicial (`isPreSimplicial_regularize_mappingCylinder`).
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory

universe u v

/-! ### Greatest lower bounds on `PathComplex` and elementary paths on `V₁ ⊕ V₂` -/

namespace PathComplex
variable {V : Type u} {𝒮 : Set (PathComplex V)} {P Q : PathComplex V} {k : ℕ}
/-- Arbitrary intersection of path complexes on `V`. -/
instance instInfSet : InfSet (PathComplex V) where
  sInf 𝒮 := { paths := fun k ↦ {p | ∀ Q ∈ 𝒮, p ∈ Q.paths k}
              singleton_mem := fun v Q _ ↦ Q.singleton_mem v
              dropFirst_mem := fun hp Q hQ ↦ Q.dropFirst_mem (hp Q hQ)
              dropLast_mem := fun hp Q hQ ↦ Q.dropLast_mem (hp Q hQ) }
@[simp, grind =] lemma mem_sInf_paths {p : ElementaryPath V k} :
    p ∈ (sInf 𝒮).paths k ↔ ∀ Q ∈ 𝒮, p ∈ Q.paths k := Iff.rfl
/-- Intersection `sInf 𝒮` is contained in each member complex `Q ∈ 𝒮`. -/
lemma sInf_le (hQ : Q ∈ 𝒮) : sInf 𝒮 ≤ Q := fun _ _ hp ↦ hp Q hQ
/-- Greatest-lower-bound property for `sInf` on path complexes. -/
lemma le_sInf (h : ∀ Q ∈ 𝒮, P ≤ Q) : P ≤ sInf 𝒮 := fun k p hp Q hQ ↦ h Q hQ k p hp
lemma le_sInf_iff : P ≤ sInf 𝒮 ↔ ∀ Q ∈ 𝒮, P ≤ Q :=
  ⟨fun hP _ hQ ↦ hP.trans (sInf_le hQ), le_sInf⟩
end PathComplex

/-- Weak path morphisms out of `P.regularize` coincide with weak path morphisms out of `P`. -/
theorem isWeakPathMorphism_regularize_left_iff {V₁ : Type u} {V₂ : Type v}
    {P : PathComplex V₁} {Q : PathComplex V₂} {g : V₁ → V₂} :
    IsWeakPathMorphism P.regularize Q g ↔ IsWeakPathMorphism P Q g :=
  ⟨fun hg k p hp ↦ (Classical.em p.IsRegular).elim (fun hreg ↦ hg k p ⟨hp, hreg⟩) fun hreg ↦
    .inl ((ElementaryPath.not_isRegular_iff_isIrregular.mp hreg).map g),
   fun hg k p hp ↦ hg k p hp.1⟩

/-- Weak path morphisms into `Q.regularize` coincide with weak path morphisms into `Q`. -/
theorem isWeakPathMorphism_regularize_right_iff {V₁ : Type u} {V₂ : Type v}
    {P : PathComplex V₁} {Q : PathComplex V₂} {g : V₁ → V₂} :
    IsWeakPathMorphism P Q.regularize g ↔ IsWeakPathMorphism P Q g :=
  ⟨fun hg k p hp ↦ (hg k p hp).imp id And.left, fun hg k p hp ↦ (hg k p hp).elim .inl fun hmem ↦
    (Classical.em (p.map g).IsRegular).elim (fun hreg ↦ .inr ⟨hmem, hreg⟩) fun hreg ↦
      .inl (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)⟩

section MapCylVertexFun
variable {V₁ : Type u} {V₂ : Type v} (f : V₁ → V₂)
/-- Vertex map `(x, 0) ↦ Sum.inl x`, `(x, 1) ↦ Sum.inr (f x)` from `V₁ × Fin 2` to `V₁ ⊕ V₂`. -/
@[expose] def mapCylFromCylFun (x : V₁ × Fin 2) : V₁ ⊕ V₂ :=
  if x.2 = 0 then Sum.inl x.1 else Sum.inr (f x.1)
lemma mapCylFromCylFun_def (x : V₁ × Fin 2) :
    mapCylFromCylFun f x = if x.2 = 0 then Sum.inl x.1 else Sum.inr (f x.1) := rfl
@[simp, grind =] lemma mapCylFromCylFun_zero (v : V₁) : mapCylFromCylFun f (v, 0) = Sum.inl v := rfl
@[simp, grind =] lemma mapCylFromCylFun_one (v : V₁) : mapCylFromCylFun f (v, 1) = Sum.inr (f v) :=
  rfl
end MapCylVertexFun

/-- Canonical bijection `V ⊕ V ≃ V × Fin 2` (`Sum.inl v ↦ (v, 0)`, `Sum.inr v ↦ (v, 1)`). -/
@[expose] def sumSelfEquivProdFinTwo (V : Type u) : V ⊕ V ≃ V × Fin 2 where
  toFun := Sum.elim (·, 0) (·, 1)
  invFun := mapCylFromCylFun id
  left_inv x := by cases x <;> rfl
  right_inv := fun ⟨_, b⟩ ↦ match b with | 0 => rfl | 1 => rfl
@[simp, grind =] lemma sumSelfEquivProdFinTwo_inl {V : Type u} (v : V) :
    sumSelfEquivProdFinTwo V (Sum.inl v) = (v, 0) := rfl
@[simp, grind =] lemma sumSelfEquivProdFinTwo_inr {V : Type u} (v : V) :
    sumSelfEquivProdFinTwo V (Sum.inr v) = (v, 1) := rfl

namespace ElementaryPath
variable {V₁ : Type u} {V₂ : Type v} {k : ℕ}
/-- Left mapping-cylinder `k`-path `(x₀, 0) … (xₖ, 0)` on `V₁ ⊕ V₂`. -/
@[expose] def mapCylLeft (p : ElementaryPath V₁ k) : ElementaryPath (V₁ ⊕ V₂) k := p.map Sum.inl
lemma mapCylLeft_def (p : ElementaryPath V₁ k) :
    (p.mapCylLeft : ElementaryPath (V₁ ⊕ V₂) k) = p.map Sum.inl := rfl
@[simp, grind =] lemma mapCylLeft_apply (p : ElementaryPath V₁ k) (j : Fin (k + 1)) :
    (p.mapCylLeft : ElementaryPath (V₁ ⊕ V₂) k) j = Sum.inl (p j) := rfl
/-- Right mapping-cylinder `k`-path `(y₀, 1) … (yₖ, 1)` on `V₁ ⊕ V₂`. -/
@[expose] def mapCylRight (q : ElementaryPath V₂ k) : ElementaryPath (V₁ ⊕ V₂) k := q.map Sum.inr
lemma mapCylRight_def (q : ElementaryPath V₂ k) :
    (q.mapCylRight : ElementaryPath (V₁ ⊕ V₂) k) = q.map Sum.inr := rfl
@[simp, grind =] lemma mapCylRight_apply (q : ElementaryPath V₂ k) (j : Fin (k + 1)) :
    (q.mapCylRight : ElementaryPath (V₁ ⊕ V₂) k) j = Sum.inr (q j) := rfl
/-- Mapping-cylinder step `(k + 1)`-path `(x₀, 0) … (xᵢ, 0)(f xᵢ, 1) … (f xₖ, 1)` on `V₁ ⊕ V₂`. -/
@[expose] def mapCylStep (f : V₁ → V₂) (p : ElementaryPath V₁ k) (i : Fin (k + 1)) :
    ElementaryPath (V₁ ⊕ V₂) (k + 1) :=
  ⟨fun j ↦ if h : j.1 ≤ i.1 then Sum.inl (p ⟨j.1, by omega⟩)
    else Sum.inr (f (p ⟨j.1 - 1, by omega⟩))⟩
lemma mapCylStep_def (f : V₁ → V₂) (p : ElementaryPath V₁ k) (i : Fin (k + 1)) :
    p.mapCylStep f i = ⟨fun j ↦ if h : j.1 ≤ i.1 then Sum.inl (p ⟨j.1, by omega⟩)
      else Sum.inr (f (p ⟨j.1 - 1, by omega⟩))⟩ := rfl
@[simp, grind =] lemma mapCylStep_apply (f : V₁ → V₂) (p : ElementaryPath V₁ k) (i : Fin (k + 1))
    (j : Fin (k + 2)) : p.mapCylStep f i j = if h : j.1 ≤ i.1 then Sum.inl (p ⟨j.1, by omega⟩)
      else Sum.inr (f (p ⟨j.1 - 1, by omega⟩)) := rfl
/-- Mapping-cylinder jump `k`-path `(x₀, 0) … (xᵢ, 0)(f xᵢ₊₁, 1) … (f xₖ, 1)` on `V₁ ⊕ V₂`. -/
@[expose] def mapCylJump (f : V₁ → V₂) (p : ElementaryPath V₁ k) (i : Fin k) :
    ElementaryPath (V₁ ⊕ V₂) k := ⟨fun j ↦ if j.1 ≤ i.1 then Sum.inl (p j) else Sum.inr (f (p j))⟩
lemma mapCylJump_def (f : V₁ → V₂) (p : ElementaryPath V₁ k) (i : Fin k) :
    p.mapCylJump f i = ⟨fun j ↦ if j.1 ≤ i.1 then Sum.inl (p j) else Sum.inr (f (p j))⟩ := rfl
@[simp, grind =] lemma mapCylJump_apply (f : V₁ → V₂) (p : ElementaryPath V₁ k) (i : Fin k)
    (j : Fin (k + 1)) :
    p.mapCylJump f i j = if j.1 ≤ i.1 then Sum.inl (p j) else Sum.inr (f (p j)) := rfl
section MapCylPathLemmas
variable (f : V₁ → V₂) (p : ElementaryPath V₁ k)
@[simp] lemma map_mapCylFromCylFun_cylLeft :
    p.cylLeft.map (mapCylFromCylFun f) = p.mapCylLeft := ElementaryPath.ext fun _ ↦ rfl
@[simp] lemma map_mapCylFromCylFun_cylRight :
    p.cylRight.map (mapCylFromCylFun f) = (p.map f).mapCylRight := ElementaryPath.ext fun _ ↦ rfl
@[simp] lemma map_mapCylFromCylFun_cylStep (i : Fin (k + 1)) :
    (p.cylStep i).map (mapCylFromCylFun f) = p.mapCylStep f i :=
  ElementaryPath.ext fun j ↦ by
    simp only [map_apply, cylStep_apply, mapCylFromCylFun_def, mapCylStep_apply]
    by_cases hj : j.1 ≤ i.1 <;> simp [hj]
@[simp] lemma map_mapCylFromCylFun_cylJump (i : Fin k) :
    (p.cylJump i).map (mapCylFromCylFun f) = p.mapCylJump f i :=
  ElementaryPath.ext fun j ↦ by
    simp only [map_apply, cylJump_apply, mapCylFromCylFun_def, mapCylJump_apply]
    by_cases hj : j.1 ≤ i.1 <;> simp [hj]
/-- Deleting vertex `i.succ.castSucc` from `p.mapCylStep f i.succ` yields `p.mapCylJump f i`. -/
theorem mapCylJump_eq_deleteVertex_mapCylStep_succ (i : Fin k) :
    p.mapCylJump f i = (p.mapCylStep f i.succ).deleteVertex i.succ.castSucc := by
  rw [← map_mapCylFromCylFun_cylJump, ← map_mapCylFromCylFun_cylStep, ← map_deleteVertex,
    cylJump_eq_deleteVertex_cylStep_succ]
@[simp] lemma dropFirst_mapCylStep_zero : (p.mapCylStep f 0).dropFirst = (p.map f).mapCylRight := by
  rw [← map_mapCylFromCylFun_cylStep, ← map_dropFirst, dropFirst_cylStep_zero,
    map_mapCylFromCylFun_cylRight]
@[simp] lemma dropLast_mapCylStep_last :
    (p.mapCylStep f (Fin.last k)).dropLast = p.mapCylLeft := by
  rw [← map_mapCylFromCylFun_cylStep, ← map_dropLast, dropLast_cylStep_last,
    map_mapCylFromCylFun_cylLeft]
end MapCylPathLemmas
@[simp] lemma dropFirst_mapCylStep_succ (f : V₁ → V₂) (p : ElementaryPath V₁ (k + 1))
    (i : Fin (k + 1)) : (p.mapCylStep f i.succ).dropFirst = p.dropFirst.mapCylStep f i := by
  rw [← map_mapCylFromCylFun_cylStep, ← map_dropFirst, dropFirst_cylStep_succ,
    map_mapCylFromCylFun_cylStep]
@[simp] lemma dropLast_mapCylStep_castSucc (f : V₁ → V₂) (p : ElementaryPath V₁ (k + 1))
    (i : Fin (k + 1)) : (p.mapCylStep f i.castSucc).dropLast = p.dropLast.mapCylStep f i := by
  rw [← map_mapCylFromCylFun_cylStep, ← map_dropLast, dropLast_cylStep_castSucc,
    map_mapCylFromCylFun_cylStep]
@[simp] lemma isRegular_mapCylLeft_iff {p : ElementaryPath V₁ k} :
    (p.mapCylLeft : ElementaryPath (V₁ ⊕ V₂) k).IsRegular ↔ p.IsRegular :=
  ⟨fun h ↦ h.of_map, fun h ↦ h.map_of_injective Sum.inl_injective⟩
@[simp] lemma isRegular_mapCylRight_iff {q : ElementaryPath V₂ k} :
    (q.mapCylRight : ElementaryPath (V₁ ⊕ V₂) k).IsRegular ↔ q.IsRegular :=
  ⟨fun h ↦ h.of_map, fun h ↦ h.map_of_injective Sum.inr_injective⟩
@[simp] lemma isRegular_mapCylStep_zero_iff {f : V₁ → V₂} {p : ElementaryPath V₁ k} :
    (p.mapCylStep f 0).IsRegular ↔ (p.map f).IsRegular := by
  simp only [isRegular_iff]; refine ⟨fun h a ha heq ↦ h (a + 1) (by omega) ?_, fun h a ha heq ↦ ?_⟩
  · simp only [mapCylStep_apply, Fin.val_zero, show ¬ a + 1 ≤ 0 by omega,
      show ¬ a + 1 + 1 ≤ 0 by omega, ↓reduceDIte]; exact congrArg Sum.inr heq
  · cases a with | zero => simp at heq | succ b =>
      simp only [mapCylStep_apply, Fin.val_zero, show ¬ b + 1 ≤ 0 by omega,
        show ¬ b + 1 + 1 ≤ 0 by omega, ↓reduceDIte, Sum.inr.injEq] at heq
      exact h b (by omega) heq
lemma isRegular_mapCylStep_of_regular {f : V₁ → V₂} {p : ElementaryPath V₁ k}
    (hp : p.IsRegular) (hfp : (p.map f).IsRegular) (i : Fin (k + 1)) :
    (p.mapCylStep f i).IsRegular := fun a ha heq ↦ by
  by_cases ha1 : a + 1 ≤ i.1
  · simp only [mapCylStep_apply, show a ≤ i.1 by omega, ha1, ↓reduceDIte, Sum.inl.injEq] at heq
    exact hp a (by omega) heq
  · by_cases ha0 : a ≤ i.1
    · simp only [mapCylStep_apply, ha0, ha1, ↓reduceDIte, reduceCtorEq] at heq
    · cases a with | zero => omega | succ b =>
        simp only [mapCylStep_apply, ha0, ha1, ↓reduceDIte, Sum.inr.injEq] at heq
        exact hfp b (by omega) heq
lemma IsSimplicial.mapCylLeft {p : ElementaryPath V₁ k} (hp : p.IsSimplicial) :
    (p.mapCylLeft : ElementaryPath (V₁ ⊕ V₂) k).IsSimplicial := Sum.inl_injective.comp hp
lemma IsSimplicial.mapCylRight {q : ElementaryPath V₂ k} (hq : q.IsSimplicial) :
    (q.mapCylRight : ElementaryPath (V₁ ⊕ V₂) k).IsSimplicial := Sum.inr_injective.comp hq
end ElementaryPath

/-! ### Literal vs. minimal mapping cylinder path complexes and regularity -/

section UnbundledPathComplex
variable {V₁ : Type u} {V₂ : Type v} {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂}

/-- The three literal path clauses listed in the mapping-cylinder definition. -/
inductive PathComplex.MappingCylinderLiteralPath (P₁ : PathComplex V₁) (P₂ : PathComplex V₂)
    (f : V₁ → V₂) : ∀ {k : ℕ}, ElementaryPath (V₁ ⊕ V₂) k → Prop
  /-- Left path `(x₀, 0) … (xₖ, 0)` for `x₀ … xₖ ∈ P₁`. -/
  | left {k : ℕ} {p : ElementaryPath V₁ k} (hp : p ∈ P₁.paths k) :
      MappingCylinderLiteralPath P₁ P₂ f p.mapCylLeft
  /-- Right path `(y₀, 1) … (yₖ, 1)` for `y₀ … yₖ ∈ P₂`. -/
  | right {k : ℕ} {q : ElementaryPath V₂ k} (hq : q ∈ P₂.paths k) :
      MappingCylinderLiteralPath P₁ P₂ f q.mapCylRight
  /-- Step path `(x₀, 0) … (xᵢ, 0)(f xᵢ, 1) … (f xₖ, 1)` for `x₀ … xₖ ∈ P₁` and `0 ≤ i ≤ k`. -/
  | step {k : ℕ} {p : ElementaryPath V₁ k} (hp : p ∈ P₁.paths k) (i : Fin (k + 1)) :
      MappingCylinderLiteralPath P₁ P₂ f (p.mapCylStep f i)

/-- `MappingCylinderLiteralPath` is unconditionally closed under `dropLast`. -/
theorem PathComplex.MappingCylinderLiteralPath.dropLast {k : ℕ}
    {r : ElementaryPath (V₁ ⊕ V₂) (k + 1)}
    (hr : PathComplex.MappingCylinderLiteralPath P₁ P₂ f r) :
    PathComplex.MappingCylinderLiteralPath P₁ P₂ f r.dropLast :=
  match hr with
  | .left hp => .left (P₁.dropLast_mem hp) | .right hq => .right (P₂.dropLast_mem hq)
  | @PathComplex.MappingCylinderLiteralPath.step _ _ _ _ _ _ p hp i => match k, p, hp, i with
    | 0, p, hp, i => (show i = Fin.last 0 from Fin.eq_zero i) ▸
        ElementaryPath.dropLast_mapCylStep_last f p ▸ .left hp
    | _ + 1, p, hp, i => Fin.lastCases (ElementaryPath.dropLast_mapCylStep_last f p ▸ .left hp)
        (fun j ↦ ElementaryPath.dropLast_mapCylStep_castSucc f p j ▸ .step (P₁.dropLast_mem hp) j) i

/-- When `f` is strong, `MappingCylinderLiteralPath` is closed under `dropFirst`. -/
theorem PathComplex.MappingCylinderLiteralPath.dropFirst_of_strong
    (hf : IsStrongPathMorphism P₁ P₂ f) {k : ℕ} {r : ElementaryPath (V₁ ⊕ V₂) (k + 1)}
    (hr : PathComplex.MappingCylinderLiteralPath P₁ P₂ f r) :
    PathComplex.MappingCylinderLiteralPath P₁ P₂ f r.dropFirst :=
  match hr with
  | .left hp => .left (P₁.dropFirst_mem hp) | .right hq => .right (P₂.dropFirst_mem hq)
  | @PathComplex.MappingCylinderLiteralPath.step _ _ _ _ _ _ p hp i => match k, p, hp, i with
    | 0, p, hp, i => Fin.eq_zero i ▸ ElementaryPath.dropFirst_mapCylStep_zero f p ▸
        .right (hf 0 p hp)
    | _ + 1, p, hp, i => Fin.cases
        (ElementaryPath.dropFirst_mapCylStep_zero f p ▸ .right (hf _ p hp))
        (fun j ↦ ElementaryPath.dropFirst_mapCylStep_succ f p j ▸ .step (P₁.dropFirst_mem hp) j) i

/-- Inductive membership predicate characterizing the minimal mapping-cylinder path complex. -/
inductive PathComplex.MappingCylinderPath (P₁ : PathComplex V₁) (P₂ : PathComplex V₂)
    (f : V₁ → V₂) : ∀ {k : ℕ}, ElementaryPath (V₁ ⊕ V₂) k → Prop
  /-- Left path `(x₀, 0) … (xₖ, 0)` for `p ∈ P₁`. -/
  | left {k : ℕ} {p : ElementaryPath V₁ k} (hp : p ∈ P₁.paths k) :
      MappingCylinderPath P₁ P₂ f p.mapCylLeft
  /-- Right path `(y₀, 1) … (yₖ, 1)` for `q ∈ P₂`. -/
  | right {k : ℕ} {q : ElementaryPath V₂ k} (hq : q ∈ P₂.paths k) :
      MappingCylinderPath P₁ P₂ f q.mapCylRight
  /-- Step path `(x₀, 0) … (xᵢ, 0)(f xᵢ, 1) … (f xₖ, 1)` for `p ∈ P₁` and `0 ≤ i ≤ k`. -/
  | step {k : ℕ} {p : ElementaryPath V₁ k} (hp : p ∈ P₁.paths k) (i : Fin (k + 1)) :
      MappingCylinderPath P₁ P₂ f (p.mapCylStep f i)
  /-- Truncated step image `(f x₀, 1) … (f xₖ, 1) = (p.mapCylStep f 0).dropFirst` for `p ∈ P₁`. -/
  | mapRight {k : ℕ} {p : ElementaryPath V₁ k} (hp : p ∈ P₁.paths k) :
      MappingCylinderPath P₁ P₂ f (p.map f).mapCylRight

private lemma PathComplex.MappingCylinderLiteralPath.toMappingCylinderPath {k : ℕ}
    {r : ElementaryPath (V₁ ⊕ V₂) k} (hr : PathComplex.MappingCylinderLiteralPath P₁ P₂ f r) :
    PathComplex.MappingCylinderPath P₁ P₂ f r :=
  match hr with | .left hp => .left hp | .right hq => .right hq | .step hp i => .step hp i

/-- When `f` is strong, `MappingCylinderPath` coincides with `MappingCylinderLiteralPath`. -/
theorem mappingCylinderPath_iff_literal_of_strong (hf : IsStrongPathMorphism P₁ P₂ f)
    {k : ℕ} {r : ElementaryPath (V₁ ⊕ V₂) k} :
    PathComplex.MappingCylinderPath P₁ P₂ f r ↔ PathComplex.MappingCylinderLiteralPath P₁ P₂ f r :=
  ⟨fun | .left hp => .left hp | .right hq => .right hq
       | .step hp i => .step hp i | .mapRight hp => .right (hf _ _ hp),
   fun hr ↦ hr.toMappingCylinderPath⟩

/-- The combinatorial mapping cylinder `MapCyl(f)` of `f : V₁ → V₂` between `P₁` and `P₂`. -/
def PathComplex.mappingCylinder (P₁ : PathComplex V₁) (P₂ : PathComplex V₂) (f : V₁ → V₂) :
    PathComplex (V₁ ⊕ V₂) where
  paths _ := {r | PathComplex.MappingCylinderPath P₁ P₂ f r}
  singleton_mem | Sum.inl v => MappingCylinderPath.left (P₁.singleton_mem v)
                | Sum.inr w => MappingCylinderPath.right (P₂.singleton_mem w)
  dropFirst_mem {k _} hr := match hr with
    | .left hp => MappingCylinderPath.left (P₁.dropFirst_mem hp)
    | .right hq => MappingCylinderPath.right (P₂.dropFirst_mem hq)
    | .mapRight hp => MappingCylinderPath.mapRight (P₁.dropFirst_mem hp)
    | @MappingCylinderPath.step _ _ _ _ _ _ p hp i => match k, p, hp, i with
      | 0, p, hp, i => Fin.eq_zero i ▸ ElementaryPath.dropFirst_mapCylStep_zero f p ▸
          MappingCylinderPath.mapRight hp
      | _ + 1, p, hp, i =>
        Fin.cases (ElementaryPath.dropFirst_mapCylStep_zero f p ▸ MappingCylinderPath.mapRight hp)
          (fun j ↦ ElementaryPath.dropFirst_mapCylStep_succ f p j ▸
            MappingCylinderPath.step (P₁.dropFirst_mem hp) j) i
  dropLast_mem {k _} hr := match hr with
    | .left hp => MappingCylinderPath.left (P₁.dropLast_mem hp)
    | .right hq => MappingCylinderPath.right (P₂.dropLast_mem hq)
    | .mapRight hp => MappingCylinderPath.mapRight (P₁.dropLast_mem hp)
    | @MappingCylinderPath.step _ _ _ _ _ _ p hp i => match k, p, hp, i with
      | 0, p, hp, i => (show i = Fin.last 0 from Fin.eq_zero i) ▸
          ElementaryPath.dropLast_mapCylStep_last f p ▸ MappingCylinderPath.left hp
      | _ + 1, p, hp, i =>
        Fin.lastCases (ElementaryPath.dropLast_mapCylStep_last f p ▸ MappingCylinderPath.left hp)
          (fun j ↦ ElementaryPath.dropLast_mapCylStep_castSucc f p j ▸
            MappingCylinderPath.step (P₁.dropLast_mem hp) j) i

@[simp, grind =] lemma PathComplex.mem_mappingCylinder_paths {k : ℕ}
    {r : ElementaryPath (V₁ ⊕ V₂) k} :
    r ∈ (PathComplex.mappingCylinder P₁ P₂ f).paths k ↔
      PathComplex.MappingCylinderPath P₁ P₂ f r := Iff.rfl

/-- `mappingCylinder P₁ P₂ f` is the smallest path complex containing all literal clauses. -/
theorem mappingCylinder_eq_sInf_literal (P₁ : PathComplex V₁) (P₂ : PathComplex V₂) (f : V₁ → V₂) :
    PathComplex.mappingCylinder P₁ P₂ f =
      sInf {Q : PathComplex (V₁ ⊕ V₂) | ∀ k (r : ElementaryPath (V₁ ⊕ V₂) k),
        PathComplex.MappingCylinderLiteralPath P₁ P₂ f r → r ∈ Q.paths k} := by
  refine le_antisymm (PathComplex.le_sInf fun Q hQ k r hr ↦ ?_)
    (PathComplex.sInf_le fun _ _ hr ↦ hr.toMappingCylinderPath)
  cases hr with
  | left hp => exact hQ _ _ (.left hp)
  | right hq => exact hQ _ _ (.right hq)
  | step hp i => exact hQ _ _ (.step hp i)
  | @mapRight k p hp =>
    exact ElementaryPath.dropFirst_mapCylStep_zero f p ▸ Q.dropFirst_mem (hQ (k + 1) _ (.step hp 0))

/-- Right vertex inclusion `Sum.inr` is a strong path morphism into `mappingCylinder P₁ P₂ f`. -/
theorem isStrongPathMorphism_mapCylInr (P₁ : PathComplex V₁) (P₂ : PathComplex V₂)
    (f : V₁ → V₂) : IsStrongPathMorphism P₂ (PathComplex.mappingCylinder P₁ P₂ f) Sum.inr :=
  fun _ _ hq ↦ PathComplex.MappingCylinderPath.right hq

/-- Cylinder comparison `mapCylFromCylFun f` is a strong path morphism from `P₁.cylinder`. -/
theorem isStrongPathMorphism_mapCylFromCylFun (P₁ : PathComplex V₁) (P₂ : PathComplex V₂)
    (f : V₁ → V₂) : IsStrongPathMorphism P₁.cylinder (PathComplex.mappingCylinder P₁ P₂ f)
      (mapCylFromCylFun f) := fun _ _ hq ↦ match hq with
  | PathComplex.CylinderPath.left hp =>
    ElementaryPath.map_mapCylFromCylFun_cylLeft f _ ▸ PathComplex.MappingCylinderPath.left hp
  | PathComplex.CylinderPath.right hp =>
    ElementaryPath.map_mapCylFromCylFun_cylRight f _ ▸ PathComplex.MappingCylinderPath.mapRight hp
  | PathComplex.CylinderPath.step hp i =>
    ElementaryPath.map_mapCylFromCylFun_cylStep f _ i ▸ PathComplex.MappingCylinderPath.step hp i

/-- For weak `f : P₁ → P₂` between regular path complexes, `MapCyl(f)` is regular iff `f` is
strong. -/
theorem isRegular_mappingCylinder_iff (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular)
    (hf : IsWeakPathMorphism P₁ P₂ f) :
    (PathComplex.mappingCylinder P₁ P₂ f).IsRegular ↔ IsStrongPathMorphism P₁ P₂ f :=
  ⟨fun hreg k p hp ↦ (hf k p hp).resolve_left (ElementaryPath.not_isIrregular_iff_isRegular.mpr
    (ElementaryPath.isRegular_mapCylStep_zero_iff.mp
      (hreg (PathComplex.MappingCylinderPath.step hp 0)))),
   fun hst _ _ hr ↦ match (show PathComplex.MappingCylinderPath P₁ P₂ f _ from hr) with
    | .left hp => ElementaryPath.isRegular_mapCylLeft_iff.mpr (hP₁ hp)
    | .right hq => ElementaryPath.isRegular_mapCylRight_iff.mpr (hP₂ hq)
    | .step hp i => ElementaryPath.isRegular_mapCylStep_of_regular (hP₁ hp) (hP₂ (hst _ _ hp)) i
    | .mapRight hp => ElementaryPath.isRegular_mapCylRight_iff.mpr (hP₂ (hst _ _ hp))⟩
end UnbundledPathComplex

private def finTwoSimplexOSC : OrderedSimplicialComplex (Fin 2) where
  simplices _ := {p | StrictMono p}
  isSimplicial hp := hp.injective
  singleton_mem _ a b hab := absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm ▸ hab) (lt_irrefl _)
  deleteVertex_mem i hp := hp.comp (Fin.strictMono_succAbove i)

private lemma finTwoSimplexOSC_one :
    finTwoSimplexOSC.simplices 1 = {ElementaryPath.pair 0 1} := by
  have hp01 : ElementaryPath.pair (0 : Fin 2) 1 ∈ finTwoSimplexOSC.simplices 1 :=
    fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
      have hab' : a < b := hab
      match a, ha, b, hb with
      | 0, _, 1, _ => change (0 : Fin 2) < 1; decide
      | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ => omega
  ext p; rw [ElementaryPath.eq_pair p]
  simp only [finTwoSimplexOSC, Set.mem_ofPred_eq, Set.mem_singleton_iff, ElementaryPath.pair_inj]
  refine ⟨fun hp ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [h0, h1]; exact hp01⟩
  have hlt : (p 0).1 < (p 1).1 := hp (show (0 : Fin 2) < 1 by decide)
  have h1lt := (p 1).2; exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

private lemma unitTopOSC_one : (⊤ : OrderedSimplicialComplex Unit).simplices 1 = ∅ := by
  ext q; simp only [OrderedSimplicialComplex.mem_top_simplices, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ absurd (@h 0 1 rfl) (by decide)

private lemma isWeakPathMorphism_finTwo_to_unit :
    IsWeakPathMorphism finTwoSimplexOSC.toPathComplex
      (⊤ : OrderedSimplicialComplex Unit).toPathComplex (fun _ ↦ ()) :=
  fun k _ _ ↦ match k with
  | 0 => .inr ((⊤ : OrderedSimplicialComplex Unit).zero_mem _) | _ + 1 => .inl ⟨0, by omega, rfl⟩

/-- Genuine counterexample on `Fin 2` and `Unit`: `(pair 0 1).mapCylStep f 0` satisfies
`MappingCylinderLiteralPath` for weak constant `f`, whereas its `dropFirst` does not. -/
theorem not_dropFirst_closed_mappingCylinderLiteralPath :
    ∃ (P₁ : PathComplex (Fin 2)) (P₂ : PathComplex Unit) (f : Fin 2 → Unit),
      P₁.IsRegular ∧ P₂.IsRegular ∧ P₁.paths 1 = {ElementaryPath.pair 0 1} ∧
      P₂.paths 1 = ∅ ∧ IsWeakPathMorphism P₁ P₂ f ∧
      PathComplex.MappingCylinderLiteralPath P₁ P₂ f ((ElementaryPath.pair 0 1).mapCylStep f 0) ∧
      ((ElementaryPath.pair 0 1).mapCylStep f 0).dropFirst =
        (ElementaryPath.pair () ()).mapCylRight ∧
      ¬ PathComplex.MappingCylinderLiteralPath P₁ P₂ f
        ((ElementaryPath.pair 0 1).mapCylStep f 0).dropFirst := by
  have hp01 : ElementaryPath.pair 0 1 ∈ finTwoSimplexOSC.toPathComplex.paths 1 := by
    change _ ∈ finTwoSimplexOSC.simplices 1; rw [finTwoSimplexOSC_one]; rfl
  refine ⟨finTwoSimplexOSC.toPathComplex, (⊤ : OrderedSimplicialComplex Unit).toPathComplex,
    fun _ ↦ (), finTwoSimplexOSC.isRegular_toPathComplex,
    (⊤ : OrderedSimplicialComplex Unit).isRegular_toPathComplex, finTwoSimplexOSC_one,
    unitTopOSC_one, isWeakPathMorphism_finTwo_to_unit, .step hp01 0,
    by rw [ElementaryPath.dropFirst_mapCylStep_zero, ElementaryPath.map_pair], ?_⟩
  rw [ElementaryPath.dropFirst_mapCylStep_zero, ElementaryPath.map_pair]
  intro hmem; generalize hr : (ElementaryPath.pair () ()).mapCylRight = r at hmem
  cases hmem with
  | left _ | step _ _ => have h0 := congrArg (· 0) hr; simp at h0
  | right hq => change _ ∈ (⊤ : OrderedSimplicialComplex Unit).simplices 1 at hq
                rw [unitTopOSC_one] at hq; exact hq

/-- Forward strong path morphism `mappingCylinder P P id → P.cylinder` via `sumSelfEquivProdFinTwo`.
-/
theorem isStrongPathMorphism_mapCylId_to_cylinder {V : Type u} (P : PathComplex V) :
    IsStrongPathMorphism (PathComplex.mappingCylinder P P id) P.cylinder
      (sumSelfEquivProdFinTwo V) := fun _ _ hr ↦
  match (show PathComplex.MappingCylinderPath P P id _ from hr) with
  | .left hp => PathComplex.CylinderPath.left hp
  | .right hq | .mapRight hq => PathComplex.CylinderPath.right hq
  | @PathComplex.MappingCylinderPath.step _ _ _ _ _ _ p hp i => by
    have heq : (p.mapCylStep id i).map (sumSelfEquivProdFinTwo V) = p.cylStep i :=
      ElementaryPath.ext fun j ↦ by
        simp only [ElementaryPath.map_apply, ElementaryPath.mapCylStep_apply,
          ElementaryPath.cylStep_apply]; by_cases hj : j.1 ≤ i.1 <;> simp [hj]
    exact heq ▸ PathComplex.CylinderPath.step hp i

/-- Inverse strong path morphism `P.cylinder → mappingCylinder P P id`. -/
theorem isStrongPathMorphism_cylinder_to_mapCylId {V : Type u} (P : PathComplex V) :
    IsStrongPathMorphism P.cylinder (PathComplex.mappingCylinder P P id)
      (sumSelfEquivProdFinTwo V).symm := isStrongPathMorphism_mapCylFromCylFun P P id

/-! ### Bundled mapping cylinders and pushout universal properties in `WkPathC` and `WkRPC` -/

/-- Bundled mapping-cylinder object `MapCyl(f)` in `WkPathC`. -/
def wkMapCylObj {X Y : WkPathC.{u}} (f : X ⟶ Y) : WkPathC.{u} :=
  ⟨X.V ⊕ Y.V, PathComplex.mappingCylinder X.complex Y.complex f.toFun⟩
/-- Right inclusion morphism `Y ⟶ MapCyl(f)` (`y ↦ Sum.inr y`) in `WkPathC`. -/
def wkMapCylInr {X Y : WkPathC.{u}} (f : X ⟶ Y) : Y ⟶ wkMapCylObj f :=
  ⟨Sum.inr, (isStrongPathMorphism_mapCylInr X.complex Y.complex f.toFun).isWeakPathMorphism⟩
/-- Cylinder-to-mapping-cylinder morphism `Cyl(X) ⟶ MapCyl(f)` in `WkPathC`. -/
def wkMapCylFromCyl {X Y : WkPathC.{u}} (f : X ⟶ Y) :
    wkPathCCylFunctor.cyl.obj X ⟶ wkMapCylObj f :=
  ⟨mapCylFromCylFun f.toFun,
    (isStrongPathMorphism_mapCylFromCylFun X.complex Y.complex f.toFun).isWeakPathMorphism⟩

/-- Isomorphism `MapCyl(𝟙 X) ≅ Cyl(X)` in `WkPathC` induced by `sumSelfEquivProdFinTwo X.V`. -/
def mappingCylinderIdIsoCylinder (X : WkPathC.{u}) :
    wkMapCylObj (𝟙 X) ≅ wkPathCCylFunctor.cyl.obj X where
  hom := ⟨sumSelfEquivProdFinTwo X.V,
    (isStrongPathMorphism_mapCylId_to_cylinder X.complex).isWeakPathMorphism⟩
  inv := ⟨(sumSelfEquivProdFinTwo X.V).symm,
    (isStrongPathMorphism_cylinder_to_mapCylId X.complex).isWeakPathMorphism⟩
  hom_inv_id := WkPathC.Hom.ext (funext (sumSelfEquivProdFinTwo X.V).left_inv)
  inv_hom_id := WkPathC.Hom.ext (funext (sumSelfEquivProdFinTwo X.V).right_inv)

/-- Pushout universal property of `wkMapCylObj f` in `WkPathC`. -/
theorem isPushout_wkMapCyl {X Y : WkPathC.{u}} (f : X ⟶ Y) :
    CategoryTheory.IsPushout f (wkPathCCylFunctor.ι₁.app X)
      (wkMapCylInr f) (wkMapCylFromCyl f) := by
  refine CategoryTheory.IsPushout.mk' (WkPathC.Hom.ext (funext fun _ ↦ rfl))
    (fun Z φ φ' h₁ h₂ ↦ WkPathC.Hom.ext (funext fun
      | .inl x => congrFun (congrArg WkPathC.Hom.toFun h₂) (x, 0)
      | .inr y => congrFun (congrArg WkPathC.Hom.toFun h₁) y)) fun Z ψ₁ ψ₂ hcomm ↦ ?_
  let φFun : X.V ⊕ Y.V → Z.V := Sum.elim (fun x ↦ ψ₂.toFun (x, 0)) ψ₁.toFun
  have hcomp : φFun ∘ mapCylFromCylFun f.toFun = ψ₂.toFun := funext fun ⟨x, b⟩ ↦
    match b with | 0 => rfl | 1 => congrFun (congrArg WkPathC.Hom.toFun hcomm) x
  refine ⟨⟨φFun, ?_⟩, WkPathC.Hom.ext (funext fun _ ↦ rfl), WkPathC.Hom.ext hcomp⟩
  change IsWeakPathMorphism (PathComplex.mappingCylinder X.complex Y.complex f.toFun)
    Z.complex φFun
  intro k r hr; cases hr with
  | @left _ p hp =>
    rw [← ElementaryPath.map_mapCylFromCylFun_cylLeft f.toFun p, ElementaryPath.map_comp, hcomp]
    exact ψ₂.isWeakPathMorphism k p.cylLeft (PathComplex.CylinderPath.left hp)
  | @right _ q hq => exact ψ₁.isWeakPathMorphism k q hq
  | @step k₀ p hp i =>
    rw [← ElementaryPath.map_mapCylFromCylFun_cylStep f.toFun p i, ElementaryPath.map_comp, hcomp]
    exact ψ₂.isWeakPathMorphism (k₀ + 1) (p.cylStep i) (PathComplex.CylinderPath.step hp i)
  | @mapRight _ p hp =>
    rw [← ElementaryPath.map_mapCylFromCylFun_cylRight f.toFun p, ElementaryPath.map_comp, hcomp]
    exact ψ₂.isWeakPathMorphism k p.cylRight (PathComplex.CylinderPath.right hp)

/-- Bundled regularised mapping-cylinder object `reg(MapCyl(f))` in `WkRPC`. -/
def wkRPCMapCylObj {X Y : WkRPC.{u}} (f : X ⟶ Y) : WkRPC.{u} :=
  wkRegularizeFunctor.obj (wkMapCylObj (wkRPCToWkPathC.map f))
/-- Right inclusion morphism `Y ⟶ reg(MapCyl(f))` in `WkRPC`. -/
def wkRPCMapCylInr {X Y : WkRPC.{u}} (f : X ⟶ Y) : Y ⟶ wkRPCMapCylObj f :=
  ⟨Sum.inr, isWeakPathMorphism_regularize_right_iff.mpr
    (wkMapCylInr (wkRPCToWkPathC.map f)).isWeakPathMorphism⟩
/-- Cylinder-to-mapping-cylinder morphism `Cyl(X) ⟶ reg(MapCyl(f))` in `WkRPC`. -/
def wkRPCMapCylFromCyl {X Y : WkRPC.{u}} (f : X ⟶ Y) :
    wkRPCCylFunctor.cyl.obj X ⟶ wkRPCMapCylObj f :=
  ⟨mapCylFromCylFun f.toFun, isWeakPathMorphism_regularize_right_iff.mpr
    (wkMapCylFromCyl (wkRPCToWkPathC.map f)).isWeakPathMorphism⟩

/-- Pushout universal property of the regularised mapping cylinder `wkRPCMapCylObj f` in `WkRPC`. -/
theorem isPushout_wkRPCMapCyl {X Y : WkRPC.{u}} (f : X ⟶ Y) :
    CategoryTheory.IsPushout f (wkRPCCylFunctor.ι₁.app X)
      (wkRPCMapCylInr f) (wkRPCMapCylFromCyl f) := by
  have hpo := isPushout_wkMapCyl (wkRPCToWkPathC.map f)
  refine CategoryTheory.IsPushout.mk' (WkRPC.Hom.ext (funext fun _ ↦ rfl))
    (fun Z φ φ' h₁ h₂ ↦ WkRPC.Hom.ext (funext fun
      | .inl x => congrFun (congrArg WkRPC.Hom.toFun h₂) (x, 0)
      | .inr y => congrFun (congrArg WkRPC.Hom.toFun h₁) y)) fun Z ψ₁ ψ₂ hcomm ↦ ?_
  have hcomm' : wkRPCToWkPathC.map f ≫ wkRPCToWkPathC.map ψ₁ =
      wkPathCCylFunctor.ι₁.app (wkRPCToWkPathC.obj X) ≫ wkRPCToWkPathC.map ψ₂ :=
    WkPathC.Hom.ext (congrArg WkRPC.Hom.toFun hcomm)
  let φ := hpo.desc (wkRPCToWkPathC.map ψ₁) (wkRPCToWkPathC.map ψ₂) hcomm'
  exact ⟨⟨φ.toFun, isWeakPathMorphism_regularize_left_iff.mpr φ.isWeakPathMorphism⟩,
    WkRPC.Hom.ext (congrArg WkPathC.Hom.toFun (hpo.inl_desc _ _ hcomm')),
    WkRPC.Hom.ext (congrArg WkPathC.Hom.toFun (hpo.inr_desc _ _ hcomm'))⟩

/-! ### Explicit deformation retraction and homotopy equivalence in `WkPathC` and `WkRPC` -/

section MapCylRetractDeform
variable {V₁ : Type u} {V₂ : Type v}
/-- Retraction vertex map `ρ : V₁ ⊕ V₂ → V₂` sending `Sum.inl x ↦ f x` and `Sum.inr y ↦ y`. -/
@[expose] def mapCylRetract (f : V₁ → V₂) : V₁ ⊕ V₂ → V₂ := Sum.elim f id
lemma mapCylRetract_def (f : V₁ → V₂) : mapCylRetract f = Sum.elim f id := rfl
@[simp, grind =] lemma mapCylRetract_inl (f : V₁ → V₂) (x : V₁) : mapCylRetract f (Sum.inl x) = f x
  := rfl
@[simp, grind =] lemma mapCylRetract_inr (f : V₁ → V₂) (y : V₂) : mapCylRetract f (Sum.inr y) = y :=
  rfl
@[simp] lemma mapCylRetract_comp_inr (f : V₁ → V₂) : mapCylRetract f ∘ Sum.inr = id :=
  funext fun _ ↦ rfl

/-- When `f : P₁ → P₂` is a weak path morphism, `mapCylRetract f` is a weak path morphism. -/
theorem isWeakPathMorphism_mapCylRetract {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) :
    IsWeakPathMorphism (PathComplex.mappingCylinder P₁ P₂ f) P₂ (mapCylRetract f) :=
  fun k _ hr ↦ match (show PathComplex.MappingCylinderPath P₁ P₂ f _ from hr) with
  | .left hp | .mapRight hp => hf k _ hp | .right hq => .inr hq
  | @PathComplex.MappingCylinderPath.step _ _ _ _ _ _ p _ i => .inl ⟨i.1, i.isLt, by
      change mapCylRetract f (p.mapCylStep f i i.castSucc) =
        mapCylRetract f (p.mapCylStep f i i.succ); simp⟩

/-- Deformation-homotopy vertex map `F : (V₁ ⊕ V₂) × Fin 2 → V₁ ⊕ V₂`. -/
@[expose] def mapCylDeform (f : V₁ → V₂) (z : (V₁ ⊕ V₂) × Fin 2) : V₁ ⊕ V₂ :=
  if z.2 = 0 then z.1 else Sum.inr (mapCylRetract f z.1)
lemma mapCylDeform_def (f : V₁ → V₂) (z : (V₁ ⊕ V₂) × Fin 2) :
    mapCylDeform f z = if z.2 = 0 then z.1 else Sum.inr (mapCylRetract f z.1) := rfl
@[simp, grind =] lemma mapCylDeform_zero (f : V₁ → V₂) (v : V₁ ⊕ V₂) : mapCylDeform f (v, 0) = v :=
  rfl
@[simp, grind =] lemma mapCylDeform_one (f : V₁ → V₂) (v : V₁ ⊕ V₂) :
    mapCylDeform f (v, 1) = Sum.inr (mapCylRetract f v) := rfl
@[simp] lemma mapCylDeform_inl_one (f : V₁ → V₂) (x : V₁) :
    mapCylDeform f (Sum.inl x, 1) = Sum.inr (f x) := rfl
@[simp] lemma mapCylDeform_inr_one (f : V₁ → V₂) (y : V₂) :
    mapCylDeform f (Sum.inr y, 1) = Sum.inr y := rfl

private lemma map_mapCylDeform_cylStep_mapCylLeft {k : ℕ} (f : V₁ → V₂) (p : ElementaryPath V₁ k)
    (j : Fin (k + 1)) :
    ((p.mapCylLeft : ElementaryPath (V₁ ⊕ V₂) k).cylStep j).map (mapCylDeform f) =
      p.mapCylStep f j :=
  ElementaryPath.ext fun a ↦ by
    simp only [ElementaryPath.map_apply, ElementaryPath.cylStep_apply,
      ElementaryPath.mapCylLeft_apply, mapCylDeform_def, ElementaryPath.mapCylStep_apply]
    by_cases ha : a.1 ≤ j.1 <;> simp [ha]

private lemma isIrregular_map_mapCylDeform_cylStep_of_inr {k : ℕ} (f : V₁ → V₂)
    {r : ElementaryPath (V₁ ⊕ V₂) k} {j : Fin (k + 1)} (hrj : ∃ y, r j = Sum.inr y) :
    ((r.cylStep j).map (mapCylDeform f)).IsIrregular := by
  rcases hrj with ⟨y, hrj⟩; refine ⟨j.1, j.isLt, ?_⟩
  change mapCylDeform f (r.cylStep j j.castSucc) = mapCylDeform f (r.cylStep j j.succ)
  rw [ElementaryPath.cylStep_castSucc_self, ElementaryPath.cylStep_succ_self, hrj]; rfl

private lemma isIrregular_map_mapCylDeform_cylStep_mapCylStep {k : ℕ} (f : V₁ → V₂)
    (p : ElementaryPath V₁ k) (m : Fin (k + 1)) (j : Fin (k + 2)) :
    (((p.mapCylStep f m).cylStep j).map (mapCylDeform f)).IsIrregular := by
  by_cases hmj : m.1 < j.1
  · exact isIrregular_map_mapCylDeform_cylStep_of_inr f
      ⟨_, by simp [ElementaryPath.mapCylStep_apply, Nat.not_le.mpr hmj]; rfl⟩
  · refine ⟨m.1 + 1, by omega, ?_⟩
    simp only [ElementaryPath.map_apply, ElementaryPath.cylStep_apply,
      show ¬ m.1 + 1 ≤ j.1 by omega, show ¬ m.1 + 1 + 1 ≤ j.1 by omega, ↓reduceIte,
      mapCylDeform_one, ElementaryPath.mapCylStep_apply, show m.1 + 1 - 1 ≤ m.1 by omega,
      show ¬ m.1 + 1 + 1 - 1 ≤ m.1 by omega, ↓reduceDIte, mapCylRetract_inl, mapCylRetract_inr]
    rfl

/-- When `f : P₁ → P₂` is weak, `mapCylDeform f` is weak `Cyl(MapCyl(f)) → MapCyl(f)`. -/
theorem isWeakPathMorphism_mapCylDeform {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂}
    (hf : IsWeakPathMorphism P₁ P₂ f) :
    IsWeakPathMorphism (PathComplex.mappingCylinder P₁ P₂ f).cylinder
      (PathComplex.mappingCylinder P₁ P₂ f) (mapCylDeform f) := by
  intro l q hq; cases hq with
  | left hr => exact .inr hr
  | right hr => exact ((isStrongPathMorphism_mapCylInr P₁ P₂ f).isWeakPathMorphism.comp
      (isWeakPathMorphism_mapCylRetract hf)) l _ hr
  | step hrm j =>
    cases hrm with
    | left hp =>
      exact map_mapCylDeform_cylStep_mapCylLeft f _ j ▸
        .inr (PathComplex.MappingCylinderPath.step hp j)
    | right _ | mapRight _ => exact .inl (isIrregular_map_mapCylDeform_cylStep_of_inr f ⟨_, rfl⟩)
    | step _ m => exact .inl (isIrregular_map_mapCylDeform_cylStep_mapCylStep f _ m j)
end MapCylRetractDeform

/-- Bundled retraction morphism `MapCyl(f) ⟶ Y` in `WkPathC`. -/
def wkMapCylRetract {X Y : WkPathC.{u}} (f : X ⟶ Y) : wkMapCylObj f ⟶ Y :=
  ⟨mapCylRetract f.toFun, isWeakPathMorphism_mapCylRetract f.isWeakPathMorphism⟩
@[reassoc (attr := simp)] lemma wkMapCylInr_retract {X Y : WkPathC.{u}} (f : X ⟶ Y) :
    wkMapCylInr f ≫ wkMapCylRetract f = 𝟙 Y := WkPathC.Hom.ext (funext fun _ ↦ rfl)
/-- Bundled deformation one-step homotopy `Cyl(MapCyl(f)) ⟶ MapCyl(f)` in `WkPathC`. -/
def wkMapCylDeformHom {X Y : WkPathC.{u}} (f : X ⟶ Y) :
    wkPathCCylFunctor.cyl.obj (wkMapCylObj f) ⟶ wkMapCylObj f :=
  ⟨mapCylDeform f.toFun, isWeakPathMorphism_mapCylDeform f.isWeakPathMorphism⟩
/-- `wkMapCylDeformHom f` is a one-step homotopy from `𝟙` to `wkMapCylRetract f ≫ wkMapCylInr f`. -/
theorem isOneStepHomotopy_wkMapCylDeformHom {X Y : WkPathC.{u}} (f : X ⟶ Y) :
    wkPathCCylFunctor.IsOneStepHomotopy (𝟙 (wkMapCylObj f))
      (wkMapCylRetract f ≫ wkMapCylInr f) (wkMapCylDeformHom f) :=
  ⟨WkPathC.Hom.ext (funext fun _ ↦ rfl), WkPathC.Hom.ext (funext fun _ ↦ rfl)⟩

/-- Every mapping cylinder `MapCyl(f)` in `WkPathC` is `sysWkPathC`-homotopy equivalent to `Y`. -/
theorem sysWkPathC_objHomotopyEquiv_mapCyl {X Y : WkPathC.{u}} (f : X ⟶ Y) :
    sysWkPathC.ObjHomotopyEquiv (wkMapCylObj f) Y :=
  have hstep : sysWkPathC.OneStep (𝟙 (wkMapCylObj f)) (wkMapCylRetract f ≫ wkMapCylInr f) :=
    ⟨wkMapCylDeformHom f, isOneStepHomotopy_wkMapCylDeformHom f⟩
  ⟨wkMapCylRetract f, wkMapCylInr f, hstep.homotopic.symm, by simp⟩

/-- Bundled retraction morphism `reg(MapCyl(f)) ⟶ Y` in `WkRPC`. -/
def wkRPCMapCylRetract {X Y : WkRPC.{u}} (f : X ⟶ Y) : wkRPCMapCylObj f ⟶ Y :=
  ⟨mapCylRetract f.toFun, isWeakPathMorphism_regularize_left_iff.mpr
    (isWeakPathMorphism_mapCylRetract f.isWeakPathMorphism)⟩

/-- Every regularised mapping cylinder `wkRPCMapCylObj f` is `sysWkRPC`-homotopy equivalent to `Y`.
-/
theorem sysWkRPC_objHomotopyEquiv_mapCyl {X Y : WkRPC.{u}} (f : X ⟶ Y) :
    sysWkRPC.ObjHomotopyEquiv (wkRPCMapCylObj f) Y := by
  let M := wkMapCylObj (wkRPCToWkPathC.map f)
  have hF : IsWeakPathMorphism M.complex.regularize.cylinder M.complex.regularize
      (mapCylDeform f.toFun) := M.complex.regularize_cylinder_eq.symm ▸
    isWeakPathMorphism_regularize_left_iff.mpr (isWeakPathMorphism_regularize_right_iff.mpr
      (isWeakPathMorphism_mapCylDeform f.isWeakPathMorphism))
  have hstep : sysWkRPC.OneStep (𝟙 (wkRPCMapCylObj f)) (wkRPCMapCylRetract f ≫ wkRPCMapCylInr f) :=
    ⟨⟨mapCylDeform f.toFun, hF⟩, WkRPC.Hom.ext (funext fun _ ↦ rfl),
      WkRPC.Hom.ext (funext fun _ ↦ rfl)⟩
  have hid : wkRPCMapCylInr f ≫ wkRPCMapCylRetract f = 𝟙 Y := WkRPC.Hom.ext (funext fun _ ↦ rfl)
  exact ⟨wkRPCMapCylRetract f, wkRPCMapCylInr f, hstep.homotopic.symm, hid ▸ .refl _⟩

/-- Every cylinder `Cyl(X)` in `WkPathC` is `sysWkPathC`-homotopy equivalent to `X`. -/
theorem sysWkPathC_objHomotopyEquiv_cyl (X : WkPathC.{u}) :
    sysWkPathC.ObjHomotopyEquiv (wkPathCCylFunctor.cyl.obj X) X :=
  wkPathCCylFunctor.isTransitive_toOneStepSystem.objHomotopyEquiv_trans
    (OneStepSystem.ObjHomotopyEquiv.of_iso (mappingCylinderIdIsoCylinder X).symm)
    (sysWkPathC_objHomotopyEquiv_mapCyl (𝟙 X))

/-- Every cylinder `Cyl(X)` in `WkRPC` is `sysWkRPC`-homotopy equivalent to `X`. -/
theorem sysWkRPC_objHomotopyEquiv_cyl (X : WkRPC.{u}) :
    sysWkRPC.ObjHomotopyEquiv (wkRPCCylFunctor.cyl.obj X) X := by
  rw [← sysWkRPC_eq_pullback, OneStepSystem.pullback_objHomotopyEquiv_iff_of_full]
  exact sysWkPathC_objHomotopyEquiv_cyl (wkRPCToWkPathC.obj X)

/-! ### Ordered simplicial mapping cylinders, pre-simpliciality, and `TcOSC` pushouts/homotopies -/

/-- Genuine counterexample on `Fin 2` and `Unit`: for the triangle-collapsing collapse `f` of the
`1`-simplex `0 → 1` to `Unit`, `(pair 0 1).mapCylStep f 0` is literal yet not simplicial. -/
theorem not_isPreSimplicial_mappingCylinder_collapse :
    ∃ (K₁ : OrderedSimplicialComplex (Fin 2)) (K₂ : OrderedSimplicialComplex Unit)
      (f : Fin 2 → Unit), K₁.simplices 1 = {ElementaryPath.pair 0 1} ∧ K₂.simplices 1 = ∅ ∧
      IsTriangleCollapsingSimplicialMorphism K₁ K₂ f ∧
      PathComplex.MappingCylinderLiteralPath K₁.toPathComplex K₂.toPathComplex f
        ((ElementaryPath.pair 0 1).mapCylStep f 0) ∧
      ¬ ((ElementaryPath.pair 0 1).mapCylStep f 0).IsSimplicial ∧
      ¬ (PathComplex.mappingCylinder K₁.toPathComplex K₂.toPathComplex f).IsPreSimplicial := by
  have hp01 : ElementaryPath.pair 0 1 ∈ finTwoSimplexOSC.toPathComplex.paths 1 := by
    change _ ∈ finTwoSimplexOSC.simplices 1; rw [finTwoSimplexOSC_one]; rfl
  have hns : ¬ ((ElementaryPath.pair (0 : Fin 2) 1).mapCylStep (fun _ ↦ ()) 0).IsSimplicial :=
    fun h ↦ absurd (@h 1 2 rfl) (by decide)
  exact ⟨finTwoSimplexOSC, ⊤, fun _ ↦ (), finTwoSimplexOSC_one, unitTopOSC_one,
    isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mp
      isWeakPathMorphism_finTwo_to_unit,
    .step hp01 0, hns, fun hpre ↦ hns (hpre (PathComplex.MappingCylinderPath.step hp01 0))⟩

section UnbundledOSC
variable {V₁ : Type u} {V₂ : Type v} {K₁ : OrderedSimplicialComplex V₁}
  {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}

/-- For every triangle-collapsing `f : K₁ → K₂`, `(mappingCylinder K₁ K₂ f).regularize` is
pre-simplicial. -/
theorem isPreSimplicial_regularize_mappingCylinder
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    ((PathComplex.mappingCylinder K₁.toPathComplex K₂.toPathComplex f).regularize).IsPreSimplicial
  := by
  have hwk := isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr hf
  rintro l r ⟨hr, hreg⟩; cases hr with
  | left hp => exact (K₁.isSimplicial hp).mapCylLeft
  | right hq => exact (K₂.isSimplicial hq).mapCylRight
  | @mapRight _ p hp => exact (K₂.isSimplicial ((hwk l p hp).resolve_left
      (ElementaryPath.not_isIrregular_iff_isRegular.mpr
        (ElementaryPath.isRegular_mapCylRight_iff.mp hreg)))).mapCylRight
  | @step k p hp i =>
    let psuf : ElementaryPath V₁ (k - i.1) := ⟨fun t ↦ p ⟨i.1 + t.1, by omega⟩⟩
    have hsuf_mem : psuf ∈ K₁.simplices (k - i.1) :=
      K₁.mem_of_isFace hp (ElementaryPath.IsSubpath.isFace ⟨i.1, by omega, fun _ ↦ rfl⟩)
    have hsuf_reg : (psuf.map f).IsRegular := fun t ht heq ↦ hreg (i.1 + 1 + t) (by omega) (by
      simp only [ElementaryPath.mapCylStep_apply, show ¬ i.1 + 1 + t ≤ i.1 by omega,
        show ¬ i.1 + 1 + t + 1 ≤ i.1 by omega, ↓reduceDIte]
      dsimp [ElementaryPath.map_apply, psuf] at heq; exact congrArg Sum.inr (by
        convert heq using 2 <;> exact congrArg p (Fin.ext (by dsimp; omega))))
    have hsuf_sim := K₂.isSimplicial ((hwk _ psuf hsuf_mem).resolve_left
      (ElementaryPath.not_isIrregular_iff_isRegular.mpr hsuf_reg))
    intro a b hab; simp only [ElementaryPath.mapCylStep_apply] at hab
    by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1
    · simp only [ha, hb, ↓reduceDIte, Sum.inl.injEq] at hab
      exact Fin.ext (Fin.mk.inj (K₁.isSimplicial hp hab))
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Sum.inr.injEq] at hab
      have hidx := congrArg Fin.val (@hsuf_sim ⟨a.1 - 1 - i.1, by omega⟩ ⟨b.1 - 1 - i.1, by omega⟩
        (by dsimp [ElementaryPath.map_apply, psuf]
            convert hab using 2 <;> exact congrArg p (Fin.ext (by dsimp; omega))))
      dsimp at hidx; exact Fin.ext (by omega)

/-- For triangle-collapsing `f : K₁ → K₂`, `mappingCylinder K₁ K₂ f` is pre-simplicial iff `f` is
strong. -/
theorem isPreSimplicial_mappingCylinder_iff
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    (PathComplex.mappingCylinder K₁.toPathComplex K₂.toPathComplex f).IsPreSimplicial ↔
      IsStrongSimplicialMorphism K₁ K₂ f := by
  have hwk := isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr hf
  rw [isStrongSimplicialMorphism_iff_isStrongPathMorphism,
    ← isRegular_mappingCylinder_iff K₁.isRegular_toPathComplex K₂.isRegular_toPathComplex hwk]
  exact ⟨PathComplex.IsPreSimplicial.isRegular,
    fun hreg ↦ hreg.regularize_eq ▸ isPreSimplicial_regularize_mappingCylinder hf⟩

/-- Simplicial mapping cylinder `\overline{MapCyl(f)}` of a triangle-collapsing `f : K₁ → K₂`. -/
def oscMapCyl (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    OrderedSimplicialComplex (V₁ ⊕ V₂) :=
  ((PathComplex.mappingCylinder K₁.toPathComplex K₂.toPathComplex f).regularize).simplicialClosure
    (isPreSimplicial_regularize_mappingCylinder hf)

private lemma simplicialClosure_congr {V : Type u} {P Q : PathComplex V} (hP : P.IsPreSimplicial)
    (hQ : Q.IsPreSimplicial) (heq : P = Q) : P.simplicialClosure hP = Q.simplicialClosure hQ := by
  subst heq; rfl

/-- When `f` is strong, `oscMapCyl` agrees with the unregularised simplicial closure. -/
theorem oscMapCyl_eq_simplicialClosure_of_strong (hf : IsStrongSimplicialMorphism K₁ K₂ f) :
    oscMapCyl hf.isTriangleCollapsingSimplicialMorphism =
      (PathComplex.mappingCylinder K₁.toPathComplex K₂.toPathComplex f).simplicialClosure
        ((isPreSimplicial_mappingCylinder_iff hf.isTriangleCollapsingSimplicialMorphism).mpr hf) :=
  simplicialClosure_congr _ _
    (((isPreSimplicial_mappingCylinder_iff hf.isTriangleCollapsingSimplicialMorphism).mpr
      hf).isRegular.regularize_eq)

/-- Exact simplex characterization of `oscMapCyl hf` via `K₂` and `oscCyl K₁`. -/
theorem mem_oscMapCyl_iff (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) {l : ℕ}
    {r : ElementaryPath (V₁ ⊕ V₂) l} :
    r ∈ (oscMapCyl hf).simplices l ↔ r.IsSimplicial ∧
      ((∃ q ∈ K₂.simplices l, r = q.mapCylRight) ∨
        ∃ t ∈ (oscCyl K₁).simplices l, r = t.map (mapCylFromCylFun f)) := by
  let Preg := (PathComplex.mappingCylinder K₁.toPathComplex K₂.toPathComplex f).regularize
  have hle_osc : Preg ≤ (oscMapCyl hf).toPathComplex :=
    Preg.le_simplicialClosure (isPreSimplicial_regularize_mappingCylinder hf)
  refine ⟨fun hr ↦ ?_, ?_⟩
  · let S : OrderedSimplicialComplex (V₁ ⊕ V₂) :=
      { simplices := fun n ↦ {s | s.IsSimplicial ∧ ((∃ q ∈ K₂.simplices n, s = q.mapCylRight) ∨
          ∃ t ∈ (oscCyl K₁).simplices n, s = t.map (mapCylFromCylFun f))}
        isSimplicial := fun hs ↦ hs.1
        singleton_mem := fun
          | Sum.inl x => ⟨ElementaryPath.isSimplicial_singleton _,
              .inr ⟨_, (oscCyl K₁).singleton_mem (x, 0), rfl⟩⟩
          | Sum.inr y => ⟨ElementaryPath.isSimplicial_singleton _,
              .inl ⟨_, K₂.singleton_mem y, rfl⟩⟩
        deleteVertex_mem := fun i ⟨hsim, hcases⟩ ↦ ⟨hsim.deleteVertex i,
          hcases.elim (fun ⟨q, hq, heq⟩ ↦ .inl ⟨_, K₂.deleteVertex_mem i hq, heq ▸ rfl⟩)
            fun ⟨t, ht, heq⟩ ↦ .inr ⟨_, (oscCyl K₁).deleteVertex_mem i ht, heq ▸ rfl⟩⟩ }
    have hPreg_le : Preg ≤ S.toPathComplex := fun _ _ ⟨hs, hreg⟩ ↦
      ⟨isPreSimplicial_regularize_mappingCylinder hf ⟨hs, hreg⟩,
        match (show PathComplex.MappingCylinderPath _ _ f _ from hs) with
        | .left hp => .inr ⟨_, le_oscCyl K₁ _ _ (PathComplex.CylinderPath.left hp),
            (ElementaryPath.map_mapCylFromCylFun_cylLeft f _).symm⟩
        | .right hq => .inl ⟨_, hq, rfl⟩
        | .step hp j => .inr ⟨_, le_oscCyl K₁ _ _ (PathComplex.CylinderPath.step hp j),
            (ElementaryPath.map_mapCylFromCylFun_cylStep f _ j).symm⟩
        | .mapRight hp => .inr ⟨_, le_oscCyl K₁ _ _ (PathComplex.CylinderPath.right hp),
            (ElementaryPath.map_mapCylFromCylFun_cylRight f _).symm⟩⟩
    exact ((Preg.simplicialClosure_le_iff
      (isPreSimplicial_regularize_mappingCylinder hf)).mpr hPreg_le) l r hr
  · rintro ⟨hsim, ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · exact hle_osc l _ ⟨PathComplex.MappingCylinderPath.right hq, hsim.isRegular⟩
    · rcases mem_oscCyl_iff.mp ht with hcyl | ⟨p, hp, u, rfl⟩
      · cases hcyl with
        | left hp =>
          exact hle_osc _ _ ⟨ElementaryPath.map_mapCylFromCylFun_cylLeft f _ ▸
            PathComplex.MappingCylinderPath.left hp, hsim.isRegular⟩
        | right hp =>
          exact hle_osc _ _ ⟨ElementaryPath.map_mapCylFromCylFun_cylRight f _ ▸
            PathComplex.MappingCylinderPath.mapRight hp, hsim.isRegular⟩
        | step hp j =>
          exact hle_osc _ _ ⟨ElementaryPath.map_mapCylFromCylFun_cylStep f _ j ▸
            PathComplex.MappingCylinderPath.step hp j, hsim.isRegular⟩
      · rw [ElementaryPath.map_mapCylFromCylFun_cylJump] at hsim ⊢
        rw [ElementaryPath.mapCylJump_eq_deleteVertex_mapCylStep_succ]
        refine (oscMapCyl hf).deleteVertex_mem u.succ.castSucc (hle_osc (l + 1) _
          ⟨PathComplex.MappingCylinderPath.step hp u.succ, fun a ha heq ↦ ?_⟩)
        by_cases ha1 : a + 1 ≤ u.succ.1
        · simp only [ElementaryPath.mapCylStep_apply, show a ≤ u.succ.1 by omega, ha1,
            ↓reduceDIte, Sum.inl.injEq] at heq
          exact absurd (congrArg Fin.val (K₁.isSimplicial hp heq)) (by dsimp; omega)
        · by_cases ha0 : a ≤ u.succ.1
          · simp only [ElementaryPath.mapCylStep_apply, ha0, ha1, ↓reduceDIte, reduceCtorEq] at heq
          · cases a with | zero => omega | succ b =>
              simp only [ElementaryPath.mapCylStep_apply, ha0, ha1, ↓reduceDIte,
                Sum.inr.injEq] at heq
              refine hsim.isRegular b (by omega) ?_
              simp only [ElementaryPath.mapCylJump_apply, Fin.val_succ] at ha0 ⊢
              simp only [show ¬ b ≤ u.1 by omega, show ¬ b + 1 ≤ u.1 by omega, ↓reduceIte,
                Sum.inr.injEq]; exact heq

/-- Right inclusion `Sum.inr` is a strong simplicial morphism `K₂ → oscMapCyl hf`. -/
theorem isStrongSimplicialMorphism_oscMapCylInr
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    IsStrongSimplicialMorphism K₂ (oscMapCyl hf) Sum.inr :=
  fun _ q hq ↦ (mem_oscMapCyl_iff hf).mpr ⟨(K₂.isSimplicial hq).mapCylRight, .inl ⟨q, hq, rfl⟩⟩

/-- Comparison map `mapCylFromCylFun f` is triangle-collapsing `oscCyl K₁ → oscMapCyl hf`. -/
theorem isTriangleCollapsingSimplicialMorphism_oscMapCylFromCyl
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    IsTriangleCollapsingSimplicialMorphism (oscCyl K₁) (oscMapCyl hf) (mapCylFromCylFun f) := by
  rw [← isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl]
  intro l q hq; by_cases hreg : (q.map (mapCylFromCylFun f)).IsRegular
  · exact .inr (PathComplex.le_simplicialClosure _ (isPreSimplicial_regularize_mappingCylinder hf)
      l _ ⟨isStrongPathMorphism_mapCylFromCylFun K₁.toPathComplex K₂.toPathComplex f l q hq, hreg⟩)
  · exact .inl (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)

/-- Retraction `mapCylRetract f` is triangle-collapsing `oscMapCyl hf → K₂`. -/
theorem isTriangleCollapsingSimplicialMorphism_mapCylRetract_oscMapCyl
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    IsTriangleCollapsingSimplicialMorphism (oscMapCyl hf) K₂ (mapCylRetract f) := by
  rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism]
  have hwk_cyl := (isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
    hf).comp (isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
      (isTriangleCollapsingSimplicialMorphism_cylProj_oscCyl K₁))
  intro l r hr; rcases (mem_oscMapCyl_iff hf).mp hr with ⟨_, ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩⟩
  · exact .inr hq
  · have hcomp : mapCylRetract f ∘ mapCylFromCylFun f = f ∘ cylProj := funext fun ⟨_, b⟩ ↦
      match b with | 0 => rfl | 1 => rfl
    rw [ElementaryPath.map_comp, hcomp]; exact hwk_cyl l t ht

private lemma map_mapCylDeform_cylStep_mapCylJump {k : ℕ} (f : V₁ → V₂) (p : ElementaryPath V₁ k)
    (u : Fin k) (j : Fin (k + 1)) (hju : j.1 ≤ u.1) :
    ((p.mapCylJump f u).cylStep j).map (mapCylDeform f) = p.mapCylStep f j :=
  ElementaryPath.ext fun a ↦ by
    simp only [ElementaryPath.map_apply, ElementaryPath.cylStep_apply,
      ElementaryPath.mapCylJump_apply, mapCylDeform_def, ElementaryPath.mapCylStep_apply]
    by_cases ha : a.1 ≤ j.1
    · have hau : a.1 ≤ u.1 := Nat.le_trans ha hju; simp [ha, hau]
    · by_cases hau : a.1 - 1 ≤ u.1 <;> simp [ha, hau]

/-- `mapCylDeform f` is triangle-collapsing `oscCyl (oscMapCyl hf) → oscMapCyl hf`. -/
theorem isTriangleCollapsingSimplicialMorphism_mapCylDeform_oscMapCyl
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    IsTriangleCollapsingSimplicialMorphism (oscCyl (oscMapCyl hf)) (oscMapCyl hf)
      (mapCylDeform f) := by
  rw [← isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl]
  have hret := isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
    ((isStrongSimplicialMorphism_oscMapCylInr hf).isTriangleCollapsingSimplicialMorphism.comp
      (isTriangleCollapsingSimplicialMorphism_mapCylRetract_oscMapCyl hf))
  have hfrom := isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl.mpr
    (isTriangleCollapsingSimplicialMorphism_oscMapCylFromCyl hf)
  intro l q hq; cases hq with
  | left hr => exact .inr hr
  | right hr => exact hret l _ hr
  | @step k r hr j =>
    rcases (mem_oscMapCyl_iff hf).mp hr with ⟨_, ⟨_, _, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · exact .inl (isIrregular_map_mapCylDeform_cylStep_of_inr f ⟨_, rfl⟩)
    · rcases mem_oscCyl_iff.mp ht with hcyl | ⟨p, hp, u, rfl⟩
      · cases hcyl with
        | left hp =>
          rw [ElementaryPath.map_mapCylFromCylFun_cylLeft, map_mapCylDeform_cylStep_mapCylLeft,
            ← ElementaryPath.map_mapCylFromCylFun_cylStep]
          exact hfrom (k + 1) _ (PathComplex.CylinderPath.step hp j)
        | right _ => exact .inl (isIrregular_map_mapCylDeform_cylStep_of_inr f ⟨_, rfl⟩)
        | step _ m =>
          rw [ElementaryPath.map_mapCylFromCylFun_cylStep]
          exact .inl (isIrregular_map_mapCylDeform_cylStep_mapCylStep f _ m j)
      · rw [ElementaryPath.map_mapCylFromCylFun_cylJump]
        by_cases hju : j.1 ≤ u.1
        · rw [map_mapCylDeform_cylStep_mapCylJump f p u j hju,
            ← ElementaryPath.map_mapCylFromCylFun_cylStep]
          exact hfrom (k + 1) _ (PathComplex.CylinderPath.step hp j)
        · exact .inl (isIrregular_map_mapCylDeform_cylStep_of_inr f
            ⟨_, by simp [ElementaryPath.mapCylJump_apply, hju]; rfl⟩)
end UnbundledOSC

/-- Bundled mapping-cylinder object `\overline{MapCyl(f)}` in `TcOSC`. -/
def oscMapCylObj {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂) : TcOSC.{u} :=
  ⟨K₁.V ⊕ K₂.V, oscMapCyl f.isTriangleCollapsingSimplicialMorphism⟩
/-- Right inclusion morphism `K₂ ⟶ oscMapCylObj f` in `TcOSC`. -/
def oscMapCylInr {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂) : K₂ ⟶ oscMapCylObj f :=
  ⟨Sum.inr, (isStrongSimplicialMorphism_oscMapCylInr
    f.isTriangleCollapsingSimplicialMorphism).isTriangleCollapsingSimplicialMorphism⟩
/-- Cylinder-to-mapping-cylinder morphism `oscCyl K₁ ⟶ oscMapCylObj f` in `TcOSC`. -/
def oscMapCylFromCyl {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂) :
    oscCylFunctor.cyl.obj K₁ ⟶ oscMapCylObj f :=
  ⟨mapCylFromCylFun f.toFun,
    isTriangleCollapsingSimplicialMorphism_oscMapCylFromCyl
      f.isTriangleCollapsingSimplicialMorphism⟩
/-- Bundled retraction morphism `oscMapCylObj f ⟶ K₂` in `TcOSC`. -/
def oscMapCylRetract {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂) : oscMapCylObj f ⟶ K₂ :=
  ⟨mapCylRetract f.toFun,
    isTriangleCollapsingSimplicialMorphism_mapCylRetract_oscMapCyl
      f.isTriangleCollapsingSimplicialMorphism⟩

/-- Pushout universal property of `oscMapCylObj f` in `TcOSC`. -/
theorem isPushout_oscMapCyl {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂) :
    CategoryTheory.IsPushout f (oscCylFunctor.ι₁.app K₁)
      (oscMapCylInr f) (oscMapCylFromCyl f) := by
  refine CategoryTheory.IsPushout.mk' (TcOSC.Hom.ext (funext fun _ ↦ rfl))
    (fun L φ φ' h₁ h₂ ↦ TcOSC.Hom.ext (funext fun
      | .inl x => congrFun (congrArg TcOSC.Hom.toFun h₂) (x, 0)
      | .inr y => congrFun (congrArg TcOSC.Hom.toFun h₁) y)) fun L ψ₁ ψ₂ hcomm ↦ ?_
  let φFun : K₁.V ⊕ K₂.V → L.V := Sum.elim (fun x ↦ ψ₂.toFun (x, 0)) ψ₁.toFun
  have hcomp : φFun ∘ mapCylFromCylFun f.toFun = ψ₂.toFun := funext fun ⟨x, b⟩ ↦
    match b with | 0 => rfl | 1 => congrFun (congrArg TcOSC.Hom.toFun hcomm) x
  have hψ₁ := isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
    ψ₁.isTriangleCollapsingSimplicialMorphism
  have hψ₂ := isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr
    ψ₂.isTriangleCollapsingSimplicialMorphism
  have hφ : IsTriangleCollapsingSimplicialMorphism
      (oscMapCyl f.isTriangleCollapsingSimplicialMorphism) L.complex φFun := by
    rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism]
    intro l r hr
    rcases (mem_oscMapCyl_iff f.isTriangleCollapsingSimplicialMorphism).mp hr with
      ⟨_, ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · exact hψ₁ l q hq
    · rw [ElementaryPath.map_comp, hcomp]; exact hψ₂ l t ht
  exact ⟨⟨φFun, hφ⟩, TcOSC.Hom.ext (funext fun _ ↦ rfl), TcOSC.Hom.ext hcomp⟩

/-- Every `oscMapCylObj f` in `TcOSC` is `sysTcOSC`-homotopy equivalent to `K₂`. -/
theorem sysTcOSC_objHomotopyEquiv_oscMapCyl {K₁ K₂ : TcOSC.{u}} (f : K₁ ⟶ K₂) :
    sysTcOSC.ObjHomotopyEquiv (oscMapCylObj f) K₂ := by
  have hstep : sysTcOSC.OneStep (𝟙 (oscMapCylObj f)) (oscMapCylRetract f ≫ oscMapCylInr f) :=
    ⟨⟨mapCylDeform f.toFun,
        isTriangleCollapsingSimplicialMorphism_mapCylDeform_oscMapCyl
          f.isTriangleCollapsingSimplicialMorphism⟩,
      TcOSC.Hom.ext (funext fun _ ↦ rfl), TcOSC.Hom.ext (funext fun _ ↦ rfl)⟩
  have hid : oscMapCylInr f ≫ oscMapCylRetract f = 𝟙 K₂ := TcOSC.Hom.ext (funext fun _ ↦ rfl)
  exact ⟨oscMapCylRetract f, oscMapCylInr f, hstep.homotopic.symm, hid ▸ .refl _⟩

/-- Isomorphism `oscMapCylObj (𝟙 K) ≅ oscCylFunctor.cyl.obj K` in `TcOSC`. -/
def oscMapCylIdIsoOscCyl (K : TcOSC.{u}) :
    oscMapCylObj (𝟙 K) ≅ oscCylFunctor.cyl.obj K where
  hom := ⟨sumSelfEquivProdFinTwo K.V,
    (show IsStrongSimplicialMorphism
      (oscMapCyl (isTriangleCollapsingSimplicialMorphism_id K.complex))
      (oscCyl K.complex) (sumSelfEquivProdFinTwo K.V) from fun l r hr ↦ by
        rcases (mem_oscMapCyl_iff (isTriangleCollapsingSimplicialMorphism_id K.complex)).mp hr with
          ⟨_, ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩⟩
        · exact le_oscCyl K.complex l _ (PathComplex.CylinderPath.right hq)
        · have hid : (sumSelfEquivProdFinTwo K.V) ∘ mapCylFromCylFun id = id :=
            funext (sumSelfEquivProdFinTwo K.V).right_inv
          simpa [ElementaryPath.map_comp, hid] using ht).isTriangleCollapsingSimplicialMorphism⟩
  inv := oscMapCylFromCyl (𝟙 K)
  hom_inv_id := TcOSC.Hom.ext (funext (sumSelfEquivProdFinTwo K.V).left_inv)
  inv_hom_id := TcOSC.Hom.ext (funext (sumSelfEquivProdFinTwo K.V).right_inv)

/-- Every simplicial cylinder `\overline{Cyl(K)}` in `TcOSC` is `sysTcOSC`-homotopy equivalent to
`K`. -/
theorem sysTcOSC_objHomotopyEquiv_oscCyl (K : TcOSC.{u}) :
    sysTcOSC.ObjHomotopyEquiv (oscCylFunctor.cyl.obj K) K :=
  oscCylFunctor.isTransitive_toOneStepSystem.objHomotopyEquiv_trans
    (OneStepSystem.ObjHomotopyEquiv.of_iso (oscMapCylIdIsoOscCyl K).symm)
    (sysTcOSC_objHomotopyEquiv_oscMapCyl (𝟙 K))

end Papers.arxiv_2411_04572
