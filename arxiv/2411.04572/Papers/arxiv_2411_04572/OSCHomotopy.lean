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

public import Papers.arxiv_2411_04572.OneStepHomotopy
public import Papers.arxiv_2411_04572.PathCategories

/-!
# Combinatorial Cylinders and Homotopies for Path and Ordered Simplicial Complexes

Formalization of the combinatorial cylinder of a path complex, its induced cylinder functors and
systems of one-step homotopies on `WkPathC` and `WkRPC`, pre-simplicial path complexes and their
simplicial closures, the simplicial cylinder `oscCyl` on ordered simplicial complexes, and the
intrinsic characterization of `TcOSC` one-step homotopies under standard Lean axioms.

## Main declarations

- `ElementaryPath.cylLeft`, `cylRight`, `cylStep`, `cylJump`: cylinder paths on `V × Fin 2`.
- `PathComplex.cylinder`, `wkPathCCylFunctor`, `wkRPCCylFunctor`, `sysWkPathC`, `sysWkRPC`,
  `sysWkRPC_eq_pullback`: path-complex cylinders, regularity, and cylinder functors.
- `PathComplex.IsPreSimplicial`, `PathComplex.simplicialClosure`, `oscCyl`,
  `oscCyl_simplices_sdiff`: simplicial closure and simplex decomposition of `oscCyl K`.
- `exists_isOneStepHomotopy_tcOSCToWkRPC_iff`, `oscCylFunctor`, `sysTcOSC`,
  `sysTcOSC_eq_pullback`, `isTriangleCollapsingSimplicialMorphism_oscCyl_iff`: intrinsic `TcOSC`
  homotopies and `1`-skeleton criterion.

## Source correspondence

- `arXiv:2411.04572v1`, Section 4.1 (`sec:homotopy_theory_pathc`, lines 801–821) and Section 4.2
  (`sec:homotopy_theory_osc`, lines 954–1196).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory

universe u v

private lemma fin_succAbove_val {n : ℕ} (m : Fin (n + 1)) (j : Fin n) :
    (m.succAbove j).1 = if j.1 < m.1 then j.1 else j.1 + 1 := by
  by_cases h : j.1 < m.1
  · rw [Fin.succAbove_of_castSucc_lt m j h, Fin.val_castSucc]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc m j (Nat.le_of_not_lt h), Fin.val_succ]; simp [h]

/-! ### Cylinder vertex maps and elementary paths -/

/-- Zero-endpoint vertex inclusion `v ↦ (v, 0)` into `V × Fin 2`. -/
@[expose] def cylIn₀ {V : Type u} (v : V) : V × Fin 2 := (v, 0)
@[simp, grind =] lemma cylIn₀_apply {V : Type u} (v : V) : cylIn₀ v = (v, 0) := rfl
/-- One-endpoint vertex inclusion `v ↦ (v, 1)` into `V × Fin 2`. -/
@[expose] def cylIn₁ {V : Type u} (v : V) : V × Fin 2 := (v, 1)
@[simp, grind =] lemma cylIn₁_apply {V : Type u} (v : V) : cylIn₁ v = (v, 1) := rfl
/-- Cylinder vertex projection `(v, i) ↦ v` onto the base vertex type `V`. -/
@[expose] def cylProj {V : Type u} (x : V × Fin 2) : V := x.1
@[simp, grind =] lemma cylProj_apply {V : Type u} (x : V × Fin 2) : cylProj x = x.1 := rfl

namespace ElementaryPath
variable {V : Type u} {W : Type v} {k : ℕ}

/-- Left cylinder `k`-path `(v₀, 0) … (vₖ, 0)` on `V × Fin 2`. -/
@[expose] def cylLeft (p : ElementaryPath V k) : ElementaryPath (V × Fin 2) k := p.map (·, 0)
@[simp, grind =] lemma cylLeft_apply (p : ElementaryPath V k) (j : Fin (k + 1)) :
    p.cylLeft j = (p j, 0) := rfl
/-- Right cylinder `k`-path `(v₀, 1) … (vₖ, 1)` on `V × Fin 2`. -/
@[expose] def cylRight (p : ElementaryPath V k) : ElementaryPath (V × Fin 2) k := p.map (·, 1)
@[simp, grind =] lemma cylRight_apply (p : ElementaryPath V k) (j : Fin (k + 1)) :
    p.cylRight j = (p j, 1) := rfl
/-- Cylinder step `(k + 1)`-path `(v₀, 0) … (vᵢ, 0)(vᵢ, 1) … (vₖ, 1)` on `V × Fin 2`. -/
@[expose] def cylStep (p : ElementaryPath V k) (i : Fin (k + 1)) :
    ElementaryPath (V × Fin 2) (k + 1) :=
  ⟨fun j ↦ (p ⟨if j.1 ≤ i.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩,
    if j.1 ≤ i.1 then 0 else 1)⟩
@[simp, grind =] lemma cylStep_apply (p : ElementaryPath V k) (i : Fin (k + 1))
    (j : Fin (k + 2)) : p.cylStep i j =
      (p ⟨if j.1 ≤ i.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩,
        if j.1 ≤ i.1 then 0 else 1) := rfl

private lemma cylStep_eq_mk (p : ElementaryPath V k) (i : Fin (k + 1)) (j : Fin (k + 2))
    (m : Fin (k + 1)) (b : Fin 2) (hm : (if j.1 ≤ i.1 then j.1 else j.1 - 1) = m.1)
    (hb : (if j.1 ≤ i.1 then 0 else 1) = b) : p.cylStep i j = (p m, b) :=
  Prod.ext (congrArg p (Fin.ext hm)) hb
private lemma cylStep_val_le (p : ElementaryPath V k) (i : Fin (k + 1)) (a : ℕ)
    (ha : a ≤ i.1) (hlt : a < k + 2 := by omega) :
    p.cylStep i ⟨a, hlt⟩ = (p ⟨a, by omega⟩, 0) :=
  cylStep_eq_mk p i ⟨a, hlt⟩ ⟨a, by omega⟩ 0 (by simp [ha]) (by simp [ha])
private lemma cylStep_val_gt (p : ElementaryPath V k) (i : Fin (k + 1)) (a : ℕ)
    (ha : i.1 < a) (hlt : a < k + 2) :
    p.cylStep i ⟨a, hlt⟩ = (p ⟨a - 1, by omega⟩, 1) :=
  cylStep_eq_mk p i ⟨a, hlt⟩ ⟨a - 1, by omega⟩ 1 (by simp [Nat.not_le.mpr ha])
    (by simp [Nat.not_le.mpr ha])
lemma cylStep_castSucc_self (p : ElementaryPath V k) (i : Fin (k + 1)) :
    p.cylStep i i.castSucc = (p i, 0) := by simp
lemma cylStep_succ_self (p : ElementaryPath V k) (i : Fin (k + 1)) :
    p.cylStep i i.succ = (p i, 1) := by simp

/-- Cylinder jump `k`-path `(v₀, 0) … (vᵢ, 0)(vᵢ₊₁, 1) … (vₖ, 1)` on `V × Fin 2`. -/
@[expose] def cylJump (p : ElementaryPath V k) (i : Fin k) : ElementaryPath (V × Fin 2) k :=
  ⟨fun j ↦ (p j, if j.1 ≤ i.1 then 0 else 1)⟩
@[simp, grind =] lemma cylJump_apply (p : ElementaryPath V k) (i : Fin k) (j : Fin (k + 1)) :
    p.cylJump i j = (p j, if j.1 ≤ i.1 then 0 else 1) := rfl
theorem cylJump_eq_deleteVertex_cylStep_castSucc (p : ElementaryPath V k) (i : Fin k) :
    p.cylJump i = (p.cylStep i.castSucc).deleteVertex i.castSucc.succ :=
  ElementaryPath.ext fun j ↦ (cylStep_eq_mk p i.castSucc (i.castSucc.succ.succAbove j) j _
    (by simp only [fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
    (by simp only [fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | rfl | omega)).symm
theorem cylJump_eq_deleteVertex_cylStep_succ (p : ElementaryPath V k) (i : Fin k) :
    p.cylJump i = (p.cylStep i.succ).deleteVertex i.succ.castSucc :=
  ElementaryPath.ext fun j ↦ (cylStep_eq_mk p i.succ (i.succ.castSucc.succAbove j) j _
    (by simp only [fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
    (by simp only [fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | rfl | omega)).symm

@[simp] lemma map_fst_cylLeft (p : ElementaryPath V k) : p.cylLeft.map Prod.fst = p :=
  ElementaryPath.ext fun _ ↦ rfl
@[simp] lemma map_fst_cylRight (p : ElementaryPath V k) : p.cylRight.map Prod.fst = p :=
  ElementaryPath.ext fun _ ↦ rfl
@[simp] lemma map_fst_cylJump (p : ElementaryPath V k) (i : Fin k) :
    (p.cylJump i).map Prod.fst = p := ElementaryPath.ext fun _ ↦ rfl
@[simp] lemma map_cylProj_cylLeft (p : ElementaryPath V k) : p.cylLeft.map cylProj = p :=
  ElementaryPath.ext fun _ ↦ rfl
@[simp] lemma map_cylProj_cylRight (p : ElementaryPath V k) : p.cylRight.map cylProj = p :=
  ElementaryPath.ext fun _ ↦ rfl
lemma isIrregular_map_cylProj_cylStep (p : ElementaryPath V k) (i : Fin (k + 1)) :
    ((p.cylStep i).map cylProj).IsIrregular := ⟨i.1, i.isLt, by
  change cylProj (p.cylStep i i.castSucc) = cylProj (p.cylStep i i.succ); simp⟩

@[simp] lemma dropFirst_cylStep_zero (p : ElementaryPath V k) :
    (p.cylStep 0).dropFirst = p.cylRight :=
  ElementaryPath.ext fun j ↦ cylStep_val_gt p 0 (j.1 + 1) (by simp) (by omega)
@[simp] lemma dropFirst_cylStep_succ (p : ElementaryPath V (k + 1)) (i : Fin (k + 1)) :
    (p.cylStep i.succ).dropFirst = p.dropFirst.cylStep i :=
  ElementaryPath.ext fun j ↦ cylStep_eq_mk p i.succ j.succ
    (⟨if j.1 ≤ i.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩ : Fin (k + 1)).succ _
    (by simp only [Fin.val_succ]; split_ifs <;> omega)
    (by simp only [Fin.val_succ]; split_ifs <;> first | rfl | omega)
@[simp] lemma dropLast_cylStep_last (p : ElementaryPath V k) :
    (p.cylStep (Fin.last k)).dropLast = p.cylLeft := ElementaryPath.ext fun j ↦ by
  rw [dropLast_apply, cylLeft_apply]
  exact cylStep_val_le p (Fin.last k) j.1 (by simp [Fin.last]; omega) (by omega)
@[simp] lemma dropLast_cylStep_castSucc (p : ElementaryPath V (k + 1)) (i : Fin (k + 1)) :
    (p.cylStep i.castSucc).dropLast = p.dropLast.cylStep i :=
  ElementaryPath.ext fun j ↦ by simp [dropLast_apply]

@[simp] lemma isRegular_cylLeft_iff {p : ElementaryPath V k} :
    p.cylLeft.IsRegular ↔ p.IsRegular :=
  ⟨fun h ↦ (map_fst_cylLeft p ▸ h).of_map,
    fun h ↦ h.map_of_injective fun _ _ heq ↦ congrArg Prod.fst heq⟩
@[simp] lemma isRegular_cylRight_iff {p : ElementaryPath V k} :
    p.cylRight.IsRegular ↔ p.IsRegular :=
  ⟨fun h ↦ (map_fst_cylRight p ▸ h).of_map,
    fun h ↦ h.map_of_injective fun _ _ heq ↦ congrArg Prod.fst heq⟩
@[simp] lemma isRegular_cylStep_iff {p : ElementaryPath V k} {i : Fin (k + 1)} :
    (p.cylStep i).IsRegular ↔ p.IsRegular := by
  simp only [isRegular_iff]; refine ⟨fun h a ha heq ↦ ?_, fun h a ha heq ↦ ?_⟩
  · by_cases hai : a + 1 ≤ i.1
    · exact h a (by omega) (by
        rw [cylStep_val_le p i a (by omega), cylStep_val_le p i (a + 1) hai, heq])
    · refine h (a + 1) (by omega) ?_
      rw [cylStep_val_gt p i (a + 1) (by omega) _, cylStep_val_gt p i (a + 2) (by omega) _]
      exact Prod.ext (by convert heq using 2 <;> exact Fin.ext (by dsimp only; omega)) rfl
  · by_cases ha1 : a + 1 ≤ i.1
    · rw [cylStep_val_le p i a (by omega), cylStep_val_le p i (a + 1) ha1] at heq
      exact h a (by omega) (congrArg Prod.fst heq)
    · by_cases ha0 : a ≤ i.1
      · rw [cylStep_val_le p i a ha0, cylStep_val_gt p i (a + 1) (by omega) _] at heq
        exact absurd (congrArg Prod.snd heq) Fin.zero_ne_one
      · rw [cylStep_val_gt p i a (by omega) _, cylStep_val_gt p i (a + 1) (by omega) _] at heq
        exact h (a - 1) (by omega) (by
          convert congrArg Prod.fst heq using 2; exact Fin.ext (by dsimp only; omega))
@[simp] lemma isIrregular_cylStep_iff {p : ElementaryPath V k} {i : Fin (k + 1)} :
    (p.cylStep i).IsIrregular ↔ p.IsIrregular := by
  rw [← not_isRegular_iff_isIrregular, isRegular_cylStep_iff, not_isRegular_iff_isIrregular]

lemma IsSimplicial.cylLeft {p : ElementaryPath V k} (hp : p.IsSimplicial) :
    p.cylLeft.IsSimplicial := fun _ _ hab ↦ hp (congrArg Prod.fst hab)
lemma IsSimplicial.cylRight {p : ElementaryPath V k} (hp : p.IsSimplicial) :
    p.cylRight.IsSimplicial := fun _ _ hab ↦ hp (congrArg Prod.fst hab)
lemma IsSimplicial.cylJump {p : ElementaryPath V k} (hp : p.IsSimplicial) (i : Fin k) :
    (p.cylJump i).IsSimplicial := fun _ _ hab ↦ hp (congrArg Prod.fst hab)
lemma IsSimplicial.cylStep {p : ElementaryPath V k} (hp : p.IsSimplicial) (i : Fin (k + 1)) :
    (p.cylStep i).IsSimplicial := fun a b hab ↦ by
  have h1 := congrArg Fin.val (hp (congrArg Prod.fst hab)); have h2 := congrArg Prod.snd hab
  dsimp only [cylStep_apply] at h1 h2; apply Fin.ext; split_ifs at h1 h2 <;> omega
@[simp] lemma cylStep_pair_zero (x y : V) :
    (pair x y).cylStep 0 = triple (x, 0) (x, 1) (y, 1) :=
  ElementaryPath.ext fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ | 1, _ | 2, _ => rfl
@[simp] lemma cylStep_pair_one (x y : V) :
    (pair x y).cylStep 1 = triple (x, 0) (y, 0) (y, 1) :=
  ElementaryPath.ext fun ⟨j, hj⟩ ↦ match j, hj with | 0, _ | 1, _ | 2, _ => rfl
end ElementaryPath

/-! ### Combinatorial cylinder of a path complex -/

/-- Inductive membership predicate characterizing the elementary paths of `Cyl(P)`. -/
inductive PathComplex.CylinderPath {V : Type u} (P : PathComplex V) :
    ∀ {k : ℕ}, ElementaryPath (V × Fin 2) k → Prop
  /-- Left copy `(v₀, 0) … (vₖ, 0)` of a `k`-path in `P`. -/
  | left {k : ℕ} {p : ElementaryPath V k} (hp : p ∈ P.paths k) : CylinderPath P p.cylLeft
  /-- Right copy `(v₀, 1) … (vₖ, 1)` of a `k`-path in `P`. -/
  | right {k : ℕ} {p : ElementaryPath V k} (hp : p ∈ P.paths k) : CylinderPath P p.cylRight
  /-- Step `(k + 1)`-path `(v₀, 0) … (vᵢ, 0)(vᵢ, 1) … (vₖ, 1)` of a `k`-path in `P`. -/
  | step {k : ℕ} {p : ElementaryPath V k} (hp : p ∈ P.paths k) (i : Fin (k + 1)) :
      CylinderPath P (p.cylStep i)

/-- The combinatorial cylinder `Cyl(P)` over a path complex `P` on `V × Fin 2`. -/
@[expose] def PathComplex.cylinder {V : Type u} (P : PathComplex V) : PathComplex (V × Fin 2) where
  paths _ := {q | PathComplex.CylinderPath P q}
  singleton_mem := fun ⟨v, b⟩ ↦ match b with
    | 0 => CylinderPath.left (P.singleton_mem v) | 1 => CylinderPath.right (P.singleton_mem v)
  dropFirst_mem := fun {k _} hq ↦ match hq with
    | .left hp => CylinderPath.left (P.dropFirst_mem hp)
    | .right hp => CylinderPath.right (P.dropFirst_mem hp)
    | @CylinderPath.step _ _ _ p hp i => match k, p, hp, i with
      | 0, p, hp, i => Fin.eq_zero i ▸ ElementaryPath.dropFirst_cylStep_zero p ▸
          CylinderPath.right hp
      | _ + 1, p, hp, i => Fin.cases
          (ElementaryPath.dropFirst_cylStep_zero p ▸ CylinderPath.right hp)
          (fun j ↦ ElementaryPath.dropFirst_cylStep_succ p j ▸
            CylinderPath.step (P.dropFirst_mem hp) j) i
  dropLast_mem := fun {k _} hq ↦ match hq with
    | .left hp => CylinderPath.left (P.dropLast_mem hp)
    | .right hp => CylinderPath.right (P.dropLast_mem hp)
    | @CylinderPath.step _ _ _ p hp i => match k, p, hp, i with
      | 0, p, hp, i => (show i = Fin.last 0 from Fin.eq_zero i) ▸
          ElementaryPath.dropLast_cylStep_last p ▸ CylinderPath.left hp
      | _ + 1, p, hp, i => Fin.lastCases
          (ElementaryPath.dropLast_cylStep_last p ▸ CylinderPath.left hp)
          (fun j ↦ ElementaryPath.dropLast_cylStep_castSucc p j ▸
            CylinderPath.step (P.dropLast_mem hp) j) i

namespace PathComplex
variable {V : Type u} {P P₁ P₂ : PathComplex V} {k : ℕ}
lemma cylLeft_mem_cylinder {p : ElementaryPath V k} (hp : p ∈ P.paths k) :
    p.cylLeft ∈ P.cylinder.paths k := CylinderPath.left hp
lemma cylRight_mem_cylinder {p : ElementaryPath V k} (hp : p ∈ P.paths k) :
    p.cylRight ∈ P.cylinder.paths k := CylinderPath.right hp
lemma cylStep_mem_cylinder {p : ElementaryPath V k} (hp : p ∈ P.paths k) (i : Fin (k + 1)) :
    p.cylStep i ∈ P.cylinder.paths (k + 1) := CylinderPath.step hp i
lemma cylinder_mono (h : P₁ ≤ P₂) : P₁.cylinder ≤ P₂.cylinder := fun _ _ hq ↦ match hq with
  | CylinderPath.left hp => CylinderPath.left (h _ _ hp)
  | CylinderPath.right hp => CylinderPath.right (h _ _ hp)
  | CylinderPath.step hp i => CylinderPath.step (h _ _ hp) i
theorem IsRegular.cylinder (hP : P.IsRegular) : P.cylinder.IsRegular := fun _ _ hq ↦ match hq with
  | CylinderPath.left hp => ElementaryPath.isRegular_cylLeft_iff.mpr (hP hp)
  | CylinderPath.right hp => ElementaryPath.isRegular_cylRight_iff.mpr (hP hp)
  | CylinderPath.step hp _ => ElementaryPath.isRegular_cylStep_iff.mpr (hP hp)
theorem regularize_cylinder_le (P : PathComplex V) :
    P.regularize.cylinder ≤ P.cylinder.regularize :=
  (le_regularize_iff P.isRegular_regularize.cylinder).mpr (cylinder_mono P.regularize_le)
theorem regularize_cylinder_eq (P : PathComplex V) :
    P.regularize.cylinder = P.cylinder.regularize :=
  le_antisymm P.regularize_cylinder_le fun _ _ ⟨hq, hreg⟩ ↦ match hq with
    | CylinderPath.left hp => CylinderPath.left (mem_regularize_paths.mpr
        ⟨hp, ElementaryPath.isRegular_cylLeft_iff.mp hreg⟩)
    | CylinderPath.right hp => CylinderPath.right (mem_regularize_paths.mpr
        ⟨hp, ElementaryPath.isRegular_cylRight_iff.mp hreg⟩)
    | CylinderPath.step hp i => CylinderPath.step (mem_regularize_paths.mpr
        ⟨hp, ElementaryPath.isRegular_cylStep_iff.mp hreg⟩) i
end PathComplex

theorem IsWeakPathMorphism.cylinder {V₁ : Type u} {V₂ : Type v} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) :
    IsWeakPathMorphism P₁.cylinder P₂.cylinder (Prod.map f id) := fun _ _ hq ↦ match hq with
  | PathComplex.CylinderPath.left hp =>
      (hf _ _ hp).imp (·.map (·, 0)) PathComplex.cylLeft_mem_cylinder
  | PathComplex.CylinderPath.right hp =>
      (hf _ _ hp).imp (·.map (·, 1)) PathComplex.cylRight_mem_cylinder
  | PathComplex.CylinderPath.step hp i =>
      (hf _ _ hp).imp ElementaryPath.isIrregular_cylStep_iff.mpr
        (PathComplex.cylStep_mem_cylinder · i)
theorem IsStrongPathMorphism.cylinder {V₁ : Type u} {V₂ : Type v} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f : V₁ → V₂} (hf : IsStrongPathMorphism P₁ P₂ f) :
    IsStrongPathMorphism P₁.cylinder P₂.cylinder (Prod.map f id) := fun _ _ hq ↦ match hq with
  | PathComplex.CylinderPath.left hp => PathComplex.CylinderPath.left (hf _ _ hp)
  | PathComplex.CylinderPath.right hp => PathComplex.CylinderPath.right (hf _ _ hp)
  | PathComplex.CylinderPath.step hp i => PathComplex.CylinderPath.step (hf _ _ hp) i
theorem isStrongPathMorphism_cylIn₀ {V : Type u} (P : PathComplex V) :
    IsStrongPathMorphism P P.cylinder cylIn₀ :=
  fun _ _ (hp : _ ∈ P.paths _) ↦ PathComplex.CylinderPath.left hp
theorem isStrongPathMorphism_cylIn₁ {V : Type u} (P : PathComplex V) :
    IsStrongPathMorphism P P.cylinder cylIn₁ :=
  fun _ _ (hp : _ ∈ P.paths _) ↦ PathComplex.CylinderPath.right hp
theorem isWeakPathMorphism_cylProj {V : Type u} (P : PathComplex V) :
    IsWeakPathMorphism P.cylinder P cylProj := by
  let _ := P.paths
  intro _ _ hq
  match hq with
  | PathComplex.CylinderPath.left hp => exact ElementaryPath.map_cylProj_cylLeft _ ▸ .inr hp
  | PathComplex.CylinderPath.right hp => exact ElementaryPath.map_cylProj_cylRight _ ▸ .inr hp
  | PathComplex.CylinderPath.step _ i =>
    exact .inl (ElementaryPath.isIrregular_map_cylProj_cylStep _ i)

/-- Combinatorial cylinder functor on `WkPathC`. -/
@[expose] def wkPathCCylFunctor : CylinderFunctor WkPathC.{u} where
  cyl := { obj := fun X ↦ ⟨X.V × Fin 2, X.complex.cylinder⟩
           map := fun f ↦ ⟨Prod.map f.toFun id, f.isWeakPathMorphism.cylinder⟩
           map_id := fun _ ↦ WkPathC.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl)
           map_comp := fun _ _ ↦ WkPathC.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl) }
  ι₀ := { app := fun X ↦ ⟨cylIn₀, (isStrongPathMorphism_cylIn₀ X.complex).isWeakPathMorphism⟩ }
  ι₁ := { app := fun X ↦ ⟨cylIn₁, (isStrongPathMorphism_cylIn₁ X.complex).isWeakPathMorphism⟩ }
  ρ := { app := fun X ↦ ⟨cylProj, isWeakPathMorphism_cylProj X.complex⟩ }
  ι₀_ρ := NatTrans.ext (funext fun _ ↦ WkPathC.Hom.ext (funext fun _ ↦ rfl))
  ι₁_ρ := NatTrans.ext (funext fun _ ↦ WkPathC.Hom.ext (funext fun _ ↦ rfl))

/-- Combinatorial cylinder functor on `WkRPC`. -/
@[expose] def wkRPCCylFunctor : CylinderFunctor WkRPC.{u} where
  cyl := { obj := fun X ↦ ⟨X.V × Fin 2, X.complex.cylinder, X.isRegular.cylinder⟩
           map := fun f ↦ ⟨Prod.map f.toFun id, f.isWeakPathMorphism.cylinder⟩
           map_id := fun _ ↦ WkRPC.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl)
           map_comp := fun _ _ ↦ WkRPC.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl) }
  ι₀ := { app := fun X ↦ ⟨cylIn₀, (isStrongPathMorphism_cylIn₀ X.complex).isWeakPathMorphism⟩ }
  ι₁ := { app := fun X ↦ ⟨cylIn₁, (isStrongPathMorphism_cylIn₁ X.complex).isWeakPathMorphism⟩ }
  ρ := { app := fun X ↦ ⟨cylProj, isWeakPathMorphism_cylProj X.complex⟩ }
  ι₀_ρ := NatTrans.ext (funext fun _ ↦ WkRPC.Hom.ext (funext fun _ ↦ rfl))
  ι₁_ρ := NatTrans.ext (funext fun _ ↦ WkRPC.Hom.ext (funext fun _ ↦ rfl))

/-- System of one-step homotopies on `WkPathC` induced by `wkPathCCylFunctor`. -/
@[expose] def sysWkPathC : OneStepSystem WkPathC.{u} := wkPathCCylFunctor.toOneStepSystem
/-- System of one-step homotopies on `WkRPC` induced by `wkRPCCylFunctor`. -/
@[expose] def sysWkRPC : OneStepSystem WkRPC.{u} := wkRPCCylFunctor.toOneStepSystem
theorem sysWkRPC_eq_pullback : sysWkPathC.{u}.pullback wkRPCToWkPathC = sysWkRPC.{u} := by
  apply OneStepSystem.ext_oneStep; intro X Y f g
  rw [sysWkPathC, sysWkRPC, OneStepSystem.pullback_oneStep_iff_of_refl
      (fun ⦃_ _⦄ ↦ wkPathCCylFunctor.oneStep_refl),
    CylinderFunctor.toOneStepSystem_oneStep_iff, CylinderFunctor.toOneStepSystem_oneStep_iff]
  exact ⟨fun ⟨F, h0, h1⟩ ↦ ⟨⟨F.toFun, F.isWeakPathMorphism⟩,
      WkRPC.Hom.ext (congrArg WkPathC.Hom.toFun h0),
      WkRPC.Hom.ext (congrArg WkPathC.Hom.toFun h1)⟩,
    fun ⟨F, h0, h1⟩ ↦ ⟨⟨F.toFun, F.isWeakPathMorphism⟩,
      WkPathC.Hom.ext (congrArg WkRPC.Hom.toFun h0),
      WkPathC.Hom.ext (congrArg WkRPC.Hom.toFun h1)⟩⟩

/-! ### Pre-simplicial complexes, simplicial closure, and OSC homotopies -/

/-- A path complex is pre-simplicial if every constituent path is simplicial. -/
@[expose] def PathComplex.IsPreSimplicial {V : Type u} (P : PathComplex V) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃p : ElementaryPath V k⦄, p ∈ P.paths k → p.IsSimplicial
theorem PathComplex.IsPreSimplicial.isRegular {V : Type u} {P : PathComplex V}
    (hP : P.IsPreSimplicial) : P.IsRegular := fun _ _ hp ↦ (hP hp).isRegular
/-- Simplicial closure `overline{P}` of a pre-simplicial path complex `P`. -/
@[expose] def PathComplex.simplicialClosure {V : Type u} (P : PathComplex V)
    (_hP : P.IsPreSimplicial) : OrderedSimplicialComplex V :=
  sInf {K : OrderedSimplicialComplex V | P ≤ K.toPathComplex}
theorem PathComplex.le_simplicialClosure {V : Type u} (P : PathComplex V)
    (hP : P.IsPreSimplicial) : P ≤ (P.simplicialClosure hP).toPathComplex :=
  fun _ _ hp ↦ OrderedSimplicialComplex.mem_sInf_simplices.mpr ⟨hP hp, fun _ hK ↦ hK _ _ hp⟩
@[simp] theorem PathComplex.simplicialClosure_le_iff {V : Type u} {P : PathComplex V}
    (hP : P.IsPreSimplicial) {K : OrderedSimplicialComplex V} :
    P.simplicialClosure hP ≤ K ↔ P ≤ K.toPathComplex :=
  ⟨fun h ↦ (P.le_simplicialClosure hP).trans h, fun h ↦ OrderedSimplicialComplex.sInf_le h⟩

theorem PathComplex.mem_simplicialClosure_iff {V : Type u} {P : PathComplex V}
    (hP : P.IsPreSimplicial) {l : ℕ} {q : ElementaryPath V l} :
    q ∈ (P.simplicialClosure hP).simplices l ↔
      ∃ (k : ℕ) (p : ElementaryPath V k), p ∈ P.paths k ∧ q.IsFace p := by
  refine ⟨fun hq ↦ ?_, fun ⟨k, p, hp, hface⟩ ↦
    (P.simplicialClosure hP).mem_of_isFace (P.le_simplicialClosure hP k p hp) hface⟩
  let L : OrderedSimplicialComplex V :=
    { simplices := fun m ↦ {r | ∃ (k : ℕ) (p : ElementaryPath V k), p ∈ P.paths k ∧ r.IsFace p}
      isSimplicial := fun ⟨_, _, hp, ⟨α, hα⟩⟩ ↦ hα ▸ (hP hp).compOrderEmbedding α
      singleton_mem := fun v ↦ ⟨0, _, P.singleton_mem v, ElementaryPath.isFace_refl _⟩
      deleteVertex_mem := fun i ⟨k, p, hp, hface⟩ ↦
        ⟨k, p, hp, (ElementaryPath.deleteVertex_isFace _ i).trans hface⟩ }
  exact (P.simplicialClosure_le_iff hP (K := L)).mpr
    (fun k p hp ↦ ⟨k, p, hp, ElementaryPath.isFace_refl p⟩) l q hq

theorem OrderedSimplicialComplex.isPreSimplicial_cylinder {V : Type u}
    (K : OrderedSimplicialComplex V) : K.toPathComplex.cylinder.IsPreSimplicial :=
  fun _ _ hq ↦ match hq with
    | PathComplex.CylinderPath.left hp => (K.isSimplicial hp).cylLeft
    | PathComplex.CylinderPath.right hp => (K.isSimplicial hp).cylRight
    | PathComplex.CylinderPath.step hp i => (K.isSimplicial hp).cylStep i

/-- Simplicial cylinder `overline{Cyl(K)}` of an ordered simplicial complex `K`. -/
@[expose] def oscCyl {V : Type u} (K : OrderedSimplicialComplex V) :
    OrderedSimplicialComplex (V × Fin 2) :=
  K.toPathComplex.cylinder.simplicialClosure K.isPreSimplicial_cylinder
lemma le_oscCyl {V : Type u} (K : OrderedSimplicialComplex V) :
    K.toPathComplex.cylinder ≤ (oscCyl K).toPathComplex :=
  K.toPathComplex.cylinder.le_simplicialClosure K.isPreSimplicial_cylinder
@[simp] lemma oscCyl_le_iff {V : Type u} {K : OrderedSimplicialComplex V}
    {L : OrderedSimplicialComplex (V × Fin 2)} :
    oscCyl K ≤ L ↔ K.toPathComplex.cylinder ≤ L.toPathComplex :=
  K.toPathComplex.cylinder.simplicialClosure_le_iff K.isPreSimplicial_cylinder
lemma cylJump_mem_oscCyl {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {p : ElementaryPath V k} (hp : p ∈ K.simplices k) (i : Fin k) :
    p.cylJump i ∈ (oscCyl K).simplices k :=
  ElementaryPath.cylJump_eq_deleteVertex_cylStep_castSucc p i ▸
    (oscCyl K).deleteVertex_mem i.castSucc.succ
      (le_oscCyl K (k + 1) _ (PathComplex.CylinderPath.step hp i.castSucc))

lemma cylJump_notMem_cylinder {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {p : ElementaryPath V k} (hp : p ∈ K.simplices k) (i : Fin k) :
    p.cylJump i ∉ K.toPathComplex.cylinder.paths k := by
  intro hmem; generalize hq : p.cylJump i = q at hmem; cases hmem with
  | left _ =>
    have hlast := congrArg (fun r ↦ (r (Fin.last k)).2) hq
    have hlt : ¬ (Fin.last k).1 ≤ i.1 := by have := i.isLt; simp [Fin.last]
    simp only [ElementaryPath.cylJump_apply, ElementaryPath.cylLeft_apply, hlt,
      ↓reduceIte] at hlast
    exact Fin.zero_ne_one hlast.symm
  | right _ =>
    have hzero := congrArg (fun r ↦ (r 0).2) hq
    simp only [ElementaryPath.cylJump_apply, ElementaryPath.cylRight_apply, Fin.val_zero,
      Nat.zero_le, ↓reduceIte] at hzero
    exact Fin.zero_ne_one hzero
  | @step _ _ _ s =>
    have heq : (p.cylJump i s.castSucc).1 = (p.cylJump i s.succ).1 := by rw [hq]; simp
    exact absurd (congrArg Fin.val (K.isSimplicial hp heq)) (by simp)

/-- Exact characterization of `(oscCyl K).simplices k` as `Cyl(K)` together with `cylJump`. -/
theorem mem_oscCyl_iff {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {q : ElementaryPath (V × Fin 2) k} :
    q ∈ (oscCyl K).simplices k ↔
      q ∈ K.toPathComplex.cylinder.paths k ∨
        ∃ p ∈ K.simplices k, ∃ i : Fin k, q = p.cylJump i := by
  refine ⟨fun hq ↦ ?_, fun h ↦ h.elim (le_oscCyl K k q)
    fun ⟨p, hp, i, hqp⟩ ↦ hqp ▸ cylJump_mem_oscCyl hp i⟩
  let L : OrderedSimplicialComplex (V × Fin 2) :=
    { simplices := fun n ↦ {r | r ∈ K.toPathComplex.cylinder.paths n ∨
        ∃ p ∈ K.simplices n, ∃ i : Fin n, r = p.cylJump i}
      isSimplicial := fun hr ↦ hr.elim (fun h ↦ K.isPreSimplicial_cylinder h)
        fun ⟨_, hp, i, h⟩ ↦ h ▸ (K.isSimplicial hp).cylJump i
      singleton_mem := fun x ↦ .inl (K.toPathComplex.cylinder.singleton_mem x)
      deleteVertex_mem := by
        rintro n r m (hr | ⟨p, hp, i, rfl⟩)
        · cases hr with
          | @left _ p' hp' =>
            change (p'.deleteVertex m).cylLeft ∈ _ ∨ _
            exact .inl (PathComplex.CylinderPath.left (K.deleteVertex_mem m hp'))
          | @right _ p' hp' =>
            change (p'.deleteVertex m).cylRight ∈ _ ∨ _
            exact .inl (PathComplex.CylinderPath.right (K.deleteVertex_mem m hp'))
          | @step _ p hp i =>
            by_cases heq0 : m.1 = i.1
            · by_cases hi0 : i.1 = 0
              · obtain rfl : i = 0 := Fin.ext hi0; obtain rfl : m = 0 := Fin.ext heq0
                change (p.cylStep 0).dropFirst ∈ _ ∨ _; rw [ElementaryPath.dropFirst_cylStep_zero]
                exact .inl (PathComplex.CylinderPath.right hp)
              · let i' : Fin n := ⟨i.1 - 1, by have := i.isLt; omega⟩
                rw [show i = i'.succ from Fin.ext (by dsimp [i']; omega),
                  show m = i'.succ.castSucc from Fin.ext (by dsimp [i']; omega),
                  ← ElementaryPath.cylJump_eq_deleteVertex_cylStep_succ]
                exact .inr ⟨p, hp, i', rfl⟩
            · by_cases heq1 : m.1 = i.1 + 1
              · by_cases hik : i.1 = n
                · obtain rfl : i = Fin.last n := Fin.ext hik
                  obtain rfl : m = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
                  change (p.cylStep (Fin.last n)).dropLast ∈ _ ∨ _
                  rw [ElementaryPath.dropLast_cylStep_last]
                  exact .inl (PathComplex.CylinderPath.left hp)
                · let i' : Fin n := ⟨i.1, by have := i.isLt; omega⟩
                  rw [show i = i'.castSucc from rfl, show m = i'.castSucc.succ from Fin.ext heq1,
                    ← ElementaryPath.cylJump_eq_deleteVertex_cylStep_castSucc]
                  exact .inr ⟨p, hp, i', rfl⟩
              · cases n with
                | zero => have := i.isLt; have := m.isLt; omega
                | succ l =>
                  let m' : Fin (l + 2) := ⟨if m.1 < i.1 then m.1 else m.1 - 1,
                    by split_ifs <;> omega⟩
                  let i' : Fin (l + 1) := ⟨if m.1 < i.1 then i.1 - 1 else i.1,
                    by split_ifs <;> omega⟩
                  have heq : (p.cylStep i).deleteVertex m = (p.deleteVertex m').cylStep i' :=
                    ElementaryPath.ext fun j ↦
                      ElementaryPath.cylStep_eq_mk p i (m.succAbove j) _ _
                        (by simp only [fin_succAbove_val, m', i']; split_ifs <;> omega)
                        (by simp only [fin_succAbove_val, i']; split_ifs <;> first | rfl | omega)
                  exact .inl (heq ▸ PathComplex.CylinderPath.step (K.deleteVertex_mem m' hp) i')
        · by_cases h0 : m.1 ≤ i.1 ∧ i.1 = 0
          · have heq : (p.cylJump i).deleteVertex m = (p.deleteVertex m).cylRight :=
              ElementaryPath.ext fun j ↦ Prod.ext rfl (by
                simp only [ElementaryPath.deleteVertex_apply, ElementaryPath.cylJump_apply,
                  ElementaryPath.cylRight_apply, fin_succAbove_val]
                split_ifs <;> first | rfl | omega)
            exact .inl (heq ▸ PathComplex.CylinderPath.right (K.deleteVertex_mem m hp))
          · by_cases hk : ¬ m.1 ≤ i.1 ∧ i.1 = n
            · have heq : (p.cylJump i).deleteVertex m = (p.deleteVertex m).cylLeft :=
                ElementaryPath.ext fun j ↦ Prod.ext rfl (by
                  simp only [ElementaryPath.deleteVertex_apply, ElementaryPath.cylJump_apply,
                    ElementaryPath.cylLeft_apply, fin_succAbove_val]
                  have := j.isLt; have := m.isLt; split_ifs <;> first | rfl | omega)
              exact .inl (heq ▸ PathComplex.CylinderPath.left (K.deleteVertex_mem m hp))
            · refine .inr ⟨p.deleteVertex m, K.deleteVertex_mem m hp,
                ⟨if m.1 ≤ i.1 then i.1 - 1 else i.1, by have := i.isLt; split_ifs <;> omega⟩,
                ElementaryPath.ext fun j ↦ Prod.ext rfl ?_⟩
              simp only [ElementaryPath.deleteVertex_apply, ElementaryPath.cylJump_apply,
                fin_succAbove_val]; split_ifs <;> first | rfl | omega }
  exact (oscCyl_le_iff (L := L)).mpr (fun _ _ hr ↦ .inl hr) k q hq

/-- Simplices of `oscCyl K` outside `Cyl(K)` in degree `k` are the jump paths `p.cylJump i`. -/
theorem oscCyl_simplices_sdiff {V : Type u} (K : OrderedSimplicialComplex V) (k : ℕ) :
    (oscCyl K).simplices k \ K.toPathComplex.cylinder.paths k =
      {ElementaryPath.cylJump p i |
        (p : ElementaryPath V k) (_ : p ∈ K.simplices k) (i : Fin k)} := by
  ext q; simp only [Set.mem_sdiff, mem_oscCyl_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hor, hnot⟩ ↦ hor.elim (fun h ↦ absurd h hnot)
      fun ⟨p, hp, i, h⟩ ↦ ⟨p, hp, i, h.symm⟩,
    fun ⟨p, hp, i, heq⟩ ↦ heq ▸ ⟨.inr ⟨p, hp, i, rfl⟩, cylJump_notMem_cylinder hp i⟩⟩
@[simp] lemma oscCyl_simplices_sdiff_zero {V : Type u} (K : OrderedSimplicialComplex V) :
    (oscCyl K).simplices 0 \ K.toPathComplex.cylinder.paths 0 = ∅ := by
  rw [oscCyl_simplices_sdiff]; ext q; simp

/-! ### Intrinsic characterization of one-step OSC homotopies -/

theorem isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl
    {V₁ : Type u} {V₂ : Type v} {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {F : V₁ × Fin 2 → V₂} :
    IsWeakPathMorphism K₁.toPathComplex.cylinder K₂.toPathComplex F ↔
      IsTriangleCollapsingSimplicialMorphism (oscCyl K₁) K₂ F := by
  rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism]
  refine ⟨fun hF k q hq ↦ ?_, fun hF k q hq ↦ hF k q (le_oscCyl K₁ k q hq)⟩
  rcases mem_oscCyl_iff.mp hq with hcyl | ⟨p, hp, i, rfl⟩
  · exact hF k q hcyl
  · have hstep (s : Fin k)
        (hnext : F (p ⟨s.1 + 1, by omega⟩, 0) = F (p ⟨s.1 + 1, by omega⟩, 1) →
          ((p.cylJump s).map F).IsIrregular ∨ (p.cylJump s).map F ∈ K₂.simplices k) :
        ((p.cylJump s).map F).IsIrregular ∨ (p.cylJump s).map F ∈ K₂.simplices k := by
      let p₀ := p.cylStep s.succ
      rcases hF (k + 1) p₀ (PathComplex.CylinderPath.step hp s.succ) with ⟨r, hr, heq⟩ | hmem
      · have heq' : F (p₀ ⟨r, by omega⟩) = F (p₀ ⟨r + 1, by omega⟩) := heq
        by_cases hrlt : r < s.1
        · refine .inl ⟨r, by omega, ?_⟩
          rw [ElementaryPath.cylStep_val_le p s.succ r (by simp; omega),
            ElementaryPath.cylStep_val_le p s.succ (r + 1) (by simp; omega)] at heq'
          simpa [ElementaryPath.cylJump_apply, show r ≤ s.1 by omega,
            show r + 1 ≤ s.1 by omega] using heq'
        · by_cases hreq : r = s.1
          · cases k with
            | zero => exact Fin.elim0 s
            | succ l =>
              have h01 : F (p s.castSucc, 0) = F (p s.succ, 0) := by
                subst hreq; rwa [ElementaryPath.cylStep_val_le p s.succ s.1 (by simp),
                  ElementaryPath.cylStep_val_le p s.succ (s.1 + 1) (by simp)] at heq'
              have hmap : (p.cylJump s).map F =
                  ((p.deleteVertex s.castSucc).cylStep s).map F := ElementaryPath.ext fun j ↦ by
                by_cases hjs : j = s.castSucc
                · subst hjs; rw [ElementaryPath.map_apply, ElementaryPath.map_apply,
                    ElementaryPath.cylStep_castSucc_self, ElementaryPath.deleteVertex_apply,
                    Fin.succAbove_of_le_castSucc _ _ le_rfl]
                  simpa using h01
                · rw [ElementaryPath.map_apply, ElementaryPath.map_apply,
                    ElementaryPath.cylJump_apply, ElementaryPath.cylStep_apply,
                    ElementaryPath.deleteVertex_apply]
                  exact congrArg F (Prod.ext (congrArg p (Fin.ext (by
                    have : j.1 ≠ s.1 := fun h ↦ hjs (Fin.ext h)
                    simp only [fin_succAbove_val, Fin.val_castSucc]; split_ifs <;> omega))) rfl)
              exact hmap ▸ hF (l + 1) _
                (PathComplex.CylinderPath.step (K₁.deleteVertex_mem s.castSucc hp) s)
          · by_cases hr1 : r = s.1 + 1
            · refine hnext ?_; subst hr1
              rwa [ElementaryPath.cylStep_val_le p s.succ (s.1 + 1) (by simp),
                ElementaryPath.cylStep_val_gt p s.succ (s.1 + 1 + 1) (by simp) _] at heq'
            · refine .inl ⟨r - 1, by omega, ?_⟩
              rw [ElementaryPath.cylStep_val_gt p s.succ r (by simp; omega) _,
                ElementaryPath.cylStep_val_gt p s.succ (r + 1) (by simp; omega) _] at heq'
              simpa [ElementaryPath.cylJump_apply, show ¬ r - 1 ≤ s.1 by omega,
                show ¬ r - 1 + 1 ≤ s.1 by omega, show r + 1 - 1 = r - 1 + 1 by omega] using heq'
      · have hdel : (p.cylJump s).map F = (p₀.map F).deleteVertex s.succ.castSucc := by
          rw [← ElementaryPath.map_deleteVertex,
            ← ElementaryPath.cylJump_eq_deleteVertex_cylStep_succ]
        exact .inr (hdel ▸ K₂.deleteVertex_mem s.succ.castSucc hmem)
    suffices hmain : ∀ (d : ℕ) (s : Fin k), k - s.1 ≤ d →
        ((p.cylJump s).map F).IsIrregular ∨ (p.cylJump s).map F ∈ K₂.simplices k from
      hmain (k - i.1) i le_rfl
    intro d; induction d with
    | zero => intro s _; have := s.isLt; omega
    | succ d ih =>
      intro s hsd; refine hstep s fun hsame ↦ ?_
      let jMid : Fin (k + 1) := ⟨s.1 + 1, by have := s.isLt; omega⟩
      by_cases hslt : s.1 + 1 < k
      · let s' : Fin k := ⟨s.1 + 1, hslt⟩
        have hmap : (p.cylJump s).map F = (p.cylJump s').map F := ElementaryPath.ext fun j ↦ by
          simp only [ElementaryPath.map_apply, ElementaryPath.cylJump_apply]
          by_cases hj : j.1 = s.1 + 1
          · rw [show j = jMid from Fin.ext hj]; dsimp only [jMid, s']
            simp [show ¬ s.1 + 1 ≤ s.1 by omega, hsame.symm]
          · congr 2; dsimp [s']; split_ifs <;> first | rfl | omega
        exact hmap ▸ ih s' (by dsimp [s']; omega)
      · have hmap : (p.cylJump s).map F = p.cylLeft.map F := ElementaryPath.ext fun j ↦ by
          simp only [ElementaryPath.map_apply, ElementaryPath.cylJump_apply,
            ElementaryPath.cylLeft_apply]
          by_cases hj : j.1 ≤ s.1
          · simp [hj]
          · rw [show j = jMid from Fin.ext (by have := j.isLt; dsimp [jMid]; omega)]
            simp [jMid, hsame.symm]
        exact hmap ▸ hF k p.cylLeft (PathComplex.CylinderPath.left hp)

/-- Intrinsic characterization of one-step `sysWkRPC`-homotopies between `TcOSC` morphisms. -/
theorem exists_isOneStepHomotopy_tcOSCToWkRPC_iff {K₁ K₂ : TcOSC.{u}} (f g : K₁ ⟶ K₂)
    (F : K₁.V × Fin 2 → K₂.V) :
    (∃ H : wkRPCCylFunctor.cyl.obj (tcOSCToWkRPC.obj K₁) ⟶ tcOSCToWkRPC.obj K₂,
        H.toFun = F ∧
          wkRPCCylFunctor.IsOneStepHomotopy (tcOSCToWkRPC.map f) (tcOSCToWkRPC.map g) H) ↔
      IsTriangleCollapsingSimplicialMorphism (oscCyl K₁.complex) K₂.complex F ∧
        (∀ v, F (v, 0) = f.toFun v) ∧ (∀ v, F (v, 1) = g.toFun v) := by
  rw [← isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl]
  exact ⟨fun ⟨H, hHF, h0, h1⟩ ↦ hHF ▸ ⟨H.isWeakPathMorphism,
      fun v ↦ congrFun (congrArg WkRPC.Hom.toFun h0) v,
      fun v ↦ congrFun (congrArg WkRPC.Hom.toFun h1) v⟩,
    fun ⟨hF, h0, h1⟩ ↦ ⟨⟨F, hF⟩, rfl, WkRPC.Hom.ext (funext h0), WkRPC.Hom.ext (funext h1)⟩⟩

theorem IsTriangleCollapsingSimplicialMorphism.oscCyl {V₁ : Type u} {V₂ : Type v}
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    IsTriangleCollapsingSimplicialMorphism (oscCyl K₁) (oscCyl K₂) (Prod.map f id) := by
  rw [← isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl]
  have hwk :=
    (isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism.mpr hf).cylinder
  exact fun k q hq ↦ (hwk k q hq).imp id (le_oscCyl K₂ k _)
theorem isStrongSimplicialMorphism_cylIn₀_oscCyl {V : Type u} (K : OrderedSimplicialComplex V) :
    IsStrongSimplicialMorphism K (oscCyl K) cylIn₀ :=
  fun k p hp ↦ le_oscCyl K k _ (isStrongPathMorphism_cylIn₀ K.toPathComplex k p hp)
theorem isStrongSimplicialMorphism_cylIn₁_oscCyl {V : Type u} (K : OrderedSimplicialComplex V) :
    IsStrongSimplicialMorphism K (oscCyl K) cylIn₁ :=
  fun k p hp ↦ le_oscCyl K k _ (isStrongPathMorphism_cylIn₁ K.toPathComplex k p hp)
theorem isTriangleCollapsingSimplicialMorphism_cylProj_oscCyl {V : Type u}
    (K : OrderedSimplicialComplex V) :
    IsTriangleCollapsingSimplicialMorphism (oscCyl K) K cylProj :=
  isWeakPathMorphism_cylinder_iff_isTriangleCollapsingSimplicialMorphism_oscCyl.mp
    (isWeakPathMorphism_cylProj K.toPathComplex)

/-- Simplicial cylinder functor on `TcOSC`. -/
@[expose] def oscCylFunctor : CylinderFunctor TcOSC.{u} where
  cyl := { obj := fun X ↦ ⟨X.V × Fin 2, oscCyl X.complex⟩
           map := fun f ↦ ⟨Prod.map f.toFun id, f.isTriangleCollapsingSimplicialMorphism.oscCyl⟩
           map_id := fun _ ↦ TcOSC.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl)
           map_comp := fun _ _ ↦ TcOSC.Hom.ext (funext fun ⟨_, _⟩ ↦ rfl) }
  ι₀ := { app := fun X ↦ ⟨cylIn₀,
    (isStrongSimplicialMorphism_cylIn₀_oscCyl X.complex).isTriangleCollapsingSimplicialMorphism⟩ }
  ι₁ := { app := fun X ↦ ⟨cylIn₁,
    (isStrongSimplicialMorphism_cylIn₁_oscCyl X.complex).isTriangleCollapsingSimplicialMorphism⟩ }
  ρ := { app := fun X ↦
    ⟨cylProj, isTriangleCollapsingSimplicialMorphism_cylProj_oscCyl X.complex⟩ }
  ι₀_ρ := NatTrans.ext (funext fun _ ↦ TcOSC.Hom.ext (funext fun _ ↦ rfl))
  ι₁_ρ := NatTrans.ext (funext fun _ ↦ TcOSC.Hom.ext (funext fun _ ↦ rfl))

/-- System of one-step homotopies on `TcOSC` induced by `oscCylFunctor`. -/
@[expose] def sysTcOSC : OneStepSystem TcOSC.{u} := oscCylFunctor.toOneStepSystem
theorem sysTcOSC_eq_pullback : sysWkRPC.{u}.pullback tcOSCToWkRPC = sysTcOSC.{u} := by
  apply OneStepSystem.ext_oneStep; intro K₁ K₂ f g
  rw [sysWkRPC, sysTcOSC, OneStepSystem.pullback_oneStep_iff_of_refl
      (fun ⦃_ _⦄ ↦ wkRPCCylFunctor.oneStep_refl),
    CylinderFunctor.toOneStepSystem_oneStep_iff, CylinderFunctor.toOneStepSystem_oneStep_iff]
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun ⟨F, h0, h1⟩ ↦ ?_⟩
  · obtain ⟨hF, h0, h1⟩ := (exists_isOneStepHomotopy_tcOSCToWkRPC_iff f g H.toFun).mp ⟨H, rfl, hH⟩
    exact ⟨⟨H.toFun, hF⟩, TcOSC.Hom.ext (funext h0), TcOSC.Hom.ext (funext h1)⟩
  · obtain ⟨H, _, hH⟩ := (exists_isOneStepHomotopy_tcOSCToWkRPC_iff f g F.toFun).mpr
      ⟨F.isTriangleCollapsingSimplicialMorphism, fun v ↦ congrFun (congrArg TcOSC.Hom.toFun h0) v,
        fun v ↦ congrFun (congrArg TcOSC.Hom.toFun h1) v⟩
    exact ⟨H, hH⟩

/-! ### Structural properties of `oscCyl` and the `1`-skeleton criterion -/

private lemma monotone_snd_of_mem_oscCyl {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {q : ElementaryPath (V × Fin 2) k} (hq : q ∈ (oscCyl K).simplices k) :
    Monotone (fun m : Fin (k + 1) ↦ (q m).2) := fun a b hab ↦ by
  have hab' : a.1 ≤ b.1 := hab
  rcases mem_oscCyl_iff.mp hq with hcyl | ⟨_, _, i, rfl⟩
  · cases hcyl with
    | left _ | right _ => exact le_rfl
    | @step _ _ _ i =>
      dsimp only [ElementaryPath.cylStep_apply]
      by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1 <;> simp [ha, hb]; omega
  · dsimp only [ElementaryPath.cylJump_apply]
    by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1 <;> simp [ha, hb]; omega

theorem mem_of_map_const_mem_oscCyl {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {p : ElementaryPath V k} {c : Fin 2} (hp : p.map (·, c) ∈ (oscCyl K).simplices k) :
    p ∈ K.simplices k := by
  rcases mem_oscCyl_iff.mp hp with hcyl | ⟨_, _, i, heq⟩
  · generalize hq : p.map (·, c) = q at hcyl; cases hcyl with
    | @left _ p' hp' | @right _ p' hp' =>
      exact (ElementaryPath.ext fun j ↦ congrArg Prod.fst (congrArg (· j) hq)) ▸ hp'
    | @step _ _ _ s =>
      have h0 : c = 0 := by simpa using congrArg (fun r ↦ (r s.castSucc).2) hq
      have h1 : c = 1 := by simpa using congrArg (fun r ↦ (r s.succ).2) hq
      exact False.elim (Fin.zero_ne_one (h0.symm.trans h1))
  · have h0 : c = 0 := by simpa using congrArg (fun r ↦ (r 0).2) heq
    have hlt : ¬ k ≤ i.1 := by have := i.isLt; omega
    have h1 : c = 1 := by simpa [Fin.last, hlt] using congrArg (fun r ↦ (r (Fin.last k)).2) heq
    exact False.elim (Fin.zero_ne_one (h0.symm.trans h1))
@[simp] lemma cylLeft_mem_oscCyl_iff {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {p : ElementaryPath V k} : p.cylLeft ∈ (oscCyl K).simplices k ↔ p ∈ K.simplices k :=
  ⟨mem_of_map_const_mem_oscCyl, fun hp ↦ le_oscCyl K k _ (PathComplex.CylinderPath.left hp)⟩
@[simp] lemma cylRight_mem_oscCyl_iff {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {p : ElementaryPath V k} : p.cylRight ∈ (oscCyl K).simplices k ↔ p ∈ K.simplices k :=
  ⟨mem_of_map_const_mem_oscCyl, fun hp ↦ le_oscCyl K k _ (PathComplex.CylinderPath.right hp)⟩

theorem map_fst_mem_of_mem_oscCyl_of_isSimplicial {V : Type u} {K : OrderedSimplicialComplex V}
    {k : ℕ} {q : ElementaryPath (V × Fin 2) k} (hq : q ∈ (oscCyl K).simplices k)
    (hsim : (q.map Prod.fst).IsSimplicial) : q.map Prod.fst ∈ K.simplices k := by
  rcases mem_oscCyl_iff.mp hq with hcyl | ⟨p, hp, _, rfl⟩
  · cases hcyl with
    | left hp | right hp => simpa using hp
    | @step _ p _ s =>
      have heq : (p.cylStep s).map Prod.fst s.castSucc = (p.cylStep s).map Prod.fst s.succ := by
        simp
      exact absurd (congrArg Fin.val (hsim heq)) (by simp)
  · simpa using hp

theorem index_eq_add_one_of_mem_oscCyl {V : Type u} {K : OrderedSimplicialComplex V} {k : ℕ}
    {q : ElementaryPath (V × Fin 2) k} (hq : q ∈ (oscCyl K).simplices k)
    {i j : Fin (k + 1)} (hij : i < j) (heq : (q i).1 = (q j).1) : j.1 = i.1 + 1 := by
  rcases mem_oscCyl_iff.mp hq with hcyl | ⟨p, hp, _, rfl⟩
  · cases hcyl with
    | left hp | right hp => exact absurd (K.isSimplicial hp heq) (ne_of_lt hij)
    | @step _ p hp s =>
      have hval := congrArg Fin.val (K.isSimplicial hp heq); have hlt : i.1 < j.1 := hij
      dsimp only [ElementaryPath.cylStep_apply] at hval; split_ifs at hval <;> omega
  · exact absurd (K.isSimplicial hp heq) (ne_of_lt hij)
theorem ne_of_triple_mem_oscCyl {V : Type u} {K : OrderedSimplicialComplex V}
    {v₀ v₁ v₂ : V} {j₀ j₁ j₂ : Fin 2}
    (hq : ElementaryPath.triple (v₀, j₀) (v₁, j₁) (v₂, j₂) ∈ (oscCyl K).simplices 2) :
    v₀ ≠ v₂ := fun heq ↦ by
  simpa using index_eq_add_one_of_mem_oscCyl hq (i := (0 : Fin 3)) (j := (2 : Fin 3))
    (by decide) heq
private lemma isSimplicial_triple_of_ne {V : Type u} {v₀ v₁ v₂ : V}
    (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h02 : v₀ ≠ v₂) :
    (ElementaryPath.triple v₀ v₁ v₂).IsSimplicial := fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
  | 0, _, 1, _ => absurd hab h01 | 1, _, 0, _ => absurd hab.symm h01
  | 1, _, 2, _ => absurd hab h12 | 2, _, 1, _ => absurd hab.symm h12
  | 0, _, 2, _ => absurd hab h02 | 2, _, 0, _ => absurd hab.symm h02

/-- `1`-skeleton criterion for triangle-collapsing simplicial morphisms out of `oscCyl K₁`. -/
theorem isTriangleCollapsingSimplicialMorphism_oscCyl_iff {V₁ : Type u} {V₂ : Type v}
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {F : V₁ × Fin 2 → V₂}
    (hF : IsWeakSimplicialMorphism (oscCyl K₁) K₂ F)
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ (fun v ↦ F (v, 0)))
    (hg : IsTriangleCollapsingSimplicialMorphism K₁ K₂ (fun v ↦ F (v, 1))) :
    IsTriangleCollapsingSimplicialMorphism (oscCyl K₁) K₂ F ↔
      ∀ x y : V₁, ElementaryPath.pair x y ∈ K₁.simplices 1 → F (x, 0) = F (y, 1) →
        F (x, 0) = F (y, 0) ∧ F (y, 0) = F (x, 1) ∧ F (x, 1) = F (y, 1) := by
  refine ⟨fun hFtc x y hxy hfgy ↦ ?_, fun hcond ↦ ⟨hF, ?_⟩⟩
  · obtain ⟨hxy0, _⟩ := hFtc.2 (x, 0) (y, 0) (y, 1) (ElementaryPath.cylStep_pair_one x y ▸
      le_oscCyl K₁ 2 _ (PathComplex.CylinderPath.step hxy 1)) hfgy
    obtain ⟨hx01, hx1y1⟩ := hFtc.2 (x, 0) (x, 1) (y, 1) (ElementaryPath.cylStep_pair_zero x y ▸
      le_oscCyl K₁ 2 _ (PathComplex.CylinderPath.step hxy 0)) hfgy
    exact ⟨hxy0, hxy0.symm.trans hx01, hx1y1⟩
  · rintro ⟨v₀, j₀⟩ ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ hq h02
    suffices h01 : F (v₀, j₀) = F (v₁, j₁) from ⟨h01, h01.symm.trans h02⟩
    have hv02 : v₀ ≠ v₂ := ne_of_triple_mem_oscCyl hq
    have hj01 : j₀ ≤ j₁ := monotone_snd_of_mem_oscCyl hq (show (0 : Fin 3) ≤ 1 by decide)
    have hj12 : j₁ ≤ j₂ := monotone_snd_of_mem_oscCyl hq (show (1 : Fin 3) ≤ 2 by decide)
    have hsim := (oscCyl K₁).isSimplicial hq
    have htr_pair (b : Fin 2) (hb : ElementaryPath.triple (v₀, 0) (v₁, b) (v₂, 1) ∈
        (oscCyl K₁).simplices 2) (hv01 : v₀ ≠ v₁) (hv12 : v₁ ≠ v₂) :
        ElementaryPath.triple v₀ v₁ v₂ ∈ K₁.simplices 2 ∧
          ElementaryPath.pair v₀ v₂ ∈ K₁.simplices 1 := by
      have hfst := ElementaryPath.map_triple Prod.fst (v₀, (0 : Fin 2)) (v₁, b) (v₂, 1)
      have htr := hfst ▸ map_fst_mem_of_mem_oscCyl_of_isSimplicial hb
        (hfst.symm ▸ isSimplicial_triple_of_ne hv01 hv12 hv02)
      exact ⟨htr, ElementaryPath.eq_pair ((ElementaryPath.triple v₀ v₁ v₂).deleteVertex 1) ▸
        K₁.deleteVertex_mem 1 htr⟩
    match j₀, j₁, j₂ with
    | 0, 0, 0 => exact (hf.2 v₀ v₁ v₂ (mem_of_map_const_mem_oscCyl
        ((ElementaryPath.map_triple (·, (0 : Fin 2)) v₀ v₁ v₂).symm ▸ hq)) h02).1
    | 1, 1, 1 => exact (hg.2 v₀ v₁ v₂ (mem_of_map_const_mem_oscCyl
        ((ElementaryPath.map_triple (·, (1 : Fin 2)) v₀ v₁ v₂).symm ▸ hq)) h02).1
    | 0, 0, 1 =>
      by_cases hv12 : v₁ = v₂
      · subst hv12
        have hmem := (oscCyl K₁).dropLast_mem (ElementaryPath.cylStep_pair_one v₀ v₁ ▸ hq)
        rw [show (1 : Fin 2) = Fin.last 1 from rfl, ElementaryPath.dropLast_cylStep_last,
          cylLeft_mem_oscCyl_iff] at hmem
        exact (hcond v₀ v₁ hmem h02).1
      · obtain ⟨htr, hpair⟩ := htr_pair 0 hq
          (fun h ↦ absurd (@hsim 0 1 (Prod.ext h rfl)) (by decide)) hv12
        exact (hf.2 v₀ v₁ v₂ htr (hcond v₀ v₂ hpair h02).1).1
    | 0, 1, 1 =>
      by_cases hv01 : v₀ = v₁
      · subst hv01
        have hmem := (oscCyl K₁).dropFirst_mem (ElementaryPath.cylStep_pair_zero v₀ v₂ ▸ hq)
        rw [ElementaryPath.dropFirst_cylStep_zero, cylRight_mem_oscCyl_iff] at hmem
        exact (hcond v₀ v₂ hmem h02).1.trans (hcond v₀ v₂ hmem h02).2.1
      · obtain ⟨htr, hpair⟩ := htr_pair 1 hq hv01
          (fun h ↦ absurd (@hsim 1 2 (Prod.ext h rfl)) (by decide))
        have hc := hcond v₀ v₂ hpair h02
        exact h02.trans (hc.2.2.symm.trans (hg.2 v₀ v₁ v₂ htr hc.2.2).1)
    | 0, 1, 0 | 1, 1, 0 => exact absurd hj12 (by decide)
    | 1, 0, 0 | 1, 0, 1 => exact absurd hj01 (by decide)

end Papers.arxiv_2411_04572
