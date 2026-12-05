/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.MultiBlockPfaffian

/-!
# Two-Block Non-Intersecting Path Families, Consecutiveness, and Auxiliary Digraph Augmentations

Foundational infrastructure for Section 4.1 (`stembridge_Mar29.tex`, lines 653–715, 766–787) of
Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation for block Pfaffians and
applications into skew-orthogonal polynomials* (`arXiv:2404.00281v1`):

1. **Two-block `D`-compatibility and `D`-separation** (`IsTwoBlockDCompatible`,
   `IsTwoBlockDSeparated`) for `J ⊕ u → v ⊕ I`, bridged to `BlockOrder.twoBlock`.
2. **Consecutive two-block path families (`TwoBlockPathFamily`) and parity classes**
   (`TwoBlockParity`: `.ee`, `.oo`, `.oe`, `.eo`), proving
   `TwoBlockPathFamily.isConsecutive_of_isTwoBlockDCompatible`, parity conservation
   (`unmatchedUCount_add_eq_unmatchedVCount_add`), and parity generating functions
   (`twoBlockParityGF`).

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Two-Block `D`-Compatibility and `D`-Separation -/

section TwoBlockCompatAndSep

/-- Canonical strict order on a 2-block concatenation `Fin a ⊕ Fin b` (`inl` before `inr`). -/
def twoBlockOrderLt {a b : ℕ} (x x' : Fin a ⊕ Fin b) : Prop :=
  match x, x' with
  | .inl _, .inr _ => True
  | .inl i, .inl i' => i < i'
  | .inr j, .inr j' => j < j'
  | .inr _, .inl _ => False

theorem twoBlockOrderLt_def {a b : ℕ} (x x' : Fin a ⊕ Fin b) :
    twoBlockOrderLt x x' =
      (match x, x' with
      | .inl _, .inr _ => True
      | .inl i, .inl i' => i < i'
      | .inr j, .inr j' => j < j'
      | .inr _, .inl _ => False) := by rfl

@[simp, grind =] theorem twoBlockOrderLt_inl_inl {a b : ℕ} (i i' : Fin a) :
    twoBlockOrderLt (b := b) (.inl i) (.inl i') ↔ i < i' := by rfl
@[simp, grind =] theorem twoBlockOrderLt_inl_inr {a b : ℕ} (i : Fin a) (j : Fin b) :
    twoBlockOrderLt (.inl i) (.inr j) ↔ True := by rfl
@[simp, grind =] theorem twoBlockOrderLt_inr_inl {a b : ℕ} (j : Fin b) (i : Fin a) :
    twoBlockOrderLt (.inr j) (.inl i) ↔ False := by rfl
@[simp, grind =] theorem twoBlockOrderLt_inr_inr {a b : ℕ} (j j' : Fin b) :
    twoBlockOrderLt (a := a) (.inr j) (.inr j') ↔ j < j' := by rfl

variable {V : Type*} {r s p q : ℕ}

/-- Two-block `D`-compatibility of `J ⊕ u` and `v ⊕ I`: for any `x < x'` in `J ⊕ u` and
`y' < y` in `v ⊕ I`, every `x → y` walk intersects every `x' → y'` walk. -/
def IsTwoBlockDCompatible (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) (J : Fin q → V) : Prop :=
  ∀ ⦃x x' : Fin q ⊕ Fin r⦄ ⦃y y' : Fin s ⊕ Fin p⦄,
    twoBlockOrderLt x x' → twoBlockOrderLt y' y →
      ∀ (P : ArrowWalk D.AdjHom (Sum.elim J u x) (Sum.elim v I y))
        (Q : ArrowWalk D.AdjHom (Sum.elim J u x') (Sum.elim v I y')), ¬ AreVertexDisjoint P Q

theorem isTwoBlockDCompatible_iff {D : _root_.Digraph V} {u : Fin r → V} {v : Fin s → V}
    {I : Fin p → V} {J : Fin q → V} :
    IsTwoBlockDCompatible D u v I J ↔
      ∀ ⦃x x' : Fin q ⊕ Fin r⦄ ⦃y y' : Fin s ⊕ Fin p⦄,
        twoBlockOrderLt x x' → twoBlockOrderLt y' y →
          ∀ (P : ArrowWalk D.AdjHom (Sum.elim J u x) (Sum.elim v I y))
            (Q : ArrowWalk D.AdjHom (Sum.elim J u x') (Sum.elim v I y')),
            ¬ AreVertexDisjoint P Q := by rfl

/-- Two-block `D`-separation (Definition 4.1, line 656): every `u → I` walk is vertex-disjoint
from every `J → v` walk. -/
def IsTwoBlockDSeparated (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) (J : Fin q → V) : Prop :=
  ∀ (i : Fin r) (a : Fin p) (b : Fin q) (j : Fin s)
    (P : ArrowWalk D.AdjHom (u i) (I a)) (Q : ArrowWalk D.AdjHom (J b) (v j)),
    AreVertexDisjoint P Q

theorem isTwoBlockDSeparated_iff {D : _root_.Digraph V} {u : Fin r → V} {v : Fin s → V}
    {I : Fin p → V} {J : Fin q → V} :
    IsTwoBlockDSeparated D u v I J ↔
      ∀ (i : Fin r) (a : Fin p) (b : Fin q) (j : Fin s)
        (P : ArrowWalk D.AdjHom (u i) (I a)) (Q : ArrowWalk D.AdjHom (J b) (v j)),
        AreVertexDisjoint P Q := by rfl

private def twoBlockSrcEquiv (q r : ℕ) :
    SrcIdx (fun _ : Fin 1 ↦ r) ⊕ JIdx (fun _ : Fin 1 ↦ q) ≃ Fin q ⊕ Fin r where
  toFun
    | .inl ⟨_, i⟩ => .inr i
    | .inr ⟨_, b⟩ => .inl b
  invFun
    | .inl b => .inr ⟨0, b⟩
    | .inr i => .inl ⟨0, i⟩
  left_inv x := by
    rcases x with ⟨k, i⟩ | ⟨l, b⟩
    · simp [Subsingleton.elim k 0]
    · simp [Subsingleton.elim l 0]
  right_inv x := by rcases x with b | i <;> rfl

private lemma srcBlockLt_twoBlock_iff
    {x x' : SrcIdx (fun _ : Fin 1 ↦ r) ⊕ JIdx (fun _ : Fin 1 ↦ q)} :
    srcBlockLt BlockOrder.twoBlock x x' ↔
      twoBlockOrderLt (twoBlockSrcEquiv q r x) (twoBlockSrcEquiv q r x') := by
  rcases x with ⟨k, i⟩ | ⟨l, b⟩ <;> rcases x' with ⟨k', i'⟩ | ⟨l', b'⟩
  · simp [Subsingleton.elim k 0, Subsingleton.elim k' 0, twoBlockSrcEquiv]
  · simp [Subsingleton.elim k 0, Subsingleton.elim l' 0, BlockOrder.twoBlock_pos_inl,
      BlockOrder.twoBlock_pos_inr, twoBlockSrcEquiv]
  · simp [Subsingleton.elim l 0, Subsingleton.elim k' 0, BlockOrder.twoBlock_pos_inl,
      BlockOrder.twoBlock_pos_inr, twoBlockSrcEquiv]
  · simp [Subsingleton.elim l 0, Subsingleton.elim l' 0, twoBlockSrcEquiv]

private lemma srcVertex_twoBlock_eq (u : Fin r → V) (J : Fin q → V)
    (x : SrcIdx (fun _ : Fin 1 ↦ r) ⊕ JIdx (fun _ : Fin 1 ↦ q)) :
    srcVertex (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ J) x =
      Sum.elim J u (twoBlockSrcEquiv q r x) := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [twoBlockSrcEquiv]

private lemma tgtVertex_twoBlock_eq (I : Fin p → V) (v : Fin s → V)
    (y : IIdx (fun _ : Fin 1 ↦ p) ⊕ TgtIdx (fun _ : Fin 1 ↦ s)) :
    tgtVertex (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ v) y =
      Sum.elim v I (twoBlockSrcEquiv s p y) := by
  rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [twoBlockSrcEquiv]

/-- Equivalence between `IsTwoBlockDCompatible` and `IsBlockDCompatible` at `m = 1, n = 1`,
`τ = BlockOrder.twoBlock`. -/
theorem isTwoBlockDCompatible_iff_isBlockDCompatible (D : _root_.Digraph V)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V) :
    IsTwoBlockDCompatible D u v I J ↔
      IsBlockDCompatible D BlockOrder.twoBlock
        (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ I) (fun _ ↦ J) := by
  rw [isTwoBlockDCompatible_iff, isBlockDCompatible_iff]
  constructor
  · intro h x x' y y' hx hy P Q
    have hx' := srcBlockLt_twoBlock_iff.mp hx
    have hy' := srcBlockLt_twoBlock_iff.mp hy
    let P' : ArrowWalk D.AdjHom _ _ :=
      castWalk (srcVertex_twoBlock_eq u J x) (tgtVertex_twoBlock_eq I v y) P
    let Q' : ArrowWalk D.AdjHom _ _ :=
      castWalk (srcVertex_twoBlock_eq u J x') (tgtVertex_twoBlock_eq I v y') Q
    intro hdisj
    apply h hx' hy' P' Q'
    rwa [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
  · intro h x x' y y' hx hy P Q
    let x₀ := (twoBlockSrcEquiv q r).symm x
    let x₀' := (twoBlockSrcEquiv q r).symm x'
    let y₀ := (twoBlockSrcEquiv s p).symm y
    let y₀' := (twoBlockSrcEquiv s p).symm y'
    have hx₀ : srcBlockLt BlockOrder.twoBlock x₀ x₀' := by
      rw [srcBlockLt_twoBlock_iff]; simpa [x₀, x₀'] using hx
    have hy₀ : tgtBlockLt BlockOrder.twoBlock y₀' y₀ := by
      change srcBlockLt BlockOrder.twoBlock y₀' y₀
      rw [srcBlockLt_twoBlock_iff]; simpa [y₀, y₀'] using hy
    have hsx : Sum.elim J u x = srcVertex (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ J) x₀ := by
      rw [srcVertex_twoBlock_eq]; simp [x₀]
    have hty : Sum.elim v I y = tgtVertex (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ v) y₀ := by
      rw [tgtVertex_twoBlock_eq]; simp [y₀]
    have hsx' : Sum.elim J u x' = srcVertex (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ J) x₀' := by
      rw [srcVertex_twoBlock_eq]; simp [x₀']
    have hty' : Sum.elim v I y' = tgtVertex (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ v) y₀' := by
      rw [tgtVertex_twoBlock_eq]; simp [y₀']
    intro hdisj
    apply h hx₀ hy₀ (castWalk hsx hty P) (castWalk hsx' hty' Q)
    rwa [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]

/-- Equivalence between `IsTwoBlockDSeparated` and `IsBlockDSeparated` at `m = 1, n = 1`. -/
theorem isTwoBlockDSeparated_iff_isBlockDSeparated (D : _root_.Digraph V)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V) :
    IsTwoBlockDSeparated D u v I J ↔
      IsBlockDSeparated D (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
        (fun _ : Fin 1 ↦ I) (fun _ : Fin 1 ↦ J) := by
  rw [isTwoBlockDSeparated_iff, isBlockDSeparated_iff]
  constructor
  · intro h
    refine ⟨fun k k' hne ↦ (hne (Subsingleton.elim k k')).elim,
      fun l l' hne ↦ (hne (Subsingleton.elim l l')).elim,
      fun _ i a _ b j P Q ↦ h i a b j P Q⟩
  · intro h i a b j P Q
    exact h.2.2 0 i a 0 b j P Q

end TwoBlockCompatAndSep

/-! ### 2. Two-Block Path Families, Consecutiveness, and Parity Generating Functions -/

section TwoBlockFamily

variable {V : Type*} {r s p q : ℕ}

/-- Four parity classes of `(u → I, J → v)` path counts in Section 4.1 (lines 663–664). -/
inductive TwoBlockParity : Type
  /-- Both `u → I` and `J → v` have even path counts (`{}_e^e P_0`). -/
  | ee
  /-- Both `u → I` and `J → v` have odd path counts (`{}_o^o P_0`). -/
  | oo
  /-- Odd `u → I` and even `J → v` path counts (`{}_o^e P_0`, line 664). -/
  | oe
  /-- Even `u → I` and odd `J → v` path counts (`{}_e^o P_0`, line 664). -/
  | eo
  deriving DecidableEq, Repr

/-- Parity predicate on `(nu, nv)` corresponding to `TwoBlockParity` (lines 663–664). -/
def TwoBlockParity.matches (κ : TwoBlockParity) (nu nv : ℕ) : Prop :=
  match κ with
  | .ee => Even nu ∧ Even nv
  | .oo => Odd nu ∧ Odd nv
  | .oe => Odd nu ∧ Even nv
  | .eo => Even nu ∧ Odd nv

@[simp] theorem TwoBlockParity.matches_ee (nu nv : ℕ) :
    TwoBlockParity.ee.matches nu nv ↔ Even nu ∧ Even nv := Iff.rfl
@[simp] theorem TwoBlockParity.matches_oo (nu nv : ℕ) :
    TwoBlockParity.oo.matches nu nv ↔ Odd nu ∧ Odd nv := Iff.rfl
@[simp] theorem TwoBlockParity.matches_oe (nu nv : ℕ) :
    TwoBlockParity.oe.matches nu nv ↔ Odd nu ∧ Even nv := Iff.rfl
@[simp] theorem TwoBlockParity.matches_eo (nu nv : ℕ) :
    TwoBlockParity.eo.matches nu nv ↔ Even nu ∧ Odd nv := Iff.rfl

/-- Non-intersecting path family from `J ⊕ u` to `v ⊕ I` without `J → I` paths (Section 4.1). -/
structure TwoBlockPathFamily (D : _root_.Digraph V) (u : Fin r → V) (v : Fin s → V)
    (I : Fin p → V) (J : Fin q → V) where
  /-- Target assignment for each `u i`: `Sum.inl a` (`I a`) or `Sum.inr j` (`v j`). -/
  endU : Fin r → Fin p ⊕ Fin s
  /-- Source assignment for each `v j`: `Sum.inl b` (`J b`) or `Sum.inr i` (`u i`). -/
  startV : Fin s → Fin q ⊕ Fin r
  /-- Matching reciprocity between `u` and `v`. -/
  match_iff : ∀ i j, endU i = .inr j ↔ startV j = .inr i
  /-- Directed walk starting at `u i`. -/
  walkU : ∀ i : Fin r, ArrowWalk D.AdjHom (u i) ((endU i).elim I v)
  /-- Directed walk ending at `v j`. -/
  walkV : ∀ j : Fin s, ArrowWalk D.AdjHom ((startV j).elim J u) (v j)
  /-- Shared walk equality whenever `u i` is matched with `v j`. -/
  walk_match : ∀ i j, endU i = .inr j → HEq (walkU i) (walkV j)
  /-- Pairwise vertex-disjointness among `u`-walks. -/
  disjoint_walkU : Pairwise fun i₁ i₂ ↦ AreVertexDisjoint (walkU i₁) (walkU i₂)
  /-- Pairwise vertex-disjointness among `v`-walks. -/
  disjoint_walkV : Pairwise fun j₁ j₂ ↦ AreVertexDisjoint (walkV j₁) (walkV j₂)
  /-- Vertex-disjointness between unmatched `u`-walks and `v`-walks. -/
  disjoint_walkU_walkV : ∀ i j, endU i ≠ .inr j → AreVertexDisjoint (walkU i) (walkV j)

section FamilyProps

variable {D : _root_.Digraph V} {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}

@[ext] theorem TwoBlockPathFamily.ext {P₁ P₂ : TwoBlockPathFamily D u v I J}
    (heU : P₁.endU = P₂.endU) (hsV : P₁.startV = P₂.startV)
    (hwU : HEq P₁.walkU P₂.walkU) (hwV : HEq P₁.walkV P₂.walkV) : P₁ = P₂ := by
  cases P₁; cases P₂; cases heU; cases hsV; cases hwU; cases hwV; rfl

/-- Multiplicative weight of a `TwoBlockPathFamily`. -/
def TwoBlockPathFamily.weight {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (P : TwoBlockPathFamily D u v I J) : R :=
  (∏ i : Fin r, pathWeight w (P.walkU i)) *
    ∏ j : Fin s, if (P.startV j).isLeft then pathWeight w (P.walkV j) else 1

theorem TwoBlockPathFamily.weight_def {R : Type*} [CommMonoid R] (w : ∀ x y, D.AdjHom x y → R)
    (P : TwoBlockPathFamily D u v I J) :
    P.weight w = (∏ i : Fin r, pathWeight w (P.walkU i)) *
      ∏ j : Fin s, if (P.startV j).isLeft then pathWeight w (P.walkV j) else 1 := by rfl

/-- Finiteness of `TwoBlockPathFamily` on a finite acyclic digraph. -/
theorem finite_twoBlockPathFamily [Finite V] (hD : D.IsAcyclic)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V) :
    Finite (TwoBlockPathFamily D u v I J) := by
  have hQ := D.isAcyclic_iff_quiverIsAcyclic.mp hD
  let W_U (eU : Fin r → Fin p ⊕ Fin s) :=
    ∀ i : Fin r, ArrowWalk D.AdjHom (u i) ((eU i).elim I v)
  let W_V (sV : Fin s → Fin q ⊕ Fin r) :=
    ∀ j : Fin s, ArrowWalk D.AdjHom ((sV j).elim J u) (v j)
  have hU (eU) : Finite (W_U eU) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hV (sV) : Finite (W_V sV) := @Pi.finite _ _ _ fun _ ↦ finite_arrowWalk_of_isAcyclic hQ _ _
  have hRaw : Finite (Σ eU, Σ sV, Σ _ : W_U eU, W_V sV) := @Finite.instSigma _ _ inferInstance
    fun eU ↦ @Finite.instSigma _ _ inferInstance fun sV ↦
      @Finite.instSigma _ _ (hU eU) fun _ ↦ hV sV
  refine @Finite.of_injective _ _ hRaw (fun P ↦ ⟨P.endU, P.startV, P.walkU, P.walkV⟩) ?_
  rintro ⟨eU₁, sV₁, _, wU₁, wV₁, _, _, _, _⟩ ⟨eU₂, sV₂, _, wU₂, wV₂, _, _, _, _⟩ h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
  obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h3)
  cases eq_of_heq h4; rfl

/-- Number of `u → I` paths in a `TwoBlockPathFamily`. -/
def TwoBlockPathFamily.unmatchedUCount (P : TwoBlockPathFamily D u v I J) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ (P.endU i).isLeft).card

theorem TwoBlockPathFamily.unmatchedUCount_def (P : TwoBlockPathFamily D u v I J) :
    P.unmatchedUCount = (Finset.univ.filter fun i : Fin r ↦ (P.endU i).isLeft).card := by rfl

/-- Number of `J → v` paths in a `TwoBlockPathFamily`. -/
def TwoBlockPathFamily.unmatchedVCount (P : TwoBlockPathFamily D u v I J) : ℕ :=
  (Finset.univ.filter fun j : Fin s ↦ (P.startV j).isLeft).card

theorem TwoBlockPathFamily.unmatchedVCount_def (P : TwoBlockPathFamily D u v I J) :
    P.unmatchedVCount = (Finset.univ.filter fun j : Fin s ↦ (P.startV j).isLeft).card := by rfl

/-- Predicate that a `TwoBlockPathFamily` belongs to parity class `κ`. -/
def TwoBlockPathFamily.hasParity (P : TwoBlockPathFamily D u v I J) (κ : TwoBlockParity) : Prop :=
  κ.matches P.unmatchedUCount P.unmatchedVCount

theorem TwoBlockPathFamily.hasParity_def (P : TwoBlockPathFamily D u v I J) (κ : TwoBlockParity) :
    P.hasParity κ = κ.matches P.unmatchedUCount P.unmatchedVCount := by rfl

@[simp] theorem TwoBlockPathFamily.hasParity_iff (P : TwoBlockPathFamily D u v I J)
    (κ : TwoBlockParity) : P.hasParity κ ↔ κ.matches P.unmatchedUCount P.unmatchedVCount :=
  Iff.rfl

/-- Consecutive `u → v` matching condition (Definition 4.2, line 660; Figure `cross.png`):
`u → v` matches pair a prefix of `u` consecutively with a suffix of `v`. -/
def TwoBlockPathFamily.IsConsecutive (P : TwoBlockPathFamily D u v I J) : Prop :=
  ∃ k ≤ min r s, ∀ (i : Fin r) (j : Fin s), P.endU i = .inr j ↔ i.1 < k ∧ j.1 = s - k + i.1

theorem TwoBlockPathFamily.isConsecutive_iff (P : TwoBlockPathFamily D u v I J) :
    P.IsConsecutive ↔
      ∃ k ≤ min r s, ∀ (i : Fin r) (j : Fin s),
        P.endU i = .inr j ↔ i.1 < k ∧ j.1 = s - k + i.1 := by rfl

/-- Under `IsTwoBlockDCompatible`, every `TwoBlockPathFamily` is automatically consecutive. -/
theorem TwoBlockPathFamily.isConsecutive_of_isTwoBlockDCompatible
    (hcomp : IsTwoBlockDCompatible D u v I J) (P : TwoBlockPathFamily D u v I J) :
    P.IsConsecutive := by
  have hcast {x x' : Fin q ⊕ Fin r} {y y' : Fin s ⊕ Fin p}
      (hx : twoBlockOrderLt x x') (hy : twoBlockOrderLt y' y)
      {s₁ t₁ s₂ t₂ : V} {p₁ : ArrowWalk D.AdjHom s₁ t₁} {p₂ : ArrowWalk D.AdjHom s₂ t₂}
      (hd : AreVertexDisjoint p₁ p₂) (hs₁ : s₁ = Sum.elim J u x) (ht₁ : t₁ = Sum.elim v I y)
      (hs₂ : s₂ = Sum.elim J u x') (ht₂ : t₂ = Sum.elim v I y') : False := by
    apply hcomp hx hy (castWalk hs₁ ht₁ p₁) (castWalk hs₂ ht₂ p₂)
    rwa [areVertexDisjoint_def, vertices_castWalk, vertices_castWalk, ← areVertexDisjoint_def]
  have h_injU {i₁ i₂ : Fin r} {j : Fin s} (h₁ : P.endU i₁ = .inr j) (h₂ : P.endU i₂ = .inr j) :
      i₁ = i₂ := by
    have hV₁ := (P.match_iff i₁ j).mp h₁
    have hV₂ := (P.match_iff i₂ j).mp h₂
    exact Sum.inr.inj (hV₁.symm.trans hV₂)
  have h_noCrossU {i₁ i₂ : Fin r} {j₁ j₂ : Fin s} (hi : i₁ < i₂)
      (h₁ : P.endU i₁ = .inr j₁) (h₂ : P.endU i₂ = .inr j₂) : j₁ < j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hlt
    · exact (hi.ne (h_injU h₁ h₂)).elim
    · exact (hcast (x := .inr i₁) (x' := .inr i₂) (y := .inl j₁) (y' := .inl j₂)
        (by simp [hi]) (by simp [hgt]) (P.disjoint_walkU hi.ne)
        rfl (by rw [h₁]; rfl) rfl (by rw [h₂]; rfl)).elim
  have h_noLeftI {i₀ i : Fin r} {a : Fin p} {j : Fin s} (hi : i₀ < i)
      (h₀ : P.endU i₀ = .inl a) (hj : P.endU i = .inr j) : False :=
    hcast (x := .inr i₀) (x' := .inr i) (y := .inr a) (y' := .inl j)
      (by simp [hi]) (by simp) (P.disjoint_walkU hi.ne)
      rfl (by rw [h₀]; rfl) rfl (by rw [hj]; rfl)
  have h_rightV {i : Fin r} {j j' : Fin s} (h : P.endU i = .inr j) (hj : j < j') :
      ∃ i'' : Fin r, P.startV j' = .inr i'' ∧ i < i'' := by
    have hVj : P.startV j = .inr i := (P.match_iff i j).mp h
    rcases hVj' : P.startV j' with b' | i''
    · exfalso
      exact hcast (x := .inl b') (x' := .inr i) (y := .inl j') (y' := .inl j)
        (by simp) (by simp [hj]) (P.disjoint_walkV hj.ne')
        (by rw [hVj']) rfl (by rw [hVj]) rfl
    · refine ⟨i'', rfl, ?_⟩
      rcases lt_trichotomy i'' i with hlt | rfl | hgt
      · exfalso
        exact hcast (x := .inr i'') (x' := .inr i) (y := .inl j') (y' := .inl j)
          (by simp [hlt]) (by simp [hj]) (P.disjoint_walkV hj.ne')
          (by rw [hVj']) rfl (by rw [hVj]) rfl
      · exfalso
        have hUi := (P.match_iff i'' j').mpr hVj'
        rw [h] at hUi
        exact hj.ne (Sum.inr.inj hUi)
      · exact hgt
  have h_leftU {i' i : Fin r} {j : Fin s} (h : P.endU i = .inr j) (hi : i' < i) :
      ∃ j'' : Fin s, P.endU i' = .inr j'' ∧ j'' < j := by
    rcases hUi' : P.endU i' with a' | j''
    · exact (h_noLeftI hi hUi' h).elim
    · exact ⟨j'', rfl, h_noCrossU hi hUi' h⟩
  have stepR {i : Fin r} {j : Fin s} (h : P.endU i = .inr j) (hi : i.1 + 1 < r)
      (hj : j.1 + 1 < s) : P.endU ⟨i.1 + 1, hi⟩ = .inr ⟨j.1 + 1, hj⟩ := by
    let i' : Fin r := ⟨i.1 + 1, hi⟩
    let j' : Fin s := ⟨j.1 + 1, hj⟩
    obtain ⟨i'', hVj', hii''⟩ := h_rightV (j' := j') h (Fin.lt_def.mpr (by dsimp [j']; omega))
    have hUi'' : P.endU i'' = .inr j' := (P.match_iff i'' j').mpr hVj'
    have hi'le : i' ≤ i'' := Fin.le_def.mpr (by have : i.1 < i''.1 := hii''; simp only [i']; omega)
    rcases eq_or_lt_of_le hi'le with rfl | hlt
    · exact hUi''
    · rcases hUi' : P.endU i' with a' | j''
      · exact (h_noLeftI hlt hUi' hUi'').elim
      · have hj1 := h_noCrossU (Fin.lt_def.mpr (by simp [i'])) h hUi'
        have hj2 := h_noCrossU hlt hUi' hUi''
        have hj1' : j.1 < j''.1 := hj1
        have hj2' : j''.1 < j'.1 := hj2
        simp only [j'] at hj2'
        omega
  have stepL {i : Fin r} {j : Fin s} (h : P.endU i = .inr j) (hi : 0 < i.1) (hj : 0 < j.1) :
      P.endU ⟨i.1 - 1, by omega⟩ = .inr ⟨j.1 - 1, by omega⟩ := by
    let i' : Fin r := ⟨i.1 - 1, by omega⟩
    let j' : Fin s := ⟨j.1 - 1, by omega⟩
    obtain ⟨j'', hUi', hj''⟩ := h_leftU (i' := i') h (Fin.lt_def.mpr (by dsimp [i']; omega))
    have hj''le : j'' ≤ j' := Fin.le_def.mpr (by
      have : j''.1 < j.1 := hj''; simp only [j']; omega)
    rcases eq_or_lt_of_le hj''le with rfl | hlt
    · exact hUi'
    · exfalso
      obtain ⟨i'', hVj', hi'i''⟩ := h_rightV hUi' hlt
      have hUi'' : P.endU i'' = .inr j' := (P.match_iff i'' j').mpr hVj'
      have hile : i ≤ i'' := Fin.le_def.mpr (by
        have : i'.1 < i''.1 := hi'i''; simp only [i'] at this; omega)
      rcases eq_or_lt_of_le hile with rfl | hilt
      · rw [h] at hUi''
        exact (Fin.lt_def.mpr (by simp only [j']; omega)).ne' (Sum.inr.inj hUi'')
      · have hj_lt := h_noCrossU hilt h hUi''
        have : j.1 < j'.1 := hj_lt
        simp only [j'] at this
        omega
  by_cases hex : ∃ (i₀ : Fin r) (j₀ : Fin s), P.endU i₀ = .inr j₀
  · obtain ⟨i₀, j₀, h₀⟩ := hex
    have hi₀_lt : i₀.1 < r := i₀.isLt
    have hj₀_lt : j₀.1 < s := j₀.isLt
    have hR : ∀ t : ℕ, j₀.1 + t < s →
        ∃ (hi : i₀.1 + t < r) (hj : j₀.1 + t < s),
          P.endU ⟨i₀.1 + t, hi⟩ = .inr ⟨j₀.1 + t, hj⟩ := by
      intro t
      induction t with
      | zero => intro _; exact ⟨i₀.isLt, j₀.isLt, by simpa using h₀⟩
      | succ t ih =>
        intro ht
        obtain ⟨hi, hj, hstep⟩ := ih (by omega)
        obtain ⟨i'', _, hii''⟩ :=
          h_rightV (j' := ⟨j₀.1 + (t + 1), ht⟩) hstep (Fin.lt_def.mpr (by dsimp; omega))
        have hi_next : i₀.1 + (t + 1) < r := by
          have : i₀.1 + t < i''.1 := hii''
          have := i''.isLt
          omega
        exact ⟨hi_next, ht, stepR hstep hi_next ht⟩
    have hL : ∀ t : ℕ, t ≤ i₀.1 →
        ∃ (hi : i₀.1 - t < r) (hj : t ≤ j₀.1),
          P.endU ⟨i₀.1 - t, hi⟩ = .inr ⟨j₀.1 - t, by omega⟩ := by
      intro t
      induction t with
      | zero => intro _; exact ⟨i₀.isLt, Nat.zero_le _, by simpa using h₀⟩
      | succ t ih =>
        intro ht
        obtain ⟨hi, hj, hstep⟩ := ih (by omega)
        obtain ⟨j'', _, hj''⟩ :=
          h_leftU (i' := ⟨i₀.1 - (t + 1), by omega⟩) hstep (Fin.lt_def.mpr (by dsimp; omega))
        have hj''_val : j''.1 < j₀.1 - t := hj''
        have hj_next : t + 1 ≤ j₀.1 := by omega
        have hj_pos : 0 < (⟨j₀.1 - t, by omega⟩ : Fin s).1 := by dsimp; omega
        have hst := stepL hstep (by dsimp; omega) hj_pos
        have hi_eq : (⟨i₀.1 - t - 1, by omega⟩ : Fin r) = ⟨i₀.1 - (t + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj_eq : (⟨j₀.1 - t - 1, by omega⟩ : Fin s) = ⟨j₀.1 - (t + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq, hj_eq] at hst
        exact ⟨by omega, hj_next, hst⟩
    let k := i₀.1 + (s - j₀.1)
    have hk_r : k ≤ r := by
      obtain ⟨hi, _, _⟩ := hR (s - 1 - j₀.1) (by omega)
      omega
    have hk_s : k ≤ s := by
      obtain ⟨_, hj, _⟩ := hL i₀.1 le_rfl
      omega
    have hfwd (i : Fin r) (j : Fin s) (hi : i.1 < k) (hj : j.1 = s - k + i.1) :
        P.endU i = .inr j := by
      have hi₀j₀ : i₀.1 ≤ j₀.1 := by omega
      by_cases hil : i.1 ≤ i₀.1
      · obtain ⟨_, _, heq⟩ := hL (i₀.1 - i.1) (by omega)
        have h1 : (⟨i₀.1 - (i₀.1 - i.1), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
        have h2 : (⟨j₀.1 - (i₀.1 - i.1), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
        rwa [← h1, ← h2]
      · obtain ⟨_, _, heq⟩ := hR (i.1 - i₀.1) (by omega)
        have h1 : (⟨i₀.1 + (i.1 - i₀.1), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
        have h2 : (⟨j₀.1 + (i.1 - i₀.1), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
        rwa [← h1, ← h2]
    refine ⟨k, le_min hk_r hk_s, fun i j ↦ ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ hfwd i j hi hj⟩⟩
    have hi_lt : i.1 < k := by
      by_contra hnot
      have hle : k ≤ i.1 := not_lt.mp hnot
      have hk_pos : 0 < k := by omega
      let i' : Fin r := ⟨k - 1, by omega⟩
      have hii' : i' < i := Fin.lt_def.mpr (by simp only [i']; omega)
      have h' := hfwd i' ⟨s - 1, by omega⟩ (by simp only [i']; omega) (by simp only [i']; omega)
      have hcross : (⟨s - 1, by omega⟩ : Fin s) < j := h_noCrossU hii' h' h
      have hval : s - 1 < j.1 := hcross
      omega
    refine ⟨hi_lt, ?_⟩
    have h' := hfwd i ⟨s - k + i.1, by omega⟩ hi_lt rfl
    rw [h] at h'
    exact congrArg Fin.val (Sum.inr.inj h')
  · push Not at hex
    refine ⟨0, Nat.zero_le _, fun i j ↦ ⟨fun h ↦ (hex i j h).elim, fun ⟨hi, _⟩ ↦ by omega⟩⟩

/-- Parity conservation in any `TwoBlockPathFamily`:
`unmatchedUCount + s = unmatchedVCount + r`. -/
theorem TwoBlockPathFamily.unmatchedUCount_add_eq_unmatchedVCount_add
    (P : TwoBlockPathFamily D u v I J) :
    P.unmatchedUCount + s = P.unmatchedVCount + r := by
  let mU := Finset.univ.filter fun i : Fin r ↦ (P.endU i).isRight
  let mV := Finset.univ.filter fun j : Fin s ↦ (P.startV j).isRight
  let E := Finset.univ.filter fun x : Fin r × Fin s ↦ P.endU x.1 = .inr x.2
  have hsumU : P.unmatchedUCount + mU.card = r := by
    rw [TwoBlockPathFamily.unmatchedUCount, show mU = Finset.univ.filter
      (fun i : Fin r ↦ ¬ (P.endU i).isLeft) by ext i; simp [mU, Sum.isRight_iff]]
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r))) (fun i ↦ (P.endU i).isLeft)
  have hsumV : P.unmatchedVCount + mV.card = s := by
    rw [TwoBlockPathFamily.unmatchedVCount, show mV = Finset.univ.filter
      (fun j : Fin s ↦ ¬ (P.startV j).isLeft) by ext j; simp [mV, Sum.isRight_iff]]
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s))) (fun j ↦ (P.startV j).isLeft)
  have hmU : E.card = mU.card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun i hi ↦ ?_)
    · have hp := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩
    · have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rw [heq, h2] at h1
      exact Prod.ext heq (Sum.inr.inj h1).symm
    · rcases hU : P.endU i with a | j
      · have := (Finset.mem_filter.mp hi).2; simp [hU] at this
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩
  have hmV : E.card = mV.card := by
    refine Finset.card_bij (fun x _ ↦ x.2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun j hj ↦ ?_)
    · have hp := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(P.match_iff x.1 x.2).mp hp]⟩
    · have h1 := (P.match_iff x₁.1 x₁.2).mp (Finset.mem_filter.mp hx₁).2
      have h2 := (P.match_iff x₂.1 x₂.2).mp (Finset.mem_filter.mp hx₂).2
      rw [heq, h2] at h1
      exact Prod.ext (Sum.inr.inj h1).symm heq
    · rcases hV : P.startV j with b | i
      · have := (Finset.mem_filter.mp hj).2; simp [hV] at this
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.match_iff i j).mpr hV⟩, rfl⟩
  omega

/-- When `Even (r + s)`, `unmatchedUCount` and `unmatchedVCount` have equal parity. -/
theorem TwoBlockPathFamily.even_unmatchedU_iff_of_even (P : TwoBlockPathFamily D u v I J)
    (heven : Even (r + s)) : Even P.unmatchedUCount ↔ Even P.unmatchedVCount := by
  have h := P.unmatchedUCount_add_eq_unmatchedVCount_add
  simp only [Nat.even_iff] at heven ⊢
  constructor <;> intro h' <;> omega

/-- When `Odd (r + s)`, `unmatchedUCount` and `unmatchedVCount` have opposite parity. -/
theorem TwoBlockPathFamily.odd_unmatchedU_iff_of_odd (P : TwoBlockPathFamily D u v I J)
    (hodd : Odd (r + s)) : Odd P.unmatchedUCount ↔ Even P.unmatchedVCount := by
  have h := P.unmatchedUCount_add_eq_unmatchedVCount_add
  simp only [Nat.odd_iff] at hodd ⊢
  simp only [Nat.even_iff]
  constructor <;> intro h' <;> omega

/-- Generating function of consecutive non-intersecting two-block path families in parity class `κ`
(Section 4.1, lines 659–664). -/
noncomputable def twoBlockParityGF [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)
    (κ : TwoBlockParity) : R :=
  have := finite_twoBlockPathFamily hD u v I J
  @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (TwoBlockPathFamily D u v I J)))
    fun P ↦ @ite _ (P.IsConsecutive ∧ P.hasParity κ) (Classical.propDecidable _) (P.weight w) 0

theorem twoBlockParityGF_def [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)
    (κ : TwoBlockParity) :
    twoBlockParityGF hD w u v I J κ =
      (have := finite_twoBlockPathFamily hD u v I J;
        @Finset.sum _ R _ (@Finset.univ _ (Fintype.ofFinite (TwoBlockPathFamily D u v I J)))
          fun P ↦ @ite _ (P.IsConsecutive ∧ P.hasParity κ)
            (Classical.propDecidable _) (P.weight w) 0) := by rfl

/-- Evaluation of `twoBlockParityGF` as a filtered sum under any `Fintype` and `DecidablePred`. -/
theorem twoBlockParityGF_eq_sum_filter [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)
    (κ : TwoBlockParity) [Fintype (TwoBlockPathFamily D u v I J)]
    (pred : TwoBlockPathFamily D u v I J → Prop) [DecidablePred pred]
    (hpred : ∀ P, pred P ↔ P.IsConsecutive ∧ P.hasParity κ) :
    twoBlockParityGF hD w u v I J κ =
      ∑ P : TwoBlockPathFamily D u v I J with pred P, P.weight w := by
  rw [twoBlockParityGF_def, Finset.sum_filter]
  dsimp only
  refine Finset.sum_congr (by congr! 1) fun P _ ↦ ?_
  by_cases h : pred P
  · simp only [h, ↓reduceIte]; split_ifs with hp
    · rfl
    · exact (hp ((hpred P).mp h)).elim
  · simp only [h, ↓reduceIte]; split_ifs with hp
    · exact (h ((hpred P).mpr hp)).elim
    · rfl

/-- Under `IsTwoBlockDCompatible`, `twoBlockParityGF` sums `P.weight w` over all
`P : TwoBlockPathFamily D u v I J` with `P.hasParity κ`. -/
theorem twoBlockParityGF_eq_sum_of_isTwoBlockDCompatible [Finite V] {D : _root_.Digraph V}
    (hD : D.IsAcyclic) {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V}
    (hcomp : IsTwoBlockDCompatible D u v I J) (κ : TwoBlockParity)
    [Fintype (TwoBlockPathFamily D u v I J)]
    [DecidablePred fun P : TwoBlockPathFamily D u v I J ↦ P.hasParity κ] :
    twoBlockParityGF hD w u v I J κ =
      ∑ P : TwoBlockPathFamily D u v I J with P.hasParity κ, P.weight w :=
  twoBlockParityGF_eq_sum_filter hD w u v I J κ (fun P ↦ P.hasParity κ) fun P ↦
    ⟨fun h ↦ ⟨P.isConsecutive_of_isTwoBlockDCompatible hcomp, h⟩, fun h ↦ h.2⟩

private lemma twoBlockParityGF_eq_zero_of_forall_not [Finite V] {D : _root_.Digraph V}
    (hD : D.IsAcyclic) {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    {u : Fin r → V} {v : Fin s → V} {I : Fin p → V} {J : Fin q → V} {κ : TwoBlockParity}
    (habs : ∀ P : TwoBlockPathFamily D u v I J, P.IsConsecutive → P.hasParity κ → False) :
    twoBlockParityGF hD w u v I J κ = 0 := by
  classical
  let _ : Fintype (TwoBlockPathFamily D u v I J) :=
    @Fintype.ofFinite _ (finite_twoBlockPathFamily hD u v I J)
  rw [twoBlockParityGF_def]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  split_ifs with h
  · exact (habs P h.1 h.2).elim
  · rfl

/-- When `Even (r + s)`, there are no `.oe` two-block path families (`twoBlockParityGF = 0`). -/
theorem twoBlockParityGF_eq_zero_of_even_oe [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)
    (heven : Even (r + s)) : twoBlockParityGF hD w u v I J .oe = 0 :=
  twoBlockParityGF_eq_zero_of_forall_not hD w fun P _ ⟨hodd, hev⟩ ↦
    Nat.not_odd_iff_even.mpr ((P.even_unmatchedU_iff_of_even heven).mpr hev) hodd

/-- When `Even (r + s)`, there are no `.eo` two-block path families (`twoBlockParityGF = 0`). -/
theorem twoBlockParityGF_eq_zero_of_even_eo [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)
    (heven : Even (r + s)) : twoBlockParityGF hD w u v I J .eo = 0 :=
  twoBlockParityGF_eq_zero_of_forall_not hD w fun P _ ⟨hev, hodd⟩ ↦
    Nat.not_odd_iff_even.mpr ((P.even_unmatchedU_iff_of_even heven).mp hev) hodd

/-- When `Odd (r + s)`, there are no `.ee` two-block path families (`twoBlockParityGF = 0`). -/
theorem twoBlockParityGF_eq_zero_of_odd_ee [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)
    (hodd : Odd (r + s)) : twoBlockParityGF hD w u v I J .ee = 0 :=
  twoBlockParityGF_eq_zero_of_forall_not hD w fun P _ ⟨heU, heV⟩ ↦
    Nat.not_odd_iff_even.mpr heU ((P.odd_unmatchedU_iff_of_odd hodd).mpr heV)

/-- When `Odd (r + s)`, there are no `.oo` two-block path families (`twoBlockParityGF = 0`). -/
theorem twoBlockParityGF_eq_zero_of_odd_oo [Finite V] {D : _root_.Digraph V} (hD : D.IsAcyclic)
    {R : Type*} [CommRing R] (w : ∀ x y, D.AdjHom x y → R)
    (u : Fin r → V) (v : Fin s → V) (I : Fin p → V) (J : Fin q → V)
    (hodd : Odd (r + s)) : twoBlockParityGF hD w u v I J .oo = 0 :=
  twoBlockParityGF_eq_zero_of_forall_not hD w fun P _ ⟨hoU, hoV⟩ ↦
    Nat.not_odd_iff_even.mpr ((P.odd_unmatchedU_iff_of_odd hodd).mp hoU) hoV

end FamilyProps

end TwoBlockFamily

end PathPfaffians
end Papers.arxiv_2404_00281

