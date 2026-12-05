module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.DobsonClassification
public import Papers.arxiv_2411_07652.Extensions
public import Papers.arxiv_2411_07652.SylowAbelian

/-!
# Connected Wreath Block-Quotient Reductions (Section 4, Case 2)

This module formalizes Section 4 Case 2 (connected wreath block-quotient reductions: Definitions
4.12–4.16 and Lemmas 4.19–4.20) of Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1)
under standard Lean axioms. Finite counterexamples demonstrating the necessity of indexing `δ` by
`(K, W)` and left-multiplying by `haarLiftAutHom` (`lemma_4_19_fixed_relabeling_counterexample`
and `lemma_4_20_missing_mulAut_counterexample`) live in `ConnectedCounterexamples`.

## Main declarations

* `Papers.«arxiv-2411.07652».blockQuotientDigraph`,
  `Papers.«arxiv-2411.07652».blockQuotientGraph`
* `Papers.«arxiv-2411.07652».IsCosetExtension`,
  `Papers.«arxiv-2411.07652».IsHaarCosetExtension`,
  `Papers.«arxiv-2411.07652».liftHaarCosetPerm`,
  `Papers.«arxiv-2411.07652».isHaarCosetExtension_liftHaarCosetPerm`,
  `Papers.«arxiv-2411.07652».liftHaarCosetPerm_one`,
  `Papers.«arxiv-2411.07652».liftHaarCosetPerm_apply_zero_one`,
  `Papers.«arxiv-2411.07652».liftHaarCosetPerm_apply_zero_one_mem_part0`
* `Papers.«arxiv-2411.07652».lexiPartition`,
  `Papers.«arxiv-2411.07652».isBlockSystem_lexiPartition`
* `Papers.«arxiv-2411.07652».IsReducibleGraph`,
  `Papers.«arxiv-2411.07652».IsIrreducibleGraph`
* `Papers.«arxiv-2411.07652».case2_twinQuotient_iso_of_haarGraph_iso`
* `Papers.«arxiv-2411.07652».IsCase2RelabelingFamily`,
  `Papers.«arxiv-2411.07652».exists_isCase2RelabelingFamily`,
  `Papers.«arxiv-2411.07652».case2SolvingSet`,
  `Papers.«arxiv-2411.07652».case2_solvingSet_of_quotient_solvingSet`
* `Papers.«arxiv-2411.07652».case2SylowSolvingSet`,
  `Papers.«arxiv-2411.07652».case2_sylow_solvingSet_of_quotient_solvingSet`,
  `Papers.«arxiv-2411.07652».case2_sylow_isABCIExtensionHaarGraph`,
  `Papers.«arxiv-2411.07652».case2_sylow_isABCIGraph_of_quotient`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Definitions 4.12–4.16 (L924–962):
    `blockQuotientDigraph`, `blockQuotientGraph`, `IsCosetExtension`, `IsHaarCosetExtension`,
    `lexiPartition`, `isBlockSystem_lexiPartition`, `IsReducibleGraph`, `IsIrreducibleGraph`.
  * Section 4, Lemma 4.19 (`\label{action unfaithful 1}`, L993–1000):
    `case2_twinQuotient_iso_of_haarGraph_iso`, `IsCase2RelabelingFamily`,
    `exists_isCase2RelabelingFamily`, `case2SolvingSet`, `case2_solvingSet_of_quotient_solvingSet`.
  * Section 4, Lemma 4.20 (`\label{action unfaithful 3}`, L1006–1008):
    `case2SylowSolvingSet`, `case2_sylow_solvingSet_of_quotient_solvingSet`,
    `case2_sylow_isABCIExtensionHaarGraph`, `case2_sylow_isABCIGraph_of_quotient`.
-/

public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### 1. Block Quotients, Coset Extensions, Lexi-Partitions, and Reducibility -/

section Case2Definitions

/-- The block quotient digraph `Γ / B` of a digraph `Γ` with respect to a family `B : Set (Set V)`
of vertex subsets. -/
@[expose] def blockQuotientDigraph {V : Type*} (Γ : Digraph V) (B : Set (Set V)) : Digraph B where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, Γ.Adj u v

/-- Definitional unfolding of `blockQuotientDigraph`. -/
lemma blockQuotientDigraph_def {V : Type*} (Γ : Digraph V) (B : Set (Set V)) :
    (blockQuotientDigraph Γ B).Adj =
      fun C₁ C₂ ↦ C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, Γ.Adj u v := rfl

/-- Adjacency characterization for `blockQuotientDigraph`. -/
@[simp, grind =]
theorem blockQuotientDigraph_adj {V : Type*} (Γ : Digraph V) (B : Set (Set V)) (C₁ C₂ : B) :
    (blockQuotientDigraph Γ B).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, Γ.Adj u v := Iff.rfl

/-- The block quotient simple graph `Γ / B` of a simple graph `Γ` with respect to
`B : Set (Set V)`. -/
@[expose] def blockQuotientGraph {V : Type*} (Γ : SimpleGraph V) (B : Set (Set V)) :
    SimpleGraph B where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, Γ.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `blockQuotientGraph`. -/
lemma blockQuotientGraph_def {V : Type*} (Γ : SimpleGraph V) (B : Set (Set V)) :
    (blockQuotientGraph Γ B).Adj =
      fun C₁ C₂ ↦ C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, Γ.Adj u v := rfl

/-- Adjacency characterization for `blockQuotientGraph`. -/
@[simp, grind =]
theorem blockQuotientGraph_adj {V : Type*} (Γ : SimpleGraph V) (B : Set (Set V)) (C₁ C₂ : B) :
    (blockQuotientGraph Γ B).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, Γ.Adj u v := Iff.rfl

/-- A map `φG : G → G` is a coset extension of `φ : (G ⧸ C) → (G ⧸ C)` to `G` if
`QuotientGroup.mk' C (φG g) = φ (QuotientGroup.mk' C g)` for every `g : G`. -/
@[expose] def IsCosetExtension {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (φ : (G ⧸ C) → (G ⧸ C)) (φG : G → G) : Prop :=
  ∀ g : G, QuotientGroup.mk' C (φG g) = φ (QuotientGroup.mk' C g)

/-- Definitional unfolding of `IsCosetExtension`. -/
lemma isCosetExtension_def {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (φ : (G ⧸ C) → (G ⧸ C)) (φG : G → G) :
    IsCosetExtension C φ φG =
      ∀ g : G, QuotientGroup.mk' C (φG g) = φ (QuotientGroup.mk' C g) := rfl

/-- A permutation `tA : Equiv.Perm (ZMod 2 × A)` is a Haar coset extension of
`t : Equiv.Perm (ZMod 2 × (A ⧸ C))` to `ZMod 2 × A` if `tA` descends to `t` modulo `C`. -/
@[expose] def IsHaarCosetExtension {A : Type*} [CommGroup A] (C : Subgroup A)
    (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) (tA : Equiv.Perm (ZMod 2 × A)) : Prop :=
  ∀ (i : ZMod 2) (a : A),
    ((tA (i, a)).1, QuotientGroup.mk' C (tA (i, a)).2) = t (i, QuotientGroup.mk' C a)

/-- Definitional unfolding of `IsHaarCosetExtension`. -/
lemma isHaarCosetExtension_def {A : Type*} [CommGroup A] (C : Subgroup A)
    (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) (tA : Equiv.Perm (ZMod 2 × A)) :
    IsHaarCosetExtension C t tA =
      ∀ (i : ZMod 2) (a : A),
        ((tA (i, a)).1, QuotientGroup.mk' C (tA (i, a)).2) = t (i, QuotientGroup.mk' C a) := rfl

private noncomputable def case2PointedCosetRep {G : Type*} [Group G] (H : Subgroup G)
    (q : G ⧸ H) : G :=
  by classical exact if q = QuotientGroup.mk (s := H) 1 then 1 else Quotient.out q

private lemma case2PointedCosetRep_one {G : Type*} [Group G] (H : Subgroup G) :
    case2PointedCosetRep H (QuotientGroup.mk (s := H) 1) = 1 := by
  classical simp [case2PointedCosetRep]

private lemma mk_case2PointedCosetRep {G : Type*} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    QuotientGroup.mk (s := H) (case2PointedCosetRep H q) = q := by
  classical
  dsimp [case2PointedCosetRep]; split_ifs with hq
  · exact hq.symm
  · exact Quotient.out_eq q

private noncomputable def case2PointedCosetProdEquiv {G : Type*} [Group G] (H : Subgroup G) :
    G ≃ (G ⧸ H) × H where
  toFun g :=
    (QuotientGroup.mk g,
      ⟨(case2PointedCosetRep H (QuotientGroup.mk (s := H) g))⁻¹ * g,
        QuotientGroup.eq.mp (mk_case2PointedCosetRep H (QuotientGroup.mk (s := H) g))⟩)
  invFun p := case2PointedCosetRep H p.1 * p.2.1
  left_inv g := mul_inv_cancel_left _ g
  right_inv := fun ⟨q, h⟩ ↦ by
    have hq : QuotientGroup.mk (s := H) (case2PointedCosetRep H q * h.1) = q := by
      have hrel : (case2PointedCosetRep H q * h.1)⁻¹ * case2PointedCosetRep H q ∈ H := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact H.inv_mem h.2
      exact (QuotientGroup.eq.mpr hrel).trans (mk_case2PointedCosetRep H q)
    refine Prod.ext hq (Subtype.ext ?_); dsimp only; rw [hq, inv_mul_cancel_left]

private lemma case2PointedCosetProdEquiv_one {G : Type*} [Group G] (H : Subgroup G) :
    case2PointedCosetProdEquiv H 1 = (QuotientGroup.mk (s := H) 1, 1) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (case2PointedCosetRep H (QuotientGroup.mk (s := H) 1))⁻¹ * 1 = 1
  rw [case2PointedCosetRep_one, inv_one, mul_one]

/-- Pointed coset-extension lift `liftHaarCosetPerm C t : Equiv.Perm (ZMod 2 × A)` of a permutation
`t : Equiv.Perm (ZMod 2 × (A ⧸ C))`, preserving the basepoint `(0, 1)` whenever `t` does. -/
noncomputable def liftHaarCosetPerm {A : Type*} [CommGroup A] (C : Subgroup A)
    (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) : Equiv.Perm (ZMod 2 × A) :=
  let e : ZMod 2 × A ≃ (ZMod 2 × (A ⧸ C)) × C :=
    { toFun := fun p ↦
        ((p.1, (case2PointedCosetProdEquiv C p.2).1), (case2PointedCosetProdEquiv C p.2).2)
      invFun := fun q ↦ (q.1.1, (case2PointedCosetProdEquiv C).symm (q.1.2, q.2))
      left_inv := fun ⟨_, a⟩ ↦ Prod.ext rfl ((case2PointedCosetProdEquiv C).symm_apply_apply a)
      right_inv := fun ⟨⟨_, q⟩, h⟩ ↦ by
        dsimp only
        rw [(case2PointedCosetProdEquiv C).apply_symm_apply (q, h)] }
  (e.trans (t.prodCongr (Equiv.refl C))).trans e.symm

/-- `liftHaarCosetPerm C t` is a Haar coset extension of `t`. -/
theorem isHaarCosetExtension_liftHaarCosetPerm {A : Type*} [CommGroup A] (C : Subgroup A)
    (t : Equiv.Perm (ZMod 2 × (A ⧸ C))) :
    IsHaarCosetExtension C t (liftHaarCosetPerm C t) := by
  intro i a; set q := t (i, QuotientGroup.mk' C a)
  change (q.1, QuotientGroup.mk' C
    ((case2PointedCosetProdEquiv C).symm (q.2, (case2PointedCosetProdEquiv C a).2))) = q
  exact Prod.ext rfl (congrArg Prod.fst ((case2PointedCosetProdEquiv C).apply_symm_apply
    (q.2, (case2PointedCosetProdEquiv C a).2)))

/-- `liftHaarCosetPerm C 1 = 1`. -/
@[simp]
theorem liftHaarCosetPerm_one {A : Type*} [CommGroup A] (C : Subgroup A) :
    liftHaarCosetPerm C (1 : Equiv.Perm (ZMod 2 × (A ⧸ C))) = 1 := by
  ext ⟨i, a⟩
  · rfl
  · exact (case2PointedCosetProdEquiv C).symm_apply_apply a

/-- `liftHaarCosetPerm C t` preserves the basepoint `(0, 1)` if `t (0, 1) = (0, 1)`. -/
theorem liftHaarCosetPerm_apply_zero_one {A : Type*} [CommGroup A] (C : Subgroup A)
    {t : Equiv.Perm (ZMod 2 × (A ⧸ C))} (ht : t (0, 1) = (0, 1)) :
    liftHaarCosetPerm C t (0, 1) = (0, 1) := by
  have h01 := case2PointedCosetProdEquiv_one C
  have h1 : (case2PointedCosetProdEquiv C 1).1 = 1 := congrArg Prod.fst h01
  have h2 : (case2PointedCosetProdEquiv C 1).2 = 1 := congrArg Prod.snd h01
  change ((t (0, (case2PointedCosetProdEquiv C 1).1)).1,
    (case2PointedCosetProdEquiv C).symm
      ((t (0, (case2PointedCosetProdEquiv C 1).1)).2, (case2PointedCosetProdEquiv C 1).2)) =
    (0, 1)
  rw [h1, h2, ht]
  refine Prod.ext rfl ?_
  change case2PointedCosetRep C (QuotientGroup.mk (s := C) 1) * (1 : A) = 1
  rw [case2PointedCosetRep_one, mul_one]

/-- `liftHaarCosetPerm C t` preserves the `haarPart 0` basepoint normalization condition of a
Haar solving set. -/
theorem liftHaarCosetPerm_apply_zero_one_mem_part0 {A : Type*} [CommGroup A] (C : Subgroup A)
    {t : Equiv.Perm (ZMod 2 × (A ⧸ C))}
    (ht : t (0, 1) ∈ haarPart (A ⧸ C) 0 → t (0, 1) = (0, 1))
    (h0 : liftHaarCosetPerm C t (0, 1) ∈ haarPart A 0) :
    liftHaarCosetPerm C t (0, 1) = (0, 1) := by
  have hext := isHaarCosetExtension_liftHaarCosetPerm C t 0 1
  exact liftHaarCosetPerm_apply_zero_one C (ht ((congrArg Prod.fst hext).symm.trans h0))

/-- The lexi-partition `{{x} × Set.univ | x : X}` of `X × Y`. -/
@[expose] def lexiPartition (X Y : Type*) : Set (Set (X × Y)) :=
  Set.range fun x : X ↦ ({x} : Set X) ×ˢ (Set.univ : Set Y)

/-- Definitional unfolding of `lexiPartition`. -/
lemma lexiPartition_def (X Y : Type*) :
    lexiPartition X Y = Set.range fun x : X ↦ ({x} : Set X) ×ˢ (Set.univ : Set Y) := rfl

/-- Membership in `lexiPartition X Y`. -/
@[simp, grind =]
theorem mem_lexiPartition_iff {X Y : Type*} {B : Set (X × Y)} :
    B ∈ lexiPartition X Y ↔ ∃ x : X, ({x} : Set X) ×ˢ (Set.univ : Set Y) = B := Iff.rfl

/-- Whenever `X` and `Y` are nonempty and `G` acts pretransitively on `X`, `lexiPartition X Y` is
a block system of `permWreathSubgroup G H`. -/
theorem isBlockSystem_lexiPartition {X Y : Type*} [Nonempty X] [Nonempty Y]
    (G : Subgroup (Equiv.Perm X)) (H : Subgroup (Equiv.Perm Y))
    [MulAction.IsPretransitive G X] :
    IsBlockSystem (permWreathSubgroup G H) (lexiPartition X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  let B₀ : Set (X × Y) := ({x₀} : Set X) ×ˢ (Set.univ : Set Y)
  have hsmul : ∀ (φ : permWreathSubgroup G H) (g : Equiv.Perm X) (h : X → Equiv.Perm Y),
      (∀ p : X × Y, φ.1 p = (g p.1, h p.1 p.2)) →
      φ • B₀ = ({g x₀} : Set X) ×ˢ (Set.univ : Set Y) := by
    intro φ g h hφ
    ext ⟨x, y⟩; constructor
    · rintro ⟨⟨x', y'⟩, ⟨hx', _⟩, hxy⟩
      have hx0 : x' = x₀ := hx'
      rw [hx0] at hxy
      have h1 : (g x₀, h x₀ y') = (x, y) := (hφ (x₀, y')).symm.trans hxy
      exact ⟨(congrArg Prod.fst h1).symm, trivial⟩
    · rintro ⟨hx, _⟩
      have hx' : x = g x₀ := hx
      rw [hx']
      refine ⟨(x₀, (h x₀).symm y), ⟨rfl, trivial⟩, ?_⟩
      change φ.1 (x₀, (h x₀).symm y) = (g x₀, y)
      rw [hφ]; exact Prod.ext rfl ((h x₀).apply_symm_apply y)
  refine ⟨B₀, ?_, ⟨(x₀, y₀), rfl, trivial⟩, ?_⟩
  · intro φ₁ φ₂ hne
    obtain ⟨g₁, h₁, _, _, hφ₁⟩ := φ₁.2; obtain ⟨g₂, h₂, _, _, hφ₂⟩ := φ₂.2
    rw [hsmul φ₁ g₁ h₁ hφ₁, hsmul φ₂ g₂ h₂ hφ₂] at hne ⊢
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    exact hne (by rw [(hx1 : x = g₁ x₀).symm.trans hx2])
  · ext B; simp only [mem_lexiPartition_iff, Set.mem_range]; constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨g, hg⟩, hgx⟩ := MulAction.exists_smul_eq G x₀ x
      refine ⟨⟨wreathPerm g (fun _ ↦ 1), g, fun _ ↦ 1, hg, fun _ ↦ H.one_mem, fun _ ↦ rfl⟩, ?_⟩
      rw [hsmul _ g (fun _ ↦ 1) (fun _ ↦ rfl)]
      exact congrArg (fun z ↦ ({z} : Set X) ×ˢ (Set.univ : Set Y)) hgx
    · rintro ⟨φ, rfl⟩; obtain ⟨g, h, _, _, hφ⟩ := φ.2; exact ⟨g x₀, (hsmul φ g h hφ).symm⟩

/-- A simple graph `Γ` is **reducible** if it has a pair of distinct vertices with identical
neighborhoods (`¬ Γ.IsTwinFree`). -/
@[expose] def IsReducibleGraph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ¬ Γ.IsTwinFree

/-- Definitional unfolding of `IsReducibleGraph`. -/
lemma isReducibleGraph_def {V : Type*} (Γ : SimpleGraph V) :
    IsReducibleGraph Γ = ¬ Γ.IsTwinFree := rfl

/-- Characterization of `IsReducibleGraph Γ` via existence of distinct twin vertices. -/
theorem isReducibleGraph_iff {V : Type*} (Γ : SimpleGraph V) :
    IsReducibleGraph Γ ↔ ∃ u v : V, u ≠ v ∧ Γ.neighborSet u = Γ.neighborSet v := by
  rw [isReducibleGraph_def, SimpleGraph.isTwinFree_iff]; push Not
  exact ⟨fun ⟨u, v, huv, hne⟩ ↦ ⟨u, v, hne, huv⟩, fun ⟨u, v, hne, huv⟩ ↦ ⟨u, v, huv, hne⟩⟩

/-- A simple graph `Γ` is **irreducible** if it is twin-free. -/
@[expose] def IsIrreducibleGraph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  Γ.IsTwinFree

/-- Definitional unfolding of `IsIrreducibleGraph`. -/
lemma isIrreducibleGraph_def {V : Type*} (Γ : SimpleGraph V) :
    IsIrreducibleGraph Γ = Γ.IsTwinFree := rfl

/-- `IsIrreducibleGraph Γ` holds iff `¬ IsReducibleGraph Γ`. -/
@[simp, grind =]
theorem isIrreducibleGraph_iff {V : Type*} (Γ : SimpleGraph V) :
    IsIrreducibleGraph Γ ↔ ¬ IsReducibleGraph Γ :=
  not_not.symm

end Case2Definitions

/-! ### 2. Twin-Quotient Invariance and Solving-Set Reductions (Lemmas 4.19 & 4.20) -/

section Case2Reductions

private lemma haarGraph_neighborSet_eq_iff_coset {A : Type*} [CommGroup A] {S : Set A}
    (hS : S.Nonempty) (p q : ZMod 2 × A) :
    (haarGraph A S).neighborSet p = (haarGraph A S).neighborSet q ↔
      p.1 = q.1 ∧ QuotientGroup.mk' (cayleyTwinSubgroup A S) p.2 =
        QuotientGroup.mk' (cayleyTwinSubgroup A S) q.2 := by
  rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩; obtain ⟨s₀, hs₀⟩ := hS
  rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
  · simp only [true_and, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact neighborSet_zmodTwo_zero_eq_iff (haarGraph A S) (haarGraph_adj_zero_one S)
      (haarGraph_not_adj_same S) u v
  · refine iff_of_false (fun heq ↦ ?_) (fun h ↦ zero_ne_one h.1)
    have hw : (1, u * s₀) ∈ (haarGraph A S).neighborSet (0, u) := by
      rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hs₀
    rw [heq, SimpleGraph.mem_neighborSet] at hw; exact haarGraph_not_adj_same S 1 v (u * s₀) hw
  · refine iff_of_false (fun heq ↦ ?_) (fun h ↦ one_ne_zero h.1)
    have hw : (1, v * s₀) ∈ (haarGraph A S).neighborSet (0, v) := by
      rw [SimpleGraph.mem_neighborSet, haarGraph_adj_zero_one, inv_mul_cancel_left]; exact hs₀
    rw [← heq, SimpleGraph.mem_neighborSet] at hw; exact haarGraph_not_adj_same S 1 u (v * s₀) hw
  · simp only [true_and, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact neighborSet_zmodTwo_one_eq_iff (haarGraph A S) (haarGraph_adj_zero_one S)
      (haarGraph_not_adj_same S) u v

private lemma graphIso_neighborSet_eq_iff {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (Φ : Γ₁ ≃g Γ₂) (p q : V) :
    Γ₂.neighborSet (Φ p) = Γ₂.neighborSet (Φ q) ↔ Γ₁.neighborSet p = Γ₁.neighborSet q := by
  simp only [Set.ext_iff, SimpleGraph.mem_neighborSet]
  exact ⟨fun h z ↦ by have hz := h (Φ z); rwa [Φ.map_rel_iff, Φ.map_rel_iff] at hz,
    fun h z ↦ by obtain ⟨w, rfl⟩ := Φ.surjective z; rw [Φ.map_rel_iff, Φ.map_rel_iff]; exact h w⟩

private lemma haarGraph_nonempty_of_iso {G H : Type*} [Group G] [Group H] {S : Set G} {T : Set H}
    (hS : S.Nonempty) (Φ : haarGraph G S ≃g haarGraph H T) : T.Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hadj : (haarGraph H T).Adj (Φ (0, 1)) (Φ (1, s₀)) :=
    Φ.map_rel_iff.mpr (by rw [haarGraph_adj_zero_one]; simpa using hs₀)
  rcases hadj with ⟨_, _, hmem⟩ | ⟨_, _, hmem⟩ <;> exact ⟨_, hmem⟩

private lemma haarGraph_quotient_adj_iff {A : Type*} [CommGroup A] {S : Set A} {H : Subgroup A}
    (hH : H ≤ cayleyTwinSubgroup A S) (p q : ZMod 2 × A) :
    (haarGraph (A ⧸ H) (QuotientGroup.mk' H '' S)).Adj
      (p.1, QuotientGroup.mk' H p.2) (q.1, QuotientGroup.mk' H q.2) ↔
      (haarGraph A S).Adj p q := by
  have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S H).mp hH
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
  · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
  · rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one, ← map_inv, ← map_mul]
    exact Set.ext_iff.mp hsat (x⁻¹ * y)
  · rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero, ← map_inv, ← map_mul]
    exact Set.ext_iff.mp hsat (y⁻¹ * x)
  · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _)

private noncomputable def descendTwinQuotientIso {A B : Type*} [CommGroup A] [CommGroup B]
    {S : Set A} {T : Set B} (hS : S.Nonempty) (Φ : haarGraph A S ≃g haarGraph B T) :
    haarGraph (A ⧸ cayleyTwinSubgroup A S) (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S) ≃g
      haarGraph (B ⧸ cayleyTwinSubgroup B T) (QuotientGroup.mk' (cayleyTwinSubgroup B T) '' T) := by
  let C := cayleyTwinSubgroup A S; let K := cayleyTwinSubgroup B T
  have hT : T.Nonempty := haarGraph_nonempty_of_iso hS Φ
  have hwell_fwd (p q : ZMod 2 × A) (h1 : p.1 = q.1)
      (h2 : QuotientGroup.mk' C p.2 = QuotientGroup.mk' C q.2) :
      (Φ p).1 = (Φ q).1 ∧ QuotientGroup.mk' K (Φ p).2 = QuotientGroup.mk' K (Φ q).2 :=
    (haarGraph_neighborSet_eq_iff_coset hT (Φ p) (Φ q)).mp
      ((graphIso_neighborSet_eq_iff Φ p q).mpr
        ((haarGraph_neighborSet_eq_iff_coset hS p q).mpr ⟨h1, h2⟩))
  have hwell_inv (p q : ZMod 2 × B) (h1 : p.1 = q.1)
      (h2 : QuotientGroup.mk' K p.2 = QuotientGroup.mk' K q.2) :
      (Φ.symm p).1 = (Φ.symm q).1 ∧
        QuotientGroup.mk' C (Φ.symm p).2 = QuotientGroup.mk' C (Φ.symm q).2 :=
    (haarGraph_neighborSet_eq_iff_coset hS (Φ.symm p) (Φ.symm q)).mp
      ((graphIso_neighborSet_eq_iff Φ.symm p q).mpr
        ((haarGraph_neighborSet_eq_iff_coset hT p q).mpr ⟨h1, h2⟩))
  let toF : ZMod 2 × (A ⧸ C) → ZMod 2 × (B ⧸ K) := fun p ↦
    let v := Φ (p.1, case2PointedCosetRep C p.2); (v.1, QuotientGroup.mk' K v.2)
  let invF : ZMod 2 × (B ⧸ K) → ZMod 2 × (A ⧸ C) := fun q ↦
    let u := Φ.symm (q.1, case2PointedCosetRep K q.2); (u.1, QuotientGroup.mk' C u.2)
  have htoF_mk (i : ZMod 2) (a : A) :
      toF (i, QuotientGroup.mk' C a) = ((Φ (i, a)).1, QuotientGroup.mk' K (Φ (i, a)).2) := by
    have hw := hwell_fwd (i, case2PointedCosetRep C (QuotientGroup.mk' C a)) (i, a) rfl
      (mk_case2PointedCosetRep C (QuotientGroup.mk' C a))
    exact Prod.ext hw.1 hw.2
  have hinvF_mk (i : ZMod 2) (b : B) :
      invF (i, QuotientGroup.mk' K b) =
        ((Φ.symm (i, b)).1, QuotientGroup.mk' C (Φ.symm (i, b)).2) := by
    have hw := hwell_inv (i, case2PointedCosetRep K (QuotientGroup.mk' K b)) (i, b) rfl
      (mk_case2PointedCosetRep K (QuotientGroup.mk' K b))
    exact Prod.ext hw.1 hw.2
  let eqv : (ZMod 2 × (A ⧸ C)) ≃ (ZMod 2 × (B ⧸ K)) :=
    { toFun := toF, invFun := invF
      left_inv := fun ⟨i, q⟩ ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective C q
        rw [htoF_mk, hinvF_mk, Prod.mk.eta, Φ.symm_apply_apply]
      right_inv := fun ⟨i, q⟩ ↦ by
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K q
        rw [hinvF_mk, htoF_mk, Prod.mk.eta, Φ.apply_symm_apply] }
  refine { toEquiv := eqv, map_rel_iff' := fun {p₁ p₂} ↦ ?_ }
  rcases p₁ with ⟨i, q₁⟩; rcases p₂ with ⟨j, q₂⟩
  obtain ⟨a₁, rfl⟩ := QuotientGroup.mk'_surjective C q₁
  obtain ⟨a₂, rfl⟩ := QuotientGroup.mk'_surjective C q₂
  change (haarGraph (B ⧸ K) (QuotientGroup.mk' K '' T)).Adj
      (toF (i, QuotientGroup.mk' C a₁)) (toF (j, QuotientGroup.mk' C a₂)) ↔
    (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Adj
      (i, QuotientGroup.mk' C a₁) (j, QuotientGroup.mk' C a₂)
  rw [htoF_mk, htoF_mk, haarGraph_quotient_adj_iff (le_refl K),
    haarGraph_quotient_adj_iff (le_refl C) (i, a₁) (j, a₂), Φ.map_rel_iff]

/-- **Twin-Quotient Invariance Lemma**: if `A` is a finite abelian group, `S.Nonempty`, and
`Φ : haarGraph A S ≃g haarGraph A S'`, then `S'.Nonempty`, `cayleyTwinSubgroup A S` and
`cayleyTwinSubgroup A S'` have equal cardinality (and equal quotient cardinality), and their
twin-free quotient Haar graphs are isomorphic. -/
theorem case2_twinQuotient_iso_of_haarGraph_iso {A : Type*} [CommGroup A] [Finite A]
    {S S' : Set A} (hS : S.Nonempty) (Φ : haarGraph A S ≃g haarGraph A S') :
    let C := cayleyTwinSubgroup A S
    let K := cayleyTwinSubgroup A S'
    S'.Nonempty ∧ Nat.card C = Nat.card K ∧ Nat.card (A ⧸ C) = Nat.card (A ⧸ K) ∧
      Nonempty (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S) ≃g
        haarGraph (A ⧸ K) (QuotientGroup.mk' K '' S')) := by
  intro C K; have hS' : S'.Nonempty := haarGraph_nonempty_of_iso hS Φ
  let Ψ := descendTwinQuotientIso hS Φ
  have hquot : Nat.card (A ⧸ C) = Nat.card (A ⧸ K) := by
    have hprod : Nat.card (ZMod 2 × (A ⧸ C)) = Nat.card (ZMod 2 × (A ⧸ K)) :=
      Nat.card_congr Ψ.toEquiv
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at hprod
    exact Nat.mul_left_cancel (by decide : 0 < 2) hprod
  have hcard : Nat.card C = Nat.card K := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    rw [hquot] at h1; exact Nat.mul_left_cancel Nat.card_pos (h1.symm.trans h2)
  exact ⟨hS', hcard, hquot, ⟨Ψ⟩⟩

/-- Predicate that `δ` assigns to each distinct subgroup `K ≠ cayleyTwinSubgroup A S` of equal
cardinality and each isomorphic quotient Haar graph `haarGraph (A ⧸ K) W` a Haar relabeling
`ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)` mapping `haarGraph (A ⧸ K) W` onto
some Haar graph of `A ⧸ cayleyTwinSubgroup A S`. -/
@[expose] def IsCase2RelabelingFamily (A : Type*) [CommGroup A] (S : Set A)
    (δ : ∀ (K : Subgroup A), K ≠ cayleyTwinSubgroup A S →
      Nat.card K = Nat.card (cayleyTwinSubgroup A S) →
      ∀ (W : Set (A ⧸ K)),
        Nonempty (haarGraph (A ⧸ K) W ≃g
          haarGraph (A ⧸ cayleyTwinSubgroup A S)
            (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)) →
        ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)) : Prop :=
  let C := cayleyTwinSubgroup A S
  ∀ K hKC hcard W hiso,
    ∃ (V : Set (A ⧸ C)) (e : haarGraph (A ⧸ K) W ≃g haarGraph (A ⧸ C) V),
      e.toEquiv = δ K hKC hcard W hiso

/-- Definitional unfolding of `IsCase2RelabelingFamily`. -/
lemma isCase2RelabelingFamily_def (A : Type*) [CommGroup A] (S : Set A)
    (δ : ∀ (K : Subgroup A), K ≠ cayleyTwinSubgroup A S →
      Nat.card K = Nat.card (cayleyTwinSubgroup A S) →
      ∀ (W : Set (A ⧸ K)),
        Nonempty (haarGraph (A ⧸ K) W ≃g
          haarGraph (A ⧸ cayleyTwinSubgroup A S)
            (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)) →
        ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)) :
    IsCase2RelabelingFamily A S δ =
      (let C := cayleyTwinSubgroup A S
      ∀ K hKC hcard W hiso,
        ∃ (V : Set (A ⧸ C)) (e : haarGraph (A ⧸ K) W ≃g haarGraph (A ⧸ C) V),
          e.toEquiv = δ K hKC hcard W hiso) := rfl

/-- Existence of a Case 2 relabeling family for any abelian group `A` and `S : Set A`. -/
theorem exists_isCase2RelabelingFamily (A : Type*) [CommGroup A] (S : Set A) :
    ∃ δ, IsCase2RelabelingFamily A S δ :=
  ⟨fun _ _ _ _ hiso ↦ (Classical.choice hiso).toEquiv,
    fun _ _ _ _ hiso ↦ ⟨_, Classical.choice hiso, rfl⟩⟩

/-- Explicit `B₀`-normalized coset-relabeling solving set constructed from a fixed relabeling
family `δ` and a quotient solving set `Sol_D` for `haarGraph (A ⧸ C) (π_C '' S)`
(`C = cayleyTwinSubgroup A S`), separating the `K = C` coset-extension branch from `K ≠ C`. -/
@[expose] def case2SolvingSet (A : Type*) [CommGroup A] (S : Set A)
    (δ : ∀ (K : Subgroup A), K ≠ cayleyTwinSubgroup A S →
      Nat.card K = Nat.card (cayleyTwinSubgroup A S) →
      ∀ (W : Set (A ⧸ K)),
        Nonempty (haarGraph (A ⧸ K) W ≃g
          haarGraph (A ⧸ cayleyTwinSubgroup A S)
            (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)) →
        ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ cayleyTwinSubgroup A S))
    (Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))) :
    Set (Equiv.Perm (ZMod 2 × A)) :=
  let C := cayleyTwinSubgroup A S
  haarIsoSet A ∪
    {σ : Equiv.Perm (ZMod 2 × A) |
      (σ (0, 1) ∈ haarPart A 0 → σ (0, 1) = (0, 1)) ∧
        ((∃ s ∈ Sol_D, IsHaarCosetExtension C s σ) ∨
         ∃ (K : Subgroup A) (hKC : K ≠ C) (hcard : Nat.card K = Nat.card C)
           (W : Set (A ⧸ K))
           (hiso : Nonempty (haarGraph (A ⧸ K) W ≃g
             haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)))
           (s : Equiv.Perm (ZMod 2 × (A ⧸ C))),
           s ∈ Sol_D ∧
             ∀ (i : ZMod 2) (a : A),
               ((σ (i, a)).1, QuotientGroup.mk' K (σ (i, a)).2) =
                 haarLeftTrans ((δ K hKC hcard W hiso).symm (s (0, 1))).2⁻¹
                   ((δ K hKC hcard W hiso).symm (s (i, QuotientGroup.mk' C a))))}

/-- Definitional unfolding of `case2SolvingSet`. -/
lemma case2SolvingSet_def (A : Type*) [CommGroup A] (S : Set A)
    (δ : ∀ (K : Subgroup A), K ≠ cayleyTwinSubgroup A S →
      Nat.card K = Nat.card (cayleyTwinSubgroup A S) →
      ∀ (W : Set (A ⧸ K)),
        Nonempty (haarGraph (A ⧸ K) W ≃g
          haarGraph (A ⧸ cayleyTwinSubgroup A S)
            (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)) →
        ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ cayleyTwinSubgroup A S))
    (Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))) :
    case2SolvingSet A S δ Sol_D =
      let C := cayleyTwinSubgroup A S
      haarIsoSet A ∪
        {σ : Equiv.Perm (ZMod 2 × A) |
          (σ (0, 1) ∈ haarPart A 0 → σ (0, 1) = (0, 1)) ∧
            ((∃ s ∈ Sol_D, IsHaarCosetExtension C s σ) ∨
             ∃ (K : Subgroup A) (hKC : K ≠ C) (hcard : Nat.card K = Nat.card C)
               (W : Set (A ⧸ K))
               (hiso : Nonempty (haarGraph (A ⧸ K) W ≃g
                 haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)))
               (s : Equiv.Perm (ZMod 2 × (A ⧸ C))),
               s ∈ Sol_D ∧
                 ∀ (i : ZMod 2) (a : A),
                   ((σ (i, a)).1, QuotientGroup.mk' K (σ (i, a)).2) =
                     haarLeftTrans ((δ K hKC hcard W hiso).symm (s (0, 1))).2⁻¹
                       ((δ K hKC hcard W hiso).symm (s (i, QuotientGroup.mk' C a))))} := rfl

private lemma permMapGraph_of_coset_equiv {A : Type*} [CommGroup A] {S S' : Set A}
    {C K : Subgroup A} (hC : C ≤ cayleyTwinSubgroup A S) (hK : K ≤ cayleyTwinSubgroup A S')
    {σ : Equiv.Perm (ZMod 2 × A)} {ψ : ZMod 2 × (A ⧸ C) ≃ ZMod 2 × (A ⧸ K)}
    (hdesc : ∀ (i : ZMod 2) (a : A),
      ((σ (i, a)).1, QuotientGroup.mk' K (σ (i, a)).2) = ψ (i, QuotientGroup.mk' C a))
    (hψ : ∀ p q : ZMod 2 × (A ⧸ C),
      (haarGraph (A ⧸ K) (QuotientGroup.mk' K '' S')).Adj (ψ p) (ψ q) ↔
        (haarGraph (A ⧸ C) (QuotientGroup.mk' C '' S)).Adj p q) :
    permMapGraph σ (haarGraph A S) = haarGraph A S' := by
  ext p q; obtain ⟨u, rfl⟩ := σ.surjective p; obtain ⟨v, rfl⟩ := σ.surjective q
  rw [permMapGraph_adj_apply, ← haarGraph_quotient_adj_iff hK (σ u) (σ v),
    ← haarGraph_quotient_adj_iff hC u v, hdesc u.1 u.2, hdesc v.1 v.2, hψ]

private lemma quotientGroup_congr_image {A : Type*} [CommGroup A] {C K : Subgroup A}
    (α : MulAut A) (hCK : K.map α.toMonoidHom = C) (S' : Set A) :
    (QuotientGroup.congr K C α hCK) '' (QuotientGroup.mk' K '' S') =
      QuotientGroup.mk' C '' (α '' S') := by
  ext q; simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨α s, ⟨s, hs, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨QuotientGroup.mk' K s, ⟨s, hs, rfl⟩, rfl⟩⟩

private def mulEquivHaarGraphIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (U : Set G) :
    haarGraph G U ≃g haarGraph H (e '' U) where
  toEquiv := Equiv.prodCongr (Equiv.refl (ZMod 2)) e.toEquiv
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    change (haarGraph H (e '' U)).Adj (i, e x) (j, e y) ↔ (haarGraph G U).Adj (i, x) (j, y)
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact iff_of_false (haarGraph_not_adj_same _ 0 _ _) (haarGraph_not_adj_same _ 0 _ _)
    · rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one, ← map_inv, ← map_mul]
      exact ⟨fun ⟨u, hu, heu⟩ ↦ e.injective heu ▸ hu, fun h ↦ ⟨_, h, rfl⟩⟩
    · rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero, ← map_inv, ← map_mul]
      exact ⟨fun ⟨u, hu, heu⟩ ↦ e.injective heu ▸ hu, fun h ↦ ⟨_, h, rfl⟩⟩
    · exact iff_of_false (haarGraph_not_adj_same _ 1 _ _) (haarGraph_not_adj_same _ 1 _ _)

/-- Coset-relabeling solving-set reduction: for any finite abelian group `A`, nonempty `S : Set A`,
relabeling family `δ` satisfying `IsCase2RelabelingFamily A S δ`, and quotient solving set `Sol_D`
for `haarGraph (A ⧸ C) (π_C '' S)` (`C = cayleyTwinSubgroup A S`), `case2SolvingSet A S δ Sol_D`
is a solving set for `haarGraph A S`. -/
theorem case2_solvingSet_of_quotient_solvingSet {A : Type*} [CommGroup A] [Finite A]
    {S : Set A} (hS : S.Nonempty)
    {δ : ∀ (K : Subgroup A), K ≠ cayleyTwinSubgroup A S →
      Nat.card K = Nat.card (cayleyTwinSubgroup A S) →
      ∀ (W : Set (A ⧸ K)),
        Nonempty (haarGraph (A ⧸ K) W ≃g
          haarGraph (A ⧸ cayleyTwinSubgroup A S)
            (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)) →
        ZMod 2 × (A ⧸ K) ≃ ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)}
    (hδ : IsCase2RelabelingFamily A S δ)
    {Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))}
    (hSol : IsHaarGraphSolvingSet (A ⧸ cayleyTwinSubgroup A S)
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S) Sol_D) :
    IsHaarGraphSolvingSet A S (case2SolvingSet A S δ Sol_D) := by
  classical
  let C := cayleyTwinSubgroup A S; let D := A ⧸ C; let U := QuotientGroup.mk' C '' S
  rw [isHaarGraphSolvingSet_iff] at hSol ⊢
  refine ⟨fun S' hiso ↦ ?_, ?_, Set.subset_union_left⟩
  · rcases hiso with ⟨Φ⟩
    obtain ⟨_, hcardCK, _, ⟨Ψ⟩⟩ := case2_twinQuotient_iso_of_haarGraph_iso hS Φ
    let K := cayleyTwinSubgroup A S'; let E := A ⧸ K; let W := QuotientGroup.mk' K '' S'
    by_cases hKC : K = C
    · have h1mon : ((1 : MulAut A).toMonoidHom : A →* A) = MonoidHom.id A :=
        MonoidHom.ext fun _ ↦ rfl
      have hKC_map : K.map (1 : MulAut A).toMonoidHom = C := by
        rw [h1mon, Subgroup.map_id]; exact hKC
      let e_eq : E ≃* D := QuotientGroup.congr K C (1 : MulAut A) hKC_map
      let W_C : Set D := QuotientGroup.mk' C '' S'
      have he_img : e_eq '' W = W_C := by
        have h := quotientGroup_congr_image (1 : MulAut A) hKC_map S'
        rwa [show ((1 : MulAut A) : A → A) = id from rfl, Set.image_id] at h
      let e_iso : haarGraph E W ≃g haarGraph D W_C :=
        he_img ▸ mulEquivHaarGraphIso e_eq W
      obtain ⟨s, hs, hs_map⟩ := hSol.1 W_C ⟨Ψ.trans e_iso⟩
      let σ := liftHaarCosetPerm C s
      have hσ_norm : σ (0, 1) ∈ haarPart A 0 → σ (0, 1) = (0, 1) :=
        liftHaarCosetPerm_apply_zero_one_mem_part0 C (hSol.2.1 s hs)
      have hC_le : C ≤ cayleyTwinSubgroup A S' := hKC.symm.le
      have hσ_map : permMapGraph σ (haarGraph A S) = haarGraph A S' :=
        permMapGraph_of_coset_equiv (le_refl C) hC_le (isHaarCosetExtension_liftHaarCosetPerm C s)
          (fun p q ↦ by rw [← hs_map, permMapGraph_adj_apply])
      exact ⟨σ, Or.inr ⟨hσ_norm, Or.inl ⟨s, hs, isHaarCosetExtension_liftHaarCosetPerm C s⟩⟩,
        hσ_map⟩
    · have hcardKC : Nat.card K = Nat.card C := hcardCK.symm
      have hiso_WD : Nonempty (haarGraph E W ≃g haarGraph D U) := ⟨Ψ.symm⟩
      obtain ⟨V, e_δ, he_δ⟩ := hδ K hKC hcardKC W hiso_WD
      obtain ⟨s, hs, hs_map⟩ := hSol.1 V ⟨Ψ.trans e_δ⟩
      let d := δ K hKC hcardKC W hiso_WD
      let ψ : ZMod 2 × D ≃ ZMod 2 × E := s.trans d.symm
      have hψ_iso (p q : ZMod 2 × D) :
          (haarGraph E W).Adj (ψ p) (ψ q) ↔ (haarGraph D U).Adj p q := by
        have hd_symm (r : ZMod 2 × D) : d.symm r = e_δ.symm r := by
          dsimp [d]; rw [← he_δ]; rfl
        change (haarGraph E W).Adj (d.symm (s p)) (d.symm (s q)) ↔ (haarGraph D U).Adj p q
        rw [hd_symm, hd_symm, e_δ.symm.map_rel_iff]
        change (haarGraph D V).Adj (s p) (s q) ↔ (haarGraph D U).Adj p q
        conv_lhs => rw [← hs_map]
        exact permMapGraph_adj_apply s (haarGraph D U) p q
      let _ : Fintype C := Fintype.ofFinite C; let _ : Fintype K := Fintype.ofFinite K
      have eCK : C ≃ K := Fintype.equivOfCardEq
        (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcardCK)
      let mkCoset (H : Subgroup A) : ZMod 2 × A ≃ (ZMod 2 × (A ⧸ H)) × H :=
        { toFun := fun p ↦
            ((p.1, (case2PointedCosetProdEquiv H p.2).1), (case2PointedCosetProdEquiv H p.2).2)
          invFun := fun q ↦ (q.1.1, (case2PointedCosetProdEquiv H).symm (q.1.2, q.2))
          left_inv := fun ⟨_, a⟩ ↦
            Prod.ext rfl ((case2PointedCosetProdEquiv H).symm_apply_apply a)
          right_inv := fun ⟨⟨_, q⟩, h⟩ ↦ by
            dsimp only; rw [(case2PointedCosetProdEquiv H).apply_symm_apply (q, h)] }
      let σ₀ : Equiv.Perm (ZMod 2 × A) :=
        ((mkCoset C).trans (ψ.prodCongr eCK)).trans (mkCoset K).symm
      have hσ₀_desc (i : ZMod 2) (a : A) :
          ((σ₀ (i, a)).1, QuotientGroup.mk' K (σ₀ (i, a)).2) = ψ (i, QuotientGroup.mk' C a) := by
        set r := ψ (i, QuotientGroup.mk' C a)
        change (r.1, QuotientGroup.mk' K
          ((case2PointedCosetProdEquiv K).symm (r.2, eCK (case2PointedCosetProdEquiv C a).2))) = r
        exact Prod.ext rfl (congrArg Prod.fst ((case2PointedCosetProdEquiv K).apply_symm_apply
          (r.2, eCK (case2PointedCosetProdEquiv C a).2)))
      let g₀ : A := (σ₀ (0, 1)).2; let σ : Equiv.Perm (ZMod 2 × A) := (haarLeftTrans g₀)⁻¹ * σ₀
      have hg₀_mk : QuotientGroup.mk' K g₀ = (d.symm (s (0, 1))).2 := by
        have h := congrArg Prod.snd (hσ₀_desc 0 1)
        change QuotientGroup.mk' K g₀ = (d.symm (s (0, QuotientGroup.mk' C 1))).2 at h
        rwa [map_one] at h
      have hσ_desc (i : ZMod 2) (a : A) :
          ((σ (i, a)).1, QuotientGroup.mk' K (σ (i, a)).2) =
            haarLeftTrans ((d.symm (s (0, 1))).2)⁻¹ (d.symm (s (i, QuotientGroup.mk' C a))) := by
        have hd := hσ₀_desc i a
        have h1 : (σ₀ (i, a)).1 = (d.symm (s (i, QuotientGroup.mk' C a))).1 :=
          congrArg Prod.fst hd
        have h2 : QuotientGroup.mk' K (σ₀ (i, a)).2 = (d.symm (s (i, QuotientGroup.mk' C a))).2 :=
          congrArg Prod.snd hd
        change ((σ₀ (i, a)).1, QuotientGroup.mk' K (g₀⁻¹ * (σ₀ (i, a)).2)) =
          ((d.symm (s (i, QuotientGroup.mk' C a))).1,
            ((d.symm (s (0, 1))).2)⁻¹ * (d.symm (s (i, QuotientGroup.mk' C a))).2)
        rw [map_mul, map_inv, h1, h2, hg₀_mk]
      have hσ_norm : σ (0, 1) ∈ haarPart A 0 → σ (0, 1) = (0, 1) := fun h0 ↦
        Prod.ext h0 (by change ((haarLeftTrans g₀)⁻¹ (σ₀ (0, 1))).2 = 1; simp [g₀])
      have hσ_map : permMapGraph σ (haarGraph A S) = haarGraph A S' := by
        have hσ₀_map := permMapGraph_of_coset_equiv (le_refl C) (le_refl K) hσ₀_desc hψ_iso
        dsimp [σ]; rw [permMapGraph_mul, hσ₀_map]
        exact isHaarObject_haarGraph A S' (inv_mem ⟨g₀, rfl⟩)
      exact ⟨σ, Or.inr ⟨hσ_norm, Or.inr ⟨K, hKC, hcardKC, W, hiso_WD, s, hs, hσ_desc⟩⟩, hσ_map⟩
  · rintro σ (hiso | ⟨hnorm, _⟩) h0
    · exact haarIsoSet_apply_zero_one_mem_haarPart_zero hiso h0
    · exact hnorm h0

private lemma mem_map_conj_inv_iff {M : Type*} [Group M] (H : Subgroup M) (c x : M) :
    x ∈ H.map (MulAut.conj c⁻¹).toMonoidHom ↔ c * x * c⁻¹ ∈ H := by
  rw [Subgroup.mem_map]
  refine ⟨by rintro ⟨n, hn, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hn, fun hx ↦
    ⟨c * x * c⁻¹, hx, by change c⁻¹ * (c * x * c⁻¹) * (c⁻¹)⁻¹ = x; group⟩⟩

private lemma map_conj_inv_eq_iff_mul_inv_mem_normalizer {M : Type*} [Group M] (H : Subgroup M)
    (a b : M) :
    H.map (MulAut.conj a⁻¹).toMonoidHom = H.map (MulAut.conj b⁻¹).toMonoidHom ↔
      a * b⁻¹ ∈ Subgroup.normalizer (H : Set M) := by
  rw [SetLike.ext_iff, Subgroup.mem_normalizer_iff]
  simp_rw [mem_map_conj_inv_iff]
  refine ⟨fun h n ↦ ?_, fun h x ↦ ?_⟩
  · have hn := h (b⁻¹ * n * b)
    have hlhs : a * (b⁻¹ * n * b) * a⁻¹ = (a * b⁻¹) * n * (a * b⁻¹)⁻¹ := by group
    have hrhs : b * (b⁻¹ * n * b) * b⁻¹ = n := by group
    rw [hlhs, hrhs] at hn; exact hn.symm
  · have hx := h (b * x * b⁻¹)
    have hrhs : (a * b⁻¹) * (b * x * b⁻¹) * (a * b⁻¹)⁻¹ = a * x * a⁻¹ := by group
    rw [hrhs] at hx; exact hx.symm

/-- Case 2 solving set for finite abelian groups with elementary abelian or cyclic Sylow
subgroups: combines `haarIsoSet A` with `\widehat{Aut(A)}` left-translates of `C`-coset lifts. -/
@[expose] def case2SylowSolvingSet (A : Type*) [CommGroup A] (S : Set A)
    (Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))) :
    Set (Equiv.Perm (ZMod 2 × A)) :=
  let C := cayleyTwinSubgroup A S
  haarIsoSet A ∪ {σ | ∃ (β : MulAut A) (s : Equiv.Perm (ZMod 2 × (A ⧸ C))),
    s ∈ Sol_D ∧ σ = haarLiftAutHom A β * liftHaarCosetPerm C s}

/-- Definitional unfolding of `case2SylowSolvingSet`. -/
lemma case2SylowSolvingSet_def (A : Type*) [CommGroup A] (S : Set A)
    (Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))) :
    case2SylowSolvingSet A S Sol_D =
      let C := cayleyTwinSubgroup A S
      haarIsoSet A ∪ {σ | ∃ (β : MulAut A) (s : Equiv.Perm (ZMod 2 × (A ⧸ C))),
        s ∈ Sol_D ∧ σ = haarLiftAutHom A β * liftHaarCosetPerm C s} := rfl

/-- Solving-set reduction for finite abelian groups with `IsElementaryAbelianOrCyclicSylow A`:
if `S.Nonempty` and `Sol_D` is a solving set for `haarGraph (A ⧸ C) (π_C '' S)`
(`C = cayleyTwinSubgroup A S`), then `case2SylowSolvingSet A S Sol_D` is a solving set for
`haarGraph A S`. -/
theorem case2_sylow_solvingSet_of_quotient_solvingSet {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {S : Set A} (hS : S.Nonempty)
    {Sol_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))}
    (hSol : IsHaarGraphSolvingSet (A ⧸ cayleyTwinSubgroup A S)
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S) Sol_D) :
    IsHaarGraphSolvingSet A S (case2SylowSolvingSet A S Sol_D) := by
  let C := cayleyTwinSubgroup A S; let D := A ⧸ C
  rw [isHaarGraphSolvingSet_iff] at hSol ⊢
  refine ⟨fun S' hiso ↦ ?_, ?_, Set.subset_union_left⟩
  · rcases hiso with ⟨Φ⟩
    obtain ⟨_, hcardCK, _, ⟨Ψ⟩⟩ := case2_twinQuotient_iso_of_haarGraph_iso hS Φ
    let K := cayleyTwinSubgroup A S'
    obtain ⟨α, hαCK⟩ := exists_mulAut_map_eq_of_card_eq hA hcardCK
    let eHaar : haarGraph (A ⧸ K) (QuotientGroup.mk' K '' S') ≃g
        haarGraph D (QuotientGroup.mk' C '' (α '' S')) :=
      quotientGroup_congr_image α hαCK S' ▸
        mulEquivHaarGraphIso (QuotientGroup.congr K C α hαCK) (QuotientGroup.mk' K '' S')
    obtain ⟨s, hs, hs_map⟩ := hSol.1 (QuotientGroup.mk' C '' (α '' S')) ⟨Ψ.trans eHaar⟩
    have hC_αS' : C ≤ cayleyTwinSubgroup A (α '' S') := by
      rw [← cayleyTwinSubgroup_map_mulAut S' α, hαCK]
    have hlift_map := permMapGraph_of_coset_equiv (le_refl C) hC_αS'
      (isHaarCosetExtension_liftHaarCosetPerm C s)
      (fun p q ↦ by rw [← hs_map, permMapGraph_adj_apply])
    refine ⟨haarLiftAutHom A α⁻¹ * liftHaarCosetPerm C s, Or.inr ⟨α⁻¹, s, hs, rfl⟩, ?_⟩
    rw [permMapGraph_mul, hlift_map, permMapGraph_haarLiftAut]
    congr 1; ext x; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨α x, ⟨x, hx, rfl⟩, by simp⟩⟩
  · rintro σ (hiso | ⟨β, s, hs, rfl⟩) h0
    · exact haarIsoSet_apply_zero_one_mem_haarPart_zero hiso h0
    · have h0' : liftHaarCosetPerm C s (0, 1) ∈ haarPart A 0 := h0
      have hfix := liftHaarCosetPerm_apply_zero_one_mem_part0 C (hSol.2.1 s hs) h0'
      change haarLiftAutHom A β (liftHaarCosetPerm C s (0, 1)) = (0, 1)
      rw [hfix, haarLiftAutHom_apply, map_one]

/-- ABCI-extension lift for finite abelian groups with `IsElementaryAbelianOrCyclicSylow A`:
if `S.Nonempty` and `T_D` is an ABCI-extension of `haarGraph (A ⧸ C) (π_C '' S)`
(`C = cayleyTwinSubgroup A S`), then `liftHaarCosetPerm C '' T_D` is an ABCI-extension of
`haarGraph A S` and its left-normalized `haarIsoSet A`-product is a solving set for
`haarGraph A S`. -/
theorem case2_sylow_isABCIExtensionHaarGraph {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {S : Set A} (hS : S.Nonempty)
    {T_D : Set (Equiv.Perm (ZMod 2 × (A ⧸ cayleyTwinSubgroup A S)))}
    (hExt : IsABCIExtensionHaarGraph (A ⧸ cayleyTwinSubgroup A S)
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S) T_D) :
    let C := cayleyTwinSubgroup A S
    IsABCIExtensionHaarGraph A S (liftHaarCosetPerm C '' T_D) ∧
      IsHaarGraphSolvingSet A S
        {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
          s ∈ haarIsoSet A * (liftHaarCosetPerm C '' T_D)} := by
  intro C; let D := A ⧸ C; let U := QuotientGroup.mk' C '' S
  have h1 : (1 : Equiv.Perm (ZMod 2 × A)) ∈ liftHaarCosetPerm C '' T_D :=
    ⟨1, hExt.1, liftHaarCosetPerm_one C⟩
  have hExtA : IsABCIExtensionHaarGraph A S (liftHaarCosetPerm C '' T_D) := by
    refine ⟨h1, ?_, fun φ hφK _ ↦ ?_⟩
    · rintro _ ⟨t, ht, rfl⟩ h0
      exact liftHaarCosetPerm_apply_zero_one_mem_part0 C (hExt.2.1 t ht) h0
    · rcases hφK with ⟨S', hS'_eq⟩
      rw [perm_smul_simpleGraph] at hS'_eq
      let Φ : haarGraph A S ≃g haarGraph A S' :=
        { toEquiv := φ
          map_rel_iff' := fun {u v} ↦ by rw [hS'_eq, permMapGraph_adj_apply] }
      obtain ⟨_, hcardCK, _, ⟨Ψ⟩⟩ := case2_twinQuotient_iso_of_haarGraph_iso hS Φ
      let K := cayleyTwinSubgroup A S'
      obtain ⟨α, hαCK⟩ := exists_mulAut_map_eq_of_card_eq hA hcardCK
      let eHaar : haarGraph (A ⧸ K) (QuotientGroup.mk' K '' S') ≃g
          haarGraph D (QuotientGroup.mk' C '' (α '' S')) :=
        quotientGroup_congr_image α hαCK S' ▸
          mulEquivHaarGraphIso (QuotientGroup.congr K C α hαCK) (QuotientGroup.mk' K '' S')
      obtain ⟨_, ⟨ψD, ⟨iD, βD, d₀, rfl⟩, t, ht, rfl⟩, hs_map⟩ :=
        hExt.exists_iso_mul_smul_eq.1 (haarGraph D (QuotientGroup.mk' C '' (α '' S')))
          ⟨_, rfl⟩ (isHaarObject_haarGraph D _)
          ((arePermIso_simpleGraph_iff _ _).mpr ⟨Ψ.trans eHaar⟩)
      rw [perm_smul_simpleGraph] at hs_map
      obtain ⟨γA, hγC, hγ_congr⟩ := exists_mulAut_lift_quotient hA C βD
      obtain ⟨a₀, rfl⟩ := QuotientGroup.mk'_surjective C d₀
      let τiA : Equiv.Perm (ZMod 2 × A) := if iD = 0 then 1 else haarSwap A
      let τiD : Equiv.Perm (ZMod 2 × D) := if iD = 0 then 1 else haarSwap D
      let ψA : Equiv.Perm (ZMod 2 × A) := τiA * haarLiftAutHom A γA * haarRightUpper a₀
      have hψA_desc : IsHaarCosetExtension C (τiD * haarLiftAutHom D βD * haarRightUpper
          (QuotientGroup.mk' C a₀)) ψA := by
        intro i x
        have hγ_mk (z : A) : QuotientGroup.mk' C (γA z) = βD (QuotientGroup.mk' C z) := by
          rw [← hγ_congr]; exact (QuotientGroup.congr_mk C C γA hγC z).symm
        rcases zmodTwo_cases iD with rfl | rfl <;> rcases zmodTwo_cases i with rfl | rfl
        · simp [ψA, τiA, τiD, hγ_mk]
        · simp only [ψA, τiA, τiD, ite_true, one_mul, Equiv.Perm.mul_apply,
            haarRightUpper_apply_one, haarLiftAutHom_apply]
          exact Prod.ext rfl (by rw [hγ_mk, map_mul, map_inv, map_mul, map_inv])
        · simp [ψA, τiA, τiD, one_ne_zero, hγ_mk]
        · simp only [ψA, τiA, τiD, one_ne_zero, ite_false, Equiv.Perm.mul_apply,
            haarRightUpper_apply_one, haarLiftAutHom_apply, haarSwap_apply]
          exact Prod.ext rfl (by rw [hγ_mk, map_mul, map_inv, map_mul, map_inv])
      have hprod_desc : IsHaarCosetExtension C
          ((τiD * haarLiftAutHom D βD * haarRightUpper (QuotientGroup.mk' C a₀)) * t)
          (ψA * liftHaarCosetPerm C t) := by
        intro i x
        have h1 := isHaarCosetExtension_liftHaarCosetPerm C t i x
        have h2 := hψA_desc (liftHaarCosetPerm C t (i, x)).1 (liftHaarCosetPerm C t (i, x)).2
        rw [Prod.mk.eta] at h2
        change ((ψA (liftHaarCosetPerm C t (i, x))).1,
          QuotientGroup.mk' C (ψA (liftHaarCosetPerm C t (i, x))).2) =
          (τiD * haarLiftAutHom D βD * haarRightUpper (QuotientGroup.mk' C a₀))
            (t (i, QuotientGroup.mk' C x))
        rw [h2, h1]
      have hC_αS' : C ≤ cayleyTwinSubgroup A (α '' S') := by
        rw [← cayleyTwinSubgroup_map_mulAut S' α, hαCK]
      have hmap_αS' := permMapGraph_of_coset_equiv (le_refl C) hC_αS' hprod_desc
        (fun p q ↦ by rw [← hs_map, permMapGraph_adj_apply])
      have hcomm_swap : haarLiftAutHom A α⁻¹ * τiA = τiA * haarLiftAutHom A α⁻¹ := by
        dsimp [τiA]; split_ifs
        · simp
        · ext ⟨i, x⟩ <;> rfl
      let ψ_final : Equiv.Perm (ZMod 2 × A) :=
        τiA * haarLiftAutHom A (α⁻¹ * γA) * haarRightUpper a₀
      have hψ_final_eq : haarLiftAutHom A α⁻¹ * ψA = ψ_final := by
        dsimp [ψA, ψ_final]
        calc haarLiftAutHom A α⁻¹ * (τiA * haarLiftAutHom A γA * haarRightUpper a₀)
            = (haarLiftAutHom A α⁻¹ * τiA) * haarLiftAutHom A γA * haarRightUpper a₀ := by group
          _ = (τiA * haarLiftAutHom A α⁻¹) * haarLiftAutHom A γA * haarRightUpper a₀ := by
              rw [hcomm_swap]
          _ = τiA * (haarLiftAutHom A α⁻¹ * haarLiftAutHom A γA) * haarRightUpper a₀ := by group
          _ = τiA * haarLiftAutHom A (α⁻¹ * γA) * haarRightUpper a₀ := by rw [map_mul]
      have hmap_final : permMapGraph (ψ_final * liftHaarCosetPerm C t) (haarGraph A S) =
          haarGraph A S' := by
        rw [← hψ_final_eq, mul_assoc, permMapGraph_mul, hmap_αS', permMapGraph_haarLiftAut]
        congr 1; ext x; simp only [Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
          fun hx ↦ ⟨α x, ⟨x, hx, rfl⟩, by simp⟩⟩
      let σ := liftHaarCosetPerm C t
      let v : Equiv.Perm (ZMod 2 × A) := φ⁻¹ * (ψ_final * σ)
      have hv_aut : v ∈ objAutSubgroup (haarGraph A S) := by
        rw [mem_objAutSubgroup_iff, show v = φ⁻¹ * (ψ_final * σ) from rfl, mul_smul,
          perm_smul_simpleGraph, perm_smul_simpleGraph, hmap_final, hS'_eq,
          ← permMapGraph_mul, inv_mul_cancel, permMapGraph_one]
      refine ⟨v, hv_aut, σ, ⟨t, ht, rfl⟩, ?_⟩
      rw [map_conj_inv_eq_iff_mul_inv_mem_normalizer]
      have hmul_eq : (φ * v) * σ⁻¹ = ψ_final := by dsimp [v]; group
      rw [hmul_eq]
      exact haarIsoSet_subset_normalizer A ⟨iD, α⁻¹ * γA, a₀, rfl⟩
  exact ⟨hExtA, hExtA.isHaarSolvingSetObj_leftNormalized_iso_mul⟩

/-- Direct ABCI-graph corollary for twin quotients under `IsElementaryAbelianOrCyclicSylow A`:
if `S.Nonempty` and `haarGraph (A ⧸ C) (π_C '' S)` (`C = cayleyTwinSubgroup A S`) is an
ABCI-graph, then `haarGraph A S` is an ABCI-graph. -/
theorem case2_sylow_isABCIGraph_of_quotient {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {S : Set A} (hS : S.Nonempty)
    (hABCI : IsABCIGraph (A ⧸ cayleyTwinSubgroup A S)
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)) :
    IsABCIGraph A S := by
  let C := cayleyTwinSubgroup A S
  have hExt1 : IsABCIExtensionHaarGraph (A ⧸ C) (QuotientGroup.mk' C '' S) {1} := by
    rw [← isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph (A ⧸ C)
      (QuotientGroup.mk' C '' S) (Set.mem_singleton 1) (by rintro _ rfl; rfl)]
    simpa [isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet] using hABCI
  obtain ⟨hExtA, _⟩ := case2_sylow_isABCIExtensionHaarGraph hA hS hExt1
  rw [Set.image_singleton, liftHaarCosetPerm_one] at hExtA
  rw [isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet]
  simpa using (isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph A S
    (Set.mem_singleton 1) (by rintro _ rfl; rfl)).mpr hExtA

end Case2Reductions

end Papers.arxiv_2411_07652
