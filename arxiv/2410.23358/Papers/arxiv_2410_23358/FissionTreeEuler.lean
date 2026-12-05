module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.FissionTree

/-!
# Root-Deletion Forest Bijection and Iterated Euler Transform Counting

This module formalizes Lemmas 3 and 4 (`\label{sn: counting}`, §2.2–§2.3, lines 589–780) of
Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

1. **Finiteness (`instFiniteFissionTreeSlopeLeGraded`, `instFiniteFissionTreeClassSlope`)**:
   explicit bounded `Fin`-table injection proving finiteness of slope-bounded and fixed-slope
   isomorphism classes of untwisted multiplicity-1 fission trees.
2. **Lemma 4 (`fissionTreeSlopeLeSuccEquivEulerSet`)**: explicit root-deletion / root-gluing
   bijection between isomorphism classes of untwisted multiplicity-1 fission trees of slope
   $\le k + 1$ with $n$ leaves and weight-$n$ multisets in the Euler transform of slope-$\le k$
   classes (`fiberSubtree` and `gluedForestTree`).
3. **Iterated Euler transform & Lemma 3**: inductive equivalence
   `fissionTreeSlopeLeEquivIteratedEulerSet` with $\mathrm{Euler}^k(\{1\})(n)$, cumulative
   recurrence $\Phi(k + 1, n) = \Phi(k, n) + \phi(k + 1, n)$ (`Phi_succ`), difference formula
   $\phi(k, n) = \Phi(k, n) - \Phi(k - 1, n)$ (`phi_eq_Phi_sub_Phi_pred`), partition formula
   $\Phi(2, n) = p(n)$ (`Phi_two_eq_partition`) and $\phi(2, n) = p(n) - 1$
   (`phi_two_eq_partition_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

private theorem card_eq_one_of_forall_eq {α : Type*} (a : α) (h : ∀ x : α, x = a) :
    Nat.card α = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨Subsingleton.intro fun x y ↦ (h x).trans (h y).symm, Nonempty.intro a⟩

private def equivOfForallEq {α β : Type*} (a : α) (ha : ∀ x : α, x = a)
    (b : β) (hb : ∀ y : β, y = b) : α ≃ β where
  toFun _ := b
  invFun _ := a
  left_inv x := (ha x).symm
  right_inv y := (hb y).symm

private theorem finsupp_sum_finset_sum {α β M : Type*} [AddCommMonoid M]
    (s : Finset β) (f : β → α →₀ ℕ) (g : α → ℕ → M) (hg0 : ∀ a, g a 0 = 0)
    (hgadd : ∀ a n₁ n₂, g a (n₁ + n₂) = g a n₁ + g a n₂) :
    (∑ b ∈ s, f b).sum g = ∑ b ∈ s, (f b).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      Finsupp.sum_add_index (fun _ _ ↦ hg0 _) (fun _ _ _ _ ↦ hgadd _ _ _),
      ih, Finset.sum_insert ha]

private theorem finsupp_finset_sum_apply {α β : Type*} (s : Finset β) (f : β → α →₀ ℕ) (a : α) :
    (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

/-! ### Finiteness of slope-bounded fission tree classes -/

/-- Bounded `Fin`-table encoding of fission trees of slope `≤ k` and `≤ n` leaves, used to
establish `Finite (FissionTreeSlopeLeGraded k m)` directly. -/
private abbrev BoundedTreeCode (k n : ℕ) : Type :=
  (Fin (k + 1) → Fin (n + 1)) × (∀ _ : Fin (k + 1), Fin (n + 1) → Fin (n + 1))

private theorem of_toFissionTree_eq_mk (C : CanonicalFissionTree) :
    FissionTreeClass.of C.toFissionTree = Quotient.mk canonicalFissionTreeSetoid C :=
  Quotient.sound ⟨C.toFissionTree.isoToCanonical⟩

private noncomputable def encodeSlopeLe {k : ℕ} {m : ℕ+}
    (c : FissionTreeSlopeLeGraded k m) : BoundedTreeCode k (m : ℕ) :=
  let C := Quotient.out c.1
  have hofC : FissionTreeClass.of C.toFissionTree = c.1 :=
    (of_toFissionTree_eq_mk C).trans (Quotient.out_eq c.1)
  (fun i ↦ ⟨C.size i.val.succPNat, by
      have hle : C.toFissionTree.numLeaves ≤ (m : ℕ) := by
        rw [← FissionTreeClass.numLeaves_of, hofC]; exact c.2.2.le
      have h1le : (1 : ℕ+) ≤ i.val.succPNat := Subtype.mk_le_mk.mpr (Nat.succ_pos _)
      have hanti := C.toFissionTree.card_J_anti h1le
      change Nat.card (Fin (C.size i.val.succPNat)) ≤ Nat.card (Fin (C.size 1)) at hanti
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
        Fintype.card_fin] at hanti
      rw [FissionTree.numLeaves_def] at hle
      change Nat.card (Fin (C.size 1)) ≤ (m : ℕ) at hle
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
      omega⟩,
    fun i x ↦
      if hx : x.val < C.size i.val.succPNat then
        ⟨(C.π i.val.succPNat ⟨x.val, hx⟩).val, by
          have hle : C.toFissionTree.numLeaves ≤ (m : ℕ) := by
            rw [← FissionTreeClass.numLeaves_of, hofC]; exact c.2.2.le
          have h1le : (1 : ℕ+) ≤ i.val.succPNat + 1 := Subtype.mk_le_mk.mpr (Nat.succ_pos _)
          have hanti := C.toFissionTree.card_J_anti h1le
          change Nat.card (Fin (C.size (i.val.succPNat + 1))) ≤
            Nat.card (Fin (C.size 1)) at hanti
          rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
            Fintype.card_fin] at hanti
          rw [FissionTree.numLeaves_def] at hle
          change Nat.card (Fin (C.size 1)) ≤ (m : ℕ) at hle
          rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
          have hlt := (C.π i.val.succPNat ⟨x.val, hx⟩).isLt
          omega⟩
      else
        0)

private theorem injective_encodeSlopeLe (k : ℕ) (m : ℕ+) :
    Function.Injective (encodeSlopeLe (k := k) (m := m)) := by
  rintro ⟨c₁, hs₁, hl₁⟩ ⟨c₂, hs₂, hl₂⟩ hcode
  set C₁ := Quotient.out c₁
  set C₂ := Quotient.out c₂
  have hofC₁ : FissionTreeClass.of C₁.toFissionTree = c₁ :=
    (of_toFissionTree_eq_mk C₁).trans (Quotient.out_eq c₁)
  have hofC₂ : FissionTreeClass.of C₂.toFissionTree = c₂ :=
    (of_toFissionTree_eq_mk C₂).trans (Quotient.out_eq c₂)
  have hC₁_slope : C₁.toFissionTree.slope ≤ k := by
    rw [← FissionTreeClass.slope_of, hofC₁]; exact hs₁
  have hC₂_slope : C₂.toFissionTree.slope ≤ k := by
    rw [← FissionTreeClass.slope_of, hofC₂]; exact hs₂
  have hC₁_leaves : C₁.toFissionTree.numLeaves ≤ (m : ℕ) := by
    rw [← FissionTreeClass.numLeaves_of, hofC₁]; exact hl₁.le
  apply Subtype.ext
  have hc_eq : c₁ = c₂ := by
    rw [← hofC₁, ← hofC₂, FissionTreeClass.of_eq_iff]
    have hsize_eq : ∀ h : ℕ+, C₁.size h = C₂.size h := by
      intro h
      have hpos : 0 < (h : ℕ) := h.pos
      by_cases hh : (h : ℕ) ≤ k + 1
      · let i : Fin (k + 1) := ⟨(h : ℕ) - 1, by omega⟩
        have hi : i.val.succPNat = h := Subtype.ext (by
          change (h : ℕ) - 1 + 1 = (h : ℕ); omega)
        have h1 := congrArg (fun q : BoundedTreeCode k (m : ℕ) ↦ (q.1 i).val) hcode
        dsimp only [encodeSlopeLe] at h1
        rwa [hi] at h1
      · have hc1 : Nat.card (C₁.toFissionTree.J h) = 1 :=
          C₁.toFissionTree.card_J_eq_one_of_slope_lt (by omega)
        have hc2 : Nat.card (C₂.toFissionTree.J h) = 1 :=
          C₂.toFissionTree.card_J_eq_one_of_slope_lt (by omega)
        change Nat.card (Fin (C₁.size h)) = 1 at hc1
        change Nat.card (Fin (C₂.size h)) = 1 at hc2
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hc1 hc2
        omega
    refine ⟨⟨fun h ↦ finCongr (hsize_eq h), fun h x ↦ ?_⟩⟩
    have hpos : 0 < (h : ℕ) := h.pos
    by_cases hh : (h : ℕ) ≤ k + 1
    · let i : Fin (k + 1) := ⟨(h : ℕ) - 1, by omega⟩
      have hi : i.val.succPNat = h := Subtype.ext (by
        change (h : ℕ) - 1 + 1 = (h : ℕ); omega)
      have hlt1 : x.val < C₁.size i.val.succPNat := by rw [hi]; exact x.isLt
      have hlt2 : x.val < C₂.size i.val.succPNat := by rw [hi, ← hsize_eq h]; exact x.isLt
      have hle_m : C₁.size i.val.succPNat ≤ (m : ℕ) := by
        have h1le : (1 : ℕ+) ≤ i.val.succPNat := Subtype.mk_le_mk.mpr (Nat.succ_pos _)
        have hanti := C₁.toFissionTree.card_J_anti h1le
        change Nat.card (Fin (C₁.size i.val.succPNat)) ≤ Nat.card (Fin (C₁.size 1)) at hanti
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
          Fintype.card_fin] at hanti
        have hle1 := hC₁_leaves
        rw [FissionTree.numLeaves_def] at hle1
        change Nat.card (Fin (C₁.size 1)) ≤ (m : ℕ) at hle1
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle1
        omega
      have hle1 := hC₁_leaves
      rw [FissionTree.numLeaves_def] at hle1
      change Nat.card (Fin (C₁.size 1)) ≤ (m : ℕ) at hle1
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle1
      let x' : Fin ((m : ℕ) + 1) := ⟨x.val, by omega⟩
      have h2 := congrArg (fun q : BoundedTreeCode k (m : ℕ) ↦ (q.2 i x').val) hcode
      dsimp only [encodeSlopeLe] at h2
      change (if hx : x'.val < C₁.size i.val.succPNat then
          (⟨(C₁.π i.val.succPNat ⟨x'.val, hx⟩).val, by
            have hanti' := C₁.toFissionTree.card_J_anti
              (Subtype.mk_le_mk.mpr (Nat.succ_pos _) : (1 : ℕ+) ≤ i.val.succPNat + 1)
            change Nat.card (Fin (C₁.size (i.val.succPNat + 1))) ≤
              Nat.card (Fin (C₁.size 1)) at hanti'
            rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
              Fintype.card_fin] at hanti'
            have hlt := (C₁.π i.val.succPNat ⟨x'.val, hx⟩).isLt
            omega⟩ : Fin ((m : ℕ) + 1))
        else 0).val =
        (if hx : x'.val < C₂.size i.val.succPNat then
          (⟨(C₂.π i.val.succPNat ⟨x'.val, hx⟩).val, by
            have hanti' := C₂.toFissionTree.card_J_anti
              (Subtype.mk_le_mk.mpr (Nat.succ_pos _) : (1 : ℕ+) ≤ i.val.succPNat + 1)
            change Nat.card (Fin (C₂.size (i.val.succPNat + 1))) ≤
              Nat.card (Fin (C₂.size 1)) at hanti'
            rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
              Fintype.card_fin] at hanti'
            have hle2 : C₂.toFissionTree.numLeaves ≤ (m : ℕ) := by
              rw [← FissionTreeClass.numLeaves_of, hofC₂]; exact hl₂.le
            rw [FissionTree.numLeaves_def] at hle2
            change Nat.card (Fin (C₂.size 1)) ≤ (m : ℕ) at hle2
            rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle2
            have hlt := (C₂.π i.val.succPNat ⟨x'.val, hx⟩).isLt
            omega⟩ : Fin ((m : ℕ) + 1))
        else 0).val at h2
      dsimp only [x'] at h2
      rw [dite_eq_left_of_eq_true (eq_true hlt1), dite_eq_left_of_eq_true (eq_true hlt2)] at h2
      apply Fin.ext
      change (C₁.π h x).val = (C₂.π h (finCongr (hsize_eq h) x)).val
      have hπ1 : (C₁.π h x).val = (C₁.π i.val.succPNat ⟨x.val, hlt1⟩).val := by
        have haux : ∀ (h₁ h₂ : ℕ+) (hh' : h₁ = h₂) (y₁ : Fin (C₁.size h₁))
            (y₂ : Fin (C₁.size h₂)), y₁.val = y₂.val → (C₁.π h₁ y₁).val = (C₁.π h₂ y₂).val := by
          rintro h₁ h₂ rfl y₁ y₂ hy; obtain rfl := Fin.ext hy; rfl
        exact haux h i.val.succPNat hi.symm x ⟨x.val, hlt1⟩ rfl
      have hπ2 : (C₂.π h (finCongr (hsize_eq h) x)).val =
          (C₂.π i.val.succPNat ⟨x.val, hlt2⟩).val := by
        have haux : ∀ (h₁ h₂ : ℕ+) (hh' : h₁ = h₂) (y₁ : Fin (C₂.size h₁))
            (y₂ : Fin (C₂.size h₂)), y₁.val = y₂.val → (C₂.π h₁ y₁).val = (C₂.π h₂ y₂).val := by
          rintro h₁ h₂ rfl y₁ y₂ hy; obtain rfl := Fin.ext hy; rfl
        exact haux h i.val.succPNat hi.symm (finCongr (hsize_eq h) x) ⟨x.val, hlt2⟩ rfl
      dsimp only at h2
      omega
    · have hc2 : Nat.card (C₂.toFissionTree.J (h + 1)) = 1 :=
        C₂.toFissionTree.card_J_eq_one_of_slope_lt
          (by change C₂.toFissionTree.slope < (h : ℕ) + 1; omega)
      let _ := C₂.toFissionTree.subsingleton_of_card_eq_one (h + 1) hc2
      exact Subsingleton.elim _ _
  exact hc_eq

instance instFiniteFissionTreeSlopeLeGraded (k : ℕ) (m : ℕ+) :
    Finite (FissionTreeSlopeLeGraded k m) :=
  Finite.of_injective encodeSlopeLe (injective_encodeSlopeLe k m)

/-! ### Lemma 4: Root-deletion bijection and iterated Euler transform bridge -/

/-- Level-`h` carrier of `fiberSubtree T k r`. -/
@[reducible] def fiberSubtreeJ (T : FissionTree) (k : ℕ) (r : T.J k.succPNat) (h : ℕ+) : Type :=
  TruncNode (h ≤ k.succPNat) {x : T.J h // ∀ hh : h ≤ k.succPNat, T.ancestor hh x = r}

/-- Fiber subtree of `T` above a node `r : T.J k.succPNat`, obtained by truncating above height
`k + 1`. -/
def fiberSubtree (T : FissionTree) (k : ℕ) (r : T.J k.succPNat) : FissionTree where
  J := fiberSubtreeJ T k r
  finiteJ _ := inferInstance
  π h x :=
    match x with
    | .below hh y =>
      if hh1 : h + 1 ≤ k.succPNat then
        TruncNode.below hh1 ⟨T.π h y.1, fun hle ↦ by
          rw [T.ancestor_step_left hle y.1]; exact y.2 _⟩
      else
        TruncNode.above hh1
    | .above hnot =>
      TruncNode.above fun hh1 ↦ hnot ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hh1)
  surjective_π h y := by
    rcases y with ⟨hh1, z⟩ | hnot
    · have hh : h ≤ k.succPNat := (Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hh1
      obtain ⟨w, hw⟩ := T.surjective_π h z.1
      refine ⟨TruncNode.below hh ⟨w, fun hle ↦ ?_⟩, ?_⟩
      · have hanc : T.ancestor hle w = T.ancestor hh1 (T.π h w) :=
          (T.ancestor_step_left hh1 w).symm
        rw [hanc, hw]
        exact z.2 hh1
      · dsimp only
        simp only [hh1, ↓reduceDIte]
        congr 1
        exact Subtype.ext hw
    · by_cases hh : h ≤ k.succPNat
      · have hnot' : ¬ ((h : ℕ) + 1 ≤ k + 1) := hnot
        have hh' : (h : ℕ) ≤ k + 1 := hh
        have heq : h = k.succPNat := le_antisymm hh (Subtype.mk_le_mk.mpr (by
          change k + 1 ≤ (h : ℕ); omega))
        subst heq
        refine ⟨TruncNode.below le_rfl ⟨r, fun _ ↦ T.ancestor_rec_zero _ r⟩, ?_⟩
        dsimp only
        simp only [hnot, ↓reduceDIte]
      · exact ⟨TruncNode.above hh, rfl⟩
  eventually_card_one := by
    refine ⟨k.succPNat, fun h hh ↦ ?_⟩
    by_cases hle : h ≤ k.succPNat
    · have heq : h = k.succPNat := le_antisymm hle hh
      subst heq
      exact card_eq_one_of_forall_eq
        (TruncNode.below le_rfl ⟨r, fun _ ↦ T.ancestor_rec_zero _ r⟩) fun x ↦ by
          rcases x with ⟨_, ⟨y, hy⟩⟩ | hnot
          · have hy0 := hy le_rfl; rw [T.ancestor_rec_zero] at hy0; subst hy0; rfl
          · exact absurd le_rfl hnot
    · exact card_eq_one_of_forall_eq (TruncNode.above hle) fun x ↦ by
        rcases x with ⟨hh', _⟩ | _ <;> [exact absurd hh' hle; rfl]

theorem fiberSubtree_π_below (T : FissionTree) (k : ℕ) (r : T.J k.succPNat)
    {h : ℕ+} (hh : h ≤ k.succPNat) (hh1 : h + 1 ≤ k.succPNat)
    (y : {x : T.J h // ∀ hh : h ≤ k.succPNat, T.ancestor hh x = r}) :
    (fiberSubtree T k r).π h (TruncNode.below hh y) =
      TruncNode.below hh1
        ⟨T.π h y.1, fun hle ↦ by rw [T.ancestor_step_left hle y.1]; exact y.2 _⟩ := by
  dsimp only [fiberSubtree]
  simp only [hh1, ↓reduceDIte]

theorem slope_fiberSubtree_le (T : FissionTree) (k : ℕ) (r : T.J k.succPNat) :
    (fiberSubtree T k r).slope ≤ k := by
  rw [FissionTree.slope_le_iff]
  exact card_eq_one_of_forall_eq
    (TruncNode.below le_rfl ⟨r, fun _ ↦ T.ancestor_rec_zero _ r⟩) fun x ↦ by
      rcases x with ⟨_, ⟨y, hy⟩⟩ | hnot
      · have hy0 := hy le_rfl; rw [T.ancestor_rec_zero] at hy0; subst hy0; rfl
      · exact absurd le_rfl hnot

theorem sum_numLeaves_fiberSubtree (T : FissionTree) (k : ℕ) [Fintype (T.J k.succPNat)] :
    (∑ r : T.J k.succPNat, (fiberSubtree T k r).numLeaves) = T.numLeaves := by
  have hk1 : (1 : ℕ+) ≤ k.succPNat := Subtype.mk_le_mk.mpr (Nat.succ_pos k)
  have e : (Σ r : T.J k.succPNat, fiberSubtreeJ T k r 1) ≃ T.J 1 :=
    { toFun := fun p ↦ match p.2 with
        | .below _ y => y.1
        | .above hnot => absurd hk1 hnot
      invFun := fun x ↦ ⟨T.ancestor hk1 x, TruncNode.below hk1 ⟨x, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨r, y⟩ ↦ by
        rcases y with ⟨_, ⟨x, hx⟩⟩ | hnot
        · have hx0 := hx hk1; subst hx0; rfl
        · exact absurd hk1 hnot
      right_inv := fun _ ↦ rfl }
  have hcard := Nat.card_congr e
  rw [Nat.card_sigma] at hcard
  exact hcard

/-- Finite index type for trees in a forest `μ : EulerSet (FissionTreeSlopeLeGraded k) n`. -/
abbrev ForestIdx (k : ℕ) (n : ℕ+) (μ : EulerSet (FissionTreeSlopeLeGraded k) n) : Type :=
  Σ p : μ.1.support, Fin (μ.1 p.1)

/-- Chosen representative fission tree for each forest entry. -/
noncomputable def forestRep {k : ℕ} {n : ℕ+} {μ : EulerSet (FissionTreeSlopeLeGraded k) n}
    (idx : ForestIdx k n μ) : FissionTree :=
  Classical.choose (FissionTreeClass.surjective_of idx.1.1.2.1)

theorem forestRep_class {k : ℕ} {n : ℕ+} {μ : EulerSet (FissionTreeSlopeLeGraded k) n}
    (idx : ForestIdx k n μ) : FissionTreeClass.of (forestRep idx) = idx.1.1.2.1 :=
  Classical.choose_spec (FissionTreeClass.surjective_of idx.1.1.2.1)

/-- Level-`h` carrier of `gluedForestTree k n μ`. -/
@[reducible] noncomputable def gluedForestTreeJ (k : ℕ) (n : ℕ+)
    (μ : EulerSet (FissionTreeSlopeLeGraded k) n) (h : ℕ+) : Type :=
  TruncNode (h ≤ k.succPNat) (Σ idx : ForestIdx k n μ, (forestRep idx).J h)

/-- Tree obtained by gluing a nonempty forest `μ : EulerSet (FissionTreeSlopeLeGraded k) n` at a
new common root at height `k + 2`. -/
noncomputable def gluedForestTree (k : ℕ) (n : ℕ+)
    (μ : EulerSet (FissionTreeSlopeLeGraded k) n) : FissionTree :=
  have hne_idx : Nonempty (ForestIdx k n μ) := by
    by_contra hemp
    have hzero : μ.1 = 0 := by
      ext p; by_contra hp
      exact hemp ⟨⟨⟨p, Finsupp.mem_support_iff.mpr hp⟩, ⟨0, Nat.pos_of_ne_zero hp⟩⟩⟩
    have hw := μ.2; rw [hzero, gradedWeight_zero] at hw
    have := n.pos; omega
  { J := gluedForestTreeJ k n μ
    finiteJ := fun h ↦ by
      let _ : ∀ idx : ForestIdx k n μ, Finite ((forestRep idx).J h) :=
        fun idx ↦ (forestRep idx).finiteJ h
      exact inferInstance
    π := fun h x ↦
      match x with
      | .below _ ⟨idx, y⟩ =>
        if hh1 : h + 1 ≤ k.succPNat then
          TruncNode.below hh1 ⟨idx, (forestRep idx).π h y⟩
        else
          TruncNode.above hh1
      | .above hnot =>
        TruncNode.above fun hh1 ↦ hnot ((Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hh1)
    surjective_π := fun h y ↦ by
      rcases y with ⟨hh1, ⟨idx, z⟩⟩ | hnot
      · have hh : h ≤ k.succPNat := (Subtype.mk_le_mk.mpr (Nat.le_succ _)).trans hh1
        obtain ⟨w, rfl⟩ := (forestRep idx).surjective_π h z
        refine ⟨TruncNode.below hh ⟨idx, w⟩, ?_⟩
        dsimp only
        simp only [hh1, ↓reduceDIte]
      · by_cases hh : h ≤ k.succPNat
        · obtain ⟨idx⟩ := hne_idx
          obtain ⟨w⟩ := (forestRep idx).nonempty_J h
          refine ⟨TruncNode.below hh ⟨idx, w⟩, ?_⟩
          dsimp only
          simp only [hnot, ↓reduceDIte]
        · exact ⟨TruncNode.above hh, rfl⟩
    eventually_card_one := by
      refine ⟨(k + 1).succPNat, fun h hh ↦ ?_⟩
      have hnot : ¬ (h ≤ k.succPNat) := fun hle ↦ by
        have h1 : k + 2 ≤ (h : ℕ) := hh
        have h2 : (h : ℕ) ≤ k + 1 := hle
        omega
      exact card_eq_one_of_forall_eq (TruncNode.above hnot) fun x ↦ by
        rcases x with ⟨hle, _⟩ | _ <;> [exact absurd hle hnot; rfl] }

theorem gluedForestTree_π_below (k : ℕ) (n : ℕ+) (μ : EulerSet (FissionTreeSlopeLeGraded k) n)
    {h : ℕ+} (hh : h ≤ k.succPNat) (hh1 : h + 1 ≤ k.succPNat)
    (idx : ForestIdx k n μ) (y : (forestRep idx).J h) :
    (gluedForestTree k n μ).π h (TruncNode.below hh ⟨idx, y⟩) =
      TruncNode.below hh1 ⟨idx, (forestRep idx).π h y⟩ := by
  dsimp only [gluedForestTree]
  simp only [hh1, ↓reduceDIte]

/-- Forward map of Lemma 4: split a fission tree of slope `≤ k + 1` into the multiset of its
height-`(k + 1)` fiber subtrees. -/
noncomputable def splitAtRoot (k : ℕ) (n : ℕ+)
    (c : {c : FissionTreeClass // c.slope ≤ k + 1 ∧ c.numLeaves = (n : ℕ)}) :
    EulerSet (FissionTreeSlopeLeGraded k) n :=
  let T := Classical.choose (FissionTreeClass.surjective_of c.1)
  have hT : FissionTreeClass.of T = c.1 :=
    Classical.choose_spec (FissionTreeClass.surjective_of c.1)
  let _ : Fintype (T.J k.succPNat) := Fintype.ofFinite _
  let term : T.J k.succPNat → (Σ m : ℕ+, FissionTreeSlopeLeGraded k m) →₀ ℕ := fun r ↦
    Finsupp.single
      ⟨⟨(fiberSubtree T k r).numLeaves, (fiberSubtree T k r).one_le_numLeaves⟩,
        ⟨FissionTreeClass.of (fiberSubtree T k r),
          by rw [FissionTreeClass.slope_of]; exact slope_fiberSubtree_le T k r,
          by rw [FissionTreeClass.numLeaves_of]; rfl⟩⟩
      1
  ⟨∑ r : T.J k.succPNat, term r, by
    rw [gradedWeight_def,
      finsupp_sum_finset_sum (s := Finset.univ) (f := term) (g := fun x m ↦ m * (x.1 : ℕ))
        (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have hsum : (∑ r : T.J k.succPNat, (term r).sum fun x m ↦ m * (x.1 : ℕ)) =
        ∑ r : T.J k.succPNat, (fiberSubtree T k r).numLeaves :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [term]
        rw [Finsupp.sum_single_index (zero_mul _), one_mul]
        rfl
    rw [hsum, sum_numLeaves_fiberSubtree, ← FissionTreeClass.numLeaves_of, hT, c.2.2]⟩

/-- Inverse map of Lemma 4: glue a forest of slope-`≤ k` fission trees at a common root. -/
noncomputable def glueAtRoot (k : ℕ) (n : ℕ+)
    (μ : EulerSet (FissionTreeSlopeLeGraded k) n) :
    {c : FissionTreeClass // c.slope ≤ k + 1 ∧ c.numLeaves = (n : ℕ)} :=
  let G := gluedForestTree k n μ
  ⟨FissionTreeClass.of G, by
    rw [FissionTreeClass.slope_of, FissionTree.slope_le_iff]
    have hnot : ¬ ((k + 1).succPNat ≤ k.succPNat) := fun hle ↦ by
      have : k + 2 ≤ k + 1 := hle; omega
    exact card_eq_one_of_forall_eq (TruncNode.above hnot) fun x ↦ by
      rcases x with ⟨hle, _⟩ | _ <;> [exact absurd hle hnot; rfl], by
    classical
    rw [FissionTreeClass.numLeaves_of, FissionTree.numLeaves_def]
    change Nat.card (gluedForestTreeJ k n μ 1) = (n : ℕ)
    have hk1 : (1 : ℕ+) ≤ k.succPNat := Subtype.mk_le_mk.mpr (Nat.succ_pos k)
    have e : gluedForestTreeJ k n μ 1 ≃
        Σ p : μ.1.support,
          Σ i : Fin (μ.1 p.1), (forestRep ⟨p, i⟩).J 1 :=
      { toFun := fun x ↦ match x with
          | .below _ ⟨⟨p, i⟩, y⟩ => ⟨p, i, y⟩
          | .above hnot => absurd hk1 hnot
        invFun := fun ⟨p, i, y⟩ ↦ TruncNode.below hk1 ⟨⟨p, i⟩, y⟩
        left_inv := fun x ↦ by
          rcases x with ⟨_, ⟨⟨_, _⟩, _⟩⟩ | hnot <;> [rfl; exact absurd hk1 hnot]
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    have hcard_p : ∀ p : μ.1.support,
        Nat.card (Σ i : Fin (μ.1 p.1), (forestRep ⟨p, i⟩).J 1) = μ.1 p.1 * (p.1.1 : ℕ) := by
      intro p
      rw [Nat.card_sigma]
      have hterm : ∀ i : Fin (μ.1 p.1), Nat.card ((forestRep ⟨p, i⟩).J 1) = (p.1.1 : ℕ) :=
        fun i ↦ by
          rw [← FissionTree.numLeaves_def, ← FissionTreeClass.numLeaves_of, forestRep_class ⟨p, i⟩,
            p.1.2.2.2]
      simp [hterm]
    simp_rw [hcard_p]
    rw [Finset.sum_coe_sort μ.1.support (fun p ↦ μ.1 p * (p.1 : ℕ))]
    exact μ.2⟩

theorem glueAtRoot_splitAtRoot (k : ℕ) (n : ℕ+)
    (c : {c : FissionTreeClass // c.slope ≤ k + 1 ∧ c.numLeaves = (n : ℕ)}) :
    glueAtRoot k n (splitAtRoot k n c) = c := by
  classical
  apply Subtype.ext
  let T := Classical.choose (FissionTreeClass.surjective_of c.1)
  have hT : FissionTreeClass.of T = c.1 :=
    Classical.choose_spec (FissionTreeClass.surjective_of c.1)
  let _ : Fintype (T.J k.succPNat) := Fintype.ofFinite _
  let μ := splitAtRoot k n c
  change FissionTreeClass.of (gluedForestTree k n μ) = c.1
  rw [← hT, FissionTreeClass.of_eq_iff]
  let tag : T.J k.succPNat → Σ m : ℕ+, FissionTreeSlopeLeGraded k m := fun r ↦
    ⟨⟨(fiberSubtree T k r).numLeaves, (fiberSubtree T k r).one_le_numLeaves⟩,
      ⟨FissionTreeClass.of (fiberSubtree T k r),
        by rw [FissionTreeClass.slope_of]; exact slope_fiberSubtree_le T k r,
        by rw [FissionTreeClass.numLeaves_of]; rfl⟩⟩
  let fibSet : (Σ m : ℕ+, FissionTreeSlopeLeGraded k m) → Finset (T.J k.succPNat) :=
    fun p ↦ Finset.univ.filter (fun r ↦ tag r = p)
  have hμ_apply : ∀ p, μ.1 p = (fibSet p).card := by
    intro p
    change (∑ r : T.J k.succPNat, Finsupp.single (tag r) 1) p = (fibSet p).card
    rw [finsupp_finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
    rfl
  have hmem_supp : ∀ r : T.J k.succPNat, tag r ∈ μ.1.support := fun r ↦ by
    rw [Finsupp.mem_support_iff, hμ_apply]
    exact Finset.card_ne_zero.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let eIdx : ForestIdx k n μ ≃ T.J k.succPNat :=
    { toFun := fun ⟨p, i⟩ ↦
        (((fibSet p.1).equivFinOfCardEq (hμ_apply p.1).symm).symm i).1
      invFun := fun r ↦
        ⟨⟨tag r, hmem_supp r⟩, (fibSet (tag r)).equivFinOfCardEq (hμ_apply (tag r)).symm
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      left_inv := fun ⟨⟨p1, hp_mem⟩, i⟩ ↦ by
        dsimp only
        let r_el := ((fibSet p1).equivFinOfCardEq (hμ_apply p1).symm).symm i
        have hp : tag r_el.1 = p1 := (Finset.mem_filter.mp r_el.2).2
        have haux : ∀ (q1 q2 : Σ m : ℕ+, FissionTreeSlopeLeGraded k m) (hq : q1 = q2)
            (h1 : q1 ∈ μ.1.support) (h2 : q2 ∈ μ.1.support) (j : Fin (μ.1 q1)),
            (⟨⟨q2, h2⟩, ((fibSet q2).equivFinOfCardEq (hμ_apply q2).symm)
              ⟨(((fibSet q1).equivFinOfCardEq (hμ_apply q1).symm).symm j).1,
                by rw [← hq]; exact (((fibSet q1).equivFinOfCardEq (hμ_apply q1).symm).symm j).2⟩⟩ :
              ForestIdx k n μ) = ⟨⟨q1, h1⟩, j⟩ := by
          rintro q1 q2 rfl h1 h2 j
          exact Sigma.ext (Subtype.ext rfl)
            (heq_of_eq (((fibSet q1).equivFinOfCardEq (hμ_apply q1).symm).apply_symm_apply j))
        exact haux p1 (tag r_el.1) hp.symm hp_mem (hmem_supp r_el.1) i
      right_inv := fun r ↦ by
        dsimp only
        exact congrArg Subtype.val
          (((fibSet (tag r)).equivFinOfCardEq (hμ_apply (tag r)).symm).symm_apply_apply
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩) }
  have htag_eIdx : ∀ idx : ForestIdx k n μ, tag (eIdx idx) = idx.1.1 := fun ⟨p, i⟩ ↦
    (Finset.mem_filter.mp (((fibSet p.1).equivFinOfCardEq
      (hμ_apply p.1).symm |>.symm i).2)).2
  have hIsoIdx : ∀ idx : ForestIdx k n μ, (forestRep idx).Iso (fiberSubtree T k (eIdx idx)) :=
    fun idx ↦ by
      apply Classical.choice
      rw [← FissionTreeClass.of_eq_iff, forestRep_class idx]
      exact congrArg (fun q ↦ q.2.1) (htag_eIdx idx).symm
  let levelMap : ∀ h : ℕ+, gluedForestTreeJ k n μ h ≃ T.J h := fun h ↦
    if hh : h ≤ k.succPNat then
      { toFun := fun x ↦
          let x' : gluedForestTreeJ k n μ h := x
          match x' with
          | .below _ ⟨idx, y⟩ =>
            match (hIsoIdx idx).levelEquiv h y with
            | .below _ z => z.1
            | .above hnot => absurd hh hnot
          | .above hnot => absurd hh hnot
        invFun := fun z ↦
          TruncNode.below hh ⟨eIdx.symm (T.ancestor hh z),
            ((hIsoIdx (eIdx.symm (T.ancestor hh z))).levelEquiv h).symm
              (TruncNode.below hh ⟨z, fun _ ↦ by rw [eIdx.apply_symm_apply]⟩)⟩
        left_inv := fun x ↦ by
          rcases x with ⟨_, ⟨idx, y⟩⟩ | hnot
          · dsimp only
            cases hy : (hIsoIdx idx).levelEquiv h y with
            | above hnot => exact absurd hh hnot
            | below _ z =>
              dsimp only
              have hr : eIdx.symm (T.ancestor hh z.1) = idx := eIdx.injective (by
                rw [eIdx.apply_symm_apply, z.2 hh])
              have hgen : ∀ (idx' : ForestIdx k n μ) (hidx : idx' = idx),
                  (⟨idx', ((hIsoIdx idx').levelEquiv h).symm
                    (TruncNode.below hh ⟨z.1, fun hle ↦ by rw [hidx]; exact z.2 hle⟩)⟩ :
                    Σ j : ForestIdx k n μ, (forestRep j).J h) = ⟨idx, y⟩ := by
                rintro idx' rfl
                rw [← hy, ((hIsoIdx idx').levelEquiv h).symm_apply_apply]
              exact congrArg (TruncNode.below hh) (hgen _ hr)
          · exact absurd hh hnot
        right_inv := fun z ↦ by
          dsimp only
          set idx' := eIdx.symm (T.ancestor hh z)
          have happl : ((hIsoIdx idx').levelEquiv h)
              (((hIsoIdx idx').levelEquiv h).symm
                (TruncNode.below hh ⟨z, fun _ ↦ by rw [eIdx.apply_symm_apply]⟩)) =
              TruncNode.below hh ⟨z, fun _ ↦ by rw [eIdx.apply_symm_apply]⟩ :=
            ((hIsoIdx idx').levelEquiv h).apply_symm_apply _
          rw [happl] }
    else
      have hsT : T.slope ≤ k + 1 := by rw [← FissionTreeClass.slope_of, hT]; exact c.2.1
      let _ := T.subsingleton_of_card_eq_one h (T.card_J_eq_one_of_slope_lt (by
        change ¬ ((h : ℕ) ≤ k + 1) at hh; omega))
      equivOfForallEq
        (TruncNode.above hh) (fun x ↦ by rcases x with ⟨hle, _⟩ | _ <;> [exact absurd hle hh; rfl])
        (Classical.choice (T.nonempty_J h)) (fun _ ↦ Subsingleton.elim _ _)
  refine ⟨{ levelEquiv := levelMap, comm := fun h x ↦ ?_ }⟩
  rcases x with ⟨hh, ⟨idx, y⟩⟩ | hnot
  · by_cases hh1 : h + 1 ≤ k.succPNat
    · have hcomm := (hIsoIdx idx).comm h y
      cases hy : (hIsoIdx idx).levelEquiv h y with
      | above hnot => exact absurd hh hnot
      | below _ z =>
        rw [hy, fiberSubtree_π_below T k (eIdx idx) hh hh1 z] at hcomm
        have hLHS1 : levelMap (h + 1) ((gluedForestTree k n μ).π h (TruncNode.below hh ⟨idx, y⟩)) =
            match (hIsoIdx idx).levelEquiv (h + 1) ((forestRep idx).π h y) with
            | .below _ z => z.1
            | .above hnot => absurd hh1 hnot := by
          rw [gluedForestTree_π_below k n μ hh hh1 idx y]
          dsimp only [levelMap]
          simp only [hh1, ↓reduceDIte]
          rw [Equiv.coe_fn_mk]
          dsimp only
          cases ((hIsoIdx idx).levelEquiv (h + 1)) ((forestRep idx).π h y) with
          | below _ z => rfl
          | above hnot => exact absurd hh1 hnot
        have hLHS : levelMap (h + 1) ((gluedForestTree k n μ).π h (TruncNode.below hh ⟨idx, y⟩)) =
            T.π h z.1 := by
          rw [hLHS1, hcomm]
        have hRHS1 : levelMap h (TruncNode.below hh ⟨idx, y⟩) =
            match (hIsoIdx idx).levelEquiv h y with
            | .below _ z => z.1
            | .above hnot => absurd hh hnot := by
          dsimp only [levelMap]
          simp only [hh, ↓reduceDIte]
          rw [Equiv.coe_fn_mk]
        have hRHS : T.π h (levelMap h (TruncNode.below hh ⟨idx, y⟩)) = T.π h z.1 := by
          rw [hRHS1, hy]
        exact hLHS.trans hRHS.symm
    · have hsT : T.slope ≤ k + 1 := by rw [← FissionTreeClass.slope_of, hT]; exact c.2.1
      have hh1' : ¬ ((h : ℕ) + 1 ≤ k + 1) := hh1
      let _ := T.subsingleton_of_card_eq_one (h + 1) (T.card_J_eq_one_of_slope_lt (by
        change T.slope < (h : ℕ) + 1; omega))
      exact Subsingleton.elim _ _
  · have hsT : T.slope ≤ k + 1 := by rw [← FissionTreeClass.slope_of, hT]; exact c.2.1
    have h1 : ¬ ((h : ℕ) + 1 ≤ k + 1) := fun hle ↦ by
      change ¬ ((h : ℕ) ≤ k + 1) at hnot
      omega
    let _ := T.subsingleton_of_card_eq_one (h + 1) (T.card_J_eq_one_of_slope_lt (by
      change T.slope < (h : ℕ) + 1; omega))
    exact Subsingleton.elim _ _

theorem splitAtRoot_glueAtRoot (k : ℕ) (n : ℕ+)
    (μ : EulerSet (FissionTreeSlopeLeGraded k) n) :
    splitAtRoot k n (glueAtRoot k n μ) = μ := by
  classical
  apply Subtype.ext
  let G := gluedForestTree k n μ
  let T := Classical.choose (FissionTreeClass.surjective_of (FissionTreeClass.of G))
  have hT : FissionTreeClass.of T = FissionTreeClass.of G :=
    Classical.choose_spec (FissionTreeClass.surjective_of (FissionTreeClass.of G))
  obtain ⟨eTG⟩ := FissionTreeClass.of_eq_iff.mp hT
  have hrep_slope : ∀ idx : ForestIdx k n μ, (forestRep idx).slope ≤ k := fun idx ↦ by
    rw [← FissionTreeClass.slope_of, forestRep_class idx]; exact idx.1.1.2.2.1
  let repRoot : ∀ idx : ForestIdx k n μ, (forestRep idx).J k.succPNat := fun idx ↦
    Classical.choice ((forestRep idx).nonempty_J k.succPNat)
  have hrep_sub : ∀ idx : ForestIdx k n μ, Subsingleton ((forestRep idx).J k.succPNat) := fun idx ↦
    (forestRep idx).subsingleton_of_card_eq_one k.succPNat
      (((forestRep idx).slope_le_iff k).mp (hrep_slope idx))
  let eRoot : ForestIdx k n μ ≃ T.J k.succPNat :=
    { toFun := fun idx ↦
        eTG.symm.levelEquiv k.succPNat (TruncNode.below le_rfl ⟨idx, repRoot idx⟩)
      invFun := fun r ↦
        let yG : gluedForestTreeJ k n μ k.succPNat := eTG.levelEquiv k.succPNat r
        match yG with
        | .below _ p => p.1
        | .above hnot => absurd le_rfl hnot
      left_inv := fun idx ↦ by
        dsimp only
        have h1 : eTG.levelEquiv k.succPNat
            (eTG.symm.levelEquiv k.succPNat (TruncNode.below le_rfl ⟨idx, repRoot idx⟩)) =
            TruncNode.below le_rfl ⟨idx, repRoot idx⟩ :=
          (eTG.levelEquiv k.succPNat).apply_symm_apply _
        rw [h1]
      right_inv := fun r ↦ by
        dsimp only
        cases hy : eTG.levelEquiv k.succPNat r with
        | above hnot => exact absurd le_rfl hnot
        | below _ q =>
          rcases q with ⟨idx, y⟩
          let _ := hrep_sub idx
          have hy_def : y = repRoot idx := Subsingleton.elim _ _
          subst hy_def
          rw [← hy]
          exact (eTG.levelEquiv k.succPNat).symm_apply_apply r }
  have hancG : ∀ (h : ℕ+) (hh : h ≤ k.succPNat) (idx : ForestIdx k n μ) (x : (forestRep idx).J h),
      ∃ y : (forestRep idx).J k.succPNat,
        G.ancestor hh (TruncNode.below hh ⟨idx, x⟩) = TruncNode.below le_rfl ⟨idx, y⟩ := by
    intro h hh idx x
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (h : ℕ) + d = k + 1 := ⟨k + 1 - (h : ℕ), by
      have : (h : ℕ) ≤ k + 1 := hh; omega⟩
    induction d generalizing h x with
    | zero =>
      have heq : h = k.succPNat := Subtype.ext (by change (h : ℕ) = k + 1; omega)
      subst heq
      exact ⟨x, G.ancestor_rec_zero _ _⟩
    | succ d ih =>
      have hh1 : h + 1 ≤ k.succPNat := Subtype.mk_le_mk.mpr (by
        change (h : ℕ) + 1 ≤ k + 1; omega)
      have hd' : ((h + 1 : ℕ+) : ℕ) + d = k + 1 := by
        change (h : ℕ) + 1 + d = k + 1; omega
      obtain ⟨y, hy⟩ := ih (h + 1) hh1 ((forestRep idx).π h x) hd'
      refine ⟨y, ?_⟩
      have hstep : G.ancestor hh (TruncNode.below hh ⟨idx, x⟩) =
          G.ancestor hh1 (G.π h (TruncNode.below hh ⟨idx, x⟩)) :=
        (G.ancestor_step_left hh1 (TruncNode.below hh ⟨idx, x⟩)).symm
      rw [hstep, gluedForestTree_π_below k n μ hh hh1 idx x, hy]
  have hIsoFiber : ∀ idx : ForestIdx k n μ, (fiberSubtree T k (eRoot idx)).Iso (forestRep idx) := by
    intro idx
    have hfst_eq : ∀ {h : ℕ+} (hh : h ≤ k.succPNat) (z : T.J h), T.ancestor hh z = eRoot idx →
        ∃ u : (forestRep idx).J h, eTG.levelEquiv h z = TruncNode.below hh ⟨idx, u⟩ := by
      intro h hh z hz
      have hcomm := eTG.ancestor_comm hh z
      rw [hz] at hcomm
      have heRoot : eTG.levelEquiv k.succPNat (eRoot idx) =
          TruncNode.below le_rfl ⟨idx, repRoot idx⟩ :=
        (eTG.levelEquiv k.succPNat).apply_symm_apply _
      rw [heRoot] at hcomm
      cases hzG : eTG.levelEquiv h z with
      | above hnot => exact absurd hh hnot
      | below _ q =>
        rcases q with ⟨idx', u⟩
        rw [hzG] at hcomm
        obtain ⟨y', hy'⟩ := hancG h hh idx' u
        rw [hy'] at hcomm
        injection hcomm with h1
        have hidx : idx' = idx := (congrArg Sigma.fst h1).symm
        subst hidx
        exact ⟨u, rfl⟩
    let levelEquivFiber : ∀ h : ℕ+, (fiberSubtree T k (eRoot idx)).J h ≃ (forestRep idx).J h :=
      fun h ↦ by
        by_cases hh : h ≤ k.succPNat
        · exact
            { toFun := fun x ↦
                let x' : fiberSubtreeJ T k (eRoot idx) h := x
                match x' with
                | .below _ z => Classical.choose (hfst_eq hh z.1 (z.2 hh))
                | .above hnot => absurd hh hnot
              invFun := fun u ↦ TruncNode.below hh
                ⟨eTG.symm.levelEquiv h (TruncNode.below hh ⟨idx, u⟩), fun hle ↦ by
                  apply (eTG.levelEquiv k.succPNat).injective
                  have hinv_eq : eTG.levelEquiv h
                      (eTG.symm.levelEquiv h (TruncNode.below hh ⟨idx, u⟩)) =
                      TruncNode.below hh ⟨idx, u⟩ :=
                    (eTG.levelEquiv h).apply_symm_apply _
                  rw [eTG.ancestor_comm, hinv_eq]
                  obtain ⟨y', hy'⟩ := hancG h hh idx u
                  rw [hy']
                  have heRoot : eTG.levelEquiv k.succPNat (eRoot idx) =
                      TruncNode.below le_rfl ⟨idx, repRoot idx⟩ :=
                    (eTG.levelEquiv k.succPNat).apply_symm_apply _
                  rw [heRoot]
                  let _ := hrep_sub idx
                  congr 3; exact Subsingleton.elim _ _⟩
              left_inv := fun x ↦ by
                rcases x with ⟨_, z⟩ | hnot
                · dsimp only
                  congr 1
                  apply Subtype.ext
                  apply (eTG.levelEquiv h).injective
                  have hinv_eq : eTG.levelEquiv h
                      (eTG.symm.levelEquiv h
                        (TruncNode.below hh ⟨idx, Classical.choose (hfst_eq hh z.1 (z.2 hh))⟩)) =
                      TruncNode.below hh ⟨idx, Classical.choose (hfst_eq hh z.1 (z.2 hh))⟩ :=
                    (eTG.levelEquiv h).apply_symm_apply _
                  rw [hinv_eq]
                  exact (Classical.choose_spec (hfst_eq hh z.1 (z.2 hh))).symm
                · exact absurd hh hnot
              right_inv := fun u ↦ by
                dsimp only
                generalize_proofs p1
                have hspec := Classical.choose_spec p1
                have hinv_eq : eTG.levelEquiv h
                    (eTG.symm.levelEquiv h (TruncNode.below hh ⟨idx, u⟩)) =
                    TruncNode.below hh ⟨idx, u⟩ :=
                  (eTG.levelEquiv h).apply_symm_apply _
                have hcomb : (TruncNode.below hh ⟨idx, Classical.choose p1⟩ :
                    gluedForestTreeJ k n μ h) =
                    TruncNode.below hh ⟨idx, u⟩ := hspec.symm.trans hinv_eq
                injection hcomb with h1
                exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2 }
        · let _ := (forestRep idx).subsingleton_of_card_eq_one h
            ((forestRep idx).card_J_eq_one_of_slope_lt (by
              have := hrep_slope idx; change ¬ ((h : ℕ) ≤ k + 1) at hh; omega))
          exact equivOfForallEq
            (TruncNode.above hh)
            (fun x ↦ by rcases x with ⟨hle, _⟩ | _ <;> [exact absurd hle hh; rfl])
            (Classical.choice ((forestRep idx).nonempty_J h)) (fun _ ↦ Subsingleton.elim _ _)
    refine { levelEquiv := levelEquivFiber, comm := fun h y ↦ ?_ }
    rcases y with ⟨hh, z⟩ | hnot
    · by_cases hh1 : h + 1 ≤ k.succPNat
      · have hLHS : levelEquivFiber (h + 1)
            ((fiberSubtree T k (eRoot idx)).π h (TruncNode.below hh z)) =
            levelEquivFiber (h + 1)
              (TruncNode.below hh1 ⟨T.π h z.1, fun hle ↦ by
                rw [T.ancestor_step_left hle z.1]; exact z.2 _⟩) :=
          congrArg (levelEquivFiber (h + 1))
            (fiberSubtree_π_below T k (eRoot idx) hh hh1 z)
        rw [hLHS]
        dsimp only [levelEquivFiber]
        simp only [hh1, hh, ↓reduceDIte]
        have hs1 := Classical.choose_spec
          (hfst_eq hh1 (T.π h z.1) (by rw [T.ancestor_step_left hh1 z.1]; exact z.2 _))
        have hs2 := Classical.choose_spec (hfst_eq hh z.1 (z.2 hh))
        have hcomm := eTG.comm h z.1
        rw [hs1, hs2, gluedForestTree_π_below k n μ hh hh1 idx _] at hcomm
        injection hcomm with h1
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      · have hh1' : ¬ ((h : ℕ) + 1 ≤ k + 1) := hh1
        let _ := (forestRep idx).subsingleton_of_card_eq_one (h + 1)
          ((forestRep idx).card_J_eq_one_of_slope_lt (by
            have := hrep_slope idx; change (forestRep idx).slope < (h : ℕ) + 1; omega))
        exact Subsingleton.elim _ _
    · have h1 : ¬ ((h : ℕ) + 1 ≤ k + 1) := fun hle ↦ by
        change ¬ ((h : ℕ) ≤ k + 1) at hnot
        omega
      let _ := (forestRep idx).subsingleton_of_card_eq_one (h + 1)
        ((forestRep idx).card_J_eq_one_of_slope_lt (by
          have := hrep_slope idx; change (forestRep idx).slope < (h : ℕ) + 1; omega))
      exact Subsingleton.elim _ _
  have htag_eq : ∀ idx : ForestIdx k n μ,
      (⟨(⟨(fiberSubtree T k (eRoot idx)).numLeaves,
          (fiberSubtree T k (eRoot idx)).one_le_numLeaves⟩ : ℕ+),
        (⟨FissionTreeClass.of (fiberSubtree T k (eRoot idx)),
          by rw [FissionTreeClass.slope_of]; exact slope_fiberSubtree_le T k (eRoot idx),
          (FissionTreeClass.numLeaves_of (fiberSubtree T k (eRoot idx))).trans rfl⟩ :
          FissionTreeSlopeLeGraded k
            ⟨(fiberSubtree T k (eRoot idx)).numLeaves,
              (fiberSubtree T k (eRoot idx)).one_le_numLeaves⟩)⟩ :
        Σ m : ℕ+, FissionTreeSlopeLeGraded k m) = idx.1.1 := by
    intro idx
    have hclass : FissionTreeClass.of (fiberSubtree T k (eRoot idx)) = idx.1.1.2.1 := by
      rw [← forestRep_class idx, FissionTreeClass.of_eq_iff]; exact ⟨hIsoFiber idx⟩
    have hleaves : (fiberSubtree T k (eRoot idx)).numLeaves = (idx.1.1.1 : ℕ) := by
      rw [← FissionTreeClass.numLeaves_of, hclass]; exact idx.1.1.2.2.2
    have hm : (⟨(fiberSubtree T k (eRoot idx)).numLeaves,
        (fiberSubtree T k (eRoot idx)).one_le_numLeaves⟩ : ℕ+) = idx.1.1.1 := Subtype.ext hleaves
    have hsub : ∀ (m₁ m₂ : ℕ+) (hm' : m₁ = m₂)
        (a : FissionTreeSlopeLeGraded k m₁) (b : FissionTreeSlopeLeGraded k m₂),
        a.1 = b.1 → a ≍ b := by
      rintro m₁ m₂ rfl ⟨a1, ha⟩ ⟨b1, hb⟩ hab
      dsimp at hab
      subst hab
      rfl
    exact Sigma.ext hm (hsub _ _ hm _ _ hclass)
  have hsum_eq :
      (∑ idx : ForestIdx k n μ,
        (Finsupp.single
          (⟨(⟨(fiberSubtree T k (eRoot idx)).numLeaves,
              (fiberSubtree T k (eRoot idx)).one_le_numLeaves⟩ : ℕ+),
            (⟨FissionTreeClass.of (fiberSubtree T k (eRoot idx)),
              by rw [FissionTreeClass.slope_of]; exact slope_fiberSubtree_le T k (eRoot idx),
              (FissionTreeClass.numLeaves_of (fiberSubtree T k (eRoot idx))).trans rfl⟩ :
              FissionTreeSlopeLeGraded k
                ⟨(fiberSubtree T k (eRoot idx)).numLeaves,
                  (fiberSubtree T k (eRoot idx)).one_le_numLeaves⟩)⟩ :
            Σ m : ℕ+, FissionTreeSlopeLeGraded k m)
          1 : (Σ m : ℕ+, FissionTreeSlopeLeGraded k m) →₀ ℕ)) =
      ∑ idx : ForestIdx k n μ,
        (Finsupp.single idx.1.1 1 : (Σ m : ℕ+, FissionTreeSlopeLeGraded k m) →₀ ℕ) :=
    Finset.sum_congr rfl fun idx _ ↦
      congrArg (fun q ↦ (Finsupp.single q 1 : _ →₀ ℕ)) (htag_eq idx)
  dsimp only [splitAtRoot, glueAtRoot]
  let _ : Fintype (T.J k.succPNat) := Fintype.ofFinite _
  change (∑ r : T.J k.succPNat,
      Finsupp.single
        (⟨⟨(fiberSubtree T k r).numLeaves, (fiberSubtree T k r).one_le_numLeaves⟩,
          ⟨FissionTreeClass.of (fiberSubtree T k r),
            by rw [FissionTreeClass.slope_of]; exact slope_fiberSubtree_le T k r,
            by rw [FissionTreeClass.numLeaves_of]; rfl⟩⟩ :
          Σ m : ℕ+, FissionTreeSlopeLeGraded k m) 1) = μ.1
  rw [← eRoot.sum_comp, hsum_eq]
  ext p
  rw [finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  have eFib : {idx : ForestIdx k n μ // idx.1.1 = p} ≃ Fin (μ.1 p) :=
    { toFun := fun ⟨⟨⟨_, _⟩, i⟩, hq⟩ ↦ hq.symm ▸ i
      invFun := fun i ↦
        ⟨⟨⟨p, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))⟩, i⟩, rfl⟩
      left_inv := fun ⟨⟨⟨_, _⟩, i⟩, hq⟩ ↦ by dsimp only at hq; subst hq; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_fin]

/-- **Lemma 4 (root-deletion forest bijection)**: for every `k : ℕ` and `n : ℕ+`, isomorphism
classes of untwisted multiplicity-1 fission trees of slope `≤ k + 1` with `n` leaves are in
canonical bijection with weight-`n` elements of the Euler transform of slope-`≤ k` classes. -/
noncomputable def fissionTreeSlopeLeSuccEquivEulerSet (k : ℕ) (n : ℕ+) :
    {c : FissionTreeClass // c.slope ≤ k + 1 ∧ c.numLeaves = (n : ℕ)} ≃
      EulerSet (FissionTreeSlopeLeGraded k) n where
  toFun := splitAtRoot k n
  invFun := glueAtRoot k n
  left_inv := glueAtRoot_splitAtRoot k n
  right_inv := splitAtRoot_glueAtRoot k n

/-- Congruence of `EulerSet` under degreewise equivalences of positively graded families. -/
noncomputable def eulerSetCongr {A B : ℕ+ → Type*} (e : ∀ j : ℕ+, A j ≃ B j) (n : ℕ+) :
    EulerSet A n ≃ EulerSet B n :=
  let eSigma : (Σ j : ℕ+, A j) ≃ (Σ j : ℕ+, B j) := Equiv.sigmaCongrRight e
  (Finsupp.equivCongrLeft eSigma).subtypeEquiv fun μ ↦ by
    rw [Finsupp.equivCongrLeft_apply, gradedWeight_def, gradedWeight_def,
      Finsupp.sum_equivMapDomain]
    rfl

theorem slope_zero_numLeaves_eq_one {c : FissionTreeClass}
    (hs : c.slope ≤ 0) : c.numLeaves = 1 := by
  obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
  rw [FissionTreeClass.slope_of, Nat.le_zero, FissionTree.slope_eq_zero_iff] at hs
  rw [FissionTreeClass.numLeaves_of]
  exact hs

/-- **Iterated Euler transform equivalence**: for every `k : ℕ` and `n : ℕ+`, isomorphism classes
of untwisted multiplicity-1 fission trees of slope `≤ k` with `n` leaves are in bijection with
weight-`n` elements of `Euler^k({1})`. -/
noncomputable def fissionTreeSlopeLeEquivIteratedEulerSet :
    (k : ℕ) → (n : ℕ+) →
      {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = (n : ℕ)} ≃
        iteratedEulerSet k seedGradedSet n
  | 0, ⟨1, _⟩ =>
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦
        have hpos : 0 < Nat.card {c : FissionTreeClass // c.slope ≤ 0 ∧ c.numLeaves = 1} := by
          rw [← Phi_def, Phi_zero, phi_zero_one]; omega
        Classical.choice (Nat.card_pos_iff.mp hpos).1
      left_inv := fun _ ↦ by
        obtain ⟨hsub, _⟩ :=
          Nat.card_eq_one_iff_unique.mp (by rw [← Phi_def, Phi_zero, phi_zero_one])
        exact hsub.elim _ _
      right_inv := fun x ↦ by cases x; rfl }
  | 0, ⟨m + 2, _⟩ =>
    { toFun := fun ⟨c, hs, hl⟩ ↦ by
        have h1 := slope_zero_numLeaves_eq_one hs
        change c.numLeaves = m + 2 at hl
        omega
      invFun := fun x ↦ x.elim
      left_inv := fun ⟨c, hs, hl⟩ ↦ by
        have h1 := slope_zero_numLeaves_eq_one hs
        change c.numLeaves = m + 2 at hl
        omega
      right_inv := fun x ↦ x.elim }
  | k + 1, n =>
    (fissionTreeSlopeLeSuccEquivEulerSet k n).trans
      ((eulerSetCongr (fun m ↦ fissionTreeSlopeLeEquivIteratedEulerSet k m) n).trans
        (Equiv.cast (iteratedEulerSet_succ_apply k seedGradedSet n).symm))

/-- Finiteness of `{c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = n}` for all `k, n`. -/
instance instFiniteFissionTreeClassSlopeLe (k n : ℕ) :
    Finite {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : IsEmpty {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = 0} := by
      refine ⟨fun ⟨c, _, hl⟩ ↦ ?_⟩
      obtain ⟨T, rfl⟩ := FissionTreeClass.surjective_of c
      rw [FissionTreeClass.numLeaves_of] at hl
      have := T.one_le_numLeaves; omega
    exact Finite.of_subsingleton
  · exact instFiniteFissionTreeSlopeLeGraded k ⟨n, hn⟩

/-- Finiteness of `{c : FissionTreeClass // c.slope = k ∧ c.numLeaves = n}` for all `k, n`. -/
instance instFiniteFissionTreeClassSlope (k n : ℕ) :
    Finite {c : FissionTreeClass // c.slope = k ∧ c.numLeaves = n} :=
  Finite.of_injective
    (fun x : {c : FissionTreeClass // c.slope = k ∧ c.numLeaves = n} ↦
      (⟨x.1, le_of_eq x.2.1, x.2.2⟩ : {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = n}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- **Lemma 3 (cumulative recurrence)**: $\Phi(k + 1, n) = \Phi(k, n) + \phi(k + 1, n)$. -/
theorem Phi_succ (k n : ℕ) : Phi (k + 1) n = Phi k n + phi (k + 1) n := by
  rw [Phi_def, Phi_def, phi_def]
  let S := {c : FissionTreeClass // c.slope ≤ k + 1 ∧ c.numLeaves = n}
  let P : S → Prop := fun x ↦ x.1.slope ≤ k
  have e : S ≃ {c : FissionTreeClass // c.slope ≤ k ∧ c.numLeaves = n} ⊕
      {c : FissionTreeClass // c.slope = k + 1 ∧ c.numLeaves = n} :=
    (Equiv.sumCompl P).symm.trans
      (Equiv.sumCongr
        { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2⟩
          invFun := fun y ↦ ⟨⟨y.1, Nat.le_succ_of_le y.2.1, y.2.2⟩, y.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        { toFun := fun x ↦
            ⟨x.1.1, by have := x.1.2.1; have := x.2; dsimp [P] at *; omega, x.1.2.2⟩
          invFun := fun y ↦ ⟨⟨y.1, le_of_eq y.2.1, y.2.2⟩, by dsimp [P]; omega⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
  rw [Nat.card_congr e, Nat.card_sum]

/-- **Lemma 3 (difference formula)**: $\phi(k, n) = \Phi(k, n) - \Phi(k - 1, n)$ for all
$k \ge 1$ and $n \in \mathbb{N}$. -/
theorem phi_eq_Phi_sub_Phi_pred {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    phi k n = Phi k n - Phi (k - 1) n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Phi_succ]
  omega

/-- **Lemma 3 (sum formula)**: $\Phi(k, n) = \sum_{r = 0}^k \phi(r, n)$. -/
theorem Phi_eq_sum_phi (k n : ℕ) :
    Phi k n = ∑ r ∈ Finset.range (k + 1), phi r n := by
  induction k with
  | zero => simp [Phi_zero]
  | succ k ih => rw [Finset.sum_range_succ, ← ih, Phi_succ]

/-- **Iterated Euler transform formula**: for all $k \in \mathbb{N}$ and $n \in \mathbb{N}_+$,
$\Phi(k, n) = |\mathrm{Euler}^k(\{1\})(n)|$. -/
theorem Phi_eq_card_iteratedEulerSet_seedGradedSet (k : ℕ) (n : ℕ+) :
    Phi k (n : ℕ) = Nat.card (iteratedEulerSet k seedGradedSet n) := by
  rw [Phi_def, Nat.card_congr (fissionTreeSlopeLeEquivIteratedEulerSet k n)]

/-- **Lemma 4(1)**: $\Phi(2, n) = p(n)$ for all $n \ge 1$. -/
theorem Phi_two_eq_partition {n : ℕ} (hn : 1 ≤ n) :
    Phi 2 n = Fintype.card n.Partition := by
  let i : ℕ+ := ⟨n, hn⟩
  change Phi 2 (i : ℕ) = Fintype.card (i : ℕ).Partition
  rw [Phi_eq_card_iteratedEulerSet_seedGradedSet, card_iteratedEulerSet_two_seedGradedSet]

/-- **Slope-2 partition formula (§2.2)**: $\phi(2, n) = p(n) - 1$ for all $n \ge 1$. -/
theorem phi_two_eq_partition_sub_one {n : ℕ} (hn : 1 ≤ n) :
    phi 2 n = Fintype.card n.Partition - 1 := by
  rw [phi_eq_Phi_sub_Phi_pred (by omega : 1 ≤ 2), show 2 - 1 = 1 by rfl,
    Phi_two_eq_partition hn]
  let i : ℕ+ := ⟨n, hn⟩
  change Fintype.card n.Partition - Phi 1 (i : ℕ) = Fintype.card n.Partition - 1
  rw [Phi_eq_card_iteratedEulerSet_seedGradedSet 1 i, iteratedEulerSet_one,
    card_eulerSet_seedGradedSet]

/-- For all $k \in \mathbb{N}$ and $n \in \mathbb{N}_+$, $\phi(k + 1, n)$ equals the cardinality of
$\mathrm{Euler}^{k+1}(\{1\})(n) \setminus \mathrm{Euler}^k(\{1\})(n)$. -/
theorem phi_eq_card_compl_range_eulerSingle (k : ℕ) (n : ℕ+) :
    phi (k + 1) (n : ℕ) =
      Nat.card ↥(Set.range (eulerSingle (iteratedEulerSet k seedGradedSet) n))ᶜ := by
  rw [phi_eq_Phi_sub_Phi_pred (Nat.succ_pos k), show k.succ - 1 = k by rfl,
    Phi_eq_card_iteratedEulerSet_seedGradedSet (k + 1) n,
    Phi_eq_card_iteratedEulerSet_seedGradedSet k n, iteratedEulerSet_succ,
    card_compl_range_eulerSingle]

end Papers.arxiv_2410_23358
