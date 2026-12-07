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

public import Papers.arxiv_2410_23358.ColumnFormulas

/-!
# Untwisted Fission Trees with Arbitrary Leaf Multiplicities (§3)

This module formalizes §3 (`\label{sn: arb mult}`, `lines 1021–1118`) of Philip Boalch,
*Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

1. **`WeightedFissionTree` & `psi`**: equips an untwisted fission tree with positive integer leaf
   multiplicities $n : J_1 \to \mathbb{Z}_{\ge 1}$ of rank $\sum_{i \in J_1} n(i)$, and defines
   the count $\psi(k, n)$ of isomorphism classes of slope $k$ and rank $n$.
2. **Base cases**: $\psi(0, n) = 1$ for $n \ge 1$ (`psi_zero_of_pos`) and $\psi(k, 1) = 0$ for
   $k \ge 1$ (`psi_of_pos_one`).
3. **Proposition 5 (`psi_eq_phi_succ`)**: $\psi(k, n) = \phi(k + 1, n)$ for all $k \ge 1$, via the
   height-truncation bijection chopping off height $1$ and recording fiber cardinalities as leaf
   multiplicities.
4. **Table 2 (`table2_rows_zero_to_ten`)**: exact verification for $0 \le k \le 10$ and
   $1 \le n \le 10$.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-- An untwisted fission tree equipped with positive integer leaf multiplicities
`mult : J 1 → ℕ+` (Boalch §3, `lines 1031–1049`). -/
structure WeightedFissionTree extends FissionTree where
  /-- Positive integer multiplicity assigned to each leaf in `J 1`. -/
  mult : J 1 → ℕ+

instance (W : WeightedFissionTree) (h : ℕ+) : Finite (W.J h) := W.finiteJ h

namespace WeightedFissionTree

/-- The rank $\sum_{i \in J_1} n(i)$ of a weighted fission tree (`counting.tex:1041–1042`). -/
noncomputable def rank (T : WeightedFissionTree) : ℕ :=
  let _ := Fintype.ofFinite (T.J 1)
  ∑ i : T.J 1, (T.mult i : ℕ)

theorem rank_eq_sum (T : WeightedFissionTree) [Fintype (T.J 1)] :
    T.rank = ∑ i : T.J 1, (T.mult i : ℕ) := by
  unfold rank
  convert rfl

theorem numLeaves_le_rank (T : WeightedFissionTree) : T.numLeaves ≤ T.rank := by
  let _ := Fintype.ofFinite (T.J 1)
  rw [T.toFissionTree.numLeaves_def, Nat.card_eq_fintype_card, T.rank_eq_sum]
  calc Fintype.card (T.J 1) = ∑ _ : T.J 1, 1 := by simp
    _ ≤ ∑ i : T.J 1, (T.mult i : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ (T.mult i).pos

theorem one_le_rank (T : WeightedFissionTree) : 1 ≤ T.rank :=
  le_trans T.toFissionTree.one_le_numLeaves T.numLeaves_le_rank

/-- Isomorphism of weighted fission trees: an isomorphism of underlying trees preserving leaf
multiplicities. -/
structure Iso (T₁ T₂ : WeightedFissionTree) extends
    FissionTree.Iso T₁.toFissionTree T₂.toFissionTree where
  /-- Leaf multiplicities are preserved along `levelEquiv 1`. -/
  mult_comm : ∀ x : T₁.J 1, T₂.mult (levelEquiv 1 x) = T₁.mult x

/-- Identity isomorphism of a weighted fission tree. -/
def Iso.refl (T : WeightedFissionTree) : Iso T T where
  toIso := FissionTree.Iso.refl T.toFissionTree
  mult_comm _ := rfl

/-- Symmetry of weighted fission tree isomorphisms. -/
def Iso.symm {T₁ T₂ : WeightedFissionTree} (e : Iso T₁ T₂) : Iso T₂ T₁ where
  toIso := e.toIso.symm
  mult_comm y := by
    have h := e.mult_comm ((e.levelEquiv 1).symm y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of weighted fission tree isomorphisms. -/
def Iso.trans {T₁ T₂ T₃ : WeightedFissionTree} (e₁ : Iso T₁ T₂) (e₂ : Iso T₂ T₃) : Iso T₁ T₃ where
  toIso := e₁.toIso.trans e₂.toIso
  mult_comm x := (e₂.mult_comm (e₁.levelEquiv 1 x)).trans (e₁.mult_comm x)

theorem Iso.rank_eq {T₁ T₂ : WeightedFissionTree} (e : Iso T₁ T₂) : T₁.rank = T₂.rank := by
  let _ := Fintype.ofFinite (T₁.J 1)
  let _ := Fintype.ofFinite (T₂.J 1)
  rw [T₁.rank_eq_sum, T₂.rank_eq_sum]
  refine Fintype.sum_equiv (e.levelEquiv 1) _ _ fun x ↦ ?_
  exact congrArg PNat.val (e.mult_comm x).symm

/-- Canonical representative of a weighted fission tree on `Fin (size h)`. -/
structure CanonicalWeightedFissionTree extends CanonicalFissionTree where
  /-- Leaf multiplicities on `Fin (size 1)`. -/
  mult : Fin (size 1) → ℕ+

/-- Realize a `CanonicalWeightedFissionTree` as a `WeightedFissionTree`. -/
def CanonicalWeightedFissionTree.toWeightedFissionTree
    (C : CanonicalWeightedFissionTree) : WeightedFissionTree where
  toFissionTree := C.toFissionTree
  mult := C.mult

/-- Canonize a `WeightedFissionTree`. -/
noncomputable def toCanonical (T : WeightedFissionTree) : CanonicalWeightedFissionTree where
  toCanonicalFissionTree := T.toFissionTree.toCanonical
  mult i :=
    let e : T.toFissionTree.toCanonical.toFissionTree.J 1 ≃ T.toFissionTree.J 1 :=
      T.toFissionTree.isoToCanonical.levelEquiv 1
    T.mult (e i)

/-- Canonical isomorphism `T.toCanonical.toWeightedFissionTree ≃ T`. -/
noncomputable def isoToCanonical (T : WeightedFissionTree) :
    Iso T.toCanonical.toWeightedFissionTree T where
  toIso := T.toFissionTree.isoToCanonical
  mult_comm _ := rfl

end WeightedFissionTree

/-- Setoid of isomorphism on `WeightedFissionTree.CanonicalWeightedFissionTree`. -/
def canonicalWeightedFissionTreeSetoid :
    Setoid WeightedFissionTree.CanonicalWeightedFissionTree where
  r C₁ C₂ := Nonempty (WeightedFissionTree.Iso C₁.toWeightedFissionTree C₂.toWeightedFissionTree)
  iseqv :=
    { refl := fun C ↦ ⟨WeightedFissionTree.Iso.refl C.toWeightedFissionTree⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of untwisted fission trees with arbitrary leaf multiplicities. -/
abbrev WeightedFissionTreeClass : Type := Quotient canonicalWeightedFissionTreeSetoid

namespace WeightedFissionTreeClass

/-- Quotient class of a weighted fission tree. -/
noncomputable def of (T : WeightedFissionTree) : WeightedFissionTreeClass :=
  Quotient.mk canonicalWeightedFissionTreeSetoid T.toCanonical

theorem of_eq_iff {T₁ T₂ : WeightedFissionTree} :
    of T₁ = of T₂ ↔ Nonempty (WeightedFissionTree.Iso T₁ T₂) := by
  rw [of, of, Quotient.eq]
  change Nonempty (WeightedFissionTree.Iso _ _) ↔ Nonempty (WeightedFissionTree.Iso T₁ T₂)
  exact ⟨fun ⟨e⟩ ↦ ⟨(T₁.isoToCanonical.symm.trans e).trans T₂.isoToCanonical⟩,
    fun ⟨e⟩ ↦ ⟨(T₁.isoToCanonical.trans e).trans T₂.isoToCanonical.symm⟩⟩

theorem surjective_of : Function.Surjective of := by
  intro c
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  refine ⟨C.toWeightedFissionTree, Quotient.sound ?_⟩
  exact ⟨C.toWeightedFissionTree.isoToCanonical⟩

/-- Slope of an isomorphism class of weighted fission trees. -/
noncomputable def slope (c : WeightedFissionTreeClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toFissionTree.slope) fun _ _ ⟨e⟩ ↦ e.toIso.slope_eq

/-- Rank of an isomorphism class of weighted fission trees. -/
noncomputable def rank (c : WeightedFissionTreeClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toWeightedFissionTree.rank) fun _ _ ⟨e⟩ ↦ e.rank_eq

@[simp] theorem slope_of (T : WeightedFissionTree) : (of T).slope = T.slope :=
  T.isoToCanonical.toIso.slope_eq

@[simp] theorem rank_of (T : WeightedFissionTree) : (of T).rank = T.rank :=
  T.isoToCanonical.rank_eq

end WeightedFissionTreeClass

/-- $\psi(k, n)$: the number of isomorphism classes of untwisted fission trees of slope $k$ and
rank $n$ with arbitrary leaf multiplicities (`counting.tex:1051–1053`). -/
noncomputable def psi (k n : ℕ) : ℕ :=
  Nat.card {c : WeightedFissionTreeClass // c.slope = k ∧ c.rank = n}

theorem psi_def (k n : ℕ) :
    psi k n = Nat.card {c : WeightedFissionTreeClass // c.slope = k ∧ c.rank = n} := rfl

@[simp] theorem psi_zero_right (k : ℕ) : psi k 0 = 0 := by
  have hemp : IsEmpty {c : WeightedFissionTreeClass // c.slope = k ∧ c.rank = 0} := by
    refine ⟨fun ⟨c, _, hr⟩ ↦ ?_⟩
    obtain ⟨T, rfl⟩ := WeightedFissionTreeClass.surjective_of c
    rw [WeightedFissionTreeClass.rank_of] at hr
    have := T.one_le_rank; omega
  rw [psi_def, Nat.card_of_isEmpty]

/-- For every $n \ge 1$, $\psi(0, n) = 1$ (the unique slope-$0$ tree with one leaf of multiplicity
$n$, `counting.tex:1058–1060`). -/
theorem psi_zero_of_pos {n : ℕ} (hn : 1 ≤ n) : psi 0 n = 1 := by
  let T₀ : WeightedFissionTree :=
    { J := fun _ ↦ PUnit
      finiteJ := fun _ ↦ inferInstance
      π := fun _ _ ↦ PUnit.unit
      surjective_π := fun _ _ ↦ ⟨PUnit.unit, rfl⟩
      eventually_card_one := ⟨1, fun _ _ ↦ Nat.card_unique⟩
      mult := fun _ ↦ ⟨n, hn⟩ }
  have huniq : Unique {c : WeightedFissionTreeClass // c.slope = 0 ∧ c.rank = n} :=
    { default := ⟨WeightedFissionTreeClass.of T₀, by
        rw [WeightedFissionTreeClass.slope_of, WeightedFissionTreeClass.rank_of]
        refine ⟨T₀.toFissionTree.slope_eq_zero_iff.mpr Nat.card_unique, ?_⟩
        rw [T₀.rank_eq_sum]; simp [T₀]⟩
      uniq := by
        rintro ⟨c, hs, hr⟩
        obtain ⟨T, rfl⟩ := WeightedFissionTreeClass.surjective_of c
        rw [WeightedFissionTreeClass.slope_of, FissionTree.slope_eq_zero_iff] at hs
        rw [WeightedFissionTreeClass.rank_of] at hr
        apply Subtype.ext
        rw [WeightedFissionTreeClass.of_eq_iff]
        have hcard : ∀ h : ℕ+, Nat.card (T.J h) = 1 := fun h ↦ by
          have h1le : (1 : ℕ+) ≤ h := Subtype.mk_le_mk.mpr h.pos
          have hanti : Nat.card (T.J h) ≤ Nat.card (T.J 1) := T.card_J_anti h1le
          have hge : 1 ≤ Nat.card (T.J h) := T.one_le_card_J h
          have hc1 : Nat.card (T.J 1) = 1 := hs
          omega
        let _ : ∀ h : ℕ+, Unique (T.J h) := fun h ↦
          { default := (Nat.card_eq_one_iff_unique.mp (hcard h)).2.some
            uniq := fun a ↦ (Nat.card_eq_one_iff_unique.mp (hcard h)).1.elim a _ }
        let _ := Fintype.ofFinite (T.J 1)
        refine ⟨{ levelEquiv := fun h ↦ Equiv.ofUnique (T.J h) PUnit
                  comm := fun _ _ ↦ Subsingleton.elim _ _
                  mult_comm := fun x ↦ ?_ }⟩
        have hsum : (T.mult x : ℕ) = n := by
          rw [T.rank_eq_sum, Fintype.sum_unique] at hr
          have hx : x = default := Subsingleton.elim _ _
          simpa [hx] using hr
        exact Subtype.ext hsum.symm }
  rw [psi_def, Nat.card_unique]

/-- For every $k \ge 1$, $\psi(k, 1) = 0$. -/
theorem psi_of_pos_one {k : ℕ} (hk : 1 ≤ k) : psi k 1 = 0 := by
  have hemp : IsEmpty {c : WeightedFissionTreeClass // c.slope = k ∧ c.rank = 1} := by
    refine ⟨fun ⟨c, hs, hr⟩ ↦ ?_⟩
    obtain ⟨T, rfl⟩ := WeightedFissionTreeClass.surjective_of c
    rw [WeightedFissionTreeClass.slope_of] at hs
    rw [WeightedFissionTreeClass.rank_of] at hr
    have hle := T.numLeaves_le_rank
    have hge := T.toFissionTree.one_le_numLeaves
    have hz : T.slope = 0 :=
      T.toFissionTree.slope_eq_zero_iff.mpr (by omega)
    omega
  rw [psi_def, Nat.card_of_isEmpty]

/-! ### Proposition 5: height-truncation bijection $\psi(k, n) = \phi(k + 1, n)$ ($k \ge 1$) -/

/-- Chop off height $1$ of a multiplicity-$1$ fission tree `T` (`J' i := J (i + 1)`) and record
the fiber cardinalities of `T.π 1 : T.J 1 ↠ T.J 2` as leaf multiplicities
(`counting.tex:1070–1077`). -/
noncomputable def chopBottomTree (T : FissionTree) : WeightedFissionTree where
  J h := T.J (h + 1)
  finiteJ h := T.finiteJ (h + 1)
  π h x := T.π (h + 1) x
  surjective_π h := T.surjective_π (h + 1)
  eventually_card_one := by
    obtain ⟨N, hN⟩ := T.eventually_card_one
    refine ⟨N, fun h hh ↦ hN (h + 1) ?_⟩
    change (N : ℕ) ≤ (h : ℕ) + 1
    change (N : ℕ) ≤ (h : ℕ) at hh
    omega
  mult x :=
    ⟨Nat.card {y : T.J 1 // T.π 1 y = x}, by
      obtain ⟨y, hy⟩ := T.surjective_π 1 x
      let _ : Nonempty {y : T.J 1 // T.π 1 y = x} := ⟨⟨y, hy⟩⟩
      exact Nat.card_pos⟩

theorem rank_chopBottomTree (T : FissionTree) : (chopBottomTree T).rank = T.numLeaves := by
  let _ := Fintype.ofFinite ((chopBottomTree T).J 1)
  let _ := Fintype.ofFinite (T.J 1)
  let _ := Fintype.ofFinite (T.J 2)
  let _ : ∀ x : T.J 2, Fintype {y : T.J 1 // T.π 1 y = x} := fun _ ↦ Fintype.ofFinite _
  rw [(chopBottomTree T).rank_eq_sum, T.numLeaves_def, Nat.card_eq_fintype_card]
  have e : (Σ x : T.J 2, {y : T.J 1 // T.π 1 y = x}) ≃ T.J 1 :=
    Equiv.sigmaFiberEquiv (T.π 1)
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sigma] at hcard
  refine Eq.trans ?_ hcard
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let _ := Fintype.ofFinite {y : T.J 1 // T.π 1 y = x}
  change Nat.card {y : T.J 1 // T.π 1 y = x} = Fintype.card {y : T.J 1 // T.π 1 y = x}
  exact Nat.card_eq_fintype_card

theorem slope_chopBottomTree_add_one {T : FissionTree} (hs : 2 ≤ T.slope) :
    (chopBottomTree T).slope + 1 = T.slope := by
  have h1 : 1 ≤ T.slope := by omega
  have hchop : (chopBottomTree T).slope = T.slope - 1 := by
    rw [FissionTree.slope_eq_iff]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · change Nat.card (T.J ((T.slope - 1).succPNat + 1)) = 1
      have heq : (T.slope - 1).succPNat + 1 = T.slope.succPNat :=
        Subtype.ext (by change T.slope - 1 + 1 + 1 = T.slope + 1; omega)
      rw [heq]
      exact ((T.slope_eq_iff T.slope).mp rfl).1
    · change 1 < Nat.card (T.J (h + 1))
      have hh' : (h + 1 : ℕ+) ≤ ⟨T.slope, h1⟩ :=
        Subtype.mk_le_mk.mpr (by
          change (h : ℕ) + 1 ≤ T.slope; change (h : ℕ) ≤ T.slope - 1 at hh; omega)
      exact ((T.slope_eq_iff T.slope).mp rfl).2 (h + 1) hh'
  omega

/-- Expand each leaf `x : T.J 1` of a weighted fission tree `T` into `Fin (T.mult x)` leaves at
height $1$, shifting all existing levels up by $1$. -/
def expandLeavesTree (T : WeightedFissionTree) : FissionTree where
  J h := match h with
    | ⟨1, _⟩ => Σ x : T.J 1, Fin (T.mult x)
    | ⟨h' + 2, _⟩ => T.J ⟨h' + 1, Nat.succ_pos h'⟩
  finiteJ h := by
    rcases h with ⟨_ | _ | h', hp⟩
    · omega
    · exact @Finite.instSigma _ _ (T.finiteJ 1) (fun _ ↦ Finite.of_fintype _)
    · exact T.finiteJ ⟨h' + 1, Nat.succ_pos h'⟩
  π h := match h with
    | ⟨1, _⟩ => fun p ↦ p.1
    | ⟨h' + 2, _⟩ => T.π ⟨h' + 1, Nat.succ_pos h'⟩
  surjective_π h := by
    rcases h with ⟨_ | _ | h', hp⟩
    · omega
    · intro x
      exact ⟨⟨x, ⟨0, (T.mult x).pos⟩⟩, rfl⟩
    · exact T.surjective_π ⟨h' + 1, Nat.succ_pos h'⟩
  eventually_card_one := by
    obtain ⟨N, hN⟩ := T.eventually_card_one
    refine ⟨N + 1, fun h hh ↦ ?_⟩
    rcases h with ⟨_ | _ | h', hp⟩
    · omega
    · change (N : ℕ) + 1 ≤ 1 at hh; have := N.pos; omega
    · change Nat.card (T.J ⟨h' + 1, Nat.succ_pos h'⟩) = 1
      refine hN ⟨h' + 1, Nat.succ_pos h'⟩ ?_
      change (N : ℕ) ≤ h' + 1
      change (N : ℕ) + 1 ≤ h' + 2 at hh
      omega

theorem numLeaves_expandLeavesTree (T : WeightedFissionTree) :
    (expandLeavesTree T).numLeaves = T.rank := by
  let _ := Fintype.ofFinite (T.J 1)
  rw [FissionTree.numLeaves_def, T.rank_eq_sum]
  change Nat.card (Σ x : T.J 1, Fin (T.mult x)) = ∑ i : T.J 1, (T.mult i : ℕ)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

theorem slope_expandLeavesTree {T : WeightedFissionTree} (hs : 1 ≤ T.slope) :
    (expandLeavesTree T).slope = T.slope + 1 := by
  rw [FissionTree.slope_eq_iff]
  refine ⟨?_, fun h hh ↦ ?_⟩
  · have heq : (T.slope + 1).succPNat = ⟨T.slope + 2, Nat.succ_pos _⟩ :=
      Subtype.ext (by change (T.slope + 1) + 1 = T.slope + 2; omega)
    rw [heq]
    change Nat.card (T.J T.slope.succPNat) = 1
    exact ((T.toFissionTree.slope_eq_iff T.slope).mp rfl).1
  · rcases h with ⟨_ | _ | h', hp⟩
    · omega
    · change 1 < (expandLeavesTree T).numLeaves
      rw [numLeaves_expandLeavesTree]
      have h2 := T.two_le_card_J_of_le_slope (h := 1) (by change 1 ≤ T.slope; omega)
      have hle := T.numLeaves_le_rank
      rw [FissionTree.numLeaves_def] at hle
      omega
    · change 1 < Nat.card (T.J ⟨h' + 1, Nat.succ_pos h'⟩)
      refine ((T.toFissionTree.slope_eq_iff T.slope).mp rfl).2 ⟨h' + 1, Nat.succ_pos h'⟩ ?_
      change h' + 1 ≤ T.slope
      change h' + 2 ≤ T.slope + 1 at hh
      omega

theorem expandLeavesTree_J_add_one (T : WeightedFissionTree) (h : ℕ+) :
    (expandLeavesTree T).J (h + 1) = T.J h := by
  have heq : h + 1 = ⟨(h : ℕ) - 1 + 2, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (h : ℕ) + 1 = (h : ℕ) - 1 + 2; have := h.pos; omega)
  have hidx : (⟨(h : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = h :=
    Subtype.ext (by change (h : ℕ) - 1 + 1 = (h : ℕ); have := h.pos; omega)
  change (expandLeavesTree T).J (h + 1) = T.J h
  rw [heq]
  dsimp only [expandLeavesTree]
  rw [hidx]

theorem mult_cast_one (T : WeightedFissionTree) (x : (expandLeavesTree T).J (1 + 1)) :
    T.mult ((expandLeavesTree_J_add_one T 1) ▸ x) =
      (chopBottomTree (expandLeavesTree T)).mult x := by
  have hcast : ((expandLeavesTree_J_add_one T 1) ▸ x : T.J 1) = x := rfl
  rw [hcast]
  apply Subtype.ext
  change (T.mult x : ℕ) = Nat.card {p : Σ y : T.J 1, Fin (T.mult y) // p.1 = x}
  have e : {p : Σ y : T.J 1, Fin (T.mult y) // p.1 = x} ≃ Fin (T.mult x) :=
    { toFun := fun ⟨⟨y, j⟩, hy⟩ ↦ hy ▸ j
      invFun := fun j ↦ ⟨⟨x, j⟩, rfl⟩
      left_inv := fun ⟨⟨y, j⟩, hy⟩ ↦ by subst hy; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Round-trip isomorphism `chopBottomTree (expandLeavesTree T) ≃ T`. -/
noncomputable def isoChopExpand (T : WeightedFissionTree) :
    WeightedFissionTree.Iso (chopBottomTree (expandLeavesTree T)) T where
  levelEquiv h := Equiv.cast (expandLeavesTree_J_add_one T h)
  comm h x := by
    rcases h with ⟨_ | h', hp⟩
    · omega
    · rfl
  mult_comm x := mult_cast_one T x

theorem T_J_succ_add_one (T : FissionTree) (h' : ℕ) (hp : 0 < h' + 2) :
    T.J (⟨h' + 1, Nat.succ_pos h'⟩ + (1 : ℕ+)) = T.J ⟨h' + 2, hp⟩ :=
  congrArg T.J (Subtype.ext rfl)

/-- Equivalence between `Fin` of fiber cardinality and the fiber over `x : T.J 2`. -/
noncomputable def fiberFinEquiv (T : FissionTree) (x : T.J 2) :
    Fin (Nat.card {y : T.J 1 // T.π 1 y = x}) ≃ {y : T.J 1 // T.π 1 y = x} :=
  let _ := Fintype.ofFinite {y : T.J 1 // T.π 1 y = x}
  (finCongr Nat.card_eq_fintype_card).trans (Fintype.equivFin _).symm

/-- Round-trip isomorphism `expandLeavesTree (chopBottomTree T) ≃ T` when `2 ≤ T.slope`. -/
noncomputable def isoExpandChop (T : FissionTree) :
    FissionTree.Iso (expandLeavesTree (chopBottomTree T)) T where
  levelEquiv h := match h with
    | ⟨1, _⟩ =>
      let _ := Fintype.ofFinite (T.J 1)
      let _ := Fintype.ofFinite (T.J 2)
      (Equiv.sigmaCongrRight (fiberFinEquiv T)).trans (Equiv.sigmaFiberEquiv (T.π 1))
    | ⟨h' + 2, hp⟩ => Equiv.cast (T_J_succ_add_one T h' hp)
  comm h x := by
    rcases h with ⟨_ | _ | h', hp⟩
    · omega
    · rcases x with ⟨y, j⟩
      change (Equiv.cast (T_J_succ_add_one T 0 (Nat.succ_pos 1))) y =
        T.π 1 ((fiberFinEquiv T y j).1)
      rw [(fiberFinEquiv T y j).2]
      exact cast_eq (T_J_succ_add_one T 0 (Nat.succ_pos 1)) y
    · rfl

/-- Quotient-level height-1 truncation map. -/
noncomputable def chopBottomClass (c : FissionTreeClass) : WeightedFissionTreeClass :=
  WeightedFissionTreeClass.of
    (chopBottomTree (Quotient.out (s := canonicalFissionTreeSetoid) c).toFissionTree)

/-- Quotient-level leaf-expansion map. -/
noncomputable def expandLeavesClass (c : WeightedFissionTreeClass) : FissionTreeClass :=
  FissionTreeClass.of
    (expandLeavesTree
      (Quotient.out (s := canonicalWeightedFissionTreeSetoid) c).toWeightedFissionTree)

private theorem chopBottomClass_of (T : FissionTree) :
    chopBottomClass (FissionTreeClass.of T) = WeightedFissionTreeClass.of (chopBottomTree T) := by
  unfold chopBottomClass
  let T' := (Quotient.out (s := canonicalFissionTreeSetoid)
    (FissionTreeClass.of T)).toFissionTree
  have hT : FissionTreeClass.of T' = FissionTreeClass.of T :=
    (Quotient.sound (s := canonicalFissionTreeSetoid) ⟨T'.isoToCanonical⟩).trans
      (Quotient.out_eq (s := canonicalFissionTreeSetoid) _)
  obtain ⟨eT⟩ := FissionTreeClass.of_eq_iff.mp hT
  exact (WeightedFissionTreeClass.of_eq_iff (T₁ := chopBottomTree T') (T₂ := chopBottomTree T)).mpr
    (Nonempty.intro {
    levelEquiv := fun h ↦ eT.levelEquiv (h + 1)
    comm := fun h x ↦ eT.comm (h + 1) x
    mult_comm := fun x ↦ by
      apply Subtype.ext
      change Nat.card {y : T.J 1 // T.π 1 y = eT.levelEquiv 2 x} =
        Nat.card {y : T'.J 1 // T'.π 1 y = x}
      refine (Nat.card_congr
        { toFun := fun ⟨y, hy⟩ ↦ ⟨eT.levelEquiv 1 y, by
            have hc : (eT.levelEquiv 2) (T'.π 1 y) = T.π 1 (eT.levelEquiv 1 y) := eT.comm 1 y
            rw [← hc, hy]⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨(eT.levelEquiv 1).symm z, by
            apply (eT.levelEquiv 2).injective
            have hc : (eT.levelEquiv 2) (T'.π 1 ((eT.levelEquiv 1).symm z)) =
                T.π 1 (eT.levelEquiv 1 ((eT.levelEquiv 1).symm z)) := eT.comm 1 _
            rw [Equiv.apply_symm_apply] at hc
            exact hc.trans hz⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }).symm })

private theorem expandLeavesClass_of (W : WeightedFissionTree) :
    expandLeavesClass (WeightedFissionTreeClass.of W) =
      FissionTreeClass.of (expandLeavesTree W) := by
  unfold expandLeavesClass
  let W' := (Quotient.out (s := canonicalWeightedFissionTreeSetoid)
    (WeightedFissionTreeClass.of W)).toWeightedFissionTree
  have hW : WeightedFissionTreeClass.of W' = WeightedFissionTreeClass.of W :=
    (Quotient.sound (s := canonicalWeightedFissionTreeSetoid) ⟨W'.isoToCanonical⟩).trans
      (Quotient.out_eq (s := canonicalWeightedFissionTreeSetoid) _)
  obtain ⟨eW⟩ := WeightedFissionTreeClass.of_eq_iff.mp hW
  exact (FissionTreeClass.of_eq_iff (T₁ := expandLeavesTree W') (T₂ := expandLeavesTree W)).mpr
    (Nonempty.intro {
    levelEquiv := fun h ↦ match h with
      | ⟨1, _⟩ => Equiv.sigmaCongr (eW.levelEquiv 1) fun x ↦
          finCongr (congrArg PNat.val (eW.mult_comm x)).symm
      | ⟨h' + 2, _⟩ => eW.levelEquiv ⟨h' + 1, Nat.succ_pos h'⟩
    comm := fun h x ↦ by
      rcases h with ⟨_ | _ | h', hp⟩
      · omega
      · rcases x with ⟨y, j⟩; rfl
      · exact eW.comm ⟨h' + 1, Nat.succ_pos h'⟩ x })

/-- Explicit bijection between slope-`(k + 1)` multiplicity-1 fission tree classes and
slope-`k` weighted fission tree classes for `k ≥ 1` (`counting.tex:1063–1068`). -/
noncomputable def fissionTreeSlopeSuccEquivWeightedFissionTree {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    {c : FissionTreeClass // c.slope = k + 1 ∧ c.numLeaves = n} ≃
      {c : WeightedFissionTreeClass // c.slope = k ∧ c.rank = n} where
  toFun c :=
    ⟨chopBottomClass c.1, by
      obtain ⟨T, hT⟩ := FissionTreeClass.surjective_of c.1
      have hs : T.slope = k + 1 := by rw [← FissionTreeClass.slope_of, hT]; exact c.2.1
      have hn : T.numLeaves = n := by rw [← FissionTreeClass.numLeaves_of, hT]; exact c.2.2
      rw [← hT, chopBottomClass_of, WeightedFissionTreeClass.slope_of,
        WeightedFissionTreeClass.rank_of, rank_chopBottomTree, hn]
      have hsc := slope_chopBottomTree_add_one (by omega : 2 ≤ T.slope)
      exact ⟨by omega, rfl⟩⟩
  invFun c :=
    ⟨expandLeavesClass c.1, by
      obtain ⟨W, hW⟩ := WeightedFissionTreeClass.surjective_of c.1
      have hs : W.slope = k := by rw [← WeightedFissionTreeClass.slope_of, hW]; exact c.2.1
      have hr : W.rank = n := by rw [← WeightedFissionTreeClass.rank_of, hW]; exact c.2.2
      rw [← hW, expandLeavesClass_of, FissionTreeClass.slope_of, FissionTreeClass.numLeaves_of,
        slope_expandLeavesTree (by omega), numLeaves_expandLeavesTree, hs, hr]
      exact ⟨rfl, rfl⟩⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    obtain ⟨T, hT⟩ := FissionTreeClass.surjective_of c.1
    rw [← hT, chopBottomClass_of, expandLeavesClass_of]
    exact FissionTreeClass.of_eq_iff.mpr ⟨isoExpandChop T⟩
  right_inv c := by
    apply Subtype.ext
    dsimp only
    obtain ⟨W, hW⟩ := WeightedFissionTreeClass.surjective_of c.1
    rw [← hW, expandLeavesClass_of, chopBottomClass_of]
    exact WeightedFissionTreeClass.of_eq_iff.mpr ⟨isoChopExpand W⟩

/-- **Proposition 5 (`counting.tex:1063–1068`)**: for every $k \ge 1$ and $n \in \mathbb{N}$,
$\psi(k, n) = \phi(k + 1, n)$. -/
theorem psi_eq_phi_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : psi k n = phi (k + 1) n := by
  rw [psi_def, phi_def]
  exact (Nat.card_congr (fissionTreeSlopeSuccEquivWeightedFissionTree hk n)).symm

/-- Exact verification of **Table 2** (`0 ≤ k ≤ 10`, `1 ≤ n ≤ 10`) in Boalch §3
(`counting.tex:1095–1117`). -/
theorem table2_rows_zero_to_ten :
    (List.range 11).map (fun k ↦ (List.range 10).map fun j ↦ psi k (j + 1)) =
      [ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        [0, 1, 2, 4, 6, 10, 14, 21, 29, 41],
        [0, 1, 3, 9, 20, 47, 96, 201, 394, 775],
        [0, 1, 4, 16, 48, 148, 407, 1121, 2933, 7612],
        [0, 1, 5, 25, 95, 365, 1271, 4383, 14479, 47198],
        [0, 1, 6, 36, 166, 766, 3237, 13466, 53933, 212645],
        [0, 1, 7, 49, 266, 1435, 7140, 34853, 164324, 761829],
        [0, 1, 8, 64, 400, 2472, 14162, 79430, 431242, 2301016],
        [0, 1, 9, 81, 573, 3993, 25893, 164157, 1009029, 6094011],
        [0, 1, 10, 100, 790, 6130, 44392, 314011, 2156113, 14544961],
        [0, 1, 11, 121, 1056, 9031, 72248, 564201, 4280870, 31910879] ] := by
  have hrow0 : (List.range 10).map (fun j ↦ psi 0 (j + 1)) = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [psi_zero_of_pos (Nat.succ_pos i)]
    have hi10 : i < 10 := by simpa using hi1
    interval_cases i <;> rfl
  have hmap : (List.range 11).map (fun k ↦ (List.range 10).map fun j ↦ psi k (j + 1)) =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ::
        (List.range 10).map (fun k ↦ (List.range 10).map fun j ↦ phiTable (k + 2) (j + 1)) := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    rcases i with _ | i'
    · exact hrow0
    · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      refine List.map_congr_left fun j _ ↦ ?_
      rw [psi_eq_phi_succ (Nat.succ_pos i'), phi_eq_phiTable]
  rw [hmap]
  decide

/-- **Appendix A Proposition 16 (`counting.tex:1805–1811`, weighted fission tree phrasing)**:
for every $k \ge 1$, there are $\psi(k - 1, 4) = k^2$ isomorphism classes of untwisted weighted
fission trees of rank $4$ and slope $k - 1$. -/
theorem proposition16_psi_four_eq_sq {k : ℕ} (hk : 1 ≤ k) :
    psi (k - 1) 4 = k ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [psi_zero_of_pos]
  · rw [psi_eq_phi_succ (by omega : 1 ≤ k - 1), show k - 1 + 1 = k by omega, phi_four_eq_sq]

end Papers.arxiv_2410_23358
