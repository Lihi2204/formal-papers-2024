module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Herrmann, Dale R. Worley,
   "S-Glued sums of lattices", arXiv:2409.10738, https://arxiv.org/abs/2409.10738. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.AtomisticModular
public import PaperLib.Order.Lattice.Semimodular.ModularEquivalence
public import Mathlib.Order.Cover

/-!
# Section 6 (Part 1): The Skeleton and Dual Skeleton of a Finite-Length Modular Lattice

This module formalizes the first part of Section 6 of Christian Herrmann, *S-Glued sums of
lattices* (`arXiv:2409.10738`, translated by Dale R. Worley), covering pp. 15–17 up to
Corollary 6.6 using standard Lean axioms:

1. **Boundary operators (`skeletonStar`, `skeletonPlus`)**: definitions of $a^*$ and $a^+$ for a
   finite-dimensional bounded lattice `M`, upper/lower bound characterizations via covers, and
   exact order-dual identities (`skeletonStar_toDual`, `skeletonPlus_toDual`).
2. **Atomistic and coatomistic intervals**: Wille's characterization that `[a, b]` is atomistic
   iff `b ≤ skeletonStar M a` (equivalently `skeletonPlus M b ≤ a`), atomisticity and
   coatomisticity of `[a, a^*]` and `[a^+, a]`, and `IsMaximalAtomisticInterval`.
3. **Lemma 6.1 (a)–(e$^\delta$)**: monotonicity of `*` and `+`, adjunction-like inequalities
   `a ≤ a^{+*} ≤ a^*` and `a^+ ≤ a^{*+} ≤ a`, triple identities `a^{*+*} = a^*` and
   `a^{+*+} = a^+`, join/meet closure of fixed points, and `(a ⊔ b)^+ = a^+ ⊔ b^+`,
   `(a ⊓ b)^* = a^* ⊓ b^*`.
4. **Theorem 6.2 (f)–(g) and Lemma 6.3 (`Skeleton M`)**: the skeleton $S(M)$, bijection with
   maximal atomistic intervals, finite-dimensional lattice and bounded-order structure on
   `Skeleton M`, and covering transfer (`lt_and_le_star_of_covBy`).
5. **Dual skeleton (`DualSkeleton M`), Theorems 6.4–6.5, and Corollary 6.6**: lattice structure on
   $S^\delta(M)$, `Skeleton M ≃o DualSkeleton M`, `DualSkeleton M ≃o (Skeleton Mᵒᵈ)ᵒᵈ`, and
   self-duality of `Skeleton M` when `M ≃o Mᵒᵈ`.

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 6 (pp. 15–17): definitions of $a^*$ and $a^+$, Lemma 6.1
  (a)–(e$^\delta$), Theorem 6.2 (f)–(g), Lemma 6.3, dual skeleton $S^\delta(M)$, Theorems 6.4–6.5,
  and Corollary 6.6.
- Translator's footnotes in `Herr1973a-en.v3.tex` note original typographical slips fixed in the
  source (`=` for `≦` in Lemma 6.1(c)/(c$^\delta$), `<` in the proof of 6.1(a), `+` in 6.1(e),
  and "dual of" in Theorem 6.5).
-/

public section

namespace Papers.arxiv_2409_10738

section OrderDualHelpers

/-- Every `FiniteDimensionalOrder` has a finite-dimensional order dual. -/
scoped instance instFiniteDimensionalOrderDual (P : Type*) [Preorder P]
    [FiniteDimensionalOrder P] : FiniteDimensionalOrder Pᵒᵈ := by
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top, Order.krullDim_orderDual]
  exact Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp ‹FiniteDimensionalOrder P›

private lemma exists_covBy_le {L : Type*} [PartialOrder L] [FiniteDimensionalOrder L]
    {a b : L} (hab : a < b) : ∃ c : L, a ⋖ c ∧ c ≤ b := by
  have : WellFoundedLT L := Order.wellFoundedLT_of_finiteDimensionalOrder
  exact exists_covBy_le_of_lt hab

private lemma exists_le_covBy {L : Type*} [PartialOrder L] [FiniteDimensionalOrder L]
    {a b : L} (hab : a < b) : ∃ c : L, a ≤ c ∧ c ⋖ b := by
  have : WellFoundedGT L := Order.wellFoundedGT_of_finiteDimensionalOrder
  exact exists_le_covBy_of_lt hab

private lemma isAtomistic_of_orderIso {A B : Type*} [PartialOrder A] [OrderBot A]
    [PartialOrder B] [OrderBot B] (e : A ≃o B) [IsAtomistic A] : IsAtomistic B := by
  refine ⟨fun b ↦ ⟨e '' {a : A | IsAtom a ∧ a ≤ e.symm b}, ?_, ?_⟩⟩
  · have hlub := _root_.isLUB_atoms_le (e.symm b)
    refine ⟨by rintro _ ⟨a, ⟨_, ha⟩, rfl⟩; exact e.le_symm_apply.mp ha, fun u hu ↦ ?_⟩
    exact e.symm.le_iff_le.mp (hlub.2 fun a ha ↦ e.le_symm_apply.mpr (hu ⟨a, ha, rfl⟩))
  · rintro _ ⟨a, ⟨ha, _⟩, rfl⟩
    exact (e.isAtom_iff a).mpr ha

private def iccDualOrderIso {L : Type*} [PartialOrder L] {a b : L} :
    (Set.Icc a b)ᵒᵈ ≃o Set.Icc (OrderDual.toDual b) (OrderDual.toDual a) where
  toFun x := ⟨OrderDual.toDual (OrderDual.ofDual x).1,
    OrderDual.toDual_le_toDual.mpr (OrderDual.ofDual x).2.2,
    OrderDual.toDual_le_toDual.mpr (OrderDual.ofDual x).2.1⟩
  invFun y := OrderDual.toDual ⟨OrderDual.ofDual y.1,
    OrderDual.toDual_le_toDual.mp y.2.2, OrderDual.toDual_le_toDual.mp y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma orderIso_covBy_iff {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B)
    {x y : A} : e x ⋖ e y ↔ x ⋖ y := by
  refine ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.lt, fun z hxz hzy ↦
      h.2 (e.lt_iff_lt.mpr hxz) (e.lt_iff_lt.mpr hzy)⟩,
    fun h ↦ ⟨e.lt_iff_lt.mpr h.lt, fun z hxz hzy ↦ ?_⟩⟩
  have h1 : x < e.symm z := by rw [← e.symm_apply_apply x]; exact e.symm.lt_iff_lt.mpr hxz
  have h2 : e.symm z < y := by rw [← e.symm_apply_apply y]; exact e.symm.lt_iff_lt.mpr hzy
  exact h.2 h1 h2

end OrderDualHelpers

section StarAndPlus

/-- The upper skeleton boundary $a^*$ of $a \in M$: $\sup \{b \mid a \prec b\}$ if $a < 1$, and
$1$ if $a = 1$. -/
noncomputable def skeletonStar (M : Type*) [Lattice M] [BoundedOrder M]
    [FiniteDimensionalOrder M] (a : M) : M := by
  classical
  exact if a = ⊤ then ⊤ else
    have : WellFoundedLT M := Order.wellFoundedLT_of_finiteDimensionalOrder
    have : WellFoundedGT M := Order.wellFoundedGT_of_finiteDimensionalOrder
    let _ := Order.completeLatticeOfWellFounded M
    sSup {b : M | a ⋖ b}

/-- The lower skeleton boundary $a^+$ of $a \in M$: $\inf \{b \mid b \prec a\}$ if $a > 0$, and
$0$ if $a = 0$. -/
noncomputable def skeletonPlus (M : Type*) [Lattice M] [BoundedOrder M]
    [FiniteDimensionalOrder M] (a : M) : M := by
  classical
  exact if a = ⊥ then ⊥ else
    have : WellFoundedLT M := Order.wellFoundedLT_of_finiteDimensionalOrder
    have : WellFoundedGT M := Order.wellFoundedGT_of_finiteDimensionalOrder
    let _ := Order.completeLatticeOfWellFounded M
    sInf {b : M | b ⋖ a}

/-- Definitional formula for `skeletonStar`. -/
lemma skeletonStar_def (M : Type*) [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M]
    (a : M) :
    skeletonStar M a = by
      classical
      exact if a = ⊤ then ⊤ else
        have : WellFoundedLT M := Order.wellFoundedLT_of_finiteDimensionalOrder
        have : WellFoundedGT M := Order.wellFoundedGT_of_finiteDimensionalOrder
        let _ := Order.completeLatticeOfWellFounded M
        sSup {b : M | a ⋖ b} := by rfl

/-- Definitional formula for `skeletonPlus`. -/
lemma skeletonPlus_def (M : Type*) [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M]
    (a : M) :
    skeletonPlus M a = by
      classical
      exact if a = ⊥ then ⊥ else
        have : WellFoundedLT M := Order.wellFoundedLT_of_finiteDimensionalOrder
        have : WellFoundedGT M := Order.wellFoundedGT_of_finiteDimensionalOrder
        let _ := Order.completeLatticeOfWellFounded M
        sInf {b : M | b ⋖ a} := by rfl

variable {M : Type*} [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M]

/-- Every element $a \in M$ satisfies $a \le a^*$. -/
theorem le_skeletonStar (a : M) : a ≤ skeletonStar M a := by
  rw [skeletonStar_def]; split_ifs with ha
  · exact le_top
  · have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
    have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
    let _ := Order.completeLatticeOfWellFounded M
    obtain ⟨b, hab, _⟩ := exists_covBy_le (lt_top_iff_ne_top.mpr ha)
    exact hab.le.trans (le_sSup hab)

/-- $1^* = 1$. -/
@[simp]
theorem skeletonStar_top : skeletonStar M (⊤ : M) = ⊤ := by
  rw [skeletonStar_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Every cover $b$ of $a$ satisfies $b \le a^*$. -/
theorem covBy_le_skeletonStar {a b : M} (hab : a ⋖ b) : b ≤ skeletonStar M a := by
  rw [skeletonStar_def]; split_ifs with ha
  · exact absurd (ha ▸ hab.lt) not_top_lt
  · have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
    have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
    let _ := Order.completeLatticeOfWellFounded M; exact le_sSup hab

/-- Characterization of upper bounds of $a^*$: $a^* \le u$ iff $a \le u$ and every cover $b$ of
$a$ satisfies $b \le u$. -/
theorem skeletonStar_le_iff {a u : M} :
    skeletonStar M a ≤ u ↔ a ≤ u ∧ ∀ b : M, a ⋖ b → b ≤ u := by
  refine ⟨fun h ↦ ⟨(le_skeletonStar a).trans h, fun _ hab ↦ (covBy_le_skeletonStar hab).trans h⟩,
    fun ⟨hau, hcov⟩ ↦ ?_⟩
  rw [skeletonStar_def]; split_ifs with ha
  · exact ha ▸ hau
  · have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
    have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
    let _ := Order.completeLatticeOfWellFounded M; exact sSup_le fun _ hb ↦ hcov _ hb

/-- Every element $a \in M$ satisfies $a^+ \le a$. -/
theorem skeletonPlus_le (a : M) : skeletonPlus M a ≤ a := by
  rw [skeletonPlus_def]; split_ifs with ha
  · exact bot_le
  · have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
    have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
    let _ := Order.completeLatticeOfWellFounded M
    obtain ⟨b, _, hba⟩ := exists_le_covBy (bot_lt_iff_ne_bot.mpr ha)
    exact (sInf_le hba).trans hba.le

/-- $0^+ = 0$. -/
@[simp]
theorem skeletonPlus_bot : skeletonPlus M (⊥ : M) = ⊥ := by
  rw [skeletonPlus_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Every element $b$ covered by $a$ satisfies $a^+ \le b$. -/
theorem le_skeletonPlus_of_covBy {a b : M} (hba : b ⋖ a) : skeletonPlus M a ≤ b := by
  rw [skeletonPlus_def]; split_ifs with ha
  · exact absurd (ha ▸ hba.lt) not_lt_bot
  · have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
    have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
    let _ := Order.completeLatticeOfWellFounded M; exact sInf_le hba

/-- Characterization of lower bounds of $a^+$: $u \le a^+$ iff $u \le a$ and $u \le b$ for every
$b \prec a$. -/
theorem le_skeletonPlus_iff {u a : M} :
    u ≤ skeletonPlus M a ↔ u ≤ a ∧ ∀ b : M, b ⋖ a → u ≤ b := by
  refine ⟨fun h ↦ ⟨h.trans (skeletonPlus_le a),
    fun _ hba ↦ h.trans (le_skeletonPlus_of_covBy hba)⟩, fun ⟨hua, hcov⟩ ↦ ?_⟩
  rw [skeletonPlus_def]; split_ifs with ha
  · exact ha ▸ hua
  · have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
    have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
    let _ := Order.completeLatticeOfWellFounded M; exact le_sInf fun _ hb ↦ hcov _ hb

/-- Duality between `*` in $M^{\mathrm{op}}$ and `+` in $M$. -/
theorem skeletonStar_toDual (a : M) :
    skeletonStar Mᵒᵈ (OrderDual.toDual a) = OrderDual.toDual (skeletonPlus M a) := by
  apply le_antisymm
  · rw [skeletonStar_le_iff]
    refine ⟨OrderDual.toDual_le_toDual.mpr (skeletonPlus_le a), fun b' hb' ↦ ?_⟩
    have hcov : OrderDual.ofDual b' ⋖ a :=
      toDual_covBy_toDual_iff.mp (show OrderDual.toDual a ⋖ OrderDual.toDual _ from hb')
    exact show skeletonPlus M a ≤ OrderDual.ofDual b' from le_skeletonPlus_of_covBy hcov
  · change OrderDual.ofDual (skeletonStar Mᵒᵈ (OrderDual.toDual a)) ≤ skeletonPlus M a
    rw [le_skeletonPlus_iff]
    refine ⟨show OrderDual.toDual a ≤ skeletonStar Mᵒᵈ (OrderDual.toDual a) from
      le_skeletonStar (OrderDual.toDual a), fun b hb ↦ ?_⟩
    exact show OrderDual.toDual b ≤ skeletonStar Mᵒᵈ (OrderDual.toDual a) from
      covBy_le_skeletonStar (toDual_covBy_toDual_iff.mpr hb)

/-- Duality between `+` in $M^{\mathrm{op}}$ and `*` in $M$. -/
theorem skeletonPlus_toDual (a : M) :
    skeletonPlus Mᵒᵈ (OrderDual.toDual a) = OrderDual.toDual (skeletonStar M a) := by
  apply le_antisymm
  · change skeletonStar M a ≤ OrderDual.ofDual (skeletonPlus Mᵒᵈ (OrderDual.toDual a))
    rw [skeletonStar_le_iff]
    refine ⟨show skeletonPlus Mᵒᵈ (OrderDual.toDual a) ≤ OrderDual.toDual a from
      skeletonPlus_le (OrderDual.toDual a), fun b hb ↦ ?_⟩
    exact show skeletonPlus Mᵒᵈ (OrderDual.toDual a) ≤ OrderDual.toDual b from
      le_skeletonPlus_of_covBy (toDual_covBy_toDual_iff.mpr hb)
  · rw [le_skeletonPlus_iff]
    refine ⟨OrderDual.toDual_le_toDual.mpr (le_skeletonStar a), fun b' hb' ↦ ?_⟩
    have hcov : a ⋖ OrderDual.ofDual b' :=
      toDual_covBy_toDual_iff.mp (show OrderDual.toDual _ ⋖ OrderDual.toDual a from hb')
    exact show OrderDual.ofDual b' ≤ skeletonStar M a from covBy_le_skeletonStar hcov

/-- `Fact` instance witnessing `a ≤ skeletonStar M a`. -/
scoped instance fact_le_skeletonStar (a : M) : Fact (a ≤ skeletonStar M a) :=
  ⟨le_skeletonStar a⟩

/-- `Fact` instance witnessing `skeletonPlus M a ≤ a`. -/
scoped instance fact_skeletonPlus_le (a : M) : Fact (skeletonPlus M a ≤ a) :=
  ⟨skeletonPlus_le a⟩

end StarAndPlus

section IntervalCharacterization

/-- Predicate expressing that `[a, b]` is a maximal atomistic interval in `M`. -/
def IsMaximalAtomisticInterval (M : Type*) [Lattice M] (a b : M) : Prop :=
  ∃ hab : a ≤ b,
    have : Fact (a ≤ b) := ⟨hab⟩
    IsAtomistic (Set.Icc a b) ∧
      ∀ c d : M, ∀ hcd : c ≤ d, c ≤ a → b ≤ d →
        (have : Fact (c ≤ d) := ⟨hcd⟩; IsAtomistic (Set.Icc c d)) → c = a ∧ d = b

/-- Definitional characterization of `IsMaximalAtomisticInterval`. -/
lemma isMaximalAtomisticInterval_def (M : Type*) [Lattice M] (a b : M) :
    IsMaximalAtomisticInterval M a b ↔
      ∃ hab : a ≤ b,
        have : Fact (a ≤ b) := ⟨hab⟩
        IsAtomistic (Set.Icc a b) ∧
          ∀ c d : M, ∀ hcd : c ≤ d, c ≤ a → b ≤ d →
            (have : Fact (c ≤ d) := ⟨hcd⟩; IsAtomistic (Set.Icc c d)) → c = a ∧ d = b :=
  Iff.rfl

variable {M : Type*} [Lattice M] [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M]

/-- Wille's theorem for $[a, a^*]$: every interval `[a, skeletonStar M a]` is atomistic. -/
theorem isAtomistic_Icc_star (a : M) : IsAtomistic (Set.Icc a (skeletonStar M a)) := by
  have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
  have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
  rw [Order.isAtomistic_Icc_iff_isLUB_insert_covBy]
  refine ⟨by rintro c (hc | ⟨_, hcb⟩); exacts [hc ▸ le_skeletonStar a, hcb], fun u hu ↦ ?_⟩
  exact skeletonStar_le_iff.mpr ⟨hu (Set.mem_insert a _),
    fun b hab ↦ hu (Set.mem_insert_of_mem a ⟨hab, covBy_le_skeletonStar hab⟩)⟩

/-- Every interval `[a, skeletonStar M a]` is coatomistic. -/
theorem isCoatomistic_Icc_star (a : M) : IsCoatomistic (Set.Icc a (skeletonStar M a)) := by
  have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
  have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
  have : WellFoundedLT (Set.Icc a (skeletonStar M a)) :=
    StrictMono.wellFoundedLT (Subtype.strictMono_coe _)
  have : WellFoundedGT (Set.Icc a (skeletonStar M a)) :=
    StrictMono.wellFoundedGT (Subtype.strictMono_coe _)
  have : IsAtomistic (Set.Icc a (skeletonStar M a)) := isAtomistic_Icc_star a
  exact Order.IsAtomistic.isCoatomistic_of_isModularLattice

/-- Every interval `[skeletonPlus M a, a]` is coatomistic. -/
theorem isCoatomistic_Icc_plus (a : M) : IsCoatomistic (Set.Icc (skeletonPlus M a) a) := by
  have : Fact (OrderDual.toDual a ≤ OrderDual.toDual (skeletonPlus M a)) :=
    ⟨OrderDual.toDual_le_toDual.mpr (skeletonPlus_le a)⟩
  have hstar :
      IsAtomistic (Set.Icc (OrderDual.toDual a) (OrderDual.toDual (skeletonPlus M a))) := by
    have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := Mᵒᵈ)
    have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := Mᵒᵈ)
    have h_eq : skeletonStar Mᵒᵈ (OrderDual.toDual a) = OrderDual.toDual (skeletonPlus M a) :=
      skeletonStar_toDual a
    rw [Order.isAtomistic_Icc_iff_isLUB_insert_covBy]
    refine ⟨by rintro c (hc | ⟨_, hcb⟩); exacts
      [hc ▸ OrderDual.toDual_le_toDual.mpr (skeletonPlus_le a), hcb], fun u hu ↦ ?_⟩
    exact h_eq.ge.trans (skeletonStar_le_iff.mpr ⟨hu (Set.mem_insert _ _),
      fun b hab ↦ hu (Set.mem_insert_of_mem _ ⟨hab, h_eq ▸ covBy_le_skeletonStar hab⟩)⟩)
  have : IsAtomistic (Set.Icc (skeletonPlus M a) a)ᵒᵈ :=
    isAtomistic_of_orderIso (iccDualOrderIso (a := skeletonPlus M a) (b := a)).symm
  exact isAtomistic_dual_iff_isCoatomistic.mp this

/-- Every interval `[skeletonPlus M a, a]` is atomistic. -/
theorem isAtomistic_Icc_plus (a : M) : IsAtomistic (Set.Icc (skeletonPlus M a) a) := by
  have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
  have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
  have : WellFoundedLT (Set.Icc (skeletonPlus M a) a) :=
    StrictMono.wellFoundedLT (Subtype.strictMono_coe _)
  have : WellFoundedGT (Set.Icc (skeletonPlus M a) a) :=
    StrictMono.wellFoundedGT (Subtype.strictMono_coe _)
  have : IsCoatomistic (Set.Icc (skeletonPlus M a) a) := isCoatomistic_Icc_plus a
  exact Order.IsCoatomistic.isAtomistic_of_isModularLattice

/-- An interval $[a, b]$ is atomistic if and only if $b \le a^*$. -/
theorem isAtomistic_Icc_iff_le_star {a b : M} [Fact (a ≤ b)] :
    IsAtomistic (Set.Icc a b) ↔ b ≤ skeletonStar M a := by
  have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
  have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
  refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
  · rw [Order.isAtomistic_Icc_iff_isLUB_insert_covBy] at h
    exact h.2 <| by rintro c (hc | ⟨hac, _⟩); exacts
      [hc ▸ le_skeletonStar a, covBy_le_skeletonStar hac]
  · rcases (Fact.out : a ≤ b).eq_or_lt with h_eq | hab
    · rw [Order.isAtomistic_Icc_iff_isLUB_insert_covBy]
      refine ⟨by rintro c (hc | ⟨_, hcb⟩); exacts [hc ▸ h_eq.le, hcb],
        fun u hu ↦ h_eq ▸ hu (Set.mem_insert a _)⟩
    · rw [Order.isAtomistic_Icc_iff_isLUB_covBy hab]
      have : IsAtomistic (Set.Icc a (skeletonStar M a)) := isAtomistic_Icc_star a
      let b' : Set.Icc a (skeletonStar M a) := ⟨b, hab.le, hb⟩
      have hlub := _root_.isLUB_atoms_le b'
      have hord : (Set.range (OrderEmbedding.subtype
          (· ∈ Set.Icc a (skeletonStar M a)))).OrdConnected := by
        rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]; exact Set.ordConnected_Icc
      have hatom : ∀ x : Set.Icc a (skeletonStar M a), IsAtom x ↔ a ⋖ (x : M) := fun x ↦
        bot_covBy_iff.symm.trans (hord.apply_covBy_apply_iff
          (OrderEmbedding.subtype (· ∈ Set.Icc a (skeletonStar M a)))).symm
      refine ⟨fun c hc ↦ hc.2, fun u hu ↦ ?_⟩
      obtain ⟨c₀, hc₀a, hc₀b⟩ := exists_covBy_le hab
      let u' : Set.Icc a (skeletonStar M a) :=
        ⟨u ⊓ b, le_inf (hc₀a.le.trans (hu ⟨hc₀a, hc₀b⟩)) hab.le, inf_le_right.trans hb⟩
      have hbu' : b' ≤ u' := hlub.2 fun x ⟨hx_at, hxb⟩ ↦
        le_inf (hu ⟨(hatom x).mp hx_at, hxb⟩) hxb
      exact (show b ≤ u ⊓ b from hbu').trans inf_le_left

/-- An interval $[a, b]$ is atomistic if and only if $b^+ \le a$. -/
theorem isAtomistic_Icc_iff_plus_le {a b : M} [Fact (a ≤ b)] :
    IsAtomistic (Set.Icc a b) ↔ skeletonPlus M b ≤ a := by
  have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
  have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
  have : WellFoundedLT (Set.Icc a b) := StrictMono.wellFoundedLT (Subtype.strictMono_coe _)
  have : WellFoundedGT (Set.Icc a b) := StrictMono.wellFoundedGT (Subtype.strictMono_coe _)
  have : Fact (OrderDual.toDual b ≤ OrderDual.toDual a) :=
    ⟨OrderDual.toDual_le_toDual.mpr Fact.out⟩
  calc IsAtomistic (Set.Icc a b)
      ↔ IsCoatomistic (Set.Icc a b) :=
        ⟨fun _ ↦ Order.IsAtomistic.isCoatomistic_of_isModularLattice,
         fun _ ↦ Order.IsCoatomistic.isAtomistic_of_isModularLattice⟩
    _ ↔ IsAtomistic (Set.Icc a b)ᵒᵈ := isAtomistic_dual_iff_isCoatomistic.symm
    _ ↔ IsAtomistic (Set.Icc (OrderDual.toDual b) (OrderDual.toDual a)) :=
        ⟨fun _ ↦ isAtomistic_of_orderIso (iccDualOrderIso (a := a) (b := b)),
         fun _ ↦ isAtomistic_of_orderIso (iccDualOrderIso (a := a) (b := b)).symm⟩
    _ ↔ OrderDual.toDual a ≤ skeletonStar Mᵒᵈ (OrderDual.toDual b) :=
        isAtomistic_Icc_iff_le_star (M := Mᵒᵈ)
    _ ↔ skeletonPlus M b ≤ a := by rw [skeletonStar_toDual b, OrderDual.toDual_le_toDual]

private lemma skeletonStar_mono_aux : Monotone (skeletonStar M) := by
  intro a b hab
  rw [skeletonStar_le_iff]
  refine ⟨hab.trans (le_skeletonStar b), fun c hac ↦ ?_⟩
  rcases ModularLattice.sup_eq_or_covBy_of_covBy hac b with hsup | hcov
  · have heq : c ⊔ b = b := hsup.symm.trans (sup_eq_right.mpr hab)
    exact (le_sup_left.trans heq.le).trans (le_skeletonStar b)
  · rw [sup_eq_right.mpr hab] at hcov; exact le_sup_left.trans (covBy_le_skeletonStar hcov)

private lemma skeletonPlus_mono_aux : Monotone (skeletonPlus M) := by
  intro a b hab
  have hdual := skeletonStar_mono_aux (M := Mᵒᵈ) (OrderDual.toDual_le_toDual.mpr hab)
  rwa [skeletonStar_toDual, skeletonStar_toDual, OrderDual.toDual_le_toDual] at hdual

/-- Characterization of maximal atomistic intervals: `[a, b]` is maximal atomistic iff
`a ≤ b`, `b = a^*`, and `b^+ = a`. -/
theorem isMaximalAtomisticInterval_iff {a b : M} :
    IsMaximalAtomisticInterval M a b ↔ a ≤ b ∧ b = skeletonStar M a ∧ skeletonPlus M b = a := by
  rw [isMaximalAtomisticInterval_def]
  refine ⟨fun ⟨hab, hat, hmax⟩ ↦ ?_, fun ⟨hab, hb, ha⟩ ↦ ?_⟩
  · have : Fact (a ≤ b) := ⟨hab⟩
    have h1 := hmax a (skeletonStar M a) (le_skeletonStar a) le_rfl
      (isAtomistic_Icc_iff_le_star.mp hat) (isAtomistic_Icc_star a)
    have h2 := hmax (skeletonPlus M b) b (skeletonPlus_le b)
      (isAtomistic_Icc_iff_plus_le.mp hat) le_rfl (isAtomistic_Icc_plus b)
    exact ⟨hab, h1.2.symm, h2.1⟩
  · refine ⟨hab, ?_, fun c d hcd hca hbd hcd_at ↦ ?_⟩
    · have : Fact (a ≤ b) := ⟨hab⟩; exact isAtomistic_Icc_iff_le_star.mpr hb.le
    · have : Fact (c ≤ d) := ⟨hcd⟩
      have hd_le : d ≤ b := (isAtomistic_Icc_iff_le_star.mp hcd_at).trans
        ((skeletonStar_mono_aux hca).trans hb.symm.le)
      have ha_le : a ≤ c := (ha.symm.le.trans (skeletonPlus_mono_aux hbd)).trans
        (isAtomistic_Icc_iff_plus_le.mp hcd_at)
      exact ⟨le_antisymm hca ha_le, le_antisymm hd_le hbd⟩

end IntervalCharacterization

section Lemma6_1

variable {M : Type*} [Lattice M] [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M]

/-- **Lemma 6.1(a)**: $a \le b \implies a^* \le b^*$. -/
theorem skeletonStar_mono : Monotone (skeletonStar M) := skeletonStar_mono_aux

/-- **Lemma 6.1(a$^\delta$)**: $a \le b \implies a^+ \le b^+$. -/
theorem skeletonPlus_mono : Monotone (skeletonPlus M) := skeletonPlus_mono_aux

/-- **Lemma 6.1(b$^\delta$) (lower bound)**: $a^+ \le a^{*+}$. -/
theorem skeletonPlus_le_plus_star (a : M) : skeletonPlus M a ≤ skeletonPlus M (skeletonStar M a) :=
  skeletonPlus_mono (le_skeletonStar a)

/-- **Lemma 6.1(b$^\delta$) (upper bound)**: $a^{*+} \le a$. -/
theorem skeletonPlus_star_le (a : M) : skeletonPlus M (skeletonStar M a) ≤ a := by
  have : Fact (a ≤ skeletonStar M a) := fact_le_skeletonStar a
  have := Order.wellFoundedLT_of_finiteDimensionalOrder (L := M)
  have := Order.wellFoundedGT_of_finiteDimensionalOrder (L := M)
  have : WellFoundedLT (Set.Icc a (skeletonStar M a)) :=
    StrictMono.wellFoundedLT (Subtype.strictMono_coe _)
  have : WellFoundedGT (Set.Icc a (skeletonStar M a)) :=
    StrictMono.wellFoundedGT (Subtype.strictMono_coe _)
  have : IsCoatomistic (Set.Icc a (skeletonStar M a)) := isCoatomistic_Icc_star a
  have hglb : IsGLB {c : Set.Icc a (skeletonStar M a) | IsCoatom c}
      (⊥ : Set.Icc a (skeletonStar M a)) :=
    Order.isCoatomistic_iff_isGLB_coatoms_of_wellFounded.mp this
  have hord : (Set.range (OrderEmbedding.subtype
      (· ∈ Set.Icc a (skeletonStar M a)))).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]; exact Set.ordConnected_Icc
  let u : Set.Icc a (skeletonStar M a) :=
    ⟨a ⊔ skeletonPlus M (skeletonStar M a), le_sup_left,
      sup_le (le_skeletonStar a) (skeletonPlus_le _)⟩
  have hle_bot : u ≤ (⊥ : Set.Icc a (skeletonStar M a)) := hglb.2 fun c hc ↦ by
    have hcov : (c : M) ⋖ skeletonStar M a :=
      (hord.apply_covBy_apply_iff (OrderEmbedding.subtype _)).mpr (covBy_top_iff.mpr hc)
    exact sup_le c.2.1 (le_skeletonPlus_of_covBy hcov)
  exact le_sup_right.trans (show a ⊔ skeletonPlus M (skeletonStar M a) ≤ a from hle_bot)

/-- **Lemma 6.1(b) (lower bound)**: $a \le a^{+*}$. -/
theorem le_skeletonStar_plus (a : M) : a ≤ skeletonStar M (skeletonPlus M a) := by
  have h := skeletonPlus_star_le (M := Mᵒᵈ) (OrderDual.toDual a)
  rwa [skeletonStar_toDual, skeletonPlus_toDual, OrderDual.toDual_le_toDual] at h

/-- **Lemma 6.1(b) (upper bound)**: $a^{+*} \le a^*$. -/
theorem skeletonStar_plus_le (a : M) : skeletonStar M (skeletonPlus M a) ≤ skeletonStar M a :=
  skeletonStar_mono (skeletonPlus_le a)

/-- **Lemma 6.1(c)**: $a^{*+*} = a^*$. -/
theorem skeletonStar_plus_star (a : M) :
    skeletonStar M (skeletonPlus M (skeletonStar M a)) = skeletonStar M a :=
  le_antisymm (skeletonStar_mono (skeletonPlus_star_le a)) (le_skeletonStar_plus (skeletonStar M a))

/-- **Lemma 6.1(c$^\delta$)**: $a^{+*+} = a^+$. -/
theorem skeletonPlus_star_plus (a : M) :
    skeletonPlus M (skeletonStar M (skeletonPlus M a)) = skeletonPlus M a :=
  le_antisymm (skeletonPlus_star_le (skeletonPlus M a)) (skeletonPlus_mono (le_skeletonStar_plus a))

/-- **Lemma 6.1(d)**: Fixed points of `a ↦ a^{*+}` are closed under joins. -/
theorem skeletonPlus_star_sup {a b : M} (ha : skeletonPlus M (skeletonStar M a) = a)
    (hb : skeletonPlus M (skeletonStar M b) = b) :
    skeletonPlus M (skeletonStar M (a ⊔ b)) = a ⊔ b :=
  le_antisymm (skeletonPlus_star_le (a ⊔ b)) (sup_le
    (ha.symm.le.trans (skeletonPlus_mono (skeletonStar_mono le_sup_left)))
    (hb.symm.le.trans (skeletonPlus_mono (skeletonStar_mono le_sup_right))))

/-- **Lemma 6.1(d$^\delta$)**: Fixed points of `a ↦ a^{+*}` are closed under meets. -/
theorem skeletonStar_plus_inf {a b : M} (ha : skeletonStar M (skeletonPlus M a) = a)
    (hb : skeletonStar M (skeletonPlus M b) = b) :
    skeletonStar M (skeletonPlus M (a ⊓ b)) = a ⊓ b :=
  le_antisymm (le_inf
    ((skeletonStar_mono (skeletonPlus_mono inf_le_left)).trans ha.le)
    ((skeletonStar_mono (skeletonPlus_mono inf_le_right)).trans hb.le))
    (le_skeletonStar_plus (a ⊓ b))

private lemma skeletonPlus_sup_of_exists_covBy {a b : M} (hc : ∃ c : M, c ⋖ a ∧ c ⋖ b) :
    skeletonPlus M (a ⊔ b) = skeletonPlus M a ⊔ skeletonPlus M b := by
  obtain ⟨c, hca, hcb⟩ := hc
  let u := skeletonPlus M a ⊔ skeletonPlus M b
  have hua : u ≤ a := sup_le (skeletonPlus_le a) ((le_skeletonPlus_of_covBy hcb).trans hca.le)
  have hub : u ≤ b := sup_le ((le_skeletonPlus_of_covBy hca).trans hcb.le) (skeletonPlus_le b)
  have ha_star : a ≤ skeletonStar M u := by
    have : Fact (u ≤ a) := ⟨hua⟩
    exact isAtomistic_Icc_iff_le_star.mp (isAtomistic_Icc_iff_plus_le.mpr le_sup_left)
  have hb_star : b ≤ skeletonStar M u := by
    have : Fact (u ≤ b) := ⟨hub⟩
    exact isAtomistic_Icc_iff_le_star.mp (isAtomistic_Icc_iff_plus_le.mpr le_sup_right)
  have hu_fix := skeletonPlus_star_sup (skeletonPlus_star_plus a) (skeletonPlus_star_plus b)
  exact le_antisymm ((skeletonPlus_mono (sup_le ha_star hb_star)).trans hu_fix.le)
    (sup_le (skeletonPlus_mono le_sup_left) (skeletonPlus_mono le_sup_right))

/-- **Lemma 6.1(e)**: $(a \sqcup b)^+ = a^+ \sqcup b^+$. -/
theorem skeletonPlus_sup (a b : M) :
    skeletonPlus M (a ⊔ b) = skeletonPlus M a ⊔ skeletonPlus M b := by
  suffices h : ∀ n : ℕ, ∀ a b : M, PaperLib.Order.rank a + PaperLib.Order.rank b = n →
      skeletonPlus M (a ⊔ b) = skeletonPlus M a ⊔ skeletonPlus M b from h _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro a b hn
  by_cases ha : a = ⊥
  · subst ha; simp
  · by_cases hb : b = ⊥
    · subst hb; simp
    · obtain ⟨a₀, _, ha₀a⟩ := exists_le_covBy (bot_lt_iff_ne_bot.mpr ha)
      have hrank : PaperLib.Order.rank a₀ + PaperLib.Order.rank b < n := by
        have hlt := PaperLib.Order.rank_strictMono ha₀a.lt; omega
      have ih_a0b := ih _ hrank a₀ b rfl
      have ha₀_plus : skeletonPlus M a₀ ≤ skeletonPlus M a := skeletonPlus_mono ha₀a.le
      by_cases ha_le : a ≤ a₀ ⊔ b
      · have hsup_eq : a ⊔ b = a₀ ⊔ b :=
          le_antisymm (sup_le ha_le le_sup_right) (sup_le_sup_right ha₀a.le b)
        calc skeletonPlus M (a ⊔ b)
            = skeletonPlus M a ⊔ skeletonPlus M (a ⊔ b) :=
              (sup_eq_right.mpr (skeletonPlus_mono le_sup_left)).symm
          _ = skeletonPlus M a ⊔ (skeletonPlus M a₀ ⊔ skeletonPlus M b) := by
              rw [hsup_eq, ih_a0b]
          _ = skeletonPlus M a ⊔ skeletonPlus M b := by
              rw [← sup_assoc, sup_eq_left.mpr ha₀_plus]
      · obtain ⟨s, hs_head, hs_last⟩ :=
          PaperLib.IsUpperModularLattice.exists_covBy_series (le_sup_left : a₀ ≤ a₀ ⊔ b)
        let slt : LTSeries M := ⟨s.length, s, fun i ↦ (s.step i).lt⟩
        have hchain : ∀ k : Fin (s.length + 1),
            skeletonPlus M (a ⊔ s k) = skeletonPlus M a ⊔ skeletonPlus M (s k) := by
          intro k
          induction k using Fin.induction with
          | zero =>
            have h0 : s 0 = a₀ := hs_head
            rw [h0, sup_eq_left.mpr ha₀a.le, sup_eq_left.mpr ha₀_plus]
          | succ i ih_i =>
            let x := s i.castSucc; let y := s i.succ
            have hxy : x ⋖ y := s.step i
            have ha₀x : a₀ ≤ x := hs_head ▸ slt.head_le i.castSucc
            have hys : y ≤ a₀ ⊔ b := hs_last ▸ slt.monotone (Fin.le_last i.succ)
            have hinf : a ⊓ x = a₀ := by
              rcases ha₀a.eq_or_eq (le_inf ha₀a.le ha₀x) inf_le_left with h1 | h1
              · exact h1
              · exact absurd ((inf_eq_left.mp h1).trans (hxy.le.trans hys)) ha_le
            have hcov_ax : x ⋖ a ⊔ x := covBy_sup_of_inf_covBy_left (hinf.symm ▸ ha₀a)
            calc skeletonPlus M (a ⊔ y)
                = skeletonPlus M ((a ⊔ x) ⊔ y) := by rw [sup_assoc, sup_eq_right.mpr hxy.le]
              _ = skeletonPlus M (a ⊔ x) ⊔ skeletonPlus M y :=
                  skeletonPlus_sup_of_exists_covBy ⟨x, hcov_ax, hxy⟩
              _ = skeletonPlus M a ⊔ (skeletonPlus M x ⊔ skeletonPlus M y) := by
                  rw [ih_i, sup_assoc]
              _ = skeletonPlus M a ⊔ skeletonPlus M y := by
                  rw [sup_eq_right.mpr (skeletonPlus_mono hxy.le)]
        have hlast := hchain (Fin.last s.length)
        rw [show s (Fin.last s.length) = a₀ ⊔ b from hs_last, ← sup_assoc,
          sup_eq_left.mpr ha₀a.le] at hlast
        calc skeletonPlus M (a ⊔ b)
            = skeletonPlus M a ⊔ (skeletonPlus M a₀ ⊔ skeletonPlus M b) := by
              rw [hlast, ih_a0b]
          _ = skeletonPlus M a ⊔ skeletonPlus M b := by
              rw [← sup_assoc, sup_eq_left.mpr ha₀_plus]

/-- **Lemma 6.1(e$^\delta$)**: $(a \sqcap b)^* = a^* \sqcap b^*$. -/
theorem skeletonStar_inf (a b : M) :
    skeletonStar M (a ⊓ b) = skeletonStar M a ⊓ skeletonStar M b := by
  have h := skeletonPlus_sup (M := Mᵒᵈ) (OrderDual.toDual a) (OrderDual.toDual b)
  change skeletonPlus Mᵒᵈ (OrderDual.toDual (a ⊓ b)) =
    skeletonPlus Mᵒᵈ (OrderDual.toDual a) ⊔ skeletonPlus Mᵒᵈ (OrderDual.toDual b) at h
  rw [skeletonPlus_toDual, skeletonPlus_toDual, skeletonPlus_toDual] at h
  exact OrderDual.toDual.injective h

end Lemma6_1

section SkeletonSection

/-- The skeleton $S(M)$ of a finite-length lattice $M$, consisting of the smallest elements of
maximal atomistic intervals (equivalently elements $x \in M$ satisfying $x^{*+} = x$). -/
structure Skeleton (M : Type*) [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M] where
  /-- The underlying element of `M`. -/
  val : M
  /-- Fixed-point property $x^{*+} = x$. -/
  plus_star_eq : skeletonPlus M (skeletonStar M val) = val

namespace Skeleton

variable {M : Type*} [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M]

/-- Extensionality for `Skeleton M`: equality holds iff the underlying values in `M` agree. -/
@[ext] theorem ext {x y : Skeleton M} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

/-- `Skeleton.val` is injective. -/
theorem val_injective : Function.Injective (Skeleton.val : Skeleton M → M) := fun _ _ h ↦ ext h

/-- Partial order on `Skeleton M` induced from `M`. -/
instance instPartialOrder : PartialOrder (Skeleton M) :=
  PartialOrder.lift Skeleton.val Skeleton.val_injective

/-- Characterization of `≤` on `Skeleton M`. -/
@[simp] theorem le_def {x y : Skeleton M} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Characterization of `<` on `Skeleton M`. -/
theorem lt_def {x y : Skeleton M} : x < y ↔ x.val < y.val := Iff.rfl

/-- `Skeleton.val` is strictly monotone. -/
theorem val_strictMono : StrictMono (Skeleton.val : Skeleton M → M) := fun _ _ h ↦ h

section Modular

variable [IsModularLattice M]

/-- **Theorem 6.2(f)**: every `x : Skeleton M` yields a maximal atomistic interval `[x, x^*]`. -/
theorem isMaximalAtomisticInterval (x : Skeleton M) :
    IsMaximalAtomisticInterval M x.val (skeletonStar M x.val) :=
  isMaximalAtomisticInterval_iff.mpr ⟨le_skeletonStar x.val, rfl, x.plus_star_eq⟩

/-- **Theorem 6.2(f)**: every maximal atomistic interval `[a, b]` arises from `a : Skeleton M` with
`b = a^*`. -/
theorem exists_mem_of_isMaximalAtomisticInterval {a b : M}
    (h : IsMaximalAtomisticInterval M a b) :
    ∃ x : Skeleton M, x.val = a ∧ skeletonStar M x.val = b := by
  obtain ⟨_, rfl, ha⟩ := isMaximalAtomisticInterval_iff.mp h; exact ⟨⟨a, ha⟩, rfl, rfl⟩

/-- **Theorem 6.2(f)**: $a^{*+} = a$ iff $a$ is the smallest element of a maximal atomistic
interval. -/
theorem mem_iff_exists_isMaximalAtomisticInterval (a : M) :
    skeletonPlus M (skeletonStar M a) = a ↔ ∃ b : M, IsMaximalAtomisticInterval M a b :=
  ⟨fun h ↦ ⟨skeletonStar M a, isMaximalAtomisticInterval_iff.mpr ⟨le_skeletonStar a, rfl, h⟩⟩,
   fun ⟨_, h⟩ ↦ by obtain ⟨_, rfl, ha⟩ := isMaximalAtomisticInterval_iff.mp h; exact ha⟩

/-- `Skeleton M` is finite-dimensional. -/
instance instFiniteDimensionalOrder : FiniteDimensionalOrder (Skeleton M) := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · exact Order.krullDim_ne_bot_iff.mpr ⟨⟨⊥, le_antisymm (skeletonPlus_star_le ⊥) bot_le⟩⟩
  · have hle : Order.krullDim (Skeleton M) ≤ Order.krullDim M :=
      Order.krullDim_le_of_strictMono Skeleton.val Skeleton.val_strictMono
    intro htop; rw [htop] at hle
    exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)

/-- **Theorem 6.2(g)**: lattice structure on `Skeleton M` with `x ⊔ y = x + y` and
`x ⊓ y = (x ⋅ y)^{*+}`. -/
noncomputable instance instLattice : Lattice (Skeleton M) where
  __ := instPartialOrder
  sup x y := ⟨x.val ⊔ y.val, skeletonPlus_star_sup x.plus_star_eq y.plus_star_eq⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ hxz hyz := sup_le hxz hyz
  inf x y := ⟨skeletonPlus M (skeletonStar M (x.val ⊓ y.val)),
    congrArg (skeletonPlus M) (skeletonStar_plus_star (x.val ⊓ y.val))⟩
  inf_le_left x y := (skeletonPlus_star_le (x.val ⊓ y.val)).trans inf_le_left
  inf_le_right x y := (skeletonPlus_star_le (x.val ⊓ y.val)).trans inf_le_right
  le_inf x _ _ hxy hxz :=
    x.plus_star_eq.symm.le.trans (skeletonPlus_mono (skeletonStar_mono (le_inf hxy hxz)))

/-- **Theorem 6.2(g)**: bounded order structure on `Skeleton M` with `⊥ = 0` and `⊤ = 1^+`. -/
noncomputable instance instBoundedOrder : BoundedOrder (Skeleton M) where
  bot := ⟨⊥, le_antisymm (skeletonPlus_star_le ⊥) bot_le⟩
  bot_le _ := bot_le
  top := ⟨skeletonPlus M ⊤, by rw [← skeletonStar_top (M := M), skeletonPlus_star_plus]⟩
  le_top x := x.plus_star_eq.symm.le.trans
    ((skeletonPlus_mono (skeletonStar_mono le_top)).trans_eq (by rw [skeletonStar_top]))

/-- Coercion to `M` preserves `⊔` in `Skeleton M`. -/
@[simp] theorem val_sup (x y : Skeleton M) : (x ⊔ y).val = x.val ⊔ y.val := rfl

/-- Coercion of `x ⊓ y` in `Skeleton M` to `M`. -/
@[simp] theorem val_inf (x y : Skeleton M) :
    (x ⊓ y).val = skeletonPlus M (skeletonStar M (x.val ⊓ y.val)) := rfl

/-- Coercion of `⊥ : Skeleton M` to `M`. -/
@[simp] theorem val_bot : (⊥ : Skeleton M).val = ⊥ := rfl

/-- Coercion of `⊤ : Skeleton M` to `M`. -/
@[simp] theorem val_top : (⊤ : Skeleton M).val = skeletonPlus M ⊤ := rfl

/-- **Lemma 6.3**: If $x \prec y$ in $S(M)$, then $x < y \le x^*$ in $M$. -/
theorem lt_and_le_star_of_covBy {x y : Skeleton M} (hxy : x ⋖ y) :
    x.val < y.val ∧ y.val ≤ skeletonStar M x.val := by
  have hlt : x.val < y.val := val_strictMono hxy.lt
  obtain ⟨a, hxa, hay⟩ := exists_le_covBy hlt
  let z : Skeleton M :=
    ⟨skeletonPlus M (skeletonStar M a), congrArg (skeletonPlus M) (skeletonStar_plus_star a)⟩
  have hxz : x ≤ z := x.plus_star_eq.symm.le.trans (skeletonPlus_mono (skeletonStar_mono hxa))
  have hzy : z ≤ y := (skeletonPlus_mono (skeletonStar_mono hay.le)).trans y.plus_star_eq.le
  have hzx : z = x := (hxy.eq_or_eq hxz hzy).resolve_right fun h ↦
    ((skeletonPlus_star_le a).trans_lt hay.lt).ne (congrArg Skeleton.val h)
  have hstar_eq : skeletonStar M x.val = skeletonStar M a := by
    rw [← congrArg Skeleton.val hzx, skeletonStar_plus_star]
  exact ⟨hlt, (covBy_le_skeletonStar hay).trans_eq hstar_eq.symm⟩

end Modular

end Skeleton

end SkeletonSection

section DualSkeletonSection

/-- The dual skeleton $S^\delta(M)$ of a finite-length lattice $M$, consisting of the largest
elements of maximal atomistic intervals (equivalently elements $y \in M$ satisfying
$y^{+*} = y$). -/
structure DualSkeleton (M : Type*) [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M] where
  /-- The underlying element of `M`. -/
  val : M
  /-- Fixed-point property $y^{+*} = y$. -/
  star_plus_eq : skeletonStar M (skeletonPlus M val) = val

namespace DualSkeleton

variable {M : Type*} [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M]

/-- Extensionality for `DualSkeleton M`: equality holds iff the underlying values in `M`
agree. -/
@[ext] theorem ext {x y : DualSkeleton M} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

/-- `DualSkeleton.val` is injective. -/
theorem val_injective : Function.Injective (DualSkeleton.val : DualSkeleton M → M) :=
  fun _ _ h ↦ ext h

/-- Partial order on `DualSkeleton M` induced from `M`. -/
instance instPartialOrder : PartialOrder (DualSkeleton M) :=
  PartialOrder.lift DualSkeleton.val DualSkeleton.val_injective

/-- Characterization of `≤` on `DualSkeleton M`. -/
@[simp] theorem le_def {x y : DualSkeleton M} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Characterization of `<` on `DualSkeleton M`. -/
theorem lt_def {x y : DualSkeleton M} : x < y ↔ x.val < y.val := Iff.rfl

/-- `DualSkeleton.val` is strictly monotone. -/
theorem val_strictMono : StrictMono (DualSkeleton.val : DualSkeleton M → M) := fun _ _ h ↦ h

section Modular

variable [IsModularLattice M]

/-- Every `y : DualSkeleton M` yields a maximal atomistic interval `[y^+, y]`. -/
theorem isMaximalAtomisticInterval (y : DualSkeleton M) :
    IsMaximalAtomisticInterval M (skeletonPlus M y.val) y.val :=
  isMaximalAtomisticInterval_iff.mpr ⟨skeletonPlus_le y.val, y.star_plus_eq.symm, rfl⟩

/-- Every maximal atomistic interval `[a, b]` arises from `b : DualSkeleton M` with `a = b^+`. -/
theorem exists_mem_of_isMaximalAtomisticInterval {a b : M}
    (h : IsMaximalAtomisticInterval M a b) :
    ∃ y : DualSkeleton M, skeletonPlus M y.val = a ∧ y.val = b := by
  obtain ⟨_, hb, rfl⟩ := isMaximalAtomisticInterval_iff.mp h; exact ⟨⟨b, hb.symm⟩, rfl, rfl⟩

/-- $b^{+*} = b$ iff $b$ is the largest element of a maximal atomistic interval. -/
theorem mem_iff_exists_isMaximalAtomisticInterval (b : M) :
    skeletonStar M (skeletonPlus M b) = b ↔ ∃ a : M, IsMaximalAtomisticInterval M a b :=
  ⟨fun h ↦ ⟨skeletonPlus M b, isMaximalAtomisticInterval_iff.mpr ⟨skeletonPlus_le b, h.symm, rfl⟩⟩,
   fun ⟨_, h⟩ ↦ by obtain ⟨_, hb, rfl⟩ := isMaximalAtomisticInterval_iff.mp h; exact hb.symm⟩

/-- `DualSkeleton M` is finite-dimensional. -/
instance instFiniteDimensionalOrder : FiniteDimensionalOrder (DualSkeleton M) := by
  refine Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨?_, ?_⟩
  · exact Order.krullDim_ne_bot_iff.mpr ⟨⟨⊤, le_antisymm le_top (le_skeletonStar_plus ⊤)⟩⟩
  · have hle : Order.krullDim (DualSkeleton M) ≤ Order.krullDim M :=
      Order.krullDim_le_of_strictMono DualSkeleton.val DualSkeleton.val_strictMono
    intro htop; rw [htop] at hle
    exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)

/-- Lattice structure on `DualSkeleton M` with `x ⊓ y = x ⋅ y` and `x ⊔ y = (x + y)^{+*}`. -/
noncomputable instance instLattice : Lattice (DualSkeleton M) where
  __ := instPartialOrder
  sup x y := ⟨skeletonStar M (skeletonPlus M (x.val ⊔ y.val)),
    congrArg (skeletonStar M) (skeletonPlus_star_plus (x.val ⊔ y.val))⟩
  le_sup_left x y := le_sup_left.trans (le_skeletonStar_plus (x.val ⊔ y.val))
  le_sup_right x y := le_sup_right.trans (le_skeletonStar_plus (x.val ⊔ y.val))
  sup_le _ _ z hxz hyz :=
    (skeletonStar_mono (skeletonPlus_mono (sup_le hxz hyz))).trans z.star_plus_eq.le
  inf x y := ⟨x.val ⊓ y.val, skeletonStar_plus_inf x.star_plus_eq y.star_plus_eq⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hxy hxz := le_inf hxy hxz

/-- Bounded order structure on `DualSkeleton M` with `⊥ = 0^*` and `⊤ = 1`. -/
noncomputable instance instBoundedOrder : BoundedOrder (DualSkeleton M) where
  bot := ⟨skeletonStar M ⊥, by rw [← skeletonPlus_bot (M := M), skeletonStar_plus_star]⟩
  bot_le x := ((by rw [skeletonPlus_bot] : skeletonStar M ⊥ =
    skeletonStar M (skeletonPlus M ⊥)).le.trans
      (skeletonStar_mono (skeletonPlus_mono bot_le))).trans x.star_plus_eq.le
  top := ⟨⊤, le_antisymm le_top (le_skeletonStar_plus ⊤)⟩
  le_top _ := le_top

/-- Coercion of `x ⊔ y` in `DualSkeleton M` to `M`. -/
@[simp] theorem val_sup (x y : DualSkeleton M) :
    (x ⊔ y).val = skeletonStar M (skeletonPlus M (x.val ⊔ y.val)) := rfl

/-- Coercion to `M` preserves `⊓` in `DualSkeleton M`. -/
@[simp] theorem val_inf (x y : DualSkeleton M) : (x ⊓ y).val = x.val ⊓ y.val := rfl

/-- Coercion of `⊥ : DualSkeleton M` to `M`. -/
@[simp] theorem val_bot : (⊥ : DualSkeleton M).val = skeletonStar M ⊥ := rfl

/-- Coercion of `⊤ : DualSkeleton M` to `M`. -/
@[simp] theorem val_top : (⊤ : DualSkeleton M).val = ⊤ := rfl

end Modular

end DualSkeleton

section Theorems6_4_to_6_6

section DualSkeletonIso

variable (M : Type*) [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M]

/-- **Theorem 6.5**: The dual skeleton `DualSkeleton M` is order-isomorphic to the order dual of
the skeleton of `Mᵒᵈ`. -/
def dualSkeletonOrderIsoOrderDualSkeletonDual : DualSkeleton M ≃o (Skeleton Mᵒᵈ)ᵒᵈ where
  toFun y := OrderDual.toDual ⟨OrderDual.toDual y.val, by
    rw [skeletonStar_toDual, skeletonPlus_toDual, y.star_plus_eq]⟩
  invFun z := ⟨OrderDual.ofDual (OrderDual.ofDual z).val, by
    have h := (OrderDual.ofDual z).plus_star_eq
    change skeletonPlus Mᵒᵈ (skeletonStar Mᵒᵈ (OrderDual.toDual
      (OrderDual.ofDual (OrderDual.ofDual z).val))) =
        OrderDual.toDual (OrderDual.ofDual (OrderDual.ofDual z).val) at h
    rw [skeletonStar_toDual, skeletonPlus_toDual] at h
    exact OrderDual.toDual.injective h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {_ _} := Iff.rfl

/-- Forward underlying value of `dualSkeletonOrderIsoOrderDualSkeletonDual`. -/
@[simp] theorem dualSkeletonOrderIsoOrderDualSkeletonDual_apply_val (y : DualSkeleton M) :
    (OrderDual.ofDual (dualSkeletonOrderIsoOrderDualSkeletonDual M y)).val =
      OrderDual.toDual y.val := by rfl

/-- Inverse underlying value of `dualSkeletonOrderIsoOrderDualSkeletonDual`. -/
@[simp] theorem dualSkeletonOrderIsoOrderDualSkeletonDual_symm_apply_val (z : (Skeleton Mᵒᵈ)ᵒᵈ) :
    ((dualSkeletonOrderIsoOrderDualSkeletonDual M).symm z).val =
      OrderDual.ofDual (OrderDual.ofDual z).val := by rfl

end DualSkeletonIso

section SkeletonCongrSection

variable {M N : Type*} [Lattice M] [BoundedOrder M] [FiniteDimensionalOrder M]
  [Lattice N] [BoundedOrder N] [FiniteDimensionalOrder N]

private lemma map_skeletonStar (e : M ≃o N) (a : M) :
    e (skeletonStar M a) = skeletonStar N (e a) := by
  apply le_antisymm
  · rw [← e.le_symm_apply, skeletonStar_le_iff]
    exact ⟨e.le_symm_apply.mpr (le_skeletonStar (e a)), fun b hab ↦
      e.le_symm_apply.mpr (covBy_le_skeletonStar ((orderIso_covBy_iff e).mpr hab))⟩
  · rw [skeletonStar_le_iff]
    refine ⟨e.monotone (le_skeletonStar a), fun b' hb' ↦ ?_⟩
    have hcov : a ⋖ e.symm b' := by
      rw [← e.symm_apply_apply a]; exact (orderIso_covBy_iff e.symm).mpr hb'
    exact e.symm_apply_le.mp (covBy_le_skeletonStar hcov)

private lemma map_skeletonPlus (e : M ≃o N) (a : M) :
    e (skeletonPlus M a) = skeletonPlus N (e a) := by
  apply le_antisymm
  · rw [le_skeletonPlus_iff]
    refine ⟨e.monotone (skeletonPlus_le a), fun b' hb' ↦ ?_⟩
    have hcov : e.symm b' ⋖ a := by
      rw [← e.symm_apply_apply a]; exact (orderIso_covBy_iff e.symm).mpr hb'
    exact e.le_symm_apply.mp (le_skeletonPlus_of_covBy hcov)
  · rw [← e.symm_apply_le, le_skeletonPlus_iff]
    exact ⟨e.symm_apply_le.mpr (skeletonPlus_le (e a)), fun b hb ↦
      e.symm_apply_le.mpr (le_skeletonPlus_of_covBy ((orderIso_covBy_iff e).mpr hb))⟩

/-- Functorial order isomorphism `Skeleton M ≃o Skeleton N` induced by `e : M ≃o N`. -/
def skeletonCongr (e : M ≃o N) : Skeleton M ≃o Skeleton N where
  toFun x := ⟨e x.val, by rw [← map_skeletonStar e, ← map_skeletonPlus e, x.plus_star_eq]⟩
  invFun y := ⟨e.symm y.val, by
    rw [← map_skeletonStar e.symm, ← map_skeletonPlus e.symm, y.plus_star_eq]⟩
  left_inv x := Skeleton.ext (e.symm_apply_apply x.val)
  right_inv y := Skeleton.ext (e.apply_symm_apply y.val)
  map_rel_iff' {_ _} := e.le_iff_le

/-- Underlying value of `skeletonCongr`. -/
@[simp] theorem skeletonCongr_apply_val (e : M ≃o N) (x : Skeleton M) :
    (skeletonCongr e x).val = e x.val := by rfl

/-- Underlying value of `(skeletonCongr e).symm`. -/
@[simp] theorem skeletonCongr_symm_apply_val (e : M ≃o N) (y : Skeleton N) :
    ((skeletonCongr e).symm y).val = e.symm y.val := by rfl

end SkeletonCongrSection

section ModularIsos

/-- **Theorem 6.4**: The skeleton `Skeleton M` and dual skeleton `DualSkeleton M` are order
isomorphic via the mutually inverse maps `*` and `+`. -/
noncomputable def skeletonOrderIsoDualSkeleton (M : Type*) [Lattice M] [BoundedOrder M]
    [IsModularLattice M] [FiniteDimensionalOrder M] : Skeleton M ≃o DualSkeleton M where
  toFun x := ⟨skeletonStar M x.val, congrArg (skeletonStar M) x.plus_star_eq⟩
  invFun y := ⟨skeletonPlus M y.val, congrArg (skeletonPlus M) y.star_plus_eq⟩
  left_inv x := Skeleton.ext x.plus_star_eq
  right_inv y := DualSkeleton.ext y.star_plus_eq
  map_rel_iff' {x y} := ⟨fun h ↦ by
    change skeletonStar M x.val ≤ skeletonStar M y.val at h
    exact (x.plus_star_eq.symm.le.trans (skeletonPlus_mono h)).trans y.plus_star_eq.le,
    fun h ↦ skeletonStar_mono h⟩

/-- Forward map of `skeletonOrderIsoDualSkeleton` is `skeletonStar`. -/
@[simp] theorem skeletonOrderIsoDualSkeleton_apply_val (M : Type*) [Lattice M] [BoundedOrder M]
    [IsModularLattice M] [FiniteDimensionalOrder M] (x : Skeleton M) :
    (skeletonOrderIsoDualSkeleton M x).val = skeletonStar M x.val := by rfl

/-- Inverse map of `skeletonOrderIsoDualSkeleton` is `skeletonPlus`. -/
@[simp] theorem skeletonOrderIsoDualSkeleton_symm_apply_val (M : Type*) [Lattice M]
    [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M] (y : DualSkeleton M) :
    ((skeletonOrderIsoDualSkeleton M).symm y).val = skeletonPlus M y.val := by rfl

/-- **Corollary 6.6**: The skeleton of a self-dual finite-length modular lattice is self-dual. -/
noncomputable def skeletonOrderIsoDual_of_selfDual {M : Type*} [Lattice M] [BoundedOrder M]
    [IsModularLattice M] [FiniteDimensionalOrder M] (e : M ≃o Mᵒᵈ) :
    Skeleton M ≃o (Skeleton M)ᵒᵈ :=
  (skeletonOrderIsoDualSkeleton M).trans
    ((dualSkeletonOrderIsoOrderDualSkeletonDual M).trans (skeletonCongr e).dual.symm)

/-- Underlying value of `skeletonOrderIsoDual_of_selfDual`. -/
@[simp] theorem skeletonOrderIsoDual_of_selfDual_apply_val {M : Type*} [Lattice M] [BoundedOrder M]
    [IsModularLattice M] [FiniteDimensionalOrder M] (e : M ≃o Mᵒᵈ) (x : Skeleton M) :
    (OrderDual.ofDual (skeletonOrderIsoDual_of_selfDual e x)).val =
      e.symm (OrderDual.toDual (skeletonStar M x.val)) := by rfl

end ModularIsos

end Theorems6_4_to_6_6

end DualSkeletonSection

end Papers.arxiv_2409_10738
