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

public import Papers.arxiv_2409_10738.SkeletonDecomposition

import Mathlib.Tactic.FinCases

/-!
# Section 7 (Part I) & Translator's Note 3: Monotone Gluings and Representation Theorems

Formalizes Lemma 7.1, Theorems 7.2–7.3, and Translator's Note 3 (`fig:monotone`, Lemmas T.2–T.4)
of Christian Herrmann, *S-Glued sums of lattices* (`arXiv:2409.10738`, translated by Dale R.
Worley), using standard Lean axioms (with Theorem 7.4 in `SkeletonAxiomatic.lean`):

1. **Counterexample `fig:monotone` to uncorrected Lemma 7.1 (`figMonotoneSystem`,
   `figMonotone_counterexample`)**: gluing `Fin 3 → Bool` and `Set.Ici (Order.boolAtom 1)` over
   `Fin 2` gives a non-monotone system of finite modular atomistic lattices whose sum is
   `≃o (Fin 3 → Bool)`, with `Skeleton sys.Total = {⊥}` while
   `⋃ s, S(L_s)` contains both `⊥` and `Order.boolAtom 1`.
2. **Lemmas T.2, T.3, T.4, and Corrected Lemma 7.1**: `S(M) ⊆ ⋃ s, S(M_s)` and dually for
   `S^δ(M)` (`skeleton_subset_iUnion_fibers`, `dualSkeleton_subset_iUnion_fibers`); exact
   characterization of maximal atomistic intervals under strong monotonicity
   (`isMaximalAtomisticInterval_iff_fiber_of_isStronglyMonotone`); strong monotonicity of
   `skeletonSystem M` (`lemma_t4_skeletonSystem`, citing `skeletonSystem_isStronglyMonotone`); and
   corrected Lemma 7.1 (`skeletonOrderIso_of_isStronglyMonotone`,
   `fiber_eq_Icc_star_of_isStronglyMonotone`, and the full `↔ IsStronglyMonotone`
   characterization).
3. **Theorem 7.2 (`exists_finite_distrib_skeleton_iso`)**: every nonempty finite lattice is
   isomorphic to the skeleton of a finite distributive lattice, constructed inside
   `Finset S × (Finset S)ᵒᵈ`.
4. **Theorem 7.3 (`exists_sublattice_prod_skeleton_iso`)**: every finite-length bounded modular
   lattice `S` is isomorphic to the skeleton of a bounded sublattice `M ≤ S × S`.

## Main declarations

- `Papers.«arxiv-2409.10738».figMonotoneSystem`,
  `Papers.«arxiv-2409.10738».figMonotone_counterexample`.
- `Papers.«arxiv-2409.10738».SGluedSystem.exists_bot_top_total`,
  `Papers.«arxiv-2409.10738».SGluedSystem.instBoundedOrderTotal`.
- `SGluedSystem.skeleton_subset_iUnion_fibers`,
  `SGluedSystem.dualSkeleton_subset_iUnion_fibers`,
  `SGluedSystem.isMaximalAtomisticInterval_iff_fiber_of_isStronglyMonotone`,
  `SGluedSystem.skeletonOrderIso_of_isStronglyMonotone`,
  `SGluedSystem.fiber_eq_Icc_star_of_isStronglyMonotone`,
  `SGluedSystem.skeletonOrderIso_iff_isStronglyMonotone`.
- `Papers.«arxiv-2409.10738».lemma_t4_skeletonSystem`.
- `Papers.«arxiv-2409.10738».exists_finite_distrib_skeleton_iso` (Theorem 7.2).
- `Papers.«arxiv-2409.10738».exists_sublattice_prod_skeleton_iso` (Theorem 7.3).

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 7 (pp. 18–19): Lemma 7.1 and Theorems 7.2–7.3.
- `Herr1973a-en.v3.tex`, Translator's Note 3 (pp. 23–24): `fig:monotone` and Lemmas T.2–T.4.

## Formalization notes

- Uncorrected Lemma 7.1 (p. 18) asserts `S(M) = ⋃_{x ∈ S} S(M_x)` and equivalence with weak
  monotonicity; `figMonotone_counterexample` refutes both without strong monotonicity, and
  `skeletonOrderIso_iff_isStronglyMonotone` formalizes the repaired characterization from
  Translator's Note 3.
-/

public section

namespace Papers.arxiv_2409_10738

universe u

open PaperLib (IsDistribLattice)
open scoped SGluedSystem

section Helpers

private lemma finiteDimensionalOrder_of_krullDim_le {α : Type*} [Preorder α] [Nonempty α]
    {k : ℕ} (hk : Order.krullDim α ≤ k) : FiniteDimensionalOrder α :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
      (lt_of_le_of_lt hk (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top k))).ne⟩

private lemma finiteDimensionalOrder_of_finite {α : Type*} [Preorder α] [Nonempty α] [Finite α] :
    FiniteDimensionalOrder α :=
  have _ := Fintype.ofFinite α
  finiteDimensionalOrder_of_krullDim_le (Order.krullDim_lt_coe_iff.mpr LTSeries.length_lt_card).le

private lemma finiteDimensionalOrder_of_orderIso {A B : Type*} {pA : Preorder A} {pB : Preorder B}
    (e : @OrderIso A B pA.toLE pB.toLE) [FiniteDimensionalOrder A] : FiniteDimensionalOrder B := by
  let _ := pA; let _ := pB
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top, ← Order.krullDim_eq_of_orderIso e]
  exact Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp ‹_›

private lemma isAtomistic_of_orderIso {A B : Type*} {pA : PartialOrder A}
    {bA : @OrderBot A pA.toLE} {pB : PartialOrder B} {bB : @OrderBot B pB.toLE}
    (e : @OrderIso A B pA.toLE pB.toLE) [IsAtomistic A] : IsAtomistic B := by
  let _ := pA; let _ := bA; let _ := pB; let _ := bB
  refine ⟨fun b ↦ ⟨e '' {a : A | IsAtom a ∧ a ≤ e.symm b}, ?_, ?_⟩⟩
  · have hlub := _root_.isLUB_atoms_le (e.symm b)
    refine ⟨by rintro _ ⟨a, ⟨_, ha⟩, rfl⟩; exact e.le_symm_apply.mp ha, fun u hu ↦ ?_⟩
    exact e.symm.le_iff_le.mp (hlub.2 fun a ha ↦ e.le_symm_apply.mpr (hu ⟨a, ha, rfl⟩))
  · rintro _ ⟨a, ⟨ha, _⟩, rfl⟩
    exact (e.isAtom_iff a).mpr ha

private lemma skeleton_eq_bot_of_isAtomistic {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [FiniteDimensionalOrder L] [IsAtomistic L] (x : Skeleton L) :
    x = ⊥ := by
  apply Skeleton.ext
  change x.val = (⊥ : L)
  have _ : Fact ((⊥ : L) ≤ ⊤) := ⟨bot_le⟩
  have hbot_top : IsAtomistic (Set.Icc (⊥ : L) ⊤) := isAtomistic_of_orderIso
    ({ toFun := fun a ↦ ⟨a, bot_le, le_top⟩, invFun := (·.1),
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } :
      L ≃o Set.Icc (⊥ : L) ⊤)
  have hplus_top : skeletonPlus L ⊤ ≤ ⊥ := isAtomistic_Icc_iff_plus_le.mp hbot_top
  refine le_antisymm ?_ bot_le
  calc x.val
      = skeletonPlus L (skeletonStar L x.val) := x.plus_star_eq.symm
    _ ≤ skeletonPlus L ⊤ :=
      skeletonPlus_mono ((skeletonStar_mono (le_top : x.val ≤ ⊤)).trans_eq skeletonStar_top)
    _ ≤ ⊥ := hplus_top

private def iccGluedSystem {S α : Type*} [Lattice S] [Lattice α] (lo hi : S → α)
    (hle : ∀ s, lo s ≤ hi s) (hlo : Monotone lo) (hhi : Monotone hi)
    (hcov : ∀ x y, x ⋖ y → lo y ≤ hi x) (hinf_hi : ∀ x y, hi x ⊓ hi y ≤ hi (x ⊓ y))
    (hsup_lo : ∀ x y, lo (x ⊔ y) ≤ lo x ⊔ lo y) : SGluedSystem S α where
  carrier s := Set.Icc (lo s) (hi s)
  instLattice _ := inferInstance
  instBoundedOrder s :=
    { top := ⟨hi s, hle s, le_rfl⟩, le_top := (·.2.2),
      bot := ⟨lo s, le_rfl, hle s⟩, bot_le := (·.2.1) }
  glued_filter_ideal _ _ hxy hne := let ⟨w, hwx, hwy⟩ := hne
    ⟨Order.isPFilter_of_forall_inf ⟨⟨w, hwx⟩, hwy⟩
        (fun _ b ha hab ↦ ⟨ha.1.trans hab, b.2.2.trans (hhi hxy)⟩)
        (fun a _ ha hb ↦ ⟨le_inf ha.1 hb.1, inf_le_left.trans (a.2.2.trans (hhi hxy))⟩),
      Order.isIdeal_of_forall_sup ⟨⟨w, hwy⟩, hwx⟩
        (fun a b hab hb ↦ ⟨(hlo hxy).trans a.2.1, (show a.1 ≤ b.1 from hab).trans hb.2⟩)
        (fun a b ha hb ↦ ⟨(hlo hxy).trans (a.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1)),
          sup_le ha.2 hb.2⟩)⟩
  glued_order_compat _ _ _ _ _ _ _ _ _ := Iff.rfl
  glued_covBy_nonempty x y hxy := ⟨lo y, ⟨hlo hxy.le, hcov x y hxy⟩, ⟨le_rfl, hle y⟩⟩
  glued_inter_subset x y _ ha :=
    ⟨⟨(hlo inf_le_left).trans ha.1.1, (le_inf ha.1.2 ha.2.2).trans (hinf_hi x y)⟩,
      ⟨(hsup_lo x y).trans (sup_le ha.1.1 ha.2.1), ha.1.2.trans (hhi le_sup_left)⟩⟩

private def iccGluedFiberIso {S α : Type*} [Lattice S] [Lattice α] (lo hi : S → α)
    (hle : ∀ s, lo s ≤ hi s) (hlo : Monotone lo) (hhi : Monotone hi)
    (hcov : ∀ x y, x ⋖ y → lo y ≤ hi x) (hinf_hi : ∀ x y, hi x ⊓ hi y ≤ hi (x ⊓ y))
    (hsup_lo : ∀ x y, lo (x ⊔ y) ≤ lo x ⊔ lo y) (s : S) :
    @OrderIso ((iccGluedSystem lo hi hle hlo hhi hcov hinf_hi hsup_lo).carrier s)
      (Set.Icc (lo s) (hi s))
      ((iccGluedSystem lo hi hle hlo hhi hcov hinf_hi hsup_lo).instFiberLattice s).toLE _ where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Helpers

namespace SGluedSystem

section TotalBounds

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

/-- Every `S`-glued sum over a finite-dimensional lattice `S` admits bottom and top elements. -/
theorem exists_bot_top_total [FiniteDimensionalOrder S] :
    ∃ botT topT : sys.Total, (∀ a : sys.Total, botT ≤ a) ∧ (∀ a : sys.Total, a ≤ topT) := by
  classical
  obtain ⟨s₀⟩ := LTSeries.nonempty_of_finiteDimensionalOrder S
  obtain ⟨botS, -, hmin⟩ :=
    (wellFoundedLT_of_finiteDimensionalOrder S).has_min Set.univ ⟨s₀, trivial⟩
  obtain ⟨topS, -, hmax⟩ :=
    (wellFoundedGT_of_finiteDimensionalOrder S).has_min Set.univ ⟨s₀, trivial⟩
  refine ⟨sys.botTotal botS, sys.topTotal topS, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨s, has⟩ := sys.exists_mem_carrier a
    exact (sys.botTotal_mono (inf_eq_left.mp (eq_of_le_of_not_lt inf_le_left
      (hmin (botS ⊓ s) trivial)))).trans
      (sys.sumLe_of_fiberLe (sys.botTotal_coe s ▸ sys.fiberBot_fiberLe has))
  · obtain ⟨s, has⟩ := sys.exists_mem_carrier a
    exact le_trans (sys.sumLe_of_fiberLe (sys.topTotal_coe s ▸ sys.fiberLe_fiberTop has))
      (sys.topTotal_mono (sup_eq_left.mp (eq_of_le_of_not_lt le_sup_left
        (hmax (topS ⊔ s) trivial)).symm))

/-- Scoped `BoundedOrder` instance on `sys.Total` when `S` is finite-dimensional. -/
noncomputable scoped instance instBoundedOrderTotal [FiniteDimensionalOrder S] :
    @BoundedOrder sys.Total sys.instPartialOrderTotal.toLE :=
  @BoundedOrder.mk sys.Total sys.instPartialOrderTotal.toLE
    (@OrderTop.mk sys.Total sys.instPartialOrderTotal.toLE
      ⟨(sys.exists_bot_top_total).choose_spec.choose⟩
      (sys.exists_bot_top_total).choose_spec.choose_spec.2)
    (@OrderBot.mk sys.Total sys.instPartialOrderTotal.toLE
      ⟨(sys.exists_bot_top_total).choose⟩
      (sys.exists_bot_top_total).choose_spec.choose_spec.1)

end TotalBounds

end SGluedSystem

/-! ### 1. Translator's Note 3 (`fig:monotone`) Counterexample to Uncorrected Lemma 7.1 -/

section FigMonotone

private def figMonotoneLo : Fin 2 → (Fin 3 → Bool)
  | 0 => ⊥
  | 1 => Order.boolAtom 1

private def figMonotoneHi : Fin 2 → (Fin 3 → Bool)
  | _ => ⊤

/-- The non-monotone `Fin 2`-glued system (`fig:monotone`, Translator's Note 3) gluing
`L₀ = Fin 3 → Bool` and `L₁ = Set.Ici (Order.boolAtom 1)` inside `Fin 3 → Bool`. -/
noncomputable def figMonotoneSystem : SGluedSystem (Fin 2) (Fin 3 → Bool) :=
  iccGluedSystem figMonotoneLo figMonotoneHi
    (fun s ↦ by fin_cases s <;> exact le_top)
    (fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;>
        first | exact le_rfl | exact bot_le | exact absurd hxy (by decide))
    (fun _ _ _ ↦ le_rfl)
    (fun x y _ ↦ by fin_cases x <;> fin_cases y <;> exact le_top)
    (fun _ _ ↦ le_rfl)
    (fun x y ↦ by
      fin_cases x <;> fin_cases y
      · exact le_rfl
      · exact le_sup_right
      · exact le_sup_left
      · exact le_sup_left)

private lemma figMonotoneSystem_carrier_def (s : Fin 2) :
    figMonotoneSystem.carrier s = Set.Icc (figMonotoneLo s) (figMonotoneHi s) := by rfl

/-- Fiber `0` of `figMonotoneSystem` has carrier `Set.univ`. -/
@[simp] theorem figMonotoneSystem_carrier_zero :
    figMonotoneSystem.carrier 0 = Set.univ := by
  rw [figMonotoneSystem_carrier_def]
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨bot_le, le_top⟩⟩

/-- Fiber `1` of `figMonotoneSystem` has carrier `Set.Ici (Order.boolAtom 1)`. -/
@[simp] theorem figMonotoneSystem_carrier_one :
    figMonotoneSystem.carrier 1 = Set.Ici (Order.boolAtom 1) := by
  rw [figMonotoneSystem_carrier_def]
  ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, le_top⟩⟩

private noncomputable def figMonotoneCarrierIso (s : Fin 2) :
    @OrderIso (figMonotoneSystem.carrier s) (Set.Icc (figMonotoneLo s) (figMonotoneHi s))
      (figMonotoneSystem.instFiberLattice s).toLE _ :=
  iccGluedFiberIso figMonotoneLo figMonotoneHi _ _ _ _ _ _ s

private def figMonotoneIccZeroIso :
    Set.Icc (figMonotoneLo 0) (figMonotoneHi 0) ≃o (Fin 3 → Bool) where
  toFun p := p.1
  invFun f := ⟨f, bot_le, le_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def figMonotoneIccOneIso :
    Set.Icc (figMonotoneLo 1) (figMonotoneHi 1) ≃o (Fin 2 → Bool) where
  toFun p := ![p.1 0, p.1 2]
  invFun g := ⟨![g 0, true, g 1], by
    refine ⟨fun i ↦ ?_, le_top⟩
    fin_cases i <;> simp [figMonotoneLo, Order.boolAtom_apply]⟩
  left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun i ↦ by
    have h1 : (true : Bool) ≤ f 1 := by
      simpa [figMonotoneLo, Order.boolAtom_apply] using hf.1 1
    fin_cases i <;> simp [le_antisymm h1 (Bool.le_true _)]
  right_inv g := funext fun i ↦ by fin_cases i <;> rfl
  map_rel_iff' {p q} := by
    have hp1 : p.1 1 = true :=
      le_antisymm (Bool.le_true _) (by simpa [figMonotoneLo, Order.boolAtom_apply] using p.2.1 1)
    have hq1 : q.1 1 = true :=
      le_antisymm (Bool.le_true _) (by simpa [figMonotoneLo, Order.boolAtom_apply] using q.2.1 1)
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · fin_cases i
      · exact h 0
      · change p.1 1 ≤ q.1 1; rw [hp1, hq1]
      · exact h 1
    · fin_cases i
      · exact h 0
      · exact h 2

private noncomputable def figMonotoneTotalIso :
    @OrderIso figMonotoneSystem.Total (Fin 3 → Bool)
      figMonotoneSystem.instPartialOrderTotal.toLE _ where
  toFun p := p.1
  invFun f := figMonotoneSystem.mkTotal 0 (by simp)
  left_inv _ := Subtype.ext (figMonotoneSystem.mkTotal_coe 0 _)
  right_inv f := figMonotoneSystem.mkTotal_coe 0 _
  map_rel_iff' {a b} := by
    have ha : a.1 ∈ figMonotoneSystem.carrier 0 := by simp
    have hb : b.1 ∈ figMonotoneSystem.carrier 0 := by simp
    refine ⟨fun h ↦ figMonotoneSystem.sumLe_of_fiberLe
        (figMonotoneSystem.fiberLe_of_subtype_le ha hb h),
      fun h ↦ figMonotoneSystem.subtype_le_of_fiberLe
        ((figMonotoneSystem.le_total_iff_fiberLe ha hb).mp h) ha hb⟩

/-- Scoped `FiniteDimensionalOrder` instance on each fiber of `figMonotoneSystem`. -/
noncomputable scoped instance instFiniteDimensionalFigMonotoneCarrier (s : Fin 2) :
    @FiniteDimensionalOrder (figMonotoneSystem.carrier s)
      (figMonotoneSystem.instFiberLattice s).toPreorder :=
  have _ : Finite (Set.Icc (figMonotoneLo s) (figMonotoneHi s)) := Subtype.finite
  have _ : Nonempty (Set.Icc (figMonotoneLo s) (figMonotoneHi s)) :=
    ⟨⟨figMonotoneLo s, le_rfl, by fin_cases s <;> exact le_top⟩⟩
  have _ : FiniteDimensionalOrder (Set.Icc (figMonotoneLo s) (figMonotoneHi s)) :=
    finiteDimensionalOrder_of_finite
  finiteDimensionalOrder_of_orderIso (figMonotoneCarrierIso s).symm

/-- Scoped `Lattice` instance on `figMonotoneSystem.Total`. -/
@[instance_reducible]
noncomputable scoped instance instLatticeFigMonotoneTotal :
    Lattice figMonotoneSystem.Total :=
  have _ : FiniteDimensionalOrder (Fin 2) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
        (lt_of_le_of_lt (Order.krullDim_lt_coe_iff.mpr LTSeries.length_lt_card).le
          (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (Fintype.card (Fin 2))))).ne⟩
  figMonotoneSystem.latticeTotal instFiniteDimensionalFigMonotoneCarrier

/-- Scoped `BoundedOrder` instance on `figMonotoneSystem.Total`. -/
noncomputable scoped instance instBoundedOrderFigMonotoneTotal :
    @BoundedOrder figMonotoneSystem.Total instLatticeFigMonotoneTotal.toLE :=
  have _ : FiniteDimensionalOrder (Fin 2) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
        (lt_of_le_of_lt (Order.krullDim_lt_coe_iff.mpr LTSeries.length_lt_card).le
          (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (Fintype.card (Fin 2))))).ne⟩
  @SGluedSystem.instBoundedOrderTotal (Fin 2) _ (Fin 3 → Bool) figMonotoneSystem _

/-- Scoped `FiniteDimensionalOrder` instance on `figMonotoneSystem.Total`. -/
noncomputable scoped instance instFiniteDimensionalFigMonotoneTotal :
    @FiniteDimensionalOrder figMonotoneSystem.Total instLatticeFigMonotoneTotal.toPreorder :=
  have _ : FiniteDimensionalOrder (Fin 2) := finiteDimensionalOrder_of_finite
  figMonotoneSystem.finiteDimensionalOrder_total_of_isModularLattice fun s ↦ by
    have _ : IsModularLattice (Set.Icc (figMonotoneLo s) (figMonotoneHi s)) := inferInstance
    exact @OrderIso.isModularLattice _ _ _ (figMonotoneSystem.instFiberLattice s)
      inferInstance (figMonotoneCarrierIso s).symm

/-- **Translator's Note 3 (`fig:monotone`) counterexample to uncorrected Lemma 7.1**:
`figMonotoneSystem` is a `Fin 2`-glued system of finite modular atomistic lattices with
`sys.Total ≃o (Fin 3 → Bool)`, yet it is neither weakly nor strongly monotone, `Fin 2` is not
order-isomorphic to `Skeleton sys.Total` (`Skeleton sys.Total` has cardinality `1`), and
`Order.boolAtom 1` belongs to `⋃ s, Skeleton (sys.carrier s)` while lying outside
`Skeleton sys.Total`. -/
theorem figMonotone_counterexample :
    FiniteDimensionalOrder (Fin 2) ∧
      (∀ s : Fin 2, Finite (figMonotoneSystem.carrier s) ∧
        @FiniteDimensionalOrder (figMonotoneSystem.carrier s)
          (figMonotoneSystem.instFiberLattice s).toPreorder ∧
        @IsModularLattice (figMonotoneSystem.carrier s)
          (figMonotoneSystem.instFiberLattice s) ∧
        @IsAtomistic (figMonotoneSystem.carrier s)
          (figMonotoneSystem.instFiberLattice s).toPartialOrder
          (figMonotoneSystem.instFiberBoundedOrder s).toOrderBot) ∧
      ¬ figMonotoneSystem.IsWeaklyMonotone ∧
      ¬ figMonotoneSystem.IsStronglyMonotone ∧
      Nonempty (@OrderIso figMonotoneSystem.Total (Fin 3 → Bool)
        figMonotoneSystem.instPartialOrderTotal.toLE _) ∧
      IsEmpty (Fin 2 ≃o Skeleton figMonotoneSystem.Total) ∧
      (∀ x : Skeleton figMonotoneSystem.Total, x.val.1 = ⊥) ∧
      (¬ ∃ x : Skeleton figMonotoneSystem.Total, x.val.1 = Order.boolAtom 1) ∧
      (∃ x : @Skeleton (figMonotoneSystem.carrier 0) (figMonotoneSystem.instFiberLattice 0)
        (figMonotoneSystem.instFiberBoundedOrder 0) _, x.val.1 = ⊥) ∧
      (∃ x : @Skeleton (figMonotoneSystem.carrier 1) (figMonotoneSystem.instFiberLattice 1)
        (figMonotoneSystem.instFiberBoundedOrder 1) _, x.val.1 = Order.boolAtom 1) := by
  have hfin_S : FiniteDimensionalOrder (Fin 2) := finiteDimensionalOrder_of_finite
  have hmod_fib : ∀ s : Fin 2, @IsModularLattice (figMonotoneSystem.carrier s)
      (figMonotoneSystem.instFiberLattice s) := fun s ↦ by
    have _ : IsModularLattice (Set.Icc (figMonotoneLo s) (figMonotoneHi s)) := inferInstance
    exact @OrderIso.isModularLattice _ _ _ (figMonotoneSystem.instFiberLattice s)
      inferInstance (figMonotoneCarrierIso s).symm
  have hat_fib : ∀ s : Fin 2, @IsAtomistic (figMonotoneSystem.carrier s)
      (figMonotoneSystem.instFiberLattice s).toPartialOrder
      (figMonotoneSystem.instFiberBoundedOrder s).toOrderBot := fun s ↦ by
    fin_cases s
    · have _ : FiniteDimensionalOrder (Fin 3 → Bool) := finiteDimensionalOrder_of_finite
      have _ : IsAtomistic (Fin 3 → Bool) :=
        (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder).mpr inferInstance
      exact @isAtomistic_of_orderIso (Fin 3 → Bool) _ _ _
        (figMonotoneSystem.instFiberLattice 0).toPartialOrder
        (figMonotoneSystem.instFiberBoundedOrder 0).toOrderBot
        ((figMonotoneCarrierIso 0).trans figMonotoneIccZeroIso).symm inferInstance
    · have _ : FiniteDimensionalOrder (Fin 2 → Bool) := finiteDimensionalOrder_of_finite
      have _ : IsAtomistic (Fin 2 → Bool) :=
        (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder).mpr inferInstance
      exact @isAtomistic_of_orderIso (Fin 2 → Bool) _ _ _
        (figMonotoneSystem.instFiberLattice 1).toPartialOrder
        (figMonotoneSystem.instFiberBoundedOrder 1).toOrderBot
        ((figMonotoneCarrierIso 1).trans figMonotoneIccOneIso).symm inferInstance
  have h01 : (0 : Fin 2) ⋖ 1 := ⟨by decide, fun z _ _ ↦ by fin_cases z <;> omega⟩
  have hsub : figMonotoneSystem.carrier 1 ⊆ figMonotoneSystem.carrier 0 := fun x _ ↦ by simp
  have hnot_weak : ¬ figMonotoneSystem.IsWeaklyMonotone := fun h ↦
    figMonotoneSystem.isWeaklyMonotone_iff.mp h h01 hsub
  have hnot_strong : ¬ figMonotoneSystem.IsStronglyMonotone :=
    fun h ↦ hnot_weak h.isWeaklyMonotone
  have _ : IsModularLattice figMonotoneSystem.Total :=
    @SGluedSystem.isModularLattice_total (Fin 2) _ (Fin 3 → Bool) figMonotoneSystem
      hfin_S _ hmod_fib
  have _ : FiniteDimensionalOrder (Fin 3 → Bool) := finiteDimensionalOrder_of_finite
  have _ : IsAtomistic (Fin 3 → Bool) :=
    (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder).mpr inferInstance
  have _ : IsAtomistic figMonotoneSystem.Total :=
    @isAtomistic_of_orderIso (Fin 3 → Bool) figMonotoneSystem.Total _ _
      figMonotoneSystem.instPartialOrderTotal instBoundedOrderFigMonotoneTotal.toOrderBot
      (@OrderIso.symm figMonotoneSystem.Total (Fin 3 → Bool)
        figMonotoneSystem.instPartialOrderTotal.toLE _ figMonotoneTotalIso) inferInstance
  have hskel_bot : ∀ x : Skeleton figMonotoneSystem.Total, x = ⊥ :=
    fun x ↦ skeleton_eq_bot_of_isAtomistic x
  have hbot_val : (⊥ : Skeleton figMonotoneSystem.Total).val.1 = ⊥ := by
    have heq : (⊥ : figMonotoneSystem.Total) =
        (@OrderIso.symm figMonotoneSystem.Total (Fin 3 → Bool)
          figMonotoneSystem.instPartialOrderTotal.toLE _ figMonotoneTotalIso) ⊥ :=
      (bot_unique ((@OrderIso.symm_apply_le _ _
        figMonotoneSystem.instPartialOrderTotal.toLE _
        figMonotoneTotalIso _ _).mpr bot_le)).symm
    change (⊥ : figMonotoneSystem.Total).1 = ⊥
    rw [heq]; exact figMonotoneSystem.mkTotal_coe 0 _
  have hno_iso : IsEmpty (Fin 2 ≃o Skeleton figMonotoneSystem.Total) :=
    ⟨fun e ↦ (by decide : (0 : Fin 2) ≠ 1) (e.injective
      ((hskel_bot (e 0)).trans (hskel_bot (e 1)).symm))⟩
  have hfib_props : ∀ s : Fin 2, Finite (figMonotoneSystem.carrier s) ∧
      @FiniteDimensionalOrder (figMonotoneSystem.carrier s)
        (figMonotoneSystem.instFiberLattice s).toPreorder ∧
      @IsModularLattice (figMonotoneSystem.carrier s)
        (figMonotoneSystem.instFiberLattice s) ∧
      @IsAtomistic (figMonotoneSystem.carrier s)
        (figMonotoneSystem.instFiberLattice s).toPartialOrder
        (figMonotoneSystem.instFiberBoundedOrder s).toOrderBot :=
    fun s ↦ ⟨Subtype.finite, instFiniteDimensionalFigMonotoneCarrier s, hmod_fib s, hat_fib s⟩
  have hex0 : ∃ x : @Skeleton (figMonotoneSystem.carrier 0) (figMonotoneSystem.instFiberLattice 0)
      (figMonotoneSystem.instFiberBoundedOrder 0) _, x.val.1 = ⊥ := by
    let _ := figMonotoneSystem.instFiberLattice 0
    let _ := figMonotoneSystem.instFiberBoundedOrder 0
    refine ⟨⊥, ?_⟩
    rw [Skeleton.val_bot]; rfl
  have hex1 : ∃ x : @Skeleton (figMonotoneSystem.carrier 1) (figMonotoneSystem.instFiberLattice 1)
      (figMonotoneSystem.instFiberBoundedOrder 1) _, x.val.1 = Order.boolAtom 1 := by
    let _ := figMonotoneSystem.instFiberLattice 1
    let _ := figMonotoneSystem.instFiberBoundedOrder 1
    refine ⟨⊥, ?_⟩
    rw [Skeleton.val_bot]; rfl
  refine ⟨hfin_S, hfib_props, hnot_weak, hnot_strong, ⟨figMonotoneTotalIso⟩, hno_iso,
    fun x ↦ by rw [hskel_bot x, hbot_val], ?_, hex0, hex1⟩
  rintro ⟨x, hx⟩
  rw [hskel_bot x, hbot_val] at hx
  exact absurd (congrFun hx 1) (by simp [Order.boolAtom_apply])

end FigMonotone

/-! ### 2. Lemmas T.2, T.3, T.4, and Corrected Lemma 7.1 -/

namespace SGluedSystem

section LemmaT2AndT3

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

private lemma mem_atoms_Icc_iff {L : Type*} [PartialOrder L] {u v a : L} :
    a ∈ {c ∈ Set.Icc u v | u < c ∧ ∀ b ∈ Set.Icc u v, u < b → ¬ b < c} ↔
      u ⋖ a ∧ a ≤ v := by
  refine ⟨fun ⟨⟨_, hav⟩, hua, hmin⟩ ↦ ⟨⟨hua, fun b hub hba ↦ ?_⟩, hav⟩,
    fun ⟨hua, hav⟩ ↦ ⟨⟨hua.le, hav⟩, hua.lt, fun b _ hub hba ↦ hua.2 hub hba⟩⟩
  exact hmin b ⟨hub.le, hba.le.trans hav⟩ hub hba

private lemma exists_mem_carrier_of_isAtomistic_Icc [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s))
    {u v : sys.Total} [Fact (u ≤ v)] (hat : IsAtomistic (Set.Icc u v)) :
    ∃ s : S, Set.Icc u v ⊆ {c : sys.Total | c.1 ∈ sys.carrier s} := by
  have huv : u ≤ v := Fact.out
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod
  have _ : FiniteDimensionalOrder sys.Total :=
    sys.finiteDimensionalOrder_total_of_isModularLattice hmod
  have _ : WellFoundedLT sys.Total := sys.wellFoundedLT_total hfin
  have _ : WellFoundedGT sys.Total := sys.wellFoundedGT_total hfin
  have hlub_cov : IsLUB (insert u {c : sys.Total | u ⋖ c ∧ c ≤ v}) v :=
    Order.isAtomistic_Icc_iff_isLUB_insert_covBy.mp hat
  have hset_eq : {c ∈ Set.Icc u v | u < c ∧ ∀ b ∈ Set.Icc u v, u < b → ¬ b < c} =
      {c : sys.Total | u ⋖ c ∧ c ≤ v} := Set.ext fun _ ↦ mem_atoms_Icc_iff
  have hlub :
      IsLUB (insert u {c ∈ Set.Icc u v | u < c ∧ ∀ b ∈ Set.Icc u v, u < b → ¬ b < c}) v :=
    hset_eq.symm ▸ hlub_cov
  obtain ⟨s, hs, _, _⟩ := sys.exists_mem_carrier_of_atoms_covBy (Set.Icc u v)
    ⟨⟨le_rfl, huv⟩, fun _ hc ↦ hc.1⟩ ⟨⟨huv, le_rfl⟩, fun _ hc ↦ hc.2⟩
    (fun a ha ↦ (mem_atoms_Icc_iff.mp ha).1) hlub
  exact ⟨s, hs⟩

private noncomputable def iccOrderIsoFiberIcc {s : S} {u v : sys.Total}
    (hu : u.1 ∈ sys.carrier s) (hv : v.1 ∈ sys.carrier s) :
    Set.Icc u v ≃o Set.Icc (⟨u.1, hu⟩ : sys.carrier s) ⟨v.1, hv⟩ where
  toFun c :=
    let hc : c.1.1 ∈ sys.carrier s :=
      (sys.mem_and_fiberLe_of_sumLe_of_sumLe c.2.1 c.2.2 hu hv).1
    ⟨⟨c.1.1, hc⟩,
      sys.subtype_le_of_fiberLe (sys.fiberLe_of_sumLe c.2.1 hu hc) hu hc,
      sys.subtype_le_of_fiberLe (sys.fiberLe_of_sumLe c.2.2 hc hv) hc hv⟩
  invFun c := ⟨sys.ofFiber s c.1,
    sys.sumLe_of_fiberLe (by rw [sys.ofFiber_coe]; exact sys.fiberLe_of_subtype_le hu c.1.2 c.2.1),
    sys.sumLe_of_fiberLe (by rw [sys.ofFiber_coe]; exact sys.fiberLe_of_subtype_le c.1.2 hv c.2.2)⟩
  left_inv c := Subtype.ext (Subtype.ext (sys.ofFiber_coe s _))
  right_inv c := Subtype.ext (Subtype.ext (sys.ofFiber_coe s c.1))
  map_rel_iff' {a b} :=
    let ha := (sys.mem_and_fiberLe_of_sumLe_of_sumLe a.2.1 a.2.2 hu hv).1
    let hb := (sys.mem_and_fiberLe_of_sumLe_of_sumLe b.2.1 b.2.2 hu hv).1
    ⟨fun h ↦ (sys.le_total_iff_fiberLe ha hb).mpr (sys.fiberLe_of_subtype_le ha hb h),
     fun h ↦ sys.subtype_le_of_fiberLe ((sys.le_total_iff_fiberLe ha hb).mp h) ha hb⟩

private noncomputable def iccOfFiberOrderIsoIcc {s : S} (c' d' : sys.carrier s) :
    Set.Icc (sys.ofFiber s c') (sys.ofFiber s d') ≃o Set.Icc c' d' where
  toFun a := ⟨⟨a.1.1, (sys.mem_and_fiberLe_of_sumLe_of_sumLe a.2.1 a.2.2
      (sys.ofFiber_mem s c') (sys.ofFiber_mem s d')).1⟩,
    by
      have h := sys.fiberLe_of_sumLe a.2.1 (sys.ofFiber_mem s c')
        (sys.mem_and_fiberLe_of_sumLe_of_sumLe a.2.1 a.2.2
          (sys.ofFiber_mem s c') (sys.ofFiber_mem s d')).1
      rw [sys.ofFiber_coe] at h
      exact sys.subtype_le_of_fiberLe h c'.2 _,
    by
      have h := sys.fiberLe_of_sumLe a.2.2
        (sys.mem_and_fiberLe_of_sumLe_of_sumLe a.2.1 a.2.2
          (sys.ofFiber_mem s c') (sys.ofFiber_mem s d')).1 (sys.ofFiber_mem s d')
      rw [sys.ofFiber_coe] at h
      exact sys.subtype_le_of_fiberLe h _ d'.2⟩
  invFun a := ⟨sys.ofFiber s a.1,
    sys.sumLe_of_fiberLe (by
      rw [sys.ofFiber_coe, sys.ofFiber_coe]; exact sys.fiberLe_of_subtype_le c'.2 a.1.2 a.2.1),
    sys.sumLe_of_fiberLe (by
      rw [sys.ofFiber_coe, sys.ofFiber_coe]; exact sys.fiberLe_of_subtype_le a.1.2 d'.2 a.2.2)⟩
  left_inv _ := Subtype.ext (Subtype.ext (sys.ofFiber_coe s _))
  right_inv _ := Subtype.ext (Subtype.ext (sys.ofFiber_coe s _))
  map_rel_iff' {a b} :=
    let ha := (sys.mem_and_fiberLe_of_sumLe_of_sumLe a.2.1 a.2.2
      (sys.ofFiber_mem s c') (sys.ofFiber_mem s d')).1
    let hb := (sys.mem_and_fiberLe_of_sumLe_of_sumLe b.2.1 b.2.2
      (sys.ofFiber_mem s c') (sys.ofFiber_mem s d')).1
    ⟨fun h ↦ (sys.le_total_iff_fiberLe ha hb).mpr (sys.fiberLe_of_subtype_le ha hb h),
     fun h ↦ sys.subtype_le_of_fiberLe ((sys.le_total_iff_fiberLe ha hb).mp h) ha hb⟩

/-- **Lemma T.2 (skeleton inclusion)**: if `sys` is an `S`-glued sum of finite-length modular
lattices over a finite-length lattice `S`, then every element of `Skeleton sys.Total` belongs to
`Skeleton (sys.carrier s)` for some `s : S` (and yields a maximal atomistic interval in
`sys.carrier s`). -/
theorem skeleton_subset_iUnion_fibers [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) (x : Skeleton sys.Total) :
    ∃ (s : S) (hx : x.val.1 ∈ sys.carrier s),
      ⟨x.val.1, hx⟩ ∈ Set.range (Skeleton.val : Skeleton (sys.carrier s) → sys.carrier s) ∧
      ∃ (hb : (skeletonStar sys.Total x.val).1 ∈ sys.carrier s),
        IsMaximalAtomisticInterval (sys.carrier s) ⟨x.val.1, hx⟩
          ⟨(skeletonStar sys.Total x.val).1, hb⟩ := by
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod
  have hmax := Skeleton.isMaximalAtomisticInterval x
  obtain ⟨huv, hat, hmax_ub⟩ := (isMaximalAtomisticInterval_def sys.Total _ _).mp hmax
  have _ : Fact (x.val ≤ skeletonStar sys.Total x.val) := ⟨huv⟩
  obtain ⟨s, hs⟩ := sys.exists_mem_carrier_of_isAtomistic_Icc hmod hat
  have hx_s : x.val.1 ∈ sys.carrier s := hs ⟨le_rfl, huv⟩
  have hstar_s : (skeletonStar sys.Total x.val).1 ∈ sys.carrier s := hs ⟨huv, le_rfl⟩
  let u' : sys.carrier s := ⟨x.val.1, hx_s⟩
  let v' : sys.carrier s := ⟨(skeletonStar sys.Total x.val).1, hstar_s⟩
  have huv' : u' ≤ v' :=
    sys.subtype_le_of_fiberLe (sys.fiberLe_of_sumLe huv hx_s hstar_s) hx_s hstar_s
  have _ : Fact (u' ≤ v') := ⟨huv'⟩
  have hat' : IsAtomistic (Set.Icc u' v') :=
    isAtomistic_of_orderIso (sys.iccOrderIsoFiberIcc hx_s hstar_s)
  have hmax' : IsMaximalAtomisticInterval (sys.carrier s) u' v' := by
    rw [isMaximalAtomisticInterval_def]
    refine ⟨huv', hat', fun c' d' hcd' hc' hd' hat_cd' ↦ ?_⟩
    let c : sys.Total := sys.ofFiber s c'
    let d : sys.Total := sys.ofFiber s d'
    have hcd : c ≤ d := sys.sumLe_of_fiberLe (by
      rw [sys.ofFiber_coe, sys.ofFiber_coe]; exact sys.fiberLe_of_subtype_le c'.2 d'.2 hcd')
    have hc : c ≤ x.val := sys.sumLe_of_fiberLe (by
      rw [sys.ofFiber_coe]; exact sys.fiberLe_of_subtype_le c'.2 hx_s hc')
    have hd : skeletonStar sys.Total x.val ≤ d := sys.sumLe_of_fiberLe (by
      rw [sys.ofFiber_coe]; exact sys.fiberLe_of_subtype_le hstar_s d'.2 hd')
    have _ : Fact (c ≤ d) := ⟨hcd⟩
    have _ : Fact (c' ≤ d') := ⟨hcd'⟩
    have hat_cd : IsAtomistic (Set.Icc c d) :=
      isAtomistic_of_orderIso (sys.iccOfFiberOrderIsoIcc c' d').symm
    obtain ⟨hc_eq, hd_eq⟩ := hmax_ub c d hcd hc hd hat_cd
    exact ⟨Subtype.ext ((sys.ofFiber_coe s c').symm.trans (congrArg Subtype.val hc_eq)),
      Subtype.ext ((sys.ofFiber_coe s d').symm.trans (congrArg Subtype.val hd_eq))⟩
  let _ := hmod s
  obtain ⟨y, hy1, _⟩ := Skeleton.exists_mem_of_isMaximalAtomisticInterval hmax'
  exact ⟨s, hx_s, ⟨y, hy1⟩, hstar_s, hmax'⟩

private noncomputable def orderDualTotalIso :
    (sys.Total)ᵒᵈ ≃o sys.dual.Total where
  toFun a := sys.toDualTotal (OrderDual.ofDual a)
  invFun b := OrderDual.toDual (sys.ofDualTotal b)
  left_inv a := by simp
  right_inv b := by simp
  map_rel_iff' {_ _} := sys.dual_sumLe_iff

private noncomputable def dualFiberOrderIso (s : Sᵒᵈ) :
    sys.dual.carrier s ≃o (sys.carrier (OrderDual.ofDual s))ᵒᵈ where
  toFun p := OrderDual.toDual ⟨p.1, (sys.dual_carrier s) ▸ p.2⟩
  invFun q := ⟨(OrderDual.ofDual q).1, (sys.dual_carrier s).symm ▸ (OrderDual.ofDual q).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have h1 := (sys.dual_fiberLe_iff s (a := p.1) (b := q.1)).symm
    exact ⟨fun h ↦ sys.dual.subtype_le_of_fiberLe (h1.mp
        (sys.fiberLe_of_subtype_le _ _ (OrderDual.toDual_le_toDual.mp h))) p.2 q.2,
      fun h ↦ (OrderDual.toDual_le_toDual (α := sys.carrier (OrderDual.ofDual s))).mpr
        (sys.subtype_le_of_fiberLe (h1.mpr (sys.dual.fiberLe_of_subtype_le p.2 q.2 h)) _ _)⟩

/-- **Lemma T.2 (dual skeleton inclusion)**: if `sys` is an `S`-glued sum of finite-length modular
lattices over a finite-length lattice `S`, then every element of `DualSkeleton sys.Total` belongs
to `DualSkeleton (sys.carrier s)` for some `s : S`. -/
theorem dualSkeleton_subset_iUnion_fibers [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) (y : DualSkeleton sys.Total) :
    ∃ (s : S) (hy : y.val.1 ∈ sys.carrier s),
      ⟨y.val.1, hy⟩ ∈ Set.range
        (DualSkeleton.val : DualSkeleton (sys.carrier s) → sys.carrier s) := by
  have _ : FiniteDimensionalOrder Sᵒᵈ := SGluedSystem.finiteDimensionalOrder_orderDual S
  have hfin_d := sys.dual_finiteDimensionalOrder hfin
  let _ := hfin_d
  have hmod_d : ∀ s : Sᵒᵈ, IsModularLattice (sys.dual.carrier s) := fun s ↦ by
    let _ := hmod (OrderDual.ofDual s)
    exact OrderIso.isModularLattice (sys.dualFiberOrderIso s).symm
  have _ : IsModularLattice sys.dual.Total := sys.dual.isModularLattice_total hmod_d
  have _ : FiniteDimensionalOrder sys.dual.Total :=
    sys.dual.finiteDimensionalOrder_total_of_isModularLattice hmod_d
  have _ : FiniteDimensionalOrder (sys.Total)ᵒᵈ :=
    SGluedSystem.finiteDimensionalOrder_orderDual sys.Total
  let z₀ : Skeleton (sys.Total)ᵒᵈ :=
    OrderDual.ofDual (dualSkeletonOrderIsoOrderDualSkeletonDual sys.Total y)
  let z : Skeleton sys.dual.Total := skeletonCongr (sys.orderDualTotalIso) z₀
  obtain ⟨s', hz', ⟨x', hx'⟩, _, _⟩ := sys.dual.skeleton_subset_iUnion_fibers hmod_d z
  let s : S := OrderDual.ofDual s'
  have hz_val : z.val.1 = y.val.1 := by
    change (skeletonCongr sys.orderDualTotalIso z₀).val.1 = y.val.1
    rw [skeletonCongr_apply_val]
    have hto : (sys.orderDualTotalIso z₀.val).1 =
        (sys.toDualTotal (OrderDual.ofDual z₀.val)).1 := rfl
    rw [hto, sys.toDualTotal_coe]
    dsimp only [z₀]
    rw [dualSkeletonOrderIsoOrderDualSkeletonDual_apply_val]
    rfl
  have hy_s : y.val.1 ∈ sys.carrier s := by
    have hz1 : z.val.1 ∈ sys.dual.carrier s' := hz'
    rw [sys.dual_carrier] at hz1
    exact hz_val ▸ hz1
  let x₁ : Skeleton (sys.carrier s)ᵒᵈ := skeletonCongr (sys.dualFiberOrderIso s') x'
  let y' : DualSkeleton (sys.carrier s) :=
    (dualSkeletonOrderIsoOrderDualSkeletonDual (sys.carrier s)).symm (OrderDual.toDual x₁)
  refine ⟨s, hy_s, y', Subtype.ext ?_⟩
  rw [dualSkeletonOrderIsoOrderDualSkeletonDual_symm_apply_val, OrderDual.ofDual_toDual]
  have hx₁ : (OrderDual.ofDual x₁.val).1 = x'.val.1 := by
    change (OrderDual.ofDual (skeletonCongr (sys.dualFiberOrderIso s') x').val).1 = x'.val.1
    rw [skeletonCongr_apply_val]; rfl
  exact hx₁.trans (by rw [hx']; exact hz_val)

/-- Under strong monotonicity and finite length of `S`, strict comparability `x < y` prevents
either fiber `sys.carrier x` or `sys.carrier y` from containing the other. -/
theorem not_carrier_subset_of_lt_of_isStronglyMonotone [FiniteDimensionalOrder S]
    (hmono : sys.IsStronglyMonotone) {x y : S} (hxy : x < y) :
    ¬ sys.carrier x ⊆ sys.carrier y ∧ ¬ sys.carrier y ⊆ sys.carrier x := by
  rw [sys.isStronglyMonotone_iff] at hmono
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨z, hxz, hzy⟩ := exists_covBy_le_of_lt hxy
    exact (hmono hxz).2 fun a ha ↦ sys.inter_subset_of_le_of_le hxz.le hzy ⟨ha, hsub ha⟩
  · obtain ⟨z, hxz, hzy⟩ := exists_le_covBy_of_lt hxy
    exact (hmono hzy).1 fun a ha ↦ sys.inter_subset_of_le_of_le hxz hzy.le ⟨hsub ha, ha⟩

/-- Under strong monotonicity and finite length of `S`, `sys.carrier x ⊆ sys.carrier y` implies
`x = y`. -/
theorem eq_of_carrier_subset_of_isStronglyMonotone [FiniteDimensionalOrder S]
    (hmono : sys.IsStronglyMonotone) {x y : S} (hsub : sys.carrier x ⊆ sys.carrier y) :
    x = y := by
  have hsub_inf_sup : sys.carrier x ⊆ sys.carrier (x ⊓ y) ∩ sys.carrier (x ⊔ y) := by
    rw [← sys.inter_eq_inf_sup]
    exact fun a ha ↦ ⟨ha, hsub ha⟩
  have hsup : x = x ⊔ y := eq_of_le_of_not_lt le_sup_left fun hlt ↦
    (sys.not_carrier_subset_of_lt_of_isStronglyMonotone hmono hlt).1
      fun a ha ↦ (hsub_inf_sup ha).2
  have hinf : x ⊓ y = x := eq_of_le_of_not_lt inf_le_left fun hlt ↦
    (sys.not_carrier_subset_of_lt_of_isStronglyMonotone hmono hlt).2
      fun a ha ↦ (hsub_inf_sup ha).1
  exact le_antisymm (inf_eq_left.mp hinf) (sup_eq_left.mp hsup.symm)

private lemma fiber_eq_Icc_botTotal_topTotal (s : S) :
    {a : sys.Total | a.1 ∈ sys.carrier s} = Set.Icc (sys.botTotal s) (sys.topTotal s) :=
  Set.ext fun a ↦ sys.mem_carrier_iff_mem_Icc s a

private noncomputable def fiberOrderIsoIccTotal (s : S) :
    sys.carrier s ≃o Set.Icc (sys.botTotal s) (sys.topTotal s) where
  toFun a := ⟨sys.ofFiber s a, (sys.mem_carrier_iff_mem_Icc s _).mp (by simp)⟩
  invFun c := ⟨c.1.1, (sys.mem_carrier_iff_mem_Icc s c.1).mpr c.2⟩
  left_inv _ := Subtype.ext (sys.ofFiber_coe s _)
  right_inv _ := Subtype.ext (Subtype.ext (sys.ofFiber_coe s _))
  map_rel_iff' {a b} := by
    change sys.ofFiber s a ≤ sys.ofFiber s b ↔ a ≤ b
    rw [← sys.ofFiberOrderEmbedding_apply s a, ← sys.ofFiberOrderEmbedding_apply s b]
    exact (sys.ofFiberOrderEmbedding s).le_iff_le

/-- **Lemma T.3**: if `sys` is a strongly monotone `S`-glued sum of finite-length atomistic modular
lattices over a finite-length lattice `S`, then the maximal atomistic intervals of `sys.Total` are
precisely `[sys.botTotal s, sys.topTotal s]` (`s : S`). -/
theorem isMaximalAtomisticInterval_iff_fiber_of_isStronglyMonotone [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hmono : sys.IsStronglyMonotone) (hat : ∀ s : S, IsAtomistic (sys.carrier s))
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) {a b : sys.Total} :
    IsMaximalAtomisticInterval sys.Total a b ↔
      ∃ s : S, a = sys.botTotal s ∧ b = sys.topTotal s := by
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod
  have _ : FiniteDimensionalOrder sys.Total :=
    sys.finiteDimensionalOrder_total_of_isModularLattice hmod
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨hab, hat_ab, hmax_ub⟩ := (isMaximalAtomisticInterval_def sys.Total a b).mp hmax
    have _ : Fact (a ≤ b) := ⟨hab⟩
    obtain ⟨s, hs⟩ := sys.exists_mem_carrier_of_isAtomistic_Icc hmod hat_ab
    have ha_s : a.1 ∈ sys.carrier s := hs ⟨le_rfl, hab⟩
    have hb_s : b.1 ∈ sys.carrier s := hs ⟨hab, le_rfl⟩
    have h01 : sys.botTotal s ≤ sys.topTotal s := sys.sumLe_of_fiberLe (by
      rw [sys.botTotal_coe, sys.topTotal_coe]; exact sys.fiberBot_fiberLe (sys.fiberTop_mem s))
    have _ : Fact (sys.botTotal s ≤ sys.topTotal s) := ⟨h01⟩
    have _ := hat s
    have hat_s : IsAtomistic (Set.Icc (sys.botTotal s) (sys.topTotal s)) :=
      isAtomistic_of_orderIso (sys.fiberOrderIsoIccTotal s)
    obtain ⟨h0_eq, h1_eq⟩ := hmax_ub (sys.botTotal s) (sys.topTotal s) h01
      ((sys.mem_carrier_iff_mem_Icc s a).mp ha_s).1
      ((sys.mem_carrier_iff_mem_Icc s b).mp hb_s).2 hat_s
    exact ⟨s, h0_eq.symm, h1_eq.symm⟩
  · rintro ⟨s, rfl, rfl⟩
    have h01 : sys.botTotal s ≤ sys.topTotal s := sys.sumLe_of_fiberLe (by
      rw [sys.botTotal_coe, sys.topTotal_coe]; exact sys.fiberBot_fiberLe (sys.fiberTop_mem s))
    have _ : Fact (sys.botTotal s ≤ sys.topTotal s) := ⟨h01⟩
    have _ := hat s
    rw [isMaximalAtomisticInterval_def]
    refine ⟨h01, isAtomistic_of_orderIso (sys.fiberOrderIsoIccTotal s),
      fun c d hcd hc hd hat_cd ↦ ?_⟩
    have _ : Fact (c ≤ d) := ⟨hcd⟩
    obtain ⟨t, ht⟩ := sys.exists_mem_carrier_of_isAtomistic_Icc hmod hat_cd
    have hsub : sys.carrier s ⊆ sys.carrier t := fun x hx ↦ by
      have hx_mem : sys.mkTotal s hx ∈ Set.Icc (sys.botTotal s) (sys.topTotal s) :=
        (sys.mem_carrier_iff_mem_Icc s (sys.mkTotal s hx)).mp (by simpa using hx)
      have hx_t := ht ⟨hc.trans hx_mem.1, hx_mem.2.trans hd⟩
      simpa using hx_t
    obtain rfl : s = t := sys.eq_of_carrier_subset_of_isStronglyMonotone hmono hsub
    have hc_mem := (sys.mem_carrier_iff_mem_Icc s c).mp (ht ⟨le_rfl, hcd⟩)
    have hd_mem := (sys.mem_carrier_iff_mem_Icc s d).mp (ht ⟨hcd, le_rfl⟩)
    exact ⟨le_antisymm hc hc_mem.1, le_antisymm hd_mem.2 hd⟩

end LemmaT2AndT3

section Lemma7_1

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

/-- Under strong monotonicity, atomisticity, and modularity of fibers, `0_s^* = 1_s` and
`0_s^{*+} = 0_s` in `sys.Total`. -/
theorem star_botTotal_eq_topTotal [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmono : sys.IsStronglyMonotone) (hat : ∀ s : S, IsAtomistic (sys.carrier s))
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) (s : S) :
    skeletonStar sys.Total (sys.botTotal s) = sys.topTotal s ∧
      skeletonPlus sys.Total (skeletonStar sys.Total (sys.botTotal s)) = sys.botTotal s := by
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod
  have hmax : IsMaximalAtomisticInterval sys.Total (sys.botTotal s) (sys.topTotal s) :=
    (sys.isMaximalAtomisticInterval_iff_fiber_of_isStronglyMonotone hmono hat hmod).mpr
      ⟨s, rfl, rfl⟩
  obtain ⟨_, hstar, hplus⟩ := isMaximalAtomisticInterval_iff.mp hmax
  exact ⟨hstar.symm, by rw [← hstar, hplus]⟩

/-- **Corrected Lemma 7.1 (order isomorphism `S ≃o Skeleton sys.Total`)**: under strong
monotonicity, `s ↦ 0_s` is an order isomorphism from `S` onto `Skeleton sys.Total`. -/
noncomputable def skeletonOrderIso_of_isStronglyMonotone [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmono : sys.IsStronglyMonotone) (hat : ∀ s : S, IsAtomistic (sys.carrier s))
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) :
    S ≃o Skeleton sys.Total where
  toFun s :=
    let _ := sys.isModularLattice_total hmod
    ⟨sys.botTotal s, (sys.star_botTotal_eq_topTotal hmono hat hmod s).2⟩
  invFun x :=
    let _ := sys.isModularLattice_total hmod
    Classical.choose
      ((sys.isMaximalAtomisticInterval_iff_fiber_of_isStronglyMonotone hmono hat hmod).mp
        (Skeleton.isMaximalAtomisticInterval x))
  left_inv s := by
    let _ := sys.isModularLattice_total hmod
    have hspec := Classical.choose_spec
      ((sys.isMaximalAtomisticInterval_iff_fiber_of_isStronglyMonotone hmono hat hmod).mp
        (Skeleton.isMaximalAtomisticInterval
          ⟨sys.botTotal s, (sys.star_botTotal_eq_topTotal hmono hat hmod s).2⟩))
    exact sys.botSupHom_injective hmono (by simpa using hspec.1.symm)
  right_inv x := by
    let _ := sys.isModularLattice_total hmod
    have hspec := Classical.choose_spec
      ((sys.isMaximalAtomisticInterval_iff_fiber_of_isStronglyMonotone hmono hat hmod).mp
        (Skeleton.isMaximalAtomisticInterval x))
    exact Skeleton.ext hspec.1.symm
  map_rel_iff' {s t} := ⟨fun h ↦ by
    have hle : sys.botTotal s ≤ sys.botTotal t := Skeleton.le_def.mp h
    have hsup : sys.botTotal (s ⊔ t) = sys.botTotal t := by
      rw [← sys.botTotal_sup_botTotal, sup_eq_right.mpr hle]
    refine sup_eq_right.mp (sys.botSupHom_injective hmono ?_)
    rw [SGluedSystem.botSupHom_apply, SGluedSystem.botSupHom_apply]
    exact hsup,
    fun h ↦ sys.botTotal_mono h⟩

/-- Underlying value of `skeletonOrderIso_of_isStronglyMonotone` at `s` is `sys.botTotal s`. -/
@[simp] theorem skeletonOrderIso_of_isStronglyMonotone_apply_val [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmono : sys.IsStronglyMonotone) (hat : ∀ s : S, IsAtomistic (sys.carrier s))
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) (s : S) :
    (sys.skeletonOrderIso_of_isStronglyMonotone hmono hat hmod s).val = sys.botTotal s := by
  rfl

/-- **Corrected Lemma 7.1 (interval fiber equality)**: under strong monotonicity,
`L_s = [0_s, 0_s^*]` inside `sys.Total` for every `s : S`. -/
theorem fiber_eq_Icc_star_of_isStronglyMonotone [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmono : sys.IsStronglyMonotone) (hat : ∀ s : S, IsAtomistic (sys.carrier s))
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) (s : S) :
    {a : sys.Total | a.1 ∈ sys.carrier s} =
      Set.Icc (sys.botTotal s) (skeletonStar sys.Total (sys.botTotal s)) := by
  rw [(sys.star_botTotal_eq_topTotal hmono hat hmod s).1]
  exact sys.fiber_eq_Icc_botTotal_topTotal s

/-- Under strong monotonicity, `Skeleton sys.Total` coincides with the union of fiber
skeletons `⋃ s, S(L_s)`. -/
theorem skeleton_eq_iUnion_fibers_of_isStronglyMonotone [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmono : sys.IsStronglyMonotone) (hat : ∀ s : S, IsAtomistic (sys.carrier s))
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) :
    Set.range (Skeleton.val : Skeleton sys.Total → sys.Total) =
      ⋃ s : S, {a : sys.Total | ∃ y : Skeleton (sys.carrier s), a.1 = y.val.1} := by
  ext a
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨s, _, ⟨y, hy⟩, _⟩ := sys.skeleton_subset_iUnion_fibers hmod x
    exact Set.mem_iUnion.mpr ⟨s, y, by rw [← hx, hy]⟩
  · obtain ⟨s, y, hy⟩ := Set.mem_iUnion.mp ha
    let _ := hmod s; let _ := hat s
    have hybot : y = ⊥ := skeleton_eq_bot_of_isAtomistic y
    rw [hybot] at hy
    have ha_eq : a = sys.botTotal s :=
      Subtype.ext (hy.trans (sys.fiberBot_def s).symm |>.trans (sys.botTotal_coe s).symm)
    exact ⟨sys.skeletonOrderIso_of_isStronglyMonotone hmono hat hmod s, ha_eq.symm⟩

/-- **Corrected Lemma 7.1 (`↔` characterization)**: for an `S`-glued system of finite-length
modular lattices over a finite-length lattice `S`, `s ↦ 0_s` is an order isomorphism onto
`Skeleton sys.Total` and `L_s = [0_s, 0_s^*]` for all `s : S` if and only if `sys` is strongly
monotone and every fiber `L_s` is atomistic. -/
theorem skeletonOrderIso_iff_isStronglyMonotone [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    [BoundedOrder sys.Total] [FiniteDimensionalOrder sys.Total]
    (hmod : ∀ s : S, IsModularLattice (sys.carrier s)) :
    (∃ hfix : ∀ s : S,
        skeletonPlus sys.Total (skeletonStar sys.Total (sys.botTotal s)) = sys.botTotal s,
      Function.Bijective (fun s : S ↦ (⟨sys.botTotal s, hfix s⟩ : Skeleton sys.Total)) ∧
      (∀ s t : S, s ≤ t ↔ sys.botTotal s ≤ sys.botTotal t) ∧
      (∀ s : S, {a : sys.Total | a.1 ∈ sys.carrier s} =
        Set.Icc (sys.botTotal s) (skeletonStar sys.Total (sys.botTotal s)))) ↔
      (sys.IsStronglyMonotone ∧ ∀ s : S, IsAtomistic (sys.carrier s)) := by
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod
  refine ⟨fun ⟨hfix, hbij, hord, hIcc⟩ ↦ ⟨?_, ?_⟩, fun ⟨hmono, hat⟩ ↦ ?_⟩
  · let e : S ≃o Skeleton sys.Total :=
      { toEquiv := Equiv.ofBijective (fun s ↦ ⟨sys.botTotal s, hfix s⟩) hbij
        map_rel_iff' := fun {s t} ↦ (hord s t).symm }
    rw [sys.isStronglyMonotone_iff]
    intro x y hxy
    have hecov : e x ⋖ e y :=
      ⟨e.lt_iff_lt.mpr hxy.lt, fun z hxz hzy ↦
        hxy.2 (e.lt_symm_apply.mpr hxz) (e.symm_apply_lt.mpr hzy)⟩
    obtain ⟨hlt, _⟩ := Skeleton.lt_and_le_star_of_covBy hecov
    change sys.botTotal x < sys.botTotal y at hlt
    refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · have hty_mem : skeletonStar sys.Total (sys.botTotal y) ∈
          {a : sys.Total | a.1 ∈ sys.carrier y} := by
        rw [hIcc y]
        exact ⟨le_skeletonStar _, le_rfl⟩
      have hty_x : skeletonStar sys.Total (sys.botTotal y) ∈
          Set.Icc (sys.botTotal x) (skeletonStar sys.Total (sys.botTotal x)) := by
        rw [← hIcc x]
        exact hsub hty_mem
      have hplus := skeletonPlus_mono hty_x.2
      rw [hfix y, hfix x] at hplus
      exact hlt.not_ge hplus
    · have h0x_mem : sys.botTotal x ∈ {a : sys.Total | a.1 ∈ sys.carrier x} := by
        change (sys.botTotal x).1 ∈ sys.carrier x
        rw [sys.botTotal_coe]
        exact sys.fiberBot_mem x
      have h0x_y : sys.botTotal x ∈
          Set.Icc (sys.botTotal y) (skeletonStar sys.Total (sys.botTotal y)) := by
        rw [← hIcc y]
        exact hsub h0x_mem
      exact hlt.not_ge h0x_y.1
  · intro s
    have h01 : sys.botTotal s ≤ skeletonStar sys.Total (sys.botTotal s) := le_skeletonStar _
    have _ : Fact (sys.botTotal s ≤ skeletonStar sys.Total (sys.botTotal s)) := ⟨h01⟩
    have hat_Icc : IsAtomistic (Set.Icc (sys.botTotal s)
        (skeletonStar sys.Total (sys.botTotal s))) :=
      isAtomistic_Icc_star (sys.botTotal s)
    let iso : Set.Icc (sys.botTotal s) (skeletonStar sys.Total (sys.botTotal s)) ≃o
        sys.carrier s :=
      { toFun := fun a ↦ ⟨a.1.1, by
          change a.1 ∈ {b : sys.Total | b.1 ∈ sys.carrier s}; rw [hIcc s]; exact a.2⟩
        invFun := fun b ↦ ⟨sys.ofFiber s b, by
          have hb : sys.ofFiber s b ∈ {a : sys.Total | a.1 ∈ sys.carrier s} := by
            change (sys.ofFiber s b).1 ∈ sys.carrier s; rw [sys.ofFiber_coe]; exact b.2
          rwa [hIcc s] at hb⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (sys.ofFiber_coe s _))
        right_inv := fun _ ↦ Subtype.ext (sys.ofFiber_coe s _)
        map_rel_iff' := fun {a b} ↦ by
          have ha : a.1.1 ∈ sys.carrier s := by
            change a.1 ∈ {c : sys.Total | c.1 ∈ sys.carrier s}; rw [hIcc s]; exact a.2
          have hb : b.1.1 ∈ sys.carrier s := by
            change b.1 ∈ {c : sys.Total | c.1 ∈ sys.carrier s}; rw [hIcc s]; exact b.2
          exact ⟨fun h ↦ (sys.le_total_iff_fiberLe ha hb).mpr (sys.fiberLe_of_subtype_le ha hb h),
            fun h ↦ sys.subtype_le_of_fiberLe ((sys.le_total_iff_fiberLe ha hb).mp h) ha hb⟩ }
    exact isAtomistic_of_orderIso iso
  · refine ⟨fun s ↦ (sys.star_botTotal_eq_topTotal hmono hat hmod s).2,
      (sys.skeletonOrderIso_of_isStronglyMonotone hmono hat hmod).bijective,
      fun s t ↦ (sys.skeletonOrderIso_of_isStronglyMonotone hmono hat hmod).le_iff_le.symm,
      fun s ↦ sys.fiber_eq_Icc_star_of_isStronglyMonotone hmono hat hmod s⟩

end Lemma7_1

end SGluedSystem

/-- **Lemma T.4** (citing `skeletonSystem_isStronglyMonotone`): for every finite-length bounded
modular lattice `M`, `skeletonSystem M` is a strongly monotone `Skeleton M`-glued system of its
maximal atomistic intervals `[x, x^*]` whose glued sum is order-isomorphic to `M`. -/
theorem lemma_t4_skeletonSystem (M : Type*) [Lattice M] [BoundedOrder M]
    [IsModularLattice M] [FiniteDimensionalOrder M] :
    (skeletonSystem M).IsStronglyMonotone ∧
      (∀ x : Skeleton M, IsMaximalAtomisticInterval M x.val (skeletonStar M x.val)) ∧
      Nonempty (@OrderIso (skeletonSystem M).Total M
        (skeletonSystem M).instPartialOrderTotal.toLE _) :=
  ⟨skeletonSystem_isStronglyMonotone M, fun x ↦ Skeleton.isMaximalAtomisticInterval x,
    ⟨skeletonSumOrderIso M⟩⟩

/-! ### 3. Theorem 7.2: Every Finite Lattice Is the Skeleton of a Finite Distributive Lattice -/

section Theorem72

private def distribSkeletonLo (S : Type u) [Preorder S] [DecidableRel (· ≤ · : S → S → Prop)]
    [Fintype S] (x : S) : Finset S × (Finset S)ᵒᵈ :=
  (∅, OrderDual.toDual (Finset.univ.filter (x ≤ ·)))

private def distribSkeletonHi (S : Type u) [Preorder S] [DecidableRel (· ≤ · : S → S → Prop)]
    [Fintype S] (x : S) : Finset S × (Finset S)ᵒᵈ :=
  (Finset.univ.filter (· ≤ x), OrderDual.toDual ∅)

private def distribSkeletonSystem (S : Type u) [Lattice S] [DecidableEq S]
    [DecidableRel (· ≤ · : S → S → Prop)] [Fintype S] :
    SGluedSystem S (Finset S × (Finset S)ᵒᵈ) :=
  iccGluedSystem (distribSkeletonLo S) (distribSkeletonHi S)
    (fun _ ↦ Prod.le_def.mpr
      ⟨Finset.empty_subset _, OrderDual.toDual_le_toDual.mpr (Finset.empty_subset _)⟩)
    (fun _ _ h ↦ Prod.le_def.mpr ⟨Finset.Subset.rfl, OrderDual.toDual_le_toDual.mpr fun _ hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hz).2⟩⟩)
    (fun _ _ h ↦ Prod.le_def.mpr ⟨fun _ hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans h⟩,
      OrderDual.toDual_le_toDual.mpr Finset.Subset.rfl⟩)
    (fun _ _ _ ↦ Prod.le_def.mpr
      ⟨Finset.empty_subset _, OrderDual.toDual_le_toDual.mpr (Finset.empty_subset _)⟩)
    (fun x y ↦ Prod.le_def.mpr ⟨fun z hz ↦ by
      change z ∈ Finset.univ.filter (· ≤ x) ∩ Finset.univ.filter (· ≤ y) at hz
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_inf hz.1 hz.2⟩, le_rfl⟩)
    (fun x y ↦ Prod.le_def.mpr
      ⟨Finset.empty_subset _, OrderDual.toDual_le_toDual.mpr fun z hz ↦ by
        change z ∈ Finset.univ.filter (x ≤ ·) ∩ Finset.univ.filter (y ≤ ·) at hz
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact sup_le hz.1 hz.2⟩)

private lemma distribSkeletonSystem_carrier_def (S : Type u) [Lattice S] [DecidableEq S]
    [DecidableRel (· ≤ · : S → S → Prop)] [Fintype S] (s : S) :
    (distribSkeletonSystem S).carrier s =
      Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s) := by rfl

/-- **Theorem 7.2** (`Herr1973a-en.v3.tex`, p. 18): every finite nonempty lattice `S` is
order-isomorphic to the skeleton of a finite distributive lattice. -/
theorem exists_finite_distrib_skeleton_iso (S : Type u) [Lattice S] [Finite S] [Nonempty S] :
    ∃ (M : Type u) (_ : Lattice M) (_ : BoundedOrder M) (_ : IsDistribLattice M)
      (_ : Finite M) (_ : FiniteDimensionalOrder M), Nonempty (S ≃o Skeleton M) := by
  classical
  let _ := Fintype.ofFinite S
  let sys := distribSkeletonSystem S
  let eFib (s : S) : @OrderIso (sys.carrier s)
      (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s))
      (sys.instFiberLattice s).toLE _ :=
    iccGluedFiberIso (distribSkeletonLo S) (distribSkeletonHi S) _ _ _ _ _ _ s
  have hmem_iff : ∀ (s : S) (p : Finset S × (Finset S)ᵒᵈ),
      p ∈ sys.carrier s ↔ (∀ z ∈ p.1, z ≤ s) ∧ (∀ z ∈ OrderDual.ofDual p.2, s ≤ z) := by
    intro s p
    rw [distribSkeletonSystem_carrier_def]
    simp only [Set.mem_Icc, Prod.le_def, distribSkeletonLo, distribSkeletonHi,
      Finset.empty_subset, true_and, OrderDual.le_toDual, OrderDual.toDual_le, and_true]
    refine ⟨fun ⟨h2, h1⟩ ↦ ⟨fun z hz ↦ (Finset.mem_filter.mp (h1 hz)).2,
        fun z hz ↦ (Finset.mem_filter.mp (h2 hz)).2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 z hz⟩,
        fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 z hz⟩⟩⟩
  have hmono : sys.IsStronglyMonotone := by
    rw [SGluedSystem.isStronglyMonotone_iff]
    intro x y hxy
    refine ⟨fun hsub ↦ hxy.lt.not_ge ?_, fun hsub ↦ hxy.lt.not_ge ?_⟩
    · have hyy : ({y}, OrderDual.toDual ({y} : Finset S)) ∈ sys.carrier y :=
        (hmem_iff y _).mpr ⟨fun z hz ↦ (Finset.mem_singleton.mp hz).le,
          fun z hz ↦ (Finset.mem_singleton.mp hz).ge⟩
      exact ((hmem_iff x _).mp (hsub hyy)).1 y (Finset.mem_singleton_self y)
    · have hxx : ({x}, OrderDual.toDual ({x} : Finset S)) ∈ sys.carrier x :=
        (hmem_iff x _).mpr ⟨fun z hz ↦ (Finset.mem_singleton.mp hz).le,
          fun z hz ↦ (Finset.mem_singleton.mp hz).ge⟩
      exact ((hmem_iff y _).mp (hsub hxx)).2 x (Finset.mem_singleton_self x)
  have hfin_S : FiniteDimensionalOrder S := finiteDimensionalOrder_of_finite
  have hfin_fib : ∀ s : S,
      @FiniteDimensionalOrder (sys.carrier s) (sys.instFiberLattice s).toPreorder := fun s ↦ by
    have _ : Nonempty (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) :=
      ⟨⟨distribSkeletonLo S s, le_rfl, Prod.le_def.mpr
        ⟨Finset.empty_subset _, OrderDual.toDual_le_toDual.mpr (Finset.empty_subset _)⟩⟩⟩
    have _ : Finite (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) := Subtype.finite
    have _ : FiniteDimensionalOrder (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) :=
      finiteDimensionalOrder_of_finite
    exact finiteDimensionalOrder_of_orderIso (eFib s).symm
  have hnd_fib : ∀ s : S,
      @Order.IsNDistributive (sys.carrier s) (sys.instFiberLattice s) 1 := fun s ↦ by
    have hnd_amb : Order.IsNDistributive (Finset S × (Finset S)ᵒᵈ) 1 :=
      (Order.isNDistributive_one_iff _).mpr inferInstance
    have hnd_icc : Order.IsNDistributive (Set.Icc (distribSkeletonLo S s)
        (distribSkeletonHi S s)) 1 :=
      hnd_amb.icc (distribSkeletonLo S s) (distribSkeletonHi S s)
    exact (@OrderIso.isNDistributive_iff _ _ _ (sys.instFiberLattice s) (eFib s) 1).mpr hnd_icc
  have hmod_fib : ∀ s : S, @IsModularLattice (sys.carrier s) (sys.instFiberLattice s) :=
    fun s ↦ @Order.IsNDistributive.isModularLattice _ (sys.instFiberLattice s) 1 (hnd_fib s)
  have hat_fib : ∀ s : S, @IsAtomistic (sys.carrier s)
      (sys.instFiberLattice s).toPartialOrder (sys.instFiberBoundedOrder s).toOrderBot :=
    fun s ↦ by
      have _ : Fact (distribSkeletonLo S s ≤ distribSkeletonHi S s) := ⟨Prod.le_def.mpr
        ⟨Finset.empty_subset _, OrderDual.toDual_le_toDual.mpr (Finset.empty_subset _)⟩⟩
      have _ : Nonempty (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) :=
        ⟨⊥⟩
      have _ : Finite (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) := Subtype.finite
      have _ : FiniteDimensionalOrder (Set.Icc (distribSkeletonLo S s)
          (distribSkeletonHi S s)) := finiteDimensionalOrder_of_finite
      have _ : IsModularLattice (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) :=
        inferInstance
      have _ : ComplementedLattice (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) := by
        refine ⟨fun p ↦ ?_⟩
        let a_max := Finset.univ.filter (· ≤ s)
        let b_max := Finset.univ.filter (s ≤ ·)
        have hp_mem : p.1 ∈ sys.carrier s := by
          rw [distribSkeletonSystem_carrier_def]; exact p.2
        have hq_mem : (a_max \ p.1.1, OrderDual.toDual (b_max \ OrderDual.ofDual p.1.2)) ∈
            Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s) := by
          have hq_car : (a_max \ p.1.1, OrderDual.toDual (b_max \ OrderDual.ofDual p.1.2)) ∈
              sys.carrier s :=
            (hmem_iff s _).mpr
              ⟨fun z hz ↦ (Finset.mem_filter.mp (Finset.sdiff_subset hz)).2,
               fun z hz ↦ (Finset.mem_filter.mp (Finset.sdiff_subset hz)).2⟩
          rw [distribSkeletonSystem_carrier_def] at hq_car
          exact hq_car
        refine ⟨⟨_, hq_mem⟩, ?_, ?_⟩
        · rw [disjoint_iff]
          apply Subtype.ext
          apply Prod.ext
          · change p.1.1 ∩ (a_max \ p.1.1) = ∅
            ext z; simp
          · apply OrderDual.ofDual.injective
            change OrderDual.ofDual p.1.2 ∪ (b_max \ OrderDual.ofDual p.1.2) = b_max
            ext z
            simp only [Finset.mem_union, Finset.mem_sdiff]
            refine ⟨fun hz ↦ hz.elim (fun hpz ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((hmem_iff s p.1).mp hp_mem).2 z hpz⟩) (·.1),
              fun hz ↦ by
                by_cases hpz : z ∈ OrderDual.ofDual p.1.2
                exacts [Or.inl hpz, Or.inr ⟨hz, hpz⟩]⟩
        · rw [codisjoint_iff]
          apply Subtype.ext
          apply Prod.ext
          · change p.1.1 ∪ (a_max \ p.1.1) = a_max
            ext z
            simp only [Finset.mem_union, Finset.mem_sdiff]
            refine ⟨fun hz ↦ hz.elim (fun hpz ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ((hmem_iff s p.1).mp hp_mem).1 z hpz⟩) (·.1),
              fun hz ↦ by
                by_cases hpz : z ∈ p.1.1
                exacts [Or.inl hpz, Or.inr ⟨hz, hpz⟩]⟩
          · apply OrderDual.ofDual.injective
            change OrderDual.ofDual p.1.2 ∩ (b_max \ OrderDual.ofDual p.1.2) = ∅
            ext z; simp
      have _ : IsAtomistic (Set.Icc (distribSkeletonLo S s) (distribSkeletonHi S s)) :=
        (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder).mpr inferInstance
      exact @isAtomistic_of_orderIso _ _ _ _ (sys.instFiberLattice s).toPartialOrder
        (sys.instFiberBoundedOrder s).toOrderBot (eFib s).symm inferInstance
  let _ := hfin_fib
  let _ : Lattice sys.Total := sys.instLatticeTotal
  have hnd_tot : Order.IsNDistributive sys.Total 1 := sys.isNDistributive_total hnd_fib
  have hdistrib : IsDistribLattice sys.Total := (Order.isNDistributive_one_iff sys.Total).mp hnd_tot
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod_fib
  let hfin_tot_ord : @FiniteDimensionalOrder sys.Total sys.instLatticeTotal.toPreorder :=
    sys.finiteDimensionalOrder_total_of_isModularLattice hmod_fib
  have hfin_tot : Finite sys.Total := Subtype.finite
  let bTot : @BoundedOrder sys.Total sys.instPartialOrderTotal.toLE :=
    SGluedSystem.instBoundedOrderTotal sys
  exact ⟨sys.Total, sys.instLatticeTotal, bTot, hdistrib, hfin_tot, hfin_tot_ord,
    ⟨@SGluedSystem.skeletonOrderIso_of_isStronglyMonotone S _ _ sys _ hfin_fib bTot hfin_tot_ord
      hmono hat_fib hmod_fib⟩⟩

end Theorem72

/-! ### 4. Theorem 7.3: Embedding a Modular Lattice as a Skeleton in $S \times S$ -/

section Theorem73

private noncomputable def prodSkeletonLo (S : Type u) [Lattice S] [BoundedOrder S]
    [FiniteDimensionalOrder S] (x : S) : S × S :=
  (skeletonPlus S x, x)

private noncomputable def prodSkeletonHi (S : Type u) [Lattice S] [BoundedOrder S]
    [FiniteDimensionalOrder S] (x : S) : S × S :=
  (x, skeletonStar S x)

private noncomputable def prodSkeletonSystem (S : Type u) [Lattice S] [BoundedOrder S]
    [IsModularLattice S] [FiniteDimensionalOrder S] : SGluedSystem S (S × S) :=
  iccGluedSystem (prodSkeletonLo S) (prodSkeletonHi S)
    (fun x ↦ Prod.le_def.mpr ⟨skeletonPlus_le x, le_skeletonStar x⟩)
    (fun _ _ h ↦ Prod.le_def.mpr ⟨skeletonPlus_mono h, h⟩)
    (fun _ _ h ↦ Prod.le_def.mpr ⟨h, skeletonStar_mono h⟩)
    (fun _ _ hxy ↦ Prod.le_def.mpr ⟨le_skeletonPlus_of_covBy hxy, covBy_le_skeletonStar hxy⟩)
    (fun x y ↦ Prod.le_def.mpr ⟨le_rfl, (skeletonStar_inf x y).ge⟩)
    (fun x y ↦ Prod.le_def.mpr ⟨(skeletonPlus_sup x y).le, le_rfl⟩)

private lemma prodSkeletonSystem_carrier_def (S : Type u) [Lattice S] [BoundedOrder S]
    [IsModularLattice S] [FiniteDimensionalOrder S] (s : S) :
    (prodSkeletonSystem S).carrier s = Set.Icc (prodSkeletonLo S s) (prodSkeletonHi S s) := by
  rfl

private lemma finiteDimensionalOrder_prod_of_modular {A B : Type*}
    [Lattice A] [BoundedOrder A] [IsModularLattice A] [FiniteDimensionalOrder A]
    [Lattice B] [BoundedOrder B] [IsModularLattice B] [FiniteDimensionalOrder B] :
    FiniteDimensionalOrder (A × B) := by
  have _ : WellFoundedLT A := Order.wellFoundedLT_of_finiteDimensionalOrder
  have _ : WellFoundedGT A := Order.wellFoundedGT_of_finiteDimensionalOrder
  have _ : WellFoundedLT B := Order.wellFoundedLT_of_finiteDimensionalOrder
  have _ : WellFoundedGT B := Order.wellFoundedGT_of_finiteDimensionalOrder
  have _ : IsModularLattice (A × B) :=
    ⟨fun {x} y {z} hxz ↦ ⟨sup_inf_le_assoc_of_le y.1 hxz.1, sup_inf_le_assoc_of_le y.2 hxz.2⟩⟩
  obtain ⟨sA, hsA0, hsA1⟩ :=
    PaperLib.IsUpperModularLattice.exists_covBy_series (bot_le : (⊥ : A) ≤ ⊤)
  obtain ⟨sB, hsB0, hsB1⟩ :=
    PaperLib.IsUpperModularLattice.exists_covBy_series (bot_le : (⊥ : B) ≤ ⊤)
  let s1 : RelSeries {(x, y) : (A × B) × (A × B) | x ⋖ y} :=
    sA.map ⟨fun a ↦ (a, (⊥ : B)), fun {a₁ a₂} h ↦
      ⟨Prod.lt_iff.mpr (Or.inl ⟨h.lt, le_rfl⟩), fun ⟨c₁, c₂⟩ h1 h2 ↦ by
        rcases Prod.lt_iff.mp h2 with ⟨ha2, hc2⟩ | ⟨_, hc2⟩
        · have hc2eq : c₂ = ⊥ := le_antisymm hc2 bot_le
          subst hc2eq
          rcases Prod.lt_iff.mp h1 with ⟨ha1, _⟩ | ⟨_, hb1⟩
          · exact h.2 ha1 ha2
          · exact (lt_irrefl (⊥ : B) hb1).elim
        · exact not_lt_bot hc2⟩⟩
  let s2 : RelSeries {(x, y) : (A × B) × (A × B) | x ⋖ y} :=
    sB.map ⟨fun b ↦ ((⊤ : A), b), fun {b₁ b₂} h ↦
      ⟨Prod.lt_iff.mpr (Or.inr ⟨le_rfl, h.lt⟩), fun ⟨c₁, c₂⟩ h1 h2 ↦ by
        rcases Prod.lt_iff.mp h1 with ⟨ha1, _⟩ | ⟨hc1, hb1⟩
        · exact not_top_lt ha1
        · have hc1eq : c₁ = ⊤ := top_unique hc1
          subst hc1eq
          rcases Prod.lt_iff.mp h2 with ⟨ha2, _⟩ | ⟨_, hb2⟩
          · exact (lt_irrefl (⊤ : A) ha2).elim
          · exact h.2 hb1 hb2⟩⟩
  have hjoin : s1.last = s2.head := Prod.ext hsA1 hsB0.symm
  have hhead : (s1.smash s2 hjoin).head = ⊥ := by
    rw [RelSeries.head_smash]; exact Prod.ext hsA0 rfl
  have hlast : (s1.smash s2 hjoin).last = ⊤ := by
    rw [RelSeries.last_smash]; exact Prod.ext rfl hsB1
  exact IsUpperModularLattice.finiteDimensionalOrder_of_covBySeries (s1.smash s2 hjoin) hhead hlast

private def iccProdOrderIso {S : Type*} [PartialOrder S] (a b c d : S) :
    Set.Icc (a, b) (c, d) ≃o Set.Icc a c × Set.Icc b d where
  toFun p := (⟨p.1.1, p.2.1.1, p.2.2.1⟩, ⟨p.1.2, p.2.1.2, p.2.2.2⟩)
  invFun q := ⟨(q.1.1, q.2.1), ⟨q.1.2.1, q.2.2.1⟩, ⟨q.1.2.2, q.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma finiteDimensionalOrder_Icc_of_le {L : Type*} [PartialOrder L]
    [FiniteDimensionalOrder L] {a b : L} (hab : a ≤ b) : FiniteDimensionalOrder (Set.Icc a b) :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr ⟨⟨a, le_rfl, hab⟩⟩, fun htop ↦ by
      have hle := Order.krullDim_le_of_strictMono (Subtype.val : Set.Icc a b → L) fun _ _ h ↦ h
      rw [htop] at hle; exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)⟩

/-- **Theorem 7.3** (`Herr1973a-en.v3.tex`, pp. 18–19): every finite-length bounded modular
lattice `S` is order-isomorphic to the skeleton of a bounded sublattice `M` of `S × S`. -/
theorem exists_sublattice_prod_skeleton_iso (S : Type u) [Lattice S] [BoundedOrder S]
    [IsModularLattice S] [FiniteDimensionalOrder S] :
    ∃ (M : Sublattice (S × S)) (_ : BoundedOrder M) (_ : IsModularLattice M)
      (_ : FiniteDimensionalOrder M), Nonempty (S ≃o Skeleton M) := by
  let sys := prodSkeletonSystem S
  let eFib (s : S) : @OrderIso (sys.carrier s)
      (Set.Icc (prodSkeletonLo S s) (prodSkeletonHi S s)) (sys.instFiberLattice s).toLE _ :=
    iccGluedFiberIso (prodSkeletonLo S) (prodSkeletonHi S) _ _ _ _ _ _ s
  have hmono : sys.IsStronglyMonotone := by
    rw [SGluedSystem.isStronglyMonotone_iff]
    intro x y hxy
    refine ⟨fun hsub ↦ hxy.lt.not_ge ?_, fun hsub ↦ hxy.lt.not_ge ?_⟩
    · have hmem : (y, skeletonStar S y) ∈ sys.carrier y := by
        rw [prodSkeletonSystem_carrier_def]
        exact ⟨Prod.le_def.mpr ⟨skeletonPlus_le y, le_skeletonStar y⟩, le_rfl⟩
      have hmem' := hsub hmem
      rw [prodSkeletonSystem_carrier_def] at hmem'
      exact hmem'.2.1
    · have hmem : (skeletonPlus S x, x) ∈ sys.carrier x := by
        rw [prodSkeletonSystem_carrier_def]
        exact ⟨le_rfl, Prod.le_def.mpr ⟨skeletonPlus_le x, le_skeletonStar x⟩⟩
      have hmem' := hsub hmem
      rw [prodSkeletonSystem_carrier_def] at hmem'
      exact hmem'.1.2
  have hfib_iso (s : S) : @OrderIso (sys.carrier s)
      (Set.Icc (skeletonPlus S s) s × Set.Icc s (skeletonStar S s))
      (sys.instFiberLattice s).toLE _ :=
    (eFib s).trans (iccProdOrderIso (skeletonPlus S s) s s (skeletonStar S s))
  have hfin_fib : ∀ s : S,
      @FiniteDimensionalOrder (sys.carrier s) (sys.instFiberLattice s).toPreorder := fun s ↦ by
    have _ : Fact (skeletonPlus S s ≤ s) := ⟨skeletonPlus_le s⟩
    have _ : Fact (s ≤ skeletonStar S s) := ⟨le_skeletonStar s⟩
    have _ := finiteDimensionalOrder_Icc_of_le (skeletonPlus_le s)
    have _ := finiteDimensionalOrder_Icc_of_le (le_skeletonStar s)
    have _ : FiniteDimensionalOrder
        (Set.Icc (skeletonPlus S s) s × Set.Icc s (skeletonStar S s)) :=
      finiteDimensionalOrder_prod_of_modular
    exact finiteDimensionalOrder_of_orderIso (hfib_iso s).symm
  have hmod_fib : ∀ s : S, @IsModularLattice (sys.carrier s) (sys.instFiberLattice s) :=
    fun s ↦ by
      have _ : IsModularLattice (Set.Icc (skeletonPlus S s) s × Set.Icc s (skeletonStar S s)) :=
        ⟨fun {x} y {z} hxz ↦ ⟨sup_inf_le_assoc_of_le y.1 hxz.1, sup_inf_le_assoc_of_le y.2 hxz.2⟩⟩
      exact @OrderIso.isModularLattice _ _ _ (sys.instFiberLattice s) inferInstance
        (hfib_iso s).symm
  have hat_fib : ∀ s : S, @IsAtomistic (sys.carrier s)
      (sys.instFiberLattice s).toPartialOrder (sys.instFiberBoundedOrder s).toOrderBot :=
    fun s ↦ by
      have _ : Fact (skeletonPlus S s ≤ s) := ⟨skeletonPlus_le s⟩
      have _ : Fact (s ≤ skeletonStar S s) := ⟨le_skeletonStar s⟩
      have _ := finiteDimensionalOrder_Icc_of_le (skeletonPlus_le s)
      have _ := finiteDimensionalOrder_Icc_of_le (le_skeletonStar s)
      have _ : IsAtomistic (Set.Icc (skeletonPlus S s) s) := isAtomistic_Icc_plus s
      have _ : IsAtomistic (Set.Icc s (skeletonStar S s)) := isAtomistic_Icc_star s
      have hcomp1 : ComplementedLattice (Set.Icc (skeletonPlus S s) s) :=
        (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder).mp inferInstance
      have hcomp2 : ComplementedLattice (Set.Icc s (skeletonStar S s)) :=
        (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder).mp inferInstance
      have _ : FiniteDimensionalOrder
          (Set.Icc (skeletonPlus S s) s × Set.Icc s (skeletonStar S s)) :=
        finiteDimensionalOrder_prod_of_modular
      have _ : IsModularLattice
          (Set.Icc (skeletonPlus S s) s × Set.Icc s (skeletonStar S s)) :=
        ⟨fun {x} y {z} hxz ↦ ⟨sup_inf_le_assoc_of_le y.1 hxz.1, sup_inf_le_assoc_of_le y.2 hxz.2⟩⟩
      have hcomp : ComplementedLattice
          (Set.Icc (skeletonPlus S s) s × Set.Icc s (skeletonStar S s)) := by
        refine ⟨fun ⟨a, b⟩ ↦ ?_⟩
        obtain ⟨a', ha'⟩ := hcomp1.exists_isCompl a
        obtain ⟨b', hb'⟩ := hcomp2.exists_isCompl b
        exact ⟨(a', b'), ⟨by rw [disjoint_iff]; exact Prod.ext ha'.inf_eq_bot hb'.inf_eq_bot,
          by rw [codisjoint_iff]; exact Prod.ext ha'.sup_eq_top hb'.sup_eq_top⟩⟩
      have _ : IsAtomistic (Set.Icc (skeletonPlus S s) s × Set.Icc s (skeletonStar S s)) :=
        (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder).mpr hcomp
      exact @isAtomistic_of_orderIso _ _ _ _ (sys.instFiberLattice s).toPartialOrder
        (sys.instFiberBoundedOrder s).toOrderBot (hfib_iso s).symm inferInstance
  have hsub_ops : ∀ (x : S) (a b : sys.carrier x),
      @Subtype.val _ (· ∈ sys.carrier x) (@Max.max _
        (sys.instFiberLattice x).toSemilatticeSup.toMax a b) = a.1 ⊔ b.1 ∧
      @Subtype.val _ (· ∈ sys.carrier x) (@Min.min _
        (sys.instFiberLattice x).toSemilatticeInf.toMin a b) = a.1 ⊓ b.1 :=
    fun _ _ _ ↦ ⟨rfl, rfl⟩
  have hcompat : (∀ x y : S, sys.fiberBot x ⊔ sys.fiberBot y = sys.fiberBot (x ⊔ y)) ∧
      (∀ x y : S, sys.fiberTop x ⊓ sys.fiberTop y = sys.fiberTop (x ⊓ y)) := by
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [sys.fiberBot_def, sys.fiberBot_def, sys.fiberBot_def]
      exact Prod.ext (skeletonPlus_sup x y).symm rfl
    · rw [sys.fiberTop_def, sys.fiberTop_def, sys.fiberTop_def]
      exact Prod.ext rfl (skeletonStar_inf x y).symm
  let _ := hfin_fib
  let M : Sublattice (S × S) := sys.sublattice_total_of_sublattice hsub_ops (Or.inr hcompat)
  let eM : @OrderIso sys.Total M sys.instPartialOrderTotal.toLE _ :=
    sys.sublatticeOrderIsoTotal hsub_ops (Or.inr hcompat)
  have hbotM : ((⊥ : S), (⊥ : S)) ∈ M := by
    rw [SGluedSystem.mem_sublattice_total_of_sublattice, sys.mem_unionCarrier]
    refine ⟨⊥, ?_⟩
    rw [prodSkeletonSystem_carrier_def]
    change (⊥, ⊥) ∈ Set.Icc (skeletonPlus S ⊥, ⊥) (⊥, skeletonStar S ⊥)
    simp [skeletonPlus_bot, le_skeletonStar]
  have htopM : ((⊤ : S), (⊤ : S)) ∈ M := by
    rw [SGluedSystem.mem_sublattice_total_of_sublattice, sys.mem_unionCarrier]
    refine ⟨⊤, ?_⟩
    rw [prodSkeletonSystem_carrier_def]
    change (⊤, ⊤) ∈ Set.Icc (skeletonPlus S ⊤, ⊤) (⊤, skeletonStar S ⊤)
    simp [skeletonStar_top]
  let bM : BoundedOrder M :=
    { bot := ⟨(⊥, ⊥), hbotM⟩, bot_le := fun x ↦ show ((⊥ : S), (⊥ : S)) ≤ (x : S × S) from bot_le,
      top := ⟨(⊤, ⊤), htopM⟩, le_top := fun x ↦ show (x : S × S) ≤ ((⊤ : S), (⊤ : S)) from le_top }
  have _ : IsModularLattice (S × S) :=
    ⟨fun {x} y {z} hxz ↦ ⟨sup_inf_le_assoc_of_le y.1 hxz.1, sup_inf_le_assoc_of_le y.2 hxz.2⟩⟩
  have hmodM : IsModularLattice M :=
    ⟨fun {x} y {z} hxz ↦ Subtype.coe_le_coe.mp (sup_inf_le_assoc_of_le (y : S × S) hxz)⟩
  let lTot : Lattice sys.Total := sys.latticeTotal hfin_fib
  let _ : Lattice sys.Total := lTot
  have _ : IsModularLattice sys.Total := sys.isModularLattice_total hmod_fib
  let hfin_tot : @FiniteDimensionalOrder sys.Total sys.instPartialOrderTotal.toPreorder :=
    sys.finiteDimensionalOrder_total_of_isModularLattice hmod_fib
  have hfinM : FiniteDimensionalOrder M := @finiteDimensionalOrder_of_orderIso sys.Total M
    sys.instPartialOrderTotal.toPreorder (Subtype.preorder _) eM hfin_tot
  let bTot : @BoundedOrder sys.Total sys.instPartialOrderTotal.toLE :=
    @BoundedOrder.mk sys.Total sys.instPartialOrderTotal.toLE
      (@OrderTop.mk sys.Total sys.instPartialOrderTotal.toLE
        ⟨(sys.exists_bot_top_total).choose_spec.choose⟩
        (sys.exists_bot_top_total).choose_spec.choose_spec.2)
      (@OrderBot.mk sys.Total sys.instPartialOrderTotal.toLE
        ⟨(sys.exists_bot_top_total).choose⟩
        (sys.exists_bot_top_total).choose_spec.choose_spec.1)
  have hiso_tot : S ≃o @Skeleton sys.Total lTot bTot hfin_tot :=
    @SGluedSystem.skeletonOrderIso_of_isStronglyMonotone S _ _ sys _ hfin_fib bTot hfin_tot
      hmono hat_fib hmod_fib
  exact ⟨M, bM, hmodM, hfinM, ⟨hiso_tot.trans (@skeletonCongr sys.Total M
    lTot bTot hfin_tot _ bM hfinM eM)⟩⟩

end Theorem73

section NonVacuityWitnesses

private lemma fin_castSucc_covBy_succ {n : ℕ} (k : Fin (n + 1)) :
    k.castSucc ⋖ k.succ :=
  ⟨Fin.castSucc_lt_succ, fun z h1 h2 ↦ by
    have hz1 : k.1 < z.1 := h1
    have hz2 : z.1 < k.1 + 1 := h2
    omega⟩

private lemma fin_skeletonStar_castSucc {n : ℕ} [FiniteDimensionalOrder (Fin (n + 2))]
    (k : Fin (n + 1)) :
    skeletonStar (Fin (n + 2)) k.castSucc = k.succ := by
  refine le_antisymm (skeletonStar_le_iff.mpr ⟨(fin_castSucc_covBy_succ k).le, fun b hb ↦ ?_⟩)
    (covBy_le_skeletonStar (fin_castSucc_covBy_succ k))
  by_contra! hlt
  have hkb : k.1 + 1 < b.1 := hlt
  exact hb.2 Fin.castSucc_lt_succ (Fin.lt_def.mpr (by omega))

private lemma fin_skeletonPlus_succ {n : ℕ} [FiniteDimensionalOrder (Fin (n + 2))]
    (k : Fin (n + 1)) :
    skeletonPlus (Fin (n + 2)) k.succ = k.castSucc := by
  refine le_antisymm (le_skeletonPlus_of_covBy (fin_castSucc_covBy_succ k))
    (le_skeletonPlus_iff.mpr ⟨(fin_castSucc_covBy_succ k).le, fun b hb ↦ ?_⟩)
  by_contra! hlt
  have hbk : b.1 < k.1 := hlt
  exact hb.2 (Fin.lt_def.mpr (by omega)) Fin.castSucc_lt_succ

/-- Explicit order isomorphism `Fin (n + 1) ≃o Skeleton (Fin (n + 2))` for all `n : ℕ`. -/
noncomputable def finSuccSkeletonOrderIso (n : ℕ) [FiniteDimensionalOrder (Fin (n + 2))] :
    Fin (n + 1) ≃o Skeleton (Fin (n + 2)) where
  toFun k := ⟨k.castSucc, by rw [fin_skeletonStar_castSucc, fin_skeletonPlus_succ]⟩
  invFun x := ⟨x.val.1, by
    by_contra! hge
    have hx_top : x.val = (Fin.last n).succ := Fin.ext (by simp; omega)
    have hplus : skeletonPlus (Fin (n + 2)) (skeletonStar (Fin (n + 2)) x.val) =
        (Fin.last n).castSucc := by
      rw [hx_top, show (Fin.last n).succ = (⊤ : Fin (n + 2)) from rfl, skeletonStar_top,
        ← show (Fin.last n).succ = (⊤ : Fin (n + 2)) from rfl, fin_skeletonPlus_succ]
    have heq := x.plus_star_eq.symm.trans hplus
    exact absurd (congrArg Fin.val heq) (by simp [hx_top])⟩
  left_inv k := Fin.ext rfl
  right_inv x := Skeleton.ext (Fin.ext rfl)
  map_rel_iff' := Iff.rfl

/-- Concrete non-vacuity witness for `Skeleton`,
`SGluedSystem.skeletonOrderIso_of_isStronglyMonotone`, and `lemma_t4_skeletonSystem` on `Fin 3`:
`Skeleton (Fin 3)` is nontrivial (`Bool ≃o Skeleton (Fin 3)`) and `lemma_t4_skeletonSystem (Fin 3)`
yields a strongly monotone decomposition of `Fin 3`. -/
theorem skeleton_fin3_witness :
    ∃ hfin : FiniteDimensionalOrder (Fin 3),
      let _ := hfin
      Nontrivial (Skeleton (Fin 3)) ∧ Nonempty (Bool ≃o Skeleton (Fin 3)) ∧
        (skeletonSystem (Fin 3)).IsStronglyMonotone ∧
        (∀ x : Skeleton (Fin 3),
          IsMaximalAtomisticInterval (Fin 3) x.val (skeletonStar (Fin 3) x.val)) ∧
        Nonempty (@OrderIso (skeletonSystem (Fin 3)).Total (Fin 3)
          (skeletonSystem (Fin 3)).instPartialOrderTotal.toLE _) := by
  have hfin : FiniteDimensionalOrder (Fin 3) := finiteDimensionalOrder_of_finite
  let _ := hfin
  let e2 : Fin 2 ≃o Skeleton (Fin 3) := finSuccSkeletonOrderIso 1
  let eBool : Bool ≃o Skeleton (Fin 3) :=
    { toFun := fun b ↦ e2 (cond b 1 0)
      invFun := fun x ↦ decide ((e2.symm x).1 = 1)
      left_inv := fun b ↦ by cases b <;> simp [e2]
      right_inv := fun x ↦ by
        dsimp only
        have h : (e2.symm x).1 = 0 ∨ (e2.symm x).1 = 1 := by omega
        rcases h with h0 | h1
        · rw [h0]; exact (e2.symm_apply_eq.mp (Fin.ext h0 : e2.symm x = 0)).symm
        · rw [h1]; exact (e2.symm_apply_eq.mp (Fin.ext h1 : e2.symm x = 1)).symm
      map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> simp [e2] }
  have hnt : Nontrivial (Skeleton (Fin 3)) :=
    ⟨⟨eBool false, eBool true, fun h ↦ Bool.noConfusion (eBool.injective h)⟩⟩
  exact ⟨hfin, hnt, ⟨eBool⟩, lemma_t4_skeletonSystem (Fin 3)⟩

end NonVacuityWitnesses

end Papers.arxiv_2409_10738
