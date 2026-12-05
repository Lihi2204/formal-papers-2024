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

public import Papers.arxiv_2409_10738.Skeleton
public import Papers.arxiv_2409_10738.PropertyTransfer
public import Papers.arxiv_2409_10738.HomGluing
public import PaperLib.Order.Lattice.AtomisticModular
public import PaperLib.Order.Lattice.NDistributive

import Mathlib.Tactic.FinCases

/-!
# Section 6 (Part 2): Main Skeleton Decomposition Theorem and Consequences 6.7–6.8

Formalizes the Main Theorem of Christian Herrmann, *S-Glued sums of lattices* (`arXiv:2409.10738`,
translated by Dale R. Worley), Lemma T.4, and Consequences 6.7–6.8 (pp. 2, 16–18, 23), using
standard Lean axioms:

1. **Main Theorem & Lemma T.4 (`skeletonSystem`, `skeletonSumOrderIso`)**: strongly monotone
   `Skeleton M`-glued system of maximal atomistic intervals `[x, x^*]`, compatibility `(*)`,
   `unionCarrier = Set.univ`, and `(skeletonSystem M).Total ≃o M` via Corollary 5.4.
2. **Consequence 6.7 (`breadth_tfae`)**: for all `n : ℕ` (including `n = 0`), TFAE for
   `Order.HasBreadthLE M n`, projective geometry order/lattice non-embeddability, and
   `krullDim [x, x^*] ≤ n`.
3. **Consequence 6.8 (`isNDistributive_tfae`)**: for all `n : ℕ`, TFAE for `IsNDistributive M n`,
   irreducible projective geometry `LatticeHom` non-embeddability, and componentwise `krullDim ≤ n`
   via `skeletonFiberProdOrderIso`, plus the `Fin 3 → Bool` counterexample for `OrderEmbedding`.

## Source correspondence

`Herr1973a-en.v3.tex`, Introduction (p. 2), Sec. 6 (pp. 16–18), Note 2 (p. 23).
-/

public section

namespace Papers.arxiv_2409_10738

universe u v

open scoped SGluedSystem

section MainTheorem

variable (M : Type*) [Lattice M] [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M]

/-- The `Skeleton M`-glued system of maximal atomistic intervals `[x, x^*]` ($x \in S(M)$) inside
a finite-dimensional bounded modular lattice `M`. -/
noncomputable def skeletonSystem : SGluedSystem (Skeleton M) M where
  carrier x := Set.Icc x.val (skeletonStar M x.val)
  instLattice _ := inferInstance
  instBoundedOrder x :=
    let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
    inferInstance
  glued_filter_ideal x y hxy hne := by
    obtain ⟨w, hwx, hwy⟩ := hne
    have hstar : skeletonStar M x.val ≤ skeletonStar M y.val := skeletonStar_mono hxy
    exact ⟨Order.isPFilter_of_forall_inf ⟨⟨w, hwx⟩, hwy⟩
      (fun _ b ha hab ↦ ⟨ha.1.trans hab, b.2.2.trans hstar⟩)
      (fun a b ha hb ↦ ⟨le_inf ha.1 hb.1, inf_le_left.trans (a.2.2.trans hstar)⟩),
      Order.isIdeal_of_forall_sup ⟨⟨w, hwy⟩, hwx⟩
        (fun a b hab hb ↦ ⟨(Skeleton.le_def.mp hxy).trans a.2.1,
          (show a.1 ≤ b.1 from hab).trans hb.2⟩)
        (fun a b ha hb ↦ ⟨(Skeleton.le_def.mp hxy).trans (a.2.1.trans le_sup_left),
          sup_le ha.2 hb.2⟩)⟩
  glued_order_compat _ _ _ _ _ _ _ _ _ := Iff.rfl
  glued_covBy_nonempty x y hxy :=
    let ⟨hlt, hstar⟩ := Skeleton.lt_and_le_star_of_covBy hxy
    ⟨y.val, ⟨hlt.le, hstar⟩, ⟨le_rfl, le_skeletonStar y.val⟩⟩
  glued_inter_subset x y a ha := by
    rcases ha with ⟨⟨hxa, hax⟩, ⟨hya, hay⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨sup_le hxa hya, hax.trans (skeletonStar_mono le_sup_left)⟩⟩
    · rw [Skeleton.val_inf]
      exact (skeletonPlus_star_le (x.val ⊓ y.val)).trans (inf_le_left.trans hxa)
    · rw [Skeleton.val_inf, skeletonStar_plus_star, skeletonStar_inf]; exact le_inf hax hay

variable {M}

/-- Definitional carrier formula for `skeletonSystem M`. -/
lemma skeletonSystem_carrier (x : Skeleton M) :
    (skeletonSystem M).carrier x = Set.Icc x.val (skeletonStar M x.val) := by rfl

/-- Membership characterization for `(skeletonSystem M).carrier x`. -/
@[simp] theorem mem_skeletonSystem_carrier (x : Skeleton M) (a : M) :
    a ∈ (skeletonSystem M).carrier x ↔ x.val ≤ a ∧ a ≤ skeletonStar M x.val := by rfl

/-- The bottom element $0_x$ of the fiber `(skeletonSystem M).carrier x` is `x.val`. -/
@[simp] theorem skeletonSystem_fiberBot (x : Skeleton M) :
    (skeletonSystem M).fiberBot x = x.val := by rw [SGluedSystem.fiberBot_def]; rfl

/-- The top element $1_x$ of the fiber `(skeletonSystem M).carrier x` is `skeletonStar M x.val`. -/
@[simp] theorem skeletonSystem_fiberTop (x : Skeleton M) :
    (skeletonSystem M).fiberTop x = skeletonStar M x.val := by rw [SGluedSystem.fiberTop_def]; rfl

/-- Every fiber `(skeletonSystem M).carrier x` has the sublattice operations of `M`. -/
lemma skeletonSystem_sup_inf (x : Skeleton M) (a b : (skeletonSystem M).carrier x) :
    (a ⊔ b).1 = a.1 ⊔ b.1 ∧ (a ⊓ b).1 = a.1 ⊓ b.1 := ⟨rfl, rfl⟩

/-- Order isomorphism between the fiber `(skeletonSystem M).carrier x` and the interval
`Set.Icc x.val (skeletonStar M x.val)`. -/
def skeletonSystemFiberOrderIso (x : Skeleton M) :
    @OrderIso ((skeletonSystem M).carrier x) (Set.Icc x.val (skeletonStar M x.val))
      ((skeletonSystem M).instFiberLattice x).toLE _ where
  toFun a := ⟨a.1, a.2⟩; invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

omit [BoundedOrder M] [IsModularLattice M] in
private lemma finiteDimensionalOrder_Icc_of_le {a b : M} (hab : a ≤ b) :
    FiniteDimensionalOrder (Set.Icc a b) :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr ⟨⟨a, le_rfl, hab⟩⟩, fun htop ↦ by
      have hle := Order.krullDim_le_of_strictMono (Subtype.val : Set.Icc a b → M) fun _ _ h ↦ h
      rw [htop] at hle; exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hle)⟩

/-- Every fiber `(skeletonSystem M).carrier x` is finite-dimensional. -/
scoped instance instFiniteDimensionalSkeletonCarrier (x : Skeleton M) :
    @FiniteDimensionalOrder ((skeletonSystem M).carrier x)
      ((skeletonSystem M).instFiberLattice x).toPreorder := by
  let _ := ((skeletonSystem M).instFiberLattice x).toPreorder
  have _ := finiteDimensionalOrder_Icc_of_le (le_skeletonStar x.val)
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top,
    Order.krullDim_eq_of_orderIso (skeletonSystemFiberOrderIso x)]
  exact Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp ‹_›

variable (M)

/-- **Lemma T.4**: `skeletonSystem M` is strongly monotone (`IsStronglyMonotone`). -/
theorem skeletonSystem_isStronglyMonotone : (skeletonSystem M).IsStronglyMonotone := by
  rw [SGluedSystem.isStronglyMonotone_iff]
  intro x y hxy; obtain ⟨hlt, _⟩ := Skeleton.lt_and_le_star_of_covBy hxy
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · have hmem := hsub ((mem_skeletonSystem_carrier y (skeletonStar M y.val)).mpr
      ⟨le_skeletonStar y.val, le_rfl⟩)
    have hplus := skeletonPlus_mono ((mem_skeletonSystem_carrier x _).mp hmem).2
    rw [x.plus_star_eq, y.plus_star_eq] at hplus; exact hxy.lt.not_ge hplus
  · exact hlt.not_ge ((mem_skeletonSystem_carrier y x.val).mp
      (hsub ((mem_skeletonSystem_carrier x x.val).mpr ⟨le_rfl, le_skeletonStar x.val⟩))).1

/-- Compatibility condition `(*)` for `skeletonSystem M`: $0_x \sqcup 0_y = 0_{x \sqcup y}$ and
$1_x \sqcap 1_y = 1_{x \sqcap y}$. -/
theorem skeletonSystem_compat :
    (∀ x y : Skeleton M,
      (skeletonSystem M).fiberBot x ⊔ (skeletonSystem M).fiberBot y =
        (skeletonSystem M).fiberBot (x ⊔ y)) ∧
    (∀ x y : Skeleton M,
      (skeletonSystem M).fiberTop x ⊓ (skeletonSystem M).fiberTop y =
        (skeletonSystem M).fiberTop (x ⊓ y)) :=
  ⟨fun x y ↦ by simp [Skeleton.val_sup], fun x y ↦ by
    rw [skeletonSystem_fiberTop, skeletonSystem_fiberTop, skeletonSystem_fiberTop,
      Skeleton.val_inf, skeletonStar_plus_star, skeletonStar_inf]⟩

/-- Every element of `M` lies in `[a^{*+}, a^{*+*}]`, so the union of the fibers of
`skeletonSystem M` is all of `M`. -/
theorem skeletonSystem_unionCarrier_eq_univ : (skeletonSystem M).unionCarrier = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun a ↦ (skeletonSystem M).mem_unionCarrier.mpr ?_
  let x : Skeleton M :=
    ⟨skeletonPlus M (skeletonStar M a), congrArg (skeletonPlus M) (skeletonStar_plus_star a)⟩
  refine ⟨x, (mem_skeletonSystem_carrier x a).mpr ⟨skeletonPlus_star_le a, ?_⟩⟩
  change a ≤ skeletonStar M (skeletonPlus M (skeletonStar M a))
  rw [skeletonStar_plus_star]; exact le_skeletonStar a

/-- The sublattice of `M` formed by `(skeletonSystem M).unionCarrier` via Corollary 5.4. -/
noncomputable def skeletonSystemSublattice : Sublattice M :=
  (skeletonSystem M).sublattice_total_of_sublattice
    (fun x a b ↦ skeletonSystem_sup_inf x a b) (Or.inr (skeletonSystem_compat M))

/-- The underlying sublattice `skeletonSystemSublattice M` equals `⊤`. -/
theorem skeletonSystemSublattice_eq_top : skeletonSystemSublattice M = ⊤ := by
  apply SetLike.ext; intro a
  simp [skeletonSystemSublattice, SGluedSystem.mem_sublattice_total_of_sublattice,
    skeletonSystem_unionCarrier_eq_univ]

/-- **Main Theorem (lattice homomorphism)**: canonical surjective lattice isomorphism
`(skeletonSystem M).Total → M` obtained from Corollary 5.4. -/
noncomputable def skeletonSumLatticeHom : LatticeHom (skeletonSystem M).Total M :=
  (skeletonSystem M).sublatticeHom
    (fun x a b ↦ skeletonSystem_sup_inf x a b) (Or.inr (skeletonSystem_compat M))

/-- `skeletonSumLatticeHom M` acts as the inclusion coercion `Subtype.val`. -/
@[simp] theorem skeletonSumLatticeHom_apply (a : (skeletonSystem M).Total) :
    skeletonSumLatticeHom M a = a.1 :=
  (skeletonSystem M).sublatticeHom_apply _ _ a

/-- `skeletonSumLatticeHom M` is injective. -/
theorem skeletonSumLatticeHom_injective : Function.Injective (skeletonSumLatticeHom M) :=
  (skeletonSystem M).sublatticeHom_injective _ _

/-- `skeletonSumLatticeHom M` is bijective. -/
theorem skeletonSumLatticeHom_bijective : Function.Bijective (skeletonSumLatticeHom M) :=
  ⟨skeletonSumLatticeHom_injective M, fun a ↦
    let ha := (skeletonSystem_unionCarrier_eq_univ M).symm ▸ Set.mem_univ a
    ⟨⟨a, ha⟩, skeletonSumLatticeHom_apply M ⟨a, ha⟩⟩⟩

/-- **Main Theorem**: Every finite-length modular lattice `M` is order-isomorphic (hence lattice-
isomorphic) to the `Skeleton M`-glued sum of its maximal atomistic intervals `[x, x^*]`. -/
noncomputable def skeletonSumOrderIso :
    @OrderIso (skeletonSystem M).Total M (skeletonSystem M).instPartialOrderTotal.toLE _ :=
  @OrderIso.trans _ _ _ (skeletonSystem M).instPartialOrderTotal.toLE _ _
    ((skeletonSystem M).sublatticeOrderIsoTotal
      (fun x a b ↦ skeletonSystem_sup_inf x a b) (Or.inr (skeletonSystem_compat M)))
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, by simp [SGluedSystem.mem_sublattice_total_of_sublattice,
        skeletonSystem_unionCarrier_eq_univ]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- `skeletonSumOrderIso M` acts as the inclusion coercion `Subtype.val`. -/
@[simp] theorem skeletonSumOrderIso_apply (a : (skeletonSystem M).Total) :
    skeletonSumOrderIso M a = a.1 :=
  (skeletonSystem M).sublatticeOrderIsoTotal_apply_coe _ _ a

/-- `skeletonSumOrderIso M` sends each embedded fiber element `ofFiber x a` to `a.1`. -/
theorem skeletonSumOrderIso_ofFiber (x : Skeleton M) (a : (skeletonSystem M).carrier x) :
    skeletonSumOrderIso M ((skeletonSystem M).ofFiber x a) = a.1 := by
  rw [skeletonSumOrderIso_apply, SGluedSystem.ofFiber_coe]

/-- Applying `(skeletonSumOrderIso M).symm` preserves underlying values in `M`. -/
@[simp] theorem skeletonSumOrderIso_symm_coe (a : M) :
    ((@OrderIso.symm (skeletonSystem M).Total M
      (skeletonSystem M).instPartialOrderTotal.toLE _ (skeletonSumOrderIso M)) a).1 = a :=
  (skeletonSystem M).sublatticeOrderIsoTotal_symm_apply_coe _ _ _

end MainTheorem

section ProjectiveGeometryHelpers

private def latticeHomToOrderEmbedding {A B : Type*} [Lattice A] [Lattice B]
    (f : LatticeHom A B) (hf : Function.Injective f) : A ↪o B where
  toFun := f; inj' := hf
  map_rel_iff' {x y} := by
    change f x ≤ f y ↔ x ≤ y; rw [← sup_eq_right, ← map_sup, hf.eq_iff, sup_eq_right]

private def orderIsoToLatticeHom {A B : Type*} [Lattice A] [Lattice B] (e : A ≃o B) :
    LatticeHom A B :=
  ⟨⟨e, e.map_sup⟩, e.map_inf⟩

private def discreteProjGeom (α : Type u) : Order.ProjectiveGeometry α where
  line p q := {p, q}
  mem_line_left _ _ := by simp
  line_comm _ _ := Set.pair_comm _ _
  line_diag := Set.pair_eq_singleton
  line_eq_of_mem {p q r} _ hr hrp := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl; exacts [(hrp rfl).elim, rfl]
  veblen_join {a b c _ _} hx hr := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hr ⊢
    rcases hx with rfl | rfl <;> rcases hr with rfl | rfl <;> simp

private noncomputable def discreteSubspaceIsoBool (k : ℕ) :
    (discreteProjGeom (ULift.{u} (Fin k))).Subspace ≃o (Fin k → Bool) := by
  classical exact
    { toFun := fun U i ↦ if ULift.up i ∈ U then true else false
      invFun := fun f ↦ ⟨{p | f p.down = true}, fun _ _ hp hq _ hr ↦ by
        change _ ∈ ({_, _} : Set _) at hr; rcases hr with rfl | rfl; exacts [hp, hq]⟩
      left_inv := fun U ↦ Order.ProjectiveGeometry.Subspace.ext fun ⟨i⟩ ↦ by
        change (if ULift.up i ∈ U then true else false) = true ↔ ULift.up i ∈ U; simp
      right_inv := fun f ↦ funext fun i ↦ by
        dsimp only; split_ifs with h
        exacts [(show f i = true from h).symm, (Bool.eq_false_iff.mpr h).symm]
      map_rel_iff' := fun {U V} ↦
        ⟨fun h ⟨i⟩ hi ↦ by
          have hle := h i
          change (if ULift.up i ∈ U then true else false) ≤
            (if ULift.up i ∈ V then true else false) at hle
          by_contra hni
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hni] at hle
          exact absurd hle (by decide),
         fun h i ↦ by
          change (if ULift.up i ∈ U then true else false) ≤
            (if ULift.up i ∈ V then true else false)
          split_ifs with h1 h2; exacts [le_rfl, (h2 (h h1)).elim, Bool.false_le _, le_rfl]⟩ }

private lemma coe_nat_ne_top (k : ℕ) : ((k : ℕ) : WithBot ℕ∞) ≠ ⊤ := by
  change (((k : ℕ) : ℕ∞) : WithBot ℕ∞) ≠ ((⊤ : ℕ∞) : WithBot ℕ∞)
  exact (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top k)).ne

private lemma le_rank_top_of_not_krullDim_le {L : Type*} [Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] {n : ℕ} (h : ¬ Order.krullDim L ≤ (n : ℕ)) :
    n + 1 ≤ PaperLib.Order.rank (⊤ : L) := by
  have hcoe : ¬ ((PaperLib.Order.rank (⊤ : L) : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
    rw [PaperLib.Order.coe_rank, Order.height_top_eq_krullDim]; exact_mod_cast h
  have hnat : ¬ PaperLib.Order.rank (⊤ : L) ≤ n := fun hle ↦ hcoe (by exact_mod_cast hle)
  omega

private lemma krullDim_bool_fun (k : ℕ) : Order.krullDim (Fin k → Bool) = (k : ℕ) := by
  refine le_antisymm (iSup_le fun s ↦ WithBot.coe_le_coe.mpr (Nat.cast_le.mpr ?_)) ?_
  · let c (m : Fin (s.length + 1)) : ℕ := (Finset.univ.filter fun i ↦ s m i = true).card
    have hstep : ∀ m : Fin s.length, c m.castSucc < c m.succ := fun m ↦ Finset.card_lt_card <| by
      have hlt : s m.castSucc < s m.succ := s.step m
      rw [Finset.ssubset_iff_of_subset (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        le_antisymm (Bool.le_true _) ((Finset.mem_filter.mp hi).2 ▸ hlt.le i)⟩)]
      obtain ⟨_, i, hi⟩ := Pi.lt_def.mp hlt
      have h0 : s m.castSucc i = false := by cases h : s m.castSucc i with
        | false => rfl | true => exact absurd (h ▸ hi) (by cases s m.succ i <;> decide)
      have h1 : s m.succ i = true := by cases h : s m.succ i with
        | false => exact absurd (h ▸ hi) (by cases s m.castSucc i <;> decide) | true => rfl
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩, by simp [h0]⟩
    have hmono : StrictMono c := Fin.strictMono_iff_lt_succ.mpr hstep
    have hid : ∀ m : Fin (s.length + 1), m.1 ≤ c m := fun ⟨m, hm⟩ ↦ by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih => exact (ih (by omega)).trans_lt (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
    exact (hid (Fin.last s.length)).trans
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))
  · let s : LTSeries (Fin k → Bool) := ⟨k, fun m i ↦ decide (i.1 < m.1), fun m ↦ Pi.lt_def.mpr
      ⟨fun i ↦ Bool.le_iff_imp.mpr fun h ↦ decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h)),
       ⟨m, by simp⟩⟩⟩
    simpa [s] using Order.LTSeries.length_le_krullDim s

private def iccToAmbientLatticeHom {M : Type*} [Lattice M] (a b : M) :
    LatticeHom (Set.Icc a b) M :=
  ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def restrictProjGeom {P : Type u} (G : Order.ProjectiveGeometry P) (U : G.Subspace) :
    Order.ProjectiveGeometry {p : P // p ∈ U} where
  line p q := {r | r.1 ∈ G.line p.1 q.1}
  mem_line_left p q := G.mem_line_left p.1 q.1
  line_comm _ _ := by ext _; simp [G.line_comm]
  line_diag p := Set.ext fun r ↦ G.mem_line_self_iff.trans Subtype.ext_iff.symm
  line_eq_of_mem {p q r} hpq hr hrp := by
    ext _; simp only [Set.mem_ofPred_eq,
      G.line_eq_of_mem (fun h ↦ hpq (Subtype.ext h)) hr (fun h ↦ hrp (Subtype.ext h))]
  veblen_join {a b _ _ _} hx hr :=
    let ⟨y, hy, hry⟩ := G.veblen_join hx hr; ⟨⟨y, U.line_mem a.2 b.2 hy⟩, hy, hry⟩

private lemma restrictProjGeom_isIrreducible {P : Type u} {G : Order.ProjectiveGeometry P}
    (hG : G.IsIrreducible) {U : G.Subspace} (hne : U ≠ ⊥) :
    (restrictProjGeom G U).IsIrreducible := by
  rw [Order.ProjectiveGeometry.isIrreducible_iff] at hG ⊢
  obtain ⟨p₀, hp₀⟩ : ∃ p : P, p ∈ U := by
    by_contra! hemp
    exact hne (Order.ProjectiveGeometry.Subspace.ext fun p ↦ ⟨fun h ↦ (hemp p h).elim, False.elim⟩)
  refine ⟨⟨⟨p₀, hp₀⟩⟩, fun p q hpq ↦ ?_⟩
  obtain ⟨r, hr, hrp, hrq⟩ := hG.2 p.1 q.1 (fun h ↦ hpq (Subtype.ext h))
  exact ⟨⟨r, U.line_mem p.2 q.2 hr⟩, hr,
    fun h ↦ hrp (congrArg Subtype.val h), fun h ↦ hrq (congrArg Subtype.val h)⟩

private def restrictProjGeomSubspaceOrderIso {P : Type u} (G : Order.ProjectiveGeometry P)
    (U : G.Subspace) : Order.ProjectiveGeometry.Subspace (restrictProjGeom G U) ≃o Set.Iic U where
  toFun V := ⟨⟨{p | ∃ hp : p ∈ U, ⟨p, hp⟩ ∈ V}, fun _ _ ⟨hp, hpV⟩ ⟨hq, hqV⟩ _ hr ↦
    ⟨U.line_mem hp hq hr, V.line_mem hpV hqV hr⟩⟩, fun _ ⟨hp, _⟩ ↦ hp⟩
  invFun W := ⟨{p | p.1 ∈ W.1}, fun _ _ hpW hqW _ hr ↦ W.1.line_mem hpW hqW hr⟩
  left_inv _ := Order.ProjectiveGeometry.Subspace.ext fun ⟨_, hp⟩ ↦
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hp, h⟩⟩
  right_inv W := Subtype.ext (Order.ProjectiveGeometry.Subspace.ext fun _ ↦
    ⟨fun ⟨_, h⟩ ↦ h, fun hpW ↦ ⟨W.2 hpW, hpW⟩⟩)
  map_rel_iff' :=
    ⟨fun h ⟨p, hp⟩ hpV ↦ let ⟨_, h'⟩ := @h p ⟨hp, hpV⟩; h', fun h _ ⟨hp, hpV⟩ ↦ ⟨hp, h hpV⟩⟩

private def piUpdateLatticeHom {ι : Type*} [DecidableEq ι] (L : ι → Type*)
    [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] (c : ι) : LatticeHom (L c) (∀ i, L i) where
  toFun x i := if h : i = c then h ▸ x else ⊥
  map_sup' _ _ := funext fun i ↦ by by_cases h : i = c; exacts [by subst h; simp, by simp [h]]
  map_inf' _ _ := funext fun i ↦ by by_cases h : i = c; exacts [by subst h; simp, by simp [h]]

private lemma piUpdateLatticeHom_injective {ι : Type*} [DecidableEq ι] (L : ι → Type*)
    [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] (c : ι) :
    Function.Injective (piUpdateLatticeHom L c) := fun _ _ h ↦ by
  simpa [piUpdateLatticeHom] using congrFun h c

private lemma piUpdateLatticeHom_strictMono {ι : Type*} [DecidableEq ι] (L : ι → Type*)
    [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] (c : ι) :
    StrictMono (piUpdateLatticeHom L c) := fun _ _ hxy ↦
  lt_of_le_of_ne
    (fun i ↦ by dsimp [piUpdateLatticeHom]; split_ifs with h; exacts [h ▸ hxy.le, le_rfl])
    fun heq ↦ hxy.ne (piUpdateLatticeHom_injective L c heq)

end ProjectiveGeometryHelpers

section Consequence6_7

variable {M : Type u} [Lattice M] [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M]

omit [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M] in
/-- Forward implication of Consequence 6.7 (`(i) → (ii)`), valid across arbitrary universes `v`. -/
theorem not_exists_projGeom_orderEmbedding_of_hasBreadthLe (n : ℕ)
    (hM : Order.HasBreadthLE M n) :
    ¬ ∃ (P : Type v) (G : Order.ProjectiveGeometry P)
      (_ : FiniteDimensionalOrder G.Subspace),
      Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
        Nonempty (G.Subspace ↪o M) := by
  rintro ⟨P, G, _, hdim, ⟨φ⟩⟩
  have hcoe : ((PaperLib.Order.rank (⊤ : G.Subspace) : ℕ∞) : WithBot ℕ∞) =
      ((n + 1 : ℕ∞) : WithBot ℕ∞) := by
    rw [PaperLib.Order.coe_rank, Order.height_top_eq_krullDim, hdim]; push_cast; rfl
  obtain ⟨ψ⟩ := Order.ProjectiveGeometry.exists_orderEmbedding_bool_of_rank_ge G
    (by exact_mod_cast (WithBot.coe_injective hcoe).ge)
  exact ((SGluedSystem.hasBreadthLE_iff_isEmpty_orderEmbedding n).mp hM).false (ψ.trans φ)

/-- **Consequence 6.7** (`Herr1973a-en.v3.tex`, p. 17): For a finite-length modular lattice `M` and
`n : ℕ`, the following are equivalent:
(i) `M` has breadth `≤ n`;
(ii) no projective geometry of dimension `n` (Krull dimension `n + 1`) order-embeds into `M`;
(ii') no projective geometry of dimension `n` (Krull dimension `n + 1`) lattice-embeds into `M`;
(iii) every maximal atomistic interval `[x, x^*]` (`x : Skeleton M`) has Krull dimension `≤ n`
      (projective dimension `≤ n - 1`). -/
theorem breadth_tfae (n : ℕ) :
    List.TFAE
      [ Order.HasBreadthLE M n,
        ¬ ∃ (P : Type u) (G : Order.ProjectiveGeometry P)
          (_ : FiniteDimensionalOrder G.Subspace),
          Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
            Nonempty (G.Subspace ↪o M),
        ¬ ∃ (P : Type u) (G : Order.ProjectiveGeometry P)
          (_ : FiniteDimensionalOrder G.Subspace),
          Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
            ∃ f : LatticeHom G.Subspace M, Function.Injective f,
        ∀ x : Skeleton M, Order.krullDim (Set.Icc x.val (skeletonStar M x.val)) ≤ (n : ℕ) ] := by
  classical
  tfae_have 1 → 2 := fun hM ↦ not_exists_projGeom_orderEmbedding_of_hasBreadthLe n hM
  tfae_have 2 → 3 := fun h ⟨P, G, hfin, hdim, f, hf⟩ ↦
    h ⟨P, G, hfin, hdim, ⟨latticeHomToOrderEmbedding f hf⟩⟩
  tfae_have 3 → 4 := by
    intro hno x; by_contra hlt
    let I := Set.Icc x.val (skeletonStar M x.val)
    let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
    let _ : FiniteDimensionalOrder I := finiteDimensionalOrder_Icc_of_le (le_skeletonStar x.val)
    let _ : WellFoundedLT I := Order.wellFoundedLT_of_finiteDimensionalOrder
    let _ : WellFoundedGT I := Order.wellFoundedGT_of_finiteDimensionalOrder
    let _ : IsAtomistic I := isAtomistic_Icc_star x.val
    let GI := Order.ProjectiveGeometry.ofLattice I
    let eI : I ≃o GI.Subspace := Order.ProjectiveGeometry.subspaceOrderIso
    let _ : FiniteDimensionalOrder GI.Subspace :=
      Order.ProjectiveGeometry.finiteDimensionalOrder_subspace_ofLattice
    have hlt' : ¬ Order.krullDim GI.Subspace ≤ (n : ℕ) := by
      rwa [Order.krullDim_eq_of_orderIso eI.symm]
    obtain ⟨fB, hfB⟩ := Order.ProjectiveGeometry.exists_injective_latticeHom_bool_of_rank_ge
      GI (le_rank_top_of_not_krullDim_le hlt')
    let GQ := discreteProjGeom (ULift.{u} (Fin (n + 1)))
    let eQ : GQ.Subspace ≃o (Fin (n + 1) → Bool) := discreteSubspaceIsoBool (n + 1)
    have hdimQ : Order.krullDim GQ.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) :=
      (Order.krullDim_eq_of_orderIso eQ).trans (krullDim_bool_fun (n + 1))
    let _ : FiniteDimensionalOrder GQ.Subspace :=
      Order.ProjectiveGeometry.Subspace.finiteDimensionalOrder_of_krullDim_ne_top
        (hdimQ ▸ coe_nat_ne_top (n + 1))
    exact hno ⟨_, GQ, inferInstance, hdimQ,
      (iccToAmbientLatticeHom x.val (skeletonStar M x.val)).comp
        ((orderIsoToLatticeHom eI.symm).comp (fB.comp (orderIsoToLatticeHom eQ))),
      Subtype.val_injective.comp (eI.symm.injective.comp (hfB.comp eQ.injective))⟩
  tfae_have 4 → 1 := by
    intro hdim
    have hfib : ∀ x : Skeleton M,
        Order.HasBreadthLE ((skeletonSystem M).carrier x) n := fun x ↦ by
      rw [SGluedSystem.hasBreadthLE_iff_isEmpty_orderEmbedding]
      refine ⟨fun φ ↦ ?_⟩
      have hle : ((n + 1 : ℕ) : WithBot ℕ∞) ≤
          Order.krullDim (Set.Icc x.val (skeletonStar M x.val)) := by
        have hk := (krullDim_bool_fun (n + 1)).symm.le.trans
          (Order.krullDim_le_of_strictMono φ φ.strictMono)
        rwa [Order.krullDim_eq_of_orderIso (skeletonSystemFiberOrderIso x)] at hk
      have hnat : n + 1 ≤ n := by exact_mod_cast WithBot.coe_le_coe.mp (hle.trans (hdim x))
      omega
    let ψ := skeletonSumLatticeHom M
    let eTotal : @OrderIso (skeletonSystem M).Total M
        (skeletonSystem M).instLatticeTotal.toSemilatticeInf.toLE _ :=
      { toEquiv := Equiv.ofBijective ψ (skeletonSumLatticeHom_bijective M)
        map_rel_iff' {a b} := by
          change ψ a ≤ ψ b ↔ @LE.le (skeletonSystem M).Total
            (skeletonSystem M).instLatticeTotal.toSemilatticeInf.toLE a b
          rw [← sup_eq_right, ← map_sup ψ, (skeletonSumLatticeHom_injective M).eq_iff,
            @sup_eq_right _ (skeletonSystem M).instLatticeTotal.toSemilatticeSup a b] }
    exact eTotal.hasBreadthLE_iff.mp ((skeletonSystem M).hasBreadthLe_total hfib)
  tfae_finish

/-- Equivalence between `Order.HasBreadthLE M n` and absence of dimension-`n` projective geometry
order embeddings into `M`. -/
theorem breadth_iff_not_exists_projGeom (n : ℕ) :
    Order.HasBreadthLE M n ↔
      ¬ ∃ (P : Type u) (G : Order.ProjectiveGeometry P)
        (_ : FiniteDimensionalOrder G.Subspace),
        Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
          Nonempty (G.Subspace ↪o M) :=
  (breadth_tfae (M := M) n).out 1 2

/-- Equivalence between `Order.HasBreadthLE M n` and absence of dimension-`n` projective geometry
lattice embeddings into `M`. -/
theorem breadth_iff_not_exists_projGeom_latticeHom (n : ℕ) :
    Order.HasBreadthLE M n ↔
      ¬ ∃ (P : Type u) (G : Order.ProjectiveGeometry P)
        (_ : FiniteDimensionalOrder G.Subspace),
        Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
          ∃ f : LatticeHom G.Subspace M, Function.Injective f :=
  (breadth_tfae (M := M) n).out 1 3

/-- Equivalence between `Order.HasBreadthLE M n` and every `[x, x^*]` having Krull dimension
`≤ n`. -/
theorem breadth_iff_skeleton_krullDim (n : ℕ) :
    Order.HasBreadthLE M n ↔
      ∀ x : Skeleton M, Order.krullDim (Set.Icc x.val (skeletonStar M x.val)) ≤ (n : ℕ) :=
  (breadth_tfae (M := M) n).out 1 4

end Consequence6_7

section Consequence6_8

variable {M : Type u} [Lattice M] [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M]

/-- Explicit direct product isomorphism decomposing each maximal atomistic interval `[x, x^*]`
($x \in S(M)$) into a direct product of irreducible projective geometries
`(Order.ProjectiveGeometry.ofLattice (Set.Icc x.val (skeletonStar M x.val))).component c`. -/
noncomputable def skeletonFiberProdOrderIso (x : Skeleton M) :
    let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
    let _ : IsAtomistic (Set.Icc x.val (skeletonStar M x.val)) := isAtomistic_Icc_star x.val
    let G := Order.ProjectiveGeometry.ofLattice (Set.Icc x.val (skeletonStar M x.val))
    Set.Icc x.val (skeletonStar M x.val) ≃o
      ∀ c : Quotient G.collinearRel, Order.ProjectiveGeometry.Subspace (G.component c) :=
  let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
  let _ : FiniteDimensionalOrder (Set.Icc x.val (skeletonStar M x.val)) :=
    finiteDimensionalOrder_Icc_of_le (le_skeletonStar x.val)
  let _ : WellFoundedLT (Set.Icc x.val (skeletonStar M x.val)) :=
    Order.wellFoundedLT_of_finiteDimensionalOrder
  let _ : WellFoundedGT (Set.Icc x.val (skeletonStar M x.val)) :=
    Order.wellFoundedGT_of_finiteDimensionalOrder
  let _ : IsAtomistic (Set.Icc x.val (skeletonStar M x.val)) := isAtomistic_Icc_star x.val
  (Order.ProjectiveGeometry.subspaceOrderIso (L := Set.Icc x.val (skeletonStar M x.val))).trans
    (Order.ProjectiveGeometry.subspaceProdOrderIso _)

omit [BoundedOrder M] [FiniteDimensionalOrder M] in
/-- Forward implication of Consequence 6.8 (`(i) → (ii)`), valid across arbitrary universes `v`
and all `n : ℕ` (including `n = 0`). -/
theorem not_exists_irreducible_projGeom_of_isNDistributive {n : ℕ}
    (hM : Order.IsNDistributive M n) :
    ¬ ∃ (P : Type v) (G : Order.ProjectiveGeometry P)
      (_ : FiniteDimensionalOrder G.Subspace),
      G.IsIrreducible ∧ Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
        ∃ f : LatticeHom G.Subspace M, Function.Injective f := by
  rintro ⟨P, G, _, hIrr, hdim, f, hf⟩
  have hdim' : Order.krullDim G.Subspace = (n : WithBot ℕ∞) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hdim
  obtain ⟨g, w, hg, hw⟩ := Order.ProjectiveGeometry.exists_frame_of_irreducible G hIrr hdim'
  let w' : G.Subspace := (w ⊔ g ⊥) ⊓ g ⊤
  refine ((Order.isNDistributive_iff_not_exists_frame (L := M) n).mp hM)
    ⟨f.comp g, f w', hf.comp hg, fun i ↦ ?_⟩
  have hcompl := hw i; rw [← Order.boolAtom_def i] at hcompl
  have hbi : g (Order.boolAtom i) ≤ g ⊤ := OrderHomClass.mono g le_top
  have hbot : g ⊥ ≤ g (Order.boolAtom i) := OrderHomClass.mono g bot_le
  have hinf : g (Order.boolAtom i) ⊓ w' = g ⊥ := by
    dsimp only [w']; rw [← inf_assoc, inf_right_comm, inf_eq_left.mpr hbi, inf_comm,
      sup_comm w (g ⊥), sup_inf_assoc_of_le w hbot, inf_comm w _, hcompl.inf_eq_bot, sup_bot_eq]
  have hsup : g (Order.boolAtom i) ⊔ w' = g ⊤ := by
    have hw'eq : w' = (w ⊓ g ⊤) ⊔ g ⊥ := by
      dsimp only [w']; rw [sup_comm w (g ⊥), sup_inf_assoc_of_le w (OrderHomClass.mono g bot_le),
        sup_comm]
    rw [hw'eq, sup_comm (w ⊓ g ⊤) (g ⊥), ← sup_assoc, sup_eq_left.mpr hbot,
      ← sup_inf_assoc_of_le w hbi, hcompl.sup_eq_top, top_inf_eq]
  change f (g (Order.boolAtom i)) ⊓ f w' = f (g ⊥) ∧ f (g (Order.boolAtom i)) ⊔ f w' = f (g ⊤)
  exact ⟨by rw [← map_inf, hinf], by rw [← map_sup, hsup]⟩

/-- **Consequence 6.8** (`Herr1973a-en.v3.tex`, pp. 17–18): For a finite-length modular lattice `M`
and any `n : ℕ` (including `n = 0`), the following are equivalent:
(i) `M` is `n`-distributive;
(ii) no irreducible projective geometry of dimension `n` (Krull dimension `n + 1`) admits an
     injective lattice homomorphism into `M`;
(iii) for every `x : Skeleton M`, every irreducible projective geometry component of `[x, x^*]`
      has Krull dimension `≤ n` (projective dimension `≤ n - 1` when `1 ≤ n`). -/
theorem isNDistributive_tfae (n : ℕ) :
    List.TFAE
      [ Order.IsNDistributive M n,
        ¬ ∃ (P : Type u) (G : Order.ProjectiveGeometry P)
          (_ : FiniteDimensionalOrder G.Subspace),
          G.IsIrreducible ∧ Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
            ∃ f : LatticeHom G.Subspace M, Function.Injective f,
        ∀ x : Skeleton M,
          let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
          let _ : IsAtomistic (Set.Icc x.val (skeletonStar M x.val)) := isAtomistic_Icc_star x.val
          let G := Order.ProjectiveGeometry.ofLattice (Set.Icc x.val (skeletonStar M x.val))
          ∀ c : Quotient G.collinearRel,
            Order.krullDim (Order.ProjectiveGeometry.Subspace (G.component c)) ≤ (n : ℕ) ] := by
  classical
  tfae_have 1 → 2 := fun hM ↦ not_exists_irreducible_projGeom_of_isNDistributive hM
  tfae_have 2 → 3 := by
    intro hno x _ _ G c; by_contra hlt
    let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
    let _ : FiniteDimensionalOrder (Set.Icc x.val (skeletonStar M x.val)) :=
      finiteDimensionalOrder_Icc_of_le (le_skeletonStar x.val)
    let _ : IsAtomistic (Set.Icc x.val (skeletonStar M x.val)) := isAtomistic_Icc_star x.val
    let I := Set.Icc x.val (skeletonStar M x.val); let Gc := G.component c
    let eI : I ≃o ∀ d : Quotient G.collinearRel,
        Order.ProjectiveGeometry.Subspace (G.component d) := skeletonFiberProdOrderIso x
    let ιc := piUpdateLatticeHom (fun d ↦ Order.ProjectiveGeometry.Subspace (G.component d)) c
    have hkrull_c : Order.krullDim Gc.Subspace ≤ Order.krullDim I :=
      (Order.krullDim_eq_of_orderIso eI).symm ▸
        Order.krullDim_le_of_strictMono ιc (piUpdateLatticeHom_strictMono _ c)
    let _ : FiniteDimensionalOrder Gc.Subspace :=
      Order.ProjectiveGeometry.Subspace.finiteDimensionalOrder_of_krullDim_ne_top fun htop ↦ by
        rw [htop] at hkrull_c
        exact Order.krullDim_ne_top_of_finiteDimensionalOrder (top_unique hkrull_c)
    have hrank_c : n + 1 ≤ PaperLib.Order.rank (⊤ : Gc.Subspace) :=
      le_rank_top_of_not_krullDim_le hlt
    obtain ⟨s, hs0, hs1⟩ :=
      PaperLib.IsUpperModularLattice.exists_covBy_series (bot_le : (⊥ : Gc.Subspace) ≤ ⊤)
    have hslen : s.length = PaperLib.Order.rank (⊤ : Gc.Subspace) := by
      have hcoe : (s.length : WithBot ℕ∞) =
          (PaperLib.Order.rank (⊤ : Gc.Subspace) : WithBot ℕ∞) := by
        rw [ModularLattice.krullDim_compositionSeries s hs0 hs1,
          Order.ProjectiveGeometry.Subspace.coe_rank_top Gc]
      exact_mod_cast WithBot.coe_injective hcoe
    have hsrank : ∀ (m : ℕ) (hm : m ≤ s.length),
        PaperLib.Order.rank (s ⟨m, Nat.lt_succ_of_le hm⟩) = m := by
      intro m; induction m with
      | zero => intro _; change PaperLib.Order.rank s.head = 0; rw [hs0, PaperLib.Order.rank_bot]
      | succ m ih =>
        intro hm
        have hst := (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp (s.step ⟨m, by omega⟩)).2
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hst; rwa [ih (by omega)] at hst
    let U : Gc.Subspace := s ⟨n + 1, Nat.lt_succ_of_le (hslen ▸ hrank_c)⟩
    have hUrank : PaperLib.Order.rank U = n + 1 := hsrank (n + 1) (hslen ▸ hrank_c)
    have hUne : U ≠ ⊥ := fun hbot ↦ by rw [hbot, PaperLib.Order.rank_bot] at hUrank; omega
    let G' := restrictProjGeom Gc U
    have hG'irr : G'.IsIrreducible :=
      restrictProjGeom_isIrreducible (Order.ProjectiveGeometry.isIrreducible_component G c) hUne
    let eU : G'.Subspace ≃o Set.Iic U := restrictProjGeomSubspaceOrderIso Gc U
    have hdimG' : Order.krullDim G'.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [Order.krullDim_eq_of_orderIso eU, ← Order.height_eq_krullDim_Iic,
        ← PaperLib.Order.coe_rank U, hUrank]; rfl
    let _ : FiniteDimensionalOrder G'.Subspace :=
      Order.ProjectiveGeometry.Subspace.finiteDimensionalOrder_of_krullDim_ne_top
        (hdimG' ▸ coe_nat_ne_top (n + 1))
    exact hno ⟨_, G', inferInstance, hG'irr, hdimG',
      (iccToAmbientLatticeHom x.val (skeletonStar M x.val)).comp
        ((orderIsoToLatticeHom eI.symm).comp (ιc.comp ((⟨⟨Subtype.val, fun _ _ ↦ rfl⟩,
          fun _ _ ↦ rfl⟩ : LatticeHom (Set.Iic U) _).comp (orderIsoToLatticeHom eU)))),
      Subtype.val_injective.comp (eI.symm.injective.comp
        ((piUpdateLatticeHom_injective _ c).comp (Subtype.val_injective.comp eU.injective)))⟩
  tfae_have 3 → 1 := by
    intro hcomp
    have hfib : ∀ x : Skeleton M,
        Order.IsNDistributive ((skeletonSystem M).carrier x) n := fun x ↦ by
      let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
      let _ : IsAtomistic (Set.Icc x.val (skeletonStar M x.val)) := isAtomistic_Icc_star x.val
      exact (skeletonSystemFiberOrderIso x).symm.isNDistributive_iff.mp
        ((skeletonFiberProdOrderIso x).symm.isNDistributive_iff.mp
          (Order.IsNDistributive.pi fun c ↦ Order.isNDistributive_of_krullDim_le (hcomp x c)))
    exact Order.IsNDistributive.of_surjective ((skeletonSystem M).isNDistributive_total hfib)
      (skeletonSumLatticeHom M) (skeletonSumLatticeHom_bijective M).surjective
  tfae_finish

/-- Equivalence between `Order.IsNDistributive M n` and absence of injective lattice homomorphisms
from dimension-`n` irreducible projective geometries into `M` (`n : ℕ`). -/
theorem isNDistributive_iff_not_exists_irreducible_projGeom (n : ℕ) :
    Order.IsNDistributive M n ↔
      ¬ ∃ (P : Type u) (G : Order.ProjectiveGeometry P)
        (_ : FiniteDimensionalOrder G.Subspace),
        G.IsIrreducible ∧ Order.krullDim G.Subspace = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
          ∃ f : LatticeHom G.Subspace M, Function.Injective f :=
  (isNDistributive_tfae (M := M) n).out 1 2

/-- Equivalence between `Order.IsNDistributive M n` and every irreducible projective geometry
component of `[x, x^*]` (`x : Skeleton M`) having Krull dimension `≤ n` (`n : ℕ`). -/
theorem isNDistributive_iff_skeleton_components_krullDim (n : ℕ) :
    Order.IsNDistributive M n ↔
      ∀ x : Skeleton M,
        let _ : Fact (x.val ≤ skeletonStar M x.val) := ⟨le_skeletonStar x.val⟩
        let _ : IsAtomistic (Set.Icc x.val (skeletonStar M x.val)) := isAtomistic_Icc_star x.val
        let G := Order.ProjectiveGeometry.ofLattice (Set.Icc x.val (skeletonStar M x.val))
        ∀ c : Quotient G.collinearRel,
          Order.krullDim (Order.ProjectiveGeometry.Subspace (G.component c)) ≤ (n : ℕ) :=
  (isNDistributive_tfae (M := M) n).out 1 3

private def m3ToBoolThree : ModularM (Fin 3) → Fin 3 → Bool
  | .bot => fun _ ↦ false
  | .atom i => Order.boolAtom i
  | .top => fun _ ↦ true

omit [Lattice M] [BoundedOrder M] [IsModularLattice M] [FiniteDimensionalOrder M] in
/-- Sharpness witness for Consequence 6.8: `Fin 3 → Bool` is `1`-distributive (`IsDistribLattice`),
yet the `1`-dimensional (Krull dimension `2`) irreducible projective geometry associated to the
diamond `ModularM (Fin 3)` order-embeds into `Fin 3 → Bool`. Thus `OrderEmbedding` cannot replace
injective `LatticeHom` in Consequence 6.8(ii). -/
theorem consequence6_8_orderEmbedding_counterexample :
    Order.IsNDistributive (Fin 3 → Bool) 1 ∧
      ∃ (P : Type) (G : Order.ProjectiveGeometry P) (_ : FiniteDimensionalOrder G.Subspace),
        G.IsIrreducible ∧ Order.krullDim G.Subspace = ((2 : ℕ) : WithBot ℕ∞) ∧
          Nonempty (G.Subspace ↪o (Fin 3 → Bool)) := by
  have _ : FiniteDimensionalOrder (ModularM (Fin 3)) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩,
       ne_top_of_le_ne_top (coe_nat_ne_top 2) (Order.krullDim_modularM_le_two (Fin 3))⟩
  have _ : WellFoundedLT (ModularM (Fin 3)) := Order.wellFoundedLT_of_finiteDimensionalOrder
  have _ : WellFoundedGT (ModularM (Fin 3)) := Order.wellFoundedGT_of_finiteDimensionalOrder
  have _ : IsAtomistic (ModularM (Fin 3)) :=
    (Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder (L := ModularM (Fin 3))).mpr
      ⟨fun | .bot => ⟨⊤, isCompl_bot_top⟩ | .top => ⟨⊥, isCompl_top_bot⟩
           | .atom i => let j : Fin 3 := ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
             have hij : i ≠ j := fun h ↦ by fin_cases i <;> simp [j] at h
             ⟨.atom j, ⟨by rw [disjoint_iff]; exact ModularM.atom_inf_atom_of_ne hij,
               by rw [codisjoint_iff]; exact ModularM.atom_sup_atom_of_ne hij⟩⟩⟩
  have hrel : ∀ x y : ModularM (Fin 3), m3ToBoolThree x ≤ m3ToBoolThree y ↔ x ≤ y := fun x y ↦ by
    rw [ModularM.le_def]; rcases x with _ | i | _ <;> rcases y with _ | j | _
    all_goals try exact ⟨fun _ ↦ Or.inl rfl, fun _ _ ↦ Bool.false_le _⟩
    all_goals try exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ _ ↦ Bool.le_true _⟩
    · exact ⟨fun h ↦ absurd (h i) (by simp [m3ToBoolThree]), by rintro (h | h | h) <;> cases h⟩
    · simp only [m3ToBoolThree, reduceCtorEq, false_or, ModularM.atom.injEq]
      refine ⟨fun h ↦ by_contra fun hij ↦ ?_, fun h ↦ h ▸ le_rfl⟩
      exact Bool.noConfusion (le_antisymm (by simpa [Order.boolAtom_apply, hij] using h i)
        (Bool.false_le true))
    · exact ⟨fun h ↦ absurd (h 0) (by simp [m3ToBoolThree]), by rintro (h | h | h) <;> cases h⟩
    · let k : Fin 3 := ⟨(j.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hkj : k ≠ j := fun h' ↦ by fin_cases j <;> simp [k] at h'
      refine ⟨fun h ↦ absurd (h k) ?_, by rintro (h | h | h) <;> cases h⟩
      simp [m3ToBoolThree, Order.boolAtom_apply, hkj]
  let φ : ModularM (Fin 3) ↪o (Fin 3 → Bool) :=
    { toFun := m3ToBoolThree, map_rel_iff' := fun {x y} ↦ hrel x y
      inj' := fun x y h ↦ le_antisymm ((hrel x y).mp h.le) ((hrel y x).mp h.ge) }
  let G := Order.ProjectiveGeometry.ofLattice (ModularM (Fin 3))
  let _ : FiniteDimensionalOrder G.Subspace :=
    Order.ProjectiveGeometry.finiteDimensionalOrder_subspace_ofLattice
  let e : G.Subspace ≃o ModularM (Fin 3) := Order.ProjectiveGeometry.subspaceOrderIso.symm
  have hdim : Order.krullDim G.Subspace = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [Order.krullDim_eq_of_orderIso e]; refine le_antisymm (Order.krullDim_modularM_le_two _) ?_
    let s : LTSeries (ModularM (Fin 3)) := ⟨2, ![.bot, .atom 0, .top], fun i ↦ by
      fin_cases i
      · exact lt_of_le_of_ne (ModularM.le_def.mpr (Or.inl rfl)) (by decide)
      · exact lt_of_le_of_ne (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) (by decide)⟩
    simpa [s] using Order.LTSeries.length_le_krullDim s
  exact ⟨(Order.isNDistributive_one_iff (Fin 3 → Bool)).mpr inferInstance, _, G, inferInstance,
    Order.IsSimpleLattice.isIrreducible_ofLattice.mp ModularM.isSimpleLattice_fin_three, hdim,
    ⟨e.toOrderEmbedding.trans φ⟩⟩

end Consequence6_8

end Papers.arxiv_2409_10738
