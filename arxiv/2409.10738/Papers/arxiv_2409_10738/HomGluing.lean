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

public import Papers.arxiv_2409_10738.GluedSumProperties
public import Papers.arxiv_2409_10738.ConnectedSystem
public import PaperLib.Order.Lattice.ZeroOneCongruence
public import PaperLib.Order.Lattice.SemimodularLattice.Basic

import Mathlib.Tactic.FinCases

/-!
# Section 5: $S$-Gluing of Homomorphisms, Modularity Addendum, and Simple-Sum Repair

Formalizes Section 5 of Christian Herrmann, *S-Glued sums of lattices* (`arXiv:2409.10738`,
translated by Dale R. Worley), with the counterexample and sharp repair for Corollary 5.3, under
standard Lean axioms (`overlap_eq`, `glueHom`, `bot_sup_eq_of_isModularLattice`,
`top_inf_eq_of_isModularLattice`, `glueHomOfModular`, `corollary_5_3_counterexample`,
`isSimpleLattice_total_of_nontrivial_inter`, `isSimpleLattice_total_bool_iff`, `sublatticeHom`,
`sublattice_total_of_sublattice`, `sublatticeOrderIsoTotal`, `SConnectedSystem.glueHom`,
`LocallySConnectedSystem.glueHom`).

## Source correspondence & notes
- `Herr1973a-en.v3.tex`, Section 5 (pp. 13–15): Theorem 5.1, Addendum 5.2, Corollaries 5.3–5.5.
- Corollary 5.3 fails on single-element covering overlaps (`corollary_5_3_counterexample`) and
  holds under `(sys.carrier x ∩ sys.carrier y).Nontrivial` for all `x ⋖ y`.
-/

public section

namespace Papers.arxiv_2409_10738

private def orderIsoToLatticeHom {A B : Type*} [Lattice A] [Lattice B] (e : A ≃o B) :
    LatticeHom A B := ⟨⟨e, e.map_sup⟩, e.map_inf⟩

private lemma finiteDimensionalOrder_of_finite {α : Type*} [Preorder α] [Nonempty α] [Finite α] :
    FiniteDimensionalOrder α :=
  have _ := Fintype.ofFinite α
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
      (lt_of_le_of_lt (Order.krullDim_lt_coe_iff.mpr LTSeries.length_lt_card).le
        (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (Fintype.card α)))).ne⟩

private lemma finiteDimensionalOrder_of_orderIso {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) [FiniteDimensionalOrder A] : FiniteDimensionalOrder B := by
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top, ← Order.krullDim_eq_of_orderIso e]
  exact Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp ‹_›

private def latticeConComap {A B : Type*} [Lattice A] [Lattice B] (f : LatticeHom A B)
    (c : LatticeCon B) : LatticeCon A where
  r x y := c (f x) (f y)
  iseqv := ⟨fun x ↦ c.refl (f x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  inf h₁ h₂ := by rw [map_inf f, map_inf f]; exact c.inf h₁ h₂
  sup h₁ h₂ := by rw [map_sup f, map_sup f]; exact c.sup h₁ h₂

private lemma isSimpleLattice_of_orderIso {A B : Type*} [Lattice A] [Lattice B] (e : A ≃o B)
    (hA : IsSimpleLattice A) : IsSimpleLattice B := fun c ↦
  (hA (latticeConComap (orderIsoToLatticeHom e) c)).imp
    (fun hc ↦ LatticeCon.ext fun x y ↦ ⟨fun h ↦ by
      have h' : (latticeConComap (orderIsoToLatticeHom e) c) (e.symm x) (e.symm y) := by
        change c (e (e.symm x)) (e (e.symm y)); simpa using h
      rw [hc] at h'; simpa using congrArg e h', fun h ↦ h ▸ c.refl x⟩)
    (fun hc ↦ LatticeCon.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      have h' := (LatticeCon.ext_iff.mp hc (e.symm x) (e.symm y)).mpr trivial
      change c (e (e.symm x)) (e (e.symm y)) at h'; simpa using h'⟩)

open scoped SGluedSystem
namespace SGluedSystem
variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

private lemma ofFiber_sub (x : S) (a : sys.carrier x) :
    (⟨(sys.ofFiber x a).1, sys.ofFiber_mem x a⟩ : sys.carrier x) = a :=
  Subtype.ext (sys.ofFiber_coe x a)
private lemma ofFiber_val {x : S} {a : sys.Total} (ha : a.1 ∈ sys.carrier x) :
    sys.ofFiber x ⟨a.1, ha⟩ = a := Subtype.ext (sys.ofFiber_coe x _)
private lemma botTotal_mem (x : S) : (sys.botTotal x).1 ∈ sys.carrier x :=
  sys.botTotal_coe x ▸ sys.fiberBot_mem x
private lemma topTotal_mem (x : S) : (sys.topTotal x).1 ∈ sys.carrier x :=
  sys.topTotal_coe x ▸ sys.fiberTop_mem x
private lemma botTotal_sub (x : S) :
    (⟨(sys.botTotal x).1, sys.botTotal_mem x⟩ : sys.carrier x) = ⊥ :=
  Subtype.ext (by rw [sys.botTotal_coe, sys.fiberBot_def])
private lemma topTotal_sub (x : S) :
    (⟨(sys.topTotal x).1, sys.topTotal_mem x⟩ : sys.carrier x) = ⊤ :=
  Subtype.ext (by rw [sys.topTotal_coe, sys.fiberTop_def])

/-- Canonical lattice embedding `sys.carrier x → sys.Total` of each fiber into `sys.Total`. -/
noncomputable def ofFiberLatticeHom [FiniteDimensionalOrder S]
    [∀ s : S, FiniteDimensionalOrder (sys.carrier s)] (x : S) :
    LatticeHom (sys.carrier x) sys.Total where
  toFun := sys.ofFiber x
  map_sup' a b := by
    rw [sys.sup_eq_supTotal_of_mem x (sys.ofFiber_mem x a) (sys.ofFiber_mem x b)]
    exact Subtype.ext (by rw [ofFiber_coe, supTotal_coe, fiberSup_def, ofFiber_sub, ofFiber_sub])
  map_inf' a b := by
    rw [sys.inf_eq_infTotal_of_mem x (sys.ofFiber_mem x a) (sys.ofFiber_mem x b)]
    exact Subtype.ext (by rw [ofFiber_coe, infTotal_coe, fiberInf_def, ofFiber_sub, ofFiber_sub])

/-- Application formula for `ofFiberLatticeHom`. -/
@[simp] lemma ofFiberLatticeHom_apply [FiniteDimensionalOrder S]
    [∀ s : S, FiniteDimensionalOrder (sys.carrier s)] (x : S) (a : sys.carrier x) :
    sys.ofFiberLatticeHom x a = sys.ofFiber x a := by rfl

/-- `ofFiberLatticeHom x` is injective for every `x : S`. -/
lemma ofFiberLatticeHom_injective [FiniteDimensionalOrder S]
    [∀ s : S, FiniteDimensionalOrder (sys.carrier s)] (x : S) :
    Function.Injective (sys.ofFiberLatticeHom x) := sys.ofFiber_injective x

section Theorem51
variable {L' : Type*} [Lattice L'] [FiniteDimensionalOrder S]
  (φ : ∀ x : S, LatticeHom (sys.carrier x) L')
  (hcov : ∀ ⦃x y : S⦄, x ⋖ y → ∀ (a : α) (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y),
    φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩)
include hcov

/-- **Theorem 5.1 (overlap agreement, without `(*)`)**: fiber homomorphisms agreeing on
covering overlaps $L_x \cap L_y$ ($x \prec y$) agree on all overlaps $L_x \cap L_y$. -/
theorem overlap_eq {x y : S} {a : α} (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y) :
    φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩ := by
  have hle : ∀ {u v : S}, u ≤ v → ∀ (hau : a ∈ sys.carrier u) (hav : a ∈ sys.carrier v),
      φ u ⟨a, hau⟩ = φ v ⟨a, hav⟩ := fun {u v} huv hau hav ↦
    covBy_induction_right (P := fun w ↦ ∀ haw : a ∈ sys.carrier w, φ u ⟨a, hau⟩ = φ w ⟨a, haw⟩)
      (fun _ ↦ rfl) (fun u' v' hxu' huv' _ ih hav' ↦
        let hau' := sys.inter_subset_of_le_of_le hxu' huv'.le ⟨hau, hav'⟩
        (ih hau').trans (hcov huv' a hau' hav')) huv hav
  have hasup : a ∈ sys.carrier (x ⊔ y) := (sys.glued_inter_subset x y ⟨hax, hay⟩).2
  exact (hle le_sup_left hax hasup).trans (hle le_sup_right hay hasup).symm

omit [FiniteDimensionalOrder S] hcov in
private noncomputable def glueFun (a : sys.Total) : L' :=
  let hx := sys.exists_mem_carrier a; φ hx.choose ⟨a.1, hx.choose_spec⟩

private lemma glueFun_eq {x : S} {a : sys.Total} (hax : a.1 ∈ sys.carrier x) :
    sys.glueFun φ a = φ x ⟨a.1, hax⟩ := sys.overlap_eq φ hcov _ hax

private lemma glueFun_supTotal (x : S) {a b : sys.Total}
    (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x) :
    sys.glueFun φ (sys.supTotal x ha hb) = sys.glueFun φ a ⊔ sys.glueFun φ b := by
  have hm := sys.supTotal_coe x ha hb ▸ sys.fiberSup_mem x ha hb
  rw [sys.glueFun_eq φ hcov hm, show (⟨(sys.supTotal x ha hb).1, hm⟩ : sys.carrier x) =
      ⟨a.1, ha⟩ ⊔ ⟨b.1, hb⟩ from Subtype.ext (by rw [supTotal_coe, fiberSup_def]),
    map_sup, ← sys.glueFun_eq φ hcov ha, ← sys.glueFun_eq φ hcov hb]

private lemma glueFun_infTotal (x : S) {a b : sys.Total}
    (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x) :
    sys.glueFun φ (sys.infTotal x ha hb) = sys.glueFun φ a ⊓ sys.glueFun φ b := by
  have hm := sys.infTotal_coe x ha hb ▸ sys.fiberInf_mem x ha hb
  rw [sys.glueFun_eq φ hcov hm, show (⟨(sys.infTotal x ha hb).1, hm⟩ : sys.carrier x) =
      ⟨a.1, ha⟩ ⊓ ⟨b.1, hb⟩ from Subtype.ext (by rw [infTotal_coe, fiberInf_def]),
    map_inf, ← sys.glueFun_eq φ hcov ha, ← sys.glueFun_eq φ hcov hb]

private lemma glueFun_sup_botTotal [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    {x y : S} (hxy : x ≤ y) {a : sys.Total} (hax : a.1 ∈ sys.carrier x) :
    sys.glueFun φ (a ⊔ sys.botTotal y) = sys.glueFun φ a ⊔ sys.glueFun φ (sys.botTotal y) := by
  refine covBy_induction_right (P := fun v ↦
      sys.glueFun φ (a ⊔ sys.botTotal v) = sys.glueFun φ a ⊔ sys.glueFun φ (sys.botTotal v))
    (by rw [sys.sup_eq_supTotal_of_mem x hax (sys.botTotal_mem x), sys.glueFun_supTotal φ hcov x])
    (fun u v _ huv _ ih ↦ ?_) hxy
  obtain ⟨d, hdu, hd⟩ := sys.exists_isLUB_botTotal_of_le hfin ‹x ≤ u› hax
  obtain ⟨⟨h0v_u, _⟩, _⟩ := sys.inter_eq_Icc huv.le (sys.glued_covBy_nonempty u v huv)
  have h0v : (sys.botTotal v).1 ∈ sys.carrier u := sys.botTotal_coe v ▸ h0v_u
  have h0_le : sys.glueFun φ (sys.botTotal u) ≤ sys.glueFun φ (sys.botTotal v) := by
    rw [sys.glueFun_eq φ hcov (sys.botTotal_mem u), sys.glueFun_eq φ hcov h0v, sys.botTotal_sub]
    exact OrderHomClass.mono (φ u) bot_le
  rw [show a ⊔ sys.botTotal v = (a ⊔ sys.botTotal u) ⊔ sys.botTotal v by
      rw [sup_assoc, sup_eq_right.mpr (sys.botTotal_mono huv.le)],
    sys.sup_eq_supTotal_of_mem u (isLUB_pair.unique hd ▸ hdu) h0v, sys.glueFun_supTotal φ hcov u,
    ih, sup_assoc, sup_eq_right.mpr h0_le]

private lemma glueFun_inf_topTotal [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    {x y : S} (hxy : x ≤ y) {b : sys.Total} (hby : b.1 ∈ sys.carrier y) :
    sys.glueFun φ (b ⊓ sys.topTotal x) = sys.glueFun φ b ⊓ sys.glueFun φ (sys.topTotal x) := by
  refine covBy_induction_left (P := fun u ↦
      sys.glueFun φ (b ⊓ sys.topTotal u) = sys.glueFun φ b ⊓ sys.glueFun φ (sys.topTotal u))
    (by rw [sys.inf_eq_infTotal_of_mem y hby (sys.topTotal_mem y), sys.glueFun_infTotal φ hcov y])
    (fun u v _ huv _ ih ↦ ?_) hxy
  obtain ⟨d, hdv, hd⟩ := sys.exists_isGLB_topTotal_of_le hfin ‹v ≤ y› hby
  obtain ⟨_, ⟨_, h1u_v⟩, _⟩ := sys.inter_eq_Icc huv.le (sys.glued_covBy_nonempty u v huv)
  have h1u : (sys.topTotal u).1 ∈ sys.carrier v := sys.topTotal_coe u ▸ h1u_v
  have h1_le : sys.glueFun φ (sys.topTotal u) ≤ sys.glueFun φ (sys.topTotal v) := by
    rw [sys.glueFun_eq φ hcov h1u, sys.glueFun_eq φ hcov (sys.topTotal_mem v), sys.topTotal_sub]
    exact OrderHomClass.mono (φ v) le_top
  rw [show b ⊓ sys.topTotal u = (b ⊓ sys.topTotal v) ⊓ sys.topTotal u by
      rw [inf_assoc, inf_eq_right.mpr (sys.topTotal_mono huv.le)],
    sys.inf_eq_infTotal_of_mem v (isGLB_pair.unique hd ▸ hdv) h1u, sys.glueFun_infTotal φ hcov v,
    ih, inf_assoc, inf_eq_right.mpr h1_le]

variable [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
  (hbot : ∀ x y : S, φ x ⊥ ⊔ φ y ⊥ = φ (x ⊔ y) ⊥)
  (htop : ∀ x y : S, φ x ⊤ ⊓ φ y ⊤ = φ (x ⊓ y) ⊤)
include hbot htop

/-- **Theorem 5.1**: Given lattice homomorphisms $\phi_x : L_x \to L'$ ($x \in S$) agreeing on
covering overlaps and satisfying $(*)$, `glueHom` is the unique homomorphism extending $\phi_x$. -/
noncomputable def glueHom : LatticeHom sys.Total L' where
  toFun := sys.glueFun φ
  map_sup' a b := by
    obtain ⟨x, hax⟩ := sys.exists_mem_carrier a; obtain ⟨y, hby⟩ := sys.exists_mem_carrier b
    obtain ⟨_, _, hsup⟩ := sys.sup_eq_sup_botTotal hax hby
    rw [hsup, sys.glueFun_supTotal φ hcov (x ⊔ y), sys.glueFun_sup_botTotal φ hcov le_sup_left hax,
      sys.glueFun_sup_botTotal φ hcov le_sup_right hby,
      sys.glueFun_eq φ hcov (sys.botTotal_mem (x ⊔ y)), sys.botTotal_sub, ← hbot x y,
      show (sys.glueFun φ a ⊔ (φ x ⊥ ⊔ φ y ⊥)) ⊔ (sys.glueFun φ b ⊔ (φ x ⊥ ⊔ φ y ⊥)) =
        (sys.glueFun φ a ⊔ sys.glueFun φ b) ⊔ (φ x ⊥ ⊔ φ y ⊥) by ac_rfl]
    exact sup_eq_left.mpr (sup_le
      ((sys.glueFun_eq φ hcov hax ▸ OrderHomClass.mono (φ x) bot_le).trans le_sup_left)
      ((sys.glueFun_eq φ hcov hby ▸ OrderHomClass.mono (φ y) bot_le).trans le_sup_right))
  map_inf' a b := by
    obtain ⟨x, hax⟩ := sys.exists_mem_carrier a; obtain ⟨y, hby⟩ := sys.exists_mem_carrier b
    obtain ⟨_, _, hinf⟩ := sys.inf_eq_inf_topTotal hax hby
    rw [hinf, sys.glueFun_infTotal φ hcov (x ⊓ y), sys.glueFun_inf_topTotal φ hcov inf_le_left hax,
      sys.glueFun_inf_topTotal φ hcov inf_le_right hby,
      sys.glueFun_eq φ hcov (sys.topTotal_mem (x ⊓ y)), sys.topTotal_sub, ← htop x y,
      show (sys.glueFun φ a ⊓ (φ x ⊤ ⊓ φ y ⊤)) ⊓ (sys.glueFun φ b ⊓ (φ x ⊤ ⊓ φ y ⊤)) =
        (sys.glueFun φ a ⊓ sys.glueFun φ b) ⊓ (φ x ⊤ ⊓ φ y ⊤) by ac_rfl]
    exact inf_eq_left.mpr (le_inf
      (inf_le_left.trans (sys.glueFun_eq φ hcov hax ▸ OrderHomClass.mono (φ x) le_top))
      (inf_le_right.trans (sys.glueFun_eq φ hcov hby ▸ OrderHomClass.mono (φ y) le_top)))

/-- Evaluation of `glueHom` on an embedded fiber element `sys.ofFiber x a`. -/
@[simp] theorem glueHom_ofFiber (x : S) (a : sys.carrier x) :
    sys.glueHom φ hcov hbot htop (sys.ofFiber x a) = φ x a := by
  change sys.glueFun φ (sys.ofFiber x a) = φ x a
  rw [sys.glueFun_eq φ hcov (sys.ofFiber_mem x a), sys.ofFiber_sub]

/-- Evaluation of `glueHom` on `sys.mkTotal x ha`. -/
@[simp] lemma glueHom_mkTotal (x : S) {a : α} (ha : a ∈ sys.carrier x) :
    sys.glueHom φ hcov hbot htop (sys.mkTotal x ha) = φ x ⟨a, ha⟩ := by
  rw [← sys.ofFiber_def x ⟨a, ha⟩, sys.glueHom_ofFiber]

/-- Uniqueness of the glued lattice homomorphism `sys.glueHom`. -/
theorem eq_glueHom (ψ : LatticeHom sys.Total L')
    (hψ : ∀ (x : S) (a : sys.carrier x), ψ (sys.ofFiber x a) = φ x a) :
    ψ = sys.glueHom φ hcov hbot htop := by
  ext a; obtain ⟨x, hax⟩ := sys.exists_mem_carrier a
  rw [← sys.ofFiber_val hax, hψ x ⟨a.1, hax⟩, sys.glueHom_ofFiber]

/-- **Theorem 5.1 (injectivity)**: if every $\phi_x$ is injective, `sys.glueHom` is injective. -/
theorem glueHom_injective (hinj : ∀ x : S, Function.Injective (φ x)) :
    Function.Injective (sys.glueHom φ hcov hbot htop) := by
  let g := sys.glueHom φ hcov hbot htop
  have hcov_lt : ∀ {u v : sys.Total}, u ⋖ v → g u < g v := fun {u v} huv ↦ by
    obtain ⟨x, hc⟩ := sys.covBy_total_iff.mp huv
    have hux := sys.fiberCovBy_mem_left hc; have hvx := sys.fiberCovBy_mem_right hc
    have hlt := (sys.subtype_covBy_of_fiberCovBy hc hux hvx).lt
    rw [← sys.ofFiber_val hux, ← sys.ofFiber_val hvx]; simp only [g, sys.glueHom_ofFiber]
    exact (OrderHomClass.mono (φ x) hlt.le).lt_of_ne fun heq ↦ hlt.ne (hinj x heq)
  have hstrict : StrictMono g := fun u v huv ↦ by
    have _ : WellFoundedLT sys.Total := sys.wellFoundedLT_total hfin
    obtain ⟨w, huw, hwv⟩ := _root_.exists_covBy_le_of_lt huv
    exact (hcov_lt huw).trans_le (OrderHomClass.mono g hwv)
  have hle : ∀ u v : sys.Total, g u = g v → u = u ⊔ v := fun u v heq ↦ by_contra fun h ↦ by
    have hlt := hstrict (le_sup_left.lt_of_ne h); rw [map_sup g, heq, sup_idem] at hlt
    exact lt_irrefl _ hlt
  intro a b hab; exact (hle a b hab).trans ((hle b a hab.symm).trans (by rw [sup_comm])).symm

/-- Injectivity equivalence for `sys.glueHom`. -/
theorem glueHom_injective_iff :
    Function.Injective (sys.glueHom φ hcov hbot htop) ↔ ∀ x : S, Function.Injective (φ x) :=
  ⟨fun h x a b hab ↦ sys.ofFiber_injective x (h (by simpa [sys.glueHom_ofFiber] using hab)),
    sys.glueHom_injective φ hcov hbot htop⟩

end Theorem51

section Addendum52
variable {L' : Type*} [Lattice L']

private lemma toNat_len_add [IsUpperModularLattice S] [FiniteDimensionalOrder S]
    {u v w : S} (huv : u ≤ v) (hvw : v ≤ w) : (Order.intervalLength u w).toNat =
      (Order.intervalLength u v).toNat + (Order.intervalLength v w).toNat := by
  have h := PaperLib.IsUpperModularLattice.intervalLength_eq_add huv hvw
  rw [← ENat.natCast_toNat (PaperLib.IsUpperModularLattice.intervalLength_lt_top u w).ne,
    ← ENat.natCast_toNat (PaperLib.IsUpperModularLattice.intervalLength_lt_top u v).ne,
    ← ENat.natCast_toNat (PaperLib.IsUpperModularLattice.intervalLength_lt_top v w).ne] at h
  exact_mod_cast h

private lemma one_le_toNat_len [IsUpperModularLattice S] [FiniteDimensionalOrder S]
    {u v : S} (huv : u < v) : 1 ≤ (Order.intervalLength u v).toNat := by
  obtain ⟨w, huw, hwv⟩ := exists_covBy_le_of_lt huv; have _ := toNat_len_add huw.le hwv
  have h1 : (Order.intervalLength u w).toNat = 1 := by
    simp [(PaperLib.IsUpperModularLattice.covBy_iff_intervalLength_eq_one.mp huw).2]
  omega

private lemma toNat_len_eq_one_iff [IsUpperModularLattice S] [FiniteDimensionalOrder S]
    {u v : S} (huv : u ≤ v) : (Order.intervalLength u v).toNat = 1 ↔ u ⋖ v := by
  rw [PaperLib.IsUpperModularLattice.covBy_iff_intervalLength_eq_one]
  refine ⟨fun h ↦ ⟨huv, ?_⟩, fun ⟨_, h⟩ ↦ by simp [h]⟩
  rw [← ENat.natCast_toNat (PaperLib.IsUpperModularLattice.intervalLength_lt_top u v).ne, h,
    Nat.cast_one]

private lemma bot_le_bot_of_le [FiniteDimensionalOrder S]
    (φ : ∀ x : S, LatticeHom (sys.carrier x) L')
    (hcov : ∀ ⦃x y : S⦄, x ⋖ y → ∀ (a : α) (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y),
      φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩) {x y : S} (hxy : x ≤ y) : φ x ⊥ ≤ φ y ⊥ := by
  refine covBy_induction_right (P := fun z ↦ φ x ⊥ ≤ φ z ⊥) le_rfl (fun u v _ huv _ ih ↦ ?_) hxy
  obtain ⟨⟨h0v_u, _⟩, _⟩ := sys.inter_eq_Icc huv.le (sys.glued_covBy_nonempty u v huv)
  have h0 : (⊥ : sys.carrier v) = ⟨sys.fiberBot v, sys.fiberBot_mem v⟩ :=
    Subtype.ext (sys.fiberBot_def v).symm
  exact ih.trans ((h0 ▸ (hcov huv (sys.fiberBot v) h0v_u (sys.fiberBot_mem v)).symm) ▸
    OrderHomClass.mono (φ u) bot_le)

/-- **Addendum 5.2 (join-of-bottoms half of `(*)`)**: if $S$ is modular finite-length and
$\phi_x : L_x \to L'$ agrees on covering overlaps, then
$\phi_x(0_x) \sqcup \phi_y(0_y) = \phi_{x \vee y}(0_{x \vee y})$. -/
theorem bot_sup_eq_of_isModularLattice [IsModularLattice S] [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (φ : ∀ x : S, LatticeHom (sys.carrier x) L')
    (hcov : ∀ ⦃x y : S⦄, x ⋖ y → ∀ (a : α) (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y),
      φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩) (x y : S) : φ x ⊥ ⊔ φ y ⊥ = φ (x ⊔ y) ⊥ := by
  suffices hmain : ∀ n : ℕ, ∀ u v : S, (Order.intervalLength (u ⊓ v) (u ⊔ v)).toNat = n →
      φ u ⊥ ⊔ φ v ⊥ = φ (u ⊔ v) ⊥ from hmain _ x y rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro u v hlen
  by_cases huv : u ≤ v
  · rw [sup_eq_right.mpr huv]; exact sup_eq_right.mpr (sys.bot_le_bot_of_le φ hcov huv)
  by_cases hvu : v ≤ u
  · rw [sup_eq_left.mpr hvu]; exact sup_eq_left.mpr (sys.bot_le_bot_of_le φ hcov hvu)
  have hu_inf : u ⊓ v < u := inf_le_left.lt_of_ne (fun h ↦ huv (inf_eq_left.mp h))
  have hv_inf : u ⊓ v < v := inf_le_right.lt_of_ne (fun h ↦ hvu (inf_eq_right.mp h))
  have hu_sup : u < u ⊔ v := le_sup_left.lt_of_ne (fun h ↦ hvu (sup_eq_left.mp h.symm))
  have hv_sup : v < u ⊔ v := le_sup_right.lt_of_ne (fun h ↦ huv (sup_eq_right.mp h.symm))
  have _ := toNat_len_add hu_inf.le hu_sup.le; have _ := toNat_len_add hv_inf.le hv_sup.le
  have _ := one_le_toNat_len hu_inf; have _ := one_le_toNat_len hu_sup
  have _ := one_le_toNat_len hv_inf; have _ := one_le_toNat_len hv_sup
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
  · have hcu : u ⊓ v ⋖ u := (toNat_len_eq_one_iff hu_inf.le).mp (by omega)
    have hcv : u ⊓ v ⋖ v := (toNat_len_eq_one_iff hv_inf.le).mp (by omega)
    obtain ⟨⟨h0u, _⟩, _⟩ := sys.inter_eq_Icc hcu.le (sys.glued_covBy_nonempty _ _ hcu)
    obtain ⟨⟨h0v, _⟩, _⟩ := sys.inter_eq_Icc hcv.le (sys.glued_covBy_nonempty _ _ hcv)
    have hsup : sys.supTotal (u ⊓ v) (sys.botTotal_coe u ▸ h0u) (sys.botTotal_coe v ▸ h0v) =
        sys.botTotal (u ⊔ v) := by
      rw [← sys.sup_eq_supTotal_of_mem, sys.botTotal_sup_botTotal]
    have h0s : sys.fiberBot (u ⊔ v) ∈ sys.carrier (u ⊓ v) := by
      rw [← sys.botTotal_coe (u ⊔ v), ← hsup, supTotal_coe]; exact sys.fiberSup_mem _ _ _
    have hfib : (⟨sys.fiberBot u, h0u⟩ ⊔ ⟨sys.fiberBot v, h0v⟩ : sys.carrier (u ⊓ v)) =
        ⟨sys.fiberBot (u ⊔ v), h0s⟩ := Subtype.ext <| by
      simpa [supTotal_coe, fiberSup_def, botTotal_coe] using congrArg Subtype.val hsup
    have hb : ∀ s : S, (⊥ : sys.carrier s) = ⟨sys.fiberBot s, sys.fiberBot_mem s⟩ :=
      fun s ↦ Subtype.ext (sys.fiberBot_def s).symm
    rw [hb u, hb v, hb (u ⊔ v), sys.overlap_eq φ hcov (sys.fiberBot_mem u) h0u,
      sys.overlap_eq φ hcov (sys.fiberBot_mem v) h0v, ← map_sup, hfib]
    exact sys.overlap_eq φ hcov h0s (sys.fiberBot_mem (u ⊔ v))
  · have hsplit : ∀ {p q : S}, (Order.intervalLength (p ⊓ q) (p ⊔ q)).toNat = n →
        p ⊓ q < q → ¬ p ⊓ q ⋖ q → φ p ⊥ ⊔ φ q ⊥ = φ (p ⊔ q) ⊥ := fun
        {p q} hpq_len hpq_lt hncov ↦ by
      obtain ⟨z, hpq_z, hzq⟩ : ∃ z : S, p ⊓ q < z ∧ z < q :=
        by_contra fun hno ↦ hncov ⟨hpq_lt, fun c hc1 hc2 ↦ hno ⟨c, hc1, hc2⟩⟩
      have hpz_inf : p ⊓ z = p ⊓ q :=
        le_antisymm (inf_le_inf_left p hzq.le) (le_inf inf_le_left hpq_z.le)
      have hpz_lt : p ⊔ z < p ⊔ q := (sup_le_sup_left hzq.le p).lt_of_ne fun heq ↦ hzq.ne <|
        le_antisymm hzq.le (by rw [← inf_eq_right.mpr (le_sup_right : q ≤ p ⊔ q), ← heq,
          sup_comm p z, sup_inf_assoc_of_le p hzq.le, sup_eq_left.mpr hpq_z.le])
      have hlen1 : (Order.intervalLength (p ⊓ z) (p ⊔ z)).toNat < n := by
        have _ := toNat_len_add (hpz_inf ▸ (inf_le_sup : p ⊓ z ≤ p ⊔ z)) hpz_lt.le
        have _ := one_le_toNat_len hpz_lt; rw [hpz_inf]; omega
      have hpzq_inf : (p ⊔ z) ⊓ q = z := by
        rw [sup_comm, sup_inf_assoc_of_le p hzq.le, sup_eq_left.mpr hpq_z.le]
      have hpzq_sup : (p ⊔ z) ⊔ q = p ⊔ q := by rw [sup_assoc, sup_eq_right.mpr hzq.le]
      have hlen2 : (Order.intervalLength ((p ⊔ z) ⊓ q) ((p ⊔ z) ⊔ q)).toNat < n := by
        have _ := toNat_len_add hpq_z.le (hzq.le.trans (le_sup_right : q ≤ p ⊔ q))
        have _ := one_le_toNat_len hpq_z; rw [hpzq_inf, hpzq_sup]; omega
      rw [← sup_eq_right.mpr (sys.bot_le_bot_of_le φ hcov hzq.le), ← sup_assoc,
        ih _ hlen1 p z rfl, ← hpzq_sup, ih _ hlen2 (p ⊔ z) q rfl]
    by_cases hcv : u ⊓ v ⋖ v
    · have hcu_not : ¬ u ⊓ v ⋖ u := fun hcu ↦ by
        have _ := (toNat_len_eq_one_iff hu_inf.le).mpr hcu
        have _ := (toNat_len_eq_one_iff hu_sup.le).mpr (covBy_sup_of_inf_covBy_right hcv); omega
      rw [sup_comm (φ u ⊥), sup_comm u v]
      exact hsplit (by rw [inf_comm, sup_comm, hlen]) (inf_comm u v ▸ hu_inf)
        (inf_comm u v ▸ hcu_not)
    · exact hsplit hlen hv_inf hcv

private noncomputable def dualFiberOrderIso (s : Sᵒᵈ) :
    sys.dual.carrier s ≃o (sys.carrier (OrderDual.ofDual s))ᵒᵈ where
  toFun p := OrderDual.toDual ⟨p.1, (sys.dual_carrier s) ▸ p.2⟩
  invFun q := ⟨(OrderDual.ofDual q).1, (sys.dual_carrier s).symm ▸ (OrderDual.ofDual q).2⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := rfl
  map_rel_iff' {p q} := by
    let p' : sys.carrier (OrderDual.ofDual s) := ⟨p.1, (sys.dual_carrier s) ▸ p.2⟩
    let q' : sys.carrier (OrderDual.ofDual s) := ⟨q.1, (sys.dual_carrier s) ▸ q.2⟩
    change OrderDual.toDual p' ≤ OrderDual.toDual q' ↔ p ≤ q
    have h1 := (sys.dual_fiberLe_iff s (a := p.1) (b := q.1)).symm
    exact ⟨fun h ↦ sys.dual.subtype_le_of_fiberLe (h1.mp
        (sys.fiberLe_of_subtype_le _ _ (OrderDual.toDual_le_toDual.mp h))) p.2 q.2,
      fun h ↦ OrderDual.toDual_le_toDual.mpr (sys.subtype_le_of_fiberLe
        (h1.mpr (sys.dual.fiberLe_of_subtype_le p.2 q.2 h)) _ _)⟩

private noncomputable def dualFiberHom (φ : ∀ x : S, LatticeHom (sys.carrier x) L')
    (s : Sᵒᵈ) : LatticeHom (sys.dual.carrier s) L'ᵒᵈ where
  toFun p := OrderDual.toDual (φ (OrderDual.ofDual s)
    (OrderDual.ofDual (sys.dualFiberOrderIso s p)))
  map_sup' p q := by
    rw [(sys.dualFiberOrderIso s).map_sup]; exact OrderDual.toDual_inj.mpr (map_inf _ _ _)
  map_inf' p q := by
    rw [(sys.dualFiberOrderIso s).map_inf]; exact OrderDual.toDual_inj.mpr (map_sup _ _ _)

/-- **Addendum 5.2 (meet-of-tops half of `(*)`)**: if $S$ is modular finite-length and
$\phi_x : L_x \to L'$ agrees on covering overlaps, then
$\phi_x(1_x) \sqcap \phi_y(1_y) = \phi_{x \wedge y}(1_{x \wedge y})$. -/
theorem top_inf_eq_of_isModularLattice [IsModularLattice S] [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (φ : ∀ x : S, LatticeHom (sys.carrier x) L')
    (hcov : ∀ ⦃x y : S⦄, x ⋖ y → ∀ (a : α) (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y),
      φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩) (x y : S) : φ x ⊤ ⊓ φ y ⊤ = φ (x ⊓ y) ⊤ := by
  have _ : FiniteDimensionalOrder Sᵒᵈ := finiteDimensionalOrder_orderDual S
  let _ := sys.dual_finiteDimensionalOrder hfin
  have hcov_d : ∀ ⦃u v : Sᵒᵈ⦄, u ⋖ v →
      ∀ (a : α) (hau : a ∈ sys.dual.carrier u) (hav : a ∈ sys.dual.carrier v),
      sys.dualFiberHom φ u ⟨a, hau⟩ = sys.dualFiberHom φ v ⟨a, hav⟩ := fun u v huv a hau hav ↦
    congrArg OrderDual.toDual (hcov (toDual_covBy_toDual_iff.mp huv) a
      (sys.dual_carrier v ▸ hav) (sys.dual_carrier u ▸ hau)).symm
  have hbot_d := sys.dual.bot_sup_eq_of_isModularLattice (sys.dualFiberHom φ) hcov_d
    (OrderDual.toDual x) (OrderDual.toDual y)
  have hbot_at : ∀ s : S, sys.dualFiberHom φ (OrderDual.toDual s) ⊥ = OrderDual.toDual (φ s ⊤) :=
    fun s ↦ by
      change OrderDual.toDual (φ s (OrderDual.ofDual
        (sys.dualFiberOrderIso (OrderDual.toDual s) ⊥))) = _
      rw [(sys.dualFiberOrderIso (OrderDual.toDual s)).map_bot]; rfl
  rw [hbot_at x, hbot_at y, show OrderDual.toDual x ⊔ OrderDual.toDual y =
    OrderDual.toDual (x ⊓ y) from rfl, hbot_at (x ⊓ y)] at hbot_d
  exact OrderDual.toDual_inj.mp hbot_d

section ModularGlue
variable [IsModularLattice S] [FiniteDimensionalOrder S]
  [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
  (φ : ∀ x : S, LatticeHom (sys.carrier x) L')
  (hcov : ∀ ⦃x y : S⦄, x ⋖ y → ∀ (a : α) (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y),
    φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩)
include hcov

/-- **Addendum 5.2**: over a modular finite-length lattice $S$, agreement on covering overlaps
suffices to glue $\phi_x : L_x \to L'$ into a lattice homomorphism `sys.Total → L'`. -/
noncomputable def glueHomOfModular : LatticeHom sys.Total L' :=
  sys.glueHom φ hcov
    (sys.bot_sup_eq_of_isModularLattice φ hcov) (sys.top_inf_eq_of_isModularLattice φ hcov)

/-- Definitional characterization of `glueHomOfModular`. -/
lemma glueHomOfModular_def : sys.glueHomOfModular φ hcov = sys.glueHom φ hcov
    (sys.bot_sup_eq_of_isModularLattice φ hcov) (sys.top_inf_eq_of_isModularLattice φ hcov) := by
  rfl

/-- Evaluation of `glueHomOfModular` on `sys.ofFiber x a`. -/
@[simp] theorem glueHomOfModular_ofFiber (x : S) (a : sys.carrier x) :
    sys.glueHomOfModular φ hcov (sys.ofFiber x a) = φ x a := by
  rw [sys.glueHomOfModular_def, sys.glueHom_ofFiber]

/-- Injectivity of `glueHomOfModular` when every $\phi_x$ is injective. -/
theorem glueHomOfModular_injective (hinj : ∀ x : S, Function.Injective (φ x)) :
    Function.Injective (sys.glueHomOfModular φ hcov) := sys.glueHom_injective φ hcov _ _ hinj

/-- Injectivity equivalence for `glueHomOfModular`. -/
theorem glueHomOfModular_injective_iff :
    Function.Injective (sys.glueHomOfModular φ hcov) ↔ ∀ x : S, Function.Injective (φ x) :=
  sys.glueHom_injective_iff φ hcov _ _

end ModularGlue
end Addendum52
end SGluedSystem

section Corollary53

private def c53Lo (b : Bool) : Fin 3 := if b then 1 else 0
private def c53Hi (b : Bool) : Fin 3 := if b then 2 else 1

private def c53Sys : SGluedSystem Bool (Fin 3) where
  carrier b := Set.Icc (c53Lo b) (c53Hi b)
  instLattice _ := inferInstance
  instBoundedOrder b :=
    { top := ⟨c53Hi b, by cases b <;> decide, le_rfl⟩, le_top := (·.2.2),
      bot := ⟨c53Lo b, le_rfl, by cases b <;> decide⟩, bot_le := (·.2.1) }
  glued_filter_ideal x y hxy hne := let ⟨w, hwx, hwy⟩ := hne
    have hlo : c53Lo x ≤ c53Lo y := by
      cases x <;> cases y <;> first | exact absurd hxy (by decide) | decide
    have hhi : c53Hi x ≤ c53Hi y := by
      cases x <;> cases y <;> first | exact absurd hxy (by decide) | decide
    ⟨Order.isPFilter_of_forall_inf ⟨⟨w, hwx⟩, hwy⟩
        (fun _ b ha hab ↦ ⟨ha.1.trans hab, b.2.2.trans hhi⟩)
        (fun a _ ha hb ↦ ⟨le_inf ha.1 hb.1, inf_le_left.trans (a.2.2.trans hhi)⟩),
      Order.isIdeal_of_forall_sup ⟨⟨w, hwy⟩, hwx⟩
        (fun a b hab hb ↦ ⟨hlo.trans a.2.1, (show a.1 ≤ b.1 from hab).trans hb.2⟩)
        (fun a b ha hb ↦ ⟨hlo.trans (a.2.1.trans le_sup_left), sup_le ha.2 hb.2⟩)⟩
  glued_order_compat _ _ _ _ _ _ _ _ _ := Iff.rfl
  glued_covBy_nonempty x y hxy := by
    cases x <;> cases y <;> first | exact absurd hxy.lt (by decide) |
      exact ⟨1, by simp [c53Lo, c53Hi], by simp [c53Lo, c53Hi]⟩
  glued_inter_subset x y _ ha := by cases x <;> cases y <;> first | exact ha | exact ⟨ha.2, ha.1⟩

private def c53FiberIso (s : Bool) : c53Sys.carrier s ≃o Bool where
  toFun p := decide (p.1 ≠ c53Lo s)
  invFun b := ⟨if s then (if b then 2 else 1) else (if b then 1 else 0), by
    cases s <;> cases b <;> simp [c53Sys, c53Lo, c53Hi]⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    have hm : c53Lo s ≤ x ∧ x ≤ c53Hi s := hx; simp only [c53Lo, c53Hi] at hm ⊢
    fin_cases x <;> cases s <;> first | rfl | exact absurd hm (by decide)
  right_inv b := by cases s <;> cases b <;> rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨x, hx⟩; rcases q with ⟨y, hy⟩
    have hxm : c53Lo s ≤ x ∧ x ≤ c53Hi s := hx; have hym : c53Lo s ≤ y ∧ y ≤ c53Hi s := hy
    change decide (x ≠ c53Lo s) ≤ decide (y ≠ c53Lo s) ↔ x ≤ y
    simp only [c53Lo, c53Hi] at hxm hym ⊢; fin_cases x <;> fin_cases y <;> cases s <;>
      first | decide | exact absurd hxm (by decide) | exact absurd hym (by decide)

private def c53TotalIso :
    @OrderIso c53Sys.Total (Fin 3) c53Sys.instPartialOrderTotal.toLE _ where
  toFun p := p.1
  invFun x := c53Sys.mkTotal (decide (x = 2)) (by fin_cases x <;> simp [c53Sys, c53Lo, c53Hi])
  left_inv _ := Subtype.ext (c53Sys.mkTotal_coe _ _); right_inv _ := c53Sys.mkTotal_coe _ _
  map_rel_iff' {a b} := by
    change a.1 ≤ b.1 ↔ c53Sys.SumLe a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩
      have h01 := c53Sys.fiberLe_of_subtype_le (x := false)
        (by simp [c53Sys, c53Lo, c53Hi]) (by simp [c53Sys, c53Lo, c53Hi])
        (Subtype.coe_le_coe.mp (by decide : (0 : Fin 3) ≤ 1))
      have h12 := c53Sys.fiberLe_of_subtype_le (x := true)
        (by simp [c53Sys, c53Lo, c53Hi]) (by simp [c53Sys, c53Lo, c53Hi])
        (Subtype.coe_le_coe.mp (by decide : (1 : Fin 3) ≤ 2))
      have h1u : (1 : Fin 3) ∈ c53Sys.unionCarrier :=
        c53Sys.mem_unionCarrier.mpr ⟨false, by simp [c53Sys, c53Lo, c53Hi]⟩
      have hcases : ∀ u v : Fin 3, u ≤ v →
          u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) := by decide
      rcases hcases x y h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c53Sys.sumLe_refl _
      · exact c53Sys.sumLe_of_fiberLe h01
      · exact c53Sys.sumLe_of_fiberLe h12
      · exact c53Sys.sumLe_trans (c53Sys.sumLe_of_fiberLe (b := ⟨1, h1u⟩) h01)
          (c53Sys.sumLe_of_fiberLe (a := ⟨1, h1u⟩) h12)
    · have hgen := (c53Sys.sumLe_iff a b).mp h; clear h
      induction hgen with
      | refl => exact le_rfl
      | @tail _ _ _ hs ih =>
        rcases (c53Sys.stepLe_iff _ _).mp hs with ⟨_, hs⟩
        exact ih.trans (Subtype.mk_le_mk.mp (c53Sys.subtype_le_of_fiberLe hs
          (c53Sys.fiberLe_mem_left hs) (c53Sys.fiberLe_mem_right hs)))

/-- **Corollary 5.3 (counterexample to unguarded statement)**: gluing `{0, 1}` and `{1, 2}` over
`Bool` in `Fin 3` yields a strongly monotone sum of simple fibers `≃o Fin 3` that is not simple. -/
theorem corollary_5_3_counterexample :
    ∃ sys : SGluedSystem Bool (Fin 3), FiniteDimensionalOrder Bool ∧ sys.IsStronglyMonotone ∧
      (∀ s : Bool, Nonempty (sys.carrier s ≃o Bool)) ∧
      (∀ s : Bool,
        @FiniteDimensionalOrder (sys.carrier s) (sys.instFiberLattice s).toPreorder) ∧
      (∀ s : Bool, IsSimpleLattice (sys.carrier s)) ∧
      Nonempty (@OrderIso sys.Total (Fin 3) sys.instPartialOrderTotal.toLE _) ∧
      ∀ [FiniteDimensionalOrder Bool] (hfin : ∀ s : Bool,
          @FiniteDimensionalOrder (sys.carrier s) (sys.instFiberLattice s).toPreorder),
        ¬ @IsSimpleLattice sys.Total (sys.latticeTotal hfin) := by
  refine ⟨c53Sys, finiteDimensionalOrder_of_finite, ?_, fun s ↦ ⟨c53FiberIso s⟩,
    fun _ ↦ finiteDimensionalOrder_of_finite,
    fun s ↦ isSimpleLattice_of_orderIso (c53FiberIso s).symm isSimpleLattice_bool,
    ⟨c53TotalIso⟩, ?_⟩
  · rw [SGluedSystem.isStronglyMonotone_iff]; intro x y hxy
    cases x <;> cases y <;> try exact absurd hxy.lt (by decide)
    exact ⟨fun h ↦ absurd (h (show (2 : Fin 3) ∈ c53Sys.carrier true by
        simp [c53Sys, c53Lo, c53Hi])).2 (by decide),
      fun h ↦ absurd (h (show (0 : Fin 3) ∈ c53Sys.carrier false by
        simp [c53Sys, c53Lo, c53Hi])).1 (by decide)⟩
  · intro _ hfin hsimp; let _ : Lattice c53Sys.Total := c53Sys.latticeTotal hfin
    let upper : LatticeCon (Fin 3) :=
      { r x y := x = 0 ↔ y = 0, iseqv := ⟨fun _ ↦ Iff.rfl, Iff.symm, Iff.trans⟩
        inf {w x y z} h₁ h₂ := by revert w x y z h₁ h₂; decide
        sup {w x y z} h₁ h₂ := by revert w x y z h₁ h₂; decide }
    rcases isSimpleLattice_of_orderIso c53TotalIso hsimp upper with hc | hc
    · have hrel : upper 1 2 := by change ((1 : Fin 3) = 0 ↔ (2 : Fin 3) = 0); decide
      rw [hc, LatticeCon.bot_apply] at hrel; exact absurd hrel (by decide)
    · have hrel : upper 0 1 := by rw [hc]; trivial
      exact absurd (hrel.mp rfl) (by decide)

namespace SGluedSystem

section SharpRepair
variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)
  [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]

private def collapsed (c : LatticeCon sys.Total) (x : S) : Prop :=
  ∀ a b : sys.carrier x, c (sys.ofFiber x a) (sys.ofFiber x b)

private lemma collapsed_of_ne (hsimp : ∀ s : S, IsSimpleLattice (sys.carrier s))
    {c : LatticeCon sys.Total} {x : S} {a b : sys.carrier x} (hne : a ≠ b)
    (hc : c (sys.ofFiber x a) (sys.ofFiber x b)) : sys.collapsed c x := by
  rcases hsimp x (latticeConComap (sys.ofFiberLatticeHom x) c) with hx | hx
  · exact absurd ((LatticeCon.ext_iff.mp hx a b).mp hc) hne
  · intro p q; change (latticeConComap (sys.ofFiberLatticeHom x) c) p q; rw [hx]; trivial

private lemma collapsed_step (hsimp : ∀ s : S, IsSimpleLattice (sys.carrier s))
    {c : LatticeCon sys.Total} {x y : S} (hne : (sys.carrier x ∩ sys.carrier y).Nontrivial)
    (hx : sys.collapsed c x) : sys.collapsed c y := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hne
  have h1 : sys.ofFiber x ⟨p, hp.1⟩ = sys.ofFiber y ⟨p, hp.2⟩ :=
    Subtype.ext (by rw [sys.ofFiber_coe, sys.ofFiber_coe])
  have h2 : sys.ofFiber x ⟨q, hq.1⟩ = sys.ofFiber y ⟨q, hq.2⟩ :=
    Subtype.ext (by rw [sys.ofFiber_coe, sys.ofFiber_coe])
  exact sys.collapsed_of_ne hsimp (fun h ↦ hpq (congrArg Subtype.val h))
    (h1 ▸ h2 ▸ hx ⟨p, hp.1⟩ ⟨q, hq.1⟩)

/-- **Corollary 5.3 (sharp repair)**: if $S$ and all fibers $L_s$ are finite-length simple
lattices and every covering overlap $L_x \cap L_y$ ($x \prec y$) is nontrivial, then
`sys.Total` is simple. -/
theorem isSimpleLattice_total_of_nontrivial_inter
    (hsimp : ∀ s : S, IsSimpleLattice (sys.carrier s))
    (hne : ∀ ⦃x y : S⦄, x ⋖ y → (sys.carrier x ∩ sys.carrier y).Nontrivial) :
    IsSimpleLattice sys.Total := by
  intro c; by_cases hc_bot : c = ⊥; · exact Or.inl hc_bot
  right
  have hne_pair : ∃ u v : sys.Total, u < v ∧ c u v := by
    by_contra! hno; apply hc_bot; ext a b
    refine ⟨fun hab ↦ by_contra fun hne_ab ↦ hno (a ⊓ b) (a ⊔ b) (inf_le_sup.lt_of_ne fun heq ↦
      hne_ab (le_antisymm (le_sup_left.trans_eq heq.symm |>.trans inf_le_right)
        (le_sup_right.trans_eq heq.symm |>.trans inf_le_left))) ((c.r_inf_sup_iff).mpr hab),
      fun h ↦ h ▸ c.refl a⟩
  obtain ⟨u, v, huv, hcuv⟩ := hne_pair
  have _ : WellFoundedLT sys.Total := sys.wellFoundedLT_total hfin
  obtain ⟨w, huw, hwv⟩ := _root_.exists_covBy_le_of_lt huv
  have hcuw : c u w := by
    have h := c.inf (c.refl w) hcuv; rwa [inf_eq_right.mpr huw.le, inf_eq_left.mpr hwv] at h
  obtain ⟨x₀, hc_x₀⟩ := sys.covBy_total_iff.mp huw
  have hux₀ := sys.fiberCovBy_mem_left hc_x₀; have hwx₀ := sys.fiberCovBy_mem_right hc_x₀
  have hx₀_col : sys.collapsed c x₀ :=
    sys.collapsed_of_ne hsimp (sys.subtype_covBy_of_fiberCovBy hc_x₀ hux₀ hwx₀).ne
      (by rwa [sys.ofFiber_val hux₀, sys.ofFiber_val hwx₀])
  have hcol : ∀ y : S, sys.collapsed c y := fun y ↦ covBy_induction_right
    (covBy_induction_left hx₀_col (fun _ _ _ hst _ ht ↦
      sys.collapsed_step hsimp (Set.inter_comm _ _ ▸ hne hst) ht) inf_le_left)
    (fun _ _ _ hst _ hs ↦ sys.collapsed_step hsimp (hne hst) hs) inf_le_right
  have h0 : ∀ s : S, sys.ofFiber s ⟨sys.fiberBot s, sys.fiberBot_mem s⟩ = sys.botTotal s :=
    fun s ↦ Subtype.ext (by rw [sys.ofFiber_coe, sys.botTotal_coe])
  have hbot_cov : ∀ ⦃s t : S⦄, s ⋖ t → c (sys.botTotal s) (sys.botTotal t) := fun s t hst ↦ by
    obtain ⟨z, hzs, hzt⟩ := sys.glued_covBy_nonempty s t hst
    exact c.trans (h0 s ▸ hcol s ⟨sys.fiberBot s, sys.fiberBot_mem s⟩ ⟨z, hzs⟩)
      ((show sys.ofFiber s ⟨z, hzs⟩ = sys.ofFiber t ⟨z, hzt⟩ from
          Subtype.ext (by rw [sys.ofFiber_coe, sys.ofFiber_coe])) ▸
        h0 t ▸ hcol t ⟨z, hzt⟩ ⟨sys.fiberBot t, sys.fiberBot_mem t⟩)
  have hbot_all : ∀ s t : S, c (sys.botTotal s) (sys.botTotal t) := fun s t ↦
    c.trans (covBy_induction_right (P := fun z ↦ c (sys.botTotal s) (sys.botTotal z)) (c.refl _)
        (fun _ _ _ huv' _ ih ↦ c.trans ih (hbot_cov huv')) le_sup_left)
      (c.symm (covBy_induction_right (P := fun z ↦ c (sys.botTotal t) (sys.botTotal z)) (c.refl _)
        (fun _ _ _ huv' _ ih ↦ c.trans ih (hbot_cov huv')) le_sup_right))
  ext a b; simp only [LatticeCon.top_apply, iff_true]
  obtain ⟨x, hax⟩ := sys.exists_mem_carrier a; obtain ⟨y, hby⟩ := sys.exists_mem_carrier b
  exact c.trans
    (sys.ofFiber_val hax ▸ h0 x ▸ hcol x ⟨a.1, hax⟩ ⟨sys.fiberBot x, sys.fiberBot_mem x⟩)
    (c.trans (hbot_all x y)
      (sys.ofFiber_val hby ▸ h0 y ▸ hcol y ⟨sys.fiberBot y, sys.fiberBot_mem y⟩ ⟨b.1, hby⟩))

end SharpRepair

/-- Scoped `FiniteDimensionalOrder Bool` instance for `Bool`-indexed glued sums. -/
scoped instance instFiniteDimensionalOrderBool : FiniteDimensionalOrder Bool :=
  finiteDimensionalOrder_of_finite

private lemma false_covBy_true_bool : (false : Bool) ⋖ true :=
  ⟨by decide, fun z h1 h2 ↦ by cases z <;> simp_all⟩

/-- **Corollary 5.3 (sharp `Bool` equivalence)**: over $S = \mathrm{Bool}$, the glued sum of two
nontrivial finite-length simple lattices is simple iff `sys.carrier false ∩ sys.carrier true`
is nontrivial. -/
theorem isSimpleLattice_total_bool_iff {α : Type*} (sys : SGluedSystem Bool α)
    [hfin : ∀ s : Bool, FiniteDimensionalOrder (sys.carrier s)]
    (hsimp : ∀ s : Bool, IsSimpleLattice (sys.carrier s))
    (hnt : ∀ s : Bool, Nontrivial (sys.carrier s)) :
    IsSimpleLattice sys.Total ↔ (sys.carrier false ∩ sys.carrier true).Nontrivial := by
  refine ⟨fun htotal ↦ ?_, fun hne ↦ sys.isSimpleLattice_total_of_nontrivial_inter hsimp
    fun x y hxy ↦ by cases x <;> cases y <;> first | exact absurd hxy.lt (by decide) | exact hne⟩
  by_contra hsub; rw [Set.not_nontrivial_iff] at hsub
  obtain ⟨⟨h0t_f, _⟩, _⟩ := sys.inter_eq_Icc false_covBy_true_bool.le
    (sys.glued_covBy_nonempty false true false_covBy_true_bool)
  let φ : ∀ s : Bool, LatticeHom (sys.carrier s) (sys.carrier true) := fun
    | false => { toFun := fun _ ↦ ⊥, map_sup' := fun _ _ ↦ by simp,
                 map_inf' := fun _ _ ↦ by simp }
    | true => LatticeHom.id (sys.carrier true)
  have hcov : ∀ ⦃x y : Bool⦄, x ⋖ y →
      ∀ (a : α) (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y),
        φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩ := fun x y hxy a hax hay ↦ by
    cases x <;> cases y <;> try exact absurd hxy.lt (by decide)
    have ha_eq : a = sys.fiberBot true := hsub ⟨hax, hay⟩ ⟨h0t_f, sys.fiberBot_mem true⟩
    exact Subtype.ext (by change (⊥ : sys.carrier true).1 = a; rw [ha_eq, sys.fiberBot_def])
  let ψ := sys.glueHomOfModular φ hcov
  rcases htotal (latticeConComap ψ ⊥) with hc_bot | hc_top
  · obtain ⟨a, b, hab⟩ := exists_pair_ne (sys.carrier false)
    have hrel : (latticeConComap ψ ⊥) (sys.ofFiber false a) (sys.ofFiber false b) := by
      change ψ (sys.ofFiber false a) = ψ (sys.ofFiber false b)
      simp only [ψ, sys.glueHomOfModular_ofFiber]; rfl
    rw [hc_bot] at hrel; exact hab (sys.ofFiber_injective false hrel)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne (sys.carrier true)
    have hrel : (latticeConComap ψ ⊥) (sys.ofFiber true a) (sys.ofFiber true b) := by
      rw [hc_top]; trivial
    change ψ (sys.ofFiber true a) = ψ (sys.ofFiber true b) at hrel
    simp only [ψ, sys.glueHomOfModular_ofFiber, φ, LatticeHom.id_apply] at hrel; exact hab hrel

/-- **Corollary 5.3 (sharp `Bool` equivalence under strong monotonicity)**. -/
theorem isSimpleLattice_total_bool_iff_of_isStronglyMonotone {α : Type*}
    (sys : SGluedSystem Bool α) [hfin : ∀ s : Bool, FiniteDimensionalOrder (sys.carrier s)]
    (hsimp : ∀ s : Bool, IsSimpleLattice (sys.carrier s)) (hmono : sys.IsStronglyMonotone) :
    IsSimpleLattice sys.Total ↔ (sys.carrier false ∩ sys.carrier true).Nontrivial := by
  have hnt : ∀ s : Bool, Nontrivial (sys.carrier s) := by
    obtain ⟨w, hwf, hwt⟩ := sys.glued_covBy_nonempty false true false_covBy_true_bool
    obtain ⟨h1, h2⟩ := (sys.isStronglyMonotone_iff.mp hmono) false_covBy_true_bool
    intro s; cases s
    · obtain ⟨a, haf, hat⟩ := Set.not_subset.mp h2
      exact ⟨⟨⟨a, haf⟩, ⟨w, hwf⟩,
        fun h ↦ hat (by rw [show a = w from congrArg Subtype.val h]; exact hwt)⟩⟩
    · obtain ⟨b, hbt, hbf⟩ := Set.not_subset.mp h1
      exact ⟨⟨⟨b, hbt⟩, ⟨w, hwt⟩,
        fun h ↦ hbf (by rw [show b = w from congrArg Subtype.val h]; exact hwf)⟩⟩
  exact sys.isSimpleLattice_total_bool_iff hsimp hnt

end SGluedSystem
end Corollary53

namespace SGluedSystem

section Corollary54

variable {S : Type*} [Lattice S] {L' : Type*} [Lattice L'] (sys : SGluedSystem S L')
  [FiniteDimensionalOrder S]
  [hfin : ∀ s : S, @FiniteDimensionalOrder (sys.carrier s) (sys.instFiberLattice s).toPreorder]
  (hsub : ∀ (x : S) (a b : sys.carrier x), (a ⊔ b).1 = a.1 ⊔ b.1 ∧ (a ⊓ b).1 = a.1 ⊓ b.1)
  (hcompat : IsModularLattice S ∨
    ((∀ x y : S, sys.fiberBot x ⊔ sys.fiberBot y = sys.fiberBot (x ⊔ y)) ∧
     (∀ x y : S, sys.fiberTop x ⊓ sys.fiberTop y = sys.fiberTop (x ⊓ y))))
include hcompat

/-- **Corollary 5.4 (homomorphism)**: when each fiber $L_x$ is a sublattice of $L'$ and
$S$ is modular or $(*)$ holds, `Subtype.val` is a `LatticeHom sys.Total L'`. -/
noncomputable def sublatticeHom : LatticeHom sys.Total L' :=
  let φ : ∀ x : S, LatticeHom (sys.carrier x) L' :=
    fun x ↦ ⟨⟨Subtype.val, fun a b ↦ (hsub x a b).1⟩, fun a b ↦ (hsub x a b).2⟩
  have hcov : ∀ ⦃x y : S⦄, x ⋖ y → ∀ (a : L') (hax : a ∈ sys.carrier x) (hay : a ∈ sys.carrier y),
      φ x ⟨a, hax⟩ = φ y ⟨a, hay⟩ := fun _ _ _ _ _ _ ↦ rfl
  have hxy : (∀ x y : S, φ x ⊥ ⊔ φ y ⊥ = φ (x ⊔ y) ⊥) ∧
      (∀ x y : S, φ x ⊤ ⊓ φ y ⊤ = φ (x ⊓ y) ⊤) := hcompat.elim
    (fun hmod ↦ ⟨@SGluedSystem.bot_sup_eq_of_isModularLattice S _ L' sys L' _ hmod _ hfin φ hcov,
      @SGluedSystem.top_inf_eq_of_isModularLattice S _ L' sys L' _ hmod _ hfin φ hcov⟩)
    fun ⟨hb, ht⟩ ↦ ⟨fun x y ↦ by simpa [φ, ← sys.fiberBot_def] using hb x y,
      fun x y ↦ by simpa [φ, ← sys.fiberTop_def] using ht x y⟩
  sys.glueHom φ hcov hxy.1 hxy.2

/-- Application formula for `sublatticeHom`: it acts as `Subtype.val`. -/
@[simp] theorem sublatticeHom_apply (a : sys.Total) : sys.sublatticeHom hsub hcompat a = a.1 := by
  obtain ⟨x, hax⟩ := sys.exists_mem_carrier a
  rw [← sys.ofFiber_val hax]; dsimp only [sublatticeHom]; rw [sys.glueHom_ofFiber]
  exact (sys.ofFiber_coe x ⟨a.1, hax⟩).symm

/-- `sys.sublatticeHom` is injective. -/
theorem sublatticeHom_injective : Function.Injective (sys.sublatticeHom hsub hcompat) :=
  fun _ _ hab ↦ Subtype.ext (by simpa using hab)

/-- **Corollary 5.4 (sublattice)**: `sys.unionCarrier` forms a `Sublattice L'`. -/
def sublattice_total_of_sublattice : Sublattice L' where
  carrier := sys.unionCarrier
  supClosed' a ha b hb := by
    let ψ := sys.sublatticeHom hsub hcompat
    have hsup : a ⊔ b = ψ ((⟨a, ha⟩ ⊔ ⟨b, hb⟩ : sys.Total)) := by
      rw [map_sup ψ, sys.sublatticeHom_apply, sys.sublatticeHom_apply]
    rw [hsup, sys.sublatticeHom_apply]; exact (⟨a, ha⟩ ⊔ ⟨b, hb⟩ : sys.Total).2
  infClosed' a ha b hb := by
    let ψ := sys.sublatticeHom hsub hcompat
    have hinf : a ⊓ b = ψ ((⟨a, ha⟩ ⊓ ⟨b, hb⟩ : sys.Total)) := by
      rw [map_inf ψ, sys.sublatticeHom_apply, sys.sublatticeHom_apply]
    rw [hinf, sys.sublatticeHom_apply]; exact (⟨a, ha⟩ ⊓ ⟨b, hb⟩ : sys.Total).2

/-- Definitional carrier formula for `sublattice_total_of_sublattice`. -/
lemma sublattice_total_of_sublattice_carrier :
    ((sys.sublattice_total_of_sublattice hsub hcompat : Sublattice L') : Set L') =
      sys.unionCarrier := by rfl

/-- Membership characterization for `sublattice_total_of_sublattice`. -/
@[simp] lemma mem_sublattice_total_of_sublattice (a : L') :
    a ∈ sys.sublattice_total_of_sublattice hsub hcompat ↔ a ∈ sys.unionCarrier := by rfl

/-- **Corollary 5.4 (order isomorphism)**: `sys.Total ≃o sys.sublattice_total_of_sublattice`. -/
noncomputable def sublatticeOrderIsoTotal :
    @OrderIso sys.Total (sys.sublattice_total_of_sublattice hsub hcompat)
      sys.instPartialOrderTotal.toLE _ where
  toFun a := ⟨a.1, a.2⟩; invFun b := ⟨b.1, b.2⟩; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' {a b} := by
    let _ : Lattice sys.Total := sys.latticeTotal hfin; let ψ := sys.sublatticeHom hsub hcompat
    change a.1 ≤ b.1 ↔ @LE.le sys.Total sys.instPartialOrderTotal.toLE a b
    rw [sup_eq_right.symm,
      (@sup_eq_right sys.Total (sys.latticeTotal hfin).toSemilatticeSup a b).symm]
    refine ⟨fun h ↦ sys.sublatticeHom_injective hsub hcompat ?_, fun h ↦ ?_⟩
    · rw [map_sup ψ, sys.sublatticeHom_apply, sys.sublatticeHom_apply]; exact h
    · have h1 := congrArg ψ h
      rwa [map_sup ψ, sys.sublatticeHom_apply, sys.sublatticeHom_apply] at h1

/-- Forward coercion equation for `sublatticeOrderIsoTotal`. -/
@[simp] lemma sublatticeOrderIsoTotal_apply_coe (a : sys.Total) :
    ((sys.sublatticeOrderIsoTotal hsub hcompat a : L')) = a.1 := by rfl

/-- Inverse coercion equation for `sublatticeOrderIsoTotal`. -/
@[simp] lemma sublatticeOrderIsoTotal_symm_apply_coe
    (b : sys.sublattice_total_of_sublattice hsub hcompat) :
    (@OrderIso.symm sys.Total _ sys.instPartialOrderTotal.toLE _
      (sys.sublatticeOrderIsoTotal hsub hcompat) b : L') = b.1 := by rfl

omit hcompat in
/-- Specialization of `sublatticeHom` when `[IsModularLattice S]` is in context. -/
noncomputable def sublatticeHomOfModular [IsModularLattice S] : LatticeHom sys.Total L' :=
  sys.sublatticeHom hsub (Or.inl ‹_›)

end Corollary54
end SGluedSystem

section Corollary55

namespace SConnectedSystem

open scoped SConnectedSystem

variable {S : Type*} [Lattice S] (csys : SConnectedSystem S)

/-- Order isomorphism between `csys.fiber x` and `csys.toSGluedSystem.carrier x`. -/
noncomputable def toSGluedSystemFiberOrderIso (x : S) :
    csys.fiber x ≃o csys.toSGluedSystem.carrier x where
  toEquiv := Equiv.ofBijective
    (fun a ↦ ⟨csys.proj x a, csys.proj_mem_toSGluedSystem_carrier x a⟩)
    ⟨fun _ _ h ↦ csys.proj_injective x (congrArg Subtype.val h),
     fun p ↦ let ⟨a, ha⟩ := csys.mem_quotCarrier.mp (csys.toSGluedSystem_carrier x ▸ p.2)
       ⟨a, Subtype.ext ha⟩⟩
  map_rel_iff' {a b} :=
    let hiff := csys.toSGluedSystem_fiberLe_proj_iff x a b
    ⟨fun h ↦ hiff.mp (csys.toSGluedSystem.fiberLe_of_subtype_le _ _ h),
     fun h ↦ csys.toSGluedSystem.subtype_le_of_fiberLe (hiff.mpr h) _ _⟩

/-- Underlying quotient element of `csys.toSGluedSystemFiberOrderIso x a`. -/
@[simp] lemma coe_toSGluedSystemFiberOrderIso_apply (x : S) (a : csys.fiber x) :
    (csys.toSGluedSystemFiberOrderIso x a : csys.QuotientCarrier) = csys.proj x a := by rfl

/-- Scoped `FiniteDimensionalOrder` instance on `csys.toSGluedSystem.carrier s`. -/
noncomputable scoped instance instFiniteDimensionalToSGluedCarrier
    [hfin : ∀ s : S, FiniteDimensionalOrder (csys.fiber s)] (s : S) :
    FiniteDimensionalOrder (csys.toSGluedSystem.carrier s) :=
  finiteDimensionalOrder_of_orderIso (csys.toSGluedSystemFiberOrderIso s)

/-- Canonical element `projTotal x a` of `csys.toSGluedSystem.Total` representing $\pi_x(a)$. -/
noncomputable def projTotal (x : S) (a : csys.fiber x) : csys.toSGluedSystem.Total :=
  csys.toSGluedSystem.mkTotal x (csys.proj_mem_toSGluedSystem_carrier x a)

/-- Definitional formula for `projTotal`. -/
lemma projTotal_def (x : S) (a : csys.fiber x) : csys.projTotal x a =
    csys.toSGluedSystem.mkTotal x (csys.proj_mem_toSGluedSystem_carrier x a) := by rfl

/-- Coercion to `csys.QuotientCarrier` of `projTotal x a`. -/
@[simp] lemma projTotal_coe (x : S) (a : csys.fiber x) :
    (csys.projTotal x a).1 = csys.proj x a := by rw [projTotal_def, SGluedSystem.mkTotal_coe]

private noncomputable def fiberPullback {L' : Type*} [Lattice L']
    (φ : ∀ x : S, LatticeHom (csys.fiber x) L') (x : S) :
    LatticeHom (csys.toSGluedSystem.carrier x) L' :=
  (φ x).comp (orderIsoToLatticeHom (csys.toSGluedSystemFiberOrderIso x).symm)

private lemma fiberPullback_hcov {L' : Type*} [Lattice L']
    (φ : ∀ x : S, LatticeHom (csys.fiber x) L')
    (hcov : ∀ ⦃x y : S⦄ (h : x ⋖ y) (a : csys.fiber x) (ha : a ∈ (csys.phi h.le).dom),
      φ x a = φ y ((csys.phi h.le).equiv ⟨a, ha⟩).1) :
    ∀ ⦃x y : S⦄, x ⋖ y → ∀ (p : csys.QuotientCarrier)
      (hpx : p ∈ csys.toSGluedSystem.carrier x) (hpy : p ∈ csys.toSGluedSystem.carrier y),
      csys.fiberPullback φ x ⟨p, hpx⟩ = csys.fiberPullback φ y ⟨p, hpy⟩ := fun
    x y hxy p hpx hpy ↦ by
  obtain ⟨a, ha⟩ := csys.mem_quotCarrier.mp (csys.toSGluedSystem_carrier x ▸ hpx)
  obtain ⟨b, hb⟩ := csys.mem_quotCarrier.mp (csys.toSGluedSystem_carrier y ▸ hpy)
  rcases (PartialOrderIso.mapsTo_def _ _ _).mp
    ((csys.proj_eq_proj_iff_mapsTo_of_le hxy.le a b).mp (ha.trans hb.symm)) with ⟨hadom, hab⟩
  rw [show (⟨p, hpx⟩ : csys.toSGluedSystem.carrier x) = csys.toSGluedSystemFiberOrderIso x a from
      Subtype.ext (by rw [csys.coe_toSGluedSystemFiberOrderIso_apply, ha]),
    show (⟨p, hpy⟩ : csys.toSGluedSystem.carrier y) = csys.toSGluedSystemFiberOrderIso y b from
      Subtype.ext (by rw [csys.coe_toSGluedSystemFiberOrderIso_apply, hb])]
  change φ x ((csys.toSGluedSystemFiberOrderIso x).symm (csys.toSGluedSystemFiberOrderIso x a)) =
    φ y ((csys.toSGluedSystemFiberOrderIso y).symm (csys.toSGluedSystemFiberOrderIso y b))
  rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]; exact hab ▸ hcov hxy a hadom

private lemma fiberPullback_compat [FiniteDimensionalOrder S]
    [∀ s : S, FiniteDimensionalOrder (csys.fiber s)] {L' : Type*} [Lattice L']
    (φ : ∀ x : S, LatticeHom (csys.fiber x) L')
    (hcov : ∀ ⦃x y : S⦄ (h : x ⋖ y) (a : csys.fiber x) (ha : a ∈ (csys.phi h.le).dom),
      φ x a = φ y ((csys.phi h.le).equiv ⟨a, ha⟩).1)
    (hcompat : IsModularLattice S ∨
      ((∀ x y : S, φ x ⊥ ⊔ φ y ⊥ = φ (x ⊔ y) ⊥) ∧ (∀ x y : S, φ x ⊤ ⊓ φ y ⊤ = φ (x ⊓ y) ⊤))) :
    (∀ x y : S, csys.fiberPullback φ x ⊥ ⊔ csys.fiberPullback φ y ⊥ =
      csys.fiberPullback φ (x ⊔ y) ⊥) ∧
    (∀ x y : S, csys.fiberPullback φ x ⊤ ⊓ csys.fiberPullback φ y ⊤ =
      csys.fiberPullback φ (x ⊓ y) ⊤) :=
  hcompat.elim
    (fun hmod ↦ ⟨SGluedSystem.bot_sup_eq_of_isModularLattice _ _ (csys.fiberPullback_hcov φ hcov),
      SGluedSystem.top_inf_eq_of_isModularLattice _ _ (csys.fiberPullback_hcov φ hcov)⟩)
    fun ⟨hb, ht⟩ ↦
      have hbot : ∀ z, csys.fiberPullback φ z ⊥ = φ z ⊥ := fun z ↦
        congrArg (φ z) (csys.toSGluedSystemFiberOrderIso z).symm.map_bot
      have htop : ∀ z, csys.fiberPullback φ z ⊤ = φ z ⊤ := fun z ↦
        congrArg (φ z) (csys.toSGluedSystemFiberOrderIso z).symm.map_top
      ⟨fun x y ↦ by rw [hbot x, hbot y, hbot (x ⊔ y)]; exact hb x y,
       fun x y ↦ by rw [htop x, htop y, htop (x ⊓ y)]; exact ht x y⟩

section ConnectedGlue
variable [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (csys.fiber s)]
  {L' : Type*} [Lattice L'] (φ : ∀ x : S, LatticeHom (csys.fiber x) L')
  (hcov : ∀ ⦃x y : S⦄ (h : x ⋖ y) (a : csys.fiber x) (ha : a ∈ (csys.phi h.le).dom),
    φ x a = φ y ((csys.phi h.le).equiv ⟨a, ha⟩).1)
  (hcompat : IsModularLattice S ∨
    ((∀ x y : S, φ x ⊥ ⊔ φ y ⊥ = φ (x ⊔ y) ⊥) ∧ (∀ x y : S, φ x ⊤ ⊓ φ y ⊤ = φ (x ⊓ y) ⊤)))
include hcov hcompat

/-- **Corollary 5.5 ($S$-connected sum)**: given homomorphisms $\phi_x : L_x \to L'$ satisfying
$\phi_x = \phi_y \circ \phi_{yx}$ on $\mathrm{dom}\,\phi_{yx}$ for $x \prec y$, and either
`IsModularLattice S` or $(*)$, `csys.glueHom` glues $\phi_x \circ \pi_x^{-1}$ into
`csys.toSGluedSystem.Total → L'`. -/
noncomputable def glueHom : LatticeHom csys.toSGluedSystem.Total L' :=
  csys.toSGluedSystem.glueHom (csys.fiberPullback φ) (csys.fiberPullback_hcov φ hcov)
    (csys.fiberPullback_compat φ hcov hcompat).1 (csys.fiberPullback_compat φ hcov hcompat).2

/-- Evaluation of `SConnectedSystem.glueHom` on `csys.projTotal x a`. -/
@[simp] theorem glueHom_projTotal (x : S) (a : csys.fiber x) :
    csys.glueHom φ hcov hcompat (csys.projTotal x a) = φ x a := by
  have hfib : csys.toSGluedSystem.ofFiber x (csys.toSGluedSystemFiberOrderIso x a) =
      csys.projTotal x a := Subtype.ext (by
    rw [SGluedSystem.ofFiber_coe, csys.coe_toSGluedSystemFiberOrderIso_apply, csys.projTotal_coe])
  rw [← hfib]; dsimp only [glueHom]; rw [SGluedSystem.glueHom_ofFiber]
  exact congrArg (φ x) ((csys.toSGluedSystemFiberOrderIso x).symm_apply_apply a)

/-- Uniqueness of `SConnectedSystem.glueHom`. -/
theorem eq_glueHom (ψ : LatticeHom csys.toSGluedSystem.Total L')
    (hψ : ∀ (x : S) (a : csys.fiber x), ψ (csys.projTotal x a) = φ x a) :
    ψ = csys.glueHom φ hcov hcompat := by
  ext p; obtain ⟨x, hpx⟩ := csys.toSGluedSystem.exists_mem_carrier p
  obtain ⟨a, ha⟩ := csys.mem_quotCarrier.mp (csys.toSGluedSystem_carrier x ▸ hpx)
  rw [← show csys.projTotal x a = p from Subtype.ext (by rw [csys.projTotal_coe, ha]),
    hψ x a, csys.glueHom_projTotal φ hcov hcompat x a]

/-- **Corollary 5.5 (injectivity equivalence for `SConnectedSystem`)**. -/
theorem glueHom_injective_iff :
    Function.Injective (csys.glueHom φ hcov hcompat) ↔ ∀ x : S, Function.Injective (φ x) :=
  ⟨fun h x a b hab ↦ csys.proj_injective x <| by
    have heq := congrArg Subtype.val (h (a₁ := csys.projTotal x a) (a₂ := csys.projTotal x b)
      (by rw [csys.glueHom_projTotal, csys.glueHom_projTotal, hab]))
    rwa [csys.projTotal_coe, csys.projTotal_coe] at heq,
   fun hinj ↦ SGluedSystem.glueHom_injective _ (csys.fiberPullback φ)
     (csys.fiberPullback_hcov φ hcov) (csys.fiberPullback_compat φ hcov hcompat).1
     (csys.fiberPullback_compat φ hcov hcompat).2 fun x a b hab ↦
       (csys.toSGluedSystemFiberOrderIso x).symm.injective (hinj x hab)⟩

end ConnectedGlue
end SConnectedSystem

namespace LocallySConnectedSystem
open scoped SConnectedSystem
variable {S : Type*} [Lattice S] [IsModularLattice S] [FiniteDimensionalOrder S]
  (lsys : LocallySConnectedSystem S)

/-- Scoped `FiniteDimensionalOrder` instance on `lsys.toSGluedSystem.carrier s`. -/
noncomputable scoped instance instFiniteDimensionalToSGluedCarrier
    [hfin : ∀ s : S, FiniteDimensionalOrder (lsys.fiber s)] (s : S) :
    FiniteDimensionalOrder (lsys.toSGluedSystem.carrier s) :=
  have _ : ∀ t : S, FiniteDimensionalOrder (lsys.toSConnectedSystem.fiber t) := hfin
  finiteDimensionalOrder_of_orderIso (lsys.toSConnectedSystem.toSGluedSystemFiberOrderIso s)

private lemma hcov_of_covPhi {L' : Type*} [Lattice L'] (φ : ∀ x : S, LatticeHom (lsys.fiber x) L')
    (hcov : ∀ ⦃x y : S⦄ (h : x ⋖ y) (a : lsys.fiber x) (ha : a ∈ (lsys.covPhi h).dom),
      φ x a = φ y ((lsys.covPhi h).equiv ⟨a, ha⟩).1) :
    ∀ ⦃x y : S⦄ (h : x ⋖ y) (a : lsys.toSConnectedSystem.fiber x)
      (ha : a ∈ (lsys.toSConnectedSystem.phi h.le).dom),
      φ x a = φ y ((lsys.toSConnectedSystem.phi h.le).equiv ⟨a, ha⟩).1 := fun x y h a ha ↦
  (by rintro _ rfl ha'; exact hcov h a ha' : ∀ (f : PartialOrderIso (lsys.fiber x) (lsys.fiber y)),
    f = lsys.covPhi h → ∀ ha' : a ∈ f.dom, φ x a = φ y (f.equiv ⟨a, ha'⟩).1)
    (lsys.phi h.le) (lsys.phi_covBy h) ha

section LocalGlue
variable [hfin : ∀ s : S, FiniteDimensionalOrder (lsys.fiber s)] {L' : Type*} [Lattice L']
  (φ : ∀ x : S, LatticeHom (lsys.fiber x) L')
  (hcov : ∀ ⦃x y : S⦄ (h : x ⋖ y) (a : lsys.fiber x) (ha : a ∈ (lsys.covPhi h).dom),
    φ x a = φ y ((lsys.covPhi h).equiv ⟨a, ha⟩).1)
include hcov

/-- **Corollary 5.5 (locally $S$-connected specialization)**: over a modular finite-length $S$,
compatibility with covering transitions $\phi_{yx}$ suffices to glue without `(*)`. -/
noncomputable def glueHom : LatticeHom lsys.toSGluedSystem.Total L' :=
  have _ : ∀ s : S, FiniteDimensionalOrder (lsys.toSConnectedSystem.fiber s) := hfin
  lsys.toSConnectedSystem.glueHom φ (lsys.hcov_of_covPhi φ hcov) (Or.inl ‹_›)

/-- Evaluation of `LocallySConnectedSystem.glueHom` on `lsys.toSConnectedSystem.projTotal x a`. -/
@[simp] theorem glueHom_projTotal (x : S) (a : lsys.fiber x) :
    lsys.glueHom φ hcov (lsys.toSConnectedSystem.projTotal x a) = φ x a := by
  have _ : ∀ s : S, FiniteDimensionalOrder (lsys.toSConnectedSystem.fiber s) := hfin
  exact lsys.toSConnectedSystem.glueHom_projTotal φ (lsys.hcov_of_covPhi φ hcov) (Or.inl ‹_›) x a

/-- Uniqueness of `LocallySConnectedSystem.glueHom`. -/
theorem eq_glueHom (ψ : LatticeHom lsys.toSGluedSystem.Total L')
    (hψ : ∀ (x : S) (a : lsys.fiber x), ψ (lsys.toSConnectedSystem.projTotal x a) = φ x a) :
    ψ = lsys.glueHom φ hcov := by
  have _ : ∀ s : S, FiniteDimensionalOrder (lsys.toSConnectedSystem.fiber s) := hfin
  exact lsys.toSConnectedSystem.eq_glueHom φ (lsys.hcov_of_covPhi φ hcov) (Or.inl ‹_›) ψ hψ

/-- **Corollary 5.5 (injectivity equivalence for `LocallySConnectedSystem`)**. -/
theorem glueHom_injective_iff :
    Function.Injective (lsys.glueHom φ hcov) ↔ ∀ x : S, Function.Injective (φ x) := by
  have _ : ∀ s : S, FiniteDimensionalOrder (lsys.toSConnectedSystem.fiber s) := hfin
  exact lsys.toSConnectedSystem.glueHom_injective_iff φ (lsys.hcov_of_covPhi φ hcov) (Or.inl ‹_›)

end LocalGlue
end LocallySConnectedSystem
end Corollary55

end Papers.arxiv_2409_10738
