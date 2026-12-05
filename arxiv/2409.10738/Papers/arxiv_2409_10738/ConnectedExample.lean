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

public import Papers.arxiv_2409_10738.ConnectedSystem
public import Papers.arxiv_2409_10738.PropertyTransfer
public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Lattice.AtomisticModular
public import PaperLib.Order.Lattice.SemimodularLattice.FlagGallery

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases

/-!
# Section 4 Example: A Simple Modular Lattice of Length 6, Breadth 3, and 5 Generators

Formalizes the Section 4 Example (`Herr1973a-en.v3.tex`, pp. 12–13, Fig. 1) of Christian Herrmann,
*S-Glued sums of lattices* (`arXiv:2409.10738`, translated by Dale R. Worley), under standard
Lean axioms:

1. **4-generated projective planes**: proves four generating atoms (resp. coatoms) of a projective
   plane (`Order.krullDim = 3`, `IsSimpleLattice`, `IsAtomistic`, `IsModularLattice`) are distinct
   with no three collinear (`projPlane_sup_three_eq_top`, `projPlane_line_inter`).
2. **Skeleton and fibers (`exampleLocallySystem`)**: builds the locally $S$-connected system over
   $S = \mathcal{M}_4$ with $L_0, L_1$ projective planes, $L_{x_1} = \mathcal{M}_3$, and
   $L_{x_j} = \mathbf{2}^2$ ($j = 2, 3, 4$), verifying (22)–$(24^\delta)$.
3. **Total lattice (`exampleTotal`)**: proves strong monotonicity, modularity, length $6$, breadth
   $3$, simplicity (`IsSimpleLattice`), and $5$-generation by $\{e_0, e_1, e_2, e_3, e_4\}$.
4. **Concrete Fano-plane witness (`fanoExampleTotal`)**: instantiates $L_1$ by
   `Submodule (ZMod 2) (Fin 3 → ZMod 2)` and $L_0$ by its dual.

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 4 Example (pp. 12–13) and Figure 1 (`Herr1973a.3.png`).
-/

public section

namespace Papers.arxiv_2409_10738

universe u

open PaperLib
open scoped SGluedSystem SConnectedSystem LocallySConnectedSystem

section ProjectivePlaneFourGenerators

private lemma rank_top_eq_three {L : Type*} [Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] (hdim : Order.krullDim L = 3) : Order.rank (⊤ : L) = 3 :=
  Nat.cast_injective <| WithBot.coe_injective <| (congrArg WithBot.some (Order.coe_rank ⊤)).trans
    (by rw [Order.height_top_eq_krullDim, hdim]; rfl)

private lemma rank_atom_eq_one {L : Type*} [Lattice L] [OrderBot L] [IsUpperModularLattice L]
    [FiniteDimensionalOrder L] {a : L} (ha : IsAtom a) : Order.rank a = 1 :=
  ((Order.covBy_iff_le_and_rank_eq_add_one.mp ha.bot_covBy).2).trans (by rw [Order.rank_bot])

private lemma rank_coatom_eq_two {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] [FiniteDimensionalOrder L] (hdim : Order.krullDim L = 3)
    {c : L} (hc : IsCoatom c) : Order.rank c = 2 := by
  have h1 := (Order.covBy_iff_le_and_rank_eq_add_one.mp hc.covBy_top).2
  rw [rank_top_eq_three hdim] at h1; omega

private lemma covBy_top_of_rank_two {L : Type*} [Lattice L] [BoundedOrder L]
    [IsUpperModularLattice L] [FiniteDimensionalOrder L] (hdim : Order.krullDim L = 3)
    {c : L} (hc : Order.rank c = 2) : c ⋖ ⊤ :=
  Order.covBy_iff_le_and_rank_eq_add_one.mpr ⟨le_top, by rw [rank_top_eq_three hdim, hc]⟩

private lemma rank_sup_two_atoms {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [FiniteDimensionalOrder L] {p q : L} (hp : IsAtom p) (hq : IsAtom q) (hpq : p ≠ q) :
    Order.rank (p ⊔ q) = 2 := by
  have h := covBy_sup_of_inf_covBy_right (by rw [hp.inf_eq_bot_of_ne hq hpq]; exact hq.bot_covBy)
  rw [(Order.covBy_iff_le_and_rank_eq_add_one.mp h).2, rank_atom_eq_one hp]

private lemma finiteDimensionalOrder_of_orderIso {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) [FiniteDimensionalOrder B] : FiniteDimensionalOrder A :=
  have h := Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp inferInstance
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨(Order.krullDim_eq_of_orderIso e).symm ▸ h.1, (Order.krullDim_eq_of_orderIso e).symm ▸ h.2⟩

private lemma finiteDimensionalOrder_dual {L : Type*} [Preorder L] [FiniteDimensionalOrder L] :
    FiniteDimensionalOrder Lᵒᵈ :=
  have h := Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp inferInstance
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨(Order.krullDim_orderDual (α := L)).symm ▸ h.1,
     (Order.krullDim_orderDual (α := L)).symm ▸ h.2⟩

private lemma nontrivial_of_krullDim_eq_three {L : Type*} [Lattice L] [BoundedOrder L]
    [FiniteDimensionalOrder L] (hdim : Order.krullDim L = 3) : Nontrivial L :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hr := congrArg Order.rank h; rw [Order.rank_bot, rank_top_eq_three hdim] at hr; omega⟩⟩

private lemma inter_sup_atoms {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [FiniteDimensionalOrder L] (hdim : Order.krullDim L = 3) {a b c : L} (ha : IsAtom a)
    (hb : IsAtom b) (hc : IsAtom c) (hab : a ≠ b) (hac : a ≠ c) (hne : a ⊔ b ≠ a ⊔ c) :
    (a ⊔ b) ⊓ (a ⊔ c) = a := by
  have hcov : a ⋖ a ⊔ b := Order.covBy_iff_le_and_rank_eq_add_one.mpr
    ⟨le_sup_left, by rw [rank_atom_eq_one ha, rank_sup_two_atoms ha hb hab]⟩
  have hcb := covBy_top_iff.mp (covBy_top_of_rank_two hdim (rank_sup_two_atoms ha hb hab))
  have hcc := covBy_top_iff.mp (covBy_top_of_rank_two hdim (rank_sup_two_atoms ha hc hac))
  have hlt : (a ⊔ b) ⊓ (a ⊔ c) < a ⊔ b := inf_le_left.lt_of_ne fun heq ↦
    hne ((hcb.le_iff.mp (inf_eq_left.mp heq)).resolve_left hcc.1).symm
  exact (hcov.eq_or_eq (le_inf le_sup_left le_sup_left) inf_le_left).resolve_right hlt.ne

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L] [IsAtomistic L]
  [FiniteDimensionalOrder L] (hdim : Order.krullDim L = 3) (hsimp : _root_.IsSimpleLattice L)
  (P : Fin 4 → L) (hP : ∀ i, IsAtom (P i)) (hgen : Sublattice.closure (Set.range P) = ⊤)
include hdim hsimp hP hgen

private lemma projPlane_sup_three_eq_top {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : P i ⊔ P j ⊔ P k = ⊤ := by
  by_contra hlt_ne
  obtain ⟨ℓ, hℓ_le, hℓ_cov⟩ := exists_le_covBy_of_lt (lt_of_le_of_ne le_top hlt_ne)
  have hℓ_coat : IsCoatom ℓ := covBy_top_iff.mp hℓ_cov
  have hℓ_rank : Order.rank ℓ = 2 := rank_coatom_eq_two hdim hℓ_coat
  obtain ⟨m, hmi, hmj, hmk⟩ : ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ k :=
    (by decide : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k)
      i j k hij hjk hik
  have hs_le {s} (hs : s ≠ m) : P s ≤ ℓ := by
    rcases (by decide : ∀ i j k m s : Fin 4, i ≠ j → j ≠ k → i ≠ k → m ≠ i → m ≠ j → m ≠ k →
      s ≠ m → s = i ∨ s = j ∨ s = k) i j k m s hij hjk hik hmi hmj hmk hs with rfl | rfl | rfl
    exacts [(le_sup_left.trans le_sup_left).trans hℓ_le,
      (le_sup_right.trans le_sup_left).trans hℓ_le, le_sup_right.trans hℓ_le]
  have hm_nle : ¬ P m ≤ ℓ := fun hmℓ ↦ by
    let Iℓ : Sublattice L :=
      ⟨Set.Iic ℓ, fun _ a _ b ↦ sup_le a b, fun _ a _ _ ↦ inf_le_left.trans a⟩
    have hle := (Sublattice.closure_le (s := Set.range P) (S := Iℓ)).mpr fun _ ⟨t, ht⟩ ↦
      ht ▸ if h : t = m then h ▸ hmℓ else hs_le h
    rw [hgen] at hle; exact hℓ_coat.1 (le_antisymm le_top (hle trivial))
  have hsm_ne {s} (hs : s ≠ m) : P s ≠ P m := fun h ↦ hm_nle (h ▸ hs_le hs)
  have hsm_coat {s} (hs : s ≠ m) : IsCoatom (P s ⊔ P m) :=
    covBy_top_iff.mp (covBy_top_of_rank_two hdim (rank_sup_two_atoms (hP _) (hP m) (hsm_ne hs)))
  have hinf_ℓ {s} (hs : s ≠ m) : (P s ⊔ P m) ⊓ ℓ = P s := by
    have hPm := ((hP m).le_iff.mp inf_le_left).resolve_right fun h ↦ hm_nle (h ▸ inf_le_right)
    rw [sup_inf_assoc_of_le (P m) (hs_le hs), hPm, sup_bot_eq]
  let T : Set L := {x | x = ⊥ ∨ x = ⊤ ∨ x = ℓ ∨ (∃ s, x = P s) ∨ (∃ s ≠ m, x = P s ⊔ P m)}
  have hT_bot : ⊥ ∈ T := Or.inl rfl
  have hT_top : ⊤ ∈ T := Or.inr (Or.inl rfl)
  have hT_ℓ : ℓ ∈ T := Or.inr (Or.inr (Or.inl rfl))
  have hT_P (s : Fin 4) : P s ∈ T := Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))
  have hT_Pm {s} (hs : s ≠ m) : P s ⊔ P m ∈ T := Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩)))
  have hsup_ct {c y} (hc : c = ℓ ∨ ∃ s ≠ m, c = P s ⊔ P m) : c ⊔ y ∈ T := by
    have hcoat : IsCoatom c := hc.elim (· ▸ hℓ_coat) fun ⟨_, hs, h⟩ ↦ h ▸ hsm_coat hs
    by_cases hyc : y ≤ c
    · rw [sup_eq_left.mpr hyc]; exact hc.elim (· ▸ hT_ℓ) fun ⟨s, hs, h⟩ ↦ h ▸ hT_Pm hs
    · rw [(hcoat.le_iff.mp le_sup_left).resolve_right fun h ↦ hyc (h ▸ le_sup_right)]
      exact hT_top
  have hinf_at {s : Fin 4} {y} : P s ⊓ y ∈ T := by
    by_cases hay : P s ≤ y
    · rw [inf_eq_left.mpr hay]; exact hT_P s
    · rw [((hP s).le_iff.mp inf_le_left).resolve_right fun h ↦ hay (h ▸ inf_le_right)]
      exact hT_bot
  have hP_sup {s t : Fin 4} : P s ⊔ P t ∈ T := by
    by_cases hst : P s = P t
    · rw [hst, sup_idem]; exact hT_P t
    · by_cases hsm : s = m
      · subst hsm; rw [sup_comm]; exact hT_Pm fun h ↦ hst (h ▸ rfl)
      · by_cases htm : t = m
        · subst htm; exact hT_Pm hsm
        · rw [eq_of_le_of_not_lt (sup_le (hs_le hsm) (hs_le htm)) fun hlt' ↦ by
            have hr := Order.rank_strictMono hlt'
            rw [rank_sup_two_atoms (hP s) (hP t) hst, hℓ_rank] at hr; omega]
          exact hT_ℓ
  have hPm_inf {s t : Fin 4} (hs : s ≠ m) (ht : t ≠ m) : (P s ⊔ P m) ⊓ (P t ⊔ P m) ∈ T := by
    by_cases hst : P s = P t
    · rw [hst, inf_idem]; exact hT_Pm ht
    · have hne_l : P m ⊔ P s ≠ P m ⊔ P t := fun heq ↦ hst <| by
        have h1 := congrArg (· ⊓ ℓ) heq
        rwa [sup_comm (P m), sup_comm (P m), hinf_ℓ hs, hinf_ℓ ht] at h1
      rw [sup_comm (P s), sup_comm (P t),
        inter_sup_atoms hdim (hP m) (hP s) (hP t) (hsm_ne hs).symm (hsm_ne ht).symm hne_l]
      exact hT_P m
  let Ssub : Sublattice L :=
    { carrier := T
      supClosed' := fun x hx y hy ↦ by
        rcases hx with rfl | rfl | rfl | ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
        · rwa [bot_sup_eq]
        · rw [top_sup_eq]; exact hT_top
        · exact hsup_ct (Or.inl rfl)
        · rcases hy with rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
          exacts [by rw [sup_bot_eq]; exact hT_P s, by rw [sup_top_eq]; exact hT_top,
            by rw [sup_comm]; exact hsup_ct (Or.inl rfl), hP_sup,
            by rw [sup_comm]; exact hsup_ct (Or.inr ⟨t, ht, rfl⟩)]
        · exact hsup_ct (Or.inr ⟨s, hs, rfl⟩)
      infClosed' := fun x hx y hy ↦ by
        rcases hx with rfl | rfl | rfl | ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
        · rw [bot_inf_eq]; exact hT_bot
        · rwa [top_inf_eq]
        · rcases hy with rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
          exacts [by rw [inf_bot_eq]; exact hT_bot, by rw [inf_top_eq]; exact hT_ℓ,
            by rw [inf_idem]; exact hT_ℓ, by rw [inf_comm]; exact hinf_at,
            by rw [inf_comm, hinf_ℓ ht]; exact hT_P t]
        · exact hinf_at
        · rcases hy with rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
          exacts [by rw [inf_bot_eq]; exact hT_bot, by rw [inf_top_eq]; exact hT_Pm hs,
            by rw [hinf_ℓ hs]; exact hT_P s, by rw [inf_comm]; exact hinf_at, hPm_inf hs ht] }
  have htop_T (x : L) : x ∈ T := by
    have hle := (Sublattice.closure_le (S := Ssub) (s := Set.range P)).mpr fun _ ⟨t, ht⟩ ↦
      ht ▸ hT_P t
    rw [hgen] at hle; exact hle trivial
  have _ := nontrivial_of_krullDim_eq_three hdim
  have hirr := (Order.ProjectiveGeometry.isIrreducible_iff _).mp
    (Order.IsSimpleLattice.isIrreducible_ofLattice.mp hsimp)
  obtain ⟨r, hr_line, hr_pi, hr_pm⟩ := hirr.2 ⟨P i, hP i⟩ ⟨P m, hP m⟩
    (fun h ↦ hsm_ne hmi.symm (congrArg Subtype.val h))
  have hr_le : r.1 ≤ P i ⊔ P m :=
    (Order.ProjectiveGeometry.mem_ofLattice_line ⟨P i, hP i⟩ ⟨P m, hP m⟩ r).mp hr_line
  rcases htop_T r.1 with hr_eq | hr_eq | hr_eq | ⟨s, hs⟩ | ⟨s, hs, hrs⟩
  · exact r.2.1 hr_eq
  · have hr1 := rank_atom_eq_one r.2; rw [hr_eq, rank_top_eq_three hdim] at hr1; omega
  · have hr1 := rank_atom_eq_one r.2; rw [hr_eq, hℓ_rank] at hr1; omega
  · by_cases hsm : s = m
    · exact hr_pm (Subtype.ext (hs.trans (hsm ▸ rfl)))
    · exact hr_pi (Subtype.ext (((hP i).le_iff_eq r.2.1).mp
        (by rw [← hinf_ℓ hmi.symm]; exact le_inf hr_le (hs ▸ hs_le hsm))))
  · have hr1 := rank_atom_eq_one r.2
    rw [hrs, rank_coatom_eq_two hdim (hsm_coat hs)] at hr1; omega

include hdim hsimp hP hgen in
private lemma projPlane_atoms_injective : Function.Injective P :=
  fun i j heq ↦ by_contra fun hij ↦ by
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 4, i ≠ k ∧ j ≠ k :=
    (by decide : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, i ≠ k ∧ j ≠ k) i j hij
  have htop := projPlane_sup_three_eq_top hdim hsimp P hP hgen hij hjk hik
  rw [heq, sup_idem] at htop
  have hle := Order.rank_sup_add_rank_inf_le (P j) (P k)
  rw [htop, rank_top_eq_three hdim, rank_atom_eq_one (hP j), rank_atom_eq_one (hP k)] at hle
  omega

private lemma projPlane_line_inter {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (P i ⊔ P j) ⊓ (P i ⊔ P k) = P i := by
  have hinj := projPlane_atoms_injective hdim hsimp P hP hgen
  have htop := projPlane_sup_three_eq_top hdim hsimp P hP hgen hij hjk hik
  have hne : P i ⊔ P j ≠ P i ⊔ P k := fun heq ↦ by
    have hsup_eq : P i ⊔ P j ⊔ P k = P i ⊔ P j := sup_eq_left.mpr (heq ▸ le_sup_right)
    have hr := rank_sup_two_atoms (hP i) (hP j) (hinj.ne hij)
    rw [htop] at hsup_eq; rw [← hsup_eq, rank_top_eq_three hdim] at hr; omega
  exact inter_sup_atoms hdim (hP i) (hP j) (hP k) (hinj.ne hij) (hinj.ne hik) hne

private lemma projPlane_atoms_Iic_inter {i j : Fin 4} (hij : i ≠ j) :
    Set.Iic (P i) ∩ Set.Iic (P j) = {⊥} := by
  have hne := (projPlane_atoms_injective hdim hsimp P hP hgen).ne hij
  ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxi, hxj⟩ ↦ ((hP i).le_iff.mp hxi).resolve_right fun h ↦
      hne (((hP j).le_iff.mp (h ▸ hxj)).resolve_left (hP i).1),
    fun hx ↦ hx ▸ ⟨bot_le, bot_le⟩⟩

end

private lemma isSimpleLattice_dual_iff {L : Type*} [Lattice L] :
    _root_.IsSimpleLattice Lᵒᵈ ↔ _root_.IsSimpleLattice L :=
  let e := LatticeCon.dualOrderIso L
  ⟨fun h c ↦ (h (e.symm c)).imp (fun hb ↦ by rw [← e.apply_symm_apply c, hb]; exact e.map_bot)
    (fun ht ↦ by rw [← e.apply_symm_apply c, ht]; exact e.map_top),
   fun h c ↦ (h (e c)).imp (fun hb ↦ e.injective (hb.trans e.map_bot.symm))
    (fun ht ↦ e.injective (ht.trans e.map_top.symm))⟩

private lemma sublattice_closure_dual_eq_top {L : Type*} [Lattice L]
    {s : Set L} (h : Sublattice.closure s = ⊤) :
    Sublattice.closure (OrderDual.toDual '' s) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Sublattice.closure_induction
    (p := fun y ↦ OrderDual.toDual y ∈ Sublattice.closure (OrderDual.toDual '' s))
    (fun y hy ↦ Sublattice.subset_closure _ ⟨y, hy, rfl⟩)
    (fun _ _ ihy ihz ↦ (Sublattice.closure _).infClosed ihy ihz)
    (fun _ _ ihy ihz ↦ (Sublattice.closure _).supClosed ihy ihz)
    (by rw [h]; exact Sublattice.mem_top (OrderDual.ofDual x))

private lemma projPlane_coatoms_Ici_inter {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [IsAtomistic L] [FiniteDimensionalOrder L]
    (hdim : Order.krullDim L = 3) (hsimp : _root_.IsSimpleLattice L)
    (g : Fin 4 → L) (hg : ∀ i, IsCoatom (g i)) (hgen : Sublattice.closure (Set.range g) = ⊤)
    {i j : Fin 4} (hij : i ≠ j) : Set.Ici (g i) ∩ Set.Ici (g j) = {⊤} := by
  let _ := Order.wellFoundedLT_of_finiteDimensionalOrder (L := L)
  let _ := Order.wellFoundedGT_of_finiteDimensionalOrder (L := L)
  let _ : IsCoatomistic L := Order.IsAtomistic.isCoatomistic_of_isModularLattice
  let _ : IsAtomistic Lᵒᵈ := isAtomistic_dual_iff_isCoatomistic.mpr inferInstance
  let _ : FiniteDimensionalOrder Lᵒᵈ := finiteDimensionalOrder_dual
  have hgen' : Sublattice.closure (Set.range (OrderDual.toDual ∘ g)) = ⊤ := by
    rw [Set.range_comp]; exact sublattice_closure_dual_eq_top hgen
  have hne : g i ≠ g j := fun heq ↦
    (projPlane_atoms_injective (Order.krullDim_orderDual.trans hdim)
      (isSimpleLattice_dual_iff.mpr hsimp) (OrderDual.toDual ∘ g)
      (fun i ↦ isCoatom_dual_iff_isAtom.mp (hg i)) hgen').ne hij (congrArg OrderDual.toDual heq)
  ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff]
  exact ⟨fun ⟨hix, hjx⟩ ↦ ((hg i).le_iff.mp hix).resolve_right fun h ↦
      hne (((hg j).le_iff.mp (h ▸ hjx)).resolve_left (hg i).1),
    fun hx ↦ hx ▸ ⟨le_top, le_top⟩⟩

end ProjectivePlaneFourGenerators

section SkeletonAndFibers

/-- Scoped `FiniteDimensionalOrder` instance on `ModularM (Fin 4)`. -/
scoped instance instFiniteDimensionalOrderModularMFin4 :
    FiniteDimensionalOrder (ModularM (Fin 4)) :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr ⟨.bot⟩,
      (lt_of_le_of_lt (Order.krullDim_modularM_le_two (Fin 4))
        (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 2))).ne⟩

private lemma modularM_isAtom {I : Type*} (i : I) : IsAtom (ModularM.atom i) :=
  ⟨(fun h ↦ nomatch h), fun _ hx ↦ by
    rcases ModularM.le_def.mp hx.le with rfl | h | h
    exacts [rfl, (nomatch h), (hx.ne h).elim]⟩

private lemma modularM_isCoatom {I : Type*} (i : I) : IsCoatom (ModularM.atom i) :=
  ⟨(fun h ↦ nomatch h), fun _ hx ↦ by
    rcases ModularM.le_def.mp hx.le with h | rfl | h
    exacts [(nomatch h), rfl, (hx.ne h).elim]⟩

private lemma modularM_fin4_covBy_iff {x y : ModularM (Fin 4)} :
    x ⋖ y ↔ (x = .bot ∧ ∃ i, y = .atom i) ∨ (∃ i, x = .atom i ∧ y = .top) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases x with _ | i | _ <;> rcases y with _ | j | _
    · exact (h.ne rfl).elim
    · exact Or.inl ⟨rfl, j, rfl⟩
    · exact (h.2 (c := .atom 0) (lt_of_le_of_ne bot_le fun h' ↦ nomatch h')
        (lt_of_le_of_ne le_top fun h' ↦ nomatch h')).elim
    · exact absurd h.lt not_lt_bot
    · rcases ModularM.le_def.mp h.le with h' | h' | h'
      exacts [(nomatch h'), (nomatch h'), (h.ne h').elim]
    · exact Or.inr ⟨i, rfl, rfl⟩
    · exact absurd h.lt not_lt_bot
    · exact absurd h.lt not_top_lt
    · exact (h.ne rfl).elim
  · rintro (⟨rfl, j, rfl⟩ | ⟨i, rfl, rfl⟩)
    exacts [(modularM_isAtom j).bot_covBy, (modularM_isCoatom i).covBy_top]

private lemma modularM_fin4_diamond_cases {x y : ModularM (Fin 4)}
    (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y) (hx' : x ⋖ x ⊔ y) (_ : y ⋖ x ⊔ y) :
    x ⊓ y = .bot ∧ x ⊔ y = .top ∧ ∃ i j : Fin 4, i ≠ j ∧ x = .atom i ∧ y = .atom j := by
  rcases modularM_fin4_covBy_iff.mp hx with ⟨hinf, i, rfl⟩ | ⟨i, _, htop⟩
  · rcases modularM_fin4_covBy_iff.mp hy with ⟨_, j, rfl⟩ | ⟨j, hjt, _⟩
    · have hij : i ≠ j := fun h ↦ by subst h; rw [sup_idem] at hx'; exact hx'.ne rfl
      exact ⟨hinf, ModularM.atom_sup_atom_of_ne hij, i, j, hij, rfl, rfl⟩
    · exact absurd (hinf.symm.trans hjt) (fun h ↦ nomatch h)
  · exact absurd (htop ▸ hx'.lt) not_top_lt

/-- The middle fiber $L_{x_i}$ of the Section 4 Example: `ULift (ModularM (Fin 3))` at index
`0` ($x_1$) and `ULift (Bool × Bool)` at indices `1, 2, 3` ($x_2, x_3, x_4$). -/
@[expose] def MidFiber (i : Fin 4) : Type u :=
  match i with | ⟨0, _⟩ => ULift.{u} (ModularM (Fin 3)) | ⟨_ + 1, _⟩ => ULift.{u} (Bool × Bool)

/-- Scoped lattice instance on `MidFiber i`. -/
noncomputable scoped instance instLatticeMidFiber (i : Fin 4) : Lattice (MidFiber.{u} i) :=
  match i with | ⟨0, _⟩ => ULift.instLattice | ⟨_ + 1, _⟩ => ULift.instLattice

/-- Scoped bounded order instance on `MidFiber i`. -/
noncomputable scoped instance instBoundedOrderMidFiber (i : Fin 4) :
    BoundedOrder (MidFiber.{u} i) :=
  match i with | ⟨0, _⟩ => ULift.instBoundedOrder | ⟨_ + 1, _⟩ => ULift.instBoundedOrder

/-- Canonical order isomorphism `MidFiber 0 ≃o ModularM (Fin 3)`. -/
@[expose] noncomputable def midFiberOrderIso0 : MidFiber.{u} 0 ≃o ModularM (Fin 3) where
  toFun := ULift.down; invFun := ULift.up
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Canonical order isomorphism `MidFiber j.succ ≃o Bool × Bool` for `j : Fin 3`. -/
@[expose] def midFiberOrderIsoSucc (j : Fin 3) : MidFiber.{u} j.succ ≃o Bool × Bool where
  toFun := ULift.down; invFun := ULift.up
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma isModularLattice_of_orderIso {A B : Type*} [Lattice A] [Lattice B]
    (e : A ≃o B) [IsModularLattice B] : IsModularLattice A :=
  ⟨fun {x} y {z} hxz ↦ e.map_rel_iff.mp <| by
    rw [e.map_sup, e.map_inf, e.map_sup, e.map_inf]
    exact sup_inf_le_assoc_of_le (e y) (e.monotone hxz)⟩

private lemma isModularLattice_midFiber (i : Fin 4) : IsModularLattice (MidFiber.{u} i) := by
  rcases i with ⟨_ | k, hk⟩
  exacts [isModularLattice_of_orderIso midFiberOrderIso0.{u},
    isModularLattice_of_orderIso (midFiberOrderIsoSucc.{u} ⟨k, Nat.lt_of_succ_lt_succ hk⟩)]

private lemma finiteDimensionalOrder_midFiber (i : Fin 4) :
    FiniteDimensionalOrder (MidFiber.{u} i) := by
  have _ : FiniteDimensionalOrder (Bool × Bool) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
        ne_top_of_lt (Order.krullDim_lt_coe_iff.mpr LTSeries.length_lt_card)⟩
  have _ : FiniteDimensionalOrder (ModularM (Fin 3)) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr ⟨.bot⟩,
        (lt_of_le_of_lt (Order.krullDim_modularM_le_two (Fin 3))
          (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 2))).ne⟩
  rcases i with ⟨_ | k, hk⟩
  exacts [finiteDimensionalOrder_of_orderIso midFiberOrderIso0.{u},
    finiteDimensionalOrder_of_orderIso (midFiberOrderIsoSucc.{u} ⟨k, Nat.lt_of_succ_lt_succ hk⟩)]

/-- Distinguishing atom $a_i$ in `MidFiber i` (`ModularM.atom 2` at `0`, `(false, true)` at
`1, 2, 3`). -/
@[expose] def midAtomA : (i : Fin 4) → MidFiber.{u} i
  | ⟨0, _⟩ => ⟨ModularM.atom 2⟩
  | ⟨_ + 1, _⟩ => ⟨(false, true)⟩

/-- Generator $e_0$ in `MidFiber 0`. -/
@[expose] def midAtomE0 : MidFiber.{u} 0 := ⟨ModularM.atom 0⟩

/-- Generator $e_1$ in `MidFiber 0`. -/
@[expose] def midAtomE1 : MidFiber.{u} 0 := ⟨ModularM.atom 1⟩

/-- Generator $e_{j+2}$ in `MidFiber j.succ` (`j : Fin 3`). -/
@[expose] def midAtomEJ (j : Fin 3) : MidFiber.{u} j.succ := ⟨(true, false)⟩

/-- Distinguished generator atom in `MidFiber i` disjoint from `midAtomA i` (`e₀` at `0`,
`e_{j+2}` at `j.succ`). -/
@[expose] def midGenAtom : (i : Fin 4) → MidFiber.{u} i
  | ⟨0, _⟩ => midAtomE0
  | ⟨j + 1, h⟩ => midAtomEJ ⟨j, Nat.lt_of_succ_lt_succ h⟩

private lemma midAtomA_isAtom (i : Fin 4) : IsAtom (midAtomA.{u} i) := by
  rcases i with ⟨_ | k, hk⟩
  · exact (midFiberOrderIso0.{u}.isAtom_iff _).mp (modularM_isAtom 2)
  · change IsAtom (ULift.up.{u} (false, true) : MidFiber.{u} (Fin.succ 0))
    refine ((midFiberOrderIsoSucc.{u} 0).isAtom_iff _).mp ⟨by decide, fun ⟨b1, b2⟩ h ↦ ?_⟩
    have hlt := lt_iff_le_and_ne.mp h; cases b1 <;> cases b2
    exacts [rfl, (hlt.2 rfl).elim, absurd hlt.1.1 (by decide), absurd hlt.1.1 (by decide)]

private lemma midAtomA_isCoatom (i : Fin 4) : IsCoatom (midAtomA.{u} i) := by
  rcases i with ⟨_ | k, hk⟩
  · exact (midFiberOrderIso0.{u}.isCoatom_iff _).mp (modularM_isCoatom 2)
  · change IsCoatom (ULift.up.{u} (false, true) : MidFiber.{u} (Fin.succ 0))
    refine ((midFiberOrderIsoSucc.{u} 0).isCoatom_iff _).mp ⟨by decide, fun ⟨b1, b2⟩ h ↦ ?_⟩
    have hlt := lt_iff_le_and_ne.mp h; cases b1 <;> cases b2
    exacts [absurd hlt.1.2 (by decide), (hlt.2 rfl).elim, absurd hlt.1.2 (by decide), rfl]

private lemma midGenAtom_sup_midAtomA (i : Fin 4) : midGenAtom.{u} i ⊔ midAtomA.{u} i = ⊤ := by
  rcases i with ⟨_ | k, hk⟩
  · exact congrArg ULift.up (ModularM.atom_sup_atom_of_ne (by decide))
  · exact ULift.ext rfl

private lemma midGenAtom_inf_midAtomA (i : Fin 4) : midGenAtom.{u} i ⊓ midAtomA.{u} i = ⊥ := by
  rcases i with ⟨_ | k, hk⟩
  · exact congrArg ULift.up (ModularM.atom_inf_atom_of_ne (by decide))
  · exact ULift.ext rfl

private lemma midFiber0_eq_cases (x : MidFiber.{u} 0) :
    x = ⊥ ∨ x = midAtomE0 ∨ x = midAtomE1 ∨ x = midAtomA 0 ∨ x = ⊤ := by
  rcases x with ⟨_ | k | _⟩
  · exact Or.inl rfl
  · fin_cases k
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma midFiberSucc_eq_cases (j : Fin 3) (x : MidFiber.{u} j.succ) :
    x = ⊥ ∨ x = midAtomEJ j ∨ x = midAtomA j.succ ∨ x = ⊤ := by
  rcases x with ⟨⟨b1, b2⟩⟩; cases b1 <;> cases b2
  exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
    Or.inr (Or.inr (Or.inr rfl))]

/-- Fiber family $x \mapsto L_x$ for $x \in \mathcal{M}_4$. -/
abbrev exampleFiber (L₀ L₁ : Type u) : ModularM (Fin 4) → Type u
  | .bot => L₀ | .atom i => MidFiber.{u} i | .top => L₁

@[instance_reducible]
private noncomputable def exampleInstLattice (L₀ L₁ : Type u) [Lattice L₀] [Lattice L₁] :
    ∀ s : ModularM (Fin 4), Lattice (exampleFiber L₀ L₁ s)
  | .bot => ‹Lattice L₀› | .atom i => instLatticeMidFiber i | .top => ‹Lattice L₁›

@[instance_reducible]
private noncomputable def exampleInstBoundedOrder (L₀ L₁ : Type u) [Lattice L₀] [BoundedOrder L₀]
    [Lattice L₁] [BoundedOrder L₁] :
    ∀ s : ModularM (Fin 4), @BoundedOrder (exampleFiber L₀ L₁ s) (exampleInstLattice L₀ L₁ s).toLE
  | .bot => ‹BoundedOrder L₀› | .atom i => instBoundedOrderMidFiber i | .top => ‹BoundedOrder L₁›

private noncomputable def twoPointStepIso {A B : Type*} [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] {a₀ : A} {b₀ : B} (ha₀ : IsCoatom a₀) (hb₀ : IsAtom b₀) :
    PartialOrderIso A B :=
  let _ := Classical.propDecidable
  { dom := Set.Ici a₀, im := Set.Iic b₀
    equiv :=
      { toFun := fun x ↦ if x.1 = a₀ then ⟨⊥, bot_le⟩ else ⟨b₀, le_rfl⟩
        invFun := fun y ↦ if y.1 = ⊥ then ⟨a₀, le_rfl⟩ else ⟨⊤, le_top⟩
        left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext <| by
          rcases ha₀.le_iff.mp hx with h | h <;> simp [h, ha₀.1.symm, hb₀.1]
        right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext <| by
          rcases hb₀.le_iff.mp hy with h | h <;> simp [h, ha₀.1.symm, hb₀.1]
        map_rel_iff' := fun {x y} ↦ by
          rcases ha₀.le_iff.mp x.2 with hx | hx <;> rcases ha₀.le_iff.mp y.2 with hy | hy <;>
            simp [← Subtype.coe_le_coe, hx, hy, ha₀.1.symm, hb₀.1, ha₀.lt_top.not_ge] } }

private def topBotPartialOrderIso (A B : Type*) [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] : PartialOrderIso A B where
  dom := {⊤}; im := {⊥}
  equiv :=
    { toFun := fun _ ↦ ⟨⊥, rfl⟩, invFun := fun _ ↦ ⟨⊤, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm
      right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext hy.symm
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨_, hx⟩; rcases y with ⟨_, hy⟩
        rw [Set.mem_singleton_iff] at hx hy; subst hx hy; simp }

private lemma twoPointStepIso_filter_ideal {A B : Type*} [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] {a₀ : A} {b₀ : B} (ha₀ : IsCoatom a₀) (hb₀ : IsAtom b₀) :
    (twoPointStepIso ha₀ hb₀).dom.Nonempty ∧
    _root_.Order.IsPFilter (twoPointStepIso ha₀ hb₀).dom ∧
    _root_.Order.IsIdeal (twoPointStepIso ha₀ hb₀).im :=
  ⟨⟨a₀, le_rfl⟩,
    Order.isPFilter_of_forall_inf ⟨a₀, le_rfl⟩ (fun _ _ a b ↦ a.trans b) (fun _ _ ↦ le_inf),
    Order.isIdeal_of_forall_sup ⟨b₀, le_rfl⟩ (fun _ _ a b ↦ a.trans b) (fun _ _ ↦ sup_le)⟩

private lemma twoPointStepIso_mapsTo_iff {A B : Type*} [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] {a₀ : A} {b₀ : B} (ha₀ : IsCoatom a₀) (hb₀ : IsAtom b₀)
    {x : A} {y : B} :
    (twoPointStepIso ha₀ hb₀).MapsTo x y ↔ (x = a₀ ∧ y = ⊥) ∨ (x = ⊤ ∧ y = b₀) := by
  classical
  rw [PartialOrderIso.mapsTo_def]; refine ⟨fun ⟨hx, hxy⟩ ↦ ?_, ?_⟩
  · change ↑(@ite (Set.Iic b₀) (x = a₀) (Classical.propDecidable _)
      ⟨⊥, bot_le⟩ ⟨b₀, le_rfl⟩) = y at hxy
    split_ifs at hxy with h
    exacts [Or.inl ⟨h, hxy.symm⟩, Or.inr ⟨(ha₀.le_iff.mp hx).resolve_right h, hxy.symm⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨le_rfl, ?_⟩
      change (@ite (Set.Iic b₀) (x = x) (Classical.propDecidable _)
        ⟨⊥, bot_le⟩ ⟨b₀, le_rfl⟩ : B) = ⊥
      split_ifs with h <;> [rfl; exact absurd rfl h]
    · refine ⟨le_top, ?_⟩
      change (@ite (Set.Iic y) ((⊤ : A) = a₀) (Classical.propDecidable _)
        ⟨⊥, bot_le⟩ ⟨y, le_rfl⟩ : B) = y
      split_ifs with h <;> [exact absurd h.symm ha₀.1; rfl]

private lemma twoPointStepIso_comp_twoPointStepIso {A B C : Type*}
    [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
    [Lattice C] [BoundedOrder C]
    {a₀ : A} {b₀ : B} {c₀ : C} (ha₀ : IsCoatom a₀) (hb₀_at : IsAtom b₀)
    (hb₀_ct : IsCoatom b₀) (hc₀ : IsAtom c₀) :
    (twoPointStepIso hb₀_ct hc₀).comp (twoPointStepIso ha₀ hb₀_at) =
      topBotPartialOrderIso A C := by
  have hm1 := (PartialOrderIso.mapsTo_def _ _ _).mp
    ((twoPointStepIso_mapsTo_iff ha₀ hb₀_at).mpr (Or.inr ⟨rfl, rfl⟩))
  have hm2 := (PartialOrderIso.mapsTo_def _ _ _).mp
    ((twoPointStepIso_mapsTo_iff hb₀_ct hc₀).mpr (Or.inl ⟨rfl, rfl⟩))
  apply PartialOrderIso.ext
  · ext x; simp only [PartialOrderIso.mem_comp_dom]; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨hx_dom, hb_dom⟩
      rcases (twoPointStepIso_mapsTo_iff ha₀ hb₀_at).mp
          ((PartialOrderIso.mapsTo_def _ _ _).mpr ⟨hx_dom, rfl⟩) with ⟨_, hbot⟩ | ⟨hx_top, _⟩
      exacts [(hb₀_at.1 (le_bot_iff.mp (hbot ▸ hb_dom))).elim, hx_top]
    · rw [show x = ⊤ from hx]; exact ⟨hm1.1, hm1.2.symm ▸ hm2.1⟩
  · intro x h₁ h₂; have hx : x = ⊤ := h₂; subst hx; rw [PartialOrderIso.coe_comp_equiv]
    have hstep : (⟨((twoPointStepIso ha₀ hb₀_at).equiv ⟨⊤, h₁.1⟩).1, h₁.2⟩ :
        (twoPointStepIso hb₀_ct hc₀).dom) = ⟨b₀, hm2.1⟩ := Subtype.ext hm1.2
    rw [hstep, hm2.2]; rfl

private noncomputable def exampleCovPhi (L₀ L₁ : Type u) [Lattice L₀] [BoundedOrder L₀]
    [Lattice L₁] [BoundedOrder L₁] (g : Fin 4 → L₀) (hg : ∀ i, IsCoatom (g i))
    (P : Fin 4 → L₁) (hP : ∀ i, IsAtom (P i)) :
    ∀ {x y : ModularM (Fin 4)}, x ⋖ y →
      @PartialOrderIso (exampleFiber L₀ L₁ x) (exampleFiber L₀ L₁ y)
        (exampleInstLattice L₀ L₁ x).toPartialOrder
        (exampleInstLattice L₀ L₁ y).toPartialOrder
  | .bot, .atom i, _ =>
    let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
    @twoPointStepIso L₀ (MidFiber.{u} i) _ _ _ _ (g i) (midAtomA i) (hg i) (midAtomA_isAtom i)
  | .atom i, .top, _ =>
    let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
    @twoPointStepIso (MidFiber.{u} i) L₁ _ _ _ _ (midAtomA i) (P i) (midAtomA_isCoatom i) (hP i)
  | .bot, .bot, h | .top, .top, h => (h.ne rfl).elim
  | .atom _, .bot, h | .top, .bot, h => (not_lt_bot h.lt).elim
  | .top, .atom _, h => (not_top_lt h.lt).elim
  | .bot, .top, h =>
    absurd (modularM_fin4_covBy_iff.mp h) (by rintro (⟨_, _, h'⟩ | ⟨_, h', _⟩) <;> cases h')
  | .atom _, .atom _, h =>
    absurd (modularM_fin4_covBy_iff.mp h) (by rintro (⟨h', _, _⟩ | ⟨_, _, h'⟩) <;> cases h')

section
variable (L₀ L₁ : Type u) [Lattice L₀] [BoundedOrder L₀] [IsModularLattice L₀]
  [IsAtomistic L₀] [FiniteDimensionalOrder L₀] (hdim₀ : Order.krullDim L₀ = 3)
  (hsimp₀ : _root_.IsSimpleLattice L₀) [Lattice L₁] [BoundedOrder L₁] [IsModularLattice L₁]
  [IsAtomistic L₁] [FiniteDimensionalOrder L₁] (hdim₁ : Order.krullDim L₁ = 3)
  (hsimp₁ : _root_.IsSimpleLattice L₁) (g : Fin 4 → L₀) (hg : ∀ i, IsCoatom (g i))
  (hg_gen : Sublattice.closure (Set.range g) = ⊤) (P : Fin 4 → L₁) (hP : ∀ i, IsAtom (P i))
  (hP_gen : Sublattice.closure (Set.range P) = ⊤)

include hdim₀ hsimp₀ hdim₁ hsimp₁ hg_gen hP_gen in
private lemma exampleCovPhi_diamond_aux {a b : ModularM (Fin 4)} (ha : a = .bot) (hb : b = .top)
    {i j : Fin 4} (hij : i ≠ j) (hx : a ⋖ .atom i) (hy : a ⋖ .atom j)
    (hx' : .atom i ⋖ b) (hy' : .atom j ⋖ b) :
    let _ := (exampleInstLattice L₀ L₁ a).toPartialOrder
    let _ := (exampleInstLattice L₀ L₁ (.atom i)).toPartialOrder
    let _ := (exampleInstLattice L₀ L₁ (.atom j)).toPartialOrder
    let _ := (exampleInstLattice L₀ L₁ b).toPartialOrder
    ((exampleCovPhi L₀ L₁ g hg P hP hx').comp (exampleCovPhi L₀ L₁ g hg P hP hx) =
      (exampleCovPhi L₀ L₁ g hg P hP hy').comp (exampleCovPhi L₀ L₁ g hg P hP hy)) ∧
    ((exampleCovPhi L₀ L₁ g hg P hP hx').im ∩ (exampleCovPhi L₀ L₁ g hg P hP hy').im ⊆
      ((exampleCovPhi L₀ L₁ g hg P hP hx').comp (exampleCovPhi L₀ L₁ g hg P hP hx)).im) ∧
    ((exampleCovPhi L₀ L₁ g hg P hP hx).dom ∩ (exampleCovPhi L₀ L₁ g hg P hP hy).dom ⊆
      ((exampleCovPhi L₀ L₁ g hg P hP hx').comp (exampleCovPhi L₀ L₁ g hg P hP hx)).dom) := by
  subst ha; subst hb
  let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
  let _ := instLatticeMidFiber.{u} j; let _ := instBoundedOrderMidFiber.{u} j
  dsimp [exampleCovPhi]
  have hci := twoPointStepIso_comp_twoPointStepIso (hg i) (midAtomA_isAtom i)
    (midAtomA_isCoatom i) (hP i)
  have hcj := twoPointStepIso_comp_twoPointStepIso (hg j) (midAtomA_isAtom j)
    (midAtomA_isCoatom j) (hP j)
  refine ⟨hci.trans hcj.symm, ?_, ?_⟩
  · rw [hci]; change Set.Iic (P i) ∩ Set.Iic (P j) ⊆ {⊥}
    rw [projPlane_atoms_Iic_inter hdim₁ hsimp₁ P hP hP_gen hij]
  · rw [hci]; change Set.Ici (g i) ∩ Set.Ici (g j) ⊆ {⊤}
    rw [projPlane_coatoms_Ici_inter hdim₀ hsimp₀ g hg hg_gen hij]

/-- The locally $S$-connected system of Herrmann's Section 4 Example (`Herr1973a-en.v3.tex`,
pp. 12–13, Fig. 1) over $S = \mathcal{M}_4$ (`ModularM (Fin 4)`). -/
noncomputable def exampleLocallySystem : LocallySConnectedSystem.{u, 0} (ModularM (Fin 4)) where
  fiber := exampleFiber L₀ L₁
  instLattice := exampleInstLattice L₀ L₁
  instBoundedOrder := exampleInstBoundedOrder L₀ L₁
  covPhi := exampleCovPhi L₀ L₁ g hg P hP
  filter_ideal {u v} huv := by
    rcases modularM_fin4_covBy_iff.mp huv with ⟨rfl, i, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
      [let _ := instLatticeMidFiber.{u} i; let _ := instLatticeMidFiber.{u} i] <;>
      [let _ := instBoundedOrderMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i]
    · exact twoPointStepIso_filter_ideal (hg i) (midAtomA_isAtom i)
    · exact twoPointStepIso_filter_ideal (midAtomA_isCoatom i) (hP i)
  diamond_comm {x y} hx hy hx' hy' := by
    obtain ⟨h1, h2, i, j, hij, rfl, rfl⟩ := modularM_fin4_diamond_cases hx hy hx' hy'
    exact (exampleCovPhi_diamond_aux L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
      h1 h2 hij hx hy hx' hy').1
  im_inter_subset {x y} hx hy hx' hy' := by
    obtain ⟨h1, h2, i, j, hij, rfl, rfl⟩ := modularM_fin4_diamond_cases hx hy hx' hy'
    exact (exampleCovPhi_diamond_aux L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
      h1 h2 hij hx hy hx' hy').2.1
  dom_inter_subset {x y} hx hy hx' hy' := by
    obtain ⟨h1, h2, i, j, hij, rfl, rfl⟩ := modularM_fin4_diamond_cases hx hy hx' hy'
    exact (exampleCovPhi_diamond_aux L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
      h1 h2 hij hx hy hx' hy').2.2

/-- Simplification lemma for the fiber family of `exampleLocallySystem`. -/
@[simp] theorem exampleLocallySystem_fiber :
    (exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁
      g hg hg_gen P hP hP_gen).fiber = exampleFiber L₀ L₁ := by
  dsimp [exampleLocallySystem]

/-- The $S$-glued system associated to `exampleLocallySystem`. -/
noncomputable abbrev exampleGlued :=
  (exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen).toSGluedSystem

/-- The total lattice $L$ of Herrmann's Section 4 Example. -/
noncomputable abbrev exampleTotal :=
  (exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen).Total

end

private def orderIsoToLatticeHom {A B : Type*} [Lattice A] [Lattice B] (e : A ≃o B) :
    LatticeHom A B := ⟨⟨e, e.map_sup⟩, e.map_inf⟩

private lemma orderIso_covBy_iff {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B)
    {x y : A} : e x ⋖ e y ↔ x ⋖ y :=
  ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.1, fun _ h1 h2 ↦ h.2 (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
   fun h ↦ ⟨e.lt_iff_lt.mpr h.1, fun _ h1 h2 ↦
     h.2 (e.lt_symm_apply.mpr h1) (e.symm_apply_lt.mpr h2)⟩⟩

section
variable {S : Type*} [Lattice S] [IsModularLattice S] [FiniteDimensionalOrder S]
  (loc : LocallySConnectedSystem S)
  [∀ s : S, FiniteDimensionalOrder (loc.toSGluedSystem.carrier s)]

private noncomputable def locCarrierIso (s : S) :
    @OrderIso (loc.fiber s) (loc.toSGluedSystem.carrier s)
      (loc.instLattice s).toLE inferInstance :=
  let gSys := loc.toSGluedSystem; let _ := loc.instLattice s
  let pIso := loc.toSConnectedSystem.projOrderIso s
  { toFun := fun a ↦ ⟨loc.toSConnectedSystem.proj s a,
      loc.toSConnectedSystem.proj_mem_toSGluedSystem_carrier s a⟩
    invFun := fun q ↦ pIso.symm ⟨q.1, (SConnectedSystem.toSGluedSystem_carrier _ s) ▸ q.2⟩
    left_inv := fun _ ↦ loc.toSConnectedSystem.proj_injective s <|
      (loc.toSConnectedSystem.coe_projOrderIso_apply s _).symm.trans
        (congrArg Subtype.val (pIso.apply_symm_apply _))
    right_inv := fun _ ↦ Subtype.ext <|
      (loc.toSConnectedSystem.coe_projOrderIso_apply s _).symm.trans
        (congrArg Subtype.val (pIso.apply_symm_apply _))
    map_rel_iff' := fun {a b} ↦
      have h := loc.toSConnectedSystem.toSGluedSystem_fiberLe_proj_iff s a b
      ⟨fun hab ↦ h.mp (gSys.fiberLe_of_subtype_le _ _ hab),
        fun hab ↦ gSys.subtype_le_of_fiberLe (h.mpr hab) _ _⟩ }

private noncomputable def locEmbed (s : S) :
    @LatticeHom (loc.fiber s) loc.toSGluedSystem.Total (loc.instLattice s) inferInstance :=
  let gSys := loc.toSGluedSystem; let _ := loc.instLattice s
  (gSys.fiberSublattice s).subtype.comp
    (orderIsoToLatticeHom ((locCarrierIso loc s).trans (gSys.fiberSublattice_orderIso s).symm))

private lemma locEmbed_coe (s : S) (a : loc.fiber s) :
    (locEmbed loc s a).1 = loc.toSConnectedSystem.proj s a := by
  let gSys := loc.toSGluedSystem; let _ := loc.instLattice s
  change ((gSys.fiberSublattice_orderIso s).symm (locCarrierIso loc s a)).1.1 = _
  rw [SGluedSystem.fiberSublattice_orderIso_symm_coe, SGluedSystem.ofFiber_coe]; rfl

private lemma locEmbed_injective (s : S) : Function.Injective (locEmbed loc s) := fun _ _ h ↦
  loc.toSConnectedSystem.proj_injective s <| by
    have h1 := congrArg Subtype.val h; rwa [locEmbed_coe, locEmbed_coe] at h1

private lemma locEmbed_le_iff (s : S) (a b : loc.fiber s) :
    locEmbed loc s a ≤ locEmbed loc s b ↔ @LE.le (loc.fiber s) (loc.instLattice s).toLE a b := by
  let gSys := loc.toSGluedSystem; let _ := loc.instLattice s
  have ha : (locEmbed loc s a).1 ∈ gSys.carrier s :=
    locEmbed_coe loc s a ▸ loc.toSConnectedSystem.proj_mem_toSGluedSystem_carrier s a
  have hb : (locEmbed loc s b).1 ∈ gSys.carrier s :=
    locEmbed_coe loc s b ▸ loc.toSConnectedSystem.proj_mem_toSGluedSystem_carrier s b
  rw [gSys.le_total_iff_fiberLe ha hb, locEmbed_coe, locEmbed_coe]
  exact loc.toSConnectedSystem.toSGluedSystem_fiberLe_proj_iff s a b

private lemma locEmbed_bot (s : S) :
    locEmbed loc s (@Bot.bot _ (loc.instBoundedOrder s).toBot) =
      loc.toSGluedSystem.botTotal s := by
  let gSys := loc.toSGluedSystem; let _ := loc.instLattice s; let _ := loc.instBoundedOrder s
  let e := locCarrierIso loc s
  let b := e.symm ⟨(gSys.botTotal s).1, gSys.botTotal_coe s ▸ gSys.fiberBot_mem s⟩
  exact le_antisymm (((locEmbed_le_iff loc s _ b).mpr bot_le).trans_eq <| Subtype.ext <|
      (locEmbed_coe loc s b).trans (congrArg Subtype.val (e.apply_symm_apply _)))
    (gSys.sumLe_of_fiberLe (gSys.botTotal_coe s ▸ gSys.fiberBot_fiberLe
      (locEmbed_coe loc s _ ▸ loc.toSConnectedSystem.proj_mem_toSGluedSystem_carrier s _)))

private lemma locEmbed_top (s : S) :
    locEmbed loc s (@Top.top _ (loc.instBoundedOrder s).toTop) =
      loc.toSGluedSystem.topTotal s := by
  let gSys := loc.toSGluedSystem; let _ := loc.instLattice s; let _ := loc.instBoundedOrder s
  let e := locCarrierIso loc s
  let t := e.symm ⟨(gSys.topTotal s).1, gSys.topTotal_coe s ▸ gSys.fiberTop_mem s⟩
  exact le_antisymm
    (gSys.sumLe_of_fiberLe (gSys.topTotal_coe s ▸ gSys.fiberLe_fiberTop
      (locEmbed_coe loc s _ ▸ loc.toSConnectedSystem.proj_mem_toSGluedSystem_carrier s _)))
    ((Subtype.ext ((locEmbed_coe loc s t).trans
      (congrArg Subtype.val (e.apply_symm_apply _)))).symm.trans_le
        ((locEmbed_le_iff loc s t _).mpr le_top))

private lemma locEmbed_covBy (s : S) {a b : loc.fiber s}
    (h : @CovBy (loc.fiber s) (loc.instLattice s).toLT a b) :
    locEmbed loc s a ⋖ locEmbed loc s b := by
  let gSys := loc.toSGluedSystem; let _ := loc.instLattice s; let e := locCarrierIso loc s
  refine gSys.covBy_total_iff.mpr ⟨s, ?_⟩; rw [locEmbed_coe, locEmbed_coe]
  exact gSys.fiberCovBy_of_subtype_covBy (e a).2 (e b).2 ((orderIso_covBy_iff e).mpr h)

private lemma locEmbed_eq_of_mapsTo {x y : S} (hxy : x ⋖ y) {a : loc.fiber x} {b : loc.fiber y}
    (h : (loc.covPhi hxy).MapsTo a b) : locEmbed loc x a = locEmbed loc y b := Subtype.ext <| by
  rw [locEmbed_coe, locEmbed_coe]
  exact (loc.toSConnectedSystem.proj_eq_proj_iff_mapsTo_of_le hxy.le a b).mpr
    (by change (loc.phi hxy.le).MapsTo a b; rw [loc.phi_covBy hxy]; exact h)

end

section
variable {L₀ L₁ : Type u} [Lattice L₀] [BoundedOrder L₀] [IsModularLattice L₀]
  [IsAtomistic L₀] [FiniteDimensionalOrder L₀] {hdim₀ : Order.krullDim L₀ = 3}
  {hsimp₀ : _root_.IsSimpleLattice L₀} [Lattice L₁] [BoundedOrder L₁] [IsModularLattice L₁]
  [IsAtomistic L₁] [FiniteDimensionalOrder L₁] {hdim₁ : Order.krullDim L₁ = 3}
  {hsimp₁ : _root_.IsSimpleLattice L₁} {g : Fin 4 → L₀} {hg : ∀ i, IsCoatom (g i)}
  {hg_gen : Sublattice.closure (Set.range g) = ⊤} {P : Fin 4 → L₁} {hP : ∀ i, IsAtom (P i)}
  {hP_gen : Sublattice.closure (Set.range P) = ⊤}

/-- Scoped `BoundedOrder` instance on `exampleTotal` with `⊥ = botTotal .bot` and
`⊤ = topTotal .top`. -/
noncomputable scoped instance instBoundedOrderExampleTotal :
    BoundedOrder (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) where
  bot := (exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen).botTotal .bot
  bot_le a := by
    let gSys := exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
    obtain ⟨s, has⟩ := gSys.exists_mem_carrier a
    exact (gSys.botTotal_mono (bot_le : .bot ≤ s)).trans
      (gSys.sumLe_of_fiberLe (gSys.botTotal_coe s ▸ gSys.fiberBot_fiberLe has))
  top := (exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen).topTotal .top
  le_top a := by
    let gSys := exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
    obtain ⟨s, has⟩ := gSys.exists_mem_carrier a
    exact gSys.sumLe_trans
      (gSys.sumLe_of_fiberLe (gSys.topTotal_coe s ▸ gSys.fiberLe_fiberTop has))
      (gSys.topTotal_mono (le_top : s ≤ .top))

/-- Scoped `FiniteDimensionalOrder` instance on each glued fiber of `exampleGlued`. -/
noncomputable scoped instance instExampleCarrierFiniteDimensional (s : ModularM (Fin 4)) :
    FiniteDimensionalOrder
      ((exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen).carrier s) :=
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  let _ := exampleInstLattice L₀ L₁ s
  @finiteDimensionalOrder_of_orderIso _ _ _ _ (locCarrierIso loc s).symm <| by
    cases s with
    | bot => exact ‹FiniteDimensionalOrder L₀›
    | top => exact ‹FiniteDimensionalOrder L₁›
    | atom i => exact finiteDimensionalOrder_midFiber.{u} i

private lemma exampleCarrier_isModular (s : ModularM (Fin 4)) :
    IsModularLattice
      ((exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen).carrier s) :=
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  let _ := exampleInstLattice L₀ L₁ s
  @isModularLattice_of_orderIso _ _ _ _ (locCarrierIso loc s).symm <| by
    cases s with
    | bot => exact ‹IsModularLattice L₀›
    | top => exact ‹IsModularLattice L₁›
    | atom i => exact isModularLattice_midFiber.{u} i

end

end SkeletonAndFibers

section ExampleProperties

private def comapCon {A B : Type*} [Lattice A] [Lattice B] (f : LatticeHom A B)
    (c : LatticeCon B) : LatticeCon A where
  r x y := c (f x) (f y)
  iseqv := ⟨fun _ ↦ c.refl _, fun h ↦ c.symm h, fun h1 h2 ↦ c.trans h1 h2⟩
  inf h1 h2 := by simpa [map_inf] using c.inf h1 h2
  sup h1 h2 := by simpa [map_sup] using c.sup h1 h2

private lemma collapse_of_simple {A B : Type*} [Lattice A] [Lattice B]
    (hsimp : _root_.IsSimpleLattice A) (f : LatticeHom A B) (c : LatticeCon B)
    {x y : A} (hne : x ≠ y) (hrel : c (f x) (f y)) : comapCon f c = ⊤ :=
  (hsimp _).resolve_left fun hbot ↦ by
    have h : comapCon f c x y := hrel; rw [hbot, LatticeCon.bot_apply] at h; exact hne h

private lemma hasBreadthLe_three_of_krullDim_le_three {M : Type*} [Lattice M]
    (hdim : Order.krullDim M ≤ 3) : _root_.Order.HasBreadthLE M 3 := by
  rw [SGluedSystem.hasBreadthLE_iff_isEmpty_orderEmbedding 3]
  refine ⟨fun e ↦ ?_⟩
  let s : LTSeries (Fin 4 → Bool) :=
    { length := 4, toFun := fun m i ↦ decide (i.1 < m.1)
      step := fun m ↦ Pi.lt_def.mpr ⟨fun i ↦ Bool.le_iff_imp.mpr
        fun hi ↦ decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true hi)), ⟨m, by simp⟩⟩ }
  have h43 : ((4 : ℕ) : WithBot ℕ∞) ≤ 3 :=
    (by simpa [s] using Order.LTSeries.length_le_krullDim (s.map e e.strictMono) :
      ((4 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim M).trans hdim
  norm_cast at h43

private lemma hasBreadthLe_three_midFiber (i : Fin 4) :
    _root_.Order.HasBreadthLE (MidFiber.{u} i) 3 := by
  rcases i with ⟨_ | k, hk⟩
  · change _root_.Order.HasBreadthLE (MidFiber.{u} 0) 3
    rw [OrderIso.hasBreadthLE_iff midFiberOrderIso0]
    exact hasBreadthLe_three_of_krullDim_le_three
      ((Order.krullDim_modularM_le_two (Fin 3)).trans (by norm_num))
  · have hsucc : (⟨k + 1, hk⟩ : Fin 4) = Fin.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := rfl
    rw [hsucc, OrderIso.hasBreadthLE_iff (midFiberOrderIsoSucc ⟨k, Nat.lt_of_succ_lt_succ hk⟩),
      SGluedSystem.hasBreadthLE_iff_isEmpty_orderEmbedding 3]
    exact ⟨fun e ↦ by have hc := Fintype.card_le_of_injective e e.injective; norm_num at hc⟩

section
variable (L₀ L₁ : Type u) [Lattice L₀] [BoundedOrder L₀] [IsModularLattice L₀]
  [IsAtomistic L₀] [FiniteDimensionalOrder L₀] (hdim₀ : Order.krullDim L₀ = 3)
  (hsimp₀ : _root_.IsSimpleLattice L₀) [Lattice L₁] [BoundedOrder L₁] [IsModularLattice L₁]
  [IsAtomistic L₁] [FiniteDimensionalOrder L₁] (hdim₁ : Order.krullDim L₁ = 3)
  (hsimp₁ : _root_.IsSimpleLattice L₁) (g : Fin 4 → L₀) (hg : ∀ i, IsCoatom (g i))
  (hg_gen : Sublattice.closure (Set.range g) = ⊤) (P : Fin 4 → L₁) (hP : ∀ i, IsAtom (P i))
  (hP_gen : Sublattice.closure (Set.range P) = ⊤)

/-- The five generators $e_0, e_1, e_2, e_3, e_4$ of Herrmann's Section 4 Example
(`Herr1973a-en.v3.tex`, p. 13, Fig. 1). -/
noncomputable def exampleGenerators :
    Fin 5 → exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen :=
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  ![locEmbed loc (.atom 0) midAtomE0, locEmbed loc (.atom 0) midAtomE1,
    locEmbed loc (.atom 1) (midAtomEJ 0), locEmbed loc (.atom 2) (midAtomEJ 1),
    locEmbed loc (.atom 3) (midAtomEJ 2)]

end

section
variable {L₀ L₁ : Type u} [Lattice L₀] [BoundedOrder L₀] [IsModularLattice L₀]
  [IsAtomistic L₀] [FiniteDimensionalOrder L₀] {hdim₀ : Order.krullDim L₀ = 3}
  {hsimp₀ : _root_.IsSimpleLattice L₀} [Lattice L₁] [BoundedOrder L₁] [IsModularLattice L₁]
  [IsAtomistic L₁] [FiniteDimensionalOrder L₁] {hdim₁ : Order.krullDim L₁ = 3}
  {hsimp₁ : _root_.IsSimpleLattice L₁} {g : Fin 4 → L₀} {hg : ∀ i, IsCoatom (g i)}
  {hg_gen : Sublattice.closure (Set.range g) = ⊤} {P : Fin 4 → L₁} {hP : ∀ i, IsAtom (P i)}
  {hP_gen : Sublattice.closure (Set.range P) = ⊤}

private lemma exampleTotal_embed_glued (i : Fin 4) :
    let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
    let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
    (locEmbed loc (.atom i) ⊥ = locEmbed loc .bot (g i) ∧
      locEmbed loc (.atom i) (midAtomA i) = locEmbed loc .bot ⊤) ∧
    (locEmbed loc (.atom i) (midAtomA i) = locEmbed loc .top ⊥ ∧
      locEmbed loc (.atom i) ⊤ = locEmbed loc .top (P i)) := by
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
  have hcb : (ModularM.bot : ModularM (Fin 4)) ⋖ .atom i :=
    modularM_fin4_covBy_iff.mpr (Or.inl ⟨rfl, i, rfl⟩)
  have hct : (ModularM.atom i : ModularM (Fin 4)) ⋖ .top :=
    modularM_fin4_covBy_iff.mpr (Or.inr ⟨i, rfl, rfl⟩)
  exact ⟨⟨(locEmbed_eq_of_mapsTo loc hcb
      ((twoPointStepIso_mapsTo_iff (hg i) (midAtomA_isAtom i)).mpr (Or.inl ⟨rfl, rfl⟩))).symm,
    (locEmbed_eq_of_mapsTo loc hcb
      ((twoPointStepIso_mapsTo_iff (hg i) (midAtomA_isAtom i)).mpr (Or.inr ⟨rfl, rfl⟩))).symm⟩,
    ⟨locEmbed_eq_of_mapsTo loc hct
      ((twoPointStepIso_mapsTo_iff (midAtomA_isCoatom i) (hP i)).mpr (Or.inl ⟨rfl, rfl⟩)),
    locEmbed_eq_of_mapsTo loc hct
      ((twoPointStepIso_mapsTo_iff (midAtomA_isCoatom i) (hP i)).mpr (Or.inr ⟨rfl, rfl⟩))⟩⟩

/-- The $S$-glued system of the Section 4 Example is strongly (self-dually) monotone. -/
theorem exampleGlued_isStronglyMonotone :
    (exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁
      g hg hg_gen P hP hP_gen).IsStronglyMonotone := by
  rw [(exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁
    g hg hg_gen P hP hP_gen).toSGluedSystem_isStronglyMonotone_iff]
  intro x y hxy
  rcases modularM_fin4_covBy_iff.mp hxy with ⟨rfl, i, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
    [let _ := instLatticeMidFiber.{u} i; let _ := instLatticeMidFiber.{u} i] <;>
    [let _ := instBoundedOrderMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i] <;>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    dsimp [exampleLocallySystem, exampleCovPhi, twoPointStepIso] at h
  · exact (midAtomA_isCoatom i).1 (le_antisymm le_top (Set.mem_Iic.mp (h ▸ Set.mem_univ _)))
  · have hbot : g i = ⊥ := le_bot_iff.mp (Set.mem_Ici.mp (h ▸ Set.mem_univ (⊥ : L₀)))
    have hr := rank_coatom_eq_two hdim₀ (hg i); rw [hbot, Order.rank_bot] at hr; omega
  · have htop : P i = ⊤ := le_antisymm le_top (Set.mem_Iic.mp (h ▸ Set.mem_univ (⊤ : L₁)))
    have hr := rank_atom_eq_one (hP i); rw [htop, rank_top_eq_three hdim₁] at hr; omega
  · exact (midAtomA_isAtom i).1 (le_bot_iff.mp (Set.mem_Ici.mp (h ▸ Set.mem_univ _)))

/-- The total lattice `exampleTotal` is modular (`Theorem 3.2`). -/
theorem exampleTotal_isModularLattice :
    IsModularLattice (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) :=
  (exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁
    g hg hg_gen P hP hP_gen).isModularLattice_total exampleCarrier_isModular

/-- The total lattice `exampleTotal` is finite-dimensional (`Translator's Note 1`). -/
theorem exampleTotal_finiteDimensionalOrder :
    FiniteDimensionalOrder
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) :=
  (exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁
    g hg hg_gen P hP hP_gen).finiteDimensionalOrder_total_of_isModularLattice
    exampleCarrier_isModular

/-- The total lattice `exampleTotal` has length (Krull dimension) `6`. -/
theorem exampleTotal_krullDim :
    Order.krullDim
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) = 6 := by
  let _ := exampleTotal_isModularLattice (L₀ := L₀) (L₁ := L₁) (hdim₀ := hdim₀) (hsimp₀ := hsimp₀)
    (hdim₁ := hdim₁) (hsimp₁ := hsimp₁) (g := g) (hg := hg) (hg_gen := hg_gen)
    (P := P) (hP := hP) (hP_gen := hP_gen)
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  let ι0 : LatticeHom L₀ loc.toSGluedSystem.Total := locEmbed loc .bot
  let ι1 : LatticeHom L₁ loc.toSGluedSystem.Total := locEmbed loc .top
  let _ := instLatticeMidFiber.{u} 0; let _ := instBoundedOrderMidFiber.{u} 0
  let ιM0 : LatticeHom (MidFiber.{u} 0) loc.toSGluedSystem.Total := locEmbed loc (.atom 0)
  have hg0_ne : g 0 ≠ ⊥ := fun h ↦ by
    have hr := rank_coatom_eq_two hdim₀ (hg 0); rw [h, Order.rank_bot] at hr; omega
  obtain ⟨q₀, hq₀_at, hq₀_le⟩ := (eq_bot_or_exists_atom_le (g 0)).resolve_left hg0_ne
  have hP01_ne : P 0 ≠ P 1 := (projPlane_atoms_injective hdim₁ hsimp₁ P hP hP_gen).ne (by decide)
  have hq₀_cov : q₀ ⋖ g 0 := Order.covBy_iff_le_and_rank_eq_add_one.mpr
    ⟨hq₀_le, by rw [rank_atom_eq_one hq₀_at, rank_coatom_eq_two hdim₀ (hg 0)]⟩
  have hP0_cov : P 0 ⋖ P 0 ⊔ P 1 := Order.covBy_iff_le_and_rank_eq_add_one.mpr
    ⟨le_sup_left, by rw [rank_atom_eq_one (hP 0), rank_sup_two_atoms (hP 0) (hP 1) hP01_ne]⟩
  have hP01_cov : P 0 ⊔ P 1 ⋖ ⊤ :=
    covBy_top_of_rank_two hdim₁ (rank_sup_two_atoms (hP 0) (hP 1) hP01_ne)
  let c : Fin 7 → exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen :=
    ![ι0 ⊥, ι0 q₀, ι0 (g 0), ιM0 (midAtomA 0), ι1 (P 0), ι1 (P 0 ⊔ P 1), ι1 ⊤]
  have hc_step (i : Fin 6) : c i.castSucc ⋖ c i.succ := by
    have hbot0 : ιM0 ⊥ = ι0 (g 0) := (exampleTotal_embed_glued 0).1.1
    have htop0 : ιM0 ⊤ = ι1 (P 0) := (exampleTotal_embed_glued 0).2.2
    fin_cases i
    · exact locEmbed_covBy loc .bot hq₀_at.bot_covBy
    · exact locEmbed_covBy loc .bot hq₀_cov
    · change ι0 (g 0) ⋖ ιM0 (midAtomA 0)
      rw [← hbot0]; exact locEmbed_covBy loc (.atom 0) (midAtomA_isAtom 0).bot_covBy
    · change ιM0 (midAtomA 0) ⋖ ι1 (P 0)
      rw [← htop0]; exact locEmbed_covBy loc (.atom 0) (midAtomA_isCoatom 0).covBy_top
    · exact locEmbed_covBy loc .top hP0_cov
    · exact locEmbed_covBy loc .top hP01_cov
  exact (ModularLattice.krullDim_compositionSeries ⟨6, c, hc_step⟩
    (by change ι0 ⊥ = loc.toSGluedSystem.botTotal .bot; exact locEmbed_bot loc .bot)
    (by change ι1 ⊤ = loc.toSGluedSystem.topTotal .top; exact locEmbed_top loc .top)).symm

/-- The total lattice `exampleTotal` has `Order.rank ⊤ = 6`. -/
theorem exampleTotal_rank_top :
    let _ : FiniteDimensionalOrder
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) :=
      exampleTotal_finiteDimensionalOrder
    Order.rank
      (⊤ : exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) = 6 := by
  let _ : FiniteDimensionalOrder
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) :=
    exampleTotal_finiteDimensionalOrder
  exact Nat.cast_injective <| WithBot.coe_injective <|
    (congrArg WithBot.some (Order.coe_rank (⊤ : _))).trans
      (by rw [Order.height_top_eq_krullDim, exampleTotal_krullDim]; rfl)

/-- The total lattice `exampleTotal` has breadth `3` (`HasBreadthLE _ 3 ∧ ¬ HasBreadthLE _ 2`). -/
theorem exampleTotal_breadth :
    _root_.Order.HasBreadthLE
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) 3 ∧
    ¬ _root_.Order.HasBreadthLE
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) 2 := by
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  refine ⟨loc.toSGluedSystem.hasBreadthLe_total fun s ↦ ?_, ?_⟩
  · let _ := exampleInstLattice L₀ L₁ s
    rw [OrderIso.hasBreadthLE_iff (locCarrierIso loc s).symm]
    cases s with
    | bot => exact hasBreadthLe_three_of_krullDim_le_three hdim₀.le
    | top => exact hasBreadthLe_three_of_krullDim_le_three hdim₁.le
    | atom i => exact hasBreadthLe_three_midFiber i
  · rw [SGluedSystem.hasBreadthLE_iff_isEmpty_orderEmbedding 2]
    let G := Order.ProjectiveGeometry.ofLattice L₀
    let _ := Order.ProjectiveGeometry.finiteDimensionalOrder_subspace_ofLattice (L := L₀)
    let _ := Order.wellFoundedLT_of_finiteDimensionalOrder (L := L₀)
    let _ := Order.wellFoundedGT_of_finiteDimensionalOrder (L := L₀)
    have hrank : 3 ≤ Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) := by
      have h3 : Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) = 3 :=
        Nat.cast_injective <| WithBot.coe_injective <| by
          rw [Order.ProjectiveGeometry.Subspace.coe_rank_top G,
            ← Order.krullDim_eq_of_orderIso (Order.ProjectiveGeometry.subspaceOrderIso (L := L₀)),
            hdim₀]; rfl
      omega
    obtain ⟨e_sub⟩ := Order.ProjectiveGeometry.exists_orderEmbedding_bool_of_rank_ge G hrank
    let e_L₀ : (Fin 3 → Bool) ↪o L₀ :=
      e_sub.trans (Order.ProjectiveGeometry.subspaceOrderIso (L := L₀)).symm.toOrderEmbedding
    exact not_isEmpty_iff.mpr ⟨⟨⟨fun b ↦ locEmbed loc .bot (e_L₀ b),
      fun _ _ h ↦ e_L₀.injective (locEmbed_injective loc .bot h)⟩,
      fun {_ _} ↦ (locEmbed_le_iff loc .bot _ _).trans e_L₀.map_rel_iff⟩⟩

private lemma boolProd_collapse {L : Type*} [Lattice L] (f : LatticeHom (Bool × Bool) L)
    (c : LatticeCon L) {a b : Bool × Bool} (hab : a < b) (hrel : c (f a) (f b)) :
    c (f (false, false)) (f (false, true)) ∨ c (f (false, true)) (f (true, true)) := by
  have hsup : c (f (a ⊔ (false, true))) (f (b ⊔ (false, true))) := by
    rw [map_sup f, map_sup f]; exact c.sup hrel (c.refl _)
  have hinf : c (f (a ⊓ (false, true))) (f (b ⊓ (false, true))) := by
    rw [map_inf f, map_inf f]; exact c.inf hrel (c.refl _)
  rcases hab with ⟨⟨h1, h2⟩, hnot⟩
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    simp only [Bool.le_iff_imp] at h1 h2 hnot <;> simp at h1 h2 hnot <;>
    first | exact Or.inl hrel | exact Or.inr hrel | exact Or.inr hsup | exact Or.inl hinf

/-- The total lattice `exampleTotal` is simple (`_root_.IsSimpleLattice`). -/
theorem exampleTotal_isSimpleLattice :
    _root_.IsSimpleLattice
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) := by
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  let gSys := loc.toSGluedSystem
  let _ := exampleTotal_finiteDimensionalOrder (L₀ := L₀) (L₁ := L₁) (hdim₀ := hdim₀)
    (hsimp₀ := hsimp₀) (hdim₁ := hdim₁) (hsimp₁ := hsimp₁) (g := g) (hg := hg)
    (hg_gen := hg_gen) (P := P) (hP := hP) (hP_gen := hP_gen)
  let ι0 : LatticeHom L₀ gSys.Total := locEmbed loc .bot
  let ι1 : LatticeHom L₁ gSys.Total := locEmbed loc .top
  let ιM (i : Fin 4) : LatticeHom (MidFiber.{u} i) gSys.Total :=
    let _ := instLatticeMidFiber.{u} i; locEmbed loc (.atom i)
  let _ := instLatticeMidFiber.{u} 0; let _ := instBoundedOrderMidFiber.{u} 0
  let ιM3 : LatticeHom (ModularM (Fin 3)) gSys.Total :=
    (ιM 0).comp (orderIsoToLatticeHom midFiberOrderIso0.symm)
  intro c; by_cases hc_bot : c = ⊥
  · exact Or.inl hc_bot
  · right
    have collapse0 {i : Fin 4} (h : c (ι0 (g i)) (ι0 ⊤)) : c (ι0 ⊥) (ι0 ⊤) := by
      change comapCon ι0 c ⊥ ⊤; rw [collapse_of_simple hsimp₀ ι0 c (hg i).1 h]; trivial
    have collapse1 {i : Fin 4} (h : c (ι1 ⊥) (ι1 (P i))) : c (ι1 ⊥) (ι1 ⊤) := by
      change comapCon ι1 c ⊥ ⊤; rw [collapse_of_simple hsimp₁ ι1 c (hP i).1.symm h]; trivial
    have h_bot (i : Fin 4) :
        let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
        ιM i ⊥ = ι0 (g i) ∧ ιM i (midAtomA i) = ι0 ⊤ := (exampleTotal_embed_glued i).1
    have h_top (i : Fin 4) :
        let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
        ιM i (midAtomA i) = ι1 ⊥ ∧ ιM i ⊤ = ι1 (P i) := (exampleTotal_embed_glued i).2
    have collapseM3 {a b : ModularM (Fin 3)} (hab : a ≠ b) (hrel : c (ιM3 a) (ιM3 b)) :
        c (ι0 ⊥) (ι0 ⊤) ∧ c (ι1 ⊥) (ι1 ⊤) := by
      have hm := collapse_of_simple ModularM.isSimpleLattice_fin_three ιM3 c hab hrel
      have h0 : c (ιM 0 ⊥) (ιM 0 (midAtomA 0)) := by
        change comapCon ιM3 c ModularM.bot (ModularM.atom 2); rw [hm]; trivial
      have h1 : c (ιM 0 (midAtomA 0)) (ιM 0 ⊤) := by
        change comapCon ιM3 c (ModularM.atom 2) ModularM.top; rw [hm]; trivial
      rw [(h_bot 0).1, (h_bot 0).2] at h0; rw [(h_top 0).1, (h_top 0).2] at h1
      exact ⟨collapse0 h0, collapse1 h1⟩
    have step0 (h0 : c (ι0 ⊥) (ι0 ⊤)) : c (ι1 ⊥) (ι1 ⊤) := by
      have hg0 : c (ι0 (g 0)) (ι0 ⊤) := by
        have hinf := c.inf h0 (c.refl (ι0 (g 0)))
        rw [← map_inf ι0, ← map_inf ι0, bot_inf_eq, top_inf_eq] at hinf
        exact c.trans (c.symm hinf) h0
      rw [← (h_bot 0).1, ← (h_bot 0).2] at hg0; exact (collapseM3 (by decide) hg0).2
    have step1 (h1 : c (ι1 ⊥) (ι1 ⊤)) : c (ι0 ⊥) (ι0 ⊤) := by
      have hP0 : c (ι1 ⊥) (ι1 (P 0)) := by
        have hinf := c.inf h1 (c.refl (ι1 (P 0)))
        rwa [← map_inf ι1, ← map_inf ι1, bot_inf_eq, top_inf_eq] at hinf
      rw [← (h_top 0).1, ← (h_top 0).2] at hP0; exact (collapseM3 (by decide) hP0).1
    have hbt : c ⊥ ⊤ := by
      obtain ⟨u, v, huv_rel, huv_ne⟩ : ∃ u v, c u v ∧ u ≠ v := by
        by_contra! hall
        exact hc_bot (LatticeCon.ext fun x y ↦ ⟨hall x y, fun h ↦ h ▸ c.refl x⟩)
      have hlt : u ⊓ v < u ⊔ v := inf_le_sup.lt_of_ne fun h ↦ huv_ne
        (le_antisymm (le_sup_left.trans (h ▸ inf_le_right))
          (le_sup_right.trans (h ▸ inf_le_left)))
      obtain ⟨w, huw_cov, hw_le⟩ := exists_covBy_le_of_lt hlt
      have hcw : c (u ⊓ v) w := by
        have h1 := c.inf (c.r_inf_sup_iff.mpr huv_rel) (c.refl w)
        rwa [inf_eq_left.mpr huw_cov.le, inf_eq_right.mpr hw_le] at h1
      obtain ⟨s, hcov_s⟩ := gSys.covBy_total_iff.mp huw_cov
      obtain ⟨a, ha⟩ := loc.toSConnectedSystem.mem_quotCarrier.mp
        ((SConnectedSystem.toSGluedSystem_carrier _ s) ▸ gSys.fiberCovBy_mem_left hcov_s)
      obtain ⟨b, hb⟩ := loc.toSConnectedSystem.mem_quotCarrier.mp
        ((SConnectedSystem.toSGluedSystem_carrier _ s) ▸ gSys.fiberCovBy_mem_right hcov_s)
      have hca : locEmbed loc s a = u ⊓ v := Subtype.ext ((locEmbed_coe loc s a).trans ha)
      have hcb : locEmbed loc s b = w := Subtype.ext ((locEmbed_coe loc s b).trans hb)
      have hcab : c (locEmbed loc s a) (locEmbed loc s b) := hca ▸ hcb ▸ hcw
      have hab_ne : a ≠ b := fun h ↦ huw_cov.ne (hca.symm.trans (h ▸ hcb))
      have hd : c (ι0 ⊥) (ι0 ⊤) ∨ c (ι1 ⊥) (ι1 ⊤) := by
        cases s with
        | bot => exact Or.inl (by
            change comapCon ι0 c ⊥ ⊤; rw [collapse_of_simple hsimp₀ ι0 c hab_ne hcab]; trivial)
        | top => exact Or.inr (by
            change comapCon ι1 c ⊥ ⊤; rw [collapse_of_simple hsimp₁ ι1 c hab_ne hcab]; trivial)
        | atom i =>
          let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
          have hab_lt : a < b := ((locEmbed_le_iff loc (.atom i) a b).mp
            (hca.symm ▸ hcb.symm ▸ huw_cov.le)).lt_of_ne hab_ne
          rcases i with ⟨_ | k, hk⟩
          · exact Or.inl (collapseM3 (fun h ↦ hab_ne (ULift.ext h)) hcab).1
          · let j : Fin 4 := ⟨k + 1, hk⟩
            let _ := instLatticeMidFiber.{u} j; let _ := instBoundedOrderMidFiber.{u} j
            let e := midFiberOrderIsoSucc.{u} ⟨k, Nat.lt_of_succ_lt_succ hk⟩
            let f : LatticeHom (Bool × Bool) gSys.Total :=
              (locEmbed loc (.atom j)).comp (orderIsoToLatticeHom e.symm)
            rcases boolProd_collapse f c (e.lt_iff_lt.mpr hab_lt) hcab with h0 | h1
            · change c (ιM j ⊥) (ιM j (midAtomA j)) at h0
              rw [(h_bot j).1, (h_bot j).2] at h0; exact Or.inl (collapse0 h0)
            · change c (ιM j (midAtomA j)) (ιM j ⊤) at h1
              rw [(h_top j).1, (h_top j).2] at h1; exact Or.inr (collapse1 h1)
      have hmid : ι0 ⊤ = ι1 ⊥ := (h_bot 0).2.symm.trans (h_top 0).1
      rw [show (⊥ : gSys.Total) = ι0 ⊥ from (locEmbed_bot loc .bot).symm,
        show (⊤ : gSys.Total) = ι1 ⊤ from (locEmbed_top loc .top).symm]
      exact hd.elim (fun h0 ↦ c.trans h0 (hmid ▸ step0 h0))
        (fun h1 ↦ c.trans (step1 h1) (hmid ▸ h1))
    exact LatticeCon.ext fun x y ↦ iff_of_true (c.trans (c.symm (by
      simpa using c.inf hbt (c.refl x))) (by simpa using c.inf hbt (c.refl y))) trivial

/-- The total lattice `exampleTotal` is $5$-generated by $\{e_0, e_1, e_2, e_3, e_4\}$. -/
theorem exampleTotal_fiveGenerated :
    Sublattice.closure (Set.range
      (exampleGenerators L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen)) = ⊤ := by
  let loc := exampleLocallySystem L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen
  let ι0 : LatticeHom L₀ loc.toSGluedSystem.Total := locEmbed loc .bot
  let ι1 : LatticeHom L₁ loc.toSGluedSystem.Total := locEmbed loc .top
  let ιM (i : Fin 4) : LatticeHom (MidFiber.{u} i) loc.toSGluedSystem.Total :=
    let _ := instLatticeMidFiber.{u} i; locEmbed loc (.atom i)
  have h_bot (i : Fin 4) :
      let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
      ιM i ⊥ = ι0 (g i) ∧ ιM i (midAtomA i) = ι0 ⊤ := (exampleTotal_embed_glued i).1
  have h_top (i : Fin 4) :
      let _ := instLatticeMidFiber.{u} i; let _ := instBoundedOrderMidFiber.{u} i
      ιM i (midAtomA i) = ι1 ⊥ ∧ ιM i ⊤ = ι1 (P i) := (exampleTotal_embed_glued i).2
  let K := Sublattice.closure (Set.range
    (exampleGenerators L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen))
  have hgen_mem (i : Fin 4) : ιM i (midGenAtom i) ∈ K := by
    fin_cases i
    exacts [Sublattice.subset_closure _ ⟨0, rfl⟩, Sublattice.subset_closure _ ⟨2, rfl⟩,
      Sublattice.subset_closure _ ⟨3, rfl⟩, Sublattice.subset_closure _ ⟨4, rfl⟩]
  have he1_mem : ιM 0 midAtomE1 ∈ K := Sublattice.subset_closure _ ⟨1, rfl⟩
  have hsup_gen {u v : Fin 4} (huv : u ≠ v) :
      ιM u (midGenAtom u) ⊔ ιM v (midGenAtom v) = ι1 (P u ⊔ P v) := by
    have h_sup_bot (w : Fin 4) : ιM w (midGenAtom w) ⊔ ι1 ⊥ = ι1 (P w) := by
      let _ := instLatticeMidFiber.{u} w; let _ := instBoundedOrderMidFiber.{u} w
      rw [← (h_top w).1, ← map_sup (ιM w), midGenAtom_sup_midAtomA w, (h_top w).2]
    refine le_antisymm (sup_le
      (by rw [map_sup ι1, ← h_sup_bot u]; exact le_sup_left.trans le_sup_left)
      (by rw [map_sup ι1, ← h_sup_bot v]; exact le_sup_left.trans le_sup_right)) ?_
    have hc_le : ι1 ⊥ ≤ ιM u (midGenAtom u) ⊔ ιM v (midGenAtom v) := by
      rw [show ι1 ⊥ = loc.toSGluedSystem.botTotal .top from locEmbed_bot loc .top,
        ← ModularM.atom_sup_atom_of_ne huv, ← loc.toSGluedSystem.botTotal_sup_botTotal]
      exact sup_le
        (locEmbed_bot loc (.atom u) ▸ ((locEmbed_le_iff loc (.atom u) _ _).mpr bot_le).trans
          le_sup_left)
        (locEmbed_bot loc (.atom v) ▸ ((locEmbed_le_iff loc (.atom v) _ _).mpr bot_le).trans
          le_sup_right)
    rw [map_sup ι1]
    exact sup_le (h_sup_bot u ▸ sup_le le_sup_left hc_le)
      (h_sup_bot v ▸ sup_le le_sup_right hc_le)
  have hP_mem (u : Fin 4) : ι1 (P u) ∈ K := by
    obtain ⟨v, w, huv, hvw, huw⟩ : ∃ v w : Fin 4, u ≠ v ∧ v ≠ w ∧ u ≠ w :=
      (by decide : ∀ u : Fin 4, ∃ v w : Fin 4, u ≠ v ∧ v ≠ w ∧ u ≠ w) u
    rw [← projPlane_line_inter hdim₁ hsimp₁ P hP hP_gen huv hvw huw, map_inf ι1]
    exact K.infClosed (hsup_gen huv ▸ K.supClosed (hgen_mem u) (hgen_mem v))
      (hsup_gen huw ▸ K.supClosed (hgen_mem u) (hgen_mem w))
  have hL1_mem (x : L₁) : ι1 x ∈ K := Sublattice.closure_induction (s := Set.range P)
    (p := fun y ↦ ι1 y ∈ K) (fun _ ⟨u, hu⟩ ↦ hu ▸ hP_mem u)
    (fun _ _ a b ↦ by rw [map_sup ι1]; exact K.supClosed a b)
    (fun _ _ a b ↦ by rw [map_inf ι1]; exact K.infClosed a b) (hP_gen ▸ Sublattice.mem_top x)
  have hc_mem : ι1 ⊥ ∈ K := hL1_mem ⊥
  have hg_mem (u : Fin 4) : ι0 (g u) ∈ K := by
    let _ := instLatticeMidFiber.{u} u; let _ := instBoundedOrderMidFiber.{u} u
    have hmem : ιM u (midGenAtom u) ⊓ ιM u (midAtomA u) ∈ K := by
      rw [(h_top u).1]; exact K.infClosed (hgen_mem u) hc_mem
    rwa [← map_inf (ιM u), midGenAtom_inf_midAtomA u, (h_bot u).1] at hmem
  have hL0_mem (y : L₀) : ι0 y ∈ K := Sublattice.closure_induction (s := Set.range g)
    (p := fun z ↦ ι0 z ∈ K) (fun _ ⟨u, hu⟩ ↦ hu ▸ hg_mem u)
    (fun _ _ a b ↦ by rw [map_sup ι0]; exact K.supClosed a b)
    (fun _ _ a b ↦ by rw [map_inf ι0]; exact K.infClosed a b) (hg_gen ▸ Sublattice.mem_top y)
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨s, hzs⟩ := loc.toSGluedSystem.exists_mem_carrier z
  obtain ⟨a, ha⟩ := loc.toSConnectedSystem.mem_quotCarrier.mp
    ((SConnectedSystem.toSGluedSystem_carrier _ s) ▸ hzs)
  rw [show z = locEmbed loc s a from Subtype.ext ((locEmbed_coe loc s a).trans ha).symm]
  cases s with
  | bot => exact hL0_mem a
  | top => exact hL1_mem a
  | atom i =>
    rcases i with ⟨_ | k, hk⟩
    · let _ := instLatticeMidFiber.{u} 0; let _ := instBoundedOrderMidFiber.{u} 0
      change ιM 0 a ∈ K
      rcases midFiber0_eq_cases a with h | h | h | h | h <;> rw [h]
      exacts [(h_bot 0).1 ▸ hL0_mem (g 0), hgen_mem 0, he1_mem,
        (h_top 0).1 ▸ hc_mem, (h_top 0).2 ▸ hP_mem 0]
    · let k' : Fin 3 := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      let _ := instLatticeMidFiber.{u} k'.succ; let _ := instBoundedOrderMidFiber.{u} k'.succ
      change ιM k'.succ a ∈ K
      rcases midFiberSucc_eq_cases k' a with h | h | h | h <;> rw [h]
      exacts [(h_bot k'.succ).1 ▸ hL0_mem (g k'.succ), hgen_mem k'.succ,
        (h_top k'.succ).1 ▸ hc_mem, (h_top k'.succ).2 ▸ hP_mem k'.succ]

/-- Combined Section 4 Example theorem: `exampleTotal` is a strongly monotone $S$-glued sum
producing a simple modular finite-dimensional lattice of length `6`, breadth `3`, and `5`
generators. -/
theorem exampleTotal_properties :
    (exampleGlued L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen).IsStronglyMonotone ∧
    IsModularLattice (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) ∧
    FiniteDimensionalOrder
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) ∧
    Order.krullDim (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) = 6 ∧
    (_root_.Order.HasBreadthLE
        (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) 3 ∧
      ¬ _root_.Order.HasBreadthLE
        (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) 2) ∧
    _root_.IsSimpleLattice
      (exampleTotal L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen) ∧
    Sublattice.closure (Set.range
      (exampleGenerators L₀ L₁ hdim₀ hsimp₀ hdim₁ hsimp₁ g hg hg_gen P hP hP_gen)) = ⊤ :=
  ⟨exampleGlued_isStronglyMonotone, exampleTotal_isModularLattice,
    exampleTotal_finiteDimensionalOrder, exampleTotal_krullDim,
    exampleTotal_breadth, exampleTotal_isSimpleLattice, exampleTotal_fiveGenerated⟩

end

end ExampleProperties

section FanoPlaneWitness

/-- The Fano plane submodule lattice `Submodule (ZMod 2) (Fin 3 → ZMod 2)`. -/
abbrev FanoLattice : Type := Submodule (ZMod 2) (Fin 3 → ZMod 2)

/-- The dual Fano plane lattice `(Submodule (ZMod 2) (Fin 3 → ZMod 2))ᵒᵈ`. -/
abbrev FanoDualLattice : Type := (Submodule (ZMod 2) (Fin 3 → ZMod 2))ᵒᵈ

private def fanoVec : Fin 4 → (Fin 3 → ZMod 2)
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![1, 1, 1]

/-- Four generating atoms $P_0, P_1, P_2, P_3$ of the Fano plane `FanoLattice`. -/
def fanoP (i : Fin 4) : FanoLattice := Submodule.span (ZMod 2) {fanoVec i}

/-- Four generating coatoms $g_0, g_1, g_2, g_3$ of the dual Fano plane `FanoDualLattice`. -/
def fanoG (i : Fin 4) : FanoDualLattice := OrderDual.toDual (fanoP i)

/-- Each `fanoP i` is an atom in `FanoLattice`. -/
theorem isAtom_fanoP (i : Fin 4) : IsAtom (fanoP i) := by
  have hv : fanoVec i ≠ 0 := (by decide : ∀ i : Fin 4, fanoVec i ≠ 0) i
  refine ⟨Submodule.span_singleton_eq_bot.not.mpr hv, fun K hK ↦ ?_⟩; by_contra hbot
  obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hK.le huK)
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
  · exact hu0 (by rw [← hc, zero_smul])
  · rw [one_smul] at hc
    exact hK.ne (le_antisymm hK.le ((Submodule.span_singleton_le_iff_mem _ K).mpr (hc ▸ huK)))

/-- Each `fanoG i` is a coatom in `FanoDualLattice`. -/
theorem isCoatom_fanoG (i : Fin 4) : IsCoatom (fanoG i) :=
  isCoatom_dual_iff_isAtom.mpr (isAtom_fanoP i)

private lemma fano_vec_mem_sup_iff {a b u : Fin 3 → ZMod 2} :
    u ∈ Submodule.span (ZMod 2) {a} ⊔ Submodule.span (ZMod 2) {b} ↔
    ∃ c₁ c₂ : ZMod 2, u = c₁ • a + c₂ • b := by
  simp only [Submodule.mem_sup, Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨_, ⟨c₁, rfl⟩, _, ⟨c₂, rfl⟩, rfl⟩; exact ⟨c₁, c₂, rfl⟩,
    by rintro ⟨c₁, c₂, rfl⟩; exact ⟨c₁ • a, ⟨c₁, rfl⟩, c₂ • b, ⟨c₂, rfl⟩, rfl⟩⟩

/-- The four points `fanoP` generate the full Fano plane `FanoLattice` as a sublattice. -/
theorem fanoP_closure_eq_top : Sublattice.closure (Set.range fanoP) = ⊤ := by
  let K := Sublattice.closure (Set.range fanoP)
  have hP_mem : ∀ i : Fin 4, fanoP i ∈ K := fun i ↦ Sublattice.subset_closure _ ⟨i, rfl⟩
  have hbot : (⊥ : FanoLattice) ∈ K := by
    have hinf : fanoP 0 ⊓ fanoP 1 = ⊥ :=
      (isAtom_fanoP 0).inf_eq_bot_of_ne (isAtom_fanoP 1) fun heq ↦ by
        have hmem : fanoVec 0 ∈ fanoP 1 := heq ▸ Submodule.mem_span_singleton_self (fanoVec 0)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        have h0 := congrFun hc 0
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl <;> simp [fanoVec] at h0
    rw [← hinf]; exact K.infClosed (hP_mem 0) (hP_mem 1)
  have h_inter (v : Fin 3 → ZMod 2) {i j k l : Fin 4}
      (hv1 : ∃ c₁ c₂ : ZMod 2, v = c₁ • fanoVec i + c₂ • fanoVec j)
      (hv2 : ∃ d₁ d₂ : ZMod 2, v = d₁ • fanoVec k + d₂ • fanoVec l)
      (hc : ∀ u : Fin 3 → ZMod 2, (∃ c₁ c₂ : ZMod 2, u = c₁ • fanoVec i + c₂ • fanoVec j) →
        (∃ d₁ d₂ : ZMod 2, u = d₁ • fanoVec k + d₂ • fanoVec l) → ∃ c : ZMod 2, u = c • v) :
      Submodule.span (ZMod 2) {v} ∈ K := by
    rw [← show (fanoP i ⊔ fanoP j) ⊓ (fanoP k ⊔ fanoP l) = Submodule.span (ZMod 2) {v} from
      le_antisymm (fun _ hu ↦ by
          obtain ⟨c, hc'⟩ := hc _ (fano_vec_mem_sup_iff.mp hu.1) (fano_vec_mem_sup_iff.mp hu.2)
          exact hc' ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v))
        ((Submodule.span_singleton_le_iff_mem v _).mpr
          ⟨fano_vec_mem_sup_iff.mpr hv1, fano_vec_mem_sup_iff.mpr hv2⟩)]
    exact K.infClosed (K.supClosed (hP_mem i) (hP_mem j)) (K.supClosed (hP_mem k) (hP_mem l))
  have hall_vec : ∀ v : Fin 3 → ZMod 2, Submodule.span (ZMod 2) {v} ∈ K := fun v ↦ by
    rcases (by decide : ∀ v : Fin 3 → ZMod 2, v = 0 ∨ v = fanoVec 0 ∨ v = fanoVec 1 ∨
        v = fanoVec 2 ∨ v = fanoVec 3 ∨ v = ![1, 1, 0] ∨ v = ![1, 0, 1] ∨ v = ![0, 1, 1]) v with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by simpa using hbot, hP_mem 0, hP_mem 1, hP_mem 2, hP_mem 3,
      h_inter _ (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide),
      h_inter _ (i := 0) (j := 2) (k := 1) (l := 3) (by decide) (by decide) (by decide),
      h_inter _ (i := 1) (j := 2) (k := 0) (l := 3) (by decide) (by decide) (by decide)]
  refine eq_top_iff.mpr fun W _ ↦ ?_; classical
  let S : Finset (Fin 3 → ZMod 2) := Finset.univ.filter fun v ↦ v ∈ W
  rw [show W = S.sup fun v ↦ Submodule.span (ZMod 2) {v} from le_antisymm
    (fun v hv ↦ IsConcreteLE.le_iff.mp (Finset.le_sup (f := fun u ↦ Submodule.span (ZMod 2) {u})
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)) (Submodule.mem_span_singleton_self v))
    (Finset.sup_le fun v hv ↦ (Submodule.span_singleton_le_iff_mem v W).mpr
      (Finset.mem_filter.mp hv).2)]
  exact Finset.sup_induction (p := (· ∈ K)) hbot (fun _ a _ b ↦ K.supClosed a b) fun v _ ↦
    hall_vec v

/-- The four lines `fanoG` generate the dual Fano plane `FanoDualLattice` as a sublattice. -/
theorem fanoG_closure_eq_top : Sublattice.closure (Set.range fanoG) = ⊤ := by
  change Sublattice.closure (Set.range (OrderDual.toDual ∘ fanoP)) = ⊤
  rw [Set.range_comp]; exact sublattice_closure_dual_eq_top fanoP_closure_eq_top

/-- `FanoDualLattice` has Krull dimension `3`. -/
theorem fanoDual_krullDim : Order.krullDim FanoDualLattice = 3 :=
  Order.krullDim_orderDual.trans Order.fano_submodule_krullDim

/-- `FanoDualLattice` is finite-dimensional. -/
theorem fanoDual_finiteDimensionalOrder : FiniteDimensionalOrder FanoDualLattice :=
  finiteDimensionalOrder_dual

/-- `FanoDualLattice` is atomistic. -/
theorem fanoDual_isAtomistic : IsAtomistic FanoDualLattice := by
  let _ : IsAtomistic FanoLattice := Order.fano_submodule_isAtomistic
  let _ := Order.wellFoundedLT_of_finiteDimensionalOrder (L := FanoLattice)
  let _ := Order.wellFoundedGT_of_finiteDimensionalOrder (L := FanoLattice)
  let _ : IsCoatomistic FanoLattice := Order.IsAtomistic.isCoatomistic_of_isModularLattice
  exact isAtomistic_dual_iff_isCoatomistic.mpr inferInstance

/-- `FanoDualLattice` is a simple lattice. -/
theorem fanoDual_isSimpleLattice : _root_.IsSimpleLattice FanoDualLattice :=
  isSimpleLattice_dual_iff.mpr Order.fano_submodule_isSimpleLattice

/-- Concrete Fano-plane total lattice instantiating Herrmann's Section 4 Example with
$L_1 = \mathrm{Sub}(\mathbb{F}_2^3)$ and $L_0 = L_1^{\mathrm{op}}$. -/
noncomputable abbrev fanoExampleTotal :=
  let _ : IsAtomistic FanoLattice := Order.fano_submodule_isAtomistic
  let _ : IsAtomistic FanoDualLattice := fanoDual_isAtomistic
  let _ := fanoDual_finiteDimensionalOrder
  exampleTotal FanoDualLattice FanoLattice fanoDual_krullDim fanoDual_isSimpleLattice
    Order.fano_submodule_krullDim Order.fano_submodule_isSimpleLattice
    fanoG isCoatom_fanoG fanoG_closure_eq_top fanoP isAtom_fanoP fanoP_closure_eq_top

/-- Concrete non-vacuity witness for Herrmann's Section 4 Example (`Herr1973a-en.v3.tex`,
pp. 12–13): `fanoExampleTotal` is a simple modular finite-dimensional lattice of length `6`,
breadth `3`, and `5` generators. -/
theorem fanoExampleTotal_properties :
    let _ : IsAtomistic FanoLattice := Order.fano_submodule_isAtomistic
    let _ : IsAtomistic FanoDualLattice := fanoDual_isAtomistic
    let _ := fanoDual_finiteDimensionalOrder
    (exampleGlued FanoDualLattice FanoLattice fanoDual_krullDim fanoDual_isSimpleLattice
        Order.fano_submodule_krullDim Order.fano_submodule_isSimpleLattice
        fanoG isCoatom_fanoG fanoG_closure_eq_top fanoP isAtom_fanoP fanoP_closure_eq_top
      ).IsStronglyMonotone ∧
    IsModularLattice fanoExampleTotal ∧
    FiniteDimensionalOrder fanoExampleTotal ∧
    Order.krullDim fanoExampleTotal = 6 ∧
    (_root_.Order.HasBreadthLE fanoExampleTotal 3 ∧
      ¬ _root_.Order.HasBreadthLE fanoExampleTotal 2) ∧
    _root_.IsSimpleLattice fanoExampleTotal ∧
    Sublattice.closure (Set.range
      (exampleGenerators FanoDualLattice FanoLattice fanoDual_krullDim fanoDual_isSimpleLattice
        Order.fano_submodule_krullDim Order.fano_submodule_isSimpleLattice
        fanoG isCoatom_fanoG fanoG_closure_eq_top fanoP isAtom_fanoP fanoP_closure_eq_top)) = ⊤ :=
  let _ : IsAtomistic FanoLattice := Order.fano_submodule_isAtomistic
  let _ := fanoDual_isAtomistic; let _ := fanoDual_finiteDimensionalOrder
  exampleTotal_properties

end FanoPlaneWitness

end Papers.arxiv_2409_10738
