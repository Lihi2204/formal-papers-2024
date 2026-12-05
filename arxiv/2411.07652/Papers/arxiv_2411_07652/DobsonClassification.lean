module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.WreathAndComponents
public import Papers.arxiv_2411_07652.OddOrderAndBiCayley

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Dobson's Four-Family Classification of Automorphisms of Abelian Haar Graphs

This module proves Dobson's four-family classification theorem (Theorem 4.5 / Corollary 2.16
of Dobson and Robson, "On the BCI Problem", arXiv:2411.07652v1) and provides the empty-set
counterexample showing `S.Nonempty` is necessary:

* `Papers.«arxiv-2411.07652».dobson_haarGraph_aut_classification`
* `Papers.«arxiv-2411.07652».thm_4_5_empty_set_counterexample`

## Main declarations

* `Papers.«arxiv-2411.07652».dobson_haarGraph_aut_classification`
* `Papers.«arxiv-2411.07652».thm_4_5_empty_set_counterexample`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Theorem 4.5 (`\label{automorphism main result}`, L740–754):
    `dobson_haarGraph_aut_classification`, `thm_4_5_empty_set_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### Dobson's Four-Family Classification (Theorem 4.5) -/

section DobsonClassification

private lemma connected_haarGraph_iso_preserves_or_swaps_parts {G : Type*} [Group G]
    {T : Set G} (hconn : (haarGraph G T).Connected) (Φ : haarGraph G T ≃g haarGraph G T) :
    ∃ k : ZMod 2, ∀ p : ZMod 2 × G, (Φ p).1 = p.1 + k := by
  have hfst : ∀ {p q : ZMod 2 × G}, (haarGraph G T).Adj p q → p.1 ≠ q.1 := fun hpq heq ↦ by
    rcases (haarGraph_isBipartiteWith G T).mem_of_adj hpq with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact zero_ne_one ((h0.symm.trans heq).trans h1)
    · exact one_ne_zero ((h1.symm.trans heq).trans h0)
  have hadj : ∀ {p q : ZMod 2 × G}, (haarGraph G T).Adj p q → (Φ q).1 = (Φ p).1 + 1 := by
    intro p q hpq
    exact zmodTwo_eq_add_one_of_ne (hfst (Φ.map_rel_iff.mpr hpq)).symm
  have hwalk : ∀ {p q : ZMod 2 × G}, (haarGraph G T).Walk p q →
      (Φ q).1 - q.1 = (Φ p).1 - p.1 := by
    intro p q w
    induction w with
    | nil => rfl
    | @cons u v q hvu _ ih =>
      rw [ih]
      have hv : (Φ v).1 = (Φ u).1 + 1 := hadj hvu
      have hv_fst : v.1 = u.1 + 1 := zmodTwo_eq_add_one_of_ne (hfst hvu).symm
      rw [hv, hv_fst]
      ring
  refine ⟨(Φ (0, 1)).1, fun p ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (0, 1) p
  have hw := hwalk w
  simp only [sub_zero] at hw
  exact eq_add_of_sub_eq' hw

private lemma connected_haarGraph_permMapGraph_rightUpper_inv {A : Type*} [CommGroup A]
    {S : Set A} (a : A) (hconn : (haarGraph A S).Connected) :
    (haarGraph A (S * {a})).Connected := by
  rw [← permMapGraph_haarRightUpper_inv a S]
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (haarRightUpper a p) (haarRightUpper a q)
  have hw := w.map (isoPermMapGraph (haarRightUpper a)⁻¹ (haarGraph A S)).toHom
  change (permMapGraph (haarRightUpper a)⁻¹ (haarGraph A S)).Walk
    ((haarRightUpper a)⁻¹ (haarRightUpper a p))
    ((haarRightUpper a)⁻¹ (haarRightUpper a q)) at hw
  have hp : ((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A)) (haarRightUpper a p) = p :=
    (haarRightUpper a).symm_apply_apply p
  have hq : ((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A)) (haarRightUpper a q) = q :=
    (haarRightUpper a).symm_apply_apply q
  rw [hp, hq] at hw
  exact ⟨hw⟩

private lemma bot_lt_cayleyTwinSubgroup_of_not_injective_haarStabAction {A : Type*} [CommGroup A]
    {S : Set A} (hninj : ¬ Function.Injective (haarStabAction A S 1)) :
    ⊥ < cayleyTwinSubgroup A S := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hker_bot : (haarStabAction A S 1).ker = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro f hf
    rw [MonoidHom.mem_ker] at hf
    apply Subtype.ext
    ext ⟨i, u⟩
    · rcases zmodTwo_cases i with rfl | rfl
      · exact (mem_haarBipartitionStab_iff_fst.mp f.2) (0, u)
      · exact (mem_haarBipartitionStab_iff_fst.mp f.2) (1, u)
    · rcases zmodTwo_cases i with rfl | rfl
      · have hf1 : haarStabAction A S 1 f = 1 := hf
        have hnbhd : (haarGraph A S).neighborSet (0, u) =
            (haarGraph A S).neighborSet (f.1 (0, u)) := by
          ext v
          rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet]
          rcases v with ⟨j, y⟩
          rcases zmodTwo_cases j with rfl | rfl
          · have hfst' : (f.1 (0, u)).1 = 0 :=
              (mem_haarBipartitionStab_iff_fst.mp f.2) (0, u)
            have h00 : ¬ (haarGraph A S).Adj (0, u) (0, y) := haarGraph_not_adj_same S 0 u y
            have h01 : ¬ (haarGraph A S).Adj (f.1 (0, u)) (0, y) := by
              intro h
              have h' := haarGraph_not_adj_same S 0 (f.1 (0, u)).2 y
              have heq1 : f.1 (0, u) = (0, (f.1 (0, u)).2) := Prod.ext hfst' rfl
              rw [heq1] at h
              exact h' h
            exact iff_of_false h00 h01
          · have hf1y : f.1 (1, y) = (1, y) := by
              rw [haarBipartitionStab_apply_eq A S 1 f y, hf1]
              rfl
            have hadj_iff : (haarGraph A S).Adj (f.1 (0, u)) (1, y) ↔
                (haarGraph A S).Adj (0, u) (1, y) := by
              calc
                (haarGraph A S).Adj (f.1 (0, u)) (1, y)
                    ↔ (haarGraph A S).Adj (f.1 (0, u)) (f.1 (1, y)) := by rw [hf1y]
                _ ↔ (haarGraph A S).Adj (0, u) (1, y) := f.1.map_rel_iff
            exact hadj_iff.symm
        have hf0 : f.1 (0, u) = (0, (f.1 (0, u)).2) :=
          Prod.ext ((mem_haarBipartitionStab_iff_fst.mp f.2) (0, u)) rfl
        rw [hf0] at hnbhd
        let v : A := (f.1 (0, u)).2
        have hmem : u⁻¹ * v ∈ cayleyTwinSubgroup A S :=
          (neighborSet_zmodTwo_zero_eq_iff (haarGraph A S) (haarGraph_adj_zero_one S)
            (haarGraph_not_adj_same S) u v).mp hnbhd
        have heq : v = u := (inv_mul_eq_one.mp (by rw [hbot] at hmem; exact hmem)).symm
        exact heq
      · rw [haarBipartitionStab_apply_eq A S 1 f u, Equiv.congr_fun hf u, Equiv.Perm.one_apply]
        rfl
  exact hninj ((MonoidHom.ker_eq_bot_iff (haarStabAction A S 1)).mp hker_bot)

private lemma eq_haarCayleySemidirect_of_equivPermRep {A : Type*} [CommGroup A] {S : Set A}
    (hconn : (haarGraph A S).Connected)
    (hequiv : AreEquivPermRep (haarStabAction A S 0) (haarStabAction A S 1)) :
    ∃ a : A,
      graphAutPermSubgroup (haarGraph A S) =
        (haarCayleySemidirectSubgroup A (S * {a})).map
          (MulAut.conj (haarRightUpper a)).toMonoidHom := by
  rcases hequiv with ⟨lam, hlam⟩
  let a : A := (lam 1)⁻¹
  have hlam_eq : ∀ x : A, lam x = x * a⁻¹ := fun x ↦ by
    let fL : haarBipartitionStab A S :=
      ⟨haarLeftTransAut A S x, (mem_haarBipartitionStab_iff_fst).mpr fun _ ↦ rfl⟩
    have hx := hlam fL 1
    change lam (x * 1) = x * lam 1 at hx
    rw [mul_one] at hx
    rw [hx]
    simp [a]
  have hrel : ∀ (f : haarBipartitionStab A S) (y : A),
      haarStabAction A S 1 f (y * a⁻¹) * a = haarStabAction A S 0 f y := fun f y ↦ by
    have hy := hlam f y
    rw [hlam_eq, hlam_eq] at hy
    calc
      haarStabAction A S 1 f (y * a⁻¹) * a
          = (haarStabAction A S 0 f y * a⁻¹) * a := by rw [← hy]
      _ = haarStabAction A S 0 f y := inv_mul_cancel_right _ a
  refine ⟨a, ?_⟩
  have hmap_S : haarGraph A S = permMapGraph (haarRightUpper a) (haarGraph A (S * {a})) := by
    rw [← permMapGraph_haarRightUpper_inv a S, ← permMapGraph_mul, mul_inv_cancel,
      permMapGraph_one]
  conv_lhs => rw [hmap_S, graphAutPermSubgroup_permMapGraph]
  congr 1
  apply le_antisymm _ (haarCayleySemidirectSubgroup_le_graphAutPermSubgroup A (S * {a}))
  have hconn_shift : (haarGraph A (S * {a})).Connected :=
    connected_haarGraph_permMapGraph_rightUpper_inv a hconn
  intro φ hφ
  obtain ⟨Φ, rfl⟩ := (mem_graphAutPermSubgroup_iff).mp hφ
  obtain ⟨k, hk⟩ := connected_haarGraph_iso_preserves_or_swaps_parts hconn_shift Φ
  have hfix_case : ∀ (Ψ : haarGraph A (S * {a}) ≃g haarGraph A (S * {a})),
      (∀ p : ZMod 2 × A, (Ψ p).1 = p.1) →
        Ψ.toEquiv ∈ haarCayleySemidirectSubgroup A (S * {a}) := by
    intro Ψ hΨ_fst
    have hshift : permMapGraph (haarRightUpper a)⁻¹ (haarGraph A S) = haarGraph A (S * {a}) :=
      permMapGraph_haarRightUpper_inv a S
    let eShift : haarGraph A S ≃g haarGraph A (S * {a}) :=
      { toEquiv := (haarRightUpper a)⁻¹
        map_rel_iff' := fun {u v} ↦ by
          rw [← hshift, permMapGraph_adj]
          have hu : (((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A))⁻¹)
              ((haarRightUpper a)⁻¹ u) = u :=
            ((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A)).symm_apply_apply u
          have hv : (((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A))⁻¹)
              ((haarRightUpper a)⁻¹ v) = v :=
            ((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A)).symm_apply_apply v
          change (haarGraph A S).Adj
              ((((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A))⁻¹)
                ((haarRightUpper a)⁻¹ u))
              ((((haarRightUpper a)⁻¹ : Equiv.Perm (ZMod 2 × A))⁻¹)
                ((haarRightUpper a)⁻¹ v)) ↔
            (haarGraph A S).Adj u v
          rw [hu, hv] }
    let Ψ₀ : haarGraph A S ≃g haarGraph A S := (eShift.trans Ψ).trans eShift.symm
    have hΨ₀_apply : ∀ p : ZMod 2 × A, Ψ₀ p = haarRightUpper a (Ψ ((haarRightUpper a)⁻¹ p)) :=
      fun p ↦ rfl
    have hΨ₀_mem : Ψ₀ ∈ haarBipartitionStab A S := by
      rw [mem_haarBipartitionStab_iff_fst]
      rintro ⟨i, x⟩
      rw [hΨ₀_apply]
      rcases zmodTwo_cases i with rfl | rfl
      · rw [haarRightUpper_inv, haarRightUpper_apply_zero]
        have h1 := hΨ_fst (0, x)
        have h2 : Ψ (0, x) = (0, (Ψ (0, x)).2) := Prod.ext h1 rfl
        rw [h2, haarRightUpper_apply_zero]
      · rw [haarRightUpper_inv, haarRightUpper_apply_one, inv_inv]
        have h1 := hΨ_fst (1, x * a)
        have h2 : Ψ (1, x * a) = (1, (Ψ (1, x * a)).2) := Prod.ext h1 rfl
        rw [h2, haarRightUpper_apply_one]
    let fΨ₀ : haarBipartitionStab A S := ⟨Ψ₀, hΨ₀_mem⟩
    have hσ_eq : ∀ y : A, (Ψ (1, y)).2 = (Ψ (0, y)).2 := fun y ↦ by
      have h0 := hrel fΨ₀ y
      have h1 : haarStabAction A S 0 fΨ₀ y = (Ψ (0, y)).2 := by
        have hst : (0, haarStabAction A S 0 fΨ₀ y) = Ψ₀ (0, y) :=
          (haarBipartitionStab_apply_eq A S 0 fΨ₀ y).symm
        have hst2 := congrArg Prod.snd hst
        change haarStabAction A S 0 fΨ₀ y = (Ψ₀ (0, y)).2 at hst2
        rw [hst2, hΨ₀_apply, haarRightUpper_inv, haarRightUpper_apply_zero]
        have h2 : Ψ (0, y) = (0, (Ψ (0, y)).2) := Prod.ext (hΨ_fst (0, y)) rfl
        rw [h2, haarRightUpper_apply_zero]
      have h2 : haarStabAction A S 1 fΨ₀ (y * a⁻¹) * a = (Ψ (1, y)).2 := by
        have hst : (1, haarStabAction A S 1 fΨ₀ (y * a⁻¹)) = Ψ₀ (1, y * a⁻¹) :=
          (haarBipartitionStab_apply_eq A S 1 fΨ₀ (y * a⁻¹)).symm
        have hst2 := congrArg Prod.snd hst
        change haarStabAction A S 1 fΨ₀ (y * a⁻¹) = (Ψ₀ (1, y * a⁻¹)).2 at hst2
        rw [hst2, hΨ₀_apply, haarRightUpper_inv, haarRightUpper_apply_one, inv_inv]
        have hy_eq : y * lam 1 * (lam 1)⁻¹ = y := mul_inv_cancel_right y (lam 1)
        rw [hy_eq]
        have h3 : Ψ (1, y) = (1, (Ψ (1, y)).2) := Prod.ext (hΨ_fst (1, y)) rfl
        rw [h3, haarRightUpper_apply_one, inv_mul_cancel_right]
      rw [← h1, ← h2]
      exact h0
    let σ : Equiv.Perm A :=
      { toFun := fun y ↦ (Ψ (0, y)).2
        invFun := fun y ↦ (Ψ.symm (0, y)).2
        left_inv := fun y ↦ by
          dsimp only
          have h1 : (0, (Ψ (0, y)).2) = Ψ (0, y) := Prod.ext (hΨ_fst (0, y)).symm rfl
          rw [h1, Ψ.symm_apply_apply]
        right_inv := fun y ↦ by
          dsimp only
          have h1 : (0, (Ψ.symm (0, y)).2) = Ψ.symm (0, y) := by
            refine Prod.ext ?_ rfl
            have hs : (Ψ (Ψ.symm (0, y))).1 = (Ψ.symm (0, y)).1 := hΨ_fst (Ψ.symm (0, y))
            rw [Ψ.apply_symm_apply] at hs
            exact hs
          rw [h1, Ψ.apply_symm_apply] }
    have hΨ_lift : Ψ.toEquiv = haarLiftPerm σ := by
      ext ⟨i, y⟩
      · exact hΨ_fst (i, y)
      · rcases zmodTwo_cases i with rfl | rfl
        · rfl
        · exact hσ_eq y
    have hσ_aut : σ ∈ digraphAutPermSubgroup (Digraph.cayley A (S * {a})) := by
      rw [← haarLiftPerm_mem_graphAutPermSubgroup_iff, ← hΨ_lift]
      exact ⟨Ψ, rfl⟩
    rw [mem_haarCayleySemidirectSubgroup_iff]
    refine ⟨0, σ, hσ_aut, ?_⟩
    have h0_if : (if (0 : ZMod 2) = 0 then (1 : Equiv.Perm (ZMod 2 × A)) else haarInvSwap A) = 1 :=
      ite_eq_left_of_eq_true _ _ (eq_true rfl)
    rw [h0_if, one_mul, hΨ_lift]
  rcases zmodTwo_cases k with rfl | rfl
  · exact hfix_case Φ (fun p ↦ by rw [hk p, add_zero])
  · let ι := haarInvSwapAut A (S * {a})
    let Ψ := ι * Φ
    have hΨ_fst : ∀ p : ZMod 2 × A, (Ψ p).1 = p.1 := fun p ↦ by
      change (ι (Φ p)).1 = p.1
      rw [show Φ p = (p.1 + 1, (Φ p).2) from Prod.ext (hk p) rfl]
      exact zmodTwo_add_one_add_one p.1
    have hΨ_mem := hfix_case Ψ hΨ_fst
    have hι_mem : ι.toEquiv ∈ haarCayleySemidirectSubgroup A (S * {a}) :=
      Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
    have hι_sq : ι.toEquiv * ι.toEquiv = 1 := by
      ext ⟨i, x⟩
      · exact zmodTwo_add_one_add_one i
      · exact inv_inv x
    have hprod : ι.toEquiv * Ψ.toEquiv ∈ haarCayleySemidirectSubgroup A (S * {a}) :=
      mul_mem hι_mem hΨ_mem
    have hΦ_eq : ι.toEquiv * Ψ.toEquiv = Φ.toEquiv := by
      change ι.toEquiv * (ι.toEquiv * Φ.toEquiv) = Φ.toEquiv
      rw [← mul_assoc, hι_sq, one_mul]
    rwa [← hΦ_eq]

/-- **Dobson's Four-Family Automorphism Classification**: for any commutative group `A` and
nonempty `S : Set A`, `haarGraph A S` satisfies at least one of:
1. `haarGraph A S` is disconnected and is a component-wreath shift
   `permMapGraph (haarRightUpper a) (haarGraph A (S * {a}))` over a proper subgroup `H < ⊤` with
   `S * {a} ⊆ H` and automorphism group conjugate to
   `⊤ ≀ Aut(Haar(H, Subtype.val ⁻¹' (S * {a})))`,
2. `haarGraph A S` is connected, `haarStabAction A S 1` is not injective, and with
   `H = cayleyTwinSubgroup A S`, `⊥ < H`, the quotient `Haar(A ⧸ H, π '' S)` is twin-free and has
   faithful bipartition-stabilizer actions on both parts, `haarGraph A S` is isomorphic to
   `graphWreath (haarGraph (A ⧸ H) (π '' S)) (⊥ : SimpleGraph H)`, and `Aut(Haar(A, S))` is
   conjugate to `Aut(Haar(A ⧸ H, π '' S)) ≀ ⊤`,
3. `haarGraph A S` is connected and `Aut(Haar(A, S))` is conjugate by `haarRightUpper a` to
   `haarCayleySemidirectSubgroup A (S * {a})`, or
4. `haarGraph A S` is connected, `haarStabAction A S 0` and `haarStabAction A S 1` are both
   injective, and they are not equivalent permutation representations. -/
theorem dobson_haarGraph_aut_classification {A : Type*} [CommGroup A] {S : Set A}
    (hS : S.Nonempty) :
    (¬ (haarGraph A S).Connected ∧
      ∃ (a : A) (H : Subgroup A),
        H < ⊤ ∧ S * {a} ⊆ (H : Set A) ∧
          haarGraph A S = permMapGraph (haarRightUpper a) (haarGraph A (S * {a})) ∧
          ∃ e : ZMod 2 × A ≃ (A ⧸ H) × (ZMod 2 × H),
            Nonempty (haarGraph A (S * {a}) ≃g
              graphWreath (⊥ : SimpleGraph (A ⧸ H))
                (haarGraph H (Subtype.val ⁻¹' (S * {a})))) ∧
            (graphAutPermSubgroup (haarGraph A S)).map
                (MulAut.conj (haarRightUpper a)⁻¹).toMonoidHom =
              (permWreathSubgroup ⊤
                (graphAutPermSubgroup (haarGraph H (Subtype.val ⁻¹' (S * {a}))))).map
                  (Equiv.permCongrHom e.symm).toMonoidHom) ∨
    ((haarGraph A S).Connected ∧ ¬ Function.Injective (haarStabAction A S 1) ∧
      let H := cayleyTwinSubgroup A S
      let π := QuotientGroup.mk' H
      ⊥ < H ∧
        (haarGraph (A ⧸ H) (π '' S)).IsTwinFree ∧
        Function.Injective (haarStabAction (A ⧸ H) (π '' S) 0) ∧
        Function.Injective (haarStabAction (A ⧸ H) (π '' S) 1) ∧
        ∃ e : ZMod 2 × A ≃ (ZMod 2 × (A ⧸ H)) × H,
          Nonempty (haarGraph A S ≃g
            graphWreath (haarGraph (A ⧸ H) (π '' S)) (⊥ : SimpleGraph H)) ∧
          graphAutPermSubgroup (haarGraph A S) =
            (permWreathSubgroup
              (graphAutPermSubgroup (haarGraph (A ⧸ H) (π '' S))) ⊤).map
                (Equiv.permCongrHom e.symm).toMonoidHom) ∨
    ((haarGraph A S).Connected ∧
      ∃ a : A,
        graphAutPermSubgroup (haarGraph A S) =
          (haarCayleySemidirectSubgroup A (S * {a})).map
            (MulAut.conj (haarRightUpper a)).toMonoidHom) ∨
    ((haarGraph A S).Connected ∧
      Function.Injective (haarStabAction A S 0) ∧
      Function.Injective (haarStabAction A S 1) ∧
      ¬ AreEquivPermRep (haarStabAction A S 0) (haarStabAction A S 1)) := by
  by_cases hconn : (haarGraph A S).Connected
  · by_cases hinj1 : Function.Injective (haarStabAction A S 1)
    · have hinj0 : Function.Injective (haarStabAction A S 0) :=
        (injective_haarStabAction_zero_iff_one A S).mpr hinj1
      by_cases hequiv : AreEquivPermRep (haarStabAction A S 0) (haarStabAction A S 1)
      · exact Or.inr (Or.inr (Or.inl ⟨hconn,
          eq_haarCayleySemidirect_of_equivPermRep hconn hequiv⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hconn, hinj0, hinj1, hequiv⟩))
    · refine Or.inr (Or.inl ?_)
      let H := cayleyTwinSubgroup A S
      let π := QuotientGroup.mk' H
      have hH_gt : ⊥ < H := bot_lt_cayleyTwinSubgroup_of_not_injective_haarStabAction hinj1
      have hπS : (π '' S).Nonempty := hS.image π
      have htf : (haarGraph (A ⧸ H) (π '' S)).IsTwinFree := by
        rw [isTwinFree_zmodTwoBipartite_iff hπS (haarGraph (A ⧸ H) (π '' S))
          (haarGraph_adj_zero_one (π '' S)) (haarGraph_not_adj_same (π '' S))]
        exact cayleyTwinSubgroup_quotient_eq_bot A S
      have hq_inj0 : Function.Injective (haarStabAction (A ⧸ H) (π '' S) 0) := by
        rw [injective_haarStabAction_zero_iff_one]
        by_contra hninj
        have hbot := bot_lt_cayleyTwinSubgroup_of_not_injective_haarStabAction hninj
        rw [cayleyTwinSubgroup_quotient_eq_bot A S] at hbot
        exact lt_irrefl _ hbot
      have hq_inj1 : Function.Injective (haarStabAction (A ⧸ H) (π '' S) 1) :=
        (injective_haarStabAction_zero_iff_one (A ⧸ H) (π '' S)).mp hq_inj0
      let iso : haarGraph A S ≃g
          graphWreath (haarGraph (A ⧸ H) (π '' S)) (⊥ : SimpleGraph H) :=
        zmodTwoBipartiteIsoQuotLexBot (le_refl H) (haarGraph A S)
          (haarGraph_adj_zero_one S) (haarGraph_not_adj_same S)
          (haarGraph (A ⧸ H) (π '' S)) (haarGraph_adj_zero_one (π '' S))
          (haarGraph_not_adj_same (π '' S))
      have hAut : graphAutPermSubgroup (haarGraph A S) =
          (permWreathSubgroup (graphAutPermSubgroup (haarGraph (A ⧸ H) (π '' S))) ⊤).map
            (Equiv.permCongrHom iso.toEquiv.symm).toMonoidHom := by
        rw [graphAutPermSubgroup_eq_map_of_iso iso, graphAutPermSubgroup_graphWreath_bot htf]
      exact ⟨hconn, hinj1, hH_gt, htf, hq_inj0, hq_inj1, iso.toEquiv, ⟨iso⟩, hAut⟩
  · refine Or.inl ⟨hconn, ?_⟩
    obtain ⟨s₀, hs₀⟩ := hS
    have hS_ne : S.Nonempty := ⟨s₀, hs₀⟩
    let a : A := s₀⁻¹
    have ha : (haarGraph A S).Reachable (0, 1) (1, a⁻¹) := by
      refine SimpleGraph.Adj.reachable ?_
      rw [haarGraph_adj_zero_one, inv_one, one_mul, inv_inv]
      exact hs₀
    let H : Subgroup A := Subgroup.closure ((S * {a}) * (S * {a})⁻¹)
    obtain ⟨⟨hsub, _, hlt⟩, _, hconn_H, ⟨iso⟩⟩ :=
      haarGraph_disconnected_wreath_components hS_ne hconn ha
    have hmap : haarGraph A S = permMapGraph (haarRightUpper a) (haarGraph A (S * {a})) := by
      rw [← permMapGraph_haarRightUpper_inv a S, ← permMapGraph_mul, mul_inv_cancel,
        permMapGraph_one]
    have hAut_conj : (graphAutPermSubgroup (haarGraph A S)).map
        (MulAut.conj (haarRightUpper a)⁻¹).toMonoidHom =
        graphAutPermSubgroup (haarGraph A (S * {a})) := by
      rw [← graphAutPermSubgroup_permMapGraph (haarRightUpper a)⁻¹ (haarGraph A S),
        permMapGraph_haarRightUpper_inv]
    have hAut_wreath : graphAutPermSubgroup (haarGraph A (S * {a})) =
        (permWreathSubgroup ⊤
          (graphAutPermSubgroup (haarGraph H (Subtype.val ⁻¹' (S * {a}))))).map
            (Equiv.permCongrHom iso.toEquiv.symm).toMonoidHom := by
      rw [graphAutPermSubgroup_eq_map_of_iso iso, graphAutPermSubgroup_bot_graphWreath hconn_H]
    exact ⟨a, H, hlt, hsub, hmap, iso.toEquiv, ⟨iso⟩, hAut_conj.trans hAut_wreath⟩

/-- **Counterexample to Unqualified Empty-`S` Automorphism Classification**: on
`A = Multiplicative (ZMod 3)` with `S = ∅`, `haarGraph A ∅ = ⊥` (the empty graph `K̄_6` on `6`
vertices), which is disconnected, has `|Aut(Haar(A, ∅))| = 720`, and fails the four-family
classification branches because `∅ * {a} = ∅` gives disconnected `haarGraph H ∅` components. -/
theorem thm_4_5_empty_set_counterexample :
    let A := Multiplicative (ZMod 3)
    let S : Set A := ∅
    Nat.card (graphAutPermSubgroup (haarGraph A S)) = 720 ∧
      ¬ (∃ (a : A) (H : Subgroup A),
        H < ⊤ ∧ S * {a} ⊆ (H : Set A) ∧
          haarGraph A S = permMapGraph (haarRightUpper a) (haarGraph A (S * {a})) ∧
          ∃ e : ZMod 2 × A ≃ (A ⧸ H) × (ZMod 2 × H),
            Nonempty (haarGraph A (S * {a}) ≃g
              graphWreath (⊥ : SimpleGraph (A ⧸ H))
                (haarGraph H (Subtype.val ⁻¹' (S * {a})))) ∧
            (graphAutPermSubgroup (haarGraph A S)).map
                (MulAut.conj (haarRightUpper a)⁻¹).toMonoidHom =
              (permWreathSubgroup ⊤
                (graphAutPermSubgroup (haarGraph H (Subtype.val ⁻¹' (S * {a}))))).map
                  (Equiv.permCongrHom e.symm).toMonoidHom) ∧
      ¬ (haarGraph A S).Connected := by
  intro A S
  have hbot : haarGraph A S = ⊥ := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [SimpleGraph.bot_adj, iff_false]
    rintro (⟨_, _, hxy⟩ | ⟨_, _, hxy⟩) <;> exact hxy
  have hAut_top : graphAutPermSubgroup (haarGraph A S) = ⊤ := by
    rw [hbot]
    ext φ
    simp only [mem_graphAutPermSubgroup_iff, Subgroup.mem_top, iff_true]
    exact ⟨{ toEquiv := φ, map_rel_iff' := by simp }, rfl⟩
  have hcard6 : Nat.card (ZMod 2 × A) = 6 := by
    rw [Nat.card_prod, Nat.card_zmod]
    have hcardA : Nat.card A = 3 := by
      have e : A ≃ ZMod 3 := Multiplicative.toAdd
      rw [Nat.card_congr e, Nat.card_zmod]
    rw [hcardA]
  have hcard720 : Nat.card (graphAutPermSubgroup (haarGraph A S)) = 720 := by
    rw [hAut_top]
    have htop_card : Nat.card (⊤ : Subgroup (Equiv.Perm (ZMod 2 × A))) =
        Nat.card (Equiv.Perm (ZMod 2 × A)) := Nat.card_congr (Subgroup.topEquiv.toEquiv)
    rw [htop_card, Nat.card_perm, hcard6]
    decide
  have hdisc : ¬ (haarGraph A S).Connected := by
    intro hc
    have hr := hc.preconnected (0, 1) (1, 1)
    obtain ⟨w⟩ := hr
    cases w with
    | @cons _ v _ hadj _ =>
      rw [hbot] at hadj
      exact hadj
  have hnot1 : ¬ (∃ (a : A) (H : Subgroup A),
      H < ⊤ ∧ S * {a} ⊆ (H : Set A) ∧
        haarGraph A S = permMapGraph (haarRightUpper a) (haarGraph A (S * {a})) ∧
        ∃ e : ZMod 2 × A ≃ (A ⧸ H) × (ZMod 2 × H),
          Nonempty (haarGraph A (S * {a}) ≃g
            graphWreath (⊥ : SimpleGraph (A ⧸ H))
              (haarGraph H (Subtype.val ⁻¹' (S * {a})))) ∧
          (graphAutPermSubgroup (haarGraph A S)).map
              (MulAut.conj (haarRightUpper a)⁻¹).toMonoidHom =
            (permWreathSubgroup ⊤
              (graphAutPermSubgroup (haarGraph H (Subtype.val ⁻¹' (S * {a}))))).map
                (Equiv.permCongrHom e.symm).toMonoidHom) := by
    rintro ⟨a, H, hH, _, _, e, _, hAut⟩
    have hSa : S * {a} = ∅ := by simp [S]
    have hpre : Subtype.val ⁻¹' (S * {a}) = (∅ : Set H) := by rw [hSa, Set.preimage_empty]
    have hcard_lhs : Nat.card ((graphAutPermSubgroup (haarGraph A S)).map
        (MulAut.conj (haarRightUpper a)⁻¹).toMonoidHom) = 720 := by
      have hinj : Function.Injective (MulAut.conj (haarRightUpper a)⁻¹).toMonoidHom :=
        (MulAut.conj (haarRightUpper a)⁻¹).injective
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ hinj).symm.toEquiv, hcard720]
    have hcard_rhs : Nat.card ((permWreathSubgroup (⊤ : Subgroup (Equiv.Perm (A ⧸ H)))
        (graphAutPermSubgroup (haarGraph H (Subtype.val ⁻¹' (S * {a}))))).map
          (Equiv.permCongrHom e.symm).toMonoidHom) =
        Nat.card (Equiv.Perm (A ⧸ H)) *
          (Nat.card (Equiv.Perm (ZMod 2 × H))) ^ Nat.card (A ⧸ H) := by
      have hinj : Function.Injective (Equiv.permCongrHom e.symm).toMonoidHom :=
        (Equiv.permCongrHom e.symm).injective
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ hinj).symm.toEquiv]
      rw [natCard_permWreathSubgroup]
      have hH_bot : haarGraph H (Subtype.val ⁻¹' (S * {a})) = ⊥ := by
        rw [hpre]
        ext ⟨i, x⟩ ⟨j, y⟩
        simp only [SimpleGraph.bot_adj, iff_false]
        rintro (⟨_, _, hxy⟩ | ⟨_, _, hxy⟩) <;> exact hxy
      have hH_top : graphAutPermSubgroup (haarGraph H (Subtype.val ⁻¹' (S * {a}))) = ⊤ := by
        rw [hH_bot]
        ext φ
        simp only [mem_graphAutPermSubgroup_iff, Subgroup.mem_top, iff_true]
        exact ⟨{ toEquiv := φ, map_rel_iff' := by simp }, rfl⟩
      rw [hH_top]
      have h1 : Nat.card (⊤ : Subgroup (Equiv.Perm (A ⧸ H))) = Nat.card (Equiv.Perm (A ⧸ H)) :=
        Nat.card_congr (Subgroup.topEquiv.toEquiv)
      have h2 : Nat.card (⊤ : Subgroup (Equiv.Perm (ZMod 2 × H))) =
          Nat.card (Equiv.Perm (ZMod 2 × H)) :=
        Nat.card_congr (Subgroup.topEquiv.toEquiv)
      rw [h1, h2]
    rw [hAut, hcard_rhs] at hcard_lhs
    have hcardA : Nat.card A = 3 := by
      have eA : A ≃ ZMod 3 := Multiplicative.toAdd
      rw [Nat.card_congr eA, Nat.card_zmod]
    have hdvd : Nat.card H ∣ 3 := by
      have hsub := Subgroup.card_subgroup_dvd_card H
      rwa [hcardA] at hsub
    have hcardH_ne3 : Nat.card H ≠ 3 := by
      intro h3
      have hidx := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [hcardA, h3] at hidx
      have hq1 : Nat.card (A ⧸ H) = 1 := by omega
      have htop : H = ⊤ := by
        rw [← Subgroup.index_eq_one, Subgroup.index_eq_card]
        exact hq1
      exact hH.ne htop
    have hcardH_eq1 : Nat.card H = 1 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
      · exact h1
      · exact (hcardH_ne3 h3).elim
    have hcardQ_eq3 : Nat.card (A ⧸ H) = 3 := by
      have hidx := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [hcardA, hcardH_eq1, mul_one] at hidx
      exact hidx.symm
    have hcard2H_eq2 : Nat.card (ZMod 2 × H) = 2 := by
      rw [Nat.card_prod, Nat.card_zmod, hcardH_eq1, mul_one]
    rw [Nat.card_perm, Nat.card_perm, hcardQ_eq3, hcard2H_eq2] at hcard_lhs
    revert hcard_lhs
    decide
  exact ⟨hcard720, hnot1, hdisc⟩

end DobsonClassification

end Papers.arxiv_2411_07652
