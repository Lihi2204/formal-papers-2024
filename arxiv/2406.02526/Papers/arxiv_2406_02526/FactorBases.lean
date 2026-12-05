module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Papers.arxiv_2406_02526.MagnusNilpotent

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lower Central Factor Bases of the Free Nilpotent Group

This module constructs $\mathbb{Z}$-bases of the finitely generated free abelian lower central
factors $\mathscr{N}^{(s)} / \mathscr{N}^{(s+1)}$ ($s \ge 1$) of $\mathscr{N} =
\mathscr{F} / \gamma^{r+1}\mathscr{F}$, canonical generators in degree $s = 1$, and the unique
factorization step coordinate decomposition, supporting `MalcevBasis.lean` for §7 of Part II of
S. S. Podkorytov, *Homotopy similarity of maps. Maps of the circle* (`arXiv:2406.02526`), under
standard Lean axioms.

## Main declarations

- `factorBasisDim`, `factorBasisObj`, `factorBasisElem`: rank, $\mathbb{Z}$-basis, and lifted
  representatives of $\mathscr{N}^{(s)} / \mathscr{N}^{(s+1)}$.
- `freeNilpotentLCS_factor_step_coord`: unique coordinate factorization modulo
  $\mathscr{N}^{(s+1)}$.

## Source correspondence

- §7 of `sim-1.tex` (lines 1243–1268).

## Formalization Notes

None.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_02526

/-! ### 1. Finite Generation and Torsion-Freeness of Lower Central Factors -/

section FactorBases

private lemma mem_lcs_comm_top {n r k : ℕ} (hk : 1 ≤ k)
    {x : FreeNilpotentGroup n r} (hx : x ∈ freeNilpotentLCS n r k) (g : FreeNilpotentGroup n r) :
    ⁅x, g⁆ ∈ freeNilpotentLCS n r (k + 1) := by
  rw [freeNilpotentLCS_succ_of_pos n r hk]
  exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)

private lemma factor_mk_eq_of_mem {n r k : ℕ} {a b : FreeNilpotentGroup n r}
    (ha : a ∈ freeNilpotentLCS n r k) (hb : b ∈ freeNilpotentLCS n r k)
    (hab : a⁻¹ * b ∈ freeNilpotentLCS n r (k + 1)) :
    (QuotientGroup.mk ⟨a, ha⟩ : FreeNilpotentFactor n r k) = QuotientGroup.mk ⟨b, hb⟩ :=
  QuotientGroup.eq.mpr hab

private lemma factor_mk_eq_one_of_mem {n r k : ℕ} {a : FreeNilpotentGroup n r}
    (ha : a ∈ freeNilpotentLCS n r k) (ha1 : a ∈ freeNilpotentLCS n r (k + 1)) :
    (QuotientGroup.mk ⟨a, ha⟩ : FreeNilpotentFactor n r k) = 1 :=
  (QuotientGroup.eq_one_iff (⟨a, ha⟩ : ↥(freeNilpotentLCS n r k))).mpr ha1

private lemma comm_conj_mod_lcs {n r k : ℕ} (hk : 1 ≤ k)
    {x : FreeNilpotentGroup n r} (hx : x ∈ freeNilpotentLCS n r k) (g : FreeNilpotentGroup n r) :
    (QuotientGroup.mk ⟨g * x * g⁻¹,
        (instNormalFreeNilpotentLCS n r k).conj_mem x hx g⟩ : FreeNilpotentFactor n r k) =
      QuotientGroup.mk ⟨x, hx⟩ := by
  refine factor_mk_eq_of_mem _ hx ?_
  have hid : (g * x * g⁻¹)⁻¹ * x = ⁅g, x⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
  rw [hid, freeNilpotentLCS_succ_of_pos n r hk, Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (inv_mem hx)

private lemma fg_freeNilpotentFactor (n r s : ℕ) (hs1 : 1 ≤ s) :
    Group.FG (FreeNilpotentFactor n r s) := by
  induction s, hs1 using Nat.le_induction with
  | base =>
    let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
    refine Group.fg_iff.mpr ⟨Set.range (fun i : Fin n ↦
        (QuotientGroup.mk ⟨freeNilpotentGen n r i, by simp⟩ : FreeNilpotentFactor n r 1)),
      ?_, Set.finite_range _⟩
    rw [eq_top_iff]; intro q _
    obtain ⟨⟨g, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨w, rfl⟩ := freeNilpotentMk_surjective n r g
    refine FreeGroup.induction_on w ?_ (fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩) ?_ ?_
    · change (QuotientGroup.mk (1 : ↥(freeNilpotentLCS n r 1)) : FreeNilpotentFactor n r 1) ∈ _
      rw [QuotientGroup.mk_one]; exact one_mem _
    · intro i hi
      have hinv : (QuotientGroup.mk (⟨freeNilpotentMk n r (FreeGroup.of i)⁻¹, by simp⟩ :
          ↥(freeNilpotentLCS n r 1)) : FreeNilpotentFactor n r 1) =
          (QuotientGroup.mk (⟨freeNilpotentGen n r i, by simp⟩ :
            ↥(freeNilpotentLCS n r 1)))⁻¹ := by
        rw [← QuotientGroup.mk_inv]; rfl
      rw [hinv]; exact inv_mem hi
    · intro w₁ w₂ hw₁ hw₂
      have hmul : (QuotientGroup.mk (⟨freeNilpotentMk n r (w₁ * w₂), by simp⟩ :
          ↥(freeNilpotentLCS n r 1)) : FreeNilpotentFactor n r 1) =
          QuotientGroup.mk (⟨freeNilpotentMk n r w₁, by simp⟩ : ↥(freeNilpotentLCS n r 1)) *
            QuotientGroup.mk (⟨freeNilpotentMk n r w₂, by simp⟩ :
              ↥(freeNilpotentLCS n r 1)) := by
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem]
        have hsub : (⟨freeNilpotentMk n r (w₁ * w₂), by simp⟩ : ↥(freeNilpotentLCS n r 1)) /
            (⟨freeNilpotentMk n r w₁, by simp⟩ * ⟨freeNilpotentMk n r w₂, by simp⟩) = 1 := by
          apply Subtype.ext
          change freeNilpotentMk n r (w₁ * w₂) *
              (freeNilpotentMk n r w₁ * freeNilpotentMk n r w₂)⁻¹ = 1
          rw [map_mul, mul_inv_cancel]
        rw [hsub]; exact one_mem _
      rw [hmul]; exact mul_mem hw₁ hw₂
  | succ k hk ih =>
    let _ : Fact (1 ≤ k) := ⟨hk⟩
    let _ : Fact (1 ≤ k + 1) := ⟨by omega⟩
    obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp ih
    let liftEl : FreeNilpotentFactor n r k → FreeNilpotentGroup n r := fun q ↦
      (Classical.choose (QuotientGroup.mk_surjective q)).1
    have hlift_mem (q : FreeNilpotentFactor n r k) : liftEl q ∈ freeNilpotentLCS n r k :=
      (Classical.choose (QuotientGroup.mk_surjective q)).2
    have hlift_mk (q : FreeNilpotentFactor n r k) :
        QuotientGroup.mk ⟨liftEl q, hlift_mem q⟩ = q :=
      Classical.choose_spec (QuotientGroup.mk_surjective q)
    let commGen : S × Fin n → FreeNilpotentFactor n r (k + 1) := fun p ↦
      QuotientGroup.mk ⟨⁅liftEl p.1.1, freeNilpotentGen n r p.2⁆,
        mem_lcs_comm_top hk (hlift_mem p.1.1) _⟩
    have _ : Finite S := hS_fin
    refine Group.fg_iff.mpr ⟨Set.range commGen, ?_, Set.finite_range _⟩
    let T : Subgroup (FreeNilpotentFactor n r (k + 1)) := Subgroup.closure (Set.range commGen)
    have hcomm_gen : ∀ (x : FreeNilpotentGroup n r) (hx : x ∈ freeNilpotentLCS n r k)
        (i : Fin n), (QuotientGroup.mk ⟨⁅x, freeNilpotentGen n r i⁆,
          mem_lcs_comm_top hk hx _⟩ : FreeNilpotentFactor n r (k + 1)) ∈ T := by
      intro x hx i
      let qx : FreeNilpotentFactor n r k := QuotientGroup.mk ⟨x, hx⟩
      have hqx : qx ∈ Subgroup.closure S := hS_gen ▸ Subgroup.mem_top qx
      have h_eq : ∀ {a b : FreeNilpotentGroup n r} (ha : a ∈ freeNilpotentLCS n r k)
          (hb : b ∈ freeNilpotentLCS n r k),
          (QuotientGroup.mk ⟨a, ha⟩ : FreeNilpotentFactor n r k) = QuotientGroup.mk ⟨b, hb⟩ →
          (QuotientGroup.mk ⟨⁅a, freeNilpotentGen n r i⁆,
            mem_lcs_comm_top hk ha _⟩ : FreeNilpotentFactor n r (k + 1)) =
          QuotientGroup.mk ⟨⁅b, freeNilpotentGen n r i⁆, mem_lcs_comm_top hk hb _⟩ := by
        intro a b ha hb hqab
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hqab
        have hab : a⁻¹ * b ∈ freeNilpotentLCS n r (k + 1) := hqab
        refine factor_mk_eq_of_mem _ _ ?_
        have hconj_eq : ⁅a, freeNilpotentGen n r i⁆⁻¹ * ⁅b, freeNilpotentGen n r i⁆ =
            ⁅a, freeNilpotentGen n r i⁆⁻¹ *
              (a * ⁅a⁻¹ * b, freeNilpotentGen n r i⁆ * a⁻¹) *
              (⁅a, freeNilpotentGen n r i⁆⁻¹)⁻¹ := by
          have hmul_b : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
          conv_lhs => rw [← hmul_b, commutatorElement_mul_left_eq_conj_mul]
          group
        rw [hconj_eq]
        have hmem1 : ⁅a⁻¹ * b, freeNilpotentGen n r i⁆ ∈ freeNilpotentLCS n r (k + 2) :=
          mem_lcs_comm_top (by omega) hab (freeNilpotentGen n r i)
        have hmem2 : a * ⁅a⁻¹ * b, freeNilpotentGen n r i⁆ * a⁻¹ ∈
            freeNilpotentLCS n r (k + 2) :=
          (instNormalFreeNilpotentLCS n r (k + 2)).conj_mem _ hmem1 a
        exact (instNormalFreeNilpotentLCS n r (k + 2)).conj_mem _ hmem2
          ⁅a, freeNilpotentGen n r i⁆⁻¹
      refine Subgroup.closure_induction (p := fun q _ ↦
          (QuotientGroup.mk ⟨⁅liftEl q, freeNilpotentGen n r i⁆,
            mem_lcs_comm_top hk (hlift_mem q) _⟩ : FreeNilpotentFactor n r (k + 1)) ∈ T)
        ?_ ?_ ?_ ?_ hqx |> fun h ↦ by
        rwa [h_eq hx (hlift_mem qx) (hlift_mk qx).symm]
      · intro s hs; exact Subgroup.subset_closure ⟨(⟨s, hs⟩, i), rfl⟩
      · have h1 := h_eq (one_mem _) (hlift_mem 1) (by rw [hlift_mk]; rfl)
        have hid : (QuotientGroup.mk ⟨⁅(1 : FreeNilpotentGroup n r), freeNilpotentGen n r i⁆,
            mem_lcs_comm_top hk (one_mem _) _⟩ : FreeNilpotentFactor n r (k + 1)) = 1 :=
          factor_mk_eq_one_of_mem _ (by rw [commutatorElement_one_left]; exact one_mem _)
        rw [← h1, hid]; exact one_mem _
      · intro q₁ q₂ _ _ ih₁ ih₂
        have hmul_lift : (QuotientGroup.mk ⟨liftEl (q₁ * q₂), hlift_mem (q₁ * q₂)⟩ :
            FreeNilpotentFactor n r k) =
            QuotientGroup.mk ⟨liftEl q₁ * liftEl q₂, mul_mem (hlift_mem q₁) (hlift_mem q₂)⟩ := by
          rw [hlift_mk]
          change _ = QuotientGroup.mk ((⟨liftEl q₁, hlift_mem q₁⟩ : ↥(freeNilpotentLCS n r k)) *
            ⟨liftEl q₂, hlift_mem q₂⟩)
          rw [QuotientGroup.mk_mul, hlift_mk, hlift_mk]
        have hconj_eq : ⁅liftEl q₁ * liftEl q₂, freeNilpotentGen n r i⁆ =
            (liftEl q₁ * ⁅liftEl q₂, freeNilpotentGen n r i⁆ * (liftEl q₁)⁻¹) *
              ⁅liftEl q₁, freeNilpotentGen n r i⁆ := commutatorElement_mul_left_eq_conj_mul _ _ _
        have hconj_mod := comm_conj_mod_lcs (n := n) (r := r) (k := k + 1) (by omega)
          (mem_lcs_comm_top hk (hlift_mem q₂) (freeNilpotentGen n r i)) (liftEl q₁)
        have hmk_mul : (QuotientGroup.mk ⟨⁅liftEl q₁ * liftEl q₂, freeNilpotentGen n r i⁆,
              mem_lcs_comm_top hk (mul_mem (hlift_mem q₁) (hlift_mem q₂)) _⟩ :
              FreeNilpotentFactor n r (k + 1)) =
            (QuotientGroup.mk ⟨⁅liftEl q₂, freeNilpotentGen n r i⁆,
              mem_lcs_comm_top hk (hlift_mem q₂) _⟩ : FreeNilpotentFactor n r (k + 1)) *
              QuotientGroup.mk ⟨⁅liftEl q₁, freeNilpotentGen n r i⁆,
                mem_lcs_comm_top hk (hlift_mem q₁) _⟩ := by
          rw [← hconj_mod, ← QuotientGroup.mk_mul]
          congr 1; exact Subtype.ext hconj_eq
        rw [h_eq (hlift_mem (q₁ * q₂)) (mul_mem (hlift_mem q₁) (hlift_mem q₂)) hmul_lift, hmk_mul]
        exact mul_mem ih₂ ih₁
      · intro q₁ _ ih₁
        have hinv_lift : (QuotientGroup.mk ⟨liftEl q₁⁻¹, hlift_mem q₁⁻¹⟩ :
            FreeNilpotentFactor n r k) =
            QuotientGroup.mk ⟨(liftEl q₁)⁻¹, inv_mem (hlift_mem q₁)⟩ := by
          rw [hlift_mk]
          change _ = QuotientGroup.mk ((⟨liftEl q₁, hlift_mem q₁⟩ : ↥(freeNilpotentLCS n r k))⁻¹)
          rw [QuotientGroup.mk_inv, hlift_mk]
        have hinv_comm : ⁅(liftEl q₁)⁻¹, freeNilpotentGen n r i⁆ =
            (liftEl q₁)⁻¹ * ⁅liftEl q₁, freeNilpotentGen n r i⁆⁻¹ * liftEl q₁ := by
          rw [commutatorElement_inv_left, commutatorElement_inv]
        have hinv_mod := comm_conj_mod_lcs (n := n) (r := r) (k := k + 1) (by omega)
          (inv_mem (mem_lcs_comm_top hk (hlift_mem q₁) (freeNilpotentGen n r i))) (liftEl q₁)⁻¹
        have hmk_inv : (QuotientGroup.mk ⟨⁅(liftEl q₁)⁻¹, freeNilpotentGen n r i⁆,
              mem_lcs_comm_top hk (inv_mem (hlift_mem q₁)) _⟩ : FreeNilpotentFactor n r (k + 1)) =
            (QuotientGroup.mk ⟨⁅liftEl q₁, freeNilpotentGen n r i⁆,
              mem_lcs_comm_top hk (hlift_mem q₁) _⟩)⁻¹ := by
          rw [← QuotientGroup.mk_inv]
          refine Eq.trans ?_ hinv_mod
          congr 1; exact Subtype.ext (by simpa using hinv_comm)
        rw [h_eq (hlift_mem q₁⁻¹) (inv_mem (hlift_mem q₁)) hinv_lift, hmk_inv]
        exact inv_mem ih₁
    have hcomm_mem : ∀ (x : FreeNilpotentGroup n r) (hx : x ∈ freeNilpotentLCS n r k)
        (g : FreeNilpotentGroup n r),
        (QuotientGroup.mk ⟨⁅x, g⁆, mem_lcs_comm_top hk hx g⟩ :
          FreeNilpotentFactor n r (k + 1)) ∈ T := by
      intro x hx g
      obtain ⟨w, rfl⟩ := freeNilpotentMk_surjective n r g
      refine FreeGroup.induction_on w ?_ (hcomm_gen x hx) ?_ ?_
      · have h1 : (QuotientGroup.mk ⟨⁅x, (1 : FreeNilpotentGroup n r)⁆,
            mem_lcs_comm_top hk hx 1⟩ : FreeNilpotentFactor n r (k + 1)) = 1 :=
          factor_mk_eq_one_of_mem _ (by rw [commutatorElement_one_right]; exact one_mem _)
        change (QuotientGroup.mk ⟨⁅x, (1 : FreeNilpotentGroup n r)⁆,
          mem_lcs_comm_top hk hx 1⟩ : FreeNilpotentFactor n r (k + 1)) ∈ T
        rw [h1]; exact one_mem _
      · intro i _
        have hinv_comm : ⁅x, (freeNilpotentGen n r i)⁻¹⁆ =
            (freeNilpotentGen n r i)⁻¹ * ⁅x, freeNilpotentGen n r i⁆⁻¹ *
              ((freeNilpotentGen n r i)⁻¹)⁻¹ := by
          rw [commutatorElement_inv_right, commutatorElement_inv, inv_inv]
        have hinv_mod := comm_conj_mod_lcs (n := n) (r := r) (k := k + 1) (by omega)
          (inv_mem (mem_lcs_comm_top hk hx (freeNilpotentGen n r i))) (freeNilpotentGen n r i)⁻¹
        have hmk_inv : (QuotientGroup.mk ⟨⁅x, (freeNilpotentGen n r i)⁻¹⁆,
              mem_lcs_comm_top hk hx _⟩ : FreeNilpotentFactor n r (k + 1)) =
            (QuotientGroup.mk ⟨⁅x, freeNilpotentGen n r i⁆,
              mem_lcs_comm_top hk hx _⟩)⁻¹ := by
          rw [← QuotientGroup.mk_inv]
          refine Eq.trans ?_ hinv_mod
          congr 1; exact Subtype.ext hinv_comm
        exact hmk_inv ▸ inv_mem (hcomm_gen x hx i)
      · intro w₁ w₂ ih₁ ih₂
        have hrew : freeNilpotentMk n r (w₁ * w₂) =
            freeNilpotentMk n r w₁ * freeNilpotentMk n r w₂ := map_mul _ w₁ w₂
        have hconj_eq : ⁅x, freeNilpotentMk n r (w₁ * w₂)⁆ =
            ⁅x, freeNilpotentMk n r w₁⁆ *
              (freeNilpotentMk n r w₁ * ⁅x, freeNilpotentMk n r w₂⁆ *
                (freeNilpotentMk n r w₁)⁻¹) := by
          rw [hrew, commutatorElement_mul_right_eq_mul_conj]; simp [mul_assoc]
        have hconj_mod := comm_conj_mod_lcs (n := n) (r := r) (k := k + 1) (by omega)
          (mem_lcs_comm_top hk hx (freeNilpotentMk n r w₂)) (freeNilpotentMk n r w₁)
        have hmk_mul : (QuotientGroup.mk ⟨⁅x, freeNilpotentMk n r (w₁ * w₂)⁆,
              mem_lcs_comm_top hk hx _⟩ : FreeNilpotentFactor n r (k + 1)) =
            (QuotientGroup.mk ⟨⁅x, freeNilpotentMk n r w₁⁆, mem_lcs_comm_top hk hx _⟩ :
              FreeNilpotentFactor n r (k + 1)) *
              QuotientGroup.mk ⟨⁅x, freeNilpotentMk n r w₂⁆, mem_lcs_comm_top hk hx _⟩ := by
          rw [← hconj_mod, ← QuotientGroup.mk_mul]
          congr 1; exact Subtype.ext hconj_eq
        exact hmk_mul ▸ mul_mem ih₁ ih₂
    rw [eq_top_iff]; intro q _
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [freeNilpotentLCS_succ_of_pos n r hk] at hz
    refine Subgroup.closure_induction (p := fun y hy ↦
        (QuotientGroup.mk ⟨y, by rw [freeNilpotentLCS_succ_of_pos n r hk]; exact hy⟩ :
          FreeNilpotentFactor n r (k + 1)) ∈ T) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, g, _, rfl⟩; exact hcomm_mem x hx g
    · change (QuotientGroup.mk (1 : ↥(freeNilpotentLCS n r (k + 1))) :
          FreeNilpotentFactor n r (k + 1)) ∈ T
      rw [QuotientGroup.mk_one]; exact one_mem _
    · intro a b ha hb iha ihb
      have hmul : (QuotientGroup.mk ⟨a * b, by
          rw [freeNilpotentLCS_succ_of_pos n r hk]; exact mul_mem ha hb⟩ :
          FreeNilpotentFactor n r (k + 1)) =
          QuotientGroup.mk ⟨a, by rw [freeNilpotentLCS_succ_of_pos n r hk]; exact ha⟩ *
            QuotientGroup.mk ⟨b, by rw [freeNilpotentLCS_succ_of_pos n r hk]; exact hb⟩ := by
        rw [← QuotientGroup.mk_mul]; rfl
      rw [hmul]; exact mul_mem iha ihb
    · intro a ha iha
      have hinv : (QuotientGroup.mk ⟨a⁻¹, by
          rw [freeNilpotentLCS_succ_of_pos n r hk]; exact inv_mem ha⟩ :
          FreeNilpotentFactor n r (k + 1)) =
          (QuotientGroup.mk ⟨a, by rw [freeNilpotentLCS_succ_of_pos n r hk]; exact ha⟩)⁻¹ := by
        rw [← QuotientGroup.mk_inv]; rfl
      rw [hinv]; exact inv_mem iha

theorem fg_additive_freeNilpotentFactor (n r s : ℕ) [Fact (1 ≤ s)] :
    Module.Finite ℤ (Additive (FreeNilpotentFactor n r s)) := by
  classical
  have hfg_grp : Group.FG (FreeNilpotentFactor n r s) := fg_freeNilpotentFactor n r s Fact.out
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hfg_grp
  refine ⟨⟨hS_fin.toFinset.image Additive.ofMul, ?_⟩⟩
  rw [eq_top_iff]; intro x _
  have hx : Additive.toMul x ∈ Subgroup.closure S := hS_gen ▸ Subgroup.mem_top _
  refine Subgroup.closure_induction (p := fun y _ ↦
      Additive.ofMul y ∈ Submodule.span ℤ (hS_fin.toFinset.image Additive.ofMul : Set _))
    (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (hS_fin.mem_toFinset.mpr hy))))
    (by simp) (fun a b _ _ ha hb ↦ by rw [ofMul_mul]; exact add_mem ha hb)
    (fun a _ ha ↦ by
      change Additive.ofMul a⁻¹ ∈ _; rw [ofMul_inv]; exact neg_mem ha) hx

theorem isAddTorsionFree_additive_freeNilpotentFactor (n r s : ℕ) (hs1 : 1 ≤ s) :
    let _ : Fact (1 ≤ s) := ⟨hs1⟩
    Module.IsTorsionFree ℤ (Additive (FreeNilpotentFactor n r s)) := by
  let _ : Fact (1 ≤ s) := ⟨hs1⟩
  have hmul := isMulTorsionFree_freeNilpotentFactor n r s hs1
  rw [Module.isTorsionFree_int_iff_hasUniqueDiv]
  refine ⟨fun k hk a b hkab ↦ ?_⟩
  have hmul_ab : (Additive.toMul a) ^ k = (Additive.toMul b) ^ k := by
    simpa only [toMul_nsmul] using congrArg Additive.toMul hkab
  exact Additive.toMul.injective (hmul.eq_of_pow_eq_pow_of_commute hk (mul_comm _ _) hmul_ab)

/-- Existence of a $\mathbb{Z}$-basis of `Additive (FreeNilpotentFactor n r 1)` matching
$\bar{Z}_i$. -/
theorem freeNilpotentFactor_one_basis_aux (n r : ℕ) (hr1 : 1 ≤ r) :
    let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
    ∃ (B : Module.Basis (Fin n) ℤ (Additive (FreeNilpotentFactor n r 1))),
      ∀ i : Fin n,
        B i = Additive.ofMul (QuotientGroup.mk ⟨freeNilpotentGen n r i, by simp⟩) := by
  let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
  let φ : FreeNilpotentGroup n r →* Multiplicative (Fin n → ℤ) :=
    freeNilpotentLift n r (fun i ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
      rw [Subgroup.lowerCentralSeries_succ, eq_bot_iff]; intro x hx
      refine Subgroup.closure_induction (p := fun z _ ↦ z = 1)
        ?_ rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, mul_one])
        (fun _ _ ha ↦ by rw [ha, inv_one]) hx
      rintro z ⟨a, _, b, _, rfl⟩
      change a * b * a⁻¹ * b⁻¹ = 1
      rw [mul_comm a b, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel])
  let ψ : ↥(freeNilpotentLCS n r 1) →* Multiplicative (Fin n → ℤ) :=
    φ.comp (freeNilpotentLCS n r 1).subtype
  have hker : (freeNilpotentLCS n r 2).subgroupOf (freeNilpotentLCS n r 1) ≤ ψ.ker := by
    intro ⟨g, _⟩ hmem
    change φ g = 1
    rw [Subgroup.mem_subgroupOf, freeNilpotentLCS_succ_of_pos n r le_rfl] at hmem
    refine Subgroup.closure_induction (p := fun z _ ↦ φ z = 1)
      ?_ (map_one φ) (fun _ _ _ _ ha hb ↦ by rw [map_mul, ha, hb, mul_one])
      (fun _ _ ha ↦ by rw [map_inv, ha, inv_one]) hmem
    rintro z ⟨a, _, b, _, rfl⟩
    change φ (a * b * a⁻¹ * b⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (φ a) (φ b),
      mul_assoc (φ b), mul_inv_cancel, mul_one, mul_inv_cancel]
  let qψ : FreeNilpotentFactor n r 1 →* Multiplicative (Fin n → ℤ) :=
    QuotientGroup.lift _ ψ hker
  have hqψ_gen (i : Fin n) :
      qψ (QuotientGroup.mk ⟨freeNilpotentGen n r i, by simp⟩) =
        Multiplicative.ofAdd (Pi.single i (1 : ℤ)) := by
    change φ (freeNilpotentGen n r i) = _
    exact freeNilpotentLift_gen n r _ _ i
  let πL : Additive (FreeNilpotentFactor n r 1) →ₗ[ℤ] (Fin n → ℤ) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun x ↦ Multiplicative.toAdd (qψ (Additive.toMul x))
        map_zero' := by simp [toMul_zero, map_one]
        map_add' := fun a b ↦ by simp [toMul_add, map_mul] }
  let gen : Fin n → Additive (FreeNilpotentFactor n r 1) := fun i ↦
    Additive.ofMul (QuotientGroup.mk ⟨freeNilpotentGen n r i, by simp⟩)
  have hπ_gen (i : Fin n) : πL (gen i) = Pi.single i (1 : ℤ) := hqψ_gen i
  have hspan : Submodule.span ℤ (Set.range gen) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨⟨g, _⟩, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    obtain ⟨w, rfl⟩ := freeNilpotentMk_surjective n r g
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · change Additive.ofMul (QuotientGroup.mk (1 : ↥(freeNilpotentLCS n r 1))) ∈ _
      rw [QuotientGroup.mk_one]; exact Submodule.zero_mem _
    · intro i; exact Submodule.subset_span ⟨i, rfl⟩
    · intro i _
      have hinv : Additive.ofMul (QuotientGroup.mk
          (⟨freeNilpotentMk n r (FreeGroup.of i)⁻¹, by simp⟩ : ↥(freeNilpotentLCS n r 1))) =
          -gen i := by
        apply Additive.toMul.injective
        change (QuotientGroup.mk (⟨(freeNilpotentGen n r i)⁻¹, by simp⟩ :
            ↥(freeNilpotentLCS n r 1)) : FreeNilpotentFactor n r 1) =
          (QuotientGroup.mk (⟨freeNilpotentGen n r i, by simp⟩ :
            ↥(freeNilpotentLCS n r 1)))⁻¹
        rw [← QuotientGroup.mk_inv]; rfl
      change Additive.ofMul (QuotientGroup.mk
          (⟨freeNilpotentMk n r (FreeGroup.of i)⁻¹, by simp⟩ : ↥(freeNilpotentLCS n r 1))) ∈ _
      rw [hinv]; exact neg_mem (Submodule.subset_span ⟨i, rfl⟩)
    · intro w₁ w₂ hw₁ hw₂
      have hmul : Additive.ofMul (QuotientGroup.mk
          (⟨freeNilpotentMk n r (w₁ * w₂), by simp⟩ : ↥(freeNilpotentLCS n r 1))) =
          Additive.ofMul (QuotientGroup.mk
              (⟨freeNilpotentMk n r w₁, by simp⟩ : ↥(freeNilpotentLCS n r 1)) :
              FreeNilpotentFactor n r 1) +
            Additive.ofMul (QuotientGroup.mk
              (⟨freeNilpotentMk n r w₂, by simp⟩ : ↥(freeNilpotentLCS n r 1)) :
              FreeNilpotentFactor n r 1) := by
        change (QuotientGroup.mk
            (⟨freeNilpotentMk n r (w₁ * w₂), by simp⟩ : ↥(freeNilpotentLCS n r 1)) :
            FreeNilpotentFactor n r 1) =
          QuotientGroup.mk
            (⟨freeNilpotentMk n r w₁, by simp⟩ : ↥(freeNilpotentLCS n r 1)) *
            QuotientGroup.mk
              (⟨freeNilpotentMk n r w₂, by simp⟩ : ↥(freeNilpotentLCS n r 1))
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem]
        have hsub : (⟨freeNilpotentMk n r (w₁ * w₂), by simp⟩ : ↥(freeNilpotentLCS n r 1)) /
            (⟨freeNilpotentMk n r w₁, by simp⟩ * ⟨freeNilpotentMk n r w₂, by simp⟩) = 1 := by
          apply Subtype.ext
          change freeNilpotentMk n r (w₁ * w₂) *
              (freeNilpotentMk n r w₁ * freeNilpotentMk n r w₂)⁻¹ = 1
          rw [map_mul, mul_inv_cancel]
        rw [hsub]; exact one_mem _
      change Additive.ofMul (QuotientGroup.mk
          (⟨freeNilpotentMk n r (w₁ * w₂), by simp⟩ : ↥(freeNilpotentLCS n r 1))) ∈ _
      rw [hmul]; exact add_mem hw₁ hw₂
  have hli : LinearIndependent ℤ gen := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hev := congrArg (fun z ↦ (πL z) i) hc
    rw [map_sum, map_zero, Pi.zero_apply, Finset.sum_apply] at hev
    simp only [map_smul, smul_eq_mul, hπ_gen, Pi.smul_apply] at hev
    have hsum : (∑ x : Fin n, c x • (Pi.single x (1 : ℤ) : Fin n → ℤ) i) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact hsum.symm.trans hev
  exact ⟨Module.Basis.mk hli hspan.ge, fun i ↦ Module.Basis.mk_apply hli hspan.ge i⟩

/-- Rank of `Additive (FreeNilpotentFactor n r s)` when $s \ge 1$. -/
noncomputable def factorBasisDimAux (n r s : ℕ) (hs1 : 1 ≤ s) : ℕ :=
  let _ : Fact (1 ≤ s) := ⟨hs1⟩
  let _ : Module.Finite ℤ (Additive (FreeNilpotentFactor n r s)) :=
    fg_additive_freeNilpotentFactor n r s
  let _ : Module.IsTorsionFree ℤ (Additive (FreeNilpotentFactor n r s)) :=
    isAddTorsionFree_additive_freeNilpotentFactor n r s hs1
  Module.finrank ℤ (Additive (FreeNilpotentFactor n r s))

/-- Rank $\dim_{\mathbb{Z}}(\mathscr{N}^{(s)}/\mathscr{N}^{(s+1)})$ ($0$ when $s = 0$). -/
noncomputable def factorBasisDim (n r s : ℕ) : ℕ :=
  if hs1 : 1 ≤ s then factorBasisDimAux n r s hs1 else 0

theorem factorBasisDim_eq (n r s : ℕ) (hs1 : 1 ≤ s) :
    factorBasisDim n r s = factorBasisDimAux n r s hs1 := by
  simp [factorBasisDim, hs1]

theorem factorBasisDim_one (n r : ℕ) (hr1 : 1 ≤ r) :
    factorBasisDim n r 1 = n := by
  let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
  let _ : Module.Finite ℤ (Additive (FreeNilpotentFactor n r 1)) :=
    fg_additive_freeNilpotentFactor n r 1
  let _ : Module.IsTorsionFree ℤ (Additive (FreeNilpotentFactor n r 1)) :=
    isAddTorsionFree_additive_freeNilpotentFactor n r 1 le_rfl
  rw [factorBasisDim_eq n r 1 le_rfl]
  change Module.finrank ℤ (Additive (FreeNilpotentFactor n r 1)) = n
  obtain ⟨B, _⟩ := freeNilpotentFactor_one_basis_aux n r hr1
  exact (Module.finrank_eq_card_basis B).trans (Fintype.card_fin n)

/-- Chosen $\mathbb{Z}$-basis of `Additive (FreeNilpotentFactor n r 1)` matching $\bar{Z}_i$. -/
noncomputable def factorBasisOne (n r : ℕ) (hr1 : 1 ≤ r) :
    let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
    Module.Basis (Fin n) ℤ (Additive (FreeNilpotentFactor n r 1)) :=
  Classical.choose (freeNilpotentFactor_one_basis_aux n r hr1)

theorem factorBasisOne_apply (n r : ℕ) (hr1 : 1 ≤ r) (i : Fin n) :
    let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
    factorBasisOne n r hr1 i =
      Additive.ofMul (QuotientGroup.mk ⟨freeNilpotentGen n r i, by simp⟩) := by
  let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
  exact Classical.choose_spec (freeNilpotentFactor_one_basis_aux n r hr1) i

/-- Chosen $\mathbb{Z}$-basis of `Additive (FreeNilpotentFactor n r s)` ($s \ge 1$), coinciding
with the generators $\bar{Z}_i$ when $s = 1 \le r$. -/
noncomputable def factorBasisObj (n r s : ℕ) (hs1 : 1 ≤ s) :
    let _ : Fact (1 ≤ s) := ⟨hs1⟩
    Module.Basis (Fin (factorBasisDim n r s)) ℤ (Additive (FreeNilpotentFactor n r s)) :=
  match s with
  | 0 => False.elim (by omega)
  | 1 =>
    if hr1 : 1 ≤ r then
      let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
      (factorBasisOne n r hr1).reindex (finCongr (factorBasisDim_one n r hr1).symm)
    else
      let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
      let _ : Module.Finite ℤ (Additive (FreeNilpotentFactor n r 1)) :=
        fg_additive_freeNilpotentFactor n r 1
      let _ : Module.IsTorsionFree ℤ (Additive (FreeNilpotentFactor n r 1)) :=
        isAddTorsionFree_additive_freeNilpotentFactor n r 1 le_rfl
      (Module.finBasis ℤ (Additive (FreeNilpotentFactor n r 1))).reindex
        (finCongr (factorBasisDim_eq n r 1 le_rfl).symm)
  | k + 2 =>
    let _ : Fact (1 ≤ k + 2) := ⟨by omega⟩
    let _ : Module.Finite ℤ (Additive (FreeNilpotentFactor n r (k + 2))) :=
      fg_additive_freeNilpotentFactor n r (k + 2)
    let _ : Module.IsTorsionFree ℤ (Additive (FreeNilpotentFactor n r (k + 2))) :=
      isAddTorsionFree_additive_freeNilpotentFactor n r (k + 2) (by omega)
    (Module.finBasis ℤ (Additive (FreeNilpotentFactor n r (k + 2)))).reindex
      (finCongr (factorBasisDim_eq n r (k + 2) (by omega)).symm)

theorem factorBasisObj_one_apply (n r : ℕ) (hr1 : 1 ≤ r) (i : Fin n) :
    let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
    factorBasisObj n r 1 le_rfl (Fin.cast (factorBasisDim_one n r hr1).symm i) =
      Additive.ofMul (QuotientGroup.mk ⟨freeNilpotentGen n r i, by simp⟩) := by
  let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
  dsimp only [factorBasisObj]
  split_ifs
  simp only [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
  have hi : Fin.cast (factorBasisDim_one n r hr1)
      (Fin.cast (factorBasisDim_one n r hr1).symm i) = i := by
    ext; simp
  rw [hi]
  exact factorBasisOne_apply n r hr1 i

/-- Lifted representatives in $\mathscr{N}^{(s)}$ for the $\mathbb{Z}$-basis of
`FreeNilpotentFactor n r s`. -/
noncomputable def factorBasisElem (n r s : ℕ) (hs1 : 1 ≤ s)
    (i : Fin (factorBasisDim n r s)) : ↥(freeNilpotentLCS n r s) :=
  match s with
  | 0 => False.elim (by omega)
  | 1 =>
    if hr1 : 1 ≤ r then
      ⟨freeNilpotentGen n r (Fin.cast (factorBasisDim_one n r hr1) i), by simp⟩
    else
      let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
      Classical.choose (QuotientGroup.mk_surjective
        (Additive.toMul (factorBasisObj n r 1 le_rfl i)))
  | k + 2 =>
    let _ : Fact (1 ≤ k + 2) := ⟨by omega⟩
    Classical.choose (QuotientGroup.mk_surjective
      (Additive.toMul (factorBasisObj n r (k + 2) (by omega) i)))

theorem factorBasisElem_mk (n r s : ℕ) (hs1 : 1 ≤ s)
    (i : Fin (factorBasisDim n r s)) :
    let _ : Fact (1 ≤ s) := ⟨hs1⟩
    Additive.ofMul (QuotientGroup.mk (factorBasisElem n r s hs1 i) :
      FreeNilpotentFactor n r s) = factorBasisObj n r s hs1 i := by
  match s with
  | 0 => omega
  | 1 =>
    let _ : Fact (1 ≤ 1) := ⟨le_rfl⟩
    by_cases hr1 : 1 ≤ r
    · dsimp only [factorBasisElem]
      split_ifs
      have hi : i = Fin.cast (factorBasisDim_one n r hr1).symm
          (Fin.cast (factorBasisDim_one n r hr1) i) := by
        ext; simp
      conv_rhs => rw [hi, factorBasisObj_one_apply n r hr1]
    · dsimp only [factorBasisElem]
      split_ifs
      exact Additive.toMul.injective (Classical.choose_spec (QuotientGroup.mk_surjective
        (Additive.toMul (factorBasisObj n r 1 le_rfl i))))
  | k + 2 =>
    let _ : Fact (1 ≤ k + 2) := ⟨by omega⟩
    dsimp only [factorBasisElem]
    exact Additive.toMul.injective (Classical.choose_spec (QuotientGroup.mk_surjective
      (Additive.toMul (factorBasisObj n r (k + 2) (by omega) i))))

theorem factorBasisElem_one_eq (n r : ℕ) (hr1 : 1 ≤ r) (i : Fin n) :
    (factorBasisElem n r 1 le_rfl (Fin.cast (factorBasisDim_one n r hr1).symm i)).1 =
      freeNilpotentGen n r i := by
  dsimp only [factorBasisElem]
  split_ifs
  have hi : Fin.cast (factorBasisDim_one n r hr1)
      (Fin.cast (factorBasisDim_one n r hr1).symm i) = i := by
    ext; simp
  change freeNilpotentGen n r _ = freeNilpotentGen n r i
  rw [hi]

theorem freeNilpotentLCS_factor_step_coord {n r s : ℕ} (hs1 : 1 ≤ s)
    (h : FreeNilpotentGroup n r) (hh : h ∈ freeNilpotentLCS n r s) :
    ∃! c : Fin (factorBasisDim n r s) → ℤ,
      ((List.ofFn fun j : Fin (factorBasisDim n r s) ↦
          (factorBasisElem n r s hs1 j).1 ^ c j).prod)⁻¹ * h ∈
        freeNilpotentLCS n r (s + 1) := by
  let _ : Fact (1 ≤ s) := ⟨hs1⟩
  let B := factorBasisObj n r s hs1
  let q : FreeNilpotentFactor n r s := QuotientGroup.mk ⟨h, hh⟩
  have hprod_eq (c : Fin (factorBasisDim n r s) → ℤ) :
      (QuotientGroup.mk (List.ofFn fun j : Fin (factorBasisDim n r s) ↦
          (factorBasisElem n r s hs1 j) ^ c j).prod : FreeNilpotentFactor n r s) =
        Additive.toMul (∑ j : Fin (factorBasisDim n r s), c j • B j) := by
    have hmap : (QuotientGroup.mk (List.ofFn fun j : Fin (factorBasisDim n r s) ↦
          (factorBasisElem n r s hs1 j) ^ c j).prod : FreeNilpotentFactor n r s) =
        (List.map (QuotientGroup.mk' _) (List.ofFn fun j : Fin (factorBasisDim n r s) ↦
          factorBasisElem n r s hs1 j ^ c j)).prod := by
      rw [← map_list_prod (QuotientGroup.mk' _)]; rfl
    rw [hmap, List.map_ofFn]
    have hfun : ((QuotientGroup.mk' ((freeNilpotentLCS n r (s + 1)).subgroupOf
          (freeNilpotentLCS n r s))) ∘
        fun j : Fin (factorBasisDim n r s) ↦ factorBasisElem n r s hs1 j ^ c j) =
        fun j : Fin (factorBasisDim n r s) ↦ Additive.toMul (c j • B j) := by
      ext j
      change QuotientGroup.mk (factorBasisElem n r s hs1 j ^ c j) = Additive.toMul (c j • B j)
      rw [QuotientGroup.mk_zpow, ← factorBasisElem_mk n r s hs1 j, toMul_zsmul]
      rfl
    rw [hfun, Fin.prod_ofFn, ← toMul_sum]
  have hmem_iff (c : Fin (factorBasisDim n r s) → ℤ) :
      ((List.ofFn fun j : Fin (factorBasisDim n r s) ↦
          (factorBasisElem n r s hs1 j).1 ^ c j).prod)⁻¹ * h ∈
        freeNilpotentLCS n r (s + 1) ↔
      ∑ j : Fin (factorBasisDim n r s), c j • B j = Additive.ofMul q := by
    let P : ↥(freeNilpotentLCS n r s) :=
      (List.ofFn fun j : Fin (factorBasisDim n r s) ↦ (factorBasisElem n r s hs1 j) ^ c j).prod
    have hP_coe : P.1 = (List.ofFn fun j : Fin (factorBasisDim n r s) ↦
        (factorBasisElem n r s hs1 j).1 ^ c j).prod := by
      change (freeNilpotentLCS n r s).subtype P = _
      dsimp only [P]
      rw [map_list_prod, List.map_ofFn]
      rfl
    have hsub_eq : ((List.ofFn fun j : Fin (factorBasisDim n r s) ↦
        (factorBasisElem n r s hs1 j).1 ^ c j).prod)⁻¹ * h = (P⁻¹ * ⟨h, hh⟩).1 := by
      rw [← hP_coe]; rfl
    rw [hsub_eq, ← Subgroup.mem_subgroupOf (H := freeNilpotentLCS n r (s + 1))
        (K := freeNilpotentLCS n r s), ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, inv_mul_eq_one]
    change (QuotientGroup.mk P : FreeNilpotentFactor n r s) = q ↔
      ∑ j, c j • B j = Additive.ofMul q
    rw [hprod_eq c]
    exact ⟨fun he ↦ by rw [← he]; rfl, fun he ↦ by rw [he]; rfl⟩
  refine ⟨fun j ↦ B.repr (Additive.ofMul q) j, (hmem_iff _).mpr (B.sum_repr _), fun c hc ↦ ?_⟩
  have heq : ∑ j : Fin (factorBasisDim n r s), c j • B j =
      ∑ j : Fin (factorBasisDim n r s), B.repr (Additive.ofMul q) j • B j :=
    ((hmem_iff c).mp hc).trans (B.sum_repr (Additive.ofMul q)).symm
  have hlin := Fintype.linearIndependent_iff.mp B.linearIndependent
    (fun j ↦ c j - B.repr (Additive.ofMul q) j)
    (by simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self])
  ext j; exact sub_eq_zero.mp (hlin j)

end FactorBases

end Papers.arxiv_2406_02526
