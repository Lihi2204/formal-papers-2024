module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2409_08571.StructureBasic

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.Finite.Hall.Solvable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.GroupTheory.Solvable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm

/-!
# Structure of Solvable Cube-Free $p'$-Subgroups of $\mathrm{GL}(2, q)$

This module completes the formalization of Lemma 1 (`strctre_of_cbe_fre_sbgrps_of_GL`) of
Kumar–Venkataraman (`arXiv:2409.08571`) on top of `StructureBasic`:

- Imprimitive cube-free subgroups conjugate into $M(2, q)$ and split internally as $L \rtimes P$
  with $L \le D(2, q)$ and $P$ cyclic of order $2^\beta$ ($\beta \in \{1, 2\}$).
- Primitive solvable cube-free $p'$-subgroups conjugate into $N(2, q)$ and are either cyclic
  (inside $S(2, q)$) or split internally as $L \rtimes P$ with $L \le S(2, q)$ of odd order and
  $P$ a Sylow $2$-subgroup.
- Combined structure theorem `strctre_of_cbe_fre_sbgrps_of_GL` covering parts (a), (b), and (c).

## Main declarations

- `exists_conj_le_monomialSubgroup_of_isImprimitive`, `imprimitive_decomp_of_le_monomialSubgroup`:
  monomial conjugation and internal semidirect splitting for cube-free imprimitive subgroups.
- `exists_conj_le_nonSplitTorus_of_isIrreducible_of_isMulCommutative`,
  `le_center_of_normal_of_isReducible_of_isPrimitive`: non-split torus conjugation of abelian
  irreducible $p'$-subgroups and centrality of reducible normal $p'$-subgroups of primitive groups.
- `nonSplitNormalizer_sylow_decomp`, `isSolvable_of_le_nonSplitTorusNormalizer`,
  `exists_conj_le_nonSplitTorusNormalizer_of_isPrimitive`: Sylow splitting in $N(2, q)$,
  solvability of subgroups of $N(2, q)$, and Lemma 1(c).
- `strctre_of_cbe_fre_sbgrps_of_GL`: combined Lemma 1.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 1, lines 207--226):
  Lemma `\label{strctre_of_cbe_fre_sbgrps_of_GL}` and its proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Internal normal-$2'$ and Sylow-$2$ complement helpers -/

section InternalHelpers

private lemma normal_map_piCore_compl_of_normal {G : Type*} [Group G]
    {H N : Subgroup G} (hNH : N ≤ H) (hnorm : (N.subgroupOf H).Normal) (π : Set ℕ) :
    (((Subgroup.piCore π N).map N.subtype).subgroupOf H).Normal := by
  let e : N ≃* ↥(N.subgroupOf H) := (Subgroup.subgroupOfEquivOfLe hNH).symm
  let L_sub : Subgroup ↥(N.subgroupOf H) := Subgroup.piCore π ↥(N.subgroupOf H)
  have hmap_char : (L_sub.map (N.subgroupOf H).subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  have heq : L_sub.map (N.subgroupOf H).subtype =
      ((Subgroup.piCore π N).map N.subtype).subgroupOf H := by
    have hpi : (Subgroup.piCore π N).map e.toMonoidHom = L_sub := e.map_piCore π
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨⟨y, hy⟩, hyL, hyx⟩
      have hy' : (⟨y, hy⟩ : N.subgroupOf H) ∈ L_sub := hyL
      rw [← hpi] at hy'
      obtain ⟨z, hz, hze⟩ := Subgroup.mem_map.mp hy'
      have hzx : (z : G) = x :=
        (congrArg (fun t : ↥(N.subgroupOf H) ↦ (t : G)) hze).trans (congrArg Subtype.val hyx)
      exact ⟨z, hz, hzx⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨⟨(z : G), hNH z.2⟩, Subgroup.mem_subgroupOf.mpr z.2⟩, ?_, rfl⟩
      rw [← hpi]
      exact Subgroup.mem_map.mpr ⟨z, hz, rfl⟩
  exact heq ▸ hmap_char

private lemma sup_eq_of_normal_disjoint_card_mul {G : Type*} [Group G] [Finite G]
    {H L P : Subgroup G} (hLH : L ≤ H) (hPH : P ≤ H) (hnorm : (L.subgroupOf H).Normal)
    (hdisj : Disjoint L P) (hcard : Nat.card L * Nat.card P = Nat.card H) :
    L ⊔ P = H := by
  have hle : L ⊔ P ≤ H := sup_le hLH hPH
  let S := L ⊔ P
  have hnorm_S : (L.subgroupOf S).Normal :=
    ⟨fun ⟨n, hnS⟩ hnL ⟨s, hsS⟩ ↦ hnorm.conj_mem ⟨n, hle hnS⟩ hnL ⟨s, hle hsS⟩⟩
  let e : ↥L × ↥P ≃ ↥S :=
    { toFun := fun xy ↦
        ⟨xy.1.1 * xy.2.1, S.mul_mem ((le_sup_left : L ≤ S) xy.1.2)
          ((le_sup_right : P ≤ S) xy.2.2)⟩
      invFun := fun s ↦ by
        classical
        have hs_mem : (⟨s.1, s.2⟩ : S) ∈ (P.subgroupOf S) ⊔ (L.subgroupOf S) := by
          have htop : (P.subgroupOf S) ⊔ (L.subgroupOf S) = ⊤ := by
            rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top,
              Subgroup.range_subtype, Subgroup.map_subgroupOf_eq_of_le le_sup_right,
              Subgroup.map_subgroupOf_eq_of_le le_sup_left, sup_comm]
          rw [htop]
          exact Subgroup.mem_top _
        have hmul : (⟨s.1, s.2⟩ : S) ∈
            ((P.subgroupOf S : Set S) * (L.subgroupOf S : Set S)) := by
          rwa [← Subgroup.mul_normal (P.subgroupOf S) (L.subgroupOf S)]
        let p_witness := Classical.choose hmul
        have hp_spec := Classical.choose_spec hmul
        let l_witness := Classical.choose hp_spec.2
        have hl_spec := Classical.choose_spec hp_spec.2
        have hpP : (p_witness : G) ∈ P := Subgroup.mem_subgroupOf.mp hp_spec.1
        have hlL : (l_witness : G) ∈ L := Subgroup.mem_subgroupOf.mp hl_spec.1
        have hconjL : (p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹ ∈ L :=
          Subgroup.mem_subgroupOf.mp (hnorm_S.conj_mem l_witness hl_spec.1 p_witness)
        exact (⟨_, hconjL⟩, ⟨_, hpP⟩)
      left_inv := fun ⟨⟨x, hxL⟩, ⟨y, hyP⟩⟩ ↦ by
        classical
        set s : S := ⟨x * y, S.mul_mem ((le_sup_left : L ≤ S) hxL) ((le_sup_right : P ≤ S) hyP)⟩
        have hs_mem : s ∈ (P.subgroupOf S) ⊔ (L.subgroupOf S) := by
          have htop : (P.subgroupOf S) ⊔ (L.subgroupOf S) = ⊤ := by
            rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top,
              Subgroup.range_subtype, Subgroup.map_subgroupOf_eq_of_le le_sup_right,
              Subgroup.map_subgroupOf_eq_of_le le_sup_left, sup_comm]
          rw [htop]
          exact Subgroup.mem_top _
        have hmul : s ∈ ((P.subgroupOf S : Set S) * (L.subgroupOf S : Set S)) := by
          rwa [← Subgroup.mul_normal (P.subgroupOf S) (L.subgroupOf S)]
        let p_witness := Classical.choose hmul
        have hp_spec := Classical.choose_spec hmul
        let l_witness := Classical.choose hp_spec.2
        have hl_spec := Classical.choose_spec hp_spec.2
        have hpP : (p_witness : G) ∈ P := Subgroup.mem_subgroupOf.mp hp_spec.1
        have hlL : (l_witness : G) ∈ L := Subgroup.mem_subgroupOf.mp hl_spec.1
        have hconjL : (p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹ ∈ L :=
          Subgroup.mem_subgroupOf.mp (hnorm_S.conj_mem l_witness hl_spec.1 p_witness)
        have hprod : ((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹) * (p_witness : G) =
            x * y := by
          calc ((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹) * (p_witness : G)
              = (p_witness : G) * (l_witness : G) := inv_mul_cancel_right _ _
            _ = s.1 := congrArg Subtype.val hl_spec.2
            _ = x * y := rfl
        have hinf : x⁻¹ * ((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹) ∈ L ⊓ P := by
          refine ⟨L.mul_mem (L.inv_mem hxL) hconjL, ?_⟩
          have heq : x⁻¹ * ((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹) =
              y * (p_witness : G)⁻¹ := by
            calc x⁻¹ * ((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹)
                = x⁻¹ * (((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹) *
                    (p_witness : G)) * (p_witness : G)⁻¹ := by group
              _ = x⁻¹ * (x * y) * (p_witness : G)⁻¹ := by rw [hprod]
              _ = y * (p_witness : G)⁻¹ := by group
          rw [heq]
          exact P.mul_mem hyP (P.inv_mem hpP)
        rw [hdisj.eq_bot, Subgroup.mem_bot] at hinf
        have hx_eq : (p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹ = x := by
          calc (p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹
              = x * (x⁻¹ * ((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹)) := by group
            _ = x * 1 := by rw [hinf]
            _ = x := mul_one x
        have hy_eq : (p_witness : G) = y := by
          calc (p_witness : G) = x⁻¹ * (x * (p_witness : G)) := by group
            _ = x⁻¹ * (((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹) *
                (p_witness : G)) := by rw [hx_eq]
            _ = x⁻¹ * (x * y) := by rw [hprod]
            _ = y := by group
        exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hy_eq)
      right_inv := fun s ↦ by
        classical
        have hs_mem : s ∈ (P.subgroupOf S) ⊔ (L.subgroupOf S) := by
          have htop : (P.subgroupOf S) ⊔ (L.subgroupOf S) = ⊤ := by
            rw [← Subgroup.map_subtype_inj, Subgroup.map_sup, Subgroup.map_top,
              Subgroup.range_subtype, Subgroup.map_subgroupOf_eq_of_le le_sup_right,
              Subgroup.map_subgroupOf_eq_of_le le_sup_left, sup_comm]
          rw [htop]
          exact Subgroup.mem_top _
        have hmul : s ∈ ((P.subgroupOf S : Set S) * (L.subgroupOf S : Set S)) := by
          rwa [← Subgroup.mul_normal (P.subgroupOf S) (L.subgroupOf S)]
        let p_witness := Classical.choose hmul
        have hp_spec := Classical.choose_spec hmul
        let l_witness := Classical.choose hp_spec.2
        have hl_spec := Classical.choose_spec hp_spec.2
        apply Subtype.ext
        calc ((p_witness : G) * (l_witness : G) * (p_witness : G)⁻¹) * (p_witness : G)
            = (p_witness : G) * (l_witness : G) := inv_mul_cancel_right _ _
          _ = s.1 := congrArg Subtype.val hl_spec.2 }
  have hcard_sup : Nat.card ↥(L ⊔ P) = Nat.card L * Nat.card P := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr e).symm
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_sup, hcard])

end InternalHelpers

/-! ### Part (b): Imprimitive cube-free subgroups -/

section ImprimitiveStructure

/-- Every imprimitive subgroup $K \le \mathrm{GL}(2, F)$ is conjugate to a subgroup of $M(2, F)$. -/
theorem exists_conj_le_monomialSubgroup_of_isImprimitive {F : Type*} [Field F]
    {K : Subgroup (GL (Fin 2) F)} (himp : IsImprimitiveGL2Subgroup K) :
    ∃ C : GL (Fin 2) F, MulAut.conj C • K ≤ monomialSubgroup F := by
  rw [isImprimitiveGL2Subgroup_iff] at himp
  rcases himp with ⟨_, V₁, V₂, h1, h2, hcompl, hperm⟩
  have hne₁ : V₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h1
    omega
  have hne₂ : V₂ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h2
    omega
  obtain ⟨v₁, hv₁_mem, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₁
  obtain ⟨v₂, hv₂_mem, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₂
  have hV₁ : V₁ = Submodule.span F ({v₁} : Set (Fin 2 → F)) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_mem)
    · rw [finrank_span_singleton hv₁0, h1]
  have hV₂ : V₂ = Submodule.span F ({v₂} : Set (Fin 2 → F)) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₂_mem)
    · rw [finrank_span_singleton hv₂0, h2]
  let Cmat : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
  have hlinind : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv1mem : c 0 • v₁ ∈ V₁ := V₁.smul_mem (c 0) hv₁_mem
    have hv2mem : c 1 • v₂ ∈ V₂ := V₂.smul_mem (c 1) hv₂_mem
    have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hinf1 : c 0 • v₁ ∈ V₁ ⊓ V₂ := by
      refine ⟨hv1mem, ?_⟩
      have heq : c 0 • v₁ = -(c 1 • v₂) := eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact V₂.neg_mem hv2mem
    have hbot1 : c 0 • v₁ = 0 := by rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hinf1
    have hbot2 : c 1 • v₂ = 0 := by
      have := hsum
      rw [hbot1, zero_add] at this
      exact this
    fin_cases i
    · exact (smul_eq_zero.mp hbot1).resolve_right hv₁0
    · exact (smul_eq_zero.mp hbot2).resolve_right hv₂0
  have hCdet : IsUnit Cmat.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    rw [Matrix.det_fin_two] at hdet0
    have hmat00 : Cmat 0 0 = v₁ 0 := rfl
    have hmat01 : Cmat 0 1 = v₂ 0 := rfl
    have hmat10 : Cmat 1 0 = v₁ 1 := rfl
    have hmat11 : Cmat 1 1 = v₂ 1 := rfl
    rw [hmat00, hmat01, hmat10, hmat11] at hdet0
    have hf := Fintype.linearIndependent_iff.mp hlinind
    by_cases hv10' : v₁ 0 = 0
    · have hv11' : v₁ 1 ≠ 0 := fun h ↦ hv₁0 (by ext i; fin_cases i <;> assumption)
      have hc : ![-v₂ 1, v₁ 1] 0 • v₁ + ![-v₂ 1, v₁ 1] 1 • v₂ = 0 := by
        ext i
        fin_cases i
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Fin.zero_eta]
          linear_combination -hdet0
        · simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have h1 := hf ![-v₂ 1, v₁ 1] (by simpa [Fin.sum_univ_two] using hc) 1
      exact hv11' (by simpa using h1)
    · have hc : ![-v₂ 0, v₁ 0] 0 • v₁ + ![-v₂ 0, v₁ 0] 1 • v₂ = 0 := by
        ext i
        fin_cases i
        · simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Fin.mk_one]
          linear_combination hdet0
      have h1 := hf ![-v₂ 0, v₁ 0] (by simpa [Fin.sum_univ_two] using hc) 1
      exact hv10' (by simpa using h1)
  let C : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' Cmat hCdet
  have hCe0 : C.1.mulVec ![1, 0] = v₁ := by
    ext i
    fin_cases i <;> simp [C, Cmat, Matrix.GeneralLinearGroup.mk'', Matrix.nonsingInvUnit,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hCe1 : C.1.mulVec ![0, 1] = v₂ := by
    ext i
    fin_cases i <;> simp [C, Cmat, Matrix.GeneralLinearGroup.mk'', Matrix.nonsingInvUnit,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨C⁻¹, fun g hg ↦ ?_⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv] at hg
  let k := C * g * C⁻¹
  have hmulVec_rel (u : Fin 2 → F) :
      C.1.mulVec (g.1.mulVec u) = k.1.mulVec (C.1.mulVec u) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2
    simp [k, mul_assoc]
  have hCinj : Function.Injective C.1.mulVec := by
    intro x y hxy
    have h := congrArg C⁻¹.1.mulVec hxy
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using h
  rw [mem_monomialSubgroup_iff]
  rcases hperm k hg with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · left
    have hv1' : k.1.mulVec v₁ ∈ V₁ := by
      have : k.1.mulVec v₁ ∈ Submodule.map (Matrix.mulVecLin k.1) V₁ := ⟨v₁, hv₁_mem, rfl⟩
      rwa [hk1] at this
    have hv2' : k.1.mulVec v₂ ∈ V₂ := by
      have : k.1.mulVec v₂ ∈ Submodule.map (Matrix.mulVecLin k.1) V₂ := ⟨v₂, hv₂_mem, rfl⟩
      rwa [hk2] at this
    rw [hV₁, Submodule.mem_span_singleton] at hv1'
    rw [hV₂, Submodule.mem_span_singleton] at hv2'
    obtain ⟨a, ha⟩ := hv1'
    obtain ⟨b, hb⟩ := hv2'
    have hg0 : g.1.mulVec ![1, 0] = a • ![1, 0] :=
      hCinj (by rw [hmulVec_rel, hCe0, ← ha, Matrix.mulVec_smul, hCe0])
    have hg1 : g.1.mulVec ![0, 1] = b • ![0, 1] :=
      hCinj (by rw [hmulVec_rel, hCe1, ← hb, Matrix.mulVec_smul, hCe1])
    rw [TauCeti.mem_diagonalTorus_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hg1 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hg0 1
    · exact absurd rfl hij
  · right
    have hv1' : k.1.mulVec v₁ ∈ V₂ := by
      have : k.1.mulVec v₁ ∈ Submodule.map (Matrix.mulVecLin k.1) V₁ := ⟨v₁, hv₁_mem, rfl⟩
      rwa [hk1] at this
    have hv2' : k.1.mulVec v₂ ∈ V₁ := by
      have : k.1.mulVec v₂ ∈ Submodule.map (Matrix.mulVecLin k.1) V₂ := ⟨v₂, hv₂_mem, rfl⟩
      rwa [hk2] at this
    rw [hV₂, Submodule.mem_span_singleton] at hv1'
    rw [hV₁, Submodule.mem_span_singleton] at hv2'
    obtain ⟨a, ha⟩ := hv1'
    obtain ⟨b, hb⟩ := hv2'
    have hg0 : g.1.mulVec ![1, 0] = a • ![0, 1] :=
      hCinj (by rw [hmulVec_rel, hCe0, ← ha, Matrix.mulVec_smul, hCe1])
    have hg1 : g.1.mulVec ![0, 1] = b • ![1, 0] :=
      hCinj (by rw [hmulVec_rel, hCe1, ← hb, Matrix.mulVec_smul, hCe0])
    rw [TauCeti.mem_diagonalTorus_iff]
    intro i j hij
    have heq0 : (g * TauCeti.GL2WeylElement F).1.mulVec ![1, 0] = b • ![1, 0] := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      have hwe0 : (TauCeti.GL2WeylElement F).1.mulVec ![1, 0] = ![0, 1] := by
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hwe0, hg1]
    have heq1 : (g * TauCeti.GL2WeylElement F).1.mulVec ![0, 1] = a • ![0, 1] := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      have hwe1 : (TauCeti.GL2WeylElement F).1.mulVec ![0, 1] = ![1, 0] := by
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hwe1, hg0]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heq1 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heq0 1
    · exact absurd rfl hij

/-- Any finite imprimitive subgroup $H \le M(2, q)$ of cube-free order admits an internal
semidirect decomposition $H = L \rtimes P$ with $L \le D(2, q)$, $L \trianglelefteq H$, and $P$
cyclic of order $2^\beta$ ($\beta \in \{1, 2\}$) with $P \not\le D(2, q)$. -/
theorem imprimitive_decomp_of_le_monomialSubgroup {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} (hHM : H ≤ monomialSubgroup F)
    (himp : IsImprimitiveGL2Subgroup H) (hcube : Nat.Cubefree (Nat.card H)) :
    ∃ (L P : Subgroup (GL (Fin 2) F)) (β : ℕ),
      (β = 1 ∨ β = 2) ∧ L ≤ TauCeti.diagonalTorus F 2 ∧ (L.subgroupOf H).Normal ∧
      P ≤ H ∧ ¬ P ≤ TauCeti.diagonalTorus F 2 ∧ IsCyclic P ∧ Nat.card P = 2 ^ β ∧
      Disjoint L P ∧ L ⊔ P = H := by
  have hnotD : ¬ H ≤ TauCeti.diagonalTorus F 2 := fun hHD ↦
    (isImprimitiveGL2Subgroup_iff.mp himp).1 (isReducibleGL2Subgroup_of_le_diagonalTorus hHD)
  obtain ⟨hHhat_norm, hHhat_idx⟩ := index_subgroup_of_mem_coset_le_normal hHM
    (diagonalTorus_normal_in_monomialSubgroup F) relIndex_diagonalTorus_monomialSubgroup hnotD
  let Hhat : Subgroup (GL (Fin 2) F) := H ⊓ TauCeti.diagonalTorus F 2
  have hHhat_le_H : Hhat ≤ H := inf_le_left
  have hHhat_le_D : Hhat ≤ TauCeti.diagonalTorus F 2 := inf_le_right
  have hcardH_eq : Nat.card H = 2 * Nat.card Hhat := by
    have hmul := (Hhat.subgroupOf H).card_mul_index
    rw [hHhat_idx, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHhat_le_H).toEquiv,
      mul_comm] at hmul
    exact hmul.symm
  have h2_dvd_H : 2 ∣ Nat.card H := ⟨Nat.card Hhat, hcardH_eq⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow 2 H) := inferInstance
  let P₁ : Subgroup (GL (Fin 2) F) := (P₀ : Subgroup H).map H.subtype
  have hP₁_le_H : P₁ ≤ H := Subgroup.map_subtype_le _
  have hP₁_pgroup : IsPGroup 2 P₁ := P₀.isPGroup.map H.subtype
  have hcardP₁ : Nat.card P₁ = 2 ^ (Nat.card H).factorization 2 := by
    rw [← Nat.card_congr ((P₀ : Subgroup H).equivMapOfInjective
      H.subtype H.subtype_injective).toEquiv]
    exact P₀.card_eq_multiplicity
  have hfact_pos : 1 ≤ (Nat.card H).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd Nat.card_pos.ne' h2_dvd_H
  have hfact_le : (Nat.card H).factorization 2 ≤ 2 :=
    (Nat.cubefree_iff_factorization_le_two hcube.ne_zero).mp hcube 2
  by_cases hP₁_cyc : IsCyclic P₁
  · let L₀ : Subgroup (GL (Fin 2) F) := (Subgroup.piCore ({2}ᶜ : Set ℕ) Hhat).map Hhat.subtype
    have hL₀_le_Hhat : L₀ ≤ Hhat := Subgroup.map_subtype_le _
    have hL₀_le_H : L₀ ≤ H := hL₀_le_Hhat.trans hHhat_le_H
    have hL₀_le_D : L₀ ≤ TauCeti.diagonalTorus F 2 := hL₀_le_Hhat.trans hHhat_le_D
    have hL₀_pi : IsPiGroup ({2}ᶜ : Set ℕ) L₀ :=
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) Hhat).map Hhat.subtype
    have hL₀_norm : (L₀.subgroupOf H).Normal :=
      normal_map_piCore_compl_of_normal hHhat_le_H hHhat_norm ({2}ᶜ : Set ℕ)
    have hdisj : Disjoint L₀ P₁ :=
      IsPiGroup.disjoint_of_disjoint disjoint_compl_left hL₀_pi
        (isPiGroup_singleton_iff_isPGroup.mpr hP₁_pgroup)
    have hHhat_comm : IsMulCommutative Hhat :=
      ⟨⟨fun a b ↦ by
        let eD : TauCeti.diagonalTorus F 2 ≃* (Fin 2 → Fˣ) :=
          (TauCeti.diagonalTorusEquiv F 2).symm
        have heq := eD.injective ((map_mul eD ⟨a.1, hHhat_le_D a.2⟩ ⟨b.1, hHhat_le_D b.2⟩).trans
          ((mul_comm _ _).trans (map_mul eD ⟨b.1, hHhat_le_D b.2⟩ ⟨a.1, hHhat_le_D a.2⟩).symm))
        exact Subtype.ext
          (congrArg (Subtype.val : ↥(TauCeti.diagonalTorus F 2) → GL (Fin 2) F) heq)⟩⟩
    have hHhat_nil : Group.IsNilpotent Hhat := by
      let _ : CommGroup Hhat :=
        { (inferInstance : Group Hhat) with mul_comm := mul_comm' (M := Hhat) }
      infer_instance
    have hL₀_hall : (Subgroup.piCore ({2}ᶜ : Set ℕ) Hhat).IsHallPiSubgroup ({2}ᶜ : Set ℕ) :=
      Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({2}ᶜ : Set ℕ) Hhat
    have hP_Hhat_hall : (Subgroup.piCore ({2} : Set ℕ) Hhat).IsHallPiSubgroup ({2} : Set ℕ) :=
      Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({2} : Set ℕ) Hhat
    have hcard_L₀_eq : Nat.card L₀ = Nat.card (Subgroup.piCore ({2}ᶜ : Set ℕ) Hhat) :=
      (Nat.card_congr ((Subgroup.piCore ({2}ᶜ : Set ℕ) Hhat).equivMapOfInjective
        Hhat.subtype Hhat.subtype_injective).toEquiv).symm
    have hcard_Hhat_prod :
        Nat.card (Subgroup.piCore ({2} : Set ℕ) Hhat) * Nat.card L₀ = Nat.card Hhat := by
      have h := Nat.card_congr (Subgroup.piCoreProdComplMulEquiv ({2} : Set ℕ) Hhat).toEquiv
      simpa [Nat.card_prod, hcard_L₀_eq, compl_compl] using h
    have hL₀_idx : Nat.card L₀ = (Subgroup.piCore ({2} : Set ℕ) Hhat).index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos
        (hcard_Hhat_prod.trans (Subgroup.piCore ({2} : Set ℕ) Hhat).card_mul_index.symm)
    have h2_not_L₀ : ¬ 2 ∣ Nat.card L₀ :=
      hL₀_idx ▸ hP_Hhat_hall.not_dvd_index Nat.prime_two (by simp)
    have hP_Hhat_pgroup : IsPGroup 2 (Subgroup.piCore ({2} : Set ℕ) Hhat) :=
      isPiGroup_singleton_iff_isPGroup.mp hP_Hhat_hall.1
    obtain ⟨k, hk⟩ := hP_Hhat_pgroup.exists_card_eq
    have hcard_LP : Nat.card L₀ * Nat.card P₁ = Nat.card H := by
      have hH_pow : Nat.card H = 2 ^ (k + 1) * Nat.card L₀ := by
        rw [hcardH_eq, ← hcard_Hhat_prod, hk, pow_succ', mul_assoc]
      have heq_two : Nat.card P₁ = 2 * 2 ^ k := by
        rw [hcardP₁]
        have hfact_H : (Nat.card H).factorization 2 = k + 1 := by
          have hl := Nat.factorization_mul
            (pow_pos (by decide : 0 < 2) (k + 1)).ne' (Nat.card_pos (α := L₀)).ne'
          rw [← hH_pow] at hl
          have hf0 : (Nat.card L₀).factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd h2_not_L₀
          have hl2 := DFunLike.congr_fun hl 2
          simpa [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, hf0] using hl2
        rw [hfact_H, pow_succ']
      rw [heq_two, hH_pow]
      ring
    have hsup_eq : L₀ ⊔ P₁ = H :=
      sup_eq_of_normal_disjoint_card_mul hL₀_le_H hP₁_le_H hL₀_norm hdisj hcard_LP
    have hnot_P₁_D : ¬ P₁ ≤ TauCeti.diagonalTorus F 2 := fun hPD ↦
      hnotD (hsup_eq ▸ sup_le hL₀_le_D hPD)
    have hbeta : (Nat.card H).factorization 2 = 1 ∨ (Nat.card H).factorization 2 = 2 := by omega
    exact ⟨L₀, P₁, (Nat.card H).factorization 2, hbeta, hL₀_le_D, hL₀_norm, hP₁_le_H,
      hnot_P₁_D, hP₁_cyc, hcardP₁, hdisj, hsup_eq⟩
  · have hP₁_card_ne2 : Nat.card P₁ ≠ 2 := by
      intro h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact hP₁_cyc (isCyclic_of_prime_card h2)
    have hfact2 : (Nat.card H).factorization 2 = 2 := by
      have : (Nat.card H).factorization 2 = 1 ∨ (Nat.card H).factorization 2 = 2 := by omega
      rcases this with h1 | h2
      · rw [h1, pow_one] at hcardP₁
        exact absurd hcardP₁ hP₁_card_ne2
      · exact h2
    rw [hfact2, show (2 : ℕ) ^ 2 = 4 by norm_num] at hcardP₁
    have hP₁_not_Hhat : ¬ P₁ ≤ Hhat := by
      intro hle
      have h4_Hhat : 4 ∣ Nat.card Hhat := hcardP₁ ▸ Subgroup.card_dvd_of_le hle
      have h8_H : 2 ^ 3 ∣ Nat.card H := by
        rw [hcardH_eq]
        obtain ⟨k, hk⟩ := h4_Hhat
        exact ⟨k, by rw [hk]; ring⟩
      exact Nat.cubefree_iff.mp hcube 2 Nat.prime_two h8_H
    have hu_ex : ∃ u ∈ P₁, u ∉ Hhat := by
      by_contra hnone
      push Not at hnone
      exact hP₁_not_Hhat hnone
    obtain ⟨u, huP₁, hu_not_Hhat⟩ := hu_ex
    have hu_ne_one : u ≠ 1 := fun h ↦ hu_not_Hhat (h ▸ Hhat.one_mem)
    have hu_ord : orderOf u = 2 := by
      have hdvd4 : orderOf u ∣ 2 ^ 2 := by
        have h : orderOf (⟨u, huP₁⟩ : P₁) ∣ Nat.card P₁ := orderOf_dvd_natCard _
        simpa [Subgroup.orderOf_mk, hcardP₁] using h
      have hne1 : orderOf u ≠ 1 := mt orderOf_eq_one_iff.mp hu_ne_one
      have hne4 : orderOf u ≠ 4 := by
        intro h4
        apply hP₁_cyc
        refine ⟨⟨⟨u, huP₁⟩, fun y ↦ ?_⟩⟩
        have hcy : Subgroup.zpowers (⟨u, huP₁⟩ : P₁) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, Subgroup.orderOf_mk, h4, hcardP₁]
        exact Subgroup.mem_zpowers_iff.mp (hcy ▸ Subgroup.mem_top y)
      have hdiv : orderOf u = 1 ∨ orderOf u = 2 ∨ orderOf u = 4 := by
        obtain ⟨j, hj, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd4
        interval_cases j <;> simp_all
      rcases hdiv with h1 | h2 | h4
      · exact absurd h1 hne1
      · exact h2
      · exact absurd h4 hne4
    let P := Subgroup.zpowers u
    have hP_le_H : P ≤ H := Subgroup.zpowers_le.mpr (hP₁_le_H huP₁)
    have hP_not_D : ¬ P ≤ TauCeti.diagonalTorus F 2 := fun hPD ↦
      hu_not_Hhat ⟨hP₁_le_H huP₁, hPD (Subgroup.mem_zpowers u)⟩
    have hP_cyc : IsCyclic P := inferInstance
    have hP_card : Nat.card P = 2 ^ 1 := by rw [Nat.card_zpowers, hu_ord, pow_one]
    have hdisj : Disjoint Hhat P := by
      rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_inf] at hx
      rcases hx with ⟨hxL, hxP⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxP
      have hmem : u ^ k ∈ Subgroup.zpowers u := Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      have hcard_inf : Nat.card ↥(Hhat ⊓ P) ∣ 2 := by
        simpa [hP_card] using Subgroup.card_dvd_of_le (inf_le_right : Hhat ⊓ P ≤ P)
      rcases (Nat.dvd_prime Nat.prime_two).mp hcard_inf with h1 | h2
      · have hbot : Hhat ⊓ P = ⊥ := Subgroup.card_eq_one.mp h1
        exact hbot ▸ ⟨hxL, hmem⟩
      · have heq : Hhat ⊓ P = P :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h2, hP_card]; norm_num)
        have hu_inf : u ∈ Hhat ⊓ P := heq.symm ▸ Subgroup.mem_zpowers u
        exact absurd hu_inf.1 hu_not_Hhat
    have hsup : Hhat ⊔ P = H := by
      have hle : Hhat ⊔ P ≤ H := sup_le hHhat_le_H hP_le_H
      have hlt : Hhat < Hhat ⊔ P := lt_of_le_of_ne le_sup_left fun h ↦
        hu_not_Hhat (h ▸ (le_sup_right : P ≤ Hhat ⊔ P) (Subgroup.mem_zpowers u))
      have hidx_dvd : ((Hhat ⊔ P).subgroupOf H).index ∣ 2 :=
        calc ((Hhat ⊔ P).subgroupOf H).index
            ∣ (Hhat.subgroupOf H).index :=
              Subgroup.index_dvd_of_le (Subgroup.subgroupOf_mono H le_sup_left)
          _ = 2 := hHhat_idx
      rcases (Nat.dvd_prime Nat.prime_two).mp hidx_dvd with h1 | h2
      · have htop : (Hhat ⊔ P).subgroupOf H = ⊤ := Subgroup.index_eq_one.mp h1
        rw [← Subgroup.map_subgroupOf_eq_of_le hle, htop, Subgroup.map_top, Subgroup.range_subtype]
      · exfalso
        have hcard_sup : Nat.card ↥(Hhat ⊔ P) = Nat.card Hhat := by
          have hm1 := ((Hhat ⊔ P).subgroupOf H).card_mul_index
          have hm2 := (Hhat.subgroupOf H).card_mul_index
          rw [h2] at hm1
          rw [hHhat_idx] at hm2
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at hm1
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHhat_le_H).toEquiv] at hm2
          omega
        exact hlt.ne (Subgroup.eq_of_le_of_card_ge (le_sup_left : Hhat ≤ Hhat ⊔ P)
          hcard_sup.le)
    exact ⟨Hhat, P, 1, Or.inl rfl, hHhat_le_D, hHhat_norm, hP_le_H, hP_not_D, hP_cyc,
      hP_card, hdisj, hsup⟩

end ImprimitiveStructure

/-! ### Part (c): Primitive solvable cube-free $p'$-subgroups -/

section PrimitiveStructure

/-- Any abelian irreducible $p'$-subgroup of $\mathrm{GL}(2, q)$ is cyclic and conjugate to a
subgroup of the non-split torus $S(2, q)$. -/
theorem exists_conj_le_nonSplitTorus_of_isIrreducible_of_isMulCommutative
    {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {A : Subgroup (GL (Fin 2) F)}
    (hirr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup A)
    (hcomm : IsMulCommutative A) (hcop : (ringChar F).Coprime (Nat.card A)) :
    (∃ C : GL (Fin 2) F, MulAut.conj C • A ≤ TauCeti.GL2NonSplitTorus F E) ∧ IsCyclic A := by
  have hnonscalar : ∃ a₀ ∈ A,
      (a₀.1 : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    by_contra hall
    push Not at hall
    apply hirr
    refine ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), fun g hg ↦ ?_⟩
    obtain ⟨c, hc⟩ := hall g hg
    refine ⟨c, ?_⟩
    rw [← hc]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.scalar_apply]
  obtain ⟨a₀, ha₀_mem, ha₀_ns⟩ := hnonscalar
  rcases TauCeti.exists_isConj_normalForm E a₀ with
      ⟨c, hc⟩ | ⟨a, b, hab, hconj⟩ | ⟨a, hconj⟩ | ⟨x, hx, hconj⟩
  · exfalso
    apply ha₀_ns
    refine ⟨(c : F), ?_⟩
    rw [← hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
  · exfalso
    rw [isConj_iff] at hconj
    obtain ⟨C, hC⟩ := hconj
    let A' := MulAut.conj C • A
    have hdiag_mem : TauCeti.diagGL ![a, b] ∈ A' := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv]
      have hinv : C⁻¹ * TauCeti.diagGL ![a, b] * C = a₀ := by rw [← hC]; group
      rwa [hinv]
    have hA'_comm : IsMulCommutative A' := by
      have _ : IsMulCommutative A := hcomm
      exact ((MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
        (MulAut.conj C)).subgroupMap A).surjective.isMulCommutative
    have hA'_le_cent : A' ≤ Subgroup.centralizer {TauCeti.diagGL ![a, b]} := by
      intro g hg
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
      rintro y rfl
      have hm := mul_comm' (⟨TauCeti.diagGL ![a, b], hdiag_mem⟩ : A') ⟨g, hg⟩
      exact congrArg Subtype.val hm
    have hcent_eq : Subgroup.centralizer {TauCeti.diagGL ![a, b]} = TauCeti.diagonalTorus F 2 :=
      TauCeti.centralizer_diagGL (by simpa using hab)
    have hA'_red : Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup A' :=
      isReducibleGL2Subgroup_of_le_diagonalTorus (hA'_le_cent.trans hcent_eq.le)
    exact hirr ((isReducibleGL2Subgroup_conj_smul_iff C A).mp hA'_red)
  · exact absurd hconj (not_isConj_jordanGL_one_of_coprime hcop ha₀_mem a)
  · rw [isConj_iff] at hconj
    obtain ⟨C, hC⟩ := hconj
    let A' := MulAut.conj C • A
    have hhom_mem : TauCeti.GL2NonSplitTorusHom F E x ∈ A' := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv]
      have hinv : C⁻¹ * TauCeti.GL2NonSplitTorusHom F E x * C = a₀ := by rw [← hC]; group
      rwa [hinv]
    have hA'_comm : IsMulCommutative A' := by
      have _ : IsMulCommutative A := hcomm
      exact ((MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
        (MulAut.conj C)).subgroupMap A).surjective.isMulCommutative
    have hA'_le_cent : A' ≤ Subgroup.centralizer {TauCeti.GL2NonSplitTorusHom F E x} := by
      intro g hg
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
      rintro y rfl
      have hm := mul_comm' (⟨TauCeti.GL2NonSplitTorusHom F E x, hhom_mem⟩ : A') ⟨g, hg⟩
      exact congrArg Subtype.val hm
    have hcent_eq :
        Subgroup.centralizer {TauCeti.GL2NonSplitTorusHom F E x} = TauCeti.GL2NonSplitTorus F E :=
      TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom hx
    have hA'_le_S : A' ≤ TauCeti.GL2NonSplitTorus F E := hA'_le_cent.trans hcent_eq.le
    have _ : Finite E :=
      Finite.of_equiv (Fin 2 → F) (TauCeti.nonSplitTorusBasis F E).equivFun.toEquiv.symm
    have hS_cyc : IsCyclic (TauCeti.GL2NonSplitTorus F E) :=
      (MulEquiv.isCyclic (TauCeti.GL2NonSplitTorus.unitsEquiv (F := F) (E := E)).symm).mpr
        inferInstance
    have hA'_cyc : IsCyclic A' :=
      (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hA'_le_S).symm).mpr inferInstance
    have hA_cyc : IsCyclic A :=
      (MulEquiv.isCyclic
        ((MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
          (MulAut.conj C)).subgroupMap A)).mpr hA'_cyc
    exact ⟨⟨C, hA'_le_S⟩, hA_cyc⟩

/-- A normal reducible $p'$-subgroup of a primitive subgroup $K \le \mathrm{GL}(2, q)$ must consist
entirely of scalar matrices. -/
theorem le_center_of_normal_of_isReducible_of_isPrimitive {F : Type*} [Field F] [Finite F]
    {K A : Subgroup (GL (Fin 2) F)} (hKprim : IsPrimitiveGL2Subgroup K)
    (hAK : A ≤ K) (hAnorm : (A.subgroupOf K).Normal)
    (hAred : Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup A)
    (hAcop : (ringChar F).Coprime (Nat.card A)) :
    A ≤ Subgroup.center (GL (Fin 2) F) := by
  obtain ⟨C, hAC⟩ := exists_conj_le_diagonalTorus_of_isReducible hAred hAcop
  let K' := MulAut.conj C • K
  let A' := MulAut.conj C • A
  have hK'prim : IsPrimitiveGL2Subgroup K' :=
    (isPrimitiveGL2Subgroup_conj_smul_iff C K).mpr hKprim
  have hA'K' : A' ≤ K' := Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hAK
  have hA'norm : (A'.subgroupOf K').Normal := ⟨fun ⟨a, _⟩ haA' ⟨k, hkK'⟩ ↦ by
    rw [Subgroup.mem_subgroupOf] at haA' ⊢
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv] at haA' hkK' ⊢
    have hconj : C⁻¹ * (k * a * k⁻¹) * C =
        (C⁻¹ * k * C) * (C⁻¹ * a * C) * (C⁻¹ * k * C)⁻¹ := by group
    change C⁻¹ * (k * a * k⁻¹) * C ∈ A
    rw [hconj]
    exact Subgroup.mem_subgroupOf.mp (hAnorm.conj_mem ⟨C⁻¹ * a * C, hAK haA'⟩
      (Subgroup.mem_subgroupOf.mpr haA') ⟨C⁻¹ * k * C, hkK'⟩)⟩
  by_contra hnotZ
  have hnotZ' : ¬ A' ≤ Subgroup.center (GL (Fin 2) F) := by
    intro hle
    apply hnotZ
    intro a ha
    have ha' : MulAut.conj C a ∈ Subgroup.center (GL (Fin 2) F) :=
      hle (Subgroup.smul_mem_pointwise_smul a (MulAut.conj C) A ha)
    exact Subgroup.mem_center_iff.mpr fun g ↦ by
      have hm := Subgroup.mem_center_iff.mp ha' (C * g * C⁻¹)
      have hc := congrArg (fun t ↦ C⁻¹ * t * C) hm
      simpa [MulAut.conj_apply, mul_assoc] using hc
  obtain ⟨a₀, ha₀_mem, ha₀_nc⟩ : ∃ a₀ ∈ A', a₀ ∉ Subgroup.center (GL (Fin 2) F) := by
    by_contra hall
    push Not at hall
    exact hnotZ' hall
  obtain ⟨d₁, d₂, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp (hAC ha₀_mem)
  have hd_ne : d₁ ≠ d₂ := fun heq ↦ ha₀_nc (dia_mem_center_iff.mpr heq)
  have hK'M : K' ≤ monomialSubgroup F := by
    intro k hk
    have hconj_mem : k * dia d₁ d₂ * k⁻¹ ∈ A' := by
      have h := hA'norm.conj_mem ⟨dia d₁ d₂, hA'K' ha₀_mem⟩
        (Subgroup.mem_subgroupOf.mpr ha₀_mem) ⟨k, hk⟩
      exact Subgroup.mem_subgroupOf.mp h
    obtain ⟨e₁, e₂, he⟩ := mem_diagonalTorus_iff_exists_dia.mp (hAC hconj_mem)
    have hisconj : IsConj (TauCeti.diagGL ![e₁, e₂]) (TauCeti.diagGL ![d₁, d₂]) :=
      isConj_iff.mpr ⟨k⁻¹, by rw [← dia_def, ← dia_def, ← he]; group⟩
    rcases (TauCeti.isConj_diagGL_iff e₁ e₂ d₁ d₂).mp hisconj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hk_cent : k ∈ Subgroup.centralizer {TauCeti.diagGL ![e₁, e₂]} := by
        simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
        rintro y rfl
        rw [← dia_def]
        calc dia e₁ e₂ * k = (k * dia e₁ e₂ * k⁻¹) * k := by rw [he]
          _ = k * dia e₁ e₂ := inv_mul_cancel_right _ _
      rw [TauCeti.centralizer_diagGL (by simpa using hd_ne)] at hk_cent
      exact diagonalTorus_le_monomialSubgroup F hk_cent
    · have hweyl_k : TauCeti.GL2WeylElement F * k ∈
          Subgroup.centralizer {TauCeti.diagGL ![e₂, e₁]} := by
        simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
        rintro y rfl
        rw [← dia_def]
        have h1 : TauCeti.GL2WeylElement F * k * dia e₂ e₁ *
            (TauCeti.GL2WeylElement F * k)⁻¹ = dia e₂ e₁ := by
          calc TauCeti.GL2WeylElement F * k * dia e₂ e₁ * (TauCeti.GL2WeylElement F * k)⁻¹
              = TauCeti.GL2WeylElement F * (k * dia e₂ e₁ * k⁻¹) *
                  (TauCeti.GL2WeylElement F)⁻¹ := by
                rw [_root_.mul_inv_rev]; group
            _ = TauCeti.GL2WeylElement F * dia e₁ e₂ * (TauCeti.GL2WeylElement F)⁻¹ := by
                rw [he]
            _ = dia e₂ e₁ := weyl_mul_dia_mul_weyl_inv e₁ e₂
        calc dia e₂ e₁ * (TauCeti.GL2WeylElement F * k)
            = (TauCeti.GL2WeylElement F * k * dia e₂ e₁ * (TauCeti.GL2WeylElement F * k)⁻¹) *
                (TauCeti.GL2WeylElement F * k) := by rw [h1]
          _ = (TauCeti.GL2WeylElement F * k) * dia e₂ e₁ := inv_mul_cancel_right _ _
      rw [TauCeti.centralizer_diagGL (by simpa [ne_comm] using hd_ne)] at hweyl_k
      rw [mem_monomialSubgroup_iff]
      right
      have heq : k * TauCeti.GL2WeylElement F =
          TauCeti.GL2WeylElement F * (TauCeti.GL2WeylElement F * k) *
            TauCeti.GL2WeylElement F := by
        calc k * TauCeti.GL2WeylElement F
            = (TauCeti.GL2WeylElement F * TauCeti.GL2WeylElement F) * k *
                TauCeti.GL2WeylElement F := by
              rw [TauCeti.gl2WeylElement_mul_self, one_mul]
          _ = _ := by group
      rw [heq]
      exact weyl_conj_mem_diagonalTorus hweyl_k
  exact (isPrimitiveGL2Subgroup_iff.mp hK'prim).2
    (isImprimitiveGL2Subgroup_of_le_monomialSubgroup_of_isIrreducible hK'M
      (isPrimitiveGL2Subgroup_iff.mp hK'prim).1)

/-- Every subgroup of $N(2, q)$ is solvable. -/
theorem isSolvable_of_le_nonSplitTorusNormalizer {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {H : Subgroup (GL (Fin 2) F)}
    (hHN : H ≤ nonSplitTorusNormalizer F E) :
    Group.IsSolvable H := by
  by_cases hHS : H ≤ TauCeti.GL2NonSplitTorus F E
  · have hcomm : IsMulCommutative H :=
      ⟨⟨fun a b ↦ (Subgroup.subgroupOfEquivOfLe hHS).symm.injective
        (mul_comm' ((Subgroup.subgroupOfEquivOfLe hHS).symm a)
          ((Subgroup.subgroupOfEquivOfLe hHS).symm b))⟩⟩
    let _ : CommGroup H :=
      { (inferInstance : Group H) with mul_comm := mul_comm' (M := H) }
    infer_instance
  · obtain ⟨hnorm, hidx2⟩ := index_subgroup_of_mem_coset_le_normal hHN
      (nonSplitTorus_normal_in_normalizer F E) (relIndex_nonSplitTorus_normalizer F E) hHS
    let H₀ := H ⊓ TauCeti.GL2NonSplitTorus F E
    have hH₀_le_S : H₀ ≤ TauCeti.GL2NonSplitTorus F E := inf_le_right
    have hH₀_comm : IsMulCommutative H₀ :=
      ⟨⟨fun a b ↦ (Subgroup.subgroupOfEquivOfLe hH₀_le_S).symm.injective
        (mul_comm' ((Subgroup.subgroupOfEquivOfLe hH₀_le_S).symm a)
          ((Subgroup.subgroupOfEquivOfLe hH₀_le_S).symm b))⟩⟩
    have hH₀_solv : Group.IsSolvable H₀ := by
      let _ : CommGroup H₀ :=
        { (inferInstance : Group H₀) with mul_comm := mul_comm' (M := H₀) }
      infer_instance
    have hsub_solv : Group.IsSolvable ↥(H₀.subgroupOf H) :=
      ((Subgroup.subgroupOfEquivOfLe (inf_le_left : H₀ ≤ H)).isSolvable_congr).mpr hH₀_solv
    have hcardQ : Nat.card (H ⧸ H₀.subgroupOf H) = 2 := by
      rw [← Subgroup.index_eq_card]; exact hidx2
    have hQ_cyc : IsCyclic (H ⧸ H₀.subgroupOf H) := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card hcardQ
    have hQ_solv : Group.IsSolvable (H ⧸ H₀.subgroupOf H) := by
      have _ : IsCyclic (H ⧸ H₀.subgroupOf H) := hQ_cyc
      let _ : CommGroup (H ⧸ H₀.subgroupOf H) := IsCyclic.commGroup
      infer_instance
    exact (Group.isSolvable_iff_subgroup_quotient (H₀.subgroupOf H)).mpr ⟨hsub_solv, hQ_solv⟩

/-- Every subgroup $H \le N(2, q)$ decomposes internally as $H = L \rtimes P$ where $L \le S(2, q)$
has odd order and $P$ is a Sylow $2$-subgroup of $H$ (with $P \not\le S(2, q)$ when
$H \not\le S(2, q)$). -/
theorem nonSplitNormalizer_sylow_decomp {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {H : Subgroup (GL (Fin 2) F)}
    (hHN : H ≤ nonSplitTorusNormalizer F E) :
    ∃ L P : Subgroup (GL (Fin 2) F),
      L ≤ TauCeti.GL2NonSplitTorus F E ∧ (L.subgroupOf H).Normal ∧ P ≤ H ∧ IsPGroup 2 P ∧
      Nat.card P = 2 ^ (Nat.card H).factorization 2 ∧ Odd (Nat.card L) ∧
      Disjoint L P ∧ L ⊔ P = H ∧ (¬ H ≤ TauCeti.GL2NonSplitTorus F E →
        ¬ P ≤ TauCeti.GL2NonSplitTorus F E) := by
  let H₀ : Subgroup (GL (Fin 2) F) := H ⊓ TauCeti.GL2NonSplitTorus F E
  have hH₀_le_H : H₀ ≤ H := inf_le_left
  have hH₀_le_S : H₀ ≤ TauCeti.GL2NonSplitTorus F E := inf_le_right
  have hH₀_norm : (H₀.subgroupOf H).Normal := by
    by_cases hHS : H ≤ TauCeti.GL2NonSplitTorus F E
    · have heq : H₀ = H := inf_eq_left.mpr hHS
      have htop : H₀.subgroupOf H = ⊤ := Subgroup.subgroupOf_eq_top.mpr (heq ▸ le_rfl)
      rw [htop]
      exact Subgroup.normal_top
    · exact (index_subgroup_of_mem_coset_le_normal hHN
        (nonSplitTorus_normal_in_normalizer F E) (relIndex_nonSplitTorus_normalizer F E) hHS).1
  let L : Subgroup (GL (Fin 2) F) := (Subgroup.piCore ({2}ᶜ : Set ℕ) H₀).map H₀.subtype
  have hL_le_H₀ : L ≤ H₀ := Subgroup.map_subtype_le _
  have hL_le_H : L ≤ H := hL_le_H₀.trans hH₀_le_H
  have hL_le_S : L ≤ TauCeti.GL2NonSplitTorus F E := hL_le_H₀.trans hH₀_le_S
  have hL_pi : IsPiGroup ({2}ᶜ : Set ℕ) L :=
    (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) H₀).map H₀.subtype
  have hL_norm : (L.subgroupOf H).Normal :=
    normal_map_piCore_compl_of_normal hH₀_le_H hH₀_norm ({2}ᶜ : Set ℕ)
  obtain ⟨P₀⟩ : Nonempty (Sylow 2 H) := inferInstance
  let P : Subgroup (GL (Fin 2) F) := (P₀ : Subgroup H).map H.subtype
  have hP_le_H : P ≤ H := Subgroup.map_subtype_le _
  have hP_pgroup : IsPGroup 2 P := P₀.isPGroup.map H.subtype
  have hcardP : Nat.card P = 2 ^ (Nat.card H).factorization 2 := by
    rw [← Nat.card_congr ((P₀ : Subgroup H).equivMapOfInjective
      H.subtype H.subtype_injective).toEquiv]
    exact P₀.card_eq_multiplicity
  have hdisj : Disjoint L P :=
    IsPiGroup.disjoint_of_disjoint disjoint_compl_left hL_pi
      (isPiGroup_singleton_iff_isPGroup.mpr hP_pgroup)
  have hH₀_comm : IsMulCommutative H₀ :=
    ⟨⟨fun a b ↦ (Subgroup.subgroupOfEquivOfLe hH₀_le_S).symm.injective
      (mul_comm' ((Subgroup.subgroupOfEquivOfLe hH₀_le_S).symm a)
        ((Subgroup.subgroupOfEquivOfLe hH₀_le_S).symm b))⟩⟩
  have hH₀_nil : Group.IsNilpotent H₀ := by
    let _ : CommGroup H₀ :=
      { (inferInstance : Group H₀) with mul_comm := mul_comm' (M := H₀) }
    infer_instance
  have hL_hall : (Subgroup.piCore ({2}ᶜ : Set ℕ) H₀).IsHallPiSubgroup ({2}ᶜ : Set ℕ) :=
    Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({2}ᶜ : Set ℕ) H₀
  have hP₀_hall : (Subgroup.piCore ({2} : Set ℕ) H₀).IsHallPiSubgroup ({2} : Set ℕ) :=
    Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({2} : Set ℕ) H₀
  have hcardL_eq : Nat.card L = Nat.card (Subgroup.piCore ({2}ᶜ : Set ℕ) H₀) :=
    (Nat.card_congr ((Subgroup.piCore ({2}ᶜ : Set ℕ) H₀).equivMapOfInjective
      H₀.subtype H₀.subtype_injective).toEquiv).symm
  have hcard_H₀_prod :
      Nat.card (Subgroup.piCore ({2} : Set ℕ) H₀) * Nat.card L = Nat.card H₀ := by
    have h := Nat.card_congr (Subgroup.piCoreProdComplMulEquiv ({2} : Set ℕ) H₀).toEquiv
    simpa [Nat.card_prod, hcardL_eq, compl_compl] using h
  have hL_idx : Nat.card L = (Subgroup.piCore ({2} : Set ℕ) H₀).index :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (hcard_H₀_prod.trans (Subgroup.piCore ({2} : Set ℕ) H₀).card_mul_index.symm)
  have h2_not_L : ¬ 2 ∣ Nat.card L :=
    hL_idx ▸ hP₀_hall.not_dvd_index Nat.prime_two (by simp)
  have hL_odd : Odd (Nat.card L) := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2_not_L)
  have hP₀_pgroup : IsPGroup 2 (Subgroup.piCore ({2} : Set ℕ) H₀) :=
    isPiGroup_singleton_iff_isPGroup.mp hP₀_hall.1
  obtain ⟨k, hk⟩ := hP₀_pgroup.exists_card_eq
  have hcard_LP : Nat.card L * Nat.card P = Nat.card H := by
    by_cases hHS : H ≤ TauCeti.GL2NonSplitTorus F E
    · have heq : H₀ = H := inf_eq_left.mpr hHS
      have hcardH : Nat.card H = 2 ^ k * Nat.card L := by rw [← heq, ← hcard_H₀_prod, hk]
      have hfact_H : (Nat.card H).factorization 2 = k := by
        have hl := Nat.factorization_mul
          (pow_pos (by decide : 0 < 2) k).ne' (Nat.card_pos (α := L)).ne'
        rw [← hcardH] at hl
        have hf0 : (Nat.card L).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_not_L
        have hl2 := DFunLike.congr_fun hl 2
        simpa [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, hf0] using hl2
      rw [hcardP, hfact_H, hcardH, mul_comm]
    · have hidx2 := (index_subgroup_of_mem_coset_le_normal hHN
        (nonSplitTorus_normal_in_normalizer F E) (relIndex_nonSplitTorus_normalizer F E) hHS).2
      have hcardH_eq : Nat.card H = 2 * Nat.card H₀ := by
        have hmul := (H₀.subgroupOf H).card_mul_index
        rw [hidx2, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH₀_le_H).toEquiv,
          mul_comm] at hmul
        exact hmul.symm
      have hcardH : Nat.card H = 2 ^ (k + 1) * Nat.card L := by
        rw [hcardH_eq, ← hcard_H₀_prod, hk, pow_succ', mul_assoc]
      have hfact_H : (Nat.card H).factorization 2 = k + 1 := by
        have hl := Nat.factorization_mul
          (pow_pos (by decide : 0 < 2) (k + 1)).ne' (Nat.card_pos (α := L)).ne'
        rw [← hcardH] at hl
        have hf0 : (Nat.card L).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_not_L
        have hl2 := DFunLike.congr_fun hl 2
        simpa [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, hf0] using hl2
      rw [hcardP, hfact_H, hcardH, mul_comm]
  have hsup_eq : L ⊔ P = H :=
    sup_eq_of_normal_disjoint_card_mul hL_le_H hP_le_H hL_norm hdisj hcard_LP
  refine ⟨L, P, hL_le_S, hL_norm, hP_le_H, hP_pgroup, hcardP, hL_odd, hdisj, hsup_eq, ?_⟩
  intro hnot hPS
  exact hnot (hsup_eq ▸ sup_le hL_le_S hPS)

/-- Every primitive solvable cube-free $p'$-subgroup $K \le \mathrm{GL}(2, q)$ conjugates into
$N(2, q)$ and is either cyclic or splits internally as $L \rtimes P$ with $L \le S(2, q)$ and
$P$ a Sylow $2$-subgroup of the conjugate. -/
theorem exists_conj_le_nonSplitTorusNormalizer_of_isPrimitive {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {K : Subgroup (GL (Fin 2) F)}
    (hprim : IsPrimitiveGL2Subgroup K) (hsolv : Group.IsSolvable K)
    (hcube : Nat.Cubefree (Nat.card K)) (hcop : (ringChar F).Coprime (Nat.card K)) :
    ∃ C : GL (Fin 2) F,
      MulAut.conj C • K ≤ nonSplitTorusNormalizer F E ∧
        (IsCyclic K ∨ ∃ L P : Subgroup (GL (Fin 2) F),
          L ≤ TauCeti.GL2NonSplitTorus F E ∧ (L.subgroupOf (MulAut.conj C • K)).Normal ∧
          P ≤ MulAut.conj C • K ∧ IsPGroup 2 P ∧ Odd (Nat.card L) ∧
          Disjoint L P ∧ L ⊔ P = MulAut.conj C • K) := by
  by_cases hcomm : IsMulCommutative K
  · obtain ⟨⟨C, hCS⟩, hcyc⟩ :=
      exists_conj_le_nonSplitTorus_of_isIrreducible_of_isMulCommutative (E := E)
        (isPrimitiveGL2Subgroup_iff.mp hprim).1 hcomm hcop
    exact ⟨C, hCS.trans (nonSplitTorus_le_normalizer F E), Or.inl hcyc⟩
  · let FK := Subgroup.fittingSubgroup K
    let A : Subgroup (GL (Fin 2) F) := FK.map K.subtype
    have hAK : A ≤ K := Subgroup.map_subtype_le FK
    have hAnorm : (A.subgroupOf K).Normal := by
      have hFK_norm : FK.Normal := Subgroup.instNormalFittingSubgroup
      have heq : A.subgroupOf K = FK := by
        ext x
        rw [Subgroup.mem_subgroupOf]
        exact ⟨fun hx ↦ by
          obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
          have : y = x := Subtype.ext hyx
          exact this ▸ hy, fun hx ↦ Subgroup.mem_map.mpr ⟨x, hx, rfl⟩⟩
      rw [heq]
      exact hFK_norm
    have hFK_cf : Nat.Cubefree (Nat.card FK) := by
      rw [Nat.cubefree_iff]
      intro q hq hq3
      exact Nat.cubefree_iff.mp hcube q hq
        (hq3.trans (Subgroup.card_subgroup_dvd_card FK))
    have hFK_comm : IsMulCommutative FK := isMulCommutative_of_isNilpotent_of_cubefree hFK_cf
    have hA_equiv : FK ≃* A := FK.equivMapOfInjective K.subtype K.subtype_injective
    have hA_comm : IsMulCommutative A := hA_equiv.surjective.isMulCommutative
    have hA_card : Nat.card A = Nat.card FK := (Nat.card_congr hA_equiv.toEquiv).symm
    have hAcop : (ringChar F).Coprime (Nat.card A) :=
      hcop.coprime_dvd_right (hA_card ▸ Subgroup.card_subgroup_dvd_card FK)
    have hAirr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup A := by
      intro hAred
      have hAZ := le_center_of_normal_of_isReducible_of_isPrimitive hprim hAK hAnorm hAred hAcop
      have hK_le_cent : (⊤ : Subgroup K) ≤ Subgroup.centralizer (FK : Set K) := by
        intro k _ f hf
        have hfA : (f : GL (Fin 2) F) ∈ A := Subgroup.mem_map_of_mem K.subtype hf
        have hcomm_gl := Subgroup.mem_center_iff.mp (hAZ hfA) (k : GL (Fin 2) F)
        exact Subtype.ext hcomm_gl.symm
      have hFK_top : FK = ⊤ :=
        top_le_iff.mp (hK_le_cent.trans Subgroup.centralizer_fittingSubgroup_le_of_isSolvable)
      have hK_nil : Group.IsNilpotent K := by
        have : Group.IsNilpotent (⊤ : Subgroup K) :=
          hFK_top ▸ Subgroup.instIsNilpotentFittingSubgroup
        exact (Group.isNilpotent_congr Subgroup.topEquiv).mp this
      exact hcomm (isMulCommutative_of_isNilpotent_of_cubefree hcube)
    obtain ⟨⟨C, hAS⟩, _⟩ :=
      exists_conj_le_nonSplitTorus_of_isIrreducible_of_isMulCommutative (E := E)
        hAirr hA_comm hAcop
    let H := MulAut.conj C • K
    let A' := MulAut.conj C • A
    have hA'irr : Matrix.GeneralLinearGroup.IsIrreducibleGL2Subgroup A' :=
      (isIrreducibleGL2Subgroup_conj_smul_iff C A).mpr hAirr
    have hA'H : A' ≤ H := Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hAK
    have hA'norm : (A'.subgroupOf H).Normal := ⟨fun ⟨a, _⟩ haA' ⟨k, hkH⟩ ↦ by
      rw [Subgroup.mem_subgroupOf] at haA' ⊢
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv] at haA' hkH ⊢
      have hconj : C⁻¹ * (k * a * k⁻¹) * C =
          (C⁻¹ * k * C) * (C⁻¹ * a * C) * (C⁻¹ * k * C)⁻¹ := by group
      change C⁻¹ * (k * a * k⁻¹) * C ∈ A
      rw [hconj]
      exact Subgroup.mem_subgroupOf.mp (hAnorm.conj_mem ⟨C⁻¹ * a * C, hAK haA'⟩
        (Subgroup.mem_subgroupOf.mpr haA') ⟨C⁻¹ * k * C, hkH⟩)⟩
    have hnonscalar : ∃ s ∈ A',
        (s.1 : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
      by_contra hall
      push Not at hall
      apply hA'irr
      refine ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), fun g hg ↦ ?_⟩
      obtain ⟨c, hc⟩ := hall g hg
      refine ⟨c, ?_⟩
      rw [← hc]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.scalar_apply]
    obtain ⟨s, hsA', hs_ns⟩ := hnonscalar
    obtain ⟨x, rfl⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp (hAS hsA')
    have hx_nf : (x : E) ∉ Set.range (algebraMap F E) := by
      rintro ⟨c, hc⟩
      apply hs_ns
      by_cases hc0 : c = 0
      · exfalso; apply x.ne_zero; rw [← hc, hc0, map_zero]
      · refine ⟨c, ?_⟩
        let cu := Units.mk0 c hc0
        have hxu : x = Units.map (algebraMap F E : F →* E) cu := Units.ext hc.symm
        rw [hxu, TauCeti.GL2NonSplitTorus.gl2NonSplitTorusHom_map_algebraMap]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [cu, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    have hHN : H ≤ nonSplitTorusNormalizer F E := by
      intro k hk
      have hconj_mem : k * TauCeti.GL2NonSplitTorusHom F E x * k⁻¹ ∈ A' := by
        have h := hA'norm.conj_mem ⟨TauCeti.GL2NonSplitTorusHom F E x, hA'H hsA'⟩
          (Subgroup.mem_subgroupOf.mpr hsA') ⟨k, hk⟩
        exact Subgroup.mem_subgroupOf.mp h
      obtain ⟨y, hy⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp (hAS hconj_mem)
      have hisconj : IsConj (TauCeti.GL2NonSplitTorusHom F E x)
          (TauCeti.GL2NonSplitTorusHom F E y) :=
        isConj_iff.mpr ⟨k, hy.symm⟩
      rw [mem_nonSplitTorusNormalizer_iff]
      rcases (TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff hx_nf).mp hisconj with
          hy_eq | hy_eq
      · left
        rw [hy_eq] at hy
        have hcent : k ∈ Subgroup.centralizer {TauCeti.GL2NonSplitTorusHom F E x} := by
          simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
          rintro z rfl
          calc TauCeti.GL2NonSplitTorusHom F E x * k
              = (k * TauCeti.GL2NonSplitTorusHom F E x * k⁻¹) * k := by rw [← hy]
            _ = k * TauCeti.GL2NonSplitTorusHom F E x := inv_mul_cancel_right _ _
        rwa [TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom hx_nf] at hcent
      · right
        rw [hy_eq] at hy
        have hbk_cent : nonSplitTorusFrob F E * k ∈
            Subgroup.centralizer {TauCeti.GL2NonSplitTorusHom F E x} := by
          simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
          rintro z rfl
          have hconj_bk : (nonSplitTorusFrob F E * k) * TauCeti.GL2NonSplitTorusHom F E x *
              (nonSplitTorusFrob F E * k)⁻¹ = TauCeti.GL2NonSplitTorusHom F E x := by
            calc (nonSplitTorusFrob F E * k) * TauCeti.GL2NonSplitTorusHom F E x *
                  (nonSplitTorusFrob F E * k)⁻¹
                = nonSplitTorusFrob F E * (k * TauCeti.GL2NonSplitTorusHom F E x * k⁻¹) *
                    (nonSplitTorusFrob F E)⁻¹ := by
                  rw [_root_.mul_inv_rev]; group
              _ = nonSplitTorusFrob F E * TauCeti.GL2NonSplitTorusHom F E (x ^ Nat.card F) *
                    (nonSplitTorusFrob F E)⁻¹ := by rw [← hy]
              _ = TauCeti.GL2NonSplitTorusHom F E ((x ^ Nat.card F) ^ Nat.card F) :=
                    nonSplitTorusFrob_conj_hom_inv (x ^ Nat.card F)
              _ = TauCeti.GL2NonSplitTorusHom F E x := by
                    rw [TauCeti.FiniteField.units_pow_natCard_pow_natCard]
          calc TauCeti.GL2NonSplitTorusHom F E x * (nonSplitTorusFrob F E * k)
              = ((nonSplitTorusFrob F E * k) * TauCeti.GL2NonSplitTorusHom F E x *
                  (nonSplitTorusFrob F E * k)⁻¹) * (nonSplitTorusFrob F E * k) := by rw [hconj_bk]
            _ = (nonSplitTorusFrob F E * k) * TauCeti.GL2NonSplitTorusHom F E x :=
                  inv_mul_cancel_right _ _
        rw [TauCeti.GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom hx_nf] at hbk_cent
        have hkb : k * nonSplitTorusFrob F E =
            nonSplitTorusFrob F E * (nonSplitTorusFrob F E * k) * nonSplitTorusFrob F E := by
          calc k * nonSplitTorusFrob F E
              = (nonSplitTorusFrob F E * nonSplitTorusFrob F E) * k * nonSplitTorusFrob F E := by
                rw [nonSplitTorusFrob_mul_self, one_mul]
            _ = _ := by group
        rw [hkb]
        obtain ⟨z, hz⟩ := TauCeti.GL2NonSplitTorus.mem_iff.mp hbk_cent
        rw [← hz, nonSplitTorusFrob_conj_hom]
        exact TauCeti.GL2NonSplitTorus.mem_iff.mpr ⟨z ^ Nat.card F, rfl⟩
    obtain ⟨L, P, hLS, hLnorm, hPH, hP2, _, hLodd, hdisj, hsup, _⟩ :=
      nonSplitNormalizer_sylow_decomp hHN
    exact ⟨C, hHN, Or.inr ⟨L, P, hLS, hLnorm, hPH, hP2, hLodd, hdisj, hsup⟩⟩

end PrimitiveStructure

/-! ### Combined Lemma 1 (`strctre_of_cbe_fre_sbgrps_of_GL`) -/

/-- **Lemma 1 (`strctre_of_cbe_fre_sbgrps_of_GL`)**: Classification of solvable cube-free
$p'$-subgroups $K \le \mathrm{GL}(2, q)$ according to reducibility, imprimitivity, or
primitivity. -/
theorem strctre_of_cbe_fre_sbgrps_of_GL {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {K : Subgroup (GL (Fin 2) F)}
    (hsolv : Group.IsSolvable K) (hcube : Nat.Cubefree (Nat.card K))
    (hcop : (ringChar F).Coprime (Nat.card K)) :
    (Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K →
      (∃ C : GL (Fin 2) F, MulAut.conj C • K ≤ TauCeti.diagonalTorus F 2) ∧
        ∃ l s : ℕ, 1 ≤ l ∧ 1 ≤ s ∧ l ∣ Nat.card F - 1 ∧ s ∣ Nat.card F - 1 ∧
          Nonempty (K ≃* Multiplicative (ZMod l) × Multiplicative (ZMod s))) ∧
    (IsImprimitiveGL2Subgroup K →
      ∃ (C : GL (Fin 2) F) (L P : Subgroup (GL (Fin 2) F)) (β : ℕ),
        MulAut.conj C • K ≤ monomialSubgroup F ∧ (β = 1 ∨ β = 2) ∧
        L ≤ TauCeti.diagonalTorus F 2 ∧ (L.subgroupOf (MulAut.conj C • K)).Normal ∧
        P ≤ MulAut.conj C • K ∧ ¬ P ≤ TauCeti.diagonalTorus F 2 ∧ IsCyclic P ∧
        Nat.card P = 2 ^ β ∧ Disjoint L P ∧ L ⊔ P = MulAut.conj C • K) ∧
    (IsPrimitiveGL2Subgroup K →
      ∃ C : GL (Fin 2) F,
        MulAut.conj C • K ≤ nonSplitTorusNormalizer F E ∧
          (IsCyclic K ∨ ∃ L P : Subgroup (GL (Fin 2) F),
            L ≤ TauCeti.GL2NonSplitTorus F E ∧ (L.subgroupOf (MulAut.conj C • K)).Normal ∧
            P ≤ MulAut.conj C • K ∧ IsPGroup 2 P ∧ Odd (Nat.card L) ∧
            Disjoint L P ∧ L ⊔ P = MulAut.conj C • K)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hred
    obtain ⟨C, hCD⟩ := exists_conj_le_diagonalTorus_of_isReducible hred hcop
    let φ := (MulDistribMulAction.toMulEquiv (GL (Fin 2) F) (MulAut.conj C)).subgroupMap K
    have hcard_eq : Nat.card ↥(MulAut.conj C • K) = Nat.card K :=
      (Nat.card_congr φ.toEquiv).symm
    obtain ⟨l, s, hl1, hs1, hl, hs, ⟨e⟩⟩ :=
      exists_mulEquiv_zmod_prod_of_le_diagonalTorus hCD (hcard_eq ▸ hcube)
    exact ⟨⟨C, hCD⟩, l, s, hl1, hs1, hl, hs, ⟨φ.trans e⟩⟩
  · intro himp
    obtain ⟨C, hCM⟩ := exists_conj_le_monomialSubgroup_of_isImprimitive himp
    let H := MulAut.conj C • K
    have himpH : IsImprimitiveGL2Subgroup H := (isImprimitiveGL2Subgroup_conj_smul_iff C K).mpr himp
    let φ := (MulDistribMulAction.toMulEquiv (GL (Fin 2) F) (MulAut.conj C)).subgroupMap K
    have hcard_eq : Nat.card H = Nat.card K := (Nat.card_congr φ.toEquiv).symm
    obtain ⟨L, P, β, hβ, hLD, hLnorm, hPH, hPnotD, hPcyc, hPcard, hdisj, hsup⟩ :=
      imprimitive_decomp_of_le_monomialSubgroup hCM himpH (hcard_eq ▸ hcube)
    exact ⟨C, L, P, β, hCM, hβ, hLD, hLnorm, hPH, hPnotD, hPcyc, hPcard, hdisj, hsup⟩
  · intro hprim
    exact exists_conj_le_nonSplitTorusNormalizer_of_isPrimitive hprim hsolv hcube hcop

end Papers.arxiv_2409_08571
