module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Papers.arxiv_2411_11663.SpinComponents
public import Papers.arxiv_2411_11663.SpinHighestWeight
public import Papers.arxiv_2411_11663.SpinModule
public import TauCeti.Algebra.Lie.Submodule.DirectSum
public import TauCeti.Combinatorics.Young.Kostka

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Lie.Schur
import TauCeti.Combinatorics.Young.Interlacing
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.VerticalStrip
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Multiplicity-Free Decomposition of the Spin Module under `𝔨`

This module combines the irreducibility, distinctness, and Weyl dimension of `spinComponent hk lam`
(from `SpinComponents`) with the dual Cauchy identity to prove the internal direct sums
`S = ⨁_λ E_λ` and `⋀^d 𝔭⁺ = ⨁_{|λ|=d} E_λ`, and constructs the canonical idempotents
`spinProj hk lam` and algebra isomorphisms `End_𝔨(S) ≃ₐ[ℂ] (BoxDiagram k (n - k) → ℂ)` and
`Cl(𝔭)^𝔨 ≃ₐ[ℂ] (BoxDiagram k (n - k) → ℂ)`.

## Main declarations

- `Papers.arxiv_2411_11663.sum_card_boundedSSYT_mul_transpose_eq_two_pow`,
  `Papers.arxiv_2411_11663.isInternal_spinComponent`,
  `Papers.arxiv_2411_11663.isInternal_spinComponent_exteriorPower`.
- `Papers.arxiv_2411_11663.spinProj`,
  `Papers.arxiv_2411_11663.endSpinEquivPi`,
  `Papers.arxiv_2411_11663.cliffordInvariantsEquivPi`,
  `Papers.arxiv_2411_11663.finrank_cliffordInvariants`.

## Source correspondence

- `arXiv:2411.11663v1`, Section 2 (`\label{s:prelims}`, lines 677–695: multiplicity-free spin
  decomposition `S = ⨁ E_{σρ - ρ_k}` and `Cl(𝔭)^𝔨 = Pr(S)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11663

open Matrix Module CliffordAlgebra
open scoped DirectSum

private theorem schurPoly_eval_one_eq_card_ssyt (k : ℕ) (nu : YoungDiagram) :
    MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℕ)) (TauCeti.diagramSchurPoly k ℕ nu) =
      Nat.card (TauCeti.BoundedSSYT k nu) :=
  TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT k nu

private theorem sum_schurPoly_mul_card_transpose (k : ℕ) :
    ∀ m : ℕ,
      (∑ lam : YoungDiagram.BoxDiagram k m,
        (Nat.card (TauCeti.BoundedSSYT m lam.1.transpose) : MvPolynomial (Fin k) ℕ) *
          TauCeti.diagramSchurPoly k ℕ lam.1) =
      (∑ d ∈ Finset.range (k + 1), MvPolynomial.esymm (Fin k) ℕ d) ^ m
  | 0 => by
    rw [pow_zero]
    have huniq : ∀ lam : YoungDiagram.BoxDiagram k 0,
        lam = ⟨⊥, YoungDiagram.fitsInBox_bot k 0⟩ := by
      intro lam; apply Subtype.ext; apply YoungDiagram.rowLen_injective; funext i
      have hle : lam.1.rowLen i ≤ 0 := lam.rowLen_le i
      simpa using Nat.eq_zero_of_le_zero hle
    let b0 : YoungDiagram.BoxDiagram k 0 := ⟨⊥, YoungDiagram.fitsInBox_bot k 0⟩
    rw [Finset.sum_eq_single b0 (fun b _ hb ↦ absurd (huniq b) hb)
      (fun h ↦ absurd (Finset.mem_univ b0) h)]
    have hcard : Nat.card (TauCeti.BoundedSSYT 0 (⊥ : YoungDiagram).transpose) = 1 := by
      have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by
        apply YoungDiagram.rowLen_injective; funext i; simp
      rw [hbot]; exact Nat.card_unique
    rw [hcard, Nat.cast_one, one_mul, TauCeti.diagramSchurPoly_bot]
  | m + 1 => by
    classical
    rw [pow_succ, ← sum_schurPoly_mul_card_transpose k m, Finset.sum_mul]
    have hcard (lam : YoungDiagram.BoxDiagram k (m + 1)) :
        Nat.card (TauCeti.BoundedSSYT (m + 1) lam.1.transpose) =
          ∑ mu : YoungDiagram.BoxDiagram k m,
            if lam.1.transpose.InterlacedBy mu.1.transpose then
              Nat.card (TauCeti.BoundedSSYT m mu.1.transpose) else 0 := by
      rw [Nat.card_eq_fintype_card,
        TauCeti.BoundedSSYT.card_eq_sum_interlacingShapes m lam.1.transpose]
      simp_rw [Nat.card_eq_fintype_card]
      symm
      refine Finset.sum_bij_ne_zero (fun mu _ _ ↦ mu.1.transpose) ?_
        (fun a _ _ b _ _ h ↦ Subtype.ext (YoungDiagram.transpose_eq_iff.mp h)) ?_
        (fun mu _ hne ↦ ?_)
      · intro mu _ hne
        have hstrip : lam.1.transpose.InterlacedBy mu.1.transpose := by
          by_contra hs; exact hne (ite_eq_right hs)
        exact (YoungDiagram.mem_interlacingShapes).mpr
          ⟨hstrip, by rw [YoungDiagram.colLen_transpose]; exact mu.rowLen_le 0⟩
      · intro nu hnu hne
        obtain ⟨hstrip, hcol⟩ := (YoungDiagram.mem_interlacingShapes).mp hnu
        let mu : YoungDiagram.BoxDiagram k m :=
          ⟨nu.transpose, YoungDiagram.fitsInBox_iff.mpr
            ⟨by rw [YoungDiagram.colLen_transpose]
                have hle := YoungDiagram.rowLen_le_of_le hstrip.le 0
                rw [YoungDiagram.rowLen_transpose] at hle
                exact hle.trans lam.colLen_zero_le,
             by rwa [YoungDiagram.rowLen_transpose]⟩⟩
        have htr : mu.1.transpose = nu := YoungDiagram.transpose_transpose nu
        refine ⟨mu, Finset.mem_univ _, ?_, htr⟩
        rw [htr, ite_eq_left hstrip]; exact hne
      · have hstrip : lam.1.transpose.InterlacedBy mu.1.transpose := by
          by_contra hs; exact hne (ite_eq_right hs)
        exact ite_eq_left hstrip
    simp_rw [hcard, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (mu : YoungDiagram.BoxDiagram k m) (x : YoungDiagram.BoxDiagram k (m + 1)) :
        (↑(if x.1.transpose.InterlacedBy mu.1.transpose then
            Nat.card (TauCeti.BoundedSSYT m mu.1.transpose) else 0) :
          MvPolynomial (Fin k) ℕ) * TauCeti.diagramSchurPoly k ℕ x.1 =
          (Nat.card (TauCeti.BoundedSSYT m mu.1.transpose) : MvPolynomial (Fin k) ℕ) *
            if x.1.transpose.InterlacedBy mu.1.transpose then
              TauCeti.diagramSchurPoly k ℕ x.1 else 0 := by
      split_ifs <;> simp
    have hmul (mu : YoungDiagram.BoxDiagram k m) :
        ∑ d ∈ Finset.range (k + 1),
            TauCeti.diagramSchurPoly k ℕ mu.1 * MvPolynomial.esymm (Fin k) ℕ d =
          ∑ lam : YoungDiagram.BoxDiagram k (m + 1),
            if lam.1.transpose.InterlacedBy mu.1.transpose then
              TauCeti.diagramSchurPoly k ℕ lam.1 else 0 := by
      have hpieri (d : ℕ) (_hd : d ∈ Finset.range (k + 1)) :
          TauCeti.diagramSchurPoly k ℕ mu.1 * MvPolynomial.esymm (Fin k) ℕ d =
            ∑ lam : YoungDiagram.BoxDiagram k (m + 1),
              if lam.1.transpose.InterlacedBy mu.1.transpose ∧
                  lam.1.card = mu.1.card + d then
                TauCeti.diagramSchurPoly k ℕ lam.1 else 0 := by
        rw [mul_comm, TauCeti.esymm_mul_diagramSchurPoly]
        symm
        refine Finset.sum_bij_ne_zero
          (fun lam _ hne ↦
            lam.1.toPartition (by by_contra hc; exact hne (ite_eq_right fun h ↦ hc h.2))) ?_
          (fun a _ ha b _ hb h ↦ ?_) ?_ (fun lam _ hne ↦ ?_)
        · intro lam _ hne
          have hcond : lam.1.transpose.InterlacedBy mu.1.transpose ∧
              lam.1.card = mu.1.card + d := by
            by_contra hc; exact hne (ite_eq_right hc)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [YoungDiagram.ofPartition_toPartition,
            YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose]
          exact hcond.1
        · have h' := congrArg YoungDiagram.ofPartition h
          rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at h'
          exact Subtype.ext h'
        · intro p hp hne
          rw [Finset.mem_filter] at hp
          have hcol_nu : (YoungDiagram.ofPartition p).colLen 0 ≤ k := by
            by_contra hlt
            exact hne (TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hlt))
          have hstrip := (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose).mp hp.2
          have hrow_nu : (YoungDiagram.ofPartition p).rowLen 0 ≤ m + 1 := by
            have h := hp.2.rowLen_le_succ 0
            have hm0 := mu.rowLen_le 0
            omega
          let lam : YoungDiagram.BoxDiagram k (m + 1) :=
            ⟨YoungDiagram.ofPartition p, YoungDiagram.fitsInBox_iff.mpr ⟨hcol_nu, hrow_nu⟩⟩
          have hcard_lam : lam.1.card = mu.1.card + d := YoungDiagram.card_ofPartition p
          refine ⟨lam, Finset.mem_univ _, ?_, ?_⟩
          · rw [ite_eq_left ⟨hstrip, hcard_lam⟩]; exact hne
          · dsimp only [lam]; exact YoungDiagram.toPartition_ofPartition
        · have hcond : lam.1.transpose.InterlacedBy mu.1.transpose ∧
              lam.1.card = mu.1.card + d := by
            by_contra hc; exact hne (ite_eq_right hc)
          rw [ite_eq_left hcond, YoungDiagram.ofPartition_toPartition]
      rw [Finset.sum_congr rfl fun d hd ↦ hpieri d hd, Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      split_ifs with hstrip
      · have hle : mu.1 ≤ lam.1 := YoungDiagram.transpose_le_iff.mp hstrip.le
        have hcard_le : mu.1.card ≤ lam.1.card := Finset.card_le_card hle
        have hdiff_le : lam.1.card - mu.1.card ≤ k := by
          have hsub : (lam.1.cells \ mu.1.cells).card ≤ (Finset.range k).card := by
            refine Finset.card_le_card_of_injOn Prod.fst (fun c hc ↦ ?_)
              (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
            · rw [Finset.mem_coe, Finset.mem_sdiff, YoungDiagram.mem_cells] at hc
              have hc1 : c ∈ lam.1 := hc.1
              have hlt : c.1 < lam.1.colLen c.2 := lam.1.mem_iff_lt_colLen.mp hc1
              exact Finset.mem_range.mpr
                (hlt.trans_le ((lam.1.colLen_anti 0 c.2 c.2.zero_le).trans lam.colLen_zero_le))
            · rw [Finset.mem_coe, Finset.mem_sdiff, YoungDiagram.mem_cells,
                YoungDiagram.mem_cells] at hc₁ hc₂
              have hvert : lam.1.IsVerticalStrip mu.1 :=
                (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose).mpr hstrip
              have hrow := hvert.rowLen_le_succ c₁.1
              have h11 := lam.1.mem_iff_lt_rowLen.mp hc₁.1
              have h12' : ¬ c₁.2 < mu.1.rowLen c₁.1 :=
                fun h ↦ hc₁.2 (mu.1.mem_iff_lt_rowLen.mpr h)
              have h21 := lam.1.mem_iff_lt_rowLen.mp hc₂.1
              have h22' : ¬ c₂.2 < mu.1.rowLen c₂.1 :=
                fun h ↦ hc₂.2 (mu.1.mem_iff_lt_rowLen.mpr h)
              rw [heq] at hrow h11 h12'
              exact Prod.ext heq (by omega)
          rw [Finset.card_sdiff_of_subset hle, Finset.card_range] at hsub
          exact hsub
        rw [Finset.sum_eq_single (lam.1.card - mu.1.card)]
        · rw [ite_eq_left ⟨hstrip, (Nat.add_sub_of_le hcard_le).symm⟩]
        · intro d _ hd
          rw [ite_eq_right]
          rintro ⟨_, hcd⟩; exact hd (by omega)
        · intro hmem
          exact absurd (Finset.mem_range_succ_iff.mpr hdiff_le) hmem
      · refine Finset.sum_eq_zero fun d _ ↦ ?_
        exact ite_eq_right fun h ↦ hstrip h.1
    have houter (mu : YoungDiagram.BoxDiagram k m) :
        (∑ lam : YoungDiagram.BoxDiagram k (m + 1),
          (↑(if lam.1.transpose.InterlacedBy mu.1.transpose then
              Nat.card (TauCeti.BoundedSSYT m mu.1.transpose) else 0) :
            MvPolynomial (Fin k) ℕ) * TauCeti.diagramSchurPoly k ℕ lam.1) =
          (Nat.card (TauCeti.BoundedSSYT m mu.1.transpose) : MvPolynomial (Fin k) ℕ) *
            TauCeti.diagramSchurPoly k ℕ mu.1 *
              ∑ d ∈ Finset.range (k + 1), MvPolynomial.esymm (Fin k) ℕ d := by
      rw [Finset.sum_congr rfl fun x _ ↦ hterm mu x, ← Finset.mul_sum, ← hmul mu,
        ← Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun mu _ ↦ houter mu

/-- Specialization of the dual Cauchy identity at `(1, …, 1)`:
`∑_{λ ⊆ k × m} |SSYT_k(λ)| · |SSYT_m(λᵀ)| = 2 ^ (k m)`. -/
theorem sum_card_boundedSSYT_mul_transpose_eq_two_pow (k m : ℕ) :
    (∑ lam : YoungDiagram.BoxDiagram k m,
      Nat.card (TauCeti.BoundedSSYT k lam.1) *
        Nat.card (TauCeti.BoundedSSYT m lam.1.transpose)) =
      2 ^ (k * m) := by
  have heval := congrArg (MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℕ)))
    (sum_schurPoly_mul_card_transpose k m)
  rw [map_sum, map_pow, map_sum] at heval
  have heval1 : (∑ lam : YoungDiagram.BoxDiagram k m,
      Nat.card (TauCeti.BoundedSSYT m lam.1.transpose) *
        Nat.card (TauCeti.BoundedSSYT k lam.1)) =
      (∑ d ∈ Finset.range (k + 1),
        MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℕ)) (MvPolynomial.esymm (Fin k) ℕ d)) ^ m := by
    refine Eq.trans ?_ heval
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [map_mul, ← schurPoly_eval_one_eq_card_ssyt k lam.1]
    congr 1
    exact (MvPolynomial.eval_C _).symm
  have heval' : (∑ x : YoungDiagram.BoxDiagram k m,
      Nat.card (TauCeti.BoundedSSYT k x.1) *
        Nat.card (TauCeti.BoundedSSYT m x.1.transpose)) =
      (∑ d ∈ Finset.range (k + 1),
        MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℕ)) (MvPolynomial.esymm (Fin k) ℕ d)) ^ m := by
    refine Eq.trans ?_ heval1
    exact Finset.sum_congr rfl fun lam _ ↦ mul_comm _ _
  have hesymm : (∑ d ∈ Finset.range (k + 1),
      MvPolynomial.eval (fun _ : Fin k ↦ (1 : ℕ)) (MvPolynomial.esymm (Fin k) ℕ d)) = 2 ^ k := by
    have hsum_choose : (∑ d ∈ Finset.range (k + 1), k.choose d) = 2 ^ k :=
      Nat.sum_range_choose k
    rw [← hsum_choose]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.esymm, map_sum]
    simp only [MvPolynomial.eval_prod, MvPolynomial.eval_X, Finset.prod_const_one,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [hesymm, ← pow_mul] at heval'
  exact heval'

private theorem iSupIndep_of_pairwise_isEmpty_equiv {ι : Type*} [Finite ι]
    {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M]
    (E : ι → LieSubmodule ℂ L M)
    (hIrr : ∀ i, LieModule.IsIrreducible ℂ L (E i))
    (hne : ∀ {i j}, i ≠ j → IsEmpty (E i ≃ₗ⁅ℂ,L⁆ E j)) :
    iSupIndep E := by
  classical
  let _ := Fintype.ofFinite ι
  rw [iSupIndep_iff_supIndep_univ]
  have hind (s : Finset ι) : s.SupIndep E := by
    induction s using Finset.induction_on with
    | empty => exact Finset.supIndep_empty E
    | insert i s hi ih =>
      refine ih.insert ?_
      rw [disjoint_iff]
      let K : LieSubmodule ℂ L (E i) := (E i ⊓ s.sup E).comap (E i).incl
      rcases (hIrr i).2 K with hbot | htop
      · apply le_antisymm _ bot_le
        intro x hx
        have hxK : (⟨x, hx.1⟩ : E i) ∈ K := hx
        rw [hbot, LieSubmodule.mem_bot] at hxK
        exact (LieSubmodule.mem_bot x).mpr (congrArg Subtype.val hxK)
      · exfalso
        have hle : E i ≤ s.sup E := by
          intro x hx
          have hxK : (⟨x, hx⟩ : E i) ∈ K := htop ▸ LieSubmodule.mem_top _
          exact hxK.2
        let supE : LieSubmodule ℂ L M := s.sup E
        have hle_j (j : s) : E j.1 ≤ supE := by
          have hs : supE ≤ supE := le_rfl
          change s.sup E ≤ supE at hs
          rw [Finset.sup_le_iff] at hs
          exact hs j.1 j.2
        let _ : LieRingModule L (∀ j : s, E j.1) :=
          { bracket := fun X g j ↦ ⁅X, g j⁆
            add_lie := fun _ _ _ ↦ funext fun _ ↦ add_lie _ _ _
            lie_add := fun _ _ _ ↦ funext fun _ ↦ lie_add _ _ _
            leibniz_lie := fun _ _ _ ↦ funext fun _ ↦ leibniz_lie _ _ _ }
        let _ : LieModule ℂ L (∀ j : s, E j.1) :=
          { smul_lie := fun c x g ↦ funext fun j ↦ LieModule.smul_lie c x (g j)
            lie_smul := fun c x g ↦ funext fun j ↦ LieModule.lie_smul c x (g j) }
        let σ : (∀ j : s, E j.1) →ₗ⁅ℂ,L⁆ supE :=
          { toFun := fun g ↦ ⟨∑ j : s, (g j : M),
              Submodule.sum_mem supE.toSubmodule fun j _ ↦ hle_j j (g j).2⟩
            map_add' := fun f g ↦ Subtype.ext (by simp [Finset.sum_add_distrib])
            map_smul' := fun c g ↦ Subtype.ext (by simp [Finset.smul_sum])
            map_lie' := fun {X g} ↦ Subtype.ext (by simp [lie_sum]; rfl) }
        have hσ_surj : Function.Surjective σ := by
          have hle_ran : supE ≤ (supE.incl.comp σ).range := by
            change s.sup E ≤ (supE.incl.comp σ).range
            rw [Finset.sup_le_iff]
            intro j hj x hx
            refine ⟨fun q : s ↦ if h : q.1 = j then h ▸ ⟨x, hx⟩ else 0, ?_⟩
            change ∑ q : s, ((if h : q.1 = j then h ▸ (⟨x, hx⟩ : E j) else 0 : E q.1) : M) = x
            rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp
            · intro q _ hq
              have hqj : q.1 ≠ j := fun h ↦ hq (Subtype.ext h)
              simp [hqj]
            · exact fun h ↦ absurd (Finset.mem_univ _) h
          intro y
          obtain ⟨g, hg⟩ := hle_ran y.2
          exact ⟨g, Subtype.ext hg⟩
        let incl_i : E i →ₗ⁅ℂ,L⁆ supE := LieSubmodule.inclusion hle
        have hσ_inj : Function.Injective σ := by
          intro f g hfg
          have hsub : σ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
          have hsum : ∑ j : s, (((f - g) j : E j.1) : M) = 0 := congrArg Subtype.val hsub
          ext j
          rw [← sub_eq_zero]
          have hind := (Finset.supIndep_iff_disjoint_erase.mp ih) j.1 j.2
          have hmem_erase : ((f - g) j : M) ∈ (s.erase j.1).sup E := by
            have hsplit := Finset.add_sum_erase s.attach (fun q : s ↦ (((f - g) q : E q.1) : M))
              (Finset.mem_attach _ j)
            have hneg : (((f - g) j : E j.1) : M) =
                -∑ q ∈ s.attach.erase j, (((f - g) q : E q.1) : M) :=
              eq_neg_of_add_eq_zero_left (hsplit.trans hsum)
            rw [hneg]
            refine neg_mem (Submodule.sum_mem _ fun q hq ↦ ?_)
            have hqj : q.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h)
            have hle_q : E q.1 ≤ (s.erase j.1).sup E := by
              have hs : ((s.erase j.1).sup E : LieSubmodule ℂ L M) ≤ (s.erase j.1).sup E := le_rfl
              rw [Finset.sup_le_iff] at hs
              exact hs q.1 (Finset.mem_erase.mpr ⟨hqj, q.2⟩)
            exact hle_q ((f - g) q).2
          have hboth : (((f - g) j : E j.1) : M) ∈ E j.1 ⊓ (s.erase j.1).sup E :=
            ⟨((f - g) j).2, hmem_erase⟩
          rw [hind.eq_bot, LieSubmodule.mem_bot] at hboth
          exact hboth
        let eσ := TauCeti.LieModuleEquiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩
        let ψ := eσ.symm.toLieModuleHom.comp incl_i
        have hψ_ne : ψ ≠ 0 := by
          let _ := hIrr i
          have _ : Nontrivial (E i) := LieModule.nontrivial_of_isIrreducible ℂ L (E i)
          obtain ⟨x, hx⟩ := exists_ne (0 : E i)
          intro h0
          have hx0 := congrArg (fun f ↦ eσ (f x)) h0
          simp only [ψ, LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom,
            LieModuleEquiv.apply_symm_apply, zero_apply, map_zero] at hx0
          exact hx (Subtype.ext (congrArg (fun z : supE ↦ (z : M)) hx0))
        have hex : ∃ j : s, (fun x ↦ ψ x j) ≠ 0 := by
          by_contra! hall
          exact hψ_ne (LieModuleHom.ext fun x ↦ funext fun j ↦ congrFun (hall j) x)
        obtain ⟨j, hj⟩ := hex
        let π_j : (∀ q : s, E q.1) →ₗ⁅ℂ,L⁆ E j.1 :=
          { toFun := fun g ↦ g j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            map_lie' := rfl }
        have hhom_ne : π_j.comp ψ ≠ 0 := fun h0 ↦ hj (funext fun x ↦ congrArg (fun f ↦ f x) h0)
        let _ := hIrr i; let _ := hIrr j.1
        have heq := TauCeti.LieModule.nonempty_lieModuleEquiv_of_ne_zero hhom_ne
        exact (hne (fun (hij : i = j.1) ↦ hi (hij ▸ j.2))).elim heq.some
  exact hind Finset.univ

/-- Multiplicity-free internal direct-sum decomposition of `S` into `spinComponent hk lam`
indexed by `λ ∈ BoxDiagram k (n - k)`. -/
theorem isInternal_spinComponent {n k : ℕ} (hk : k ≤ n) :
    DirectSum.IsInternal fun lam : YoungDiagram.BoxDiagram k (n - k) ↦
      (spinComponent hk lam).toSubmodule := by
  have hindLie : iSupIndep (fun lam ↦ spinComponent hk lam) :=
    iSupIndep_of_pairwise_isEmpty_equiv (spinComponent hk) (isIrreducible_spinComponent hk)
      fun h ↦ isEmpty_spinComponent_equiv_of_ne hk h
  have hind : iSupIndep fun lam : YoungDiagram.BoxDiagram k (n - k) ↦
      (spinComponent hk lam).toSubmodule :=
    (LieSubmodule.iSupIndep_toSubmodule).mpr hindLie
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind ?_
  apply Submodule.eq_top_of_finrank_eq
  let S_sup := ⨆ lam : YoungDiagram.BoxDiagram k (n - k), (spinComponent hk lam).toSubmodule
  have hInt_sub : DirectSum.IsInternal fun lam : YoungDiagram.BoxDiagram k (n - k) ↦
      ((spinComponent hk lam).toSubmodule.comap S_sup.subtype) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]; intro i
      rw [disjoint_iff]
      apply le_antisymm _ bot_le
      rintro ⟨x, hx⟩ ⟨hxi, hxj⟩
      have hx' : x ∈ (spinComponent hk i).toSubmodule ⊓
          ⨆ (j) (_ : j ≠ i), (spinComponent hk j).toSubmodule := by
        refine ⟨hxi, ?_⟩
        have hmap : x ∈ Submodule.map S_sup.subtype
            (⨆ (j) (_ : j ≠ i), (spinComponent hk j).toSubmodule.comap S_sup.subtype) :=
          ⟨⟨x, hx⟩, hxj, rfl⟩
        have hle : Submodule.map S_sup.subtype
            (⨆ (j) (_ : j ≠ i), (spinComponent hk j).toSubmodule.comap S_sup.subtype) ≤
            ⨆ (j) (_ : j ≠ i), (spinComponent hk j).toSubmodule := by
          rw [Submodule.map_iSup]
          refine iSup_le fun j ↦ ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hj ↦ ?_
          rw [Submodule.map_comap_eq, Submodule.range_subtype,
            inf_eq_right.mpr (le_iSup (fun l ↦ (spinComponent hk l).toSubmodule) j)]
          exact le_iSup₂ (f := fun l (_ : l ≠ i) ↦ (spinComponent hk l).toSubmodule) j hj
        exact hle hmap
      rw [(iSupIndep_def.mp hind i).eq_bot, Submodule.mem_bot] at hx'
      exact Subtype.ext hx'
    · apply top_unique; rintro ⟨x, hx⟩ _
      have hmap : S_sup ≤ Submodule.map S_sup.subtype
          (⨆ lam, (spinComponent hk lam).toSubmodule.comap S_sup.subtype) :=
        iSup_le fun lam y hy ↦ ⟨⟨y, le_iSup (fun l ↦ (spinComponent hk l).toSubmodule) lam hy⟩,
          Submodule.mem_iSup_of_mem lam hy, rfl⟩
      obtain ⟨⟨z, hz⟩, hmem, hzx⟩ := hmap hx
      exact (Subtype.ext hzx : (⟨z, hz⟩ : S_sup) = ⟨x, hx⟩) ▸ hmem
  have hdim_sup : Module.finrank ℂ S_sup =
      ∑ lam : YoungDiagram.BoxDiagram k (n - k), Module.finrank ℂ (spinComponent hk lam) := by
    rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt_sub).finrank_eq,
      Module.finrank_directSum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have heq : Submodule.map S_sup.subtype
        ((spinComponent hk lam).toSubmodule.comap S_sup.subtype) =
        (spinComponent hk lam).toSubmodule := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype,
        inf_eq_right.mpr (le_iSup (fun l ↦ (spinComponent hk l).toSubmodule) lam)]
    have hfr := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective S_sup.subtype
      S_sup.injective_subtype ((spinComponent hk lam).toSubmodule.comap S_sup.subtype))
    exact hfr.trans (congrArg (fun V : Submodule ℂ (SpinModule hk) ↦ Module.finrank ℂ V) heq)
  simp_rw [finrank_spinComponent] at hdim_sup
  rw [sum_card_boundedSSYT_mul_transpose_eq_two_pow, ← finrank_spinModule hk] at hdim_sup
  exact hdim_sup

/-- Degreewise refinement: the `d`-th exterior power `spinExteriorPower hk d` is the internal
direct sum of `spinComponent hk lam` over `{lam // lam.1.card = d}`. -/
theorem isInternal_spinComponent_exteriorPower {n k : ℕ} (hk : k ≤ n) (d : ℕ) :
    DirectSum.IsInternal fun lam : {lam : YoungDiagram.BoxDiagram k (n - k) // lam.1.card = d} ↦
      (spinComponent hk lam.1).toSubmodule.comap (spinExteriorPower hk d).toSubmodule.subtype := by
  have hInt := isInternal_spinComponent hk
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro i
    rw [disjoint_iff]; apply le_antisymm _ bot_le
    rintro ⟨x, hx⟩ ⟨hxi, hxj⟩
    have hxj' : x ∈ ⨆ (j : YoungDiagram.BoxDiagram k (n - k)) (_ : j ≠ i.1),
        (spinComponent hk j).toSubmodule := by
      have hmap : x ∈ Submodule.map (spinExteriorPower hk d).toSubmodule.subtype
          (⨆ (j : {l // l.1.card = d}) (_ : j ≠ i),
            (spinComponent hk j.1).toSubmodule.comap
              (spinExteriorPower hk d).toSubmodule.subtype) := ⟨⟨x, hx⟩, hxj, rfl⟩
      have hle : Submodule.map (spinExteriorPower hk d).toSubmodule.subtype
          (⨆ (j : {l // l.1.card = d}) (_ : j ≠ i),
            (spinComponent hk j.1).toSubmodule.comap
              (spinExteriorPower hk d).toSubmodule.subtype) ≤
          ⨆ (j : YoungDiagram.BoxDiagram k (n - k)) (_ : j ≠ i.1),
            (spinComponent hk j).toSubmodule := by
        rw [Submodule.map_iSup]
        refine iSup_le fun j ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hj ↦ ?_
        have hj' : j.1 ≠ i.1 := fun h ↦ hj (Subtype.ext h)
        have hle_j : (spinComponent hk j.1).toSubmodule ≤ (spinExteriorPower hk d).toSubmodule := by
          have hsub : spinComponent hk j.1 ≤ spinExteriorPower hk j.1.1.card :=
            spinComponent_le_exteriorPower hk j.1
          rw [j.2] at hsub
          exact hsub
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle_j]
        exact le_iSup₂ (f := fun l (_ : l ≠ i.1) ↦ (spinComponent hk l).toSubmodule) j.1 hj'
      exact hle hmap
    have hboth : x ∈ (spinComponent hk i.1).toSubmodule ⊓
        ⨆ (j) (_ : j ≠ i.1), (spinComponent hk j).toSubmodule := ⟨hxi, hxj'⟩
    rw [(iSupIndep_def.mp hInt.submodule_iSupIndep i.1).eq_bot, Submodule.mem_bot] at hboth
    exact Subtype.ext hboth
  · apply top_unique; rintro ⟨x, hx⟩ _
    have hsum := hInt.sum_lieModuleProjection_apply (N := spinComponent hk) x
    have hx_eq : x = ∑ lam : YoungDiagram.BoxDiagram k (n - k),
        if _ : lam.1.card = d then
          hInt.lieModuleProjection (N := spinComponent hk) lam x else 0 := by
      let proj_d := DirectSum.decomposeLinearEquiv
        (fun i : ℕ ↦ ⋀[ℂ]^i (grassmannPolarization hk).W)
      have hproj_mem (i : ℕ) (z : SpinModule hk) (hz : z ∈ spinExteriorPower hk i) :
          ((proj_d (spinModuleEquivExterior hk z) d : ⋀[ℂ]^d (grassmannPolarization hk).W) :
            ExteriorAlgebra ℂ (grassmannPolarization hk).W) =
            if i = d then spinModuleEquivExterior hk z else 0 := by
        have hz' : spinModuleEquivExterior hk z ∈ ⋀[ℂ]^i (grassmannPolarization hk).W :=
          mem_spinExteriorPower_iff.mp hz
        by_cases hid : i = d
        · subst hid
          rw [ite_eq_left rfl]
          have hsame := DirectSum.decompose_of_mem_same
            (fun j : ℕ ↦ ⋀[ℂ]^j (grassmannPolarization hk).W) hz'
          exact hsame
        · rw [ite_eq_right hid]
          have hne := DirectSum.decompose_of_mem_ne
            (fun j : ℕ ↦ ⋀[ℂ]^j (grassmannPolarization hk).W) hz' hid
          exact hne
      apply (spinModuleEquivExterior hk).injective
      have hx_d := hproj_mem d x hx
      rw [ite_eq_left rfl] at hx_d
      rw [← hx_d]
      conv_lhs => rw [← hsum]
      simp only [map_sum]
      have hcoe_sum :
          (((∑ lam : YoungDiagram.BoxDiagram k (n - k),
            proj_d (spinModuleEquivExterior hk
              (hInt.lieModuleProjection (N := spinComponent hk) lam x))) d :
            ⋀[ℂ]^d (grassmannPolarization hk).W) :
            ExteriorAlgebra ℂ (grassmannPolarization hk).W) =
          ∑ lam : YoungDiagram.BoxDiagram k (n - k),
            ((proj_d (spinModuleEquivExterior hk
              (hInt.lieModuleProjection (N := spinComponent hk) lam x)) d :
              ⋀[ℂ]^d (grassmannPolarization hk).W) :
              ExteriorAlgebra ℂ (grassmannPolarization hk).W) := by
        rw [DFinsupp.finsetSum_apply, Submodule.coe_sum]
      rw [hcoe_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hmem_lam : hInt.lieModuleProjection (N := spinComponent hk) lam x ∈
          spinExteriorPower hk lam.1.card :=
        spinComponent_le_exteriorPower hk lam <| by
          rw [← hInt.lieModuleProjection_range (N := spinComponent hk) lam]
          exact ⟨x, rfl⟩
      rw [hproj_mem lam.1.card _ hmem_lam]
      split_ifs <;> simp
    let y : (spinExteriorPower hk d).toSubmodule :=
      ∑ lam : {l : YoungDiagram.BoxDiagram k (n - k) // l.1.card = d},
        ⟨hInt.lieModuleProjection (N := spinComponent hk) lam.1 x, by
          have hmem1 : hInt.lieModuleProjection (N := spinComponent hk) lam.1 x ∈
              spinComponent hk lam.1 := by
            rw [← hInt.lieModuleProjection_range (N := spinComponent hk) lam.1]
            exact ⟨x, rfl⟩
          have hmem2 : hInt.lieModuleProjection (N := spinComponent hk) lam.1 x ∈
              spinExteriorPower hk lam.1.1.card :=
            spinComponent_le_exteriorPower hk lam.1 hmem1
          rw [lam.2] at hmem2
          exact hmem2⟩
    have hy_eq : (⟨x, hx⟩ : (spinExteriorPower hk d).toSubmodule) = y := by
      apply Subtype.ext
      change x = (y : SpinModule hk)
      rw [Submodule.coe_sum]
      conv_lhs => rw [hx_eq]
      symm
      refine Finset.sum_bij_ne_zero (fun l _ _ ↦ l.1) (fun _ _ _ ↦ Finset.mem_univ _)
        (fun a _ _ b _ _ h ↦ Subtype.ext h) (fun lam _ hne ↦ ?_) (fun l _ _ ↦ by simp [l.2])
      by_cases hd : lam.1.card = d
      · exact ⟨⟨lam, hd⟩, Finset.mem_univ _, by simpa [hd] using hne, rfl⟩
      · exact absurd (by simp [hd]) hne
    rw [hy_eq]
    refine Submodule.sum_mem _ fun lam _ ↦ Submodule.mem_iSup_of_mem lam ?_
    change hInt.lieModuleProjection (N := spinComponent hk) lam.1 x ∈ spinComponent hk lam.1
    rw [← hInt.lieModuleProjection_range (N := spinComponent hk) lam.1]
    exact ⟨x, rfl⟩

/-- Canonical `𝔨`-equivariant idempotent `π_λ ∈ End_𝔨(S)` projecting onto `spinComponent hk lam`. -/
noncomputable def spinProj {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) : spinLieEnd hk :=
  (spinLieEndLinearEquivHom hk).symm
    ((isInternal_spinComponent hk).lieModuleProjection (N := spinComponent hk) lam)

private theorem coe_spinProj_apply {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (x : SpinModule hk) :
    (spinProj hk lam : Module.End ℂ (SpinModule hk)) x =
      (isInternal_spinComponent hk).lieModuleProjection (N := spinComponent hk) lam x :=
  coe_spinLieEndLinearEquivHom_symm_apply hk _ x

/-- `spinProj hk lam` acts as the identity on `spinComponent hk lam`. -/
@[simp, grind =] theorem coe_spinProj_apply_of_mem {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {x : SpinModule hk}
    (hx : x ∈ spinComponent hk lam) :
    (spinProj hk lam : Module.End ℂ (SpinModule hk)) x = x := by
  rw [coe_spinProj_apply]
  exact (isInternal_spinComponent hk).lieModuleProjection_apply_of_mem
    (N := spinComponent hk) lam hx

/-- `spinProj hk lam` annihilates `spinComponent hk mu` for `mu ≠ lam`. -/
theorem coe_spinProj_apply_of_mem_of_ne {n k : ℕ} (hk : k ≤ n)
    {lam mu : YoungDiagram.BoxDiagram k (n - k)} (h : mu ≠ lam) {x : SpinModule hk}
    (hx : x ∈ spinComponent hk mu) :
    (spinProj hk lam : Module.End ℂ (SpinModule hk)) x = 0 := by
  rw [coe_spinProj_apply]
  exact (isInternal_spinComponent hk).lieModuleProjection_apply_of_ne
    (N := spinComponent hk) h ⟨x, hx⟩

/-- Range of `spinProj hk lam` equals `spinComponent hk lam`. -/
theorem range_coe_spinProj {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    LinearMap.range (spinProj hk lam : Module.End ℂ (SpinModule hk)) =
      (spinComponent hk lam).toSubmodule := by
  have hr := (isInternal_spinComponent hk).lieModuleProjection_range
    (N := spinComponent hk) lam
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (spinProj hk lam : Module.End ℂ _) x ∈ (spinComponent hk lam).toSubmodule
    rw [coe_spinProj_apply]
    have hmem : (isInternal_spinComponent hk).lieModuleProjection (N := spinComponent hk) lam x ∈
        ((isInternal_spinComponent hk).lieModuleProjection (N := spinComponent hk) lam).range :=
      ⟨x, rfl⟩
    rw [hr] at hmem
    exact hmem
  · intro x hx
    exact ⟨x, coe_spinProj_apply_of_mem hk lam hx⟩

/-- Idempotence `π_λ * π_λ = π_λ` inside `spinLieEnd hk`. -/
@[simp, grind =] theorem spinProj_mul_self {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    spinProj hk lam * spinProj hk lam = spinProj hk lam := by
  apply Subtype.ext; ext x
  change (spinProj hk lam : Module.End ℂ _) ((spinProj hk lam : Module.End ℂ _) x) =
    (spinProj hk lam : Module.End ℂ _) x
  simp_rw [coe_spinProj_apply]
  exact (isInternal_spinComponent hk).lieModuleProjection_apply_apply
    (N := spinComponent hk) lam x

/-- Mutual orthogonality `π_λ * π_μ = 0` for `λ ≠ μ`. -/
@[simp, grind =] theorem spinProj_mul_of_ne {n k : ℕ} (hk : k ≤ n)
    {lam mu : YoungDiagram.BoxDiagram k (n - k)} (h : lam ≠ mu) :
    spinProj hk lam * spinProj hk mu = 0 := by
  apply Subtype.ext; ext x
  change (spinProj hk lam : Module.End ℂ _) ((spinProj hk mu : Module.End ℂ _) x) = 0
  refine coe_spinProj_apply_of_mem_of_ne hk h.symm ?_
  change (spinProj hk mu : Module.End ℂ _) x ∈ (spinComponent hk mu).toSubmodule
  rw [← range_coe_spinProj hk mu]
  exact LinearMap.mem_range_self _ x

/-- Completeness `∑_λ π_λ = 1` inside `spinLieEnd hk`. -/
@[simp, grind =] theorem sum_spinProj {n k : ℕ} (hk : k ≤ n) :
    (∑ lam : YoungDiagram.BoxDiagram k (n - k), spinProj hk lam) = 1 := by
  apply Subtype.ext; ext x
  have hsum : (↑(∑ lam : YoungDiagram.BoxDiagram k (n - k), spinProj hk lam) :
      Module.End ℂ (SpinModule hk)) x =
      ∑ lam : YoungDiagram.BoxDiagram k (n - k), (spinProj hk lam : Module.End ℂ _) x := by
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  rw [hsum, Subalgebra.coe_one, one_apply_eq_self]
  simp_rw [coe_spinProj_apply]
  exact (isInternal_spinComponent hk).sum_lieModuleProjection_apply (N := spinComponent hk) x

private theorem spinLieEnd_apply_mem_spinComponent {n k : ℕ} (hk : k ≤ n)
    (f : spinLieEnd hk) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    ∃ c : ℂ, ∀ x ∈ spinComponent hk lam, (f : Module.End ℂ (SpinModule hk)) x = c • x := by
  let _ := isIrreducible_spinComponent hk lam
  have hf_lie := mem_spinLieEnd_iff.mp f.2
  have hsub : ∀ x ∈ spinComponent hk lam, (f : Module.End ℂ (SpinModule hk)) x ∈
      spinComponent hk lam := by
    intro x hx
    have hsum := (isInternal_spinComponent hk).sum_lieModuleProjection_apply
      (N := spinComponent hk) ((f : Module.End ℂ _) x)
    rw [← hsum]
    rw [Finset.sum_eq_single lam]
    · rw [← (isInternal_spinComponent hk).lieModuleProjection_range (N := spinComponent hk) lam]
      exact ⟨_, rfl⟩
    · intro mu _ hmu
      let g : spinComponent hk lam →ₗ⁅ℂ,leviSubalgebra n k⁆ spinComponent hk mu :=
        { toFun := fun z ↦ ⟨(isInternal_spinComponent hk).lieModuleProjection
            (N := spinComponent hk) mu ((f : Module.End ℂ _) z.1), by
              rw [← (isInternal_spinComponent hk).lieModuleProjection_range
                (N := spinComponent hk) mu]
              exact ⟨_, rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext (by simp)
          map_smul' := fun c a ↦ Subtype.ext (by simp)
          map_lie' := fun {X a} ↦ Subtype.ext <| by
            change (isInternal_spinComponent hk).lieModuleProjection
                (N := spinComponent hk) mu (f.1 ⁅X, a.1⁆) =
              ⁅X, (isInternal_spinComponent hk).lieModuleProjection
                (N := spinComponent hk) mu (f.1 a.1)⁆
            rw [hf_lie X a.1, LieModuleHom.map_lie] }
      let _ := isIrreducible_spinComponent hk mu
      have hg0 := TauCeti.LieModule.eq_zero_of_isEmpty_lieModuleEquiv
        (isEmpty_spinComponent_equiv_of_ne hk hmu.symm) g
      exact congrArg Subtype.val (congrArg (fun h ↦ h ⟨x, hx⟩) hg0)
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let f_lam : spinComponent hk lam →ₗ⁅ℂ,leviSubalgebra n k⁆ spinComponent hk lam :=
    { toFun := fun z ↦ ⟨f.1 z.1, hsub z.1 z.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add f.1 a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul f.1 c a.1)
      map_lie' := fun {X a} ↦ Subtype.ext (hf_lie X a.1) }
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul ℂ (leviSubalgebra n k)
    (spinComponent hk lam) f_lam
  exact ⟨c, fun x hx ↦ congrArg Subtype.val (hc ⟨x, hx⟩)⟩

/-- Schur's lemma algebra isomorphism `End_𝔨(S) ≃ₐ[ℂ] (BoxDiagram k (n - k) → ℂ)` reading off
the scalar eigenvalue on each irreducible summand `spinComponent hk lam`. -/
noncomputable def endSpinEquivPi {n k : ℕ} (hk : k ≤ n) :
    spinLieEnd hk ≃ₐ[ℂ] (YoungDiagram.BoxDiagram k (n - k) → ℂ) :=
  AlgEquiv.ofBijective
    ({ toFun := fun f lam ↦ (spinLieEnd_apply_mem_spinComponent hk f lam).choose
       map_one' := funext fun lam ↦ by
         have hc := (spinLieEnd_apply_mem_spinComponent hk 1 lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk lam)
           (hc.symm.trans (by simp))
       map_mul' := fun f g ↦ funext fun lam ↦ by
         have hfg := (spinLieEnd_apply_mem_spinComponent hk (f * g) lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         have hg := (spinLieEnd_apply_mem_spinComponent hk g lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         have hf := (spinLieEnd_apply_mem_spinComponent hk f lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         have hcalc : ((f * g : spinLieEnd hk) : Module.End ℂ (SpinModule hk))
             (spinHighestWeightVector hk lam) =
             ((spinLieEnd_apply_mem_spinComponent hk f lam).choose *
               (spinLieEnd_apply_mem_spinComponent hk g lam).choose) •
               spinHighestWeightVector hk lam := by
           rw [Subalgebra.coe_mul, mul_apply_eq_comp, hg, map_smul, hf, mul_comm, smul_smul]
         exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk lam)
           (hfg.symm.trans hcalc)
       map_zero' := funext fun lam ↦ by
         have hc := (spinLieEnd_apply_mem_spinComponent hk 0 lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk lam)
           (hc.symm.trans (zero_smul ℂ _).symm)
       map_add' := fun f g ↦ funext fun lam ↦ by
         have hfg := (spinLieEnd_apply_mem_spinComponent hk (f + g) lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         have hf := (spinLieEnd_apply_mem_spinComponent hk f lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         have hg := (spinLieEnd_apply_mem_spinComponent hk g lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         have hcalc : ((f + g : spinLieEnd hk) : Module.End ℂ _)
             (spinHighestWeightVector hk lam) =
             ((spinLieEnd_apply_mem_spinComponent hk f lam).choose +
               (spinLieEnd_apply_mem_spinComponent hk g lam).choose) •
               spinHighestWeightVector hk lam := by
           change f.1 _ + g.1 _ = _; rw [hf, hg, add_smul]
         exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk lam)
           (hfg.symm.trans hcalc)
       commutes' := fun r ↦ funext fun lam ↦ by
         have hc := (spinLieEnd_apply_mem_spinComponent hk (algebraMap ℂ _ r) lam).choose_spec
           (spinHighestWeightVector hk lam) (spinHighestWeightVector_mem_spinComponent hk lam)
         exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk lam)
           (hc.symm.trans rfl) } :
      spinLieEnd hk →ₐ[ℂ] (YoungDiagram.BoxDiagram k (n - k) → ℂ))
    ⟨fun f g hfg ↦ by
      apply Subtype.ext; ext x
      rw [← (isInternal_spinComponent hk).sum_lieModuleProjection_apply (N := spinComponent hk) x,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hmem : (isInternal_spinComponent hk).lieModuleProjection (N := spinComponent hk) lam x ∈
          spinComponent hk lam := by
        rw [← (isInternal_spinComponent hk).lieModuleProjection_range (N := spinComponent hk) lam]
        exact ⟨x, rfl⟩
      have hfl := (spinLieEnd_apply_mem_spinComponent hk f lam).choose_spec _ hmem
      have hgl := (spinLieEnd_apply_mem_spinComponent hk g lam).choose_spec _ hmem
      have hl : (spinLieEnd_apply_mem_spinComponent hk f lam).choose =
          (spinLieEnd_apply_mem_spinComponent hk g lam).choose := congrFun hfg lam
      change (f : Module.End ℂ (SpinModule hk)) _ = (g : Module.End ℂ (SpinModule hk)) _
      rw [hfl, hgl, hl] ,
     fun c ↦ ⟨∑ lam, c lam • spinProj hk lam, funext fun mu ↦ by
      have hc := (spinLieEnd_apply_mem_spinComponent hk (∑ lam, c lam • spinProj hk lam) mu)
        |>.choose_spec (spinHighestWeightVector hk mu)
        (spinHighestWeightVector_mem_spinComponent hk mu)
      have hcalc : ((∑ lam, c lam • spinProj hk lam : spinLieEnd hk) : Module.End ℂ _)
          (spinHighestWeightVector hk mu) = c mu • spinHighestWeightVector hk mu := by
        have hsum : (↑(∑ lam : YoungDiagram.BoxDiagram k (n - k), c lam • spinProj hk lam) :
            Module.End ℂ (SpinModule hk)) (spinHighestWeightVector hk mu) =
            ∑ lam : YoungDiagram.BoxDiagram k (n - k),
              c lam • (spinProj hk lam : Module.End ℂ _) (spinHighestWeightVector hk mu) := by
          rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]; rfl
        rw [hsum, Finset.sum_eq_single mu]
        · simp [coe_spinProj_apply_of_mem hk mu (spinHighestWeightVector_mem_spinComponent hk mu)]
        · intro lam _ hlam
          rw [coe_spinProj_apply_of_mem_of_ne hk hlam.symm
            (spinHighestWeightVector_mem_spinComponent hk mu), smul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk mu)
        (hc.symm.trans hcalc)⟩⟩

/-- Every `f ∈ End_𝔨(S)` acts on `spinComponent hk lam` as scalar multiplication by
`endSpinEquivPi hk f lam`. -/
theorem coe_endSpinEquivPi_smul_of_mem {n k : ℕ} (hk : k ≤ n) (f : spinLieEnd hk)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {x : SpinModule hk}
    (hx : x ∈ spinComponent hk lam) :
    (f : Module.End ℂ (SpinModule hk)) x = endSpinEquivPi hk f lam • x :=
  (spinLieEnd_apply_mem_spinComponent hk f lam).choose_spec x hx

/-- `endSpinEquivPi` sends `spinProj hk lam` to `Pi.single lam 1`. -/
@[simp, grind =] theorem endSpinEquivPi_spinProj {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    endSpinEquivPi hk (spinProj hk lam) = Pi.single lam 1 := by
  funext mu
  have hc := coe_endSpinEquivPi_smul_of_mem hk (spinProj hk lam) mu
    (spinHighestWeightVector_mem_spinComponent hk mu)
  by_cases h : mu = lam
  · subst h
    have h1 := coe_spinProj_apply_of_mem hk mu (spinHighestWeightVector_mem_spinComponent hk mu)
    rw [h1] at hc
    rw [Pi.single_eq_same]
    exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk mu)
      (hc.symm.trans (one_smul ℂ _).symm)
  · have h0 := coe_spinProj_apply_of_mem_of_ne hk h
      (spinHighestWeightVector_mem_spinComponent hk mu)
    rw [h0] at hc
    rw [Pi.single_eq_of_ne h]
    exact smul_left_injective ℂ (spinHighestWeightVector_ne_zero hk mu)
      (hc.symm.trans (zero_smul ℂ _).symm)

/-- Inverse of `endSpinEquivPi`: `(endSpinEquivPi hk).symm c = ∑_λ c_λ • π_λ`. -/
@[simp, grind =] theorem endSpinEquivPi_symm_apply {n k : ℕ} (hk : k ≤ n)
    (c : YoungDiagram.BoxDiagram k (n - k) → ℂ) :
    (endSpinEquivPi hk).symm c =
      ∑ lam : YoungDiagram.BoxDiagram k (n - k), c lam • spinProj hk lam := by
  apply (endSpinEquivPi hk).injective
  rw [AlgEquiv.apply_symm_apply, map_sum]
  funext mu
  simp only [map_smul, endSpinEquivPi_spinProj, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

/-- Composite algebra isomorphism `Cl(𝔭)^𝔨 ≃ₐ[ℂ] (BoxDiagram k (n - k) → ℂ)`. -/
noncomputable def cliffordInvariantsEquivPi {n k : ℕ} (hk : k ≤ n) :
    cliffordInvariants n k ≃ₐ[ℂ] (YoungDiagram.BoxDiagram k (n - k) → ℂ) :=
  (cliffordInvariantsEquivEnd hk).trans (endSpinEquivPi hk)

/-- Evaluates `cliffordInvariantsEquivPi` at `lam`. -/
@[simp, grind =] theorem cliffordInvariantsEquivPi_apply {n k : ℕ} (hk : k ≤ n)
    (c : cliffordInvariants n k) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    cliffordInvariantsEquivPi hk c lam =
      endSpinEquivPi hk (cliffordInvariantsEquivEnd hk c) lam := (rfl)

/-- Every `c ∈ Cl(𝔭)^𝔨` acts on `spinComponent hk lam` as scalar multiplication by
`cliffordInvariantsEquivPi hk c lam`. -/
theorem coe_cliffordInvariantsEquivPi_smul_of_mem {n k : ℕ} (hk : k ≤ n)
    (c : cliffordInvariants n k) (lam : YoungDiagram.BoxDiagram k (n - k))
    {x : SpinModule hk} (hx : x ∈ spinComponent hk lam) :
    cliffordEquivEndSpin hk c.1 x = cliffordInvariantsEquivPi hk c lam • x := by
  have h := coe_endSpinEquivPi_smul_of_mem hk (cliffordInvariantsEquivEnd hk c) lam hx
  rwa [coe_cliffordInvariantsEquivEnd_apply, ← cliffordInvariantsEquivPi_apply] at h

/-- Dimension of `Cl(𝔭)^𝔨`: `dim_ℂ Cl(𝔭)^𝔨 = n.choose k`. -/
@[simp] theorem finrank_cliffordInvariants {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (cliffordInvariants n k) = n.choose k := by
  rw [(cliffordInvariantsEquivPi hk).toLinearEquiv.finrank_eq, Module.finrank_pi,
    YoungDiagram.BoxDiagram.card_boxDiagram, Nat.add_sub_of_le hk]

end Papers.arxiv_2411_11663
