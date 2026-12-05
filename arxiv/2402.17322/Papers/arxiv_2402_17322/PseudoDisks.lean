module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.Defs
public import Papers.arxiv_2402_17322.PseudoDisksGrid

import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_17322.LineArrangement
import Papers.arxiv_2402_17322.LineArrangementDual
import Papers.arxiv_2402_17322.LineArrangementFaces
import Papers.arxiv_2402_17322.PolygonalWinding
import Papers.arxiv_2402_17322.PseudoDisksSparse

/-!
# Constant-Factor Approximation for Similarly-Sized Fat Pseudo-Disks

This module proves **Theorem 2 (`main.tex:526-528`, Appendix A)** of Chan, He, and Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322`), unconditionally under standard
Lean axioms:

* Given a finite family `𝒪` of similarly-sized fat pseudo-disks (`FatPseudoDiskFamily rMinus rPlus`)
  and a finite point set `X ⊆ ℂ`, the sparse straight-line reduction
  (`exists_sparse_segments_for_fatPseudoDisks`) produces a sparse arrangement `L` of at most
  `4 * D * |𝒪|` line segments of maximum intersection degree `≤ 8 * D ^ 2` (where
  `D = (2 * cellSpan rMinus rPlus + 1) ^ 2` depends solely on `rPlus / rMinus`).
* Running the certified Edmonds–Karp maximum-flow / minimum-cut algorithm
  (`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`) on the dual arrangement network of `L`
  (separating the faces containing `X` from `outerFace`) produces an enclosing subset `S_out ⊆ 𝒪`
  of cardinality at most `fatApproxFactor rMinus rPlus * enclosingOpt X obj 𝒪` in at most
  `fatDualAugBound rMinus rPlus 𝒪.card` augmentations (polynomial in `|𝒪|`).
* Specialized corollaries (`thm_enclosing_unitDisks`, `thm_enclosing_unitSquares`) instantiate
  the theorem for unit disks (`rMinus = rPlus = 1`) and unit squares in general position
  (`rMinus = 1 / 2`, `rPlus = √2 / 2`), followed by an unconditional non-degenerate witness
  (`witness_enclosing_fatPseudoDisks`).
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Metric Set Topology
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Explicit approximation factor and polynomial Edmonds–Karp augmentation bound -/

section Bounds

/-- Explicit `O(1)` approximation ratio for similarly-sized fat pseudo-disks with radii
`(rMinus, rPlus)`: depends solely on `rPlus / rMinus`, independent of `|X|` and `|𝒪|`. -/
noncomputable def fatApproxFactor (rMinus rPlus : ℝ) : ℕ :=
  let D := (2 * cellSpan rMinus rPlus + 1) ^ 2
  4 * D * (16 * D ^ 2 + 1)

/-- Explicit polynomial bound (`O(|𝒪| ^ 6)`) on the number of Edmonds–Karp shortest-path
augmentations executed on the dual arrangement network of the sparse straight-line family. -/
noncomputable def fatDualAugBound (rMinus rPlus : ℝ) (m : ℕ) : ℕ :=
  let D := (2 * cellSpan rMinus rPlus + 1) ^ 2
  let E := 4 * D * m
  (E * (E + 1) / 2 + 2) ^ 3

end Bounds

/-! ### Dual arrangement min-cut network via `edmondsKarpDense` -/

section DualMinCut

/-- Given a sparse segment arrangement `L` avoiding every point of `X`, builds the dual `s`-`t`
flow network on `Fin (N_f + 1)` (`N_f = #faces(L)`) and runs `edmondsKarpDense`, returning the
resulting boundary elementary segments `E_cut` and the number of Edmonds–Karp augmentations. -/
private theorem exists_edmondsKarp_dual_cut {L : Finset ClosedSegment} {X : Finset ℂ}
    (hX_compl : ∀ x ∈ X, x ∈ (unionObjects ClosedSegment.toSet L)ᶜ)
    (d : ℕ)
    (hdeg : ∀ s ∈ L, (@Finset.filter _ (fun s' ↦ s' ≠ s ∧ (s.toSet ∩ s'.toSet).Nonempty)
      (Classical.decPred _) L).card ≤ d)
    (hfeasL : ∃ L' ⊆ L, ∀ x ∈ X, IsEnclosed (unionObjects ClosedSegment.toSet L') x) :
    ∃ (E_cut : Finset ClosedSegment) (augs : ℕ),
      E_cut ⊆ elemSegments L ∧
      (∀ x ∈ X, IsEnclosed (unionObjects ClosedSegment.toSet E_cut) x) ∧
      (∀ L' ⊆ L, (∀ x ∈ X, IsEnclosed (unionObjects ClosedSegment.toSet L') x) →
        E_cut.card ≤ L'.card * (2 * d + 1)) ∧
      augs ≤ (L.card * (L.card + 1) / 2 + 2) ^ 3 := by
  classical
  let K : Set ℂ := unionObjects ClosedSegment.toSet L
  have hK_comp : IsCompact K := isCompact_unionObjects fun s _ ↦ s.isCompact_toSet
  have : Finite (ConnectedComponents ↥Kᶜ) := finite_connectedComponents_compl_unionSegments L
  have : Fintype (ConnectedComponents ↥Kᶜ) := Fintype.ofFinite (ConnectedComponents ↥Kᶜ)
  let F := ConnectedComponents ↥Kᶜ
  let N_f : ℕ := Fintype.card F
  have hNf_le : N_f ≤ L.card * (L.card + 1) / 2 + 1 := by
    have h1 := card_connectedComponents_compl_unionSegments_le L
    rwa [Nat.card_eq_fintype_card] at h1
  let eF : F ≃ Fin N_f := Fintype.equivFin F
  let M : ℕ := (elemSegments L).card + 1
  let X_faces : Finset F := Finset.univ.filter fun f ↦ ∃ x ∈ X, x ∈ faceSet f
  let edgeCap : F → F → ℕ := fun f₁ f₂ ↦
    if f₁ = f₂ then 0
    else ((elemSegments L).filter fun el ↦
      (leftFace L el = f₁ ∧ rightFace L el = f₂) ∨
      (leftFace L el = f₂ ∧ rightFace L el = f₁)).card
  let dualNet : Network (Fin (N_f + 1)) :=
    { cap := fun u v ↦
        if hu : u.1 < N_f then
          if hv : v.1 < N_f then edgeCap (eF.symm ⟨u.1, hu⟩) (eF.symm ⟨v.1, hv⟩)
          else 0
        else
          if hv : v.1 < N_f then
            if eF.symm ⟨v.1, hv⟩ ∈ X_faces then M else 0
          else 0
      s := Fin.last N_f
      t := (eF (outerFace K hK_comp)).castSucc }
  have hst : dualNet.s ≠ dualNet.t := (Fin.castSucc_ne_last _).symm
  -- Helper: face subset extracted from any `s`-`t` cut `T` of `dualNet`.
  let facesOf : Finset (Fin (N_f + 1)) → Finset F := fun T ↦
    Finset.univ.filter fun f ↦ (eF f).castSucc ∈ T
  -- Exact cut capacity identity for every `s`-`t` cut `T` of `dualNet`.
  have hcut_cap : ∀ T : Finset (Fin (N_f + 1)), dualNet.IsCut T →
      dualNet.cutCapacity T =
        (X_faces.filter fun f ↦ f ∉ facesOf T).card * M +
        ((elemSegments L).filter fun el ↦
          (leftFace L el ∈ facesOf T) ≠ (rightFace L el ∈ facesOf T)).card := by
    intro T hT
    have hs_mem : Fin.last N_f ∈ T := hT.1
    rw [Network.cutCapacity]
    have hT_split : T = insert (Fin.last N_f) (T.erase (Fin.last N_f)) :=
      (Finset.insert_erase hs_mem).symm
    rw [hT_split, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hcomp_eq : Finset.univ \ T =
        (Finset.univ \ facesOf T).image fun f : F ↦ (eF f).castSucc := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, facesOf,
        Finset.mem_filter]
      constructor
      · intro hv_not
        have hv_ne : v ≠ Fin.last N_f := fun h ↦ hv_not (h ▸ hs_mem)
        have hv_lt : v.1 < N_f := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.2)
          (fun h ↦ hv_ne (Fin.ext h))
        refine ⟨eF.symm ⟨v.1, hv_lt⟩, ?_, ?_⟩
        · simpa [Fin.ext_iff] using hv_not
        · apply Fin.ext; simp
      · rintro ⟨f, hf_not, rfl⟩
        exact hf_not
    have hT_erase_eq : T.erase (Fin.last N_f) =
        (facesOf T).image fun f : F ↦ (eF f).castSucc := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_image, facesOf, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hv_ne, hv_in⟩
        have hv_lt : v.1 < N_f := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.2)
          (fun h ↦ hv_ne (Fin.ext h))
        refine ⟨eF.symm ⟨v.1, hv_lt⟩, ?_, by apply Fin.ext; simp⟩
        simpa [Fin.ext_iff] using hv_in
      · rintro ⟨f, hf_in, rfl⟩
        exact ⟨Fin.castSucc_ne_last _, hf_in⟩
    have hinj : Function.Injective (fun f : F ↦ (eF f).castSucc) :=
      (Fin.castSucc_injective N_f).comp eF.injective
    -- Term 1: arcs leaving the super-source `Fin.last N_f`.
    have hterm1 : ∑ v ∈ Finset.univ \ insert (Fin.last N_f) (T.erase (Fin.last N_f)),
          dualNet.cap (Fin.last N_f) v =
        (X_faces.filter fun f ↦ f ∉ facesOf T).card * M := by
      rw [← hT_split, hcomp_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      have hcap_s : ∀ f : F, dualNet.cap (Fin.last N_f) (eF f).castSucc =
          if f ∈ X_faces then M else 0 := fun f ↦ by
        simp only [dualNet, Fin.val_last, Fin.val_castSucc, lt_self_iff_false, (eF f).2,
          ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      simp_rw [hcap_s]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      congr 2
      ext f
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact and_comm
    -- Term 2: arcs crossing from `facesOf T` to `univ \ facesOf T`.
    have hterm2 : ∑ u ∈ T.erase (Fin.last N_f),
          ∑ v ∈ Finset.univ \ insert (Fin.last N_f) (T.erase (Fin.last N_f)),
            dualNet.cap u v =
        ((elemSegments L).filter fun el ↦
          (leftFace L el ∈ facesOf T) ≠ (rightFace L el ∈ facesOf T)).card := by
      rw [← hT_split, hT_erase_eq, hcomp_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      have hinner : ∀ f₁ ∈ facesOf T,
          ∑ v ∈ (Finset.univ \ facesOf T).image (fun f ↦ (eF f).castSucc),
            dualNet.cap (eF f₁).castSucc v =
          ∑ f₂ ∈ Finset.univ \ facesOf T, edgeCap f₁ f₂ := fun f₁ _ ↦ by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
        simp only [dualNet, Fin.val_castSucc, (eF f₁).2, (eF f₂).2, ↓reduceDIte, Fin.eta,
          Equiv.symm_apply_apply]
      rw [Finset.sum_congr rfl hinner]
      have hrew : ∀ f₁ ∈ facesOf T, ∀ f₂ ∈ Finset.univ \ facesOf T,
          edgeCap f₁ f₂ = ∑ el ∈ elemSegments L,
            if (leftFace L el = f₁ ∧ rightFace L el = f₂) ∨
               (leftFace L el = f₂ ∧ rightFace L el = f₁) then 1 else 0 := by
        intro f₁ hf₁ f₂ hf₂
        have hne : f₁ ≠ f₂ := fun h ↦ (Finset.mem_sdiff.mp hf₂).2 (h ▸ hf₁)
        simp only [edgeCap, hne, ↓reduceIte, Finset.card_filter]
      calc ∑ f₁ ∈ facesOf T, ∑ f₂ ∈ Finset.univ \ facesOf T, edgeCap f₁ f₂
          = ∑ f₁ ∈ facesOf T, ∑ f₂ ∈ Finset.univ \ facesOf T, ∑ el ∈ elemSegments L,
              if (leftFace L el = f₁ ∧ rightFace L el = f₂) ∨
                 (leftFace L el = f₂ ∧ rightFace L el = f₁) then 1 else 0 :=
            Finset.sum_congr rfl fun f₁ hf₁ ↦ Finset.sum_congr rfl fun f₂ hf₂ ↦ hrew f₁ hf₁ f₂ hf₂
        _ = ∑ f₁ ∈ facesOf T, ∑ el ∈ elemSegments L, ∑ f₂ ∈ Finset.univ \ facesOf T,
              if (leftFace L el = f₁ ∧ rightFace L el = f₂) ∨
                 (leftFace L el = f₂ ∧ rightFace L el = f₁) then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ el ∈ elemSegments L, ∑ f₁ ∈ facesOf T, ∑ f₂ ∈ Finset.univ \ facesOf T,
              if (leftFace L el = f₁ ∧ rightFace L el = f₂) ∨
                 (leftFace L el = f₂ ∧ rightFace L el = f₁) then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ el ∈ elemSegments L,
              if (leftFace L el ∈ facesOf T) ≠ (rightFace L el ∈ facesOf T) then 1 else 0 := by
            refine Finset.sum_congr rfl fun el _ ↦ ?_
            by_cases hL : leftFace L el ∈ facesOf T <;> by_cases hR : rightFace L el ∈ facesOf T
            · rw [ite_eq_right (by simp [hL, hR])]
              refine Finset.sum_eq_zero fun f₁ hf₁ ↦ Finset.sum_eq_zero fun f₂ hf₂ ↦ ?_
              have hf₂_not : f₂ ∉ facesOf T := (Finset.mem_sdiff.mp hf₂).2
              split_ifs with h
              · rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
                · exact absurd hR hf₂_not
                · exact absurd hL hf₂_not
              · rfl
            · rw [ite_eq_left (by simp [hL, hR])]
              have hR_mem : rightFace L el ∈ Finset.univ \ facesOf T :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hR⟩
              rw [Finset.sum_eq_single (leftFace L el)]
              · rw [Finset.sum_eq_single (rightFace L el)]
                · simp
                · intro f₂ hf₂ hne
                  split_ifs with h
                  · rcases h with ⟨-, heq⟩ | ⟨heq, -⟩
                    · exact absurd heq.symm hne
                    · exact absurd (heq ▸ hL) (Finset.mem_sdiff.mp hf₂).2
                  · rfl
                · intro hn; exact absurd hR_mem hn
              · intro f₁ _ hne
                refine Finset.sum_eq_zero fun f₂ hf₂ ↦ ?_
                have hf₂_not : f₂ ∉ facesOf T := (Finset.mem_sdiff.mp hf₂).2
                split_ifs with h
                · rcases h with ⟨heq, -⟩ | ⟨heq, -⟩
                  · exact absurd heq.symm hne
                  · exact absurd (heq ▸ hL) hf₂_not
                · rfl
              · intro hn; exact absurd hL hn
            · rw [ite_eq_left (by simp [hL, hR])]
              have hL_mem : leftFace L el ∈ Finset.univ \ facesOf T :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hL⟩
              rw [Finset.sum_eq_single (rightFace L el)]
              · rw [Finset.sum_eq_single (leftFace L el)]
                · simp
                · intro f₂ _ hne
                  split_ifs with h
                  · rcases h with ⟨heq, -⟩ | ⟨heq, -⟩
                    · exact absurd (heq ▸ hR) hL
                    · exact absurd heq.symm hne
                  · rfl
                · intro hn; exact absurd hL_mem hn
              · intro f₁ hf₁ hne
                refine Finset.sum_eq_zero fun f₂ _ ↦ ?_
                split_ifs with h
                · rcases h with ⟨heq, -⟩ | ⟨-, heq⟩
                  · exact absurd (heq ▸ hf₁) hL
                  · exact absurd heq.symm hne
                · rfl
              · intro hn; exact absurd hR hn
            · rw [ite_eq_right (by simp [hL, hR])]
              refine Finset.sum_eq_zero fun f₁ hf₁ ↦ Finset.sum_eq_zero fun f₂ _ ↦ ?_
              split_ifs with h
              · rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩
                · exact absurd hf₁ hL
                · exact absurd hf₁ hR
              · rfl
        _ = ((elemSegments L).filter fun el ↦
              (leftFace L el ∈ facesOf T) ≠ (rightFace L el ∈ facesOf T)).card := by
            rw [Finset.card_filter]
    rw [hterm1, hterm2, ← hT_split]
  -- Helper: any enclosing `L' ⊆ L` yields a valid `s`-`t` cut `T'` of capacity `≤ |L'| * (2d + 1)`
  -- and `< M`.
  have hsub_cut : ∀ L' ⊆ L, (∀ x ∈ X, IsEnclosed (unionObjects ClosedSegment.toSet L') x) →
      ∃ T' : Finset (Fin (N_f + 1)), dualNet.IsCut T' ∧
        dualNet.cutCapacity T' ≤ L'.card * (2 * d + 1) ∧
        dualNet.cutCapacity T' < M := by
    intro L' hL'_sub hencl_L'
    obtain ⟨S_cut, hout_not, hX_in, hbd_sub⟩ := cut_of_subfamily_encloses hL'_sub
    let T' : Finset (Fin (N_f + 1)) :=
      insert (Fin.last N_f) (S_cut.image fun f ↦ (eF f).castSucc)
    have hT'_cut : dualNet.IsCut T' := by
      refine ⟨Finset.mem_insert_self _ _, fun ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with hlast | himg
      · exact hst hlast.symm
      · obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp himg
        have hEq : f = outerFace K hK_comp :=
          eF.injective (Fin.castSucc_injective N_f hfeq)
        exact hout_not (hEq ▸ hf)
    have hfaces_T' : facesOf T' = S_cut := by
      ext f
      simp only [facesOf, T', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, Finset.mem_image]
      constructor
      · rintro ⟨f', hf', heq⟩
        exact (eF.injective (Fin.castSucc_injective N_f heq)) ▸ hf'
      · intro hf; exact ⟨f, hf, rfl⟩
    have hX_sub : X_faces ⊆ facesOf T' := by
      intro f hf
      rw [hfaces_T']
      obtain ⟨-, x, hx, hxf⟩ := Finset.mem_filter.mp hf
      have hx_compl : x ∈ Kᶜ := hX_compl x hx
      have hf_eq : f = ConnectedComponents.mk ⟨x, hx_compl⟩ :=
        ((mem_faceSet_iff.mp hxf).2).symm
      rw [hf_eq]
      exact hX_in x hx_compl (hencl_L' x hx)
    have hmiss0 : (X_faces.filter fun f ↦ f ∉ facesOf T').card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf; exact not_not.mpr (hX_sub hf)
    have hcap_eq : dualNet.cutCapacity T' =
        ((elemSegments L).filter fun el ↦
          (leftFace L el ∈ S_cut) ≠ (rightFace L el ∈ S_cut)).card := by
      rw [hcut_cap T' hT'_cut, hmiss0, zero_mul, zero_add, hfaces_T']
    have hle_M : dualNet.cutCapacity T' < M := by
      rw [hcap_eq]
      exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
    have hle_bd : dualNet.cutCapacity T' ≤ L'.card * (2 * d + 1) := by
      rw [hcap_eq]
      have hsub_el : ((elemSegments L).filter fun el ↦
            (leftFace L el ∈ S_cut) ≠ (rightFace L el ∈ S_cut)) ⊆
          ((elemSegments L).filter fun el ↦ ∃ s ∈ L', el.toSet ⊆ s.toSet) := by
        intro el hel
        obtain ⟨hel_m, hdiff⟩ := Finset.mem_filter.mp hel
        exact Finset.mem_filter.mpr ⟨hel_m, hbd_sub el hel_m hdiff⟩
      exact (Finset.card_le_card hsub_el).trans (by
        convert card_elemSegments_on_subset_le d (fun s hs ↦ hdeg s (hL'_sub hs)) using 2
        ext x; simp)
    exact ⟨T', hT'_cut, hle_bd, hle_M⟩
  -- Run the certified Edmonds–Karp max-flow / min-cut algorithm!
  let out := edmondsKarpDense dualNet
  have hout_spec := edmondsKarpDense_correct hst
  have hmin : dualNet.IsMinCut out.cut := hout_spec.2.1
  have haug_le : out.augmentations ≤ (N_f + 1) * dualNet.posArcs.card := hout_spec.2.2.2.2.2
  -- Extract the witness cut `T₀` from `hfeasL` to show `cutCapacity out.cut < M`.
  obtain ⟨L₀, hL₀_sub, hL₀_encl⟩ := hfeasL
  obtain ⟨T₀, hT₀_cut, -, hT₀_ltM⟩ := hsub_cut L₀ hL₀_sub hL₀_encl
  have hout_ltM : dualNet.cutCapacity out.cut < M :=
    lt_of_le_of_lt (hmin.2 T₀ hT₀_cut) hT₀_ltM
  let S_out_f : Finset F := facesOf out.cut
  have hmiss_out : (X_faces.filter fun f ↦ f ∉ S_out_f).card = 0 := by
    by_contra hne0
    have hpos : 1 ≤ (X_faces.filter fun f ↦ f ∉ S_out_f).card := Nat.one_le_iff_ne_zero.mpr hne0
    have hcap := hcut_cap out.cut hmin.1
    have hgeM : M ≤ dualNet.cutCapacity out.cut := by
      rw [hcap]
      calc M = 1 * M := (one_mul M).symm
        _ ≤ (X_faces.filter fun f ↦ f ∉ S_out_f).card * M := Nat.mul_le_mul_right M hpos
        _ ≤ _ := Nat.le_add_right _ _
    omega
  have hX_in_out : ∀ f ∈ X_faces, f ∈ S_out_f := by
    intro f hf
    by_contra hnot
    have hmem : f ∈ X_faces.filter fun f ↦ f ∉ S_out_f := Finset.mem_filter.mpr ⟨hf, hnot⟩
    have hpos : 0 < (X_faces.filter fun f ↦ f ∉ S_out_f).card := Finset.card_pos.mpr ⟨f, hmem⟩
    omega
  have hout_face_not : outerFace K hK_comp ∉ S_out_f := by
    intro hm
    exact hmin.1.2 (Finset.mem_filter.mp hm).2
  let E_cut : Finset ClosedSegment :=
    (elemSegments L).filter fun el ↦ (leftFace L el ∈ S_out_f) ≠ (rightFace L el ∈ S_out_f)
  have hE_card : E_cut.card = dualNet.cutCapacity out.cut := by
    have h := hcut_cap out.cut hmin.1
    rw [hmiss_out, zero_mul, zero_add] at h
    exact h.symm
  refine ⟨E_cut, out.augmentations, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro x hx
    have hx_compl : x ∈ Kᶜ := hX_compl x hx
    have hfx_in : ConnectedComponents.mk (⟨x, hx_compl⟩ : ↥Kᶜ) ∈ S_out_f := by
      refine hX_in_out _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ?_⟩)
      exact mem_faceSet_iff.mpr ⟨hx_compl, rfl⟩
    exact encloses_of_faceCut S_out_f hout_face_not x hx_compl hfx_in
  · intro L' hL'_sub hL'_encl
    obtain ⟨T', hT'_cut, hT'_le, -⟩ := hsub_cut L' hL'_sub hL'_encl
    rw [hE_card]
    exact (hmin.2 T' hT'_cut).trans hT'_le
  · have hpos_le : dualNet.posArcs.card ≤ (N_f + 1) ^ 2 := by
      calc dualNet.posArcs.card
          ≤ Fintype.card (Fin (N_f + 1) × Fin (N_f + 1)) := Finset.card_le_univ _
        _ = (N_f + 1) ^ 2 := by simp [sq]
    have hN1_le : N_f + 1 ≤ L.card * (L.card + 1) / 2 + 2 := by omega
    calc out.augmentations
        ≤ (N_f + 1) * dualNet.posArcs.card := haug_le
      _ ≤ (N_f + 1) * (N_f + 1) ^ 2 := Nat.mul_le_mul_left _ hpos_le
      _ = (N_f + 1) ^ 3 := by ring
      _ ≤ (L.card * (L.card + 1) / 2 + 2) ^ 3 := Nat.pow_le_pow_left hN1_le 3

end DualMinCut

/-! ### Theorem 2: `O(1)`-approximation for similarly-sized fat pseudo-disks (`main.tex:526-528`) -/

section MainTheorem

/-- **Theorem 2 (`main.tex:526-528`, Appendix A)**: for any finite family `𝒪` of similarly-sized
fat pseudo-disks (`FatPseudoDiskFamily rMinus rPlus 𝒪 obj`) and any finite point set `X ⊆ ℂ`
admitting an enclosing subfamily, the sparse straight-line reduction followed by Edmonds–Karp
dual min-cut (`edmondsKarpDense`) finds an enclosing subset `S_out ⊆ 𝒪` of size at most
`fatApproxFactor rMinus rPlus * enclosingOpt X obj 𝒪` in at most
`fatDualAugBound rMinus rPlus 𝒪.card` shortest-path augmentations (polynomial in `|𝒪|`). -/
theorem thm_enclosing_fatPseudoDisks {ι : Type*} {rMinus rPlus : ℝ}
    {𝒪 : Finset ι} {obj : ι → Set ℂ}
    (hfat : FatPseudoDiskFamily rMinus rPlus 𝒪 obj) (X : Finset ℂ)
    (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X obj S) :
    ∃ (S_out : Finset ι) (augs : ℕ),
      S_out ⊆ 𝒪 ∧
      EnclosesAll X obj S_out ∧
      S_out.card ≤ fatApproxFactor rMinus rPlus * enclosingOpt X obj 𝒪 ∧
      augs ≤ fatDualAugBound rMinus rPlus 𝒪.card := by
  classical
  let D : ℕ := (2 * cellSpan rMinus rPlus + 1) ^ 2
  obtain ⟨L, hL_own, hL_card, hL_deg, hL_encl⟩ := exists_sparse_segments_for_fatPseudoDisks hfat X
  have hX_compl : ∀ x ∈ X, x ∈ (unionObjects ClosedSegment.toSet L)ᶜ := by
    intro x hx hmem
    obtain ⟨s, hs, hxs⟩ := mem_unionObjects_iff.mp hmem
    obtain ⟨i, -, hsub, hav⟩ := hL_own s hs
    exact hav x hx (hsub hxs)
  obtain ⟨S_opt, hS_opt_sub, hS_opt_encl, hS_opt_card⟩ := exists_enclosingOpt_witness hfeas
  obtain ⟨L_opt, hL_opt_sub, hL_opt_card, hL_opt_encl⟩ := hL_encl S_opt hS_opt_sub hS_opt_encl
  obtain ⟨E_cut, augs, hE_sub, hE_encl, hE_le, haugs⟩ :=
    exists_edmondsKarp_dual_cut hX_compl (8 * D ^ 2) hL_deg ⟨L_opt, hL_opt_sub, hL_opt_encl⟩
  -- Lift each cut elementary segment `e ∈ E_cut` to an owning obstacle `i ∈ 𝒪` avoiding `X`.
  have he_own : ∀ e : ClosedSegment, e ∈ E_cut →
      ∃ i ∈ 𝒪, e.toSet ⊆ obj i ∧ ∀ x ∈ X, x ∉ obj i := by
    intro e he
    obtain ⟨s, hsL, hes⟩ := exists_parent_of_mem_elemSegments (hE_sub he)
    obtain ⟨i, hi, hsi, hav⟩ := hL_own s hsL
    exact ⟨i, hi, hes.trans hsi, hav⟩
  let S_out : Finset ι := E_cut.attach.image fun e ↦ (he_own e.1 e.2).choose
  refine ⟨S_out, augs, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hi
    exact (he_own e.1 e.2).choose_spec.1
  · rw [enclosesAll_iff]
    intro x hx
    have hsub_K : unionObjects ClosedSegment.toSet E_cut ⊆ unionObjects obj S_out := by
      intro z hz
      obtain ⟨e, he, hze⟩ := mem_unionObjects_iff.mp hz
      refine mem_unionObjects_iff.mpr ⟨(he_own e he).choose,
        Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩,
        (he_own e he).choose_spec.2.1 hze⟩
    have hx_not_S : x ∉ unionObjects obj S_out := by
      intro hm
      obtain ⟨i, hi, hxi⟩ := mem_unionObjects_iff.mp hm
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hi
      exact (he_own e.1 e.2).choose_spec.2.2 x hx hxi
    exact (hE_encl x hx).mono hsub_K hx_not_S
  · have hcard_le : S_out.card ≤ E_cut.card := by
      calc S_out.card ≤ E_cut.attach.card := Finset.card_image_le
        _ = E_cut.card := Finset.card_attach
    have hE_opt : E_cut.card ≤ L_opt.card * (2 * (8 * D ^ 2) + 1) :=
      hE_le L_opt hL_opt_sub hL_opt_encl
    calc S_out.card
        ≤ E_cut.card := hcard_le
      _ ≤ L_opt.card * (2 * (8 * D ^ 2) + 1) := hE_opt
      _ ≤ (4 * D * S_opt.card) * (2 * (8 * D ^ 2) + 1) := Nat.mul_le_mul_right _ hL_opt_card
      _ = fatApproxFactor rMinus rPlus * enclosingOpt X obj 𝒪 := by
          rw [hS_opt_card]; dsimp only [fatApproxFactor, D]; ring
  · have hmono : L.card * (L.card + 1) / 2 + 2 ≤
        (4 * D * 𝒪.card) * (4 * D * 𝒪.card + 1) / 2 + 2 :=
      Nat.add_le_add_right
        (Nat.div_le_div_right (Nat.mul_le_mul hL_card (Nat.add_le_add_right hL_card 1))) 2
    exact haugs.trans (Nat.pow_le_pow_left hmono 3)

end MainTheorem

/-! ### Corollaries for unit disks and unit squares (`main.tex:527`) -/

section UnitDisksAndSquares

/-- Two distinct circles of equal positive radius `r` intersect in at most `2` points. -/
private theorem sphere_inter_sphere_ncard_le_two {c₁ c₂ : ℂ} {r : ℝ} (hne : c₁ ≠ c₂) :
    (Metric.sphere c₁ r ∩ Metric.sphere c₂ r).Finite ∧
      (Metric.sphere c₁ r ∩ Metric.sphere c₂ r).ncard ≤ 2 := by
  let m : ℂ := ((1 / 2 : ℝ) : ℂ) * (c₁ + c₂)
  let d : ℂ := c₂ - c₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_nsq : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd_ne
  let n : ℂ := Complex.I * d
  -- Every `z ∈ sphere c₁ r ∩ sphere c₂ r` satisfies `z = m + t • n` with `t ^ 2 = c0`.
  let c0 : ℝ := (r ^ 2 - Complex.normSq d / 4) / Complex.normSq d
  let S2 : Set ℂ := {m + (Real.sqrt c0 : ℂ) * n, m + (-Real.sqrt c0 : ℂ) * n}
  have hsub : Metric.sphere c₁ r ∩ Metric.sphere c₂ r ⊆ S2 := by
    intro z ⟨h1, h2⟩
    rw [Metric.mem_sphere, Complex.dist_eq] at h1 h2
    have hsq1 : Complex.normSq (z - c₁) = r ^ 2 := by
      rw [← Complex.sq_norm, h1]
    have hsq2 : Complex.normSq (z - c₂) = r ^ 2 := by
      rw [← Complex.sq_norm, h2]
    set w : ℂ := z - m
    have hzc1 : z - c₁ = w + ((1 / 2 : ℝ) : ℂ) * d := by
      simp only [w, m, d]; push_cast; ring
    have hzc2 : z - c₂ = w - ((1 / 2 : ℝ) : ℂ) * d := by
      simp only [w, m, d]; push_cast; ring
    have hre_dot : w.re * d.re + w.im * d.im = 0 := by
      rw [hzc1, Complex.normSq_apply] at hsq1
      rw [hzc2, Complex.normSq_apply] at hsq2
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero] at hsq1 hsq2
      linarith
    have hw_eq : w = ((w.im * d.re - w.re * d.im) / Complex.normSq d : ℝ) * n := by
      apply Complex.ext
      · simp only [n, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, zero_add,
          sub_zero]
        have hns : Complex.normSq d = d.re * d.re + d.im * d.im := Complex.normSq_apply d
        field_simp [hd_nsq.ne']
        linear_combination d.re * hre_dot + w.re * hns
      · simp only [n, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, zero_add]
        have hns : Complex.normSq d = d.re * d.re + d.im * d.im := Complex.normSq_apply d
        field_simp [hd_nsq.ne']
        linear_combination d.im * hre_dot + w.im * hns
    set t : ℝ := (w.im * d.re - w.re * d.im) / Complex.normSq d
    have ht_sq : t ^ 2 = c0 := by
      have hw_nsq : Complex.normSq w = t ^ 2 * Complex.normSq d := by
        rw [hw_eq, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul,
          Complex.normSq_I, one_mul, sq]
      have h1_exp : Complex.normSq (z - c₁) = Complex.normSq w + Complex.normSq d / 4 := by
        rw [hzc1, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        linear_combination hre_dot
      have htsq_mul : t ^ 2 * Complex.normSq d = r ^ 2 - Complex.normSq d / 4 := by
        linarith [hsq1, h1_exp, hw_nsq]
      dsimp only [c0]
      exact (eq_div_iff hd_nsq.ne').mpr htsq_mul
    have hc0_nn : 0 ≤ c0 := ht_sq ▸ sq_nonneg t
    have ht_pm : t = Real.sqrt c0 ∨ t = -Real.sqrt c0 := by
      have hsq_eq : t ^ 2 = (Real.sqrt c0) ^ 2 := by rw [ht_sq, Real.sq_sqrt hc0_nn]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
    have hz_eq : z = m + (t : ℂ) * n := by
      have : z = m + w := by simp [w]
      rw [this, hw_eq]
    rcases ht_pm with ht | ht
    · exact Or.inl (by rw [ht] at hz_eq; exact hz_eq)
    · exact Or.inr (by rw [ht] at hz_eq; simpa using hz_eq)
  have hS2_fin : S2.Finite := (Set.finite_singleton _).insert _
  refine ⟨hS2_fin.subset hsub, (Set.ncard_le_ncard hsub hS2_fin).trans ?_⟩
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- Any finite family of equal-radius closed disks with distinct centers forms a
`FatPseudoDiskFamily r r`. -/
theorem unitDisks_fatPseudoDiskFamily {ι : Type*} {r : ℝ} (hr : 0 < r)
    {𝒪 : Finset ι} {c : ι → ℂ} (hinj : Set.InjOn c (𝒪 : Set ι)) :
    FatPseudoDiskFamily r r 𝒪 (fun i ↦ Metric.closedBall (c i) r) where
  rMinus_pos := hr
  rMinus_le_rPlus := le_refl r
  convex i _ := convex_closedBall (c i) r
  isClosed i _ := isClosed_closedBall
  concentric i _ := ⟨c i, Subset.rfl, Subset.rfl⟩
  pseudoDisk i hi j hj hne := by
    have hci : c i ≠ c j := fun heq ↦ hne (hinj hi hj heq)
    rw [frontier_closedBall _ hr.ne', frontier_closedBall _ hr.ne']
    exact sphere_inter_sphere_ncard_le_two hci

/-- **Unit-disk specialization of Theorem 2 (`main.tex:527`)**: polynomial-time `O(1)`-approximation
for `Enclosing-All-Points` with unit disks (`r = 1`) with distinct centers. -/
theorem thm_enclosing_unitDisks {ι : Type*} {𝒪 : Finset ι} {c : ι → ℂ}
    (hinj : Set.InjOn c (𝒪 : Set ι)) (X : Finset ℂ)
    (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X (fun i ↦ Metric.closedBall (c i) 1) S) :
    ∃ (S_out : Finset ι) (augs : ℕ),
      S_out ⊆ 𝒪 ∧
      EnclosesAll X (fun i ↦ Metric.closedBall (c i) 1) S_out ∧
      S_out.card ≤ fatApproxFactor 1 1 * enclosingOpt X (fun i ↦ Metric.closedBall (c i) 1) 𝒪 ∧
      augs ≤ fatDualAugBound 1 1 𝒪.card :=
  thm_enclosing_fatPseudoDisks (unitDisks_fatPseudoDiskFamily zero_lt_one hinj) X hfeas

/-- Axis-aligned closed unit square centered at `c : ℂ`. -/
def unitSquare (c : ℂ) : Set ℂ :=
  {z : ℂ | |z.re - c.re| ≤ 1 / 2 ∧ |z.im - c.im| ≤ 1 / 2}

private theorem convex_unitSquare (c : ℂ) : Convex ℝ (unitSquare c) := by
  intro u hu v hv a b ha hb hab
  simp only [unitSquare, Set.mem_ofPred_eq] at hu hv ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have h1 : a * u.re + b * v.re - c.re = a * (u.re - c.re) + b * (v.re - c.re) := by
    linear_combination c.re * hab
  have h2 : a * u.im + b * v.im - c.im = a * (u.im - c.im) + b * (v.im - c.im) := by
    linear_combination c.im * hab
  constructor
  · rw [h1]
    calc |a * (u.re - c.re) + b * (v.re - c.re)|
        ≤ |a * (u.re - c.re)| + |b * (v.re - c.re)| := abs_add_le _ _
      _ = a * |u.re - c.re| + b * |v.re - c.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
      _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab
  · rw [h2]
    calc |a * (u.im - c.im) + b * (v.im - c.im)|
        ≤ |a * (u.im - c.im)| + |b * (v.im - c.im)| := abs_add_le _ _
      _ = a * |u.im - c.im| + b * |v.im - c.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab

private theorem isClosed_unitSquare (c : ℂ) : IsClosed (unitSquare c) := by
  have heq : unitSquare c =
      {z : ℂ | |z.re - c.re| ≤ 1 / 2} ∩ {z : ℂ | |z.im - c.im| ≤ 1 / 2} := rfl
  rw [heq]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

private theorem frontier_unitSquare_subset (c : ℂ) :
    frontier (unitSquare c) ⊆
      {z : ℂ | (|z.re - c.re| = 1 / 2 ∧ |z.im - c.im| ≤ 1 / 2) ∨
               (|z.re - c.re| ≤ 1 / 2 ∧ |z.im - c.im| = 1 / 2)} := by
  intro z hz
  have hmem : z ∈ unitSquare c := (isClosed_unitSquare c).frontier_subset hz
  have hnot_int : z ∉ interior (unitSquare c) := hz.2
  have hopen_in : {w : ℂ | |w.re - c.re| < 1 / 2 ∧ |w.im - c.im| < 1 / 2} ⊆
      interior (unitSquare c) := by
    refine interior_maximal (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩) ?_
    have heq : {w : ℂ | |w.re - c.re| < 1 / 2 ∧ |w.im - c.im| < 1 / 2} =
        {w : ℂ | |w.re - c.re| < 1 / 2} ∩ {w : ℂ | |w.im - c.im| < 1 / 2} := rfl
    rw [heq]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hnot_lt : ¬ (|z.re - c.re| < 1 / 2 ∧ |z.im - c.im| < 1 / 2) := fun h ↦
    hnot_int (hopen_in h)
  rcases lt_or_eq_of_le hmem.1 with h1 | h1
  · right; exact ⟨hmem.1, le_antisymm hmem.2 (not_lt.mp fun h2 ↦ hnot_lt ⟨h1, h2⟩)⟩
  · left; exact ⟨h1, hmem.2⟩

/-- Two axis-aligned unit squares whose centers differ in both coordinates by values other than `0`
and `±1` have boundaries intersecting in at most `2` points. -/
private theorem frontier_unitSquare_inter_ncard_le_two {c₁ c₂ : ℂ}
    (hre0 : c₁.re ≠ c₂.re) (hre1 : |c₁.re - c₂.re| ≠ 1)
    (him0 : c₁.im ≠ c₂.im) (him1 : |c₁.im - c₂.im| ≠ 1) :
    (frontier (unitSquare c₁) ∩ frontier (unitSquare c₂)).Finite ∧
      (frontier (unitSquare c₁) ∩ frontier (unitSquare c₂)).ncard ≤ 2 := by
  let x1 : ℝ := if c₁.re < c₂.re then c₁.re + 1 / 2 else c₁.re - 1 / 2
  let y1 : ℝ := if c₁.im < c₂.im then c₂.im - 1 / 2 else c₂.im + 1 / 2
  let x2 : ℝ := if c₁.re < c₂.re then c₂.re - 1 / 2 else c₂.re + 1 / 2
  let y2 : ℝ := if c₁.im < c₂.im then c₁.im + 1 / 2 else c₁.im - 1 / 2
  let S2 : Set ℂ := {(⟨x1, y1⟩ : ℂ), (⟨x2, y2⟩ : ℂ)}
  have hsub : frontier (unitSquare c₁) ∩ frontier (unitSquare c₂) ⊆ S2 := by
    intro z ⟨h1, h2⟩
    have hf1 := frontier_unitSquare_subset c₁ h1
    have hf2 := frontier_unitSquare_subset c₂ h2
    have hre_no_eq : ¬ (|z.re - c₁.re| = 1 / 2 ∧ |z.re - c₂.re| = 1 / 2) := by
      rintro ⟨a, b⟩
      rcases eq_or_eq_neg_of_abs_eq a with ha | ha <;>
        rcases eq_or_eq_neg_of_abs_eq b with hb | hb
      · exact hre0 (by linarith)
      · exact hre1 (by rw [show c₁.re - c₂.re = -1 by linarith]; norm_num)
      · exact hre1 (by rw [show c₁.re - c₂.re = 1 by linarith]; norm_num)
      · exact hre0 (by linarith)
    have him_no_eq : ¬ (|z.im - c₁.im| = 1 / 2 ∧ |z.im - c₂.im| = 1 / 2) := by
      rintro ⟨a, b⟩
      rcases eq_or_eq_neg_of_abs_eq a with ha | ha <;>
        rcases eq_or_eq_neg_of_abs_eq b with hb | hb
      · exact him0 (by linarith)
      · exact him1 (by rw [show c₁.im - c₂.im = -1 by linarith]; norm_num)
      · exact him1 (by rw [show c₁.im - c₂.im = 1 by linarith]; norm_num)
      · exact him0 (by linarith)
    rcases hf1 with ⟨hr1, hi1⟩ | ⟨hr1, hi1⟩ <;> rcases hf2 with ⟨hr2, hi2⟩ | ⟨hr2, hi2⟩
    · exact absurd ⟨hr1, hr2⟩ hre_no_eq
    · -- Vertical edge of square 1 meets horizontal edge of square 2.
      left
      apply Complex.ext
      · dsimp only [x1]
        rw [abs_le] at hr2
        rcases lt_or_gt_of_ne hre0 with hlt | hgt
        · simp only [hlt, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hr1 with h | h <;> linarith
        · simp only [not_lt.mpr hgt.le, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hr1 with h | h <;> linarith
      · dsimp only [y1]
        rw [abs_le] at hi1
        rcases lt_or_gt_of_ne him0 with hlt | hgt
        · simp only [hlt, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hi2 with h | h <;> linarith
        · simp only [not_lt.mpr hgt.le, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hi2 with h | h <;> linarith
    · -- Horizontal edge of square 1 meets vertical edge of square 2.
      right
      apply Complex.ext
      · dsimp only [x2]
        rw [abs_le] at hr1
        rcases lt_or_gt_of_ne hre0 with hlt | hgt
        · simp only [hlt, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hr2 with h | h <;> linarith
        · simp only [not_lt.mpr hgt.le, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hr2 with h | h <;> linarith
      · dsimp only [y2]
        rw [abs_le] at hi2
        rcases lt_or_gt_of_ne him0 with hlt | hgt
        · simp only [hlt, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hi1 with h | h <;> linarith
        · simp only [not_lt.mpr hgt.le, ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq hi1 with h | h <;> linarith
    · exact absurd ⟨hi1, hi2⟩ him_no_eq
  have hS2_fin : S2.Finite := (Set.finite_singleton _).insert _
  refine ⟨hS2_fin.subset hsub, (Set.ncard_le_ncard hsub hS2_fin).trans ?_⟩
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- Any finite family of axis-aligned unit squares in general position forms a
`FatPseudoDiskFamily (1 / 2) (Real.sqrt 2 / 2)`. -/
theorem unitSquares_fatPseudoDiskFamily {ι : Type*} {𝒪 : Finset ι} {c : ι → ℂ}
    (hgp : ∀ i ∈ 𝒪, ∀ j ∈ 𝒪, i ≠ j →
      (c i).re ≠ (c j).re ∧ |(c i).re - (c j).re| ≠ 1 ∧
      (c i).im ≠ (c j).im ∧ |(c i).im - (c j).im| ≠ 1) :
    FatPseudoDiskFamily (1 / 2) (Real.sqrt 2 / 2) 𝒪 (fun i ↦ unitSquare (c i)) where
  rMinus_pos := by norm_num
  rMinus_le_rPlus := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  convex i _ := convex_unitSquare (c i)
  isClosed i _ := isClosed_unitSquare (c i)
  concentric i _ := by
    refine ⟨c i, ?_, ?_⟩
    · intro z hz
      rw [Metric.mem_closedBall, Complex.dist_eq] at hz
      exact ⟨(Complex.abs_re_le_norm (z - c i)).trans hz,
        (Complex.abs_im_le_norm (z - c i)).trans hz⟩
    · intro z hz
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsq : ‖z - c i‖ ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have hre : (z.re - (c i).re) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have := abs_le.mp hz.1; nlinarith
        have him : (z.im - (c i).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          have := abs_le.mp hz.2; nlinarith
        have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        nlinarith [hre, him, h2]
      have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
      nlinarith [norm_nonneg (z - c i)]
  pseudoDisk i hi j hj hne := by
    obtain ⟨h1, h2, h3, h4⟩ := hgp i hi j hj hne
    exact frontier_unitSquare_inter_ncard_le_two h1 h2 h3 h4

/-- **Unit-square specialization of Theorem 2 (`main.tex:527`)**: polynomial-time
`O(1)`-approximation for `Enclosing-All-Points` with axis-aligned unit squares in general
position. -/
theorem thm_enclosing_unitSquares {ι : Type*} {𝒪 : Finset ι} {c : ι → ℂ}
    (hgp : ∀ i ∈ 𝒪, ∀ j ∈ 𝒪, i ≠ j →
      (c i).re ≠ (c j).re ∧ |(c i).re - (c j).re| ≠ 1 ∧
      (c i).im ≠ (c j).im ∧ |(c i).im - (c j).im| ≠ 1)
    (X : Finset ℂ)
    (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X (fun i ↦ unitSquare (c i)) S) :
    ∃ (S_out : Finset ι) (augs : ℕ),
      S_out ⊆ 𝒪 ∧
      EnclosesAll X (fun i ↦ unitSquare (c i)) S_out ∧
      S_out.card ≤ fatApproxFactor (1 / 2) (Real.sqrt 2 / 2) *
        enclosingOpt X (fun i ↦ unitSquare (c i)) 𝒪 ∧
      augs ≤ fatDualAugBound (1 / 2) (Real.sqrt 2 / 2) 𝒪.card :=
  thm_enclosing_fatPseudoDisks (unitSquares_fatPseudoDiskFamily hgp) X hfeas

end UnitDisksAndSquares

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

section Witness

/-- Unconditional non-degenerate witness for `thm_enclosing_fatPseudoDisks` and
`thm_enclosing_unitDisks`: four unit disks centered at `(±9/10, ±9/10)` strictly avoid and
enclose the origin `0`, with `1 ≤ enclosingOpt`. -/
theorem witness_enclosing_fatPseudoDisks :
    ∃ (𝒪 : Finset (Fin 4)) (c : Fin 4 → ℂ) (X : Finset ℂ),
      X.Nonempty ∧
      𝒪.card = 4 ∧
      FatPseudoDiskFamily 1 1 𝒪 (fun i ↦ Metric.closedBall (c i) 1) ∧
      EnclosesAll X (fun i ↦ Metric.closedBall (c i) 1) 𝒪 ∧
      1 ≤ enclosingOpt X (fun i ↦ Metric.closedBall (c i) 1) 𝒪 := by
  let c : Fin 4 → ℂ := ![⟨9 / 10, -9 / 10⟩, ⟨9 / 10, 9 / 10⟩,
    ⟨-9 / 10, 9 / 10⟩, ⟨-9 / 10, -9 / 10⟩]
  let 𝒪 : Finset (Fin 4) := Finset.univ
  let X : Finset ℂ := {0}
  have hinj : Set.InjOn c (𝒪 : Set (Fin 4)) := by
    intro i _ j _ heq
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso
         have hre := congrArg Complex.re heq
         have him := congrArg Complex.im heq
         simp [c] at hre him
         linarith)
  have hfat : FatPseudoDiskFamily 1 1 𝒪 (fun i ↦ Metric.closedBall (c i) 1) :=
    unitDisks_fatPseudoDiskFamily zero_lt_one hinj
  have h0_not : (0 : ℂ) ∉ unionObjects (fun i ↦ Metric.closedBall (c i) 1) 𝒪 := by
    intro hm
    obtain ⟨i, -, h0i⟩ := mem_unionObjects_iff.mp hm
    rw [Metric.mem_closedBall, Complex.dist_eq, zero_sub, norm_neg] at h0i
    have hsq : 1 < Complex.normSq (c i) := by
      fin_cases i <;> (simp [c, Complex.normSq_apply]; norm_num)
    have hle : Complex.normSq (c i) ≤ 1 := by
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg (c i)]
    linarith
  have hseg_pair : ∀ (i j : Fin 4),
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) →
      segment ℝ (c i) (c j) ⊆ Metric.closedBall (c i) 1 ∪ Metric.closedBall (c j) 1 := by
    intro i j hpair z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    have hdist_sq : Complex.normSq (c j - c i) = 81 / 25 := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
         norm_num)
    by_cases ht : t ≤ 1 / 2
    · left
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hdiff : ((1 - t) • c i + t • c j) - c i = t • (c j - c i) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht0]
      have hsq : (t * ‖c j - c i‖) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Complex.sq_norm, hdist_sq]; nlinarith
      nlinarith [mul_nonneg ht0 (norm_nonneg (c j - c i))]
    · right
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hdiff : ((1 - t) • c i + t • c j) - c j = (-(1 - t)) • (c j - c i) := by
        rw [sub_smul, one_smul, neg_smul, sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      have hsq : ((1 - t) * ‖c j - c i‖) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Complex.sq_norm, hdist_sq]; nlinarith
      nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith) (norm_nonneg (c j - c i))]
  let vs : List ℂ := [c 0, c 1, c 2, c 3]
  have htr_sub : polyTrace vs ⊆ unionObjects (fun i ↦ Metric.closedBall (c i) 1) 𝒪 := by
    intro z hz
    rw [polyTrace_eq_biUnion_polyEdges] at hz
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hz
    simp only [vs, polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · rcases hseg_pair 0 1 (Or.inl ⟨rfl, rfl⟩) hze with h | h
      · exact mem_unionObjects_iff.mpr ⟨0, Finset.mem_univ _, h⟩
      · exact mem_unionObjects_iff.mpr ⟨1, Finset.mem_univ _, h⟩
    · rcases hseg_pair 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hze with h | h
      · exact mem_unionObjects_iff.mpr ⟨1, Finset.mem_univ _, h⟩
      · exact mem_unionObjects_iff.mpr ⟨2, Finset.mem_univ _, h⟩
    · rcases hseg_pair 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hze with h | h
      · exact mem_unionObjects_iff.mpr ⟨2, Finset.mem_univ _, h⟩
      · exact mem_unionObjects_iff.mpr ⟨3, Finset.mem_univ _, h⟩
    · rcases hseg_pair 3 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hze with h | h
      · exact mem_unionObjects_iff.mpr ⟨3, Finset.mem_univ _, h⟩
      · exact mem_unionObjects_iff.mpr ⟨0, Finset.mem_univ _, h⟩
  have hwind : polySignedWind vs 0 = 1 := by
    rw [polySignedWind_eq_sum_map, polyEdges_cons]
    simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h01 : signedRayCross (c 0) (c 1) 0 = 1 := by
      refine signedRayCross_of_rayCrosses_of_lt ?_ (by simp [c]; norm_num)
      refine (rayCrosses_iff_exists_Ioo_of_im_ne (by simp [c]; norm_num)
        (by simp [c]; norm_num)).mpr ?_
      refine ⟨1 / 2, by norm_num, ?_, ?_⟩
      · rw [AffineMap.lineMap_apply_module]; simp [c]; norm_num
      · rw [AffineMap.lineMap_apply_module]; simp [c]; norm_num
    have h12 : signedRayCross (c 1) (c 2) 0 = 0 :=
      signedRayCross_of_not_rayCrosses (Cslib.Polygonal.not_rayCrosses_of_im_eq (by simp [c]) 0)
    have h23 : signedRayCross (c 2) (c 3) 0 = 0 := by
      refine signedRayCross_of_not_rayCrosses fun hrc ↦ ?_
      obtain ⟨t, ht, -, hre⟩ :=
        (rayCrosses_iff_exists_Ioo_of_im_ne (by simp [c]; norm_num)
          (by simp [c]; norm_num)).mp hrc
      rw [AffineMap.lineMap_apply_module] at hre
      simp only [c, Matrix.cons_val, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at hre
      linarith
    have h30 : signedRayCross (c 3) (c 0) 0 = 0 :=
      signedRayCross_of_not_rayCrosses (Cslib.Polygonal.not_rayCrosses_of_im_eq (by simp [c]) 0)
    rw [h01, h12, h23, h30]; norm_num
  have hencl : EnclosesAll X (fun i ↦ Metric.closedBall (c i) 1) 𝒪 := by
    rw [enclosesAll_iff]
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact (isEnclosed_of_polySignedWind_ne_zero vs (fun h ↦ h0_not (htr_sub h))
      (by rw [hwind]; decide)).mono htr_sub h0_not
  exact ⟨𝒪, c, X, ⟨0, Finset.mem_singleton_self 0⟩, by simp [𝒪], hfat, hencl,
    one_le_enclosingOpt_of_nonempty ⟨0, Finset.mem_singleton_self 0⟩ ⟨𝒪, Subset.rfl, hencl⟩⟩

end Witness

end Papers.arxiv_2402_17322
