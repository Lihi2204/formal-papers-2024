module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19130.Basic

import PaperLib.Analysis.OperatorTheory.ElementaryOperator.LocalAlgebraic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Papers.arxiv_2402_19130.AlgebraicDegreeTwo
import Papers.arxiv_2402_19130.SemilinearDuality
import Papers.arxiv_2402_19130.SubspaceExtension

/-!
# Affine Pencil and Rank-One Nilpotent Adjacency Lemmas (Lemmas 2.10–2.12)

Characterization of affine operator pencils $B = u I + v A$ ($v \ne 0$) (`lem:N1`), linear
dependence of rank-one nilpotents (`cor1`), and rank-one nilpotent adjacency $M \sim N$
(`prop:sim`) via triple Jordan products $N A N$ and $M T M$, corresponding to Section 2
(Lemma 2.10, Corollary 2.11, Proposition 2.12) of Hosseinzadeh and Petek (`arXiv:2402.19130`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_19130.lemma_N1`:
  Lemma 2.10, characterization of $B = u I + v A$ ($v \ne 0$) via
  $NAN \in \mathcal{N}_1(\mathcal{X}) \iff NBN \in \mathcal{N}_1(\mathcal{X})$ for all
  $N \in \mathcal{N}_1(\mathcal{X})$.
- `Papers.arxiv_2402_19130.corollary_cor1`:
  Corollary 2.11, linear dependence of rank-one nilpotents $M, K$ via
  $NMN \in \mathcal{N}_1(\mathcal{X}) \iff NKN \in \mathcal{N}_1(\mathcal{X})$.
- `Papers.arxiv_2402_19130.proposition_sim`:
  Proposition 2.12, characterization of rank-one adjacency $M \sim N$ on
  linearly independent $M, N \in \mathcal{N}_1(\mathcal{X})$.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 2, Lemma 2.10: `lemma_N1`.
- Section 2, Corollary 2.11: `corollary_cor1`.
- Section 2, Proposition 2.12: `proposition_sim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19130

section LemmaN1AndSim

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_smul_of_not_linIndep2' {u v : X} (hu : u ≠ 0)
    (hdep : ¬ LinearIndependent 𝕜 ![u, v]) : ∃ c : 𝕜, v = c • u := by
  by_contra hnone; push Not at hnone
  refine hdep (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_)
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    refine hnone (-(g 1)⁻¹ * g 0) ?_
    have h2 : g 1 • v = -(g 0 • u) := eq_neg_of_add_eq_zero_right hg
    calc v = (g 1)⁻¹ • (g 1 • v) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      _ = (g 1)⁻¹ • -(g 0 • u) := by rw [h2]
      _ = (-(g 1)⁻¹ * g 0) • u := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg; exact hg.resolve_right hu
  intro i; fin_cases i <;> assumption

private lemma exists_comb_of_linIndep2_not_linIndep3' {u v w : X}
    (huv : LinearIndependent 𝕜 ![u, v]) (hdep : ¬ LinearIndependent 𝕜 ![u, v, w]) :
    ∃ a b : 𝕜, w = a • v + b • u := by
  by_contra hnone; push Not at hnone
  refine hdep (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_)
  rw [Fin.sum_univ_three] at hg
  have hg2 : g 2 = 0 := by
    by_contra h2
    refine hnone (-(g 2)⁻¹ * g 1) (-(g 2)⁻¹ * g 0) ?_
    have h3 : g 2 • w = -(g 0 • u + g 1 • v) := eq_neg_of_add_eq_zero_right hg
    calc w = (g 2)⁻¹ • (g 2 • w) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      _ = (g 2)⁻¹ • -(g 0 • u + g 1 • v) := by rw [h3]
      _ = (-(g 2)⁻¹ * g 1) • v + (-(g 2)⁻¹ * g 0) • u := by
        rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_mul, neg_mul,
          neg_smul, neg_smul, add_comm]
  rw [hg2, zero_smul, add_zero] at hg
  have h01 := Fintype.linearIndependent_iff.mp huv ![g 0, g 1]
    (by simpa [Fin.sum_univ_two] using hg)
  intro i; fin_cases i
  · exact h01 0
  · exact h01 1
  · exact hg2

private lemma linIndep3_of_notMem_span2' {u v y : X} (huv : LinearIndependent 𝕜 ![u, v])
    (hy : y ∉ Submodule.span 𝕜 (Set.range ![u, v])) :
    LinearIndependent 𝕜 ![u, v, y] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg2 : g 2 = 0 := by
    by_contra h2
    apply hy
    have h1 : y = (-(g 2)⁻¹ * g 0) • u + (-(g 2)⁻¹ * g 1) • v := by
      have h3 : g 2 • y = -(g 0 • u + g 1 • v) := eq_neg_of_add_eq_zero_right hg
      calc y = (g 2)⁻¹ • (g 2 • y) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (g 2)⁻¹ • -(g 0 • u + g 1 • v) := by rw [h3]
        _ = (-(g 2)⁻¹ * g 0) • u + (-(g 2)⁻¹ * g 1) • v := by
          rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_mul, neg_mul,
            neg_smul, neg_smul]
    rw [h1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [hg2, zero_smul, add_zero] at hg
  have h01 := Fintype.linearIndependent_iff.mp huv ![g 0, g 1]
    (by simpa [Fin.sum_univ_two] using hg)
  intro i; fin_cases i
  · exact h01 0
  · exact h01 1
  · exact hg2

private lemma exists_notMem_span_range_fin2' (hX : 3 ≤ Module.rank 𝕜 X) (u v : X) :
    ∃ y : X, y ∉ Submodule.span 𝕜 (Set.range ![u, v]) := by
  by_contra hall; push Not at hall
  have htop : Submodule.span 𝕜 (Set.range ![u, v]) = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
  have hmk : Cardinal.mk (Set.range ![u, v]) ≤ 2 := by
    simpa using (Cardinal.mk_range_le_lift (f := ![u, v]))
  have hrk : Module.rank 𝕜 X ≤ 2 := by
    calc Module.rank 𝕜 X = Module.rank 𝕜 (⊤ : Submodule 𝕜 X) := (rank_top 𝕜 X).symm
      _ = Module.rank 𝕜 (Submodule.span 𝕜 (Set.range ![u, v])) := by rw [htop]
      _ ≤ Cardinal.mk (Set.range ![u, v]) := rank_span_le _
      _ ≤ 2 := hmk
  have h32 : (3 : Cardinal) ≤ 2 := hX.trans hrk
  norm_num at h32

private lemma forall_mem_span_of_nilp_iff (hX : 3 ≤ Module.rank 𝕜 X) {A B : X →L[𝕜] X}
    (hiff : ∀ N ∈ rankOneNilpotents 𝕜 X,
      N * A * N ∈ rankOneNilpotents 𝕜 X ↔ N * B * N ∈ rankOneNilpotents 𝕜 X) :
    ∀ x : X, B x ∈ Submodule.span 𝕜 ({x, A x} : Set X) := by
  intro x
  by_contra hnot
  have hx : x ≠ 0 := fun hx0 ↦ hnot (by simp [hx0])
  have hxBx : LinearIndependent 𝕜 ![x, B x] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hnot
      have hBx : (-(g 1)⁻¹ * g 0) • x = B x := by
        have h3 : g 1 • B x = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg
        calc (-(g 1)⁻¹ * g 0) • x = (g 1)⁻¹ • -(g 0 • x) := by
              rw [smul_neg, smul_smul, neg_mul, neg_smul]
          _ = (g 1)⁻¹ • (g 1 • B x) := by rw [h3]
          _ = B x := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      rw [← hBx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert x _))
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg; exact hg.resolve_right hx
    intro i; fin_cases i <;> assumption
  by_cases hAx : A x ∈ 𝕜 ∙ x
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hAx
    obtain ⟨z, hz⟩ := exists_notMem_span_range_fin2' hX x (B x)
    have hli3 : LinearIndependent 𝕜 ![x, z, B x] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      rw [show (![x, z, B x] : Fin 3 → X) 2 = B x from rfl] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hz
        have hz_eq : z = (-(g 1)⁻¹ * g 0) • x + (-(g 1)⁻¹ * g 2) • B x := by
          have h3 : g 1 • z = -(g 0 • x + g 2 • B x) := by
            calc g 1 • z = (g 0 • x + g 1 • z + g 2 • B x) - (g 0 • x + g 2 • B x) := by abel
              _ = -(g 0 • x + g 2 • B x) := by rw [hg, zero_sub]
          calc z = (g 1)⁻¹ • (g 1 • z) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
            _ = (g 1)⁻¹ • -(g 0 • x + g 2 • B x) := by rw [h3]
            _ = (-(g 1)⁻¹ * g 0) • x + (-(g 1)⁻¹ * g 2) • B x := by
              simp only [smul_neg, smul_add, neg_add, smul_smul, neg_mul, neg_smul]
        rw [hz_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      rw [hg1, zero_smul, add_zero] at hg
      have h02 := Fintype.linearIndependent_iff.mp hxBx ![g 0, g 2]
        (by simpa [Fin.sum_univ_two] using hg)
      intro i; fin_cases i
      · exact h02 0
      · exact hg1
      · exact h02 1
    let b3 := spanBasis hli3
    have hb3 := spanBasis_coe hli3
    let g : StrongDual 𝕜 X := basisExtendDual b3 2
    have hgx : g x = 0 := by
      rw [show x = (b3 0 : X) by rw [hb3]; rfl]; simpa using basisExtendDual_basis b3 2 0
    have hgBx : g (B x) = 1 := by
      rw [show B x = (b3 2 : X) by rw [hb3]; rfl]; simpa using basisExtendDual_basis b3 2 2
    have hg : g ≠ 0 := fun hg0 ↦ by
      rw [hg0, zero_apply] at hgBx; exact zero_ne_one hgBx
    have hgAx : g (A x) = 0 := by rw [← hc, map_smul, hgx, smul_zero]
    let N : X →L[𝕜] X := rankOneOp x g
    have hN_mem : N ∈ rankOneNilpotents 𝕜 X :=
      (rankOneOp_mem_rankOneNilpotents_iff x g).mpr ⟨hx, hg, hgx⟩
    have hNBN : N * B * N = rankOneOp x g := by
      ext z; simp [N, rankOneOp_apply, hgBx]
    have hNAN : N * A * N = 0 := by
      ext z; simp [N, rankOneOp_apply, hgAx]
    have h0_mem : (0 : X →L[𝕜] X) ∈ rankOneNilpotents 𝕜 X :=
      hNAN ▸ (hiff N hN_mem).mpr (hNBN ▸ hN_mem)
    have h0_rk : IsRankOneOp (0 : X →L[𝕜] X) := h0_mem.1
    rw [isRankOneOp_def] at h0_rk; simp at h0_rk
  · have hxAx : LinearIndependent 𝕜 ![x, A x] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hAx
        refine Submodule.mem_span_singleton.mpr ⟨-(g 1)⁻¹ * g 0, ?_⟩
        have h3 : g 1 • A x = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg
        calc (-(g 1)⁻¹ * g 0) • x = (g 1)⁻¹ • -(g 0 • x) := by
              rw [smul_neg, smul_smul, neg_mul, neg_smul]
          _ = (g 1)⁻¹ • (g 1 • A x) := by rw [h3]
          _ = A x := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg; exact hg.resolve_right hx
      intro i; fin_cases i <;> assumption
    have hBx_not : B x ∉ Submodule.span 𝕜 (Set.range ![x, A x]) := by
      have heq : Set.range ![x, A x] = ({x, A x} : Set X) := by
        ext z; simp [or_comm]
      rwa [heq]
    have hli3' : LinearIndependent 𝕜 ![x, A x, B x] := linIndep3_of_notMem_span2' hxAx hBx_not
    have hli3 : LinearIndependent 𝕜 ![x, B x, A x] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      rw [show (![x, B x, A x] : Fin 3 → X) 2 = A x from rfl] at hg
      have hc := Fintype.linearIndependent_iff.mp hli3' ![g 0, g 2, g 1] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (![x, A x, B x] : Fin 3 → X) 2 = B x from rfl]
        calc g 0 • x + g 2 • A x + g 1 • B x = g 0 • x + g 1 • B x + g 2 • A x := by abel
          _ = 0 := hg)
      intro i; fin_cases i
      · exact hc 0
      · exact hc 2
      · exact hc 1
    let b3 := spanBasis hli3
    have hb3 := spanBasis_coe hli3
    let g : StrongDual 𝕜 X := basisExtendDual b3 2
    have hgx : g x = 0 := by
      rw [show x = (b3 0 : X) by rw [hb3]; rfl]; simpa using basisExtendDual_basis b3 2 0
    have hgBx : g (B x) = 0 := by
      rw [show B x = (b3 1 : X) by rw [hb3]; rfl]; simpa using basisExtendDual_basis b3 2 1
    have hgAx : g (A x) = 1 := by
      rw [show A x = (b3 2 : X) by rw [hb3]; rfl]; simpa using basisExtendDual_basis b3 2 2
    have hg : g ≠ 0 := fun hg0 ↦ by
      rw [hg0, zero_apply] at hgAx; exact zero_ne_one hgAx
    let N : X →L[𝕜] X := rankOneOp x g
    have hN_mem : N ∈ rankOneNilpotents 𝕜 X :=
      (rankOneOp_mem_rankOneNilpotents_iff x g).mpr ⟨hx, hg, hgx⟩
    have hNAN : N * A * N = rankOneOp x g := by
      ext z; simp [N, rankOneOp_apply, hgAx]
    have hNBN : N * B * N = 0 := by
      ext z; simp [N, rankOneOp_apply, hgBx]
    have h0_mem : (0 : X →L[𝕜] X) ∈ rankOneNilpotents 𝕜 X :=
      hNBN ▸ (hiff N hN_mem).mp (hNAN ▸ hN_mem)
    have h0_rk : IsRankOneOp (0 : X →L[𝕜] X) := h0_mem.1
    rw [isRankOneOp_def] at h0_rk; simp at h0_rk

/-- **Lemma 2.10**: on a real or complex Banach space $\mathcal{X}$ with
$\dim \mathcal{X} \ge 3$, two operators $A, B \in \mathcal{B}(\mathcal{X})$ satisfy
$B = u I + v A$ for some scalars $u, v \in \mathbb{F}$ with $v \ne 0$ if and only if
$N A N \in \mathcal{N}_1(\mathcal{X}) \iff N B N \in \mathcal{N}_1(\mathcal{X})$ for every
$N \in \mathcal{N}_1(\mathcal{X})$. -/
theorem lemma_N1 (hX : 3 ≤ Module.rank 𝕜 X) (A B : X →L[𝕜] X) :
    (∃ u v : 𝕜, v ≠ 0 ∧ B = u • ContinuousLinearMap.id 𝕜 X + v • A) ↔
      ∀ N ∈ rankOneNilpotents 𝕜 X,
        (N * A * N ∈ rankOneNilpotents 𝕜 X ↔ N * B * N ∈ rankOneNilpotents 𝕜 X) := by
  constructor
  · rintro ⟨u, v, hv, rfl⟩ N hN
    obtain ⟨x, g, hx, hg, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp N).mp hN.1
    have hgx : g x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x g).mp hN).2.2
    have hNAN : rankOneOp x g * A * rankOneOp x g = g (A x) • rankOneOp x g := by
      ext z; simp [mul_apply_eq_comp, rankOneOp_apply, smul_smul, mul_comm]
    have hNBN : rankOneOp x g * (u • ContinuousLinearMap.id 𝕜 X + v • A) * rankOneOp x g =
        (v * g (A x)) • rankOneOp x g := by
      ext z
      simp [mul_apply_eq_comp, rankOneOp_apply, hgx, smul_smul, mul_comm, mul_left_comm]
    rw [hNAN, hNBN]
    have hsmul_iff : ∀ c : 𝕜, c • rankOneOp x g ∈ rankOneNilpotents 𝕜 X ↔ c ≠ 0 := fun c ↦ by
      by_cases hc : c = 0
      · subst hc; rw [zero_smul]
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ absurd rfl h0⟩
        have hrk := h0.1; rw [isRankOneOp_def] at hrk; simp at hrk
      · refine ⟨fun _ ↦ hc, fun _ ↦ ?_⟩
        rw [show c • rankOneOp x g = rankOneOp (c • x) g by
            ext z; simp only [smul_apply, rankOneOp_apply]; exact smul_comm c (g z) x,
          rankOneOp_mem_rankOneNilpotents_iff]
        exact ⟨smul_ne_zero hc hx, hg, by simp [hgx]⟩
    rw [hsmul_iff (g (A x)), hsmul_iff (v * g (A x)), mul_ne_zero_iff, and_iff_right hv]
  · intro hiff
    have hspanB : ∀ x : X, B x ∈ Submodule.span 𝕜 ({x, A x} : Set X) :=
      forall_mem_span_of_nilp_iff hX hiff
    obtain ⟨u, v, hB_eq⟩ := exists_eq_smul_id_add_smul_clm_of_forall_mem_span hX hspanB
    by_cases hv : v = 0
    · subst hv
      rw [zero_smul, add_zero] at hB_eq
      have hspanA : ∀ x : X, A x ∈ Submodule.span 𝕜 ({x, B x} : Set X) :=
        forall_mem_span_of_nilp_iff hX fun N hN ↦ (hiff N hN).symm
      obtain ⟨u', v', hA_eq⟩ := exists_eq_smul_id_add_smul_clm_of_forall_mem_span hX hspanA
      refine ⟨u - (u' + v' * u), 1, one_ne_zero, ?_⟩
      rw [hB_eq, hA_eq, hB_eq]
      ext z
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, one_smul,
        sub_smul, add_smul, smul_smul]
      abel
    · exact ⟨u, v, hv, hB_eq⟩

/-- **Corollary 2.11**: for rank-one nilpotent operators
$M, K \in \mathcal{N}_1(\mathcal{X})$ on a real or complex Banach space $\mathcal{X}$ with
$\dim \mathcal{X} \ge 3$, $M$ and $K$ are linearly dependent if and only if
$N M N \in \mathcal{N}_1(\mathcal{X}) \iff N K N \in \mathcal{N}_1(\mathcal{X})$ for every
$N \in \mathcal{N}_1(\mathcal{X})$. -/
theorem corollary_cor1 (hX : 3 ≤ Module.rank 𝕜 X) {M K : X →L[𝕜] X}
    (hM : M ∈ rankOneNilpotents 𝕜 X) (hK : K ∈ rankOneNilpotents 𝕜 X) :
    ¬ LinearIndependent 𝕜 ![M, K] ↔
      ∀ N ∈ rankOneNilpotents 𝕜 X,
        (N * M * N ∈ rankOneNilpotents 𝕜 X ↔ N * K * N ∈ rankOneNilpotents 𝕜 X) := by
  rw [← lemma_N1 hX M K]
  have hM0 : M ≠ 0 := fun h0 ↦ by have hrk := hM.1; rw [isRankOneOp_def, h0] at hrk; simp at hrk
  constructor
  · intro hdep
    obtain ⟨v, hv_eq⟩ := exists_smul_of_not_linIndep2' hM0 hdep
    have hv : v ≠ 0 := fun hv0 ↦ by
      have hK0 : K = 0 := by simpa [hv0] using hv_eq
      have hrk := hK.1; rw [isRankOneOp_def, hK0] at hrk; simp at hrk
    exact ⟨0, v, hv, by simpa using hv_eq⟩
  · rintro ⟨u, v, hv, hK_eq⟩
    have hu : u = 0 := by
      by_contra hu0
      have hid : ContinuousLinearMap.id 𝕜 X = u⁻¹ • K + (-(u⁻¹ * v)) • M := by
        rw [hK_eq]
        ext z; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
        calc z = (u⁻¹ * u) • z := by rw [inv_mul_cancel₀ hu0, one_smul]
          _ = u⁻¹ • (u • z + v • M z) + (-(u⁻¹ * v)) • M z := by
              simp only [smul_add, smul_smul, neg_smul]; abel
      have hK1 : Module.rank 𝕜 (LinearMap.range (K : Module.End 𝕜 X)) = 1 :=
        Eq.mp (isRankOneOp_def K) hK.1
      have hM1 : Module.rank 𝕜 (LinearMap.range (M : Module.End 𝕜 X)) = 1 :=
        Eq.mp (isRankOneOp_def M) hM.1
      have hsup_le := Submodule.rank_add_le_rank_add_rank
        (LinearMap.range (K : Module.End 𝕜 X))
        (LinearMap.range (M : Module.End 𝕜 X))
      have hrk_le : Module.rank 𝕜 X ≤
          Module.rank 𝕜 (LinearMap.range (K : Module.End 𝕜 X)) +
            Module.rank 𝕜 (LinearMap.range (M : Module.End 𝕜 X)) := by
        have hsub : LinearMap.range ((ContinuousLinearMap.id 𝕜 X : X →L[𝕜] X) : Module.End 𝕜 X) ≤
            LinearMap.range (K : Module.End 𝕜 X) ⊔ LinearMap.range (M : Module.End 𝕜 X) := by
          rintro _ ⟨z, rfl⟩
          have hz := DFunLike.congr_fun hid z
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply] at hz
          rw [hz]
          exact Submodule.add_mem_sup
            (Submodule.smul_mem _ _ ⟨z, rfl⟩) (Submodule.smul_mem _ _ ⟨z, rfl⟩)
        have hid_rk : Module.rank 𝕜 X =
            Module.rank 𝕜
              (LinearMap.range ((ContinuousLinearMap.id 𝕜 X : X →L[𝕜] X) : Module.End 𝕜 X)) :=
          (LinearEquiv.ofTop _ (by simp [LinearMap.range_id])).rank_eq.symm
        exact hid_rk.trans_le ((Submodule.rank_mono hsub).trans hsup_le)
      rw [hK1, hM1] at hrk_le
      have h32 : (3 : Cardinal.{u_2}) ≤ 2 := hX.trans (hrk_le.trans_eq (by norm_num))
      norm_num at h32
    rw [hu, zero_smul, zero_add] at hK_eq
    intro hli
    have hc := Fintype.linearIndependent_iff.mp hli ![v, -1]
      (by simp [Fin.sum_univ_two, hK_eq]) 1
    simp at hc

private lemma exists_vec_dual_eq_zero_and_ne_zero {f g : StrongDual 𝕜 X}
    (hfg : LinearIndependent 𝕜 ![f, g]) : ∃ u : X, f u = 0 ∧ g u = 1 := by
  have hker_ne : LinearMap.ker (f : X →ₗ[𝕜] 𝕜) ≠ LinearMap.ker (g : X →ₗ[𝕜] 𝕜) := by
    intro hker
    have hf0 : f ≠ 0 := hfg.ne_zero 0
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, f x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf0 (ContinuousLinearMap.ext hall)
    let c : 𝕜 := g x₀ * (f x₀)⁻¹
    have hgeq : g = c • f := ContinuousLinearMap.ext fun z ↦ by
      have hmem : z - (f z * (f x₀)⁻¹) • x₀ ∈ LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := by
        rw [LinearMap.mem_ker]; change f (z - (f z * (f x₀)⁻¹) • x₀) = 0
        rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one, sub_self]
      rw [hker, LinearMap.mem_ker] at hmem
      change g (z - (f z * (f x₀)⁻¹) • x₀) = 0 at hmem
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
      rw [smul_apply, smul_eq_mul, hmem]; dsimp [c]; ring
    have hc := Fintype.linearIndependent_iff.mp hfg ![c, -1] (by
      rw [Fin.sum_univ_two]
      change c • f + (-1 : 𝕜) • g = 0
      rw [hgeq]
      ext z; simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]; ring) 1
    simp at hc
  have hex : ∃ u : X, f u = 0 ∧ g u ≠ 0 := by
    by_contra hall; push Not at hall
    apply hker_ne
    ext u; simp only [LinearMap.mem_ker]
    refine ⟨fun hfu ↦ by_contra fun hgu ↦ hgu (hall u hfu), fun hgu ↦ ?_⟩
    change g u = 0 at hgu
    by_contra hfu
    change f u ≠ 0 at hfu
    have hg0 : g = 0 := ContinuousLinearMap.ext fun z ↦ by
      have hmem : z - (f z * (f u)⁻¹) • u ∈ LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := by
        rw [LinearMap.mem_ker]; change f (z - (f z * (f u)⁻¹) • u) = 0
        rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfu, mul_one, sub_self]
      have hgu' : g (z - (f z * (f u)⁻¹) • u) = 0 := by
        by_contra hne
        exact hne (hall (z - (f z * (f u)⁻¹) • u) hmem)
      rw [map_sub, map_smul, smul_eq_mul, hgu, mul_zero, sub_zero] at hgu'
      exact hgu'
    exact hfg.ne_zero 1 hg0
  obtain ⟨u₀, hfu₀, hgu₀⟩ := hex
  exact ⟨(g u₀)⁻¹ • u₀, by simp [hfu₀], by simp [inv_mul_cancel₀ hgu₀]⟩

private lemma exists_nonzero_inter_ker_dual (hX : 3 ≤ Module.rank 𝕜 X)
    (f g : StrongDual 𝕜 X) : ∃ u : X, u ≠ 0 ∧ f u = 0 ∧ g u = 0 := by
  let Φ : X →ₗ[𝕜] (Fin 2 → 𝕜) :=
    { toFun := fun x ↦ ![f x, g x]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  by_contra hall; push Not at hall
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    by_contra hu0
    exact hall u hu0 (by simpa [Φ] using congrFun hu 0) (by simpa [Φ] using congrFun hu 1)
  have hfull := LinearMap.lift_rank_range_add_rank_ker Φ
  rw [hker, rank_bot, Cardinal.lift_zero, add_zero] at hfull
  have hle : Cardinal.lift.{u_1} (Module.rank 𝕜 X) ≤
      Cardinal.lift.{u_2} (Module.rank 𝕜 (Fin 2 → 𝕜)) := by
    rw [← hfull]
    exact Cardinal.lift_le.mpr (Submodule.rank_le _)
  have h2 : Cardinal.lift.{u_2} (Module.rank 𝕜 (Fin 2 → 𝕜)) =
      Cardinal.lift.{u_1} (2 : Cardinal.{u_2}) := by simp
  rw [h2, Cardinal.lift_le] at hle
  have h32 : (3 : Cardinal) ≤ 2 := hX.trans hle
  norm_num at h32

/-- **Proposition 2.12**: for linearly independent rank-one nilpotent
operators $M, N \in \mathcal{N}_1(\mathcal{X})$ on a real or complex Banach space $\mathcal{X}$
with $\dim \mathcal{X} \ge 3$, $M \sim N$ (`RankOneAdj M N`) if and only if there exists
$B \in \mathcal{N}_1(\mathcal{X})$ linearly independent from both $M$ and $N$ such that
$MTM \notin \mathcal{N}_1(\mathcal{X})$ and $NTN \notin \mathcal{N}_1(\mathcal{X})$ imply
$BTB \notin \mathcal{N}_1(\mathcal{X})$ for every $T \in \mathcal{B}(\mathcal{X})$. -/
theorem proposition_sim (hX : 3 ≤ Module.rank 𝕜 X) {M N : X →L[𝕜] X}
    (hM : M ∈ rankOneNilpotents 𝕜 X) (hN : N ∈ rankOneNilpotents 𝕜 X)
    (hli : LinearIndependent 𝕜 ![M, N]) :
    RankOneAdj M N ↔
      ∃ B ∈ rankOneNilpotents 𝕜 X,
        LinearIndependent 𝕜 ![M, B] ∧ LinearIndependent 𝕜 ![N, B] ∧
        ∀ T : X →L[𝕜] X,
          M * T * M ∉ rankOneNilpotents 𝕜 X →
          N * T * N ∉ rankOneNilpotents 𝕜 X →
          B * T * B ∉ rankOneNilpotents 𝕜 X := by
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp M).mp hM.1
  obtain ⟨y, g, hy, hg, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp N).mp hN.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hM).2.2
  have hgy : g y = 0 := ((rankOneOp_mem_rankOneNilpotents_iff y g).mp hN).2.2
  have hnot_nilp_iff : ∀ (u : X) (φ : StrongDual 𝕜 X) (hu : u ≠ 0) (hφ : φ ≠ 0)
      (hφu : φ u = 0) (T : X →L[𝕜] X),
      rankOneOp u φ * T * rankOneOp u φ ∉ rankOneNilpotents 𝕜 X ↔ φ (T u) = 0 := by
    intro u φ hu hφ hφu T
    have heq : rankOneOp u φ * T * rankOneOp u φ = φ (T u) • rankOneOp u φ := by
      ext z; simp [mul_apply_eq_comp, rankOneOp_apply, smul_smul, mul_comm]
    rw [heq]
    by_cases h0 : φ (T u) = 0
    · rw [h0, zero_smul]
      refine ⟨fun _ ↦ rfl, fun _ hmem ↦ ?_⟩
      have hrk := hmem.1; rw [isRankOneOp_def] at hrk; simp at hrk
    · refine ⟨fun hnot ↦ absurd ?_ hnot, fun h1 ↦ absurd h1 h0⟩
      rw [show φ (T u) • rankOneOp u φ = rankOneOp (φ (T u) • u) φ by
          ext z; simp only [smul_apply, rankOneOp_apply]; exact smul_comm (φ (T u)) (φ z) u,
        rankOneOp_mem_rankOneNilpotents_iff]
      exact ⟨smul_ne_zero h0 hu, hφ, by simp [hφu]⟩
  constructor
  · intro hadj
    rw [rankOneAdj_rankOneOp_iff hx hf hy hg] at hadj
    rcases hadj with hdep_xy | hdep_fg
    · obtain ⟨c, rfl⟩ := exists_smul_of_not_linIndep2' hx hdep_xy
      have hc : c ≠ 0 := fun hc0 ↦ hy (by simp [hc0])
      let g' : StrongDual 𝕜 X := c • g
      have hN_eq : rankOneOp (c • x) g = rankOneOp x g' := by
        ext z; simp only [g', rankOneOp_apply, smul_apply, smul_eq_mul]
        rw [smul_smul, mul_comm, ← smul_smul]
      have hg' : g' ≠ 0 := smul_ne_zero hc hg
      have hg'x : g' x = 0 := by
        have h1 : c * g x = 0 := by simpa [smul_eq_mul] using hgy
        have hgx0 : g x = 0 := (mul_eq_zero.mp h1).resolve_left hc
        simp [g', hgx0]
      have hfg'_li : LinearIndependent 𝕜 ![f, g'] := by
        refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
        rw [Fin.sum_univ_two] at ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
        have hcomb : a 0 • rankOneOp x f + a 1 • rankOneOp (c • x) g = 0 := by
          rw [hN_eq]; ext z
          have hza := DFunLike.congr_fun ha z
          simp only [add_apply, smul_apply, zero_apply] at hza
          simp only [add_apply, smul_apply, zero_apply, rankOneOp_apply]
          simp only [smul_eq_mul] at hza
          rw [smul_smul, smul_smul, ← add_smul, hza, zero_smul]
        have h01 := Fintype.linearIndependent_iff.mp hli ![a 0, a 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        intro i; fin_cases i
        · exact h01 0
        · exact h01 1
      let B : X →L[𝕜] X := rankOneOp x (f + g')
      have hfg'_ne : f + g' ≠ 0 := fun h0 ↦ by
        have h1 := Fintype.linearIndependent_iff.mp hfg'_li ![1, 1]
          (by simpa [Fin.sum_univ_two] using h0) 0
        simp at h1
      have hB_mem : B ∈ rankOneNilpotents 𝕜 X :=
        (rankOneOp_mem_rankOneNilpotents_iff x (f + g')).mpr ⟨hx, hfg'_ne, by simp [hfx, hg'x]⟩
      have hB_eq : B = rankOneOp x f + rankOneOp (c • x) g := by
        rw [hN_eq]; ext z; simp [B, rankOneOp_apply, add_smul]
      refine ⟨B, hB_mem, ?_, ?_, fun T hMT hNT ↦ ?_⟩
      · refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
        rw [Fin.sum_univ_two] at ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hB_eq] at ha
        have hcomb : (a 0 + a 1) • rankOneOp x f + a 1 • rankOneOp (c • x) g = 0 := by
          calc (a 0 + a 1) • rankOneOp x f + a 1 • rankOneOp (c • x) g
              = a 0 • rankOneOp x f + a 1 • (rankOneOp x f + rankOneOp (c • x) g) := by
                simp only [add_smul, smul_add]; abel
            _ = 0 := ha
        have h01 := Fintype.linearIndependent_iff.mp hli ![a 0 + a 1, a 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        have ha1 : a 1 = 0 := h01 1
        have ha0 : a 0 = 0 := by have h0 := h01 0; simpa [ha1] using h0
        intro i; fin_cases i <;> assumption
      · refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
        rw [Fin.sum_univ_two] at ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hB_eq] at ha
        have hcomb : a 1 • rankOneOp x f + (a 0 + a 1) • rankOneOp (c • x) g = 0 := by
          calc a 1 • rankOneOp x f + (a 0 + a 1) • rankOneOp (c • x) g
              = a 0 • rankOneOp (c • x) g + a 1 • (rankOneOp x f + rankOneOp (c • x) g) := by
                simp only [add_smul, smul_add]; abel
            _ = 0 := ha
        have h01 := Fintype.linearIndependent_iff.mp hli ![a 1, a 0 + a 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        have ha1 : a 1 = 0 := h01 0
        have ha0 : a 0 = 0 := by have h0 := h01 1; simpa [ha1] using h0
        intro i; fin_cases i <;> assumption
      · have hfxT : f (T x) = 0 := (hnot_nilp_iff x f hx hf hfx T).mp hMT
        have hNT' : rankOneOp x g' * T * rankOneOp x g' ∉ rankOneNilpotents 𝕜 X := by
          rwa [← hN_eq]
        have hg'xT : g' (T x) = 0 := (hnot_nilp_iff x g' hx hg' hg'x T).mp hNT'
        rw [hnot_nilp_iff x (f + g') hx hfg'_ne (by simp [hfx, hg'x]) T]
        simp [hfxT, hg'xT]
    · obtain ⟨c, rfl⟩ := exists_smul_of_not_linIndep2' hf hdep_fg
      have hc : c ≠ 0 := fun hc0 ↦ hg (by simp [hc0])
      let y' : X := c • y
      have hN_eq : rankOneOp y (c • f) = rankOneOp y' f := by
        ext z; simp only [y', rankOneOp_apply, smul_apply, smul_eq_mul]
        rw [smul_smul, mul_comm, ← smul_smul]
      have hy' : y' ≠ 0 := smul_ne_zero hc hy
      have hfy' : f y' = 0 := by
        have h1 : c * f y = 0 := by simpa [smul_eq_mul] using hgy
        have hfy0 : f y = 0 := (mul_eq_zero.mp h1).resolve_left hc
        simp [y', hfy0]
      have hxy'_li : LinearIndependent 𝕜 ![x, y'] := by
        refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
        rw [Fin.sum_univ_two] at ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
        have hcomb : a 0 • rankOneOp x f + a 1 • rankOneOp y (c • f) = 0 := by
          rw [hN_eq]; ext z
          simp only [add_apply, smul_apply, zero_apply, rankOneOp_apply]
          simp only [smul_smul]
          rw [show a 0 * f z = f z * a 0 by ring, mul_comm (a 1) (f z),
            ← smul_smul, ← smul_smul, ← smul_add]
          change f z • (a 0 • x + a 1 • y') = 0
          rw [ha, smul_zero]
        have h01 := Fintype.linearIndependent_iff.mp hli ![a 0, a 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        intro i; fin_cases i
        · exact h01 0
        · exact h01 1
      let B : X →L[𝕜] X := rankOneOp (x + y') f
      have hxy'_ne : x + y' ≠ 0 := fun h0 ↦ by
        have h1 := Fintype.linearIndependent_iff.mp hxy'_li ![1, 1]
          (by simpa [Fin.sum_univ_two] using h0) 0
        simp at h1
      have hB_mem : B ∈ rankOneNilpotents 𝕜 X :=
        (rankOneOp_mem_rankOneNilpotents_iff (x + y') f).mpr ⟨hxy'_ne, hf, by simp [hfx, hfy']⟩
      have hB_eq : B = rankOneOp x f + rankOneOp y (c • f) := by
        rw [hN_eq]; ext z; simp [B, rankOneOp_apply, smul_add]
      refine ⟨B, hB_mem, ?_, ?_, fun T hMT hNT ↦ ?_⟩
      · refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
        rw [Fin.sum_univ_two] at ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hB_eq] at ha
        have hcomb : (a 0 + a 1) • rankOneOp x f + a 1 • rankOneOp y (c • f) = 0 := by
          calc (a 0 + a 1) • rankOneOp x f + a 1 • rankOneOp y (c • f)
              = a 0 • rankOneOp x f + a 1 • (rankOneOp x f + rankOneOp y (c • f)) := by
                simp only [add_smul, smul_add]; abel
            _ = 0 := ha
        have h01 := Fintype.linearIndependent_iff.mp hli ![a 0 + a 1, a 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        have ha1 : a 1 = 0 := h01 1
        have ha0 : a 0 = 0 := by have h0 := h01 0; simpa [ha1] using h0
        intro i; fin_cases i <;> assumption
      · refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
        rw [Fin.sum_univ_two] at ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hB_eq] at ha
        have hcomb : a 1 • rankOneOp x f + (a 0 + a 1) • rankOneOp y (c • f) = 0 := by
          calc a 1 • rankOneOp x f + (a 0 + a 1) • rankOneOp y (c • f)
              = a 0 • rankOneOp y (c • f) + a 1 • (rankOneOp x f + rankOneOp y (c • f)) := by
                simp only [add_smul, smul_add]; abel
            _ = 0 := ha
        have h01 := Fintype.linearIndependent_iff.mp hli ![a 1, a 0 + a 1]
          (by simpa [Fin.sum_univ_two] using hcomb)
        have ha1 : a 1 = 0 := h01 0
        have ha0 : a 0 = 0 := by have h0 := h01 1; simpa [ha1] using h0
        intro i; fin_cases i <;> assumption
      · have hfxT : f (T x) = 0 := (hnot_nilp_iff x f hx hf hfx T).mp hMT
        have hNT' : rankOneOp y' f * T * rankOneOp y' f ∉ rankOneNilpotents 𝕜 X := by
          rwa [← hN_eq]
        have hfy'T : f (T y') = 0 := (hnot_nilp_iff y' f hy' hf hfy' T).mp hNT'
        rw [hnot_nilp_iff (x + y') f hxy'_ne hf (by simp [hfx, hfy']) T]
        simp [map_add, hfxT, hfy'T]
  · intro hex
    by_contra hnot_adj
    rw [rankOneAdj_rankOneOp_iff hx hf hy hg, not_or, not_not, not_not] at hnot_adj
    obtain ⟨hxy_li, hfg_li⟩ := hnot_adj
    obtain ⟨B, hB_mem, hMB_li, hNB_li, hB_prop⟩ := hex
    obtain ⟨z, h, hz, hh, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp B).mp hB_mem.1
    have hhz : h z = 0 := ((rankOneOp_mem_rankOneNilpotents_iff z h).mp hB_mem).2.2
    suffices hT_ex : ∃ T : X →L[𝕜] X, f (T x) = 0 ∧ g (T y) = 0 ∧ h (T z) ≠ 0 by
      obtain ⟨T, hfxT, hgyT, hhzT⟩ := hT_ex
      have hMT : rankOneOp x f * T * rankOneOp x f ∉ rankOneNilpotents 𝕜 X :=
        (hnot_nilp_iff x f hx hf hfx T).mpr hfxT
      have hNT : rankOneOp y g * T * rankOneOp y g ∉ rankOneNilpotents 𝕜 X :=
        (hnot_nilp_iff y g hy hg hgy T).mpr hgyT
      have hBT : rankOneOp z h * T * rankOneOp z h ∉ rankOneNilpotents 𝕜 X :=
        hB_prop T hMT hNT
      exact hhzT ((hnot_nilp_iff z h hz hh hhz T).mp hBT)
    by_cases hxyz : LinearIndependent 𝕜 ![x, y, z]
    · obtain ⟨x₀, _, hfx₀, hgx₀⟩ := exists_nonzero_inter_ker_dual hX f g
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : X, h z₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hh (ContinuousLinearMap.ext hall)
      let Y3 : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![x, y, z])
      let b3 : Module.Basis (Fin 3) 𝕜 Y3 := spanBasis hxyz
      have hb3 : ∀ i : Fin 3, (b3 i : X) = ![x, y, z] i := spanBasis_coe hxyz
      let φ : Fin 3 → StrongDual 𝕜 X := fun i ↦ basisExtendDual b3 i
      let T : X →L[𝕜] X :=
        rankOneOp x₀ (φ 0) + rankOneOp x₀ (φ 1) + rankOneOp z₀ (φ 2)
      have hφ_b : ∀ i j : Fin 3, φ i (![x, y, z] j) = if i = j then 1 else 0 := fun i j ↦ by
        rw [← hb3 j]; exact basisExtendDual_basis b3 i j
      refine ⟨T, ?_, ?_, ?_⟩
      · have hTx : T x = x₀ := by
          have h0 := hφ_b 0 0; have h1 := hφ_b 1 0; have h2 := hφ_b 2 0
          simp only [Matrix.cons_val_zero, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
          simp [T, rankOneOp_apply, h0, h1, h2]
        rw [hTx, hfx₀]
      · have hTy : T y = x₀ := by
          have h0 := hφ_b 0 1; have h1 := hφ_b 1 1; have h2 := hφ_b 2 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte,
            Fin.reduceEq] at h0 h1 h2
          simp [T, rankOneOp_apply, h0, h1, h2]
        rw [hTy, hgx₀]
      · have hTz : T z = z₀ := by
          have hz2 : ![x, y, z] 2 = z := by simp
          have h0 : φ 0 z = 0 := by simpa [hz2] using hφ_b 0 2
          have h1 : φ 1 z = 0 := by simpa [hz2] using hφ_b 1 2
          have h2 : φ 2 z = 1 := by simpa [hz2] using hφ_b 2 2
          simp [T, rankOneOp_apply, h0, h1, h2]
        rw [hTz]; exact hz₀
    · obtain ⟨β, γ, hz_eq⟩ := exists_comb_of_linIndep2_not_linIndep3' hxy_li hxyz
      let Y2 : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![x, y])
      let b2 : Module.Basis (Fin 2) 𝕜 Y2 := spanBasis hxy_li
      have hb2 : ∀ i : Fin 2, (b2 i : X) = ![x, y] i := spanBasis_coe hxy_li
      let fx : StrongDual 𝕜 X := basisExtendDual b2 0
      let fy : StrongDual 𝕜 X := basisExtendDual b2 1
      have hfx_x : fx x = 1 := by
        rw [show x = (b2 0 : X) by simp [hb2]]; simpa using basisExtendDual_basis b2 0 0
      have hfx_y : fx y = 0 := by
        rw [show y = (b2 1 : X) by simp [hb2]]; simpa using basisExtendDual_basis b2 0 1
      have hfy_x : fy x = 0 := by
        rw [show x = (b2 0 : X) by simp [hb2]]; simpa using basisExtendDual_basis b2 1 0
      have hfy_y : fy y = 1 := by
        rw [show y = (b2 1 : X) by simp [hb2]]; simpa using basisExtendDual_basis b2 1 1
      by_cases hfgh : LinearIndependent 𝕜 ![f, g, h]
      · have hfh : LinearIndependent 𝕜 ![f, h] := by
          refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
          rw [Fin.sum_univ_two] at ha
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
          have hc := Fintype.linearIndependent_iff.mp hfgh ![a 0, 0, a 1] (by
            rw [Fin.sum_univ_three]
            change a 0 • f + (0 : 𝕜) • g + a 1 • h = 0
            rw [zero_smul 𝕜 g, add_zero]
            exact ha)
          intro i; fin_cases i
          · exact hc 0
          · exact hc 2
        have hgh : LinearIndependent 𝕜 ![g, h] := by
          refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
          rw [Fin.sum_univ_two] at ha
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
          have hc := Fintype.linearIndependent_iff.mp hfgh ![0, a 0, a 1] (by
            rw [Fin.sum_univ_three]
            change (0 : 𝕜) • f + a 0 • g + a 1 • h = 0
            rw [zero_smul 𝕜 f, zero_add]
            exact ha)
          intro i; fin_cases i
          · exact hc 1
          · exact hc 2
        obtain ⟨u₀, hfu₀, hhu₀⟩ := exists_vec_dual_eq_zero_and_ne_zero hfh
        obtain ⟨v₀, hgv₀, hhv₀⟩ := exists_vec_dual_eq_zero_and_ne_zero hgh
        let x₀ : X := star γ • u₀
        let y₀ : X := star β • v₀
        let T : X →L[𝕜] X := rankOneOp x₀ fx + rankOneOp y₀ fy
        have hTx : T x = x₀ := by simp [T, rankOneOp_apply, hfx_x, hfy_x]
        have hTy : T y = y₀ := by simp [T, rankOneOp_apply, hfx_y, hfy_y]
        refine ⟨T, ?_, ?_, ?_⟩
        · simp [hTx, x₀, hfu₀]
        · simp [hTy, y₀, hgv₀]
        · have hTz : T z = β • y₀ + γ • x₀ := by
            rw [hz_eq, map_add, map_smul, map_smul, hTy, hTx]
          rw [hTz, map_add, map_smul, map_smul]
          simp only [x₀, map_smul, hhu₀, hhv₀, smul_eq_mul, mul_one]
          intro hsum
          have hβ0 : β = 0 := by
            have hre := congrArg RCLike.re hsum
            simp only [map_add, RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im,
              map_zero, mul_neg, sub_neg_eq_add] at hre
            have hre_sq : RCLike.re β * RCLike.re β = 0 := by
              linarith [mul_self_nonneg (RCLike.re β), mul_self_nonneg (RCLike.im β),
                mul_self_nonneg (RCLike.re γ), mul_self_nonneg (RCLike.im γ)]
            have him_sq : RCLike.im β * RCLike.im β = 0 := by
              linarith [mul_self_nonneg (RCLike.re β), mul_self_nonneg (RCLike.im β),
                mul_self_nonneg (RCLike.re γ), mul_self_nonneg (RCLike.im γ)]
            apply RCLike.ext <;> simp only [map_zero]
            · exact mul_self_eq_zero.mp hre_sq
            · exact mul_self_eq_zero.mp him_sq
          have hγ0 : γ = 0 := by
            rw [hβ0, star_zero, mul_zero, zero_add] at hsum
            have hre := congrArg RCLike.re hsum
            simp only [RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im,
              map_zero, mul_neg, sub_neg_eq_add] at hre
            have hre_sq : RCLike.re γ * RCLike.re γ = 0 := by
              linarith [mul_self_nonneg (RCLike.re γ), mul_self_nonneg (RCLike.im γ)]
            have him_sq : RCLike.im γ * RCLike.im γ = 0 := by
              linarith [mul_self_nonneg (RCLike.re γ), mul_self_nonneg (RCLike.im γ)]
            apply RCLike.ext <;> simp only [map_zero]
            · exact mul_self_eq_zero.mp hre_sq
            · exact mul_self_eq_zero.mp him_sq
          exact hz (by simp [hz_eq, hβ0, hγ0])
      · obtain ⟨μ, ν, hh_eq⟩ := exists_comb_of_linIndep2_not_linIndep3' hfg_li hfgh
        have hnot_both : ¬ (γ * μ = 0 ∧ β * ν = 0) := by
          rintro ⟨hγμ, hβν⟩
          rcases mul_eq_zero.mp hγμ with hγ0 | hμ0
          · rcases mul_eq_zero.mp hβν with hβ0 | hν0
            · exact hz (by simp [hz_eq, hβ0, hγ0])
            · have hB_eq : rankOneOp z h = (β * μ) • rankOneOp y g := by
                ext w
                simp [hz_eq, hh_eq, hγ0, hν0, rankOneOp_apply, smul_smul, mul_comm, mul_assoc]
              have hc := Fintype.linearIndependent_iff.mp hNB_li ![β * μ, -1]
                (by simp [Fin.sum_univ_two, hB_eq]) 1
              simp at hc
          · rcases mul_eq_zero.mp hβν with hβ0 | hν0
            · have hB_eq : rankOneOp z h = (γ * ν) • rankOneOp x f := by
                ext w
                simp [hz_eq, hh_eq, hβ0, hμ0, rankOneOp_apply, smul_smul, mul_comm, mul_assoc]
              have hc := Fintype.linearIndependent_iff.mp hMB_li ![γ * ν, -1]
                (by simp [Fin.sum_univ_two, hB_eq]) 1
              simp at hc
            · exact hh (by rw [hh_eq, hμ0, hν0, zero_smul 𝕜 g, zero_smul 𝕜 f, add_zero])
        obtain ⟨u₀, hfu₀, hgu₀⟩ := exists_vec_dual_eq_zero_and_ne_zero hfg_li
        have hgf_li : LinearIndependent 𝕜 ![g, f] := by
          refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
          rw [Fin.sum_univ_two] at ha
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
          have hc := Fintype.linearIndependent_iff.mp hfg_li ![a 1, a 0] (by
            rw [Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [add_comm] at ha; exact ha)
          intro i; fin_cases i
          · exact hc 1
          · exact hc 0
        obtain ⟨v₀, hgv₀, hfv₀⟩ := exists_vec_dual_eq_zero_and_ne_zero hgf_li
        let x₀ : X := star (γ * μ) • u₀
        let y₀ : X := star (β * ν) • v₀
        let T : X →L[𝕜] X := rankOneOp x₀ fx + rankOneOp y₀ fy
        have hTx : T x = x₀ := by simp [T, rankOneOp_apply, hfx_x, hfy_x]
        have hTy : T y = y₀ := by simp [T, rankOneOp_apply, hfx_y, hfy_y]
        refine ⟨T, ?_, ?_, ?_⟩
        · simp [hTx, x₀, hfu₀]
        · simp [hTy, y₀, hgv₀]
        · have hTz : T z = β • y₀ + γ • x₀ := by
            rw [hz_eq, map_add, map_smul, map_smul, hTy, hTx]
          rw [hTz, hh_eq]
          simp only [add_apply, smul_apply, map_add, map_smul, x₀, y₀, hfu₀, hgu₀, hfv₀, hgv₀,
            smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
          have hsimp : β * (star (β * ν) * ν) + γ * (star (γ * μ) * μ) =
              (γ * μ) * star (γ * μ) + (β * ν) * star (β * ν) := by ring
          rw [hsimp]
          intro hsum
          apply hnot_both
          generalize hw₁ : γ * μ = w₁, hw₂ : β * ν = w₂ at hsum
          have h1 : w₁ = 0 := by
            have hre := congrArg RCLike.re hsum
            simp only [map_add, RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im,
              map_zero, mul_neg, sub_neg_eq_add] at hre
            have hre_sq : RCLike.re w₁ * RCLike.re w₁ = 0 := by
              linarith [mul_self_nonneg (RCLike.re w₁), mul_self_nonneg (RCLike.im w₁),
                mul_self_nonneg (RCLike.re w₂), mul_self_nonneg (RCLike.im w₂)]
            have him_sq : RCLike.im w₁ * RCLike.im w₁ = 0 := by
              linarith [mul_self_nonneg (RCLike.re w₁), mul_self_nonneg (RCLike.im w₁),
                mul_self_nonneg (RCLike.re w₂), mul_self_nonneg (RCLike.im w₂)]
            apply RCLike.ext <;> simp only [map_zero]
            · exact mul_self_eq_zero.mp hre_sq
            · exact mul_self_eq_zero.mp him_sq
          have h2 : w₂ = 0 := by
            rw [h1, zero_mul, zero_add] at hsum
            have hre := congrArg RCLike.re hsum
            simp only [RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im,
              map_zero, mul_neg, sub_neg_eq_add] at hre
            have hre_sq : RCLike.re w₂ * RCLike.re w₂ = 0 := by
              linarith [mul_self_nonneg (RCLike.re w₂), mul_self_nonneg (RCLike.im w₂)]
            have him_sq : RCLike.im w₂ * RCLike.im w₂ = 0 := by
              linarith [mul_self_nonneg (RCLike.re w₂), mul_self_nonneg (RCLike.im w₂)]
            apply RCLike.ext <;> simp only [map_zero]
            · exact mul_self_eq_zero.mp hre_sq
            · exact mul_self_eq_zero.mp him_sq
          exact ⟨h1, h2⟩

end LemmaN1AndSim

end Papers.arxiv_2402_19130
