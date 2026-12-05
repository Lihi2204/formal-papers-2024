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
# Triple Jordan Product Preserver Lemmas (Lemmas 2.7–2.10, Corollary 2.11, Proposition 2.12)

Characterization of the zero operator (`lem:0`), rank-one operators (`rk1`), nonzero scalar
multiples of rank-one idempotents (`lem:p1`), affine pencils $u I + v A$ (`lem:N1`), linear
dependence of rank-one nilpotents (`cor1`), and rank-one nilpotent adjacency (`prop:sim`) via the
ascent and descent of triple Jordan products $ABA$ and $BAB$, corresponding to Section 2
(Lemmas 2.7–2.10, Corollary 2.11, Proposition 2.12) of Hosseinzadeh and Petek (`arXiv:2402.19130`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_19130.lemma_0`:
  Lemma 2.7, characterization of $A = 0$ via $\alpha(ATA) = \alpha(TAT) = 1$ or
  $\delta(ATA) = \delta(TAT) = 1$ for all $T \in \mathcal{B}(\mathcal{X})$.
- `Papers.arxiv_2402_19130.lemma_rk1`:
  Lemma 2.8, characterization of rank-one operators $A \ne 0$ via
  $\alpha(ATA), \alpha(TAT) \in \{1, 2\}$ or $\delta(ATA), \delta(TAT) \in \{1, 2\}$ for all $T$.
- `Papers.arxiv_2402_19130.lemma_p1`:
  Lemma 2.9, characterization of $A \in \mathbb{F}\mathcal{P}_1$ among rank-one
  operators via $\alpha(ATA) = 1$ or $\delta(ATA) = 1$ for all $T \in \mathcal{B}(\mathcal{X})$.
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
- Section 2, Lemma 2.7: `lemma_0`.
- Section 2, Lemma 2.8: `lemma_rk1`.
- Section 2, Lemma 2.9: `lemma_p1`.
- Section 2, Lemma 2.10: `lemma_N1`.
- Section 2, Corollary 2.11: `corollary_cor1`.
- Section 2, Proposition 2.12: `proposition_sim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19130

section AlgebraicHelper

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_smul_of_not_linIndep2 {u v : X} (hu : u ≠ 0)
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

private lemma exists_comb_of_linIndep2_not_linIndep3 {u v w : X}
    (huv : LinearIndependent 𝕜 ![u, v]) (hdep : ¬ LinearIndependent 𝕜 ![u, v, w]) :
    ∃ a b : 𝕜, w = a • v + b • u := by
  by_contra hnone; push Not at hnone
  refine hdep (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_)
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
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

private lemma exists_linIndep2_of_not_scalar (hX : 3 ≤ Module.rank 𝕜 X)
    {A : X →L[𝕜] X} (hnot_scalar : ∀ c : 𝕜, A ≠ c • (1 : X →L[𝕜] X)) :
    ∃ x : X, LinearIndependent 𝕜 ![x, A x] := by
  by_contra hall; push Not at hall
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hcol : ∀ x : X, ∃ c : 𝕜, A x = c • x := fun x ↦ by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · exact exists_smul_of_not_linIndep2 hx (hall x)
  obtain ⟨c₀, hc₀⟩ := hcol x₀
  refine hnot_scalar c₀ (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [smul_apply, one_apply_eq_self]
  by_cases hy : y = 0
  · simp [hy]
  · obtain ⟨cy, hcy⟩ := hcol y
    by_cases hxy : LinearIndependent 𝕜 ![x₀, y]
    · obtain ⟨cxy, hcxy⟩ := hcol (x₀ + y)
      have heq : (cxy - c₀) • x₀ + (cxy - cy) • y = 0 := by
        have h1 : A (x₀ + y) = A x₀ + A y := map_add A x₀ y
        rw [hcxy, hc₀, hcy, smul_add] at h1
        calc (cxy - c₀) • x₀ + (cxy - cy) • y
            = (cxy • x₀ + cxy • y) - (c₀ • x₀ + cy • y) := by simp only [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr h1
      have hc := Fintype.linearIndependent_iff.mp hxy ![cxy - c₀, cxy - cy]
        (by simpa [Fin.sum_univ_two] using heq)
      have h0 : cxy - c₀ = 0 := hc 0
      have h1 : cxy - cy = 0 := hc 1
      rw [hcy, ← sub_eq_zero.mp h1, sub_eq_zero.mp h0]
    · obtain ⟨t, ht⟩ := exists_smul_of_not_linIndep2 hx₀ hxy
      rw [ht, map_smul, hc₀, smul_comm]

private lemma linIndep3_of_notMem_span2 {u v y : X} (huv : LinearIndependent 𝕜 ![u, v])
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

private lemma exists_notMem_span_range_fin2 (hX : 3 ≤ Module.rank 𝕜 X) (u v : X) :
    ∃ y : X, y ∉ Submodule.span 𝕜 (Set.range ![u, v]) := by
  by_contra hall; push Not at hall
  have htop : Submodule.span 𝕜 (Set.range ![u, v]) = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
  have hlift : Cardinal.lift.{0} (Module.rank 𝕜 X) ≤ 2 := by
    calc Cardinal.lift.{0} (Module.rank 𝕜 X)
        = Cardinal.lift.{0} (Module.rank 𝕜 (⊤ : Submodule 𝕜 X)) := by rw [rank_top]
      _ = Cardinal.lift.{0} (Module.rank 𝕜 (Submodule.span 𝕜 (Set.range ![u, v]))) := by rw [htop]
      _ ≤ Cardinal.lift.{0} (Cardinal.mk (Set.range ![u, v])) :=
            Cardinal.lift_le.mpr (rank_span_le _)
      _ ≤ Cardinal.lift (Cardinal.mk (Fin 2)) := Cardinal.mk_range_le_lift
      _ = 2 := by simp
  have h32 : Cardinal.lift.{0} (3 : Cardinal) ≤ 2 :=
    (Cardinal.lift_le.mpr hX).trans hlift
  simp at h32
  norm_num at h32

private lemma exists_sq_eq_add_of_forall_not_linIndep3 (hX : 3 ≤ Module.rank 𝕜 X)
    {A : X →L[𝕜] X} (hdep : ∀ x : X, ¬ LinearIndependent 𝕜 ![x, A x, A (A x)]) :
    ∃ a b : 𝕜, A ^ 2 = a • A + b • (1 : X →L[𝕜] X) := by
  by_cases hsc : ∃ c : 𝕜, A = c • (1 : X →L[𝕜] X)
  · obtain ⟨c, rfl⟩ := hsc
    refine ⟨c, 0, ContinuousLinearMap.ext fun y ↦ ?_⟩
    simp [sq, smul_smul]
  · push Not at hsc
    obtain ⟨x₀, hx₀⟩ := exists_linIndep2_of_not_scalar hX hsc
    obtain ⟨a, b, hAAx₀⟩ := exists_comb_of_linIndep2_not_linIndep3 hx₀ (hdep x₀)
    have hquad_outside : ∀ y : X, y ∉ Submodule.span 𝕜 (Set.range ![x₀, A x₀]) →
        A (A y) = a • A y + b • y := by
      intro y hy
      have hli3 : LinearIndependent 𝕜 ![x₀, A x₀, y] := linIndep3_of_notMem_span2 hx₀ hy
      have hcoord : ∀ v : X, v ∈ Submodule.span 𝕜 (Set.range ![x₀, A x₀, y]) →
          ∃ p q r : 𝕜, v = p • x₀ + q • A x₀ + r • y := by
        intro v hv
        let b3 := spanBasis hli3
        refine ⟨b3.coord 0 ⟨v, hv⟩, b3.coord 1 ⟨v, hv⟩, b3.coord 2 ⟨v, hv⟩, ?_⟩
        have hrepr := congrArg Subtype.val (b3.sum_repr ⟨v, hv⟩)
        rw [Fin.sum_univ_three] at hrepr
        simp only [Submodule.coe_add, Submodule.coe_smul, b3, spanBasis_coe,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hrepr
        exact hrepr.symm
      have hAy_quad : ∃ ay by_ : 𝕜, A (A y) = ay • A y + by_ • y := by
        by_cases hAy2 : LinearIndependent 𝕜 ![y, A y]
        · exact exists_comb_of_linIndep2_not_linIndep3 hAy2 (hdep y)
        · have hy0 : y ≠ 0 := hli3.ne_zero 2
          obtain ⟨cy, hcy⟩ := exists_smul_of_not_linIndep2 hy0 hAy2
          exact ⟨cy, 0, by simp [hcy, smul_smul]⟩
      obtain ⟨ay, by_, hAAy⟩ := hAy_quad
      by_cases hAy_span : A y ∈ Submodule.span 𝕜 (Set.range ![x₀, A x₀, y])
      · obtain ⟨α, β, γ, hAy_eq⟩ := hcoord (A y) hAy_span
        have hlin : ∀ t : 𝕜, t ≠ 0 → 1 + t * β ≠ 0 →
            (1 + t * β) * (b - by_) = (a - ay) * (t * α - γ) := by
          intro t ht htβ
          have hzt : LinearIndependent 𝕜 ![x₀ + t • y, A (x₀ + t • y)] := by
            refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
            rw [Fin.sum_univ_two] at hg
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              map_add, map_smul, hAy_eq] at hg
            have hcomb : (g 0 + g 1 * (t * α)) • x₀ + (g 1 * (1 + t * β)) • A x₀ +
                (g 0 * t + g 1 * (t * γ)) • y = 0 := by
              calc (g 0 + g 1 * (t * α)) • x₀ + (g 1 * (1 + t * β)) • A x₀ +
                    (g 0 * t + g 1 * (t * γ)) • y
                  = g 0 • (x₀ + t • y) +
                      g 1 • (A x₀ + t • (α • x₀ + β • A x₀ + γ • y)) := by module
                _ = 0 := hg
            have hc := Fintype.linearIndependent_iff.mp hli3
              ![g 0 + g 1 * (t * α), g 1 * (1 + t * β), g 0 * t + g 1 * (t * γ)]
              (by simpa [Fin.sum_univ_three] using hcomb)
            have hg1 : g 1 = 0 := (mul_eq_zero.mp (hc 1)).resolve_right htβ
            have hg0 : g 0 = 0 := by
              have h0 := hc 0
              rw [hg1, zero_mul, add_zero] at h0
              exact h0
            intro i; fin_cases i <;> assumption
          obtain ⟨at_, bt, hAAzt⟩ := exists_comb_of_linIndep2_not_linIndep3 hzt (hdep (x₀ + t • y))
          have h1 : A (A (x₀ + t • y)) =
              (a • A x₀ + b • x₀) + t • (ay • (α • x₀ + β • A x₀ + γ • y) + by_ • y) := by
            rw [map_add, map_smul, map_add, map_smul, hAAx₀, hAAy, hAy_eq]
          rw [map_add, map_smul, hAy_eq] at hAAzt h1
          have hdiff : ((bt - b) + t * (at_ - ay) * α) • x₀ +
              ((at_ - a) + t * (at_ - ay) * β) • A x₀ +
              (t * (bt - by_) + t * (at_ - ay) * γ) • y = 0 := by
            calc ((bt - b) + t * (at_ - ay) * α) • x₀ +
                  ((at_ - a) + t * (at_ - ay) * β) • A x₀ +
                  (t * (bt - by_) + t * (at_ - ay) * γ) • y
                = (at_ • (A x₀ + t • (α • x₀ + β • A x₀ + γ • y)) + bt • (x₀ + t • y)) -
                    ((a • A x₀ + b • x₀) +
                      t • (ay • (α • x₀ + β • A x₀ + γ • y) + by_ • y)) := by module
              _ = 0 := by rw [← hAAzt, ← h1, sub_self]
          have hc := Fintype.linearIndependent_iff.mp hli3
            ![(bt - b) + t * (at_ - ay) * α, (at_ - a) + t * (at_ - ay) * β,
              t * (bt - by_) + t * (at_ - ay) * γ]
            (by simpa [Fin.sum_univ_three] using hdiff)
          have heq1 : (bt - b) + t * (at_ - ay) * α = 0 := hc 0
          have heq2 : (at_ - a) + t * (at_ - ay) * β = 0 := hc 1
          have hc2 : t * (bt - by_) + t * (at_ - ay) * γ = 0 := by simpa using hc 2
          have heq3 : (bt - by_) + (at_ - ay) * γ = 0 :=
            (mul_eq_zero.mp (by linear_combination hc2 :
              t * ((bt - by_) + (at_ - ay) * γ) = 0)).resolve_left ht
          have hrel1 : (1 + t * β) * (at_ - ay) = a - ay := by linear_combination heq2
          have hrel2 : (1 + t * β) * (bt - by_) = (a - ay) * (-γ) := by
            linear_combination (1 + t * β) * heq3 - γ * hrel1
          have hrel3 : (1 + t * β) * (bt - b) = (a - ay) * (-t * α) := by
            linear_combination (1 + t * β) * heq1 - (t * α) * hrel1
          linear_combination hrel2 - hrel3
        have hex_t : ∃ t₁ t₂ : 𝕜, t₁ ≠ t₂ ∧ t₁ ≠ 0 ∧ 1 + t₁ * β ≠ 0 ∧
            t₂ ≠ 0 ∧ 1 + t₂ * β ≠ 0 := by
          by_cases h1 : (1 : 𝕜) + 1 * β = 0
          · refine ⟨2, 3, by norm_num, by norm_num, fun h2 ↦ ?_, by norm_num, fun h3 ↦ ?_⟩
            · have : (1 : 𝕜) = 0 := by linear_combination 2 * h1 - h2
              exact one_ne_zero this
            · have : (2 : 𝕜) = 0 := by linear_combination 3 * h1 - h3
              norm_num at this
          · by_cases h2 : (1 : 𝕜) + 2 * β = 0
            · refine ⟨1, 3, by norm_num, by norm_num, h1, by norm_num, fun h3 ↦ ?_⟩
              have : (1 : 𝕜) = 0 := by linear_combination 3 * h2 - 2 * h3
              exact one_ne_zero this
            · exact ⟨1, 2, by norm_num, by norm_num, h1, by norm_num, h2⟩
        obtain ⟨t₁, t₂, ht12, ht₁0, ht₁β, ht₂0, ht₂β⟩ := hex_t
        have hlin1 := hlin t₁ ht₁0 ht₁β
        have hlin2 := hlin t₂ ht₂0 ht₂β
        have hdiff_t : (t₁ - t₂) * (β * (b - by_) - (a - ay) * α) = 0 := by
          linear_combination hlin1 - hlin2
        have hrel_β : β * (b - by_) = (a - ay) * α :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff_t).resolve_left (sub_ne_zero.mpr ht12))
        have hrel_b : b - by_ = -(a - ay) * γ := by
          linear_combination hlin1 - t₁ * hrel_β
        have hAAy_expand : (β * b + γ * α - ay * α) • x₀ +
            (α + β * a + γ * β - ay * β) • A x₀ +
            (γ ^ 2 - ay * γ - by_) • y = 0 := by
          have h2 : A (A y) = α • A x₀ + β • (a • A x₀ + b • x₀) +
              γ • (α • x₀ + β • A x₀ + γ • y) := by
            conv_lhs => rw [hAy_eq]
            rw [map_add, map_add, map_smul, map_smul, map_smul, hAAx₀, hAy_eq]
          have h3 : ay • A y + by_ • y = ay • (α • x₀ + β • A x₀ + γ • y) + by_ • y := by
            rw [hAy_eq]
          calc (β * b + γ * α - ay * α) • x₀ + (α + β * a + γ * β - ay * β) • A x₀ +
                (γ ^ 2 - ay * γ - by_) • y
              = (α • A x₀ + β • (a • A x₀ + b • x₀) + γ • (α • x₀ + β • A x₀ + γ • y)) -
                  (ay • (α • x₀ + β • A x₀ + γ • y) + by_ • y) := by module
            _ = 0 := by rw [← h2, ← h3, ← hAAy, sub_self]
        have hcA := Fintype.linearIndependent_iff.mp hli3
          ![β * b + γ * α - ay * α, α + β * a + γ * β - ay * β, γ ^ 2 - ay * γ - by_]
          (by simpa [Fin.sum_univ_three] using hAAy_expand)
        have hc_Ax₀ : α + β * a + γ * β - ay * β = 0 := hcA 1
        have hc_y : γ ^ 2 - ay * γ - by_ = 0 := by simpa using hcA 2
        by_cases hay : a = ay
        · have hby : b = by_ := by
            rw [hay, sub_self, neg_zero, zero_mul] at hrel_b; exact sub_eq_zero.mp hrel_b
          rw [hAAy, ← hay, ← hby]
        · have hay_ne : a - ay ≠ 0 := sub_ne_zero.mpr hay
          have hα_eq : α = -(β * γ) := by
            have h0 : (a - ay) * (α + β * γ) = 0 := by
              linear_combination β * hrel_b - hrel_β
            exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_left hay_ne)
          by_cases hβ : β = 0
          · have hα0 : α = 0 := by rw [hα_eq, hβ, zero_mul, neg_zero]
            have hγsq : γ ^ 2 = a * γ + b := by
              linear_combination hc_y - hrel_b
            have hAyγ : A y = γ • y := by simp [hAy_eq, hα0, hβ]
            calc A (A y) = γ ^ 2 • y := by rw [hAyγ, map_smul, hAyγ, smul_smul, sq]
              _ = (a * γ + b) • y := by rw [hγsq]
              _ = a • A y + b • y := by rw [hAyγ, add_smul, smul_smul]
          · have h0 : β * (a - ay) = 0 := by linear_combination hc_Ax₀ - hα_eq
            exact False.elim (hay_ne ((mul_eq_zero.mp h0).resolve_left hβ))
      · have hli4 : LinearIndependent 𝕜 ![x₀, A x₀, y, A y] := by
          refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
          rw [Fin.sum_univ_four] at hg
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hg3 : g 3 = 0 := by
            by_contra h3
            apply hAy_span
            have h1 : A y = (-(g 3)⁻¹ * g 0) • x₀ + (-(g 3)⁻¹ * g 1) • A x₀ +
                (-(g 3)⁻¹ * g 2) • y := by
              have h4 : g 3 • A y = -(g 0 • x₀ + g 1 • A x₀ + g 2 • y) :=
                eq_neg_of_add_eq_zero_right hg
              calc A y = (g 3)⁻¹ • (g 3 • A y) := by rw [smul_smul, inv_mul_cancel₀ h3, one_smul]
                _ = (g 3)⁻¹ • -(g 0 • x₀ + g 1 • A x₀ + g 2 • y) := by rw [h4]
                _ = (-(g 3)⁻¹ * g 0) • x₀ + (-(g 3)⁻¹ * g 1) • A x₀ +
                      (-(g 3)⁻¹ * g 2) • y := by
                  simp only [smul_neg, smul_add, neg_add, smul_smul, neg_mul, neg_smul]
            rw [h1]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
          rw [hg3, zero_smul, add_zero] at hg
          have h012 := Fintype.linearIndependent_iff.mp hli3 ![g 0, g 1, g 2]
            (by simpa [Fin.sum_univ_three] using hg)
          intro i; fin_cases i
          · exact h012 0
          · exact h012 1
          · exact h012 2
          · exact hg3
        have hxy_li : LinearIndependent 𝕜 ![x₀ + y, A (x₀ + y)] := by
          refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
          rw [Fin.sum_univ_two] at hg
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            map_add] at hg
          have hcomb : g 0 • x₀ + g 1 • A x₀ + g 0 • y + g 1 • A y = 0 := by
            calc g 0 • x₀ + g 1 • A x₀ + g 0 • y + g 1 • A y
                = g 0 • (x₀ + y) + g 1 • (A x₀ + A y) := by simp only [smul_add]; abel
              _ = 0 := hg
          have hc := Fintype.linearIndependent_iff.mp hli4 ![g 0, g 1, g 0, g 1]
            (by simpa [Fin.sum_univ_four] using hcomb)
          intro i; fin_cases i
          · exact hc 0
          · exact hc 1
        obtain ⟨as, bs, hAAxy⟩ := exists_comb_of_linIndep2_not_linIndep3 hxy_li (hdep (x₀ + y))
        have h1 : A (A (x₀ + y)) = (a • A x₀ + b • x₀) + (ay • A y + by_ • y) := by
          rw [map_add, map_add, hAAx₀, hAAy]
        rw [map_add] at hAAxy
        have hcomb : (bs - b) • x₀ + (as - a) • A x₀ + (bs - by_) • y + (as - ay) • A y = 0 := by
          calc (bs - b) • x₀ + (as - a) • A x₀ + (bs - by_) • y + (as - ay) • A y
              = (as • (A x₀ + A y) + bs • (x₀ + y)) -
                  ((a • A x₀ + b • x₀) + (ay • A y + by_ • y)) := by
                simp only [sub_smul, smul_add]; abel
            _ = 0 := by rw [← hAAxy, ← map_add A x₀ y, ← h1, sub_self]
        have hc := Fintype.linearIndependent_iff.mp hli4 ![bs - b, as - a, bs - by_, as - ay]
          (by simpa [Fin.sum_univ_four] using hcomb)
        have hay : a = ay := (sub_eq_zero.mp (hc 1)).symm.trans (sub_eq_zero.mp (hc 3))
        have hby : b = by_ := (sub_eq_zero.mp (hc 0)).symm.trans (sub_eq_zero.mp (hc 2))
        rw [hAAy, ← hay, ← hby]
    refine ⟨a, b, ContinuousLinearMap.ext fun y ↦ ?_⟩
    simp only [sq, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self]
    by_cases hy : y ∈ Submodule.span 𝕜 (Set.range ![x₀, A x₀])
    · obtain ⟨z, hz⟩ := exists_notMem_span_range_fin2 hX x₀ (A x₀)
      have hyz : y + z ∉ Submodule.span 𝕜 (Set.range ![x₀, A x₀]) := fun hmem ↦
        hz (by simpa using Submodule.sub_mem _ hmem hy)
      have h1 := hquad_outside (y + z) hyz
      have h2 := hquad_outside z hz
      rw [map_add, map_add, smul_add, smul_add] at h1
      calc A (A y) = (A (A y) + A (A z)) - A (A z) := (add_sub_cancel_right _ _).symm
        _ = ((a • A y + a • A z) + (b • y + b • z)) - (a • A z + b • z) := by rw [h1, h2]
        _ = a • A y + b • y := by abel
    · exact hquad_outside y hy

/-- If $\dim \mathcal{X} \ge 3$ and $\{x, Ax, A^2 x\}$ is linearly dependent for every
$x \in \mathcal{X}$, then $A \in \mathcal{B}(\mathcal{X})$ is integral over the scalar field
with minimal polynomial of degree at most $2$. -/
theorem exists_isIntegral_natDegree_le_two_of_forall_not_linIndep3
    (hX : 3 ≤ Module.rank 𝕜 X) {A : X →L[𝕜] X}
    (hdep : ∀ x : X, ¬ LinearIndependent 𝕜 ![x, A x, A (A x)]) :
    IsIntegral 𝕜 A ∧ (minpoly 𝕜 A).natDegree ≤ 2 := by
  obtain ⟨a, b, hsq⟩ := exists_sq_eq_add_of_forall_not_linIndep3 hX hdep
  let p : Polynomial 𝕜 := Polynomial.X ^ 2 - (Polynomial.C a * Polynomial.X + Polynomial.C b)
  have hp_monic : p.Monic := by
    refine (Polynomial.monic_X_pow 2).sub_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
        (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hp_aeval : Polynomial.aeval A p = 0 := by
    simp only [p, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hsq, sub_self]
  refine ⟨⟨p, hp_monic, hp_aeval⟩, ?_⟩
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd 𝕜 A hp_aeval) hp_monic.ne_zero
  have hp_deg : p.natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_X_pow]
      have hd1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans Polynomial.natDegree_mul_le
            (by simp))
            (by simp))
      omega
  omega

end AlgebraicHelper

/-! ### 1. Characterization of the Zero Operator (Lemma 2.7) -/

section Lemma0

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_dual_zero_of_ne_zero (hX : 3 ≤ Module.rank 𝕜 X) {x : X} (hx : x ≠ 0) :
    ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ f x = 0 := by
  obtain ⟨y, hy⟩ := exists_notMem_span_range_fin2 hX x x
  have hli : LinearIndependent 𝕜 ![x, y] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hy
      have h2 : y = (-(g 1)⁻¹ * g 0) • x := by
        have h3 : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg
        calc y = (g 1)⁻¹ • (g 1 • y) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (g 1)⁻¹ • -(g 0 • x) := by rw [h3]
          _ = (-(g 1)⁻¹ * g 0) • x := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg; exact hg.resolve_right hx
    intro i; fin_cases i <;> assumption
  obtain ⟨f, hfy, hfx⟩ :=
    PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero hli
  refine ⟨f, fun hf0 ↦ one_ne_zero (by rw [hf0, zero_apply] at hfy; exact hfy.symm), ?_⟩
  simpa using hfx 0

private lemma exists_dual_zero_pair_of_linIndep2 (hX : 3 ≤ Module.rank 𝕜 X) {x y : X}
    (hxy : LinearIndependent 𝕜 ![x, y]) :
    ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ g x = 0 ∧ g y = 0 := by
  obtain ⟨z, hz⟩ := exists_notMem_span_range_fin2 hX x y
  have hli3 : LinearIndependent 𝕜 ![x, y, z] := linIndep3_of_notMem_span2 hxy hz
  obtain ⟨g, hgz, hgx⟩ :=
    PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero hli3
  refine ⟨g, fun hg0 ↦ one_ne_zero (by rw [hg0, zero_apply] at hgz; exact hgz.symm), ?_, ?_⟩
  · simpa using hgx 0
  · simpa using hgx 1

private lemma exists_nonzero_ker_dual {f : StrongDual 𝕜 X} (hX : 3 ≤ Module.rank 𝕜 X) :
    ∃ y : X, y ≠ 0 ∧ f y = 0 := by
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  by_cases hfx₀ : f x₀ = 0
  · exact ⟨x₀, hx₀, hfx₀⟩
  · obtain ⟨y₀, hy₀⟩ := exists_notMem_span_range_fin2 hX x₀ x₀
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hy₀ (h0 ▸ Submodule.zero_mem _)
    refine ⟨y₀ - (f y₀ * (f x₀)⁻¹) • x₀, ?_, ?_⟩
    · intro hsub
      apply hy₀
      have h1 : y₀ = (f y₀ * (f x₀)⁻¹) • x₀ := sub_eq_zero.mp hsub
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfx₀, mul_one, sub_self]

/-- **Lemma 2.7**: on a real or complex Banach space $\mathcal{X}$ with
$\dim \mathcal{X} \ge 3$, an operator $A \in \mathcal{B}(\mathcal{X})$ satisfies $A = 0$ if and
only if $\alpha(ATA) = 1$ and $\alpha(TAT) = 1$ for every $T \in \mathcal{B}(\mathcal{X})$, if and
only if $\delta(ATA) = 1$ and $\delta(TAT) = 1$ for every $T \in \mathcal{B}(\mathcal{X})$. -/
theorem lemma_0 (hX : 3 ≤ Module.rank 𝕜 X) (A : X →L[𝕜] X) :
    (A = 0 ↔ ∀ T : X →L[𝕜] X,
      operatorAscent (A * T * A) = 1 ∧ operatorAscent (T * A * T) = 1) ∧
    (A = 0 ↔ ∀ T : X →L[𝕜] X,
      operatorDescent (A * T * A) = 1 ∧ operatorDescent (T * A * T) = 1) := by
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  have hne_contra : A ≠ 0 → ∃ T : X →L[𝕜] X,
      (operatorAscent (A * T * A) ≠ 1 ∧ operatorDescent (A * T * A) ≠ 1) ∨
      (operatorAscent (T * A * T) ≠ 1 ∧ operatorDescent (T * A * T) ≠ 1) := by
    intro hA0
    by_cases h3 : ∃ x : X, LinearIndependent 𝕜 ![x, A x, A (A x)]
    · obtain ⟨x, hli⟩ := h3
      let v : Fin 3 → X := ![x, A (A x), A x]
      have hv : LinearIndependent 𝕜 v := by
        refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
        rw [Fin.sum_univ_three] at hg
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hc := Fintype.linearIndependent_iff.mp hli ![g 0, g 2, g 1] (by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          calc g 0 • x + g 2 • A x + g 1 • A (A x)
              = g 0 • x + g 1 • A (A x) + g 2 • A x := by abel
            _ = 0 := hg)
        intro i; fin_cases i
        · exact hc 0
        · exact hc 2
        · exact hc 1
      obtain ⟨f, hf2, hf01⟩ :=
        PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero hv
      have hfx : f x = 0 := by simpa [v] using hf01 0
      have hfA2x : f (A (A x)) = 0 := by simpa [v] using hf01 1
      have hfAx : f (A x) = 1 := by simpa [v] using hf2
      let T : X →L[𝕜] X := rankOneOp x f
      have hATA : A * T * A = rankOneOp (A x) (A.precomp 𝕜 f) := mul_rankOneOp_mul A A x f
      have hAx_ne : A x ≠ 0 := hli.ne_zero 1
      have hAf_ne : A.precomp 𝕜 f ≠ 0 := fun h0 ↦ by
        have h1 := DFunLike.congr_fun h0 x
        rw [zero_apply, ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          hfAx] at h1
        exact one_ne_zero h1
      have hAfAx : (A.precomp 𝕜 f) (A x) = 0 := by simp [hfA2x]
      have hmem : A * T * A ∈ rankOneNilpotents 𝕜 X :=
        hATA ▸ (rankOneOp_mem_rankOneNilpotents_iff (A x) (A.precomp 𝕜 f)).mpr
          ⟨hAx_ne, hAf_ne, hAfAx⟩
      have hrk : Module.rank 𝕜 (LinearMap.range ((A * T * A : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 :=
        le_of_eq hmem.1
      refine ⟨(T : X →L[𝕜] X), Or.inl ⟨?_, ?_⟩⟩
      · rw [(mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk).mp hmem]; decide
      · rw [(mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk).mp hmem]; decide
    · push Not at h3
      obtain ⟨hA_int, hA_deg_le⟩ := exists_isIntegral_natDegree_le_two_of_forall_not_linIndep3 hX h3
      by_cases hsc : ∃ c : 𝕜, A = c • (1 : X →L[𝕜] X)
      · obtain ⟨c, rfl⟩ := hsc
        have hc : c ≠ 0 := fun hc0 ↦ hA0 (by simp [hc0])
        obtain ⟨x, hx⟩ := exists_ne (0 : X)
        obtain ⟨f, hf, hfx⟩ := exists_dual_zero_of_ne_zero hX hx
        let T : X →L[𝕜] X := rankOneOp x f
        have hATA : (c • (1 : X →L[𝕜] X)) * T * (c • (1 : X →L[𝕜] X)) = (c ^ 2) • T := by
          ext y; simp [T, sq, smul_smul]
        have hT_nilp : T ∈ rankOneNilpotents 𝕜 X :=
          (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩
        have hrk : Module.rank 𝕜 (LinearMap.range ((T : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 :=
          le_of_eq hT_nilp.1
        refine ⟨(T : X →L[𝕜] X), Or.inl ⟨?_, ?_⟩⟩
        · rw [hATA, operatorAscent_smul (pow_ne_zero 2 hc),
            (mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk).mp hT_nilp]; decide
        · rw [hATA, operatorDescent_smul (pow_ne_zero 2 hc),
            (mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk).mp hT_nilp]; decide
      · push Not at hsc
        have hA_deg : (minpoly 𝕜 A).natDegree = 2 := by
          have hpos : 0 < (minpoly 𝕜 A).natDegree := minpoly.natDegree_pos hA_int
          have hne1 : (minpoly 𝕜 A).natDegree ≠ 1 := fun h1 ↦ by
            set p := minpoly 𝕜 A
            have hp_sum : p =
                Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
              conv_lhs => rw [Polynomial.as_sum_range' p 2 (by omega)]
              simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
            have hp1 : p.coeff 1 = 1 := by rw [← h1]; exact (minpoly.monic hA_int).leadingCoeff
            have haeval : Polynomial.aeval A p = 0 := minpoly.aeval 𝕜 A
            rw [hp_sum, hp1] at haeval
            simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
              Algebra.algebraMap_eq_smul_one, one_smul, one_mul] at haeval
            exact hsc (-p.coeff 0) ((eq_neg_of_add_eq_zero_right haeval).trans (neg_smul _ _).symm)
          omega
        have hrk_ne0 : Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) ≠ 0 := by
          intro hrk0
          have hbot : LinearMap.range (A : Module.End 𝕜 X) = ⊥ := Submodule.rank_eq_zero.mp hrk0
          exact hA0 (ContinuousLinearMap.ext fun y ↦
            LinearMap.congr_fun (LinearMap.range_eq_bot.mp hbot) y)
        by_cases hrk1 : Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) = 1
        · obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp A).mp hrk1
          by_cases hfx : f x = 0
          · have hmem : rankOneOp x f ∈ rankOneNilpotents 𝕜 X :=
              (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩
            refine ⟨1, Or.inr ⟨?_, ?_⟩⟩
            · rw [one_mul, mul_one,
                (mem_rankOneNilpotents_iff_operatorAscent_eq_two (le_of_eq hrk1)).mp hmem]; decide
            · rw [one_mul, mul_one,
                (mem_rankOneNilpotents_iff_operatorDescent_eq_two (le_of_eq hrk1)).mp hmem]; decide
          · obtain ⟨y, hy, hfy⟩ := exists_nonzero_ker_dual (f := f) hX
            have hxy : LinearIndependent 𝕜 ![x, y] := by
              refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
              rw [Fin.sum_univ_two] at hg
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
              have hg0 : g 0 = 0 := by
                have hf0 := congrArg f hg
                simp only [map_add, map_smul, smul_eq_mul, hfy, mul_zero, add_zero, map_zero,
                  mul_eq_zero] at hf0
                exact hf0.resolve_right hfx
              have hg1 : g 1 = 0 := by
                rw [hg0, zero_smul, zero_add, smul_eq_zero] at hg; exact hg.resolve_right hy
              intro i; fin_cases i <;> assumption
            obtain ⟨g, hg, hgx, hgy⟩ := exists_dual_zero_pair_of_linIndep2 hX hxy
            let T : X →L[𝕜] X := rankOneOp x g + rankOneOp y f
            have hTAT : T * rankOneOp x f * T = (f x ^ 2) • rankOneOp y g := by
              calc (rankOneOp x g + rankOneOp y f) * rankOneOp x f *
                    (rankOneOp x g + rankOneOp y f)
                  = (rankOneOp x g * rankOneOp x f + rankOneOp y f * rankOneOp x f) *
                      (rankOneOp x g + rankOneOp y f) := by rw [add_mul]
                _ = (g x • rankOneOp x f + f x • rankOneOp y f) *
                      (rankOneOp x g + rankOneOp y f) := by
                    rw [rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp]
                _ = (f x • rankOneOp y f) * (rankOneOp x g + rankOneOp y f) := by
                    rw [hgx, zero_smul, zero_add]
                _ = f x • (rankOneOp y f * rankOneOp x g + rankOneOp y f * rankOneOp y f) := by
                    rw [smul_mul_assoc, mul_add]
                _ = f x • (f x • rankOneOp y g + f y • rankOneOp y f) := by
                    rw [rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp]
                _ = (f x ^ 2) • rankOneOp y g := by
                    rw [hfy, zero_smul, add_zero, smul_smul, sq]
            have hmem : rankOneOp y g ∈ rankOneNilpotents 𝕜 X :=
              (rankOneOp_mem_rankOneNilpotents_iff y g).mpr ⟨hy, hg, hgy⟩
            have hrk : Module.rank 𝕜
                (LinearMap.range ((rankOneOp y g : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 :=
              le_of_eq hmem.1
            refine ⟨T, Or.inr ⟨?_, ?_⟩⟩
            · rw [hTAT, operatorAscent_smul (pow_ne_zero 2 hfx),
                (mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk).mp hmem]; decide
            · rw [hTAT, operatorDescent_smul (pow_ne_zero 2 hfx),
                (mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk).mp hmem]; decide
        · have hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) := by
            have hpos : 0 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) :=
              pos_iff_ne_zero.mpr hrk_ne0
            have h1le : 1 ≤ Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) :=
              Cardinal.one_le_iff_pos.mpr hpos
            exact lt_of_le_of_ne h1le (Ne.symm hrk1)
          obtain ⟨N, hN⟩ := lemma_tech_i hX hA_int hA_deg hA_rk
          rcases hN with ⟨had, hne1, _⟩ | ⟨had, hne1, _⟩
          · exact ⟨N, Or.inr ⟨hne1, had ▸ hne1⟩⟩
          · exact ⟨N, Or.inl ⟨hne1, had ▸ hne1⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro rfl T; simp
  · intro hall; by_contra hA0
    obtain ⟨T, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := hne_contra hA0
    · exact h1 (hall T).1
    · exact h2 (hall T).2
  · rintro rfl T; simp
  · intro hall; by_contra hA0
    obtain ⟨T, ⟨_, h1⟩ | ⟨_, h2⟩⟩ := hne_contra hA0
    · exact h1 (hall T).1
    · exact h2 (hall T).2

end Lemma0

/-! ### 2. Characterization of Rank-One Operators (Lemma 2.8) -/

section LemmaRk1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma ascent_and_descent_in_one_two_of_rank_le_one (hX : 3 ≤ Module.rank 𝕜 X)
    {B : X →L[𝕜] X}
    (hrk : Module.rank 𝕜 (LinearMap.range (B : Module.End 𝕜 X)) ≤ 1) :
    (operatorAscent B = 1 ∨ operatorAscent B = 2) ∧
      (operatorDescent B = 1 ∨ operatorDescent B = 2) := by
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  by_cases hB0 : B = 0
  · subst hB0; exact ⟨Or.inl operatorAscent_zero, Or.inl operatorDescent_zero⟩
  · have hne : LinearMap.range (B : Module.End 𝕜 X) ≠ ⊥ := fun hbot ↦
      hB0 (ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun (LinearMap.range_eq_bot.mp hbot) y)
    have hro : IsRankOneOp B :=
      le_antisymm hrk (Cardinal.one_le_iff_pos.mpr
        (pos_iff_ne_zero.mpr (mt Submodule.rank_eq_zero.mp hne)))
    obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp B).mp hro
    by_cases hfx : f x = 0
    · have hmem : rankOneOp x f ∈ rankOneNilpotents 𝕜 X :=
        (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩
      exact ⟨Or.inr ((mem_rankOneNilpotents_iff_operatorAscent_eq_two hrk).mp hmem),
        Or.inr ((mem_rankOneNilpotents_iff_operatorDescent_eq_two hrk).mp hmem)⟩
    · set P : X →L[𝕜] X := (f x)⁻¹ • rankOneOp x f
      have hP2 : P ^ 2 = P := by
        rw [sq, smul_mul_smul_comm, rankOneOp_mul_rankOneOp, smul_smul, mul_assoc,
          inv_mul_cancel₀ hfx, mul_one]
      have hP_ne1 : P ≠ 1 := fun h1 ↦ by
        have hrk1 : Module.rank 𝕜 X ≤ 1 := by
          have hP_rk : Module.rank 𝕜 (LinearMap.range (P : Module.End 𝕜 X)) ≤ 1 := by
            have hle : LinearMap.range (P : Module.End 𝕜 X) ≤
                LinearMap.range (rankOneOp x f : Module.End 𝕜 X) := by
              rintro _ ⟨y, rfl⟩
              exact ⟨(f x)⁻¹ • y, by simp [P, map_smul]⟩
            exact (Submodule.rank_mono hle).trans hrk
          rw [h1] at hP_rk
          have htop : LinearMap.range ((1 : X →L[𝕜] X) : Module.End 𝕜 X) = ⊤ :=
            LinearMap.range_eq_top.mpr fun z ↦ ⟨z, rfl⟩
          rw [htop, rank_top] at hP_rk
          exact hP_rk
        have h31 : (3 : Cardinal) ≤ 1 := hX.trans hrk1
        norm_num at h31
      obtain ⟨ha1, hd1⟩ := operatorAscent_and_descent_of_idempotent hP2 hP_ne1
      rw [operatorAscent_smul (inv_ne_zero hfx)] at ha1
      rw [operatorDescent_smul (inv_ne_zero hfx)] at hd1
      exact ⟨Or.inl ha1, Or.inl hd1⟩

private lemma rank_mul_left_le (A B : X →L[𝕜] X) :
    Module.rank 𝕜 (LinearMap.range ((A * B : X →L[𝕜] X) : Module.End 𝕜 X)) ≤
      Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) := by
  refine Submodule.rank_mono ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨B y, rfl⟩

private lemma rank_mul_right_le (A B : X →L[𝕜] X) :
    Module.rank 𝕜 (LinearMap.range ((A * B : X →L[𝕜] X) : Module.End 𝕜 X)) ≤
      Module.rank 𝕜 (LinearMap.range (B : Module.End 𝕜 X)) := by
  have hrange : LinearMap.range ((A * B : X →L[𝕜] X) : Module.End 𝕜 X) =
      Submodule.map (A : Module.End 𝕜 X) (LinearMap.range (B : Module.End 𝕜 X)) := by
    ext z; simp [LinearMap.mem_range]
  rw [hrange]
  exact rank_map_le (A : Module.End 𝕜 X) _

/-- **Lemma 2.8**: for a nonzero operator $A \in \mathcal{B}(\mathcal{X})$ on a
real or complex Banach space $\mathcal{X}$ with $\dim \mathcal{X} \ge 3$, $\mathrm{rank}\,A = 1$
if and only if $\alpha(ATA), \alpha(TAT) \in \{1, 2\}$ for every $T \in \mathcal{B}(\mathcal{X})$,
if and only if $\delta(ATA), \delta(TAT) \in \{1, 2\}$ for every
$T \in \mathcal{B}(\mathcal{X})$. -/
theorem lemma_rk1 (hX : 3 ≤ Module.rank 𝕜 X) {A : X →L[𝕜] X} (hA0 : A ≠ 0) :
    (IsRankOneOp A ↔ ∀ T : X →L[𝕜] X,
      (operatorAscent (A * T * A) = 1 ∨ operatorAscent (A * T * A) = 2) ∧
      (operatorAscent (T * A * T) = 1 ∨ operatorAscent (T * A * T) = 2)) ∧
    (IsRankOneOp A ↔ ∀ T : X →L[𝕜] X,
      (operatorDescent (A * T * A) = 1 ∨ operatorDescent (A * T * A) = 2) ∧
      (operatorDescent (T * A * T) = 1 ∨ operatorDescent (T * A * T) = 2)) := by
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  have hnot_rk1 : ¬ IsRankOneOp A → ∃ T : X →L[𝕜] X,
      ((operatorAscent (A * T * A) ≠ 1 ∧ operatorAscent (A * T * A) ≠ 2) ∧
       (operatorDescent (A * T * A) ≠ 1 ∧ operatorDescent (A * T * A) ≠ 2)) ∨
      ((operatorAscent (T * A * T) ≠ 1 ∧ operatorAscent (T * A * T) ≠ 2) ∧
       (operatorDescent (T * A * T) ≠ 1 ∧ operatorDescent (T * A * T) ≠ 2)) := by
    intro hnrk
    by_cases hsc : ∃ c : 𝕜, A = c • (1 : X →L[𝕜] X)
    · obtain ⟨c, rfl⟩ := hsc
      have hc : c ≠ 0 := fun hc0 ↦ hA0 (by simp [hc0])
      refine ⟨c • (1 : X →L[𝕜] X), Or.inr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · have ha0 : operatorAscent ((c • (1 : X →L[𝕜] X)) * (c • (1 : X →L[𝕜] X)) *
            (c • (1 : X →L[𝕜] X))) = 0 := by
          rw [← injective_iff_operatorAscent_eq_zero]
          intro x y hxy
          have h1 : (c ^ 3) • x = (c ^ 3) • y := by
            simpa [pow_three, smul_smul, mul_assoc] using hxy
          exact smul_right_injective X (pow_ne_zero 3 hc) h1
        rw [ha0]; decide
      · have ha0 : operatorAscent ((c • (1 : X →L[𝕜] X)) * (c • (1 : X →L[𝕜] X)) *
            (c • (1 : X →L[𝕜] X))) = 0 := by
          rw [← injective_iff_operatorAscent_eq_zero]
          intro x y hxy
          have h1 : (c ^ 3) • x = (c ^ 3) • y := by
            simpa [pow_three, smul_smul, mul_assoc] using hxy
          exact smul_right_injective X (pow_ne_zero 3 hc) h1
        rw [ha0]; decide
      · have hd0 : operatorDescent ((c • (1 : X →L[𝕜] X)) * (c • (1 : X →L[𝕜] X)) *
            (c • (1 : X →L[𝕜] X))) = 0 := by
          rw [← surjective_iff_operatorDescent_eq_zero]
          intro y
          refine ⟨(c ^ 3)⁻¹ • y, ?_⟩
          simp only [pow_three, mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul]
          have hinv : c * (c * (c * (c * (c * c))⁻¹)) = 1 := by field_simp
          rw [hinv, one_smul]
        rw [hd0]; decide
      · have hd0 : operatorDescent ((c • (1 : X →L[𝕜] X)) * (c • (1 : X →L[𝕜] X)) *
            (c • (1 : X →L[𝕜] X))) = 0 := by
          rw [← surjective_iff_operatorDescent_eq_zero]
          intro y
          refine ⟨(c ^ 3)⁻¹ • y, ?_⟩
          simp only [pow_three, mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_smul]
          have hinv : c * (c * (c * (c * (c * c))⁻¹)) = 1 := by field_simp
          rw [hinv, one_smul]
        rw [hd0]; decide
    · push Not at hsc
      by_cases h3 : ∃ x : X, LinearIndependent 𝕜 ![x, A x, A (A x)]
      · obtain ⟨x, hli⟩ := h3
        let Y : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![x, A x, A (A x)])
        let b : Module.Basis (Fin 3) 𝕜 Y := spanBasis hli
        have hb : ∀ i : Fin 3, (b i : X) = ![x, A x, A (A x)] i := spanBasis_coe hli
        let f : Fin 3 → StrongDual 𝕜 X := fun i ↦ basisExtendDual b i
        have hf : ∀ (i : Fin 3) (y : Y), f i (y : X) = b.coord i y := basisExtendDual_apply b
        let M : Matrix (Fin 3) (Fin 3) 𝕜 :=
          Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
        let T : X →L[𝕜] X := liftMat b f M
        have hTb : ∀ j : Fin 3,
            T (b j : X) = if j = 1 then (b 0 : X) else if j = 2 then (b 1 : X) else 0 := by
          intro j
          rw [liftMat_coe b hf M (b j), liftMatY_apply_basis, Fin.sum_univ_three]
          fin_cases j <;> simp [M, Matrix.of_apply]
        have hdecomp : ∀ w : X, ∃ (y : Y) (z : complOfDual b f), w = (y : X) + (z : X) :=
          fun w ↦ by
            refine ⟨projOfDual b f w, ⟨w - (projOfDual b f w : X), ?_⟩, (add_sub_cancel _ _).symm⟩
            rw [mem_complOfDual_iff, map_sub, projOfDual_coe_eq_self b hf, sub_self]
        have hTAT_eq_T : T * A * T = T := by
          refine ContinuousLinearMap.ext fun w ↦ ?_
          obtain ⟨y, z, rfl⟩ := hdecomp w
          have hTz : T (z : X) = 0 := liftMat_compl b f M z
          have hTATz : (T * A * T) (z : X) = 0 := by
            simp only [mul_apply_eq_comp, hTz, map_zero]
          have hTATy : (T * A * T) (y : X) = T (y : X) := by
            rw [← b.sum_repr y, Submodule.coe_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Submodule.coe_smul, map_smul]
            congr 1
            rcases j with ⟨_ | _ | _ | j, hj⟩
            · have h0 : T (b ⟨0, hj⟩ : X) = 0 := hTb ⟨0, hj⟩
              simp only [mul_apply_eq_comp, h0, map_zero]
            · have hb0 : (b ⟨0, by omega⟩ : X) = x := by simpa using hb ⟨0, by omega⟩
              have hb1 : (b ⟨1, hj⟩ : X) = A x := by simpa using hb ⟨1, hj⟩
              have h1 : T (b ⟨1, hj⟩ : X) = (b ⟨0, by omega⟩ : X) := hTb ⟨1, hj⟩
              simp only [mul_apply_eq_comp, h1, hb0, ← hb1]
            · have hb1 : (b ⟨1, by omega⟩ : X) = A x := by simpa using hb ⟨1, by omega⟩
              have hb2 : (b ⟨2, hj⟩ : X) = A (A x) := by simpa using hb ⟨2, hj⟩
              have h2 : T (b ⟨2, hj⟩ : X) = (b ⟨1, by omega⟩ : X) := hTb ⟨2, hj⟩
              simp only [mul_apply_eq_comp, h2, hb1, ← hb2]
            · omega
          rw [map_add, map_add, hTATy, hTATz, hTz, add_zero]
        have hT3 : T ^ 3 = 0 := by
          refine ContinuousLinearMap.ext fun w ↦ ?_
          obtain ⟨y, z, rfl⟩ := hdecomp w
          have hTz : T (z : X) = 0 := liftMat_compl b f M z
          have hT3z : (T ^ 3) (z : X) = 0 := by
            simp only [pow_three, mul_apply_eq_comp, hTz, map_zero]
          have hT3y : (T ^ 3) (y : X) = 0 := by
            rw [← b.sum_repr y, Submodule.coe_sum, map_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [Submodule.coe_smul, map_smul]
            have h0 : T (b 0 : X) = 0 := hTb 0
            have h1 : T (b 1 : X) = (b 0 : X) := hTb 1
            have h2 : T (b 2 : X) = (b 1 : X) := hTb 2
            fin_cases j <;> simp [pow_three, mul_apply_eq_comp, h0, h1, h2]
          rw [map_add, hT3y, hT3z, add_zero, zero_apply]
        have hT2_ne : T ^ 2 ≠ 0 := fun h0 ↦ by
          have h2 : (T ^ 2) (b 2 : X) = (b 0 : X) := by
            have h1 : T (b 1 : X) = (b 0 : X) := hTb 1
            have h2' : T (b 2 : X) = (b 1 : X) := hTb 2
            simp [sq, mul_apply_eq_comp, h1, h2']
          rw [h0, zero_apply, hb 0] at h2
          exact hli.ne_zero 0 h2.symm
        have hnc : nilpotencyClass T = 3 :=
          nilpotencyClass_eq_succ_iff.mpr ⟨hT3, by simpa using hT2_ne⟩
        obtain ⟨ha3, hd3⟩ := operatorAscent_and_descent_of_isNilpotent ⟨3, hT3⟩
        rw [hnc] at ha3 hd3
        refine ⟨(T : X →L[𝕜] X), Or.inr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
        · rw [hTAT_eq_T, ha3]; decide
        · rw [hTAT_eq_T, ha3]; decide
        · rw [hTAT_eq_T, hd3]; decide
        · rw [hTAT_eq_T, hd3]; decide
      · push Not at h3
        obtain ⟨hA_int, hA_deg_le⟩ :=
          exists_isIntegral_natDegree_le_two_of_forall_not_linIndep3 hX h3
        have hA_deg : (minpoly 𝕜 A).natDegree = 2 := by
          have hpos : 0 < (minpoly 𝕜 A).natDegree := minpoly.natDegree_pos hA_int
          have hne1 : (minpoly 𝕜 A).natDegree ≠ 1 := fun h1 ↦ by
            set p := minpoly 𝕜 A
            have hp_sum : p =
                Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
              conv_lhs => rw [Polynomial.as_sum_range' p 2 (by omega)]
              simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
            have hp1 : p.coeff 1 = 1 := by rw [← h1]; exact (minpoly.monic hA_int).leadingCoeff
            have haeval : Polynomial.aeval A p = 0 := minpoly.aeval 𝕜 A
            rw [hp_sum, hp1] at haeval
            simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
              Algebra.algebraMap_eq_smul_one, one_smul, one_mul] at haeval
            exact hsc (-p.coeff 0) ((eq_neg_of_add_eq_zero_right haeval).trans (neg_smul _ _).symm)
          omega
        have hrk_ne0 : Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) ≠ 0 := fun hrk0 ↦
          hA0 (ContinuousLinearMap.ext fun y ↦
            LinearMap.congr_fun (LinearMap.range_eq_bot.mp (Submodule.rank_eq_zero.mp hrk0)) y)
        have hA_rk : 1 < Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) := by
          have h1le : 1 ≤ Module.rank 𝕜 (LinearMap.range (A : Module.End 𝕜 X)) :=
            Cardinal.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hrk_ne0)
          exact lt_of_le_of_ne h1le (Ne.symm hnrk)
        obtain ⟨N, hN⟩ := lemma_tech_i hX hA_int hA_deg hA_rk
        rcases hN with ⟨had, hne1, hne2⟩ | ⟨had, hne1, hne2⟩
        · exact ⟨N, Or.inr ⟨⟨hne1, hne2⟩, ⟨had ▸ hne1, had ▸ hne2⟩⟩⟩
        · exact ⟨N, Or.inl ⟨⟨hne1, hne2⟩, ⟨had ▸ hne1, had ▸ hne2⟩⟩⟩
  refine ⟨⟨fun hro T ↦ ?_, fun hall ↦ ?_⟩, ⟨fun hro T ↦ ?_, fun hall ↦ ?_⟩⟩
  · rw [isRankOneOp_def] at hro
    have hrkATA : Module.rank 𝕜 (LinearMap.range ((A * T * A : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 :=
      (rank_mul_left_le A (T * A)).trans (le_of_eq hro)
    have hrkTAT : Module.rank 𝕜 (LinearMap.range ((T * A * T : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 :=
      (rank_mul_left_le (T * A) T).trans ((rank_mul_right_le T A).trans (le_of_eq hro))
    exact ⟨(ascent_and_descent_in_one_two_of_rank_le_one hX hrkATA).1,
      (ascent_and_descent_in_one_two_of_rank_le_one hX hrkTAT).1⟩
  · by_contra hnrk
    obtain ⟨T, ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩⟩ := hnot_rk1 hnrk
    · rcases (hall T).1 with h | h
      · exact h1 h
      · exact h2 h
    · rcases (hall T).2 with h | h
      · exact h1 h
      · exact h2 h
  · rw [isRankOneOp_def] at hro
    have hrkATA : Module.rank 𝕜 (LinearMap.range ((A * T * A : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 :=
      (rank_mul_left_le A (T * A)).trans (le_of_eq hro)
    have hrkTAT : Module.rank 𝕜 (LinearMap.range ((T * A * T : X →L[𝕜] X) : Module.End 𝕜 X)) ≤ 1 :=
      (rank_mul_left_le (T * A) T).trans ((rank_mul_right_le T A).trans (le_of_eq hro))
    exact ⟨(ascent_and_descent_in_one_two_of_rank_le_one hX hrkATA).2,
      (ascent_and_descent_in_one_two_of_rank_le_one hX hrkTAT).2⟩
  · by_contra hnrk
    obtain ⟨T, ⟨_, ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩⟩⟩ := hnot_rk1 hnrk
    · rcases (hall T).1 with h | h
      · exact h1 h
      · exact h2 h
    · rcases (hall T).2 with h | h
      · exact h1 h
      · exact h2 h

end LemmaRk1

/-! ### 3. Characterization of Nonzero Multiples of Rank-One Idempotents (Lemma 2.9) -/

section LemmaP1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Lemma 2.9**: for a rank-one operator $A \in \mathcal{B}(\mathcal{X})$ on a
real or complex Banach space $\mathcal{X}$ with $\dim \mathcal{X} \ge 3$,
$A \in \mathbb{F}\mathcal{P}_1(\mathcal{X})$ (equivalently $A \notin \mathcal{N}_1(\mathcal{X})$)
if and only if $\alpha(ATA) = 1$ for every $T \in \mathcal{B}(\mathcal{X})$, if and only if
$\delta(ATA) = 1$ for every $T \in \mathcal{B}(\mathcal{X})$. -/
theorem lemma_p1 (hX : 3 ≤ Module.rank 𝕜 X) {A : X →L[𝕜] X} (hA : IsRankOneOp A) :
    ((∃ c : 𝕜, ∃ P ∈ rankOneIdempotents 𝕜 X, c ≠ 0 ∧ A = c • P) ↔
      ∀ T : X →L[𝕜] X, operatorAscent (A * T * A) = 1) ∧
    ((∃ c : 𝕜, ∃ P ∈ rankOneIdempotents 𝕜 X, c ≠ 0 ∧ A = c • P) ↔
      ∀ T : X →L[𝕜] X, operatorDescent (A * T * A) = 1) := by
  have hnt : Nontrivial X := rank_pos_iff_nontrivial (R := 𝕜).mp (lt_of_lt_of_le (by norm_num) hX)
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp A).mp hA
  have hnot_idem : ¬ (∃ c : 𝕜, ∃ P ∈ rankOneIdempotents 𝕜 X, c ≠ 0 ∧ rankOneOp x f = c • P) →
      ∃ T : X →L[𝕜] X,
        operatorAscent (rankOneOp x f * T * rankOneOp x f) ≠ 1 ∧
        operatorDescent (rankOneOp x f * T * rankOneOp x f) ≠ 1 := by
    intro hnot
    have hfx : f x = 0 := by
      by_contra hfx0
      refine hnot ⟨f x, rankOneOp x ((f x)⁻¹ • f), ?_, hfx0, ?_⟩
      · rw [rankOneOp_mem_rankOneIdempotents_iff]
        refine ⟨hx, fun h0 ↦ hf ?_, ?_⟩
        · have h1 := congrArg ((f x) • ·) h0
          rw [smul_smul, mul_inv_cancel₀ hfx0, one_smul] at h1
          exact h1.trans (smul_zero (f x) : (f x) • (0 : StrongDual 𝕜 X) = 0)
        · simp [inv_mul_cancel₀ hfx0]
      · ext y; simp [smul_smul, mul_inv_cancel_left₀ hfx0]
    obtain ⟨y, hy⟩ : ∃ y : X, f y ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (ContinuousLinearMap.ext hall)
    obtain ⟨g, _, hgx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
    let g₁ : StrongDual 𝕜 X := ((‖x‖ : 𝕜)⁻¹) • g
    have hg₁x : g₁ x = 1 := by
      have hnorm : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
      simp [g₁, hgx, inv_mul_cancel₀ hnorm]
    let T : X →L[𝕜] X := rankOneOp y g₁
    have hATA : rankOneOp x f * T * rankOneOp x f = (f y) • rankOneOp x f := by
      ext z
      simp [T, mul_apply_eq_comp, rankOneOp_apply, hg₁x, smul_smul, mul_comm]
    have hmem : rankOneOp x f ∈ rankOneNilpotents 𝕜 X :=
      (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩
    refine ⟨(T : X →L[𝕜] X), ?_, ?_⟩
    · rw [hATA, operatorAscent_smul hy,
        (mem_rankOneNilpotents_iff_operatorAscent_eq_two (le_of_eq hA)).mp hmem]; decide
    · rw [hATA, operatorDescent_smul hy,
        (mem_rankOneNilpotents_iff_operatorDescent_eq_two (le_of_eq hA)).mp hmem]; decide
  have hP_ne1 : ∀ P ∈ rankOneIdempotents 𝕜 X, P ≠ 1 := fun P hP h1 ↦ by
    have hrk1 : Module.rank 𝕜 X ≤ 1 := by
      have hPrk := le_of_eq hP.1
      rw [h1] at hPrk
      have htop : LinearMap.range ((1 : X →L[𝕜] X) : Module.End 𝕜 X) = ⊤ :=
        LinearMap.range_eq_top.mpr fun z ↦ ⟨z, rfl⟩
      rw [htop, rank_top] at hPrk
      exact hPrk
    have h31 : (3 : Cardinal) ≤ 1 := hX.trans hrk1
    norm_num at h31
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨c, P, hP, hc, hAP⟩ T
    obtain ⟨u, g, hu, hg, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp P).mp hP.1
    have hgu : g u = 1 := ((rankOneOp_mem_rankOneIdempotents_iff u g).mp hP).2.2
    have hATA : (c • rankOneOp u g) * T * (c • rankOneOp u g) =
        (c ^ 2 * g (T u)) • rankOneOp u g := by
      ext z
      simp [mul_apply_eq_comp, rankOneOp_apply, smul_smul, sq, mul_assoc, mul_comm (g z)]
    rw [hAP, hATA]
    by_cases h0 : c ^ 2 * g (T u) = 0
    · rw [h0, zero_smul]; exact operatorAscent_zero
    · rw [operatorAscent_smul h0]
      exact (operatorAscent_and_descent_of_idempotent hP.2 (hP_ne1 _ hP)).1
  · intro hall; by_contra hnot
    obtain ⟨T, h1, _⟩ := hnot_idem hnot
    exact h1 (hall T)
  · rintro ⟨c, P, hP, hc, hAP⟩ T
    obtain ⟨u, g, hu, hg, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp P).mp hP.1
    have hgu : g u = 1 := ((rankOneOp_mem_rankOneIdempotents_iff u g).mp hP).2.2
    have hATA : (c • rankOneOp u g) * T * (c • rankOneOp u g) =
        (c ^ 2 * g (T u)) • rankOneOp u g := by
      ext z
      simp [mul_apply_eq_comp, rankOneOp_apply, smul_smul, sq, mul_assoc, mul_comm (g z)]
    rw [hAP, hATA]
    by_cases h0 : c ^ 2 * g (T u) = 0
    · rw [h0, zero_smul]; exact operatorDescent_zero
    · rw [operatorDescent_smul h0]
      exact (operatorAscent_and_descent_of_idempotent hP.2 (hP_ne1 _ hP)).2
  · intro hall; by_contra hnot
    obtain ⟨T, _, h2⟩ := hnot_idem hnot
    exact h2 (hall T)

end LemmaP1

end Papers.arxiv_2402_19130
