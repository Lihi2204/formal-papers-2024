module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana and Hunduma Legesse
Geleta, "Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc", arXiv:2410.22045
(v1), https://arxiv.org/abs/2410.22045v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2410_22045/README.md.
-/

public import Papers.arxiv_2410_22045.IntegralMeans

import Mathlib.Analysis.PSeries

/-!
# Bounded Harmonic Functions $H_h^\infty(\mathbb{D})$ and Inclusion into $H_h^2(\mathbb{D})$

This module formalizes the bounded-space corollary from Section 3 of Tseganesh Getachew Gebrehana
and Hunduma Legesse Geleta, *"Hilbert Space of Complex-Valued Harmonic Functions in the Unit
Disc"* (`arXiv:2410.22045v1`), constructing the Banach space $H_h^\infty(\mathbb{D})$ of bounded
complex-valued harmonic functions on the open unit disc `Metric.ball (0 : ℂ) 1`, proving the
set-theoretic and contractive linear inclusion $H_h^\infty(\mathbb{D}) \hookrightarrow
H_h^2(\mathbb{D})$, establishing strictness via $\sum_{n=1}^\infty z^n / n$, and documenting
the squared-norm discrepancy in the source proof display.

## Main declarations

* `Papers.arxiv_2410_22045.MemBoundedHarmonicSpace`,
  `Papers.arxiv_2410_22045.BoundedHarmonicSpace`: membership predicate and Banach space
  carrier for $H_h^\infty(\mathbb{D})$ equipped with the supremum norm.
* `MemBoundedHarmonicSpace.memHarmonicHardySpace`,
  `subset_memHarmonicHardySpace_of_memBoundedHarmonicSpace`,
  `BoundedHarmonicSpace.toHarmonicHardySpaceCLM`,
  `BoundedHarmonicSpace.norm_toHarmonicHardySpaceCLM_le`,
  `BoundedHarmonicSpace.opNorm_toHarmonicHardySpaceCLM_le_one`,
  `BoundedHarmonicSpace.toHarmonicHardySpaceCLM_injective`,
  `BoundedHarmonicSpace.instCompleteSpace`: inclusion $H_h^\infty(\mathbb{D}) \subseteq
  H_h^2(\mathbb{D})$, continuous linear contraction with operator norm at most `1`, and
  completeness of $H_h^\infty(\mathbb{D})$.
* `Papers.arxiv_2410_22045.BoundedHarmonicSpace.exists_norm_gt_norm_sq`: counterexample
  showing that the unsquared limit $\lim_{r \to 1^-} M_2(f, r) = \|f\|_{H_h^2}$ can exceed
  $\|f\|_{H_h^\infty}^2$ (e.g. $f \equiv 1/2$).
* `Papers.arxiv_2410_22045.exists_memHarmonicHardySpace_not_memBoundedHarmonicSpace`: explicit
  strictness witness $f(z) = \sum_{n=1}^\infty z^n / n \in H_h^2(\mathbb{D}) \setminus
  H_h^\infty(\mathbb{D})$.

## Source correspondence

Corresponds to `arXiv:2410.22045v1`, Section 3, Corollary (`main.tex`, lines 204–215):

* `MemBoundedHarmonicSpace`, `MemBoundedHarmonicSpace.memHarmonicHardySpace`,
  `subset_memHarmonicHardySpace_of_memBoundedHarmonicSpace`, `BoundedHarmonicSpace`,
  `BoundedHarmonicSpace.toHarmonicHardySpaceCLM`,
  `BoundedHarmonicSpace.norm_toHarmonicHardySpaceCLM_le`,
  `exists_memHarmonicHardySpace_not_memBoundedHarmonicSpace`.

## Formalization Notes

* **Missing square in the corollary proof display (`main.tex`, line 212)**:
  From $M_2^2(f, r) \leq \|f\|_{H_h^\infty}^2$, the proof of the corollary writes
  $\lim_{r \to 1^-} M_2(f, r) \leq \|f\|_{H_h^\infty}^2$. For the constant function $f \equiv 1/2$,
  $\lim_{r \to 1^-} M_2(f, r) = \|f\|_{H_h^2} = 1/2 > 1/4 = \|f\|_{H_h^\infty}^2$
  (`BoundedHarmonicSpace.exists_norm_gt_norm_sq`). Taking square roots yields the sharp
  contraction $\|f\|_{H_h^2} = \lim_{r \to 1^-} M_2(f, r) \leq \|f\|_{H_h^\infty}$
  (`BoundedHarmonicSpace.norm_toHarmonicHardySpaceCLM_le`).
-/

public section

namespace Papers.arxiv_2410_22045

open Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Membership predicate and inclusion into `MemHarmonicHardySpace` -/

/-- Membership predicate for the space $H_h^\infty(\mathbb{D})$ of bounded complex-valued harmonic
functions on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
def MemBoundedHarmonicSpace (f : ball (0 : ℂ) 1 → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
    (∀ z : ball (0 : ℂ) 1, F z = f z) ∧
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖)

/-- Definitional unfolding of `MemBoundedHarmonicSpace`. -/
lemma memBoundedHarmonicSpace_def (f : ball (0 : ℂ) 1 → ℂ) :
    MemBoundedHarmonicSpace f =
      (∃ F : ℂ → ℂ,
        HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
        (∀ z : ball (0 : ℂ) 1, F z = f z) ∧
        BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖)) := by rfl

/-- Characterization of `MemBoundedHarmonicSpace`. -/
@[simp, grind =]
lemma memBoundedHarmonicSpace_iff {f : ball (0 : ℂ) 1 → ℂ} :
    MemBoundedHarmonicSpace f ↔
      ∃ F : ℂ → ℂ,
        HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
        (∀ z : ball (0 : ℂ) 1, F z = f z) ∧
        BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖) := by rfl

/-- Zero function belongs to `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.zero : MemBoundedHarmonicSpace 0 :=
  ⟨0, harmonicOnNhd_const 0, fun _ ↦ rfl, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩

/-- Constant functions belong to `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.const (c : ℂ) :
    MemBoundedHarmonicSpace (fun _ : ball (0 : ℂ) 1 ↦ c) :=
  ⟨fun _ ↦ c, harmonicOnNhd_const c, fun _ ↦ rfl, ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

/-- Pointwise sum in `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.add {f g : ball (0 : ℂ) 1 → ℂ}
    (hf : MemBoundedHarmonicSpace f) (hg : MemBoundedHarmonicSpace g) :
    MemBoundedHarmonicSpace (f + g) := by
  obtain ⟨F, hF, hFeq, M₁, hM₁⟩ := hf
  obtain ⟨G, hG, hGeq, M₂, hM₂⟩ := hg
  refine ⟨F + G, hF.add hG, fun z ↦ ?_, ⟨M₁ + M₂, ?_⟩⟩
  · simp [hFeq z, hGeq z]
  · rintro _ ⟨z, rfl⟩
    have hm₁ : ‖f z‖ ≤ M₁ := hM₁ ⟨z, rfl⟩
    have hm₂ : ‖g z‖ ≤ M₂ := hM₂ ⟨z, rfl⟩
    exact (norm_add_le (f z) (g z)).trans (add_le_add hm₁ hm₂)

/-- Pointwise complex scalar multiplication in `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.smul (c : ℂ) {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemBoundedHarmonicSpace f) : MemBoundedHarmonicSpace (c • f) := by
  obtain ⟨F, hF, hFeq, M, hM⟩ := hf
  let mulC : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  have hmul_harm : HarmonicOnNhd (mulC ∘ F) (ball (0 : ℂ) 1) := hF.comp_CLM mulC
  refine ⟨mulC ∘ F, hmul_harm, fun z ↦ ?_, ⟨‖c‖ * M, ?_⟩⟩
  · simp [mulC, hFeq z]
  · rintro _ ⟨z, rfl⟩
    have hm : ‖f z‖ ≤ M := hM ⟨z, rfl⟩
    change ‖(c • f) z‖ ≤ ‖c‖ * M
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg c)

/-- Pointwise negation in `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.neg {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemBoundedHarmonicSpace f) : MemBoundedHarmonicSpace (-f) := by
  convert hf.smul (-1 : ℂ) using 1
  ext; simp

/-- Pointwise difference in `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.sub {f g : ball (0 : ℂ) 1 → ℂ}
    (hf : MemBoundedHarmonicSpace f) (hg : MemBoundedHarmonicSpace g) :
    MemBoundedHarmonicSpace (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Pointwise `ℕ`-scalar multiple in `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.nsmul (n : ℕ) {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemBoundedHarmonicSpace f) : MemBoundedHarmonicSpace (n • f) := by
  convert hf.smul (n : ℂ) using 1
  ext; simp

/-- Pointwise `ℤ`-scalar multiple in `MemBoundedHarmonicSpace`. -/
theorem MemBoundedHarmonicSpace.zsmul (n : ℤ) {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemBoundedHarmonicSpace f) : MemBoundedHarmonicSpace (n • f) := by
  convert hf.smul (n : ℂ) using 1
  ext; simp

/-- Set inclusion $H_h^\infty(\mathbb{D}) \subseteq H_h^2(\mathbb{D})$: every bounded harmonic
function on the open unit disc belongs to `MemHarmonicHardySpace`. -/
theorem MemBoundedHarmonicSpace.memHarmonicHardySpace {f : ball (0 : ℂ) 1 → ℂ}
    (hf : MemBoundedHarmonicSpace f) : MemHarmonicHardySpace f := by
  obtain ⟨F, hF_harm, hFeq, hbdd⟩ := hf
  let M : ℝ := sSup (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖)
  have hM : 0 ≤ M :=
    (norm_nonneg (f ⟨0, mem_ball_self one_pos⟩)).trans
      (le_csSup hbdd ⟨⟨0, mem_ball_self one_pos⟩, rfl⟩)
  have hFbdd : ∀ z : ball (0 : ℂ) 1, ‖F z‖ ≤ M := fun z ↦ by
    rw [hFeq z]
    exact le_csSup hbdd ⟨z, rfl⟩
  have hmem_rest : MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F) :=
    memHarmonicHardySpace_domRestrict_iff_bdd_harmonicIntegralMean.mpr
      ⟨hF_harm, M, hM, fun r hr ↦ harmonicIntegralMean_le_of_bdd_unitDisc hF_harm hM hFbdd hr⟩
  have hdom : (ball (0 : ℂ) 1).domRestrict F = f := funext fun z ↦ hFeq z
  rwa [hdom] at hmem_rest

/-- Set-theoretic inclusion `{f | MemBoundedHarmonicSpace f} ⊆ {f | MemHarmonicHardySpace f}`. -/
theorem subset_memHarmonicHardySpace_of_memBoundedHarmonicSpace :
    {f : ball (0 : ℂ) 1 → ℂ | MemBoundedHarmonicSpace f} ⊆
      {f : ball (0 : ℂ) 1 → ℂ | MemHarmonicHardySpace f} :=
  fun _ hf ↦ hf.memHarmonicHardySpace

/-! ### Banach space $H_h^\infty(\mathbb{D})$ and contractive inclusion -/

/-- The Banach space $H_h^\infty(\mathbb{D})$ of bounded complex-valued harmonic functions on
`Metric.ball (0 : ℂ) 1`. -/
@[ext]
structure BoundedHarmonicSpace where
  /-- Underlying bounded harmonic function on `Metric.ball (0 : ℂ) 1`. -/
  toFun : ball (0 : ℂ) 1 → ℂ
  /-- Membership witness certifying harmonicity on `Metric.ball (0 : ℂ) 1` and boundedness. -/
  mem_boundedHarmonicSpace : MemBoundedHarmonicSpace toFun

namespace BoundedHarmonicSpace

/-- `FunLike` instance coercing `BoundedHarmonicSpace` elements to functions on
`Metric.ball (0 : ℂ) 1`. -/
instance instFunLike : FunLike BoundedHarmonicSpace (ball (0 : ℂ) 1) ℂ where
  coe f := f.toFun
  coe_injective _ _ h := BoundedHarmonicSpace.ext h

/-- Coercion of `BoundedHarmonicSpace.mk` agrees with the underlying function. -/
@[simp]
theorem coe_mk (f : ball (0 : ℂ) 1 → ℂ) (hf : MemBoundedHarmonicSpace f) :
    ((⟨f, hf⟩ : BoundedHarmonicSpace) : ball (0 : ℂ) 1 → ℂ) = f := by rfl

/-- `f.toFun` agrees with the `FunLike` coercion of `f : BoundedHarmonicSpace`. -/
theorem toFun_eq_coe (f : BoundedHarmonicSpace) :
    f.toFun = (f : ball (0 : ℂ) 1 → ℂ) := by rfl

/-- Pointwise `AddCommGroup` structure on `BoundedHarmonicSpace`. -/
noncomputable instance instAddCommGroup : AddCommGroup BoundedHarmonicSpace where
  zero := ⟨0, MemBoundedHarmonicSpace.zero⟩
  add f g := ⟨f + g, f.mem_boundedHarmonicSpace.add g.mem_boundedHarmonicSpace⟩
  neg f := ⟨-f, f.mem_boundedHarmonicSpace.neg⟩
  sub f g := ⟨f - g, f.mem_boundedHarmonicSpace.sub g.mem_boundedHarmonicSpace⟩
  nsmul n f := ⟨n • f, f.mem_boundedHarmonicSpace.nsmul n⟩
  zsmul n f := ⟨n • f, f.mem_boundedHarmonicSpace.zsmul n⟩
  add_assoc _ _ _ := BoundedHarmonicSpace.ext (add_assoc _ _ _)
  zero_add _ := BoundedHarmonicSpace.ext (zero_add _)
  add_zero _ := BoundedHarmonicSpace.ext (add_zero _)
  nsmul_zero _ := BoundedHarmonicSpace.ext (zero_smul ℕ _)
  nsmul_succ n _ := BoundedHarmonicSpace.ext (succ_nsmul _ n)
  zsmul_zero' _ := BoundedHarmonicSpace.ext (zero_smul ℤ _)
  zsmul_succ' n _ := BoundedHarmonicSpace.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := BoundedHarmonicSpace.ext (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := BoundedHarmonicSpace.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := BoundedHarmonicSpace.ext (neg_add_cancel _)
  add_comm _ _ := BoundedHarmonicSpace.ext (add_comm _ _)

/-- Coercion of `0 : BoundedHarmonicSpace`. -/
@[simp]
theorem coe_zero : ((0 : BoundedHarmonicSpace) : ball (0 : ℂ) 1 → ℂ) = 0 := by rfl

/-- Coercion of `f + g` in `BoundedHarmonicSpace`. -/
@[simp]
theorem coe_add (f g : BoundedHarmonicSpace) :
    ((f + g : BoundedHarmonicSpace) : ball (0 : ℂ) 1 → ℂ) = f + g := by rfl

/-- Coercion of `-f` in `BoundedHarmonicSpace`. -/
@[simp]
theorem coe_neg (f : BoundedHarmonicSpace) :
    ((-f : BoundedHarmonicSpace) : ball (0 : ℂ) 1 → ℂ) = -f := by rfl

/-- Coercion of `f - g` in `BoundedHarmonicSpace`. -/
@[simp]
theorem coe_sub (f g : BoundedHarmonicSpace) :
    ((f - g : BoundedHarmonicSpace) : ball (0 : ℂ) 1 → ℂ) = f - g := by rfl

/-- Pointwise `Module ℂ` structure on `BoundedHarmonicSpace`. -/
noncomputable instance instModuleComplex : Module ℂ BoundedHarmonicSpace where
  smul c f := ⟨c • f, f.mem_boundedHarmonicSpace.smul c⟩
  one_smul _ := BoundedHarmonicSpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := BoundedHarmonicSpace.ext (mul_smul _ _ _)
  smul_zero _ := BoundedHarmonicSpace.ext (smul_zero _)
  smul_add _ _ _ := BoundedHarmonicSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := BoundedHarmonicSpace.ext (add_smul _ _ _)
  zero_smul _ := BoundedHarmonicSpace.ext (zero_smul ℂ _)

/-- Coercion of `c • f` in `BoundedHarmonicSpace`. -/
@[simp]
theorem coe_smul (c : ℂ) (f : BoundedHarmonicSpace) :
    ((c • f : BoundedHarmonicSpace) : ball (0 : ℂ) 1 → ℂ) = c • f := by rfl

/-- Supremum norm `‖f‖ = sSup (Set.range fun z : ball 0 1 ↦ ‖f z‖)` on
`BoundedHarmonicSpace`. -/
noncomputable instance instNorm : Norm BoundedHarmonicSpace where
  norm f := sSup (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖)

/-- Definitional formula for the norm on `BoundedHarmonicSpace`. -/
theorem norm_def (f : BoundedHarmonicSpace) :
    ‖f‖ = sSup (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖) := by rfl

private lemma bddAbove_range_norm (f : BoundedHarmonicSpace) :
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖f z‖) := by
  obtain ⟨_, _, _, hbdd⟩ := f.mem_boundedHarmonicSpace
  exact hbdd

/-- Pointwise bound `‖f z‖ ≤ ‖f‖` for `f : BoundedHarmonicSpace`. -/
theorem norm_coe_le_norm (f : BoundedHarmonicSpace) (z : ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖f‖ :=
  le_csSup (bddAbove_range_norm f) ⟨z, rfl⟩

/-- Supremum characterization `‖f‖ ≤ M ↔ ∀ z : ball 0 1, ‖f z‖ ≤ M` for
`f : BoundedHarmonicSpace`. -/
theorem norm_le_iff {f : BoundedHarmonicSpace} {M : ℝ} :
    ‖f‖ ≤ M ↔ ∀ z : ball (0 : ℂ) 1, ‖f z‖ ≤ M := by
  refine ⟨fun h z ↦ (f.norm_coe_le_norm z).trans h, fun h ↦ ?_⟩
  rw [norm_def]
  refine csSup_le ⟨‖f ⟨0, mem_ball_self one_pos⟩‖, ⟨_, rfl⟩⟩ ?_
  rintro _ ⟨z, rfl⟩
  exact h z

/-- The supremum functional on `BoundedHarmonicSpace` satisfies `NormedSpace.Core`. -/
theorem isNorm_boundedHarmonicSpace : NormedSpace.Core ℂ BoundedHarmonicSpace where
  norm_nonneg f :=
    (norm_nonneg (f ⟨0, mem_ball_self one_pos⟩)).trans
      (f.norm_coe_le_norm ⟨0, mem_ball_self one_pos⟩)
  norm_smul c f := by
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, norm_zero, zero_mul, norm_def]
      have hrange : (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖(0 : BoundedHarmonicSpace) z‖) = {0} := by
        ext x; simp [coe_zero]
      rw [hrange, csSup_singleton]
    · have h1 : ‖c • f‖ ≤ ‖c‖ * ‖f‖ := by
        rw [norm_le_iff]
        intro z
        rw [coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z) (norm_nonneg c)
      have h2 : ‖c‖ * ‖f‖ ≤ ‖c • f‖ := by
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hcpos, norm_le_iff]
        intro z
        rw [le_div_iff₀' hcpos, ← norm_mul, ← smul_eq_mul, ← Pi.smul_apply, ← coe_smul]
        exact (c • f).norm_coe_le_norm z
      exact le_antisymm h1 h2
  norm_triangle f g := by
    rw [norm_le_iff]
    intro z
    rw [coe_add, Pi.add_apply]
    exact (norm_add_le (f z) (g z)).trans (add_le_add (f.norm_coe_le_norm z) (g.norm_coe_le_norm z))
  norm_eq_zero_iff f := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · refine DFunLike.ext f 0 fun z ↦ ?_
      have hle : ‖f z‖ ≤ 0 := h0 ▸ f.norm_coe_le_norm z
      have heq : ‖f z‖ = 0 := le_antisymm hle (norm_nonneg _)
      simpa [coe_zero] using norm_eq_zero.mp heq
    · subst h0
      rw [norm_def]
      have hrange : (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖(0 : BoundedHarmonicSpace) z‖) = {0} := by
        ext x; simp [coe_zero]
      rw [hrange, csSup_singleton]

/-- `NormedAddCommGroup` structure on `BoundedHarmonicSpace`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup BoundedHarmonicSpace :=
  NormedAddCommGroup.ofCore isNorm_boundedHarmonicSpace

/-- `NormedSpace ℂ` structure on `BoundedHarmonicSpace`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ BoundedHarmonicSpace :=
  NormedSpace.ofCore isNorm_boundedHarmonicSpace

/-- Constant function `z ↦ c` in `BoundedHarmonicSpace`. -/
def const (c : ℂ) : BoundedHarmonicSpace :=
  ⟨fun _ ↦ c, MemBoundedHarmonicSpace.const c⟩

/-- Pointwise evaluation of `const c` in `BoundedHarmonicSpace`. -/
@[simp, grind =]
theorem const_apply (c : ℂ) (z : ball (0 : ℂ) 1) : const c z = c := by rfl

/-- Supremum norm of `const c` in `BoundedHarmonicSpace` equals `‖c‖`. -/
@[simp, grind =]
theorem norm_const (c : ℂ) : ‖const c‖ = ‖c‖ := by
  refine le_antisymm (norm_le_iff.mpr fun z ↦ by simp) ?_
  simpa using (const c).norm_coe_le_norm ⟨0, mem_ball_self one_pos⟩

/-- `ℂ`-linear inclusion of `BoundedHarmonicSpace` into `HarmonicHardySpace`. -/
noncomputable def toHarmonicHardySpaceLM : BoundedHarmonicSpace →ₗ[ℂ] HarmonicHardySpace where
  toFun f := ⟨f, f.mem_boundedHarmonicSpace.memHarmonicHardySpace⟩
  map_add' f g := by
    apply RKHS.ext
    intro z
    rw [RKHS.coe_add, Pi.add_apply, ← HarmonicHardySpace.toFun_eq_coe,
      ← HarmonicHardySpace.toFun_eq_coe, ← HarmonicHardySpace.toFun_eq_coe]
    rfl
  map_smul' c f := by
    apply RKHS.ext
    intro z
    rw [RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, ← HarmonicHardySpace.toFun_eq_coe,
      ← HarmonicHardySpace.toFun_eq_coe]
    rfl

/-- Norm contraction bound `‖toHarmonicHardySpaceLM f‖ ≤ ‖f‖`. -/
theorem norm_toHarmonicHardySpaceLM_le (f : BoundedHarmonicSpace) :
    ‖toHarmonicHardySpaceLM f‖ ≤ ‖f‖ := by
  obtain ⟨F, hF_harm, hFeq, _⟩ := f.mem_boundedHarmonicSpace
  have hM : 0 ≤ ‖f‖ := norm_nonneg f
  have hFbdd : ∀ z : ball (0 : ℂ) 1, ‖F z‖ ≤ ‖f‖ := fun z ↦ by
    rw [hFeq z]
    exact f.norm_coe_le_norm z
  have hmean : ∀ r ∈ Ico (0 : ℝ) 1, harmonicIntegralMean F r ≤ ‖f‖ := fun r hr ↦
    harmonicIntegralMean_le_of_bdd_unitDisc hF_harm hM hFbdd hr
  have hmem_rest : MemHarmonicHardySpace ((ball (0 : ℂ) 1).domRestrict F) :=
    memHarmonicHardySpace_domRestrict_iff_bdd_harmonicIntegralMean.mpr
      ⟨hF_harm, ‖f‖, hM, hmean⟩
  have hle := norm_mk_domRestrict_le_of_harmonicIntegralMean_le hF_harm hM hmean hmem_rest
  have heq_hh : toHarmonicHardySpaceLM f = ⟨(ball (0 : ℂ) 1).domRestrict F, hmem_rest⟩ := by
    apply RKHS.ext
    intro z
    have h1 : (toHarmonicHardySpaceLM f) z = f z := by
      rw [← HarmonicHardySpace.toFun_eq_coe]
      rfl
    have h2 : (⟨(ball (0 : ℂ) 1).domRestrict F, hmem_rest⟩ : HarmonicHardySpace) z = F z := by
      rw [← HarmonicHardySpace.toFun_eq_coe]
      rfl
    exact h1.trans ((hFeq z).symm.trans h2.symm)
  rwa [heq_hh]

/-- Continuous linear contraction `BoundedHarmonicSpace →L[ℂ] HarmonicHardySpace`. -/
noncomputable def toHarmonicHardySpaceCLM : BoundedHarmonicSpace →L[ℂ] HarmonicHardySpace :=
  toHarmonicHardySpaceLM.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact norm_toHarmonicHardySpaceLM_le f

/-- Pointwise evaluation of `toHarmonicHardySpaceCLM f` agrees with `f`. -/
@[simp, grind =]
theorem toHarmonicHardySpaceCLM_apply (f : BoundedHarmonicSpace) (z : ball (0 : ℂ) 1) :
    toHarmonicHardySpaceCLM f z = f z := by
  change (toHarmonicHardySpaceLM f) z = f z
  rw [← HarmonicHardySpace.toFun_eq_coe]
  rfl

/-- Contraction bound `‖toHarmonicHardySpaceCLM f‖ ≤ ‖f‖`. -/
theorem norm_toHarmonicHardySpaceCLM_le (f : BoundedHarmonicSpace) :
    ‖toHarmonicHardySpaceCLM f‖ ≤ ‖f‖ :=
  norm_toHarmonicHardySpaceLM_le f

/-- Operator norm bound `‖toHarmonicHardySpaceCLM‖ ≤ 1`. -/
theorem opNorm_toHarmonicHardySpaceCLM_le_one :
    ‖toHarmonicHardySpaceCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Injectivity of `toHarmonicHardySpaceCLM`. -/
theorem toHarmonicHardySpaceCLM_injective : Function.Injective toHarmonicHardySpaceCLM := by
  intro f g hfg
  ext z
  have hz := congrArg (fun h : HarmonicHardySpace ↦ h z) hfg
  have hz' : f z = g z := by simpa only [toHarmonicHardySpaceCLM_apply] using hz
  exact hz'

/-- `BoundedHarmonicSpace` is a complete normed space, hence a complex Banach space. -/
instance instCompleteSpace : CompleteSpace BoundedHarmonicSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_H2 : CauchySeq (fun n : ℕ ↦ toHarmonicHardySpaceCLM (u n)) :=
    toHarmonicHardySpaceCLM.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy_H2
  have hpt : ∀ z : ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ u n z) atTop (𝓝 (g z)) := fun z ↦ by
    have hev := ((RKHS.continuous_eval_const (H := HarmonicHardySpace) z).tendsto g).comp hg
    simpa only [Function.comp_def, toHarmonicHardySpaceCLM_apply] using hev
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have hbdd_g : BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ ‖g z‖) := by
    refine ⟨‖u N₀‖ + 1, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hle_m : ∀ m ≥ N₀, ‖u m z‖ ≤ ‖u N₀‖ + 1 := fun m hm ↦ by
      have hd : ‖u m - u N₀‖ < 1 := by
        simpa only [dist_eq_norm] using hN₀ m hm N₀ le_rfl
      have hz_diff : ‖u m z - u N₀ z‖ ≤ ‖u m - u N₀‖ := by
        rw [← Pi.sub_apply, ← coe_sub]
        exact (u m - u N₀).norm_coe_le_norm z
      have htri : ‖u m z‖ ≤ ‖u m z - u N₀ z‖ + ‖u N₀ z‖ := norm_le_norm_sub_add _ _
      linarith [(u N₀).norm_coe_le_norm z]
    exact le_of_tendsto (hpt z).norm (eventually_atTop.mpr ⟨N₀, hle_m⟩)
  have hg_mem : MemBoundedHarmonicSpace (g : ball (0 : ℂ) 1 → ℂ) :=
    ⟨g.diskFunction, g.harmonicOnNhd_diskFunction, fun z ↦ g.diskFunction_coe z, hbdd_g⟩
  let gInf : BoundedHarmonicSpace := ⟨g, hg_mem⟩
  refine ⟨gInf, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle_half : ∀ z : ball (0 : ℂ) 1, ‖(u n - gInf) z‖ ≤ ε / 2 := fun z ↦ by
    have hpt_sub : Tendsto (fun m : ℕ ↦ ‖u n z - u m z‖) atTop (𝓝 ‖u n z - g z‖) :=
      (tendsto_const_nhds.sub (hpt z)).norm
    have hev_le : ∀ᶠ m in atTop, ‖u n z - u m z‖ ≤ ε / 2 := by
      refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
      have hd : ‖u n - u m‖ < ε / 2 := by
        simpa only [dist_eq_norm] using hN n hn m hm
      have hz_diff : ‖u n z - u m z‖ ≤ ‖u n - u m‖ := by
        rw [← Pi.sub_apply, ← coe_sub]
        exact (u n - u m).norm_coe_le_norm z
      exact hz_diff.trans hd.le
    exact le_of_tendsto hpt_sub hev_le
  have hnorm_le : ‖u n - gInf‖ ≤ ε / 2 := norm_le_iff.mpr hle_half
  linarith

/-- Counterexample to the unsquared-LHS / squared-RHS bound `lim_{r → 1⁻} M₂(f, r) ≤ ‖f‖_{H_h^∞}^2`:
for `f = const (1 / 2)`, `‖f‖ = 1 / 2` and `‖toHarmonicHardySpaceCLM f‖ = 1 / 2 > (1 / 2) ^ 2`. -/
theorem exists_norm_gt_norm_sq :
    ∃ f : BoundedHarmonicSpace,
      ‖f‖ = 1 / 2 ∧
      ‖toHarmonicHardySpaceCLM f‖ = 1 / 2 ∧
      Tendsto (harmonicIntegralMean (toHarmonicHardySpaceCLM f).diskFunction) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
      ¬ ‖toHarmonicHardySpaceCLM f‖ ≤ ‖f‖ ^ 2 := by
  refine ⟨const (1 / 2 : ℂ), ?_, ?_, ?_, ?_⟩
  · rw [norm_const]; norm_num
  · have heq : toHarmonicHardySpaceCLM (const (1 / 2 : ℂ)) = HarmonicHardySpace.const (1 / 2 : ℂ) :=
      RKHS.ext fun z ↦ by simp
    rw [heq, HarmonicHardySpace.norm_const]; norm_num
  · have heq :
        toHarmonicHardySpaceCLM (const (1 / 2 : ℂ)) = HarmonicHardySpace.const (1 / 2 : ℂ) :=
      RKHS.ext fun z ↦ by simp
    have hlim :=
      (toHarmonicHardySpaceCLM (const (1 / 2 : ℂ))).tendsto_harmonicIntegralMean_diskFunction
    have hnorm : ‖toHarmonicHardySpaceCLM (const (1 / 2 : ℂ))‖ = 1 / 2 := by
      rw [heq, HarmonicHardySpace.norm_const]; norm_num
    rwa [hnorm] at hlim
  · have heq : toHarmonicHardySpaceCLM (const (1 / 2 : ℂ)) = HarmonicHardySpace.const (1 / 2 : ℂ) :=
      RKHS.ext fun z ↦ by simp
    rw [heq, HarmonicHardySpace.norm_const, norm_const]
    norm_num

end BoundedHarmonicSpace

/-! ### Strictness witness $H_h^\infty(\mathbb{D}) \subsetneq H_h^2(\mathbb{D})$ -/

/-- Strict inclusion $H_h^\infty(\mathbb{D}) \subsetneq H_h^2(\mathbb{D})$: the analytic series
$f(z) = \sum_{n=1}^\infty \frac{z^n}{n}$ belongs to `MemHarmonicHardySpace` (since
$\sum_{n=1}^\infty n^{-2} < \infty$) but is unbounded on `Metric.ball 0 1` and hence does not
belong to `MemBoundedHarmonicSpace`. -/
theorem exists_memHarmonicHardySpace_not_memBoundedHarmonicSpace :
    ∃ f : ball (0 : ℂ) 1 → ℂ, MemHarmonicHardySpace f ∧ ¬ MemBoundedHarmonicSpace f := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 0 else 1 / (n : ℂ)
  let aR : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1 / (n : ℝ)
  have hsum_sq : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖(0 : ℕ → ℂ) n‖ ^ 2) := by
    have hinv2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hinv2
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a]
    · simp [a, hn]
  let f₀ : HarmonicHardySpace := HarmonicHardySpace.ofCoeffs a 0 rfl hsum_sq
  refine ⟨f₀, f₀.mem_harmonicHardySpace, ?_⟩
  rintro ⟨_, _, _, M, hM⟩
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (f₀ ⟨0, mem_ball_self one_pos⟩)).trans
      (hM ⟨⟨0, mem_ball_self one_pos⟩, rfl⟩)
  have hN_ev : ∀ᶠ N in atTop, 2 * (M + 1) ≤ ∑ i ∈ Finset.range N, (1 / (i + 1 : ℝ)) :=
    (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop) (2 * (M + 1))
  obtain ⟨N, hN⟩ := hN_ev.exists
  have htend_poly :
      Tendsto (fun r : ℝ ↦ ∑ i ∈ Finset.range N, (1 / ((i + 1 : ℕ) : ℝ)) * r ^ (i + 1))
        (𝓝[<] 1) (𝓝 (∑ i ∈ Finset.range N, 1 / ((i + 1 : ℕ) : ℝ))) := by
    have hcont : Continuous
        (fun r : ℝ ↦ ∑ i ∈ Finset.range N, (1 / ((i + 1 : ℕ) : ℝ)) * r ^ (i + 1)) := by
      fun_prop
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev_gt : ∀ᶠ r in 𝓝[<] 1,
      M + 1 < ∑ i ∈ Finset.range N, (1 / ((i + 1 : ℕ) : ℝ)) * r ^ (i + 1) := by
    refine htend_poly.eventually (Ioi_mem_nhds ?_)
    have hlt : M + 1 < 2 * (M + 1) := by linarith
    exact lt_of_lt_of_le hlt (by simpa using hN)
  have hIoo : ∀ᶠ r in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr_Ioo, hr_gt⟩ := (hIoo.and hev_gt).exists
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_Ioo.1.le]
    exact hr_Ioo.2
  have hsumR : Summable (fun n : ℕ ↦ aR n * r ^ n) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by dsimp [aR]; split_ifs <;> positivity) (pow_nonneg hr_Ioo.1.le n))
      (fun n ↦ ?_) (summable_geometric_of_lt_one hr_Ioo.1.le hr_Ioo.2)
    have haR_le : aR n ≤ 1 := by
      dsimp [aR]
      split_ifs with hn0
      · exact zero_le_one
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        exact div_le_one_of_le₀ hn1 (by positivity)
    exact mul_le_of_le_one_left (pow_nonneg hr_Ioo.1.le n) haR_le
  have hval : f₀ ⟨(r : ℂ), hr_ball⟩ = ((∑' n : ℕ, aR n * r ^ n : ℝ) : ℂ) := by
    rw [HarmonicHardySpace.ofCoeffs_apply]
    have hzero : (∑' n : ℕ, conj ((0 : ℕ → ℂ) n * (r : ℂ) ^ n)) = 0 := by simp
    change (∑' n : ℕ, a n * (r : ℂ) ^ n) +
        (∑' n : ℕ, conj ((0 : ℕ → ℂ) n * (r : ℂ) ^ n)) = _
    rw [hzero, add_zero]
    have hcoe : (fun n : ℕ ↦ a n * (r : ℂ) ^ n) =
        fun n : ℕ ↦ ((aR n * r ^ n : ℝ) : ℂ) := by
      ext n
      dsimp [a, aR]
      split_ifs <;> simp
    rw [hcoe]
    exact (Complex.ofRealCLM.hasSum hsumR.hasSum).tsum_eq
  have hnorm_val : ‖f₀ ⟨(r : ℂ), hr_ball⟩‖ = ∑' n : ℕ, aR n * r ^ n := by
    rw [hval, Complex.norm_of_nonneg (tsum_nonneg fun n ↦
      mul_nonneg (by dsimp [aR]; split_ifs <;> positivity) (pow_nonneg hr_Ioo.1.le n))]
  have hpartial_eq :
      (∑ i ∈ Finset.range N, (1 / ((i + 1 : ℕ) : ℝ)) * r ^ (i + 1)) =
        ∑ n ∈ Finset.range (N + 1), aR n * r ^ n := by
    rw [Finset.sum_range_succ']
    have haR0 : aR 0 * r ^ 0 = 0 := by simp [aR]
    rw [haR0, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [aR]
  have hle_tsum :
      (∑ i ∈ Finset.range N, (1 / ((i + 1 : ℕ) : ℝ)) * r ^ (i + 1)) ≤
        ∑' n : ℕ, aR n * r ^ n := by
    rw [hpartial_eq]
    exact hsumR.sum_le_tsum (Finset.range (N + 1)) fun n _ ↦
      mul_nonneg (by dsimp [aR]; split_ifs <;> positivity) (pow_nonneg hr_Ioo.1.le n)
  have hle_M : ‖f₀ ⟨(r : ℂ), hr_ball⟩‖ ≤ M := hM ⟨⟨(r : ℂ), hr_ball⟩, rfl⟩
  linarith

end Papers.arxiv_2410_22045
