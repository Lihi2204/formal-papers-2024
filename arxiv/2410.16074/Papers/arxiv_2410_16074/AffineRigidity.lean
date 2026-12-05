module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Páles and Amr Zakaria, "On the equality of generalized Bajraktarević means under first-order
differentiability assumptions", arXiv:2410.16074 (v1), https://arxiv.org/abs/2410.16074v1. Original
paper copyright (c) 2024 Zsolt Páles and Amr Zakaria, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_16074.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2410_16074.Aull

/-!
# Möbius Sufficiency, Second-Order Generator Regularity, and Affine Weight Rigidity

Sufficient Möbius–affine condition for the reduced functional equation and the two analytic
rigidity steps (`h' r^2 = const`, $C^2$ regularity of `h`, local off-diagonal integro-differential
identity, and affine rigidity of `r`) for generalized Bajraktarević means
(`arXiv:2410.16074v1`, Section 3).

## Main declarations

* `Papers.arxiv_2410_16074.scaledWeightedRatio`,
  `Papers.arxiv_2410_16074.globallyEqualOn_eq3_of_moebius`:
  scaled weighted generator average on the right-hand side of the reduced equation and global
  sufficiency when `r u = c * u + d > 0` and `h u = (a * u + b) / (c * u + d)`.
* `Papers.arxiv_2410_16074.pairCrossLHS`, `Papers.arxiv_2410_16074.pairCrossRHS`,
  `Papers.arxiv_2410_16074.LocallyOffDiagEqualOn`,
  `Papers.arxiv_2410_16074.intDiffLHS`, `Papers.arxiv_2410_16074.intDiffRHS`:
  two-variable cross-multiplied partial-derivative expressions, off-diagonal local equality near
  the diagonal of `J^2`, and left- and right-hand sides of the integro-differential identity.
* `Papers.arxiv_2410_16074.const_deriv_mul_sq_and_contDiffOn_two_of_pairCross_two`,
  `Papers.arxiv_2410_16074.const_deriv_mul_sq_and_contDiffOn_two_of_pairCross`:
  constancy of `deriv h u * r u ^ 2`, $C^2$ regularity of `h` on `J`, and local off-diagonal
  integro-differential identity from the cross-multiplied partial-derivative equation.
* `Papers.arxiv_2410_16074.exists_affine_of_intDiff_two`,
  `Papers.arxiv_2410_16074.exists_affine_of_intDiff`:
  affine rigidity `r u = c * u + d` on `J` from the local off-diagonal integro-differential
  identity under `pA u ≠ pB u` on `J`.

## Source correspondence

* `main.tex` (`arXiv:2410.16074v1`, Section 3):
  * `\label{EEq3}`: `scaledWeightedRatio`.
  * `\label{TSC}`: `globallyEqualOn_eq3_of_moebius`.
  * `\label{Eij}`: `pairCrossLHS`, `pairCrossRHS`.
  * `\label{P2nd}`, `\label{Eij+}`: `LocallyOffDiagEqualOn`, `intDiffLHS`,
    `intDiffRHS`, `const_deriv_mul_sq_and_contDiffOn_two_of_pairCross_two`,
    `const_deriv_mul_sq_and_contDiffOn_two_of_pairCross`.
  * `\label{P3rd}`: `exists_affine_of_intDiff_two`,
    `exists_affine_of_intDiff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2410_16074

/-! ### 1. Definitions and Simp APIs for Reduced and Differential Identities -/

/-- Scaled weighted generator average $(\sum_i r(u_i) h(u_i) P_i(u_i)) / \sum_i r(u_i) P_i(u_i)$. -/
noncomputable def scaledWeightedRatio {n : ℕ} (r h : ℝ → ℝ) (P : Fin n → ℝ → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  (∑ i, r (u i) * h (u i) * P i (u i)) / ∑ i, r (u i) * P i (u i)

theorem scaledWeightedRatio_def {n : ℕ} (r h : ℝ → ℝ) (P : Fin n → ℝ → ℝ) (u : Fin n → ℝ) :
    scaledWeightedRatio r h P u =
      (∑ i, r (u i) * h (u i) * P i (u i)) / ∑ i, r (u i) * P i (u i) := rfl

@[simp, grind =]
theorem scaledWeightedRatio_apply {n : ℕ} (r h : ℝ → ℝ) (P : Fin n → ℝ → ℝ) (u : Fin n → ℝ) :
    scaledWeightedRatio r h P u =
      (∑ i, r (u i) * h (u i) * P i (u i)) / ∑ i, r (u i) * P i (u i) := rfl

/-- Left-hand side of the two-variable cross-multiplied partial-derivative identity for `(pA, pB)`
at `(u, v)`. -/
noncomputable def pairCrossLHS (h r pA pB : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (pA u * (pA u + pB v) + deriv pA u * pB v * (u - v)) *
    (deriv h v * r v * pB v * (r u * pA u + r v * pB v) +
      deriv (r * pB) v * (r u * pA u) * (h v - h u))

theorem pairCrossLHS_def (h r pA pB : ℝ → ℝ) (u v : ℝ) :
    pairCrossLHS h r pA pB u v =
      (pA u * (pA u + pB v) + deriv pA u * pB v * (u - v)) *
        (deriv h v * r v * pB v * (r u * pA u + r v * pB v) +
          deriv (r * pB) v * (r u * pA u) * (h v - h u)) := rfl

@[simp, grind =]
theorem pairCrossLHS_apply (h r pA pB : ℝ → ℝ) (u v : ℝ) :
    pairCrossLHS h r pA pB u v =
      (pA u * (pA u + pB v) + deriv pA u * pB v * (u - v)) *
        (deriv h v * r v * pB v * (r u * pA u + r v * pB v) +
          deriv (r * pB) v * (r u * pA u) * (h v - h u)) := rfl

/-- Right-hand side of the two-variable cross-multiplied partial-derivative identity for `(pA, pB)`
at `(u, v)`. -/
noncomputable def pairCrossRHS (h r pA pB : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (pB v * (pA u + pB v) + deriv pB v * pA u * (v - u)) *
    (deriv h u * r u * pA u * (r u * pA u + r v * pB v) +
      deriv (r * pA) u * (r v * pB v) * (h u - h v))

theorem pairCrossRHS_def (h r pA pB : ℝ → ℝ) (u v : ℝ) :
    pairCrossRHS h r pA pB u v =
      (pB v * (pA u + pB v) + deriv pB v * pA u * (v - u)) *
        (deriv h u * r u * pA u * (r u * pA u + r v * pB v) +
          deriv (r * pA) u * (r v * pB v) * (h u - h v)) := rfl

@[simp, grind =]
theorem pairCrossRHS_apply (h r pA pB : ℝ → ℝ) (u v : ℝ) :
    pairCrossRHS h r pA pB u v =
      (pB v * (pA u + pB v) + deriv pB v * pA u * (v - u)) *
        (deriv h u * r u * pA u * (r u * pA u + r v * pB v) +
          deriv (r * pA) u * (r v * pB v) * (h u - h v)) := rfl

/-- Off-diagonal agreement of `F` and `G` on an open neighborhood `V ⊆ boxSet 2 J` of `diagSet 2 J`:
`F x = G x` holds for every `x ∈ V` with `x 0 ≠ x 1`. -/
def LocallyOffDiagEqualOn (J : Set ℝ) (F G : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ V : Set (Fin 2 → ℝ),
    IsOpen V ∧ V ⊆ boxSet 2 J ∧ diagSet 2 J ⊆ V ∧ ∀ x ∈ V, x 0 ≠ x 1 → F x = G x

theorem locallyOffDiagEqualOn_def (J : Set ℝ) (F G : (Fin 2 → ℝ) → ℝ) :
    LocallyOffDiagEqualOn J F G =
      ∃ V : Set (Fin 2 → ℝ),
        IsOpen V ∧ V ⊆ boxSet 2 J ∧ diagSet 2 J ⊆ V ∧ ∀ x ∈ V, x 0 ≠ x 1 → F x = G x := rfl

@[simp, grind =]
theorem locallyOffDiagEqualOn_iff {J : Set ℝ} {F G : (Fin 2 → ℝ) → ℝ} :
    LocallyOffDiagEqualOn J F G ↔
      ∃ V : Set (Fin 2 → ℝ),
        IsOpen V ∧ V ⊆ boxSet 2 J ∧ diagSet 2 J ⊆ V ∧ ∀ x ∈ V, x 0 ≠ x 1 → F x = G x := Iff.rfl

/-- Left-hand side $(r(v) - r(u)) / (r(u) r(v) (u - v))$ of the integro-differential identity for
`r` at `(u, v)`. -/
noncomputable def intDiffLHS (r : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (r v - r u) / (r u * r v * (u - v))

theorem intDiffLHS_def (r : ℝ → ℝ) (u v : ℝ) :
    intDiffLHS r u v = (r v - r u) / (r u * r v * (u - v)) := rfl

@[simp, grind =]
theorem intDiffLHS_apply (r : ℝ → ℝ) (u v : ℝ) :
    intDiffLHS r u v = (r v - r u) / (r u * r v * (u - v)) := rfl

/-- Right-hand side of the integro-differential identity for `(r, pA, pB)` at `(u, v)`. -/
noncomputable def intDiffRHS (r pA pB : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (r v * deriv pB v * pA u ^ 2 + r u * deriv pA u * pB v ^ 2) /
      (r u * pA u * (r v * pB v) * (pA u + pB v)) -
    (deriv (r * pA) u * (r v * pB v ^ 2) + deriv (r * pB) v * (r u * pA u ^ 2)) /
      (pA u * pB v * (r u * pA u + r v * pB v)) * ((1 / (u - v)) * ∫ s in v..u, 1 / r s ^ 2) +
    (r v * deriv pB v * (deriv r u * pA u) - r u * deriv pA u * (deriv r v * pB v)) /
      ((pA u + pB v) * (r u * pA u + r v * pB v)) * ∫ s in v..u, 1 / r s ^ 2

theorem intDiffRHS_def (r pA pB : ℝ → ℝ) (u v : ℝ) :
    intDiffRHS r pA pB u v =
      (r v * deriv pB v * pA u ^ 2 + r u * deriv pA u * pB v ^ 2) /
          (r u * pA u * (r v * pB v) * (pA u + pB v)) -
        (deriv (r * pA) u * (r v * pB v ^ 2) + deriv (r * pB) v * (r u * pA u ^ 2)) /
          (pA u * pB v * (r u * pA u + r v * pB v)) * ((1 / (u - v)) * ∫ s in v..u, 1 / r s ^ 2) +
        (r v * deriv pB v * (deriv r u * pA u) - r u * deriv pA u * (deriv r v * pB v)) /
          ((pA u + pB v) * (r u * pA u + r v * pB v)) * ∫ s in v..u, 1 / r s ^ 2 := rfl

@[simp, grind =]
theorem intDiffRHS_apply (r pA pB : ℝ → ℝ) (u v : ℝ) :
    intDiffRHS r pA pB u v =
      (r v * deriv pB v * pA u ^ 2 + r u * deriv pA u * pB v ^ 2) /
          (r u * pA u * (r v * pB v) * (pA u + pB v)) -
        (deriv (r * pA) u * (r v * pB v ^ 2) + deriv (r * pB) v * (r u * pA u ^ 2)) /
          (pA u * pB v * (r u * pA u + r v * pB v)) * ((1 / (u - v)) * ∫ s in v..u, 1 / r s ^ 2) +
        (r v * deriv pB v * (deriv r u * pA u) - r u * deriv pA u * (deriv r v * pB v)) /
          ((pA u + pB v) * (r u * pA u + r v * pB v)) * ∫ s in v..u, 1 / r s ^ 2 := rfl

/-! ### 2. Möbius–Affine Sufficiency for the Reduced Equation -/

/-- If `r u = c * u + d > 0` and `h u = (a * u + b) / (c * u + d)` for all `u ∈ J`, then for any
positive weight tuple `P` on `J` (`1 ≤ n`), `u ↦ h (weightedRatio id P u)` and
`scaledWeightedRatio r h P` are globally equal on `J^n`. -/
theorem globallyEqualOn_eq3_of_moebius {n : ℕ} (hn : 1 ≤ n) {J : Set ℝ} {r h : ℝ → ℝ}
    {P : Fin n → ℝ → ℝ} {a b c d : ℝ} (hJ : Real.IsOpenInterval J) (hP : IsPosWeightOn J P)
    (hr : ∀ u ∈ J, r u = c * u + d) (hr_pos : ∀ u ∈ J, 0 < c * u + d)
    (hh : ∀ u ∈ J, h u = (a * u + b) / (c * u + d)) :
    GloballyEqualOn J (fun u ↦ h (weightedRatio id P u)) (scaledWeightedRatio r h P) := by
  refine globallyEqualOn_iff.mpr fun u hu ↦ ?_
  have hwJ : weightedRatio id P u ∈ J := by
    have hch := weightedRatio_mem_convexHull (f := id) hn hP hu
    rwa [Set.image_id, hJ.convex.convexHull_eq] at hch
  have hS_pos : 0 < ∑ i, P i (u i) :=
    Finset.sum_pos (fun i _ ↦ isPosWeightOn_iff.mp hP i (u i) (mem_boxSet.mp hu i))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS_ne : ∑ i, P i (u i) ≠ 0 := hS_pos.ne'
  have hnum : ∑ i, r (u i) * h (u i) * P i (u i) =
      a * (∑ i, P i (u i) * u i) + b * ∑ i, P i (u i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i ∈ J := mem_boxSet.mp hu i
    rw [hr (u i) hui, hh (u i) hui, mul_div_cancel₀ _ (hr_pos (u i) hui).ne']
    ring
  have hden : ∑ i, r (u i) * P i (u i) =
      c * (∑ i, P i (u i) * u i) + d * ∑ i, P i (u i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hr (u i) (mem_boxSet.mp hu i)]
    ring
  change h (weightedRatio id P u) = scaledWeightedRatio r h P u
  rw [hh _ hwJ, weightedRatio_apply, scaledWeightedRatio_apply, hnum, hden]
  simp only [id_eq]
  field_simp [hS_ne]

/-! ### 3. Second-Order Regularity and Integro-Differential Identity -/

private lemma contDiffOn_one_deriv_and_cont {J : Set ℝ} {f : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hf : ContDiffOn ℝ 1 f J) : (∀ u ∈ J, HasDerivAt f (deriv f u) u) ∧ ContinuousOn (deriv f) J :=
  ⟨fun _ hu ↦ ((hf.contDiffAt (hJ.isOpen.mem_nhds hu)).differentiableAt one_ne_zero).hasDerivAt,
    contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen hJ.isOpen).mp
      ((show (1 : ℕ∞ω) = 0 + 1 from rfl) ▸ hf)).2.2)⟩

private lemma deriv_mul_eq_on_open {J : Set ℝ} {r p : ℝ → ℝ} (hJ : IsOpen J)
    (hr : ContDiffOn ℝ 1 r J) (hp : ContDiffOn ℝ 1 p J) {u : ℝ} (hu : u ∈ J) :
    deriv (r * p) u = deriv r u * p u + r u * deriv p u := by
  have hdr := ((hr.contDiffAt (hJ.mem_nhds hu)).differentiableAt one_ne_zero).hasDerivAt
  have hdp := ((hp.contDiffAt (hJ.mem_nhds hu)).differentiableAt one_ne_zero).hasDerivAt
  exact (hdr.mul hdp).deriv

private lemma hr_diffQuot_eq_of_pairCross {J : Set ℝ} {h r pA pB : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hpA : ContDiffOn ℝ 1 pA J) (hpA_pos : ∀ u ∈ J, 0 < pA u)
    (hpB : ContDiffOn ℝ 1 pB J) (hpB_pos : ∀ u ∈ J, 0 < pB u)
    {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) (huv : u ≠ v)
    (hcross : pairCrossLHS h r pA pB u v = pairCrossRHS h r pA pB u v) :
    (deriv h v * r v - deriv h u * r u) / (v - u) =
      (deriv pB v * (deriv h u * r u * pA u ^ 2) + deriv pA u * (deriv h v * r v * pB v ^ 2)) /
          (pA u * pB v * (pA u + pB v)) -
        (deriv (r * pA) u * (r v * pB v ^ 2) + deriv (r * pB) v * (r u * pA u ^ 2)) /
          (pA u * pB v * (r u * pA u + r v * pB v)) * ((h v - h u) / (v - u)) +
        (r v * deriv pB v * (deriv r u * pA u) - r u * deriv pA u * (deriv r v * pB v)) /
          ((pA u + pB v) * (r u * pA u + r v * pB v)) * (h u - h v) := by
  have hA_ne : pA u ≠ 0 := (hpA_pos u hu).ne'
  have hB_ne : pB v ≠ 0 := (hpB_pos v hv).ne'
  have hAB_ne : pA u + pB v ≠ 0 := (add_pos (hpA_pos u hu) (hpB_pos v hv)).ne'
  have hrAB_ne : r u * pA u + r v * pB v ≠ 0 :=
    (add_pos (mul_pos (hr_pos u hu) (hpA_pos u hu)) (mul_pos (hr_pos v hv) (hpB_pos v hv))).ne'
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hdrA := deriv_mul_eq_on_open hJ.isOpen hr hpA hu
  have hdrB := deriv_mul_eq_on_open hJ.isOpen hr hpB hv
  rw [pairCrossLHS_apply, pairCrossRHS_apply, hdrA, hdrB] at hcross
  rw [hdrA, hdrB]
  field_simp [hA_ne, hB_ne, hAB_ne, hrAB_ne, hvu_ne]
  linear_combination hcross

private lemma hasDerivAt_deriv_mul_r {J : Set ℝ} {h r pA pB : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hh : ContDiffOn ℝ 1 h J)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hpA : ContDiffOn ℝ 1 pA J) (hpA_pos : ∀ u ∈ J, 0 < pA u)
    (hpB : ContDiffOn ℝ 1 pB J) (hpB_pos : ∀ u ∈ J, 0 < pB u)
    (hcross : LocallyEqualOn J
      (fun x : Fin 2 → ℝ ↦ pairCrossLHS h r pA pB (x 0) (x 1))
      (fun x : Fin 2 → ℝ ↦ pairCrossRHS h r pA pB (x 0) (x 1)))
    {u : ℝ} (hu : u ∈ J) :
    HasDerivAt (fun w ↦ deriv h w * r w) (-(deriv h u * deriv r u)) u := by
  obtain ⟨V, hVo, hVb, hd, heq⟩ := locallyEqualOn_iff.mp hcross
  obtain ⟨hh_d, hdh_c⟩ := contDiffOn_one_deriv_and_cont hJ hh
  obtain ⟨_, hdr_c⟩ := contDiffOn_one_deriv_and_cont hJ hr
  obtain ⟨_, hdpA_c⟩ := contDiffOn_one_deriv_and_cont hJ hpA
  obtain ⟨_, hdpB_c⟩ := contDiffOn_one_deriv_and_cont hJ hpB
  obtain ⟨_, hdrpB_c⟩ := contDiffOn_one_deriv_and_cont hJ (hr.mul hpB)
  have hu_nhds : J ∈ 𝓝 u := hJ.isOpen.mem_nhds hu
  have hpair_cont : Continuous (fun v : ℝ ↦ ![u, v]) :=
    continuous_pi fun k ↦ by fin_cases k; exacts [continuous_const, continuous_id]
  have hpair_u : (![u, u] : Fin 2 → ℝ) ∈ V := by
    have hdiag : (![u, u] : Fin 2 → ℝ) = diagVec 2 u := by ext k; fin_cases k <;> simp
    exact hdiag ▸ hd (mem_diagSet.mpr ⟨u, hu, rfl⟩)
  have hevV : ∀ᶠ v in 𝓝[≠] u, (![u, v] : Fin 2 → ℝ) ∈ V :=
    mem_nhdsWithin_of_mem_nhds ((hpair_cont.tendsto u).eventually (hVo.mem_nhds hpair_u))
  have hr_at := (hr.continuousOn.continuousAt hu_nhds).tendsto
  have hpB_at := (hpB.continuousOn.continuousAt hu_nhds).tendsto
  have hdh_at := (hdh_c.continuousAt hu_nhds).tendsto
  have hdr_at := (hdr_c.continuousAt hu_nhds).tendsto
  have hdpB_at := (hdpB_c.continuousAt hu_nhds).tendsto
  have hdrpB_at := (hdrpB_c.continuousAt hu_nhds).tendsto
  have hh_at := (hh_d u hu).continuousAt.tendsto
  have hA_ne : pA u ≠ 0 := (hpA_pos u hu).ne'
  have hB_ne : pB u ≠ 0 := (hpB_pos u hu).ne'
  have hr_ne : r u ≠ 0 := (hr_pos u hu).ne'
  have hAB_ne : pA u + pB u ≠ 0 := (add_pos (hpA_pos u hu) (hpB_pos u hu)).ne'
  have hrAB_ne : r u * pA u + r u * pB u ≠ 0 :=
    (add_pos (mul_pos (hr_pos u hu) (hpA_pos u hu)) (mul_pos (hr_pos u hu) (hpB_pos u hu))).ne'
  have hlim1 : Tendsto (fun v ↦
      (deriv pB v * (deriv h u * r u * pA u ^ 2) + deriv pA u * (deriv h v * r v * pB v ^ 2)) /
        (pA u * pB v * (pA u + pB v))) (𝓝 u)
      (𝓝 ((deriv pB u * (deriv h u * r u * pA u ^ 2) +
        deriv pA u * (deriv h u * r u * pB u ^ 2)) / (pA u * pB u * (pA u + pB u)))) :=
    ((hdpB_at.mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul ((hdh_at.mul hr_at).mul (hpB_at.pow 2)))).div
      ((tendsto_const_nhds.mul hpB_at).mul (tendsto_const_nhds.add hpB_at))
      (mul_ne_zero (mul_ne_zero hA_ne hB_ne) hAB_ne)
  have hlim2_coef : Tendsto (fun v ↦
      (deriv (r * pA) u * (r v * pB v ^ 2) + deriv (r * pB) v * (r u * pA u ^ 2)) /
        (pA u * pB v * (r u * pA u + r v * pB v))) (𝓝 u)
      (𝓝 ((deriv (r * pA) u * (r u * pB u ^ 2) + deriv (r * pB) u * (r u * pA u ^ 2)) /
        (pA u * pB u * (r u * pA u + r u * pB u)))) :=
    ((tendsto_const_nhds.mul (hr_at.mul (hpB_at.pow 2))).add
      (hdrpB_at.mul tendsto_const_nhds)).div
      ((tendsto_const_nhds.mul hpB_at).mul (tendsto_const_nhds.add (hr_at.mul hpB_at)))
      (mul_ne_zero (mul_ne_zero hA_ne hB_ne) hrAB_ne)
  have hslope_h : Tendsto (fun v ↦ (h v - h u) / (v - u)) (𝓝[≠] u) (𝓝 (deriv h u)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hh_d u hu)).congr fun v ↦ by rw [slope_def_field]
  have hlim3 : Tendsto (fun v ↦
      (r v * deriv pB v * (deriv r u * pA u) - r u * deriv pA u * (deriv r v * pB v)) /
        ((pA u + pB v) * (r u * pA u + r v * pB v)) * (h u - h v)) (𝓝 u) (𝓝 0) := by
    have hc3 := (((hr_at.mul hdpB_at).mul_const (deriv r u * pA u)).sub
      ((hdr_at.mul hpB_at).const_mul (r u * deriv pA u))).div
      ((hpB_at.const_add (pA u)).mul ((hr_at.mul hpB_at).const_add (r u * pA u)))
      (mul_ne_zero hAB_ne hrAB_ne)
    simpa [sub_self, mul_zero] using hc3.mul ((tendsto_const_nhds (x := h u)).sub hh_at)
  have htarget_eq :
      (deriv pB u * (deriv h u * r u * pA u ^ 2) + deriv pA u * (deriv h u * r u * pB u ^ 2)) /
          (pA u * pB u * (pA u + pB u)) -
        (deriv (r * pA) u * (r u * pB u ^ 2) + deriv (r * pB) u * (r u * pA u ^ 2)) /
          (pA u * pB u * (r u * pA u + r u * pB u)) * deriv h u + 0 =
        -(deriv h u * deriv r u) := by
    rw [deriv_mul_eq_on_open hJ.isOpen hr hpA hu, deriv_mul_eq_on_open hJ.isOpen hr hpB hu]
    field_simp [hA_ne, hB_ne, hr_ne, hAB_ne, hrAB_ne]
    ring
  have hlim_rhs := (((hlim1.mono_left nhdsWithin_le_nhds).sub
    ((hlim2_coef.mono_left nhdsWithin_le_nhds).mul hslope_h)).add
    (hlim3.mono_left nhdsWithin_le_nhds))
  rw [htarget_eq] at hlim_rhs
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hevV] with v (hvu : v ≠ u) hvV
  have hvJ : v ∈ J := by simpa using mem_boxSet.mp (hVb hvV) 1
  rw [slope_def_field]
  exact (hr_diffQuot_eq_of_pairCross hJ hr hr_pos hpA hpA_pos hpB hpB_pos hu hvJ hvu.symm
    (heq hvV)).symm

/-- Second-order generator regularity and off-diagonal integro-differential identity (two-weight
form): if `h` is $C^1$ on `J` with nonvanishing derivative, `r, pA, pB` are positive $C^1$
functions on `J`, and `pairCrossLHS h r pA pB` and `pairCrossRHS h r pA pB` are locally equal on
`J^2`, then `u ↦ deriv h u * r u ^ 2` is constant on `J`, `h` is $C^2$ on `J`, and `intDiffLHS r`
and `intDiffRHS r pA pB` agree locally off the diagonal on `J^2`. -/
theorem const_deriv_mul_sq_and_contDiffOn_two_of_pairCross_two {J : Set ℝ} {h r pA pB : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hh : ContDiffOn ℝ 1 h J) (hh' : ∀ u ∈ J, deriv h u ≠ 0)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hpA : ContDiffOn ℝ 1 pA J) (hpA_pos : ∀ u ∈ J, 0 < pA u)
    (hpB : ContDiffOn ℝ 1 pB J) (hpB_pos : ∀ u ∈ J, 0 < pB u)
    (hcross : LocallyEqualOn J
      (fun x : Fin 2 → ℝ ↦ pairCrossLHS h r pA pB (x 0) (x 1))
      (fun x : Fin 2 → ℝ ↦ pairCrossRHS h r pA pB (x 0) (x 1))) :
    (∃ γ : ℝ, ∀ u ∈ J, deriv h u * r u ^ 2 = γ) ∧
      ContDiffOn ℝ 2 h J ∧
      LocallyOffDiagEqualOn J
        (fun x ↦ intDiffLHS r (x 0) (x 1))
        (fun x ↦ intDiffRHS r pA pB (x 0) (x 1)) := by
  obtain ⟨hh_d, _⟩ := contDiffOn_one_deriv_and_cont hJ hh
  obtain ⟨hr_d, _⟩ := contDiffOn_one_deriv_and_cont hJ hr
  have hhr2_deriv : ∀ u ∈ J, HasDerivAt (fun w ↦ deriv h w * r w ^ 2) 0 u := fun u hu ↦ by
    have hd1 := hasDerivAt_deriv_mul_r hJ hh hr hr_pos hpA hpA_pos hpB hpB_pos hcross hu
    have hd2 := (hd1.fun_mul (hr_d u hu)).congr_deriv
      (show -(deriv h u * deriv r u) * r u + deriv h u * r u * deriv r u = 0 by ring)
    exact hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by dsimp; ring)
  obtain ⟨γ, hγ⟩ := exists_const_of_continuousOn_hasSymmDerivAt_zero hJ
    (fun u hu ↦ (hhr2_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hhr2_deriv u hu).hasSymmDerivAt)
  have hdh_eq : ∀ u ∈ J, deriv h u = γ / r u ^ 2 := fun u hu ↦
    (eq_div_iff (pow_ne_zero 2 (hr_pos u hu).ne')).mpr (hγ u hu)
  have hh_c2 : ContDiffOn ℝ 2 h J := by
    have hdh_c1 : ContDiffOn ℝ 1 (deriv h) J :=
      (contDiffOn_const.fun_div (hr.pow 2) fun u hu ↦ pow_ne_zero 2 (hr_pos u hu).ne').congr hdh_eq
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ.isOpen]
    exact ⟨hh.differentiableOn one_ne_zero, by simp, hdh_c1⟩
  refine ⟨⟨γ, hγ⟩, hh_c2, ?_⟩
  obtain ⟨V, hVo, hVb, hd, heq⟩ := locallyEqualOn_iff.mp hcross
  refine locallyOffDiagEqualOn_iff.mpr ⟨V, hVo, hVb, hd, fun x hxV hx_ne ↦ ?_⟩
  let u : ℝ := x 0
  let v : ℝ := x 1
  have hu : u ∈ J := mem_boxSet.mp (hVb hxV) 0
  have hv : v ∈ J := mem_boxSet.mp (hVb hxV) 1
  have huv : u ≠ v := hx_ne
  have hγ_ne : γ ≠ 0 := by
    rw [← hγ u hu]
    exact mul_ne_zero (hh' u hu) (pow_ne_zero 2 (hr_pos u hu).ne')
  have hsub_h : h u - h v = γ * ∫ s in v..u, 1 / r s ^ 2 := by
    have huIcc : Set.uIcc v u ⊆ J := hJ.ordConnected.uIcc_subset hv hu
    have hk_cont : ContinuousOn (fun s ↦ γ * (1 / r s ^ 2)) (Set.uIcc v u) :=
      continuousOn_const.mul (continuousOn_const.div ((hr.continuousOn.mono huIcc).pow 2)
        fun s hs ↦ pow_ne_zero 2 (hr_pos s (huIcc hs)).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := h) (f' := fun s ↦ γ * (1 / r s ^ 2))
      (fun s hs ↦ by
        have hsJ : s ∈ J := huIcc hs
        exact (hh_d s hsJ).congr_deriv (by rw [hdh_eq s hsJ]; ring))
      (hk_cont.intervalIntegrable (μ := MeasureTheory.volume))
    rw [← hftc, intervalIntegral.integral_const_mul]
  have hhr_eq := hr_diffQuot_eq_of_pairCross hJ hr hr_pos hpA hpA_pos hpB hpB_pos hu hv huv
    (heq hxV)
  have hhr_u : deriv h u * r u = γ / r u := by
    rw [hdh_eq u hu]; field_simp [(hr_pos u hu).ne']
  have hhr_v : deriv h v * r v = γ / r v := by
    rw [hdh_eq v hv]; field_simp [(hr_pos v hv).ne']
  have hh_vu : h v - h u = -(γ * ∫ s in v..u, 1 / r s ^ 2) := by linarith [hsub_h]
  rw [hhr_u, hhr_v, hsub_h, hh_vu] at hhr_eq
  have hA_ne : pA u ≠ 0 := (hpA_pos u hu).ne'
  have hB_ne : pB v ≠ 0 := (hpB_pos v hv).ne'
  have hru_ne : r u ≠ 0 := (hr_pos u hu).ne'
  have hrv_ne : r v ≠ 0 := (hr_pos v hv).ne'
  have hAB_ne : pA u + pB v ≠ 0 := (add_pos (hpA_pos u hu) (hpB_pos v hv)).ne'
  have hrAB_ne : r u * pA u + r v * pB v ≠ 0 :=
    (add_pos (mul_pos (hr_pos u hu) (hpA_pos u hu)) (mul_pos (hr_pos v hv) (hpB_pos v hv))).ne'
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  change intDiffLHS r u v = intDiffRHS r pA pB u v
  rw [intDiffLHS_apply, intDiffRHS_apply]
  set Iint : ℝ := ∫ s in v..u, 1 / r s ^ 2
  refine mul_left_cancel₀ hγ_ne ?_
  field_simp [hA_ne, hB_ne, hru_ne, hrv_ne, hAB_ne, hrAB_ne, huv_ne, hvu_ne] at hhr_eq ⊢
  linarith [hhr_eq]

/-- Second-order generator regularity and off-diagonal integro-differential identity (indexed
weight-tuple form): if `h` is $C^1$ on `J` with nonvanishing derivative, `r`, `P i`, and `P j` are
positive $C^1$ functions on `J`, and `pairCrossLHS h r (P i) (P j)` and
`pairCrossRHS h r (P i) (P j)` are locally equal on `J^2`, then `u ↦ deriv h u * r u ^ 2` is
constant on `J`, `h` is $C^2$ on `J`, and `intDiffLHS r` and `intDiffRHS r (P i) (P j)` agree
locally off the diagonal on `J^2`. -/
theorem const_deriv_mul_sq_and_contDiffOn_two_of_pairCross {n : ℕ} {J : Set ℝ} {h r : ℝ → ℝ}
    {P : Fin n → ℝ → ℝ} {i j : Fin n} (hJ : Real.IsOpenInterval J)
    (hh : ContDiffOn ℝ 1 h J) (hh' : ∀ u ∈ J, deriv h u ≠ 0)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hPi : ContDiffOn ℝ 1 (P i) J) (hPi_pos : ∀ u ∈ J, 0 < P i u)
    (hPj : ContDiffOn ℝ 1 (P j) J) (hPj_pos : ∀ u ∈ J, 0 < P j u)
    (hcross : LocallyEqualOn J
      (fun x : Fin 2 → ℝ ↦ pairCrossLHS h r (P i) (P j) (x 0) (x 1))
      (fun x : Fin 2 → ℝ ↦ pairCrossRHS h r (P i) (P j) (x 0) (x 1))) :
    (∃ γ : ℝ, ∀ u ∈ J, deriv h u * r u ^ 2 = γ) ∧
      ContDiffOn ℝ 2 h J ∧
      LocallyOffDiagEqualOn J
        (fun x ↦ intDiffLHS r (x 0) (x 1))
        (fun x ↦ intDiffRHS r (P i) (P j) (x 0) (x 1)) :=
  const_deriv_mul_sq_and_contDiffOn_two_of_pairCross_two hJ hh hh' hr hr_pos hPi hPi_pos
    hPj hPj_pos hcross

/-! ### 4. Affine Weight Rigidity via Symmetric Derivatives -/

private lemma eq_Pr_of_intDiff {J : Set ℝ} {r pA pB : ℝ → ℝ}
    (hJ : IsOpen J) (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hpA : ContDiffOn ℝ 1 pA J) (hpA_pos : ∀ u ∈ J, 0 < pA u)
    (hpB : ContDiffOn ℝ 1 pB J) (hpB_pos : ∀ u ∈ J, 0 < pB u)
    {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) (huv : u ≠ v)
    (heq : intDiffLHS r u v = intDiffRHS r pA pB u v) :
    pA u / r v * ((r u - r v) / (u - v) - deriv r v) +
        pB v / r u * ((r u - r v) / (u - v) - deriv r u) =
      (pA u * deriv r v / r v + pB v * deriv r u / r u +
          (deriv pA u * pB v ^ 3 + deriv pB v * pA u ^ 3) / ((pA u + pB v) * pA u * pB v)) *
        (r u * r v / (u - v) * (∫ s in v..u, 1 / r s ^ 2) - 1) +
      deriv pA u * pB v * r u / ((pA u + pB v) * r v) *
        ((deriv r v * (u - v) + r v) * r v / (u - v) * (∫ s in v..u, 1 / r s ^ 2) - 1) +
      deriv pB v * pA u * r v / ((pA u + pB v) * r u) *
        ((deriv r u * (v - u) + r u) * r u / (u - v) * (∫ s in v..u, 1 / r s ^ 2) - 1) := by
  have hA_ne : pA u ≠ 0 := (hpA_pos u hu).ne'
  have hB_ne : pB v ≠ 0 := (hpB_pos v hv).ne'
  have hru_ne : r u ≠ 0 := (hr_pos u hu).ne'
  have hrv_ne : r v ≠ 0 := (hr_pos v hv).ne'
  have hAB_ne : pA u + pB v ≠ 0 := (add_pos (hpA_pos u hu) (hpB_pos v hv)).ne'
  have hrAB_ne : r u * pA u + r v * pB v ≠ 0 :=
    (add_pos (mul_pos (hr_pos u hu) (hpA_pos u hu)) (mul_pos (hr_pos v hv) (hpB_pos v hv))).ne'
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  rw [intDiffLHS_apply, intDiffRHS_apply, deriv_mul_eq_on_open hJ hr hpA hu,
    deriv_mul_eq_on_open hJ hr hpB hv] at heq
  set Iint : ℝ := ∫ s in v..u, 1 / r s ^ 2
  field_simp [hA_ne, hB_ne, hru_ne, hrv_ne, hAB_ne, hrAB_ne, huv_ne] at heq ⊢
  linarith [heq]

private lemma tendsto_neg_nhdsNE_zero :
    Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.mpr ht⟩

private lemma tendsto_lhs_Pr_div_two_zero {J : Set ℝ} {r pA pB : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hpA : ContDiffOn ℝ 1 pA J) (hpA_pos : ∀ u ∈ J, 0 < pA u)
    (hpB : ContDiffOn ℝ 1 pB J) (hpB_pos : ∀ u ∈ J, 0 < pB u)
    (hint : LocallyOffDiagEqualOn J
      (fun x ↦ intDiffLHS r (x 0) (x 1))
      (fun x ↦ intDiffRHS r pA pB (x 0) (x 1)))
    {w : ℝ} (hw : w ∈ J) :
    Tendsto (fun t : ℝ ↦
      pA (w + t) / r (w - t) * ((r (w + t) - r (w - t)) / (4 * t ^ 2) - deriv r (w - t) / (2 * t)) +
      pB (w - t) / r (w + t) * ((r (w + t) - r (w - t)) / (4 * t ^ 2) - deriv r (w + t) / (2 * t)))
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨V, hVo, hVb, hd, heq⟩ := locallyOffDiagEqualOn_iff.mp hint
  obtain ⟨_, hdr_c⟩ := contDiffOn_one_deriv_and_cont hJ hr
  obtain ⟨_, hdpA_c⟩ := contDiffOn_one_deriv_and_cont hJ hpA
  obtain ⟨_, hdpB_c⟩ := contDiffOn_one_deriv_and_cont hJ hpB
  have hw_nhds : J ∈ 𝓝 w := hJ.isOpen.mem_nhds hw
  have hadd : Tendsto (fun t : ℝ ↦ w + t) (𝓝 0) (𝓝 w) := by
    simpa [add_zero] using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hsub : Tendsto (fun t : ℝ ↦ w - t) (𝓝 0) (𝓝 w) := by
    simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hpair_cont : Continuous (fun t : ℝ ↦ ![w + t, w - t]) :=
    continuous_pi fun k ↦ by
      fin_cases k
      exacts [continuous_const.add continuous_id, continuous_const.sub continuous_id]
  have hpair_zero : (![w + (0 : ℝ), w - (0 : ℝ)] : Fin 2 → ℝ) ∈ V := by
    have hdiag : (![w + (0 : ℝ), w - (0 : ℝ)] : Fin 2 → ℝ) = diagVec 2 w := by
      ext k; fin_cases k <;> simp
    exact hdiag ▸ hd (mem_diagSet.mpr ⟨w, hw, rfl⟩)
  have hevV : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (![w + t, w - t] : Fin 2 → ℝ) ∈ V :=
    mem_nhdsWithin_of_mem_nhds ((hpair_cont.tendsto 0).eventually (hVo.mem_nhds hpair_zero))
  have hr_p := (hr.continuousOn.continuousAt hw_nhds).tendsto.comp hadd
  have hr_m := (hr.continuousOn.continuousAt hw_nhds).tendsto.comp hsub
  have hpA_p := (hpA.continuousOn.continuousAt hw_nhds).tendsto.comp hadd
  have hpB_m := (hpB.continuousOn.continuousAt hw_nhds).tendsto.comp hsub
  have hdr_p := (hdr_c.continuousAt hw_nhds).tendsto.comp hadd
  have hdr_m := (hdr_c.continuousAt hw_nhds).tendsto.comp hsub
  have hdpA_p := (hdpA_c.continuousAt hw_nhds).tendsto.comp hadd
  have hdpB_m := (hdpB_c.continuousAt hw_nhds).tendsto.comp hsub
  have hrw_ne : r w ≠ 0 := (hr_pos w hw).ne'
  have hpAw_ne : pA w ≠ 0 := (hpA_pos w hw).ne'
  have hpBw_ne : pB w ≠ 0 := (hpB_pos w hw).ne'
  have hABw_ne : pA w + pB w ≠ 0 := (add_pos (hpA_pos w hw) (hpB_pos w hw)).ne'
  have hc1_nhds : Tendsto (fun t : ℝ ↦
      pA (w + t) * deriv r (w - t) / r (w - t) + pB (w - t) * deriv r (w + t) / r (w + t) +
        (deriv pA (w + t) * pB (w - t) ^ 3 + deriv pB (w - t) * pA (w + t) ^ 3) /
          ((pA (w + t) + pB (w - t)) * pA (w + t) * pB (w - t))) (𝓝 0)
      (𝓝 (pA w * deriv r w / r w + pB w * deriv r w / r w +
        (deriv pA w * pB w ^ 3 + deriv pB w * pA w ^ 3) / ((pA w + pB w) * pA w * pB w))) :=
    (((hpA_p.mul hdr_m).div hr_m hrw_ne).add ((hpB_m.mul hdr_p).div hr_p hrw_ne)).add
      (((hdpA_p.mul (hpB_m.pow 3)).add (hdpB_m.mul (hpA_p.pow 3))).div
        (((hpA_p.add hpB_m).mul hpA_p).mul hpB_m)
        (mul_ne_zero (mul_ne_zero hABw_ne hpAw_ne) hpBw_ne))
  have hc2_nhds : Tendsto (fun t : ℝ ↦
      deriv pA (w + t) * pB (w - t) * r (w + t) / ((pA (w + t) + pB (w - t)) * r (w - t))) (𝓝 0)
      (𝓝 (deriv pA w * pB w * r w / ((pA w + pB w) * r w))) :=
    ((hdpA_p.mul hpB_m).mul hr_p).div ((hpA_p.add hpB_m).mul hr_m) (mul_ne_zero hABw_ne hrw_ne)
  have hc3_nhds : Tendsto (fun t : ℝ ↦
      deriv pB (w - t) * pA (w + t) * r (w - t) / ((pA (w + t) + pB (w - t)) * r (w + t))) (𝓝 0)
      (𝓝 (deriv pB w * pA w * r w / ((pA w + pB w) * r w))) :=
    ((hdpB_m.mul hpA_p).mul hr_m).div ((hpA_p.add hpB_m).mul hr_p) (mul_ne_zero hABw_ne hrw_ne)
  have ht1 := (hc1_nhds.mono_left nhdsWithin_le_nhds).mul
    (tendsto_symm_integral_term1 hJ hr hr_pos hw)
  have ht2 := (hc2_nhds.mono_left nhdsWithin_le_nhds).mul
    (tendsto_symm_integral_term3 hJ hr hr_pos hw)
  have ht3 := (hc3_nhds.mono_left nhdsWithin_le_nhds).mul
    (tendsto_symm_integral_term2 hJ hr hr_pos hw)
  have hsum := (ht1.add ht2).add ht3
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hevV] with t (ht : t ≠ 0) htV
  have hwp : w + t ∈ J := by simpa using mem_boxSet.mp (hVb htV) 0
  have hwm : w - t ∈ J := by simpa using mem_boxSet.mp (hVb htV) 1
  have hne_wt : w + t ≠ w - t := fun h ↦ ht (by linarith)
  have hPr := eq_Pr_of_intDiff hJ.isOpen hr hr_pos hpA hpA_pos hpB hpB_pos hwp hwm hne_wt
    (heq ![w + t, w - t] htV hne_wt)
  have hdiff1 : (w + t) - (w - t) = 2 * t := by ring
  have hdiff2 : (w - t) - (w + t) = -2 * t := by ring
  have hm1 : deriv r (w - t) * (2 * t) = 2 * t * deriv r (w - t) := by ring
  have hm2 : deriv r (w + t) * (-2 * t) = -2 * t * deriv r (w + t) := by ring
  rw [hdiff1, hdiff2, hm1, hm2] at hPr
  have hq : ∀ a b : ℝ, a / (4 * t ^ 2) - b / (2 * t) = (2 * t)⁻¹ * (a / (2 * t) - b) :=
    fun a b ↦ by field_simp [ht]; ring
  rw [hq, hq]
  linear_combination -(2 * t)⁻¹ * hPr

private lemma hasSymmDerivAt_deriv_r_zero {J : Set ℝ} {r pA pB : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hpA : ContDiffOn ℝ 1 pA J) (hpA_pos : ∀ u ∈ J, 0 < pA u)
    (hpB : ContDiffOn ℝ 1 pB J) (hpB_pos : ∀ u ∈ J, 0 < pB u)
    (hne : ∀ u ∈ J, pA u ≠ pB u)
    (hint : LocallyOffDiagEqualOn J
      (fun x ↦ intDiffLHS r (x 0) (x 1))
      (fun x ↦ intDiffRHS r pA pB (x 0) (x 1)))
    {w : ℝ} (hw : w ∈ J) :
    HasSymmDerivAt (deriv r) 0 w := by
  let α : ℝ → ℝ := fun t ↦
    (r (w + t) - r (w - t)) / (4 * t ^ 2) - deriv r (w - t) / (2 * t)
  let β : ℝ → ℝ := fun t ↦
    (r (w + t) - r (w - t)) / (4 * t ^ 2) - deriv r (w + t) / (2 * t)
  let E₁ : ℝ → ℝ := fun t ↦ pA (w + t) / r (w - t) * α t + pB (w - t) / r (w + t) * β t
  let E₂ : ℝ → ℝ := fun t ↦ pA (w - t) / r (w + t) * β t + pB (w + t) / r (w - t) * α t
  have hE₁ : Tendsto E₁ (𝓝[≠] 0) (𝓝 0) :=
    tendsto_lhs_Pr_div_two_zero hJ hr hr_pos hpA hpA_pos hpB hpB_pos hint hw
  have hE₂ : Tendsto E₂ (𝓝[≠] 0) (𝓝 0) := by
    have hcomp := (hE₁.comp tendsto_neg_nhdsNE_zero).neg
    rw [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    dsimp [E₁, E₂, α, β, Function.comp_def]
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [ht]
    ring
  have hw_nhds : J ∈ 𝓝 w := hJ.isOpen.mem_nhds hw
  have hadd : Tendsto (fun t : ℝ ↦ w + t) (𝓝 0) (𝓝 w) := by
    simpa [add_zero] using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hsub : Tendsto (fun t : ℝ ↦ w - t) (𝓝 0) (𝓝 w) := by
    simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hr_p := (hr.continuousOn.continuousAt hw_nhds).tendsto.comp hadd
  have hr_m := (hr.continuousOn.continuousAt hw_nhds).tendsto.comp hsub
  have hpA_p := (hpA.continuousOn.continuousAt hw_nhds).tendsto.comp hadd
  have hpA_m := (hpA.continuousOn.continuousAt hw_nhds).tendsto.comp hsub
  have hpB_p := (hpB.continuousOn.continuousAt hw_nhds).tendsto.comp hadd
  have hpB_m := (hpB.continuousOn.continuousAt hw_nhds).tendsto.comp hsub
  let K : ℝ → ℝ := fun t ↦ r (w - t) * (pB (w + t) * pB (w - t) - pA (w + t) * pA (w - t))
  have hK0_ne : r w * (pB w * pB w - pA w * pA w) ≠ 0 := by
    have hdiff : pB w * pB w - pA w * pA w = (pB w - pA w) * (pB w + pA w) := by ring
    rw [hdiff]
    exact mul_ne_zero (hr_pos w hw).ne'
      (mul_ne_zero (sub_ne_zero.mpr (hne w hw).symm)
        (add_pos (hpB_pos w hw) (hpA_pos w hw)).ne')
  have hK_lim : Tendsto K (𝓝 0) (𝓝 (r w * (pB w * pB w - pA w * pA w))) :=
    hr_m.mul ((hpB_p.mul hpB_m).sub (hpA_p.mul hpA_m))
  have hKβ : Tendsto (fun t ↦ K t * β t) (𝓝[≠] 0) (𝓝 0) := by
    have hm1 := ((((hr_m.mul hr_p).mul hpB_p).mono_left nhdsWithin_le_nhds).mul hE₁)
    have hm2 := ((((hr_m.mul hr_p).mul hpA_p).mono_left nhdsWithin_le_nhds).mul hE₂)
    have hlin := hm1.sub hm2
    rw [mul_zero, mul_zero, sub_self] at hlin
    refine hlin.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hadd.eventually hw_nhds),
      mem_nhdsWithin_of_mem_nhds (hsub.eventually hw_nhds)] with t hwp hwm
    have hrp_ne : r (w + t) ≠ 0 := (hr_pos _ hwp).ne'
    have hrm_ne : r (w - t) ≠ 0 := (hr_pos _ hwm).ne'
    dsimp [K, E₁, E₂, Function.comp_def]
    field_simp [hrp_ne, hrm_ne]
    ring
  have hβ : Tendsto β (𝓝[≠] 0) (𝓝 0) := by
    have hinv := ((hK_lim.inv₀ hK0_ne).mono_left nhdsWithin_le_nhds).mul hKβ
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK_lim.eventually_ne hK0_ne)] with t hKt
    exact inv_mul_cancel_left₀ hKt (β t)
  have hα : Tendsto α (𝓝[≠] 0) (𝓝 0) := by
    have hcomp := (hβ.comp tendsto_neg_nhdsNE_zero).neg
    rw [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    dsimp [α, β, Function.comp_def]
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [ht]
    ring
  rw [hasSymmDerivAt_iff]
  have hdiff_lim : Tendsto (fun t ↦ α t - β t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hα.sub hβ
  refine hdiff_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [symmDiffQuot_apply, smul_eq_mul]
  dsimp [α, β]
  field_simp [ht]
  ring

/-- Affine weight rigidity (two-weight form): if `r, pA, pB` are positive $C^1$ functions on `J`
with `pA u ≠ pB u` for all `u ∈ J` and `intDiffLHS r` and `intDiffRHS r pA pB` agree locally off
the diagonal on `J^2`, then `r` is affine on `J`. -/
theorem exists_affine_of_intDiff_two {J : Set ℝ} {r pA pB : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hpA : ContDiffOn ℝ 1 pA J) (hpA_pos : ∀ u ∈ J, 0 < pA u)
    (hpB : ContDiffOn ℝ 1 pB J) (hpB_pos : ∀ u ∈ J, 0 < pB u)
    (hne : ∀ u ∈ J, pA u ≠ pB u)
    (hint : LocallyOffDiagEqualOn J
      (fun x ↦ intDiffLHS r (x 0) (x 1))
      (fun x ↦ intDiffRHS r pA pB (x 0) (x 1))) :
    ∃ c d : ℝ, ∀ u ∈ J, r u = c * u + d :=
  exists_affine_of_contDiffOn_one_hasSymmDerivAt_deriv_zero hJ hr
    fun _ hw ↦ hasSymmDerivAt_deriv_r_zero hJ hr hr_pos hpA hpA_pos hpB hpB_pos hne hint hw

/-- Affine weight rigidity (indexed weight-tuple form): if `r`, `P i`, and `P j` are positive $C^1$
functions on `J` with `P i u ≠ P j u` for all `u ∈ J` and `intDiffLHS r` and
`intDiffRHS r (P i) (P j)` agree locally off the diagonal on `J^2`, then `r` is affine on `J`. -/
theorem exists_affine_of_intDiff {n : ℕ} {J : Set ℝ} {r : ℝ → ℝ} {P : Fin n → ℝ → ℝ}
    {i j : Fin n} (hJ : Real.IsOpenInterval J)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u)
    (hPi : ContDiffOn ℝ 1 (P i) J) (hPi_pos : ∀ u ∈ J, 0 < P i u)
    (hPj : ContDiffOn ℝ 1 (P j) J) (hPj_pos : ∀ u ∈ J, 0 < P j u)
    (hne : ∀ u ∈ J, P i u ≠ P j u)
    (hint : LocallyOffDiagEqualOn J
      (fun x ↦ intDiffLHS r (x 0) (x 1))
      (fun x ↦ intDiffRHS r (P i) (P j) (x 0) (x 1))) :
    ∃ c d : ℝ, ∀ u ∈ J, r u = c * u + d :=
  exists_affine_of_intDiff_two hJ hr hr_pos hPi hPi_pos hPj hPj_pos hne hint

end Papers.arxiv_2410_16074
