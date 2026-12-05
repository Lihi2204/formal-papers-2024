module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_14058.Relations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Shannon Mutual Information and the "Cruelest Cut"

This module formalizes the information-theoretic degeneracy measure from Section 6
of Sergiy Koshkin's *"Is Peirce's reduction thesis gerrymandered?"* (`arXiv:2406.14058v1`):

1. **Empirical uniform distributions across bipartitions (`empiricalJointProb`,
   `empiricalLeftProb`, `empiricalRightProb`, `empiricalJointMeasure`)**: for a finite nonempty
   `n`-ary relation `R` on a finite domain `D` and a nontrivial bipartition `(L, R)` of `Fin n`,
   the joint and marginal probabilities and discrete joint measure induced by the uniform
   distribution on the tuples of `R`.
2. **Shannon mutual information and the cruelest cut (`empiricalMutualInformation`,
   `cruelestCut`, `mutualInfo_empiricalJointMeasure_eq`)**: `I(X_L; X_R)` across a bipartition,
   its canonical identification with `InformationTheory.mutualInfo`, and its minimum over all
   nontrivial bipartitions.
3. **Non-negativity, exact degeneracy characterization, and strict positivity on pluridentities
   (`empiricalMutualInformation_nonneg`, `empiricalMutualInformation_eq_zero_iff`,
   `cruelestCut_eq_zero_of_isDegenerate`, `cruelestCut_eq_zero_iff_isDegenerate`,
   `cruelestCut_pluridentity_pos`)**: proving `I(X_L; X_R) ≥ 0` via Gibbs's inequality,
   `I(X_L; X_R) = 0` iff the empirical joint distribution factors into its marginals,
   `cruelestCut(R) = 0 ↔ IsDegenerate R` for `n ≥ 2`, and `cruelestCut(I_n) = log |D| > 0` for
   `n ≥ 2` and `|D| ≥ 2`.

## Main declarations

- `Papers.arxiv_2406_14058.empiricalJointProb`,
  `Papers.arxiv_2406_14058.empiricalLeftProb`,
  `Papers.arxiv_2406_14058.empiricalRightProb`: uniform joint and marginal probabilities.
- `Papers.arxiv_2406_14058.empiricalJointMeasure`: discrete joint probability measure on
  `(bp.left → D) × (bp.right → D)` induced by the uniform distribution on `R`.
- `Papers.arxiv_2406_14058.empiricalMutualInformation`: Shannon mutual information across a
  nontrivial bipartition.
- `Papers.arxiv_2406_14058.mutualInfo_empiricalJointMeasure_eq`: bridge identifying
  `InformationTheory.mutualInfo (empiricalJointMeasure R bp)` with
  `ENNReal.ofReal (empiricalMutualInformation R bp)`.
- `Papers.arxiv_2406_14058.cruelestCut`: minimal mutual information over nontrivial
  bipartitions.
- `Papers.arxiv_2406_14058.empiricalMutualInformation_nonneg`: non-negativity of mutual
  information.
- `Papers.arxiv_2406_14058.empiricalMutualInformation_eq_zero_iff`: mutual information vanishes
  iff the joint distribution equals the product of its marginals.
- `Papers.arxiv_2406_14058.cruelestCut_eq_zero_of_isDegenerate`,
  `Papers.arxiv_2406_14058.cruelestCut_eq_zero_iff_isDegenerate`: vanishing of the cruelest cut
  characterizes multiplicative degeneracy for `n ≥ 2`.
- `Papers.arxiv_2406_14058.cruelestCut_pluridentity_pos`: `cruelestCut(I_n) = log |D| > 0` for
  `n ≥ 2` and `[Nontrivial D]`.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 6: `empiricalJointProb`, `empiricalLeftProb`,
    `empiricalRightProb`, `empiricalJointMeasure`, `empiricalMutualInformation`,
    `mutualInfo_empiricalJointMeasure_eq`, `cruelestCut`, `empiricalMutualInformation_nonneg`,
    `empiricalMutualInformation_eq_zero_iff`, `cruelestCut_eq_zero_of_isDegenerate`,
    `cruelestCut_eq_zero_iff_isDegenerate`, `cruelestCut_pluridentity_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14058

universe u

section MutualInformation

variable {D : Type u} [Fintype D]

/-- Empirical joint probability of `(x|_L, x|_R)` under the uniform distribution over the tuples
of a finite nonempty `n`-ary relation `R`. -/
noncomputable def empiricalJointProb {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) (v : bp.right → D) : ℝ :=
  ((@Finset.filter (Fin n → D)
      (fun x ↦ (fun i ↦ x i.1) = u ∧ (fun j ↦ x j.1) = v)
      (Classical.decPred _)
      (@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ)).card : ℝ) /
    ((@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ).card : ℝ)

/-- Definitional unfolding of `empiricalJointProb`. -/
theorem empiricalJointProb_def {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) (v : bp.right → D) :
    empiricalJointProb R bp u v =
      ((@Finset.filter (Fin n → D)
          (fun x ↦ (fun i ↦ x i.1) = u ∧ (fun j ↦ x j.1) = v)
          (Classical.decPred _)
          (@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ)).card : ℝ) /
        ((@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ).card : ℝ) := by
  rfl

/-- Empirical left marginal probability of `x|_L = u` under the uniform distribution on `R`. -/
noncomputable def empiricalLeftProb {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) : ℝ :=
  ((@Finset.filter (Fin n → D) (fun x ↦ (fun i ↦ x i.1) = u) (Classical.decPred _)
      (@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ)).card : ℝ) /
    ((@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ).card : ℝ)

/-- Definitional unfolding of `empiricalLeftProb`. -/
theorem empiricalLeftProb_def {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) :
    empiricalLeftProb R bp u =
      ((@Finset.filter (Fin n → D) (fun x ↦ (fun i ↦ x i.1) = u) (Classical.decPred _)
          (@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ)).card : ℝ) /
        ((@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ).card : ℝ) := by
  rfl

/-- Empirical right marginal probability of `x|_R = v` under the uniform distribution on `R`. -/
noncomputable def empiricalRightProb {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (v : bp.right → D) : ℝ :=
  ((@Finset.filter (Fin n → D) (fun x ↦ (fun j ↦ x j.1) = v) (Classical.decPred _)
      (@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ)).card : ℝ) /
    ((@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ).card : ℝ)

/-- Definitional unfolding of `empiricalRightProb`. -/
theorem empiricalRightProb_def {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (v : bp.right → D) :
    empiricalRightProb R bp v =
      ((@Finset.filter (Fin n → D) (fun x ↦ (fun j ↦ x j.1) = v) (Classical.decPred _)
          (@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ)).card : ℝ) /
        ((@Finset.filter (Fin n → D) R (Classical.decPred R) Finset.univ).card : ℝ) := by
  rfl

/-- Shannon mutual information `I(X_L; X_R)` across a bipartition `bp` under the uniform
distribution on the tuples of `R`. -/
noncomputable def empiricalMutualInformation {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) : ℝ :=
  ∑ u : bp.left → D, ∑ v : bp.right → D,
    empiricalJointProb R bp u v *
      Real.log (empiricalJointProb R bp u v /
        (empiricalLeftProb R bp u * empiricalRightProb R bp v))

/-- Definitional unfolding of `empiricalMutualInformation`. -/
theorem empiricalMutualInformation_def {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) :
    empiricalMutualInformation R bp =
      ∑ u : bp.left → D, ∑ v : bp.right → D,
        empiricalJointProb R bp u v *
          Real.log (empiricalJointProb R bp u v /
            (empiricalLeftProb R bp u * empiricalRightProb R bp v)) := by
  rfl

/-- The "cruelest cut": minimal Shannon mutual information over all nontrivial bipartitions of
the `n` places of `R`. -/
noncomputable def cruelestCut {n : ℕ} (R : Relation D n) : ℝ :=
  ⨅ bp : NontrivialBipartition n, empiricalMutualInformation R bp

/-- Definitional unfolding of `cruelestCut`. -/
theorem cruelestCut_def {n : ℕ} (R : Relation D n) :
    cruelestCut R = ⨅ bp : NontrivialBipartition n, empiricalMutualInformation R bp := by
  rfl

private theorem empiricalJointProb_eq_filter {n : ℕ} (R : Relation D n) [DecidableEq D]
    [DecidablePred R] (bp : NontrivialBipartition n) (u : bp.left → D) (v : bp.right → D) :
    empiricalJointProb R bp u v =
      (((Finset.univ.filter R).filter
        (fun x ↦ (fun i ↦ x i.1) = u ∧ (fun j ↦ x j.1) = v)).card : ℝ) /
      ((Finset.univ.filter R).card : ℝ) := by
  rw [empiricalJointProb_def,
    Finset.filter_congr_decidable Finset.univ R (Classical.decPred R),
    Finset.filter_congr_decidable (Finset.univ.filter R) _ (Classical.decPred _)]

private theorem empiricalLeftProb_eq_filter {n : ℕ} (R : Relation D n) [DecidableEq D]
    [DecidablePred R] (bp : NontrivialBipartition n) (u : bp.left → D) :
    empiricalLeftProb R bp u =
      (((Finset.univ.filter R).filter (fun x ↦ (fun i ↦ x i.1) = u)).card : ℝ) /
      ((Finset.univ.filter R).card : ℝ) := by
  rw [empiricalLeftProb_def,
    Finset.filter_congr_decidable Finset.univ R (Classical.decPred R),
    Finset.filter_congr_decidable (Finset.univ.filter R) _ (Classical.decPred _)]

private theorem empiricalRightProb_eq_filter {n : ℕ} (R : Relation D n) [DecidableEq D]
    [DecidablePred R] (bp : NontrivialBipartition n) (v : bp.right → D) :
    empiricalRightProb R bp v =
      (((Finset.univ.filter R).filter (fun x ↦ (fun j ↦ x j.1) = v)).card : ℝ) /
      ((Finset.univ.filter R).card : ℝ) := by
  rw [empiricalRightProb_def,
    Finset.filter_congr_decidable Finset.univ R (Classical.decPred R),
    Finset.filter_congr_decidable (Finset.univ.filter R) _ (Classical.decPred _)]

private theorem filter_univ_nonempty {n : ℕ} {R : Relation D n} [DecidablePred R]
    (hne : ∃ x, R x) : (Finset.univ.filter R).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

private def splitEquiv {n : ℕ} (bp : NontrivialBipartition n) :
    (Fin n → D) ≃ ((bp.left → D) × (bp.right → D)) where
  toFun x := (fun i ↦ x i.1, fun j ↦ x j.1)
  invFun uv k :=
    if hk : k ∈ bp.left then uv.1 ⟨k, hk⟩
    else uv.2 ⟨k, (Finset.mem_union.mp (bp.union_eq ▸ Finset.mem_univ k)).resolve_left hk⟩
  left_inv x := by
    ext k
    by_cases hk : k ∈ bp.left <;> simp [hk]
  right_inv uv := by
    rcases uv with ⟨u, v⟩
    ext k
    · simp [k.2]
    · have hk : k.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint k.2
      simp [hk]

private theorem empiricalJointProb_nonneg {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) (v : bp.right → D) :
    0 ≤ empiricalJointProb R bp u v := by
  rw [empiricalJointProb_def]
  positivity

private theorem empiricalLeftProb_nonneg {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) :
    0 ≤ empiricalLeftProb R bp u := by
  rw [empiricalLeftProb_def]
  positivity

private theorem empiricalRightProb_nonneg {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (v : bp.right → D) :
    0 ≤ empiricalRightProb R bp v := by
  rw [empiricalRightProb_def]
  positivity

private theorem empiricalLeftProb_eq_sum {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) :
    ∑ v : bp.right → D, empiricalJointProb R bp u v = empiricalLeftProb R bp u := by
  classical
  simp_rw [empiricalJointProb_eq_filter, empiricalLeftProb_eq_filter,
    div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  norm_cast
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → D ↦ (fun j : bp.right ↦ x j.1))
    (s := (Finset.univ.filter R).filter (fun x ↦ (fun i ↦ x i.1) = u))
    (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private theorem empiricalRightProb_eq_sum {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (v : bp.right → D) :
    ∑ u : bp.left → D, empiricalJointProb R bp u v = empiricalRightProb R bp v := by
  classical
  simp_rw [empiricalJointProb_eq_filter, empiricalRightProb_eq_filter,
    div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  norm_cast
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → D ↦ (fun i : bp.left ↦ x i.1))
    (s := (Finset.univ.filter R).filter (fun x ↦ (fun j ↦ x j.1) = v))
    (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private theorem sum_empiricalLeftProb {n : ℕ} {R : Relation D n}
    (hne : ∃ x, R x) (bp : NontrivialBipartition n) :
    ∑ u : bp.left → D, empiricalLeftProb R bp u = 1 := by
  classical
  have hne' := filter_univ_nonempty hne
  simp_rw [empiricalLeftProb_eq_filter, div_eq_mul_inv, ← Finset.sum_mul]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → D ↦ (fun i : bp.left ↦ x i.1))
    (s := Finset.univ.filter R)
    (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  have hcard : (∑ u : bp.left → D,
      ((Finset.univ.filter R).filter (fun x ↦ (fun i ↦ x i.1) = u)).card) =
      (Finset.univ.filter R).card := hpart.symm
  have hcast : (∑ u : bp.left → D,
      (((Finset.univ.filter R).filter (fun x ↦ (fun i ↦ x i.1) = u)).card : ℝ)) =
      ((Finset.univ.filter R).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcast]
  have hpos : (0 : ℝ) < ((Finset.univ.filter R).card : ℝ) := by
    exact_mod_cast hne'.card_pos
  exact mul_inv_cancel₀ hpos.ne'

private theorem sum_empiricalRightProb {n : ℕ} {R : Relation D n}
    (hne : ∃ x, R x) (bp : NontrivialBipartition n) :
    ∑ v : bp.right → D, empiricalRightProb R bp v = 1 := by
  classical
  have hne' := filter_univ_nonempty hne
  simp_rw [empiricalRightProb_eq_filter, div_eq_mul_inv, ← Finset.sum_mul]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → D ↦ (fun j : bp.right ↦ x j.1))
    (s := Finset.univ.filter R)
    (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  have hcard : (∑ v : bp.right → D,
      ((Finset.univ.filter R).filter (fun x ↦ (fun j ↦ x j.1) = v)).card) =
      (Finset.univ.filter R).card := hpart.symm
  have hcast : (∑ v : bp.right → D,
      (((Finset.univ.filter R).filter (fun x ↦ (fun j ↦ x j.1) = v)).card : ℝ)) =
      ((Finset.univ.filter R).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcast]
  have hpos : (0 : ℝ) < ((Finset.univ.filter R).card : ℝ) := by
    exact_mod_cast hne'.card_pos
  exact mul_inv_cancel₀ hpos.ne'

private theorem empiricalJointProb_le_left {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) (v : bp.right → D) :
    empiricalJointProb R bp u v ≤ empiricalLeftProb R bp u := by
  rw [← empiricalLeftProb_eq_sum R bp u]
  exact Finset.single_le_sum (fun v' _ ↦ empiricalJointProb_nonneg R bp u v') (Finset.mem_univ v)

private theorem empiricalJointProb_le_right {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) (v : bp.right → D) :
    empiricalJointProb R bp u v ≤ empiricalRightProb R bp v := by
  rw [← empiricalRightProb_eq_sum R bp v]
  exact Finset.single_le_sum (fun u' _ ↦ empiricalJointProb_nonneg R bp u' v) (Finset.mem_univ u)

private theorem log_eq_sub_one_iff {x : ℝ} (hx : 0 < x) :
    Real.log x = x - 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.log_one, sub_self]⟩
  by_contra hx1
  have hlog : Real.log x ≠ 0 := fun h0 ↦ hx1 (by rw [← Real.exp_log hx, h0, Real.exp_zero])
  have hlt := Real.add_one_lt_exp hlog
  rw [Real.exp_log hx] at hlt
  linarith

private theorem gibbs_term_nonneg_and_eq_zero {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) (u : bp.left → D) (v : bp.right → D) :
    (0 ≤ empiricalJointProb R bp u v *
        Real.log (empiricalJointProb R bp u v /
          (empiricalLeftProb R bp u * empiricalRightProb R bp v)) -
        (empiricalJointProb R bp u v -
          empiricalLeftProb R bp u * empiricalRightProb R bp v)) ∧
      (empiricalJointProb R bp u v *
          Real.log (empiricalJointProb R bp u v /
            (empiricalLeftProb R bp u * empiricalRightProb R bp v)) -
          (empiricalJointProb R bp u v -
            empiricalLeftProb R bp u * empiricalRightProb R bp v) = 0 →
        empiricalJointProb R bp u v =
          empiricalLeftProb R bp u * empiricalRightProb R bp v) := by
  set p := empiricalJointProb R bp u v
  set q := empiricalLeftProb R bp u * empiricalRightProb R bp v
  by_cases hp0 : p = 0
  · rw [hp0, zero_mul]
    have hq : 0 ≤ q :=
      mul_nonneg (empiricalLeftProb_nonneg R bp u) (empiricalRightProb_nonneg R bp v)
    exact ⟨by linarith, fun h0 ↦ by linarith⟩
  · have hp : 0 < p := lt_of_le_of_ne (empiricalJointProb_nonneg R bp u v) (Ne.symm hp0)
    have hq : 0 < q := mul_pos
      (lt_of_lt_of_le hp (empiricalJointProb_le_left R bp u v))
      (lt_of_lt_of_le hp (empiricalJointProb_le_right R bp u v))
    have hlog_inv : Real.log (p / q) = - Real.log (q / p) := by rw [← Real.log_inv, inv_div]
    have hdiv : p * (q / p - 1) = q - p := by rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
    have hmul : p * Real.log (q / p) ≤ q - p :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le).trans_eq hdiv
    rw [hlog_inv, mul_neg]
    refine ⟨by linarith, fun h0 ↦ ?_⟩
    have hlog_eq : Real.log (q / p) = q / p - 1 :=
      mul_left_cancel₀ hp.ne' ((by linarith : p * Real.log (q / p) = q - p).trans hdiv.symm)
    exact ((div_eq_one_iff_eq hp.ne').mp ((log_eq_sub_one_iff (div_pos hq hp)).mp hlog_eq)).symm

private theorem sum_empiricalJointProb_sub_prod_eq_zero {n : ℕ} {R : Relation D n}
    (hne : ∃ x, R x) (bp : NontrivialBipartition n) :
    (∑ u : bp.left → D, ∑ v : bp.right → D,
      (empiricalJointProb R bp u v -
        empiricalLeftProb R bp u * empiricalRightProb R bp v)) = 0 := by
  simp_rw [Finset.sum_sub_distrib, empiricalLeftProb_eq_sum, ← Finset.mul_sum,
    sum_empiricalRightProb hne bp, mul_one, sum_empiricalLeftProb hne bp, sub_self]

/-- **Non-negativity of Shannon mutual information**: for any finite nonempty relation `R` and any
nontrivial bipartition `bp`, `0 ≤ I(X_L; X_R)`. -/
theorem empiricalMutualInformation_nonneg {n : ℕ} {R : Relation D n}
    (hne : ∃ x, R x) (bp : NontrivialBipartition n) :
    0 ≤ empiricalMutualInformation R bp := by
  have hsum_le :
      (∑ u : bp.left → D, ∑ v : bp.right → D,
        (empiricalJointProb R bp u v - empiricalLeftProb R bp u * empiricalRightProb R bp v)) ≤
      empiricalMutualInformation R bp :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      sub_nonneg.mp (gibbs_term_nonneg_and_eq_zero R bp u v).1
  linarith [sum_empiricalJointProb_sub_prod_eq_zero hne bp]

/-- **Zero mutual information iff independence across the bipartition**: for a finite nonempty
relation `R` and a nontrivial bipartition `bp`, `empiricalMutualInformation R bp = 0` if and only
if the empirical joint distribution factors as the product of its left and right marginals. -/
theorem empiricalMutualInformation_eq_zero_iff {n : ℕ} {R : Relation D n}
    (hne : ∃ x, R x) (bp : NontrivialBipartition n) :
    empiricalMutualInformation R bp = 0 ↔
      ∀ (u : bp.left → D) (v : bp.right → D),
        empiricalJointProb R bp u v =
          empiricalLeftProb R bp u * empiricalRightProb R bp v := by
  constructor
  · intro hzero
    let g : (bp.left → D) → (bp.right → D) → ℝ := fun u v ↦
      empiricalJointProb R bp u v *
        Real.log (empiricalJointProb R bp u v /
          (empiricalLeftProb R bp u * empiricalRightProb R bp v)) -
        (empiricalJointProb R bp u v -
          empiricalLeftProb R bp u * empiricalRightProb R bp v)
    have hg_nonneg : ∀ u v, 0 ≤ g u v := fun u v ↦ (gibbs_term_nonneg_and_eq_zero R bp u v).1
    have hsum_g : (∑ u : bp.left → D, ∑ v : bp.right → D, g u v) = 0 := by
      have hsplit : (∑ u : bp.left → D, ∑ v : bp.right → D, g u v) =
          empiricalMutualInformation R bp -
            ∑ u : bp.left → D, ∑ v : bp.right → D,
              (empiricalJointProb R bp u v -
                empiricalLeftProb R bp u * empiricalRightProb R bp v) := by
        dsimp only [g]
        rw [empiricalMutualInformation_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_sub_distrib _ _
      rw [hsplit, hzero, sum_empiricalJointProb_sub_prod_eq_zero hne bp, sub_self]
    have hu_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hg_nonneg u v)).mp hsum_g
    intro u v
    exact (gibbs_term_nonneg_and_eq_zero R bp u v).2
      ((Finset.sum_eq_zero_iff_of_nonneg (fun v' _ ↦ hg_nonneg u v')).mp
        (hu_zero u (Finset.mem_univ u)) v (Finset.mem_univ v))
  · intro hprod
    rw [empiricalMutualInformation_def]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [hprod u v]
    by_cases hq0 : empiricalLeftProb R bp u * empiricalRightProb R bp v = 0
    · rw [hq0, zero_mul]
    · rw [div_self hq0, Real.log_one, mul_zero]

/-- **Cruelest cut vanishes on degenerate relations**: if `R` is finite, nonempty, and
multiplicatively degenerate, then `cruelestCut R = 0`. -/
theorem cruelestCut_eq_zero_of_isDegenerate {n : ℕ} {R : Relation D n}
    (hne : ∃ x, R x) (hdeg : IsDegenerate R) :
    cruelestCut R = 0 := by
  obtain ⟨bp, R₁, R₂, hR⟩ := hdeg
  classical
  have hne' := filter_univ_nonempty hne
  let S₁ : Finset (bp.left → D) := Finset.univ.filter (fun u ↦ R₁ u)
  let S₂ : Finset (bp.right → D) := Finset.univ.filter (fun v ↦ R₂ v)
  let e : (Fin n → D) ≃ ((bp.left → D) × (bp.right → D)) := splitEquiv bp
  have he_fst : ∀ (u : bp.left → D) (v : bp.right → D),
      (fun i : bp.left ↦ e.symm (u, v) i.1) = u :=
    fun u v ↦ congrArg Prod.fst (e.apply_symm_apply (u, v))
  have he_snd : ∀ (u : bp.left → D) (v : bp.right → D),
      (fun j : bp.right ↦ e.symm (u, v) j.1) = v :=
    fun u v ↦ congrArg Prod.snd (e.apply_symm_apply (u, v))
  have hcard_total : (Finset.univ.filter R).card = S₁.card * S₂.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, ((hR x).mp hx.2).1⟩, ⟨Finset.mem_univ _, ((hR x).mp hx.2).2⟩⟩
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at huv
      refine ⟨e.symm (u, v), ?_, e.apply_symm_apply (u, v)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hR _).mpr ?_⟩
      exact ⟨(he_fst u v).symm ▸ huv.1.2, (he_snd u v).symm ▸ huv.2.2⟩
  have hS1_pos : (0 : ℝ) < (S₁.card : ℝ) := by
    have : 0 < S₁.card * S₂.card := hcard_total ▸ hne'.card_pos
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hS2_pos : (0 : ℝ) < (S₂.card : ℝ) := by
    have : 0 < S₁.card * S₂.card := hcard_total ▸ hne'.card_pos
    exact_mod_cast Nat.pos_of_mul_pos_left this
  have hcard_left : ∀ u : bp.left → D,
      ((Finset.univ.filter R).filter (fun x ↦ (fun i ↦ x i.1) = u)).card =
        (if R₁ u then 1 else 0) * S₂.card := by
    intro u
    by_cases hu : R₁ u
    · rw [ite_eq_left hu, one_mul]
      refine Finset.card_bij (fun x _ ↦ (e x).2) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ((hR x).mp hx.1).2⟩
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        apply e.injective
        ext k
        · exact congrFun (hx₁.2.trans hx₂.2.symm) k
        · exact congrFun h k
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨e.symm (u, v), ?_, he_snd u v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hR _).mpr ⟨(he_fst u v).symm ▸ hu, (he_snd u v).symm ▸ hv.2⟩, he_fst u v⟩
    · rw [ite_eq_right hu, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx heq
      rw [Finset.mem_filter] at hx
      exact hu (heq ▸ ((hR x).mp hx.2).1)
  have hcard_right : ∀ v : bp.right → D,
      ((Finset.univ.filter R).filter (fun x ↦ (fun j ↦ x j.1) = v)).card =
        S₁.card * (if R₂ v then 1 else 0) := by
    intro v
    by_cases hv : R₂ v
    · rw [ite_eq_left hv, mul_one]
      refine Finset.card_bij (fun x _ ↦ (e x).1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ((hR x).mp hx.1).1⟩
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        apply e.injective
        ext k
        · exact congrFun h k
        · exact congrFun (hx₁.2.trans hx₂.2.symm) k
      · intro u hu
        rw [Finset.mem_filter] at hu
        refine ⟨e.symm (u, v), ?_, he_fst u v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hR _).mpr ⟨(he_fst u v).symm ▸ hu.2, (he_snd u v).symm ▸ hv⟩, he_snd u v⟩
    · rw [ite_eq_right hv, mul_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx heq
      rw [Finset.mem_filter] at hx
      exact hv (heq ▸ ((hR x).mp hx.2).2)
  have hcard_joint : ∀ (u : bp.left → D) (v : bp.right → D),
      ((Finset.univ.filter R).filter
        (fun x ↦ (fun i ↦ x i.1) = u ∧ (fun j ↦ x j.1) = v)).card =
        (if R₁ u then 1 else 0) * (if R₂ v then 1 else 0) := by
    intro u v
    by_cases huv : R₁ u ∧ R₂ v
    · rw [ite_eq_left huv.1, ite_eq_left huv.2, mul_one]
      have hset : ((Finset.univ.filter R).filter
          (fun x ↦ (fun i ↦ x i.1) = u ∧ (fun j ↦ x j.1) = v)) = {e.symm (u, v)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hxu, hxv⟩
          apply e.injective
          rw [e.apply_symm_apply]
          exact Prod.ext hxu hxv
        · rintro rfl
          exact ⟨(hR _).mpr ⟨(he_fst u v).symm ▸ huv.1, (he_snd u v).symm ▸ huv.2⟩,
            he_fst u v, he_snd u v⟩
      rw [hset, Finset.card_singleton]
    · have hzero : (if R₁ u then 1 else 0) * (if R₂ v then 1 else 0) = 0 := by
        by_cases hu : R₁ u
        · have hv : ¬ R₂ v := fun hv ↦ huv ⟨hu, hv⟩
          rw [ite_eq_right hv, mul_zero]
        · rw [ite_eq_right hu, zero_mul]
      rw [hzero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx ⟨hxu, hxv⟩
      rw [Finset.mem_filter] at hx
      have h12 := (hR x).mp hx.2
      exact huv ⟨hxu ▸ h12.1, hxv ▸ h12.2⟩
  have hmi_zero : empiricalMutualInformation R bp = 0 :=
    (empiricalMutualInformation_eq_zero_iff hne bp).mpr fun u v ↦ by
      rw [empiricalJointProb_eq_filter, empiricalLeftProb_eq_filter,
        empiricalRightProb_eq_filter, hcard_total, hcard_left, hcard_right, hcard_joint]
      push_cast
      field_simp [hS1_pos.ne', hS2_pos.ne']
  have : Nonempty (NontrivialBipartition n) := ⟨bp⟩
  have hbdd : BddBelow (Set.range (empiricalMutualInformation R)) :=
    ⟨0, fun _ ⟨bp', h⟩ ↦ h ▸ empiricalMutualInformation_nonneg hne bp'⟩
  rw [cruelestCut_def]
  refine le_antisymm ?_ (le_ciInf fun bp' ↦ empiricalMutualInformation_nonneg hne bp')
  calc
    (⨅ bp' : NontrivialBipartition n, empiricalMutualInformation R bp') ≤
        empiricalMutualInformation R bp := ciInf_le hbdd bp
    _ = 0 := hmi_zero

private theorem nonempty_nontrivialBipartition {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (NontrivialBipartition n) := by
  let k₀ : Fin n := ⟨0, by omega⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  exact ⟨{
    left := {k₀}
    right := Finset.univ.erase k₀
    left_nonempty := ⟨k₀, Finset.mem_singleton_self k₀⟩
    right_nonempty := ⟨k₁, Finset.mem_erase.mpr
      ⟨by simp [k₀, k₁, Fin.ext_iff], Finset.mem_univ k₁⟩⟩
    disjoint := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k₀ Finset.univ)
    union_eq := Finset.insert_erase (Finset.mem_univ k₀)
  }⟩

/-- **Cruelest cut of pluridentities is strictly positive**: on any finite domain `D` with at
least two elements and for any `n ≥ 2`, `cruelestCut(I_n) = log |D| > 0`. -/
theorem cruelestCut_pluridentity_pos [Nontrivial D] {n : ℕ} (hn : 2 ≤ n) :
    cruelestCut (pluridentity D n) = Real.log (Fintype.card D : ℝ) ∧
    0 < cruelestCut (pluridentity D n) := by
  classical
  let I : Relation D n := pluridentity D n
  have hI_iff : ∀ x : Fin n → D, I x ↔ ∃ d : D, x = fun _ ↦ d := fun x ↦ by
    dsimp only [I]
    rw [pluridentity_def]
    exact ⟨fun hx ↦ ⟨x ⟨0, by omega⟩, funext fun i ↦ hx i ⟨0, by omega⟩⟩,
      fun ⟨d, hd⟩ ↦ hd ▸ fun _ _ ↦ rfl⟩
  have hcard_I : (Finset.univ.filter I).card = Fintype.card D := by
    have himg : Finset.univ.filter I = Finset.univ.image (fun d : D ↦ (fun _ : Fin n ↦ d)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hI_iff]
      exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, hd.symm⟩, fun ⟨d, hd⟩ ↦ ⟨d, hd.symm⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h ⟨0, by omega⟩),
      Finset.card_univ]
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  have hmi_bp : ∀ bp : NontrivialBipartition n,
      empiricalMutualInformation I bp = Real.log (Fintype.card D : ℝ) := by
    intro bp
    obtain ⟨i₀, hi₀⟩ := bp.left_nonempty
    obtain ⟨j₀, hj₀⟩ := bp.right_nonempty
    let p₀ : bp.left := ⟨i₀, hi₀⟩
    let q₀ : bp.right := ⟨j₀, hj₀⟩
    have hjoint_prob : ∀ (u : bp.left → D) (v : bp.right → D),
        empiricalJointProb I bp u v =
          if u = (fun _ ↦ u p₀) ∧ v = (fun _ ↦ u p₀) then
            1 / (Fintype.card D : ℝ)
          else 0 := by
      intro u v
      rw [empiricalJointProb_eq_filter, hcard_I]
      by_cases huv : u = (fun _ ↦ u p₀) ∧ v = (fun _ ↦ u p₀)
      · rw [ite_eq_left huv]
        have hset : ((Finset.univ.filter I).filter
            (fun x ↦ (fun i ↦ x i.1) = u ∧ (fun j ↦ x j.1) = v)) = {fun _ ↦ u p₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hI_iff]
          exact ⟨fun ⟨⟨d, hd⟩, hxu, _⟩ ↦
            hd.trans (by ext; exact (congrFun hd p₀.1).symm.trans (congrFun hxu p₀)),
            fun h ↦ h ▸ ⟨⟨u p₀, rfl⟩, huv.1.symm, huv.2.symm⟩⟩
        rw [hset, Finset.card_singleton]
        norm_num
      · rw [ite_eq_right huv]
        have hset : ((Finset.univ.filter I).filter
            (fun x ↦ (fun i ↦ x i.1) = u ∧ (fun j ↦ x j.1) = v)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx ⟨hxu, hxv⟩
          rw [Finset.mem_filter, hI_iff] at hx
          obtain ⟨d, rfl⟩ := hx.2
          have hd : d = u p₀ := congrFun hxu p₀
          exact huv ⟨by ext p; rw [← hxu, hd], by ext q; rw [← hxv, hd]⟩
        rw [hset, Finset.card_empty]
        norm_num
    have hleft_prob : ∀ u : bp.left → D,
        empiricalLeftProb I bp u =
          if u = (fun _ ↦ u p₀) then 1 / (Fintype.card D : ℝ) else 0 := by
      intro u
      rw [← empiricalLeftProb_eq_sum I bp u]
      by_cases hu : u = fun _ ↦ u p₀
      · rw [ite_eq_left hu, Finset.sum_eq_single (fun _ : bp.right ↦ u p₀)]
        · rw [hjoint_prob, ite_eq_left ⟨hu, rfl⟩]
        · exact fun v _ hv ↦ by rw [hjoint_prob, ite_eq_right (fun h ↦ hv h.2)]
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
      · rw [ite_eq_right hu]
        exact Finset.sum_eq_zero fun v _ ↦ by rw [hjoint_prob, ite_eq_right (fun h ↦ hu h.1)]
    have hright_prob : ∀ v : bp.right → D,
        empiricalRightProb I bp v =
          if v = (fun _ ↦ v q₀) then 1 / (Fintype.card D : ℝ) else 0 := by
      intro v
      rw [← empiricalRightProb_eq_sum I bp v]
      by_cases hv : v = fun _ ↦ v q₀
      · rw [ite_eq_left hv, Finset.sum_eq_single (fun _ : bp.left ↦ v q₀)]
        · rw [hjoint_prob, ite_eq_left ⟨rfl, hv⟩]
        · intro u _ hu
          refine (hjoint_prob u v).trans (ite_eq_right fun h ↦ hu ?_)
          exact h.1.trans (by ext; exact (congrFun h.2 q₀).symm)
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
      · rw [ite_eq_right hv]
        refine Finset.sum_eq_zero fun u _ ↦ (hjoint_prob u v).trans (ite_eq_right fun h ↦ hv ?_)
        exact h.2.trans (by ext; exact (congrFun h.2 q₀).symm)
    rw [empiricalMutualInformation_def]
    have hsum_v : ∀ u : bp.left → D,
        (∑ v : bp.right → D, empiricalJointProb I bp u v *
          Real.log (empiricalJointProb I bp u v /
            (empiricalLeftProb I bp u * empiricalRightProb I bp v))) =
        if u = (fun _ ↦ u p₀) then
          (1 / (Fintype.card D : ℝ)) * Real.log (Fintype.card D : ℝ)
        else 0 := by
      intro u
      by_cases hu : u = fun _ ↦ u p₀
      · rw [ite_eq_left hu, Finset.sum_eq_single (fun _ : bp.right ↦ u p₀)]
        · rw [hjoint_prob, hleft_prob, hright_prob,
            ite_eq_left ⟨hu, rfl⟩, ite_eq_left hu,
            ite_eq_left (rfl : (fun _ : bp.right ↦ u p₀) = _)]
          congr 1
          have hdiv : (1 / (Fintype.card D : ℝ)) /
              ((1 / (Fintype.card D : ℝ)) * (1 / (Fintype.card D : ℝ))) =
              (Fintype.card D : ℝ) := by field_simp [hD_pos.ne']
          rw [hdiv]
        · exact fun v _ hvne ↦ by rw [hjoint_prob, ite_eq_right (fun h ↦ hvne h.2), zero_mul]
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
      · rw [ite_eq_right hu]
        exact Finset.sum_eq_zero fun v _ ↦ by
          rw [hjoint_prob, ite_eq_right (fun h ↦ hu h.1), zero_mul]
    simp_rw [hsum_v]
    have hdiag : (∑ u : bp.left → D,
        if u = (fun _ ↦ u p₀) then
          (1 / (Fintype.card D : ℝ)) * Real.log (Fintype.card D : ℝ)
        else 0) =
        ∑ d : D, (1 / (Fintype.card D : ℝ)) * Real.log (Fintype.card D : ℝ) := by
      refine Finset.sum_bij_ne_zero (fun u _ _ ↦ u p₀) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro u₁ _ hne₁ u₂ _ hne₂ hp_eq
        have hu₁ : u₁ = fun _ ↦ u₁ p₀ := by by_contra h; exact hne₁ (ite_eq_right h)
        have hu₂ : u₂ = fun _ ↦ u₂ p₀ := by by_contra h; exact hne₂ (ite_eq_right h)
        rw [hu₁, hu₂, hp_eq]
      · intro d _ _
        refine ⟨fun _ ↦ d, Finset.mem_univ _, ?_, rfl⟩
        rw [ite_eq_left rfl]
        have h1lt : (1 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := D)
        exact mul_ne_zero (one_div_ne_zero hD_pos.ne') (Real.log_pos h1lt).ne'
      · intro u _ hne
        have hu : u = fun _ ↦ u p₀ := by by_contra h; exact hne (ite_eq_right h)
        rw [ite_eq_left hu]
    rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hD_pos.ne']
  have : Nonempty (NontrivialBipartition n) := nonempty_nontrivialBipartition hn
  have hcut : cruelestCut I = Real.log (Fintype.card D : ℝ) := by
    rw [cruelestCut_def]
    simp_rw [hmi_bp]
    exact ciInf_const
  refine ⟨hcut, ?_⟩
  rw [hcut]
  have h1lt : (1 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := D)
  exact Real.log_pos h1lt

private theorem finite_nontrivialBipartition (n : ℕ) : Finite (NontrivialBipartition n) := by
  refine Finite.of_injective (fun bp : NontrivialBipartition n ↦ (bp.left, bp.right)) ?_
  rintro ⟨l₁, r₁, _, _, _, _⟩ ⟨l₂, r₂, _, _, _, _⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

/-- **Exact degeneracy characterization of the cruelest cut**: for any finite nonempty `n`-ary
relation `R` of adicity `n ≥ 2`, `cruelestCut R = 0` if and only if `R` is multiplicatively
degenerate. -/
theorem cruelestCut_eq_zero_iff_isDegenerate {n : ℕ} (hn : 2 ≤ n)
    {R : Relation D n} (hne : ∃ x, R x) :
    cruelestCut R = 0 ↔ IsDegenerate R := by
  refine ⟨fun hcut ↦ ?_, cruelestCut_eq_zero_of_isDegenerate hne⟩
  have : Finite (NontrivialBipartition n) := finite_nontrivialBipartition n
  have : Nonempty (NontrivialBipartition n) := nonempty_nontrivialBipartition hn
  rw [cruelestCut_def] at hcut
  obtain ⟨bp, hbp⟩ := exists_eq_ciInf_of_finite (f := empiricalMutualInformation R)
  have hprod := (empiricalMutualInformation_eq_zero_iff hne bp).mp (hbp.trans hcut)
  rw [isDegenerate_def]
  refine ⟨bp, fun u ↦ 0 < empiricalLeftProb R bp u,
    fun v ↦ 0 < empiricalRightProb R bp v, fun x ↦ ?_⟩
  classical
  have hne' := filter_univ_nonempty hne
  let u : bp.left → D := fun i ↦ x i.1
  let v : bp.right → D := fun j ↦ x j.1
  have hpos_card : (0 : ℝ) < ((Finset.univ.filter R).card : ℝ) := by exact_mod_cast hne'.card_pos
  have hRx_iff : R x ↔ 0 < empiricalJointProb R bp u v := by
    rw [empiricalJointProb_eq_filter, div_pos_iff_of_pos_right hpos_card]
    norm_cast
    rw [Finset.card_pos]
    refine ⟨fun hx ↦ ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl, rfl⟩⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    rw [Finset.mem_filter, Finset.mem_filter] at hy
    exact (splitEquiv bp).injective (Prod.ext hy.2.1 hy.2.2) ▸ hy.1.2
  rw [hRx_iff, hprod u v]
  refine ⟨fun hmul ↦ ⟨lt_of_le_of_ne (empiricalLeftProb_nonneg R bp u) fun h0 ↦ ?_,
    lt_of_le_of_ne (empiricalRightProb_nonneg R bp v) fun h0 ↦ ?_⟩, fun ⟨hL, hR⟩ ↦ mul_pos hL hR⟩
  · exact lt_irrefl (0 : ℝ) (by rwa [← h0, zero_mul] at hmul)
  · exact lt_irrefl (0 : ℝ) (by rwa [← h0, mul_zero] at hmul)

/-- Empirical joint probability measure on `(bp.left → D) × (bp.right → D)` (equipped with
discrete measurable spaces on both factors) induced by the uniform distribution over the tuples of
`R`. -/
noncomputable def empiricalJointMeasure {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) :
    @MeasureTheory.Measure ((bp.left → D) × (bp.right → D))
      (@Prod.instMeasurableSpace (bp.left → D) (bp.right → D) ⊤ ⊤) :=
  ∑ p : (bp.left → D) × (bp.right → D),
    ENNReal.ofReal (empiricalJointProb R bp p.1 p.2) •
      @MeasureTheory.Measure.dirac ((bp.left → D) × (bp.right → D))
        (@Prod.instMeasurableSpace (bp.left → D) (bp.right → D) ⊤ ⊤) p

/-- Definitional unfolding of `empiricalJointMeasure` as a finite sum of weighted Dirac masses. -/
theorem empiricalJointMeasure_def {n : ℕ} (R : Relation D n)
    (bp : NontrivialBipartition n) :
    empiricalJointMeasure R bp =
      ∑ p : (bp.left → D) × (bp.right → D),
        ENNReal.ofReal (empiricalJointProb R bp p.1 p.2) •
          @MeasureTheory.Measure.dirac ((bp.left → D) × (bp.right → D))
            (@Prod.instMeasurableSpace (bp.left → D) (bp.right → D) ⊤ ⊤) p := by
  rfl

private theorem mutualInfo_sum_dirac_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (P : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (ha : ∀ i, ∑ j, P i j = a i)
    (hb : ∀ j, ∑ i, P i j = b j)
    (hmass : ∑ i, a i = 1) :
    InformationTheory.mutualInfo
      (∑ p : ι × κ, ENNReal.ofReal (P p.1 p.2) • MeasureTheory.Measure.dirac p) =
      ENNReal.ofReal (∑ i, ∑ j, P i j * Real.log (P i j / (a i * b j))) := by
  classical
  let μ : MeasureTheory.Measure (ι × κ) :=
    ∑ p : ι × κ, ENNReal.ofReal (P p.1 p.2) • MeasureTheory.Measure.dirac p
  have hμ_apply : ∀ {s : Set (ι × κ)}, MeasurableSet s →
      μ s = ∑ p : ι × κ, if p ∈ s then ENNReal.ofReal (P p.1 p.2) else 0 := fun hs ↦ by
    simp only [sum_apply, smul_apply, MeasureTheory.Measure.dirac_apply' _ hs,
      Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, μ]
  have hμ_singleton : ∀ (i : ι) (j : κ), μ {(i, j)} = ENNReal.ofReal (P i j) := fun i j ↦ by
    rw [hμ_apply (MeasurableSet.singleton (i, j))]
    simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hμ_univ : μ Set.univ = 1 := by
    rw [hμ_apply MeasurableSet.univ]
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hP_nonneg p.1 p.2), Fintype.sum_prod_type]
    simp_rw [ha, hmass, ENNReal.ofReal_one]
  have : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_fst : ∀ i : ι, μ.fst {i} = ENNReal.ofReal (a i) := fun i ↦ by
    rw [MeasureTheory.Measure.fst_apply (MeasurableSet.singleton i),
      hμ_apply (measurable_fst (MeasurableSet.singleton i)), Fintype.sum_prod_type]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hP_nonneg i j), ha]
  have hμ_snd : ∀ j : κ, μ.snd {j} = ENNReal.ofReal (b j) := fun j ↦ by
    rw [MeasureTheory.Measure.snd_apply (MeasurableSet.singleton j),
      hμ_apply (measurable_snd (MeasurableSet.singleton j)), Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hP_nonneg i j), hb]
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦
    ha i ▸ Finset.sum_nonneg fun j _ ↦ hP_nonneg i j
  have hb_nonneg : ∀ j, 0 ≤ b j := fun j ↦
    hb j ▸ Finset.sum_nonneg fun i _ ↦ hP_nonneg i j
  have hprod_singleton : ∀ (i : ι) (j : κ),
      (μ.fst.prod μ.snd) {(i, j)} = ENNReal.ofReal (a i * b j) := by
    intro i j
    rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod, hμ_fst i, hμ_snd j,
      ← ENNReal.ofReal_mul (ha_nonneg i)]
  have hπ_real : ∀ (i : ι) (j : κ), μ.real {(i, j)} = Matrix.of P i j := by
    intro i j
    rw [MeasureTheory.measureReal_def, hμ_singleton i j, ENNReal.toReal_ofReal (hP_nonneg i j)]
    rfl
  have hR_real : ∀ (i : ι) (j : κ),
      (μ.fst.prod μ.snd).real {(i, j)} = Matrix.of (fun i' j' ↦ a i' * b j') i j := by
    intro i j
    rw [MeasureTheory.measureReal_def, hprod_singleton i j,
      ENNReal.toReal_ofReal (mul_nonneg (ha_nonneg i) (hb_nonneg j))]
    rfl
  have hPK : ∀ (i : ι) (j : κ),
      Matrix.of (fun i' j' ↦ a i' * b j') i j = 0 → Matrix.of P i j = 0 := by
    intro i j hab0
    change a i * b j = 0 at hab0
    change P i j = 0
    rcases mul_eq_zero.mp hab0 with ha0 | hb0
    · have hle : P i j ≤ a i := ha i ▸
        Finset.single_le_sum (fun j' _ ↦ hP_nonneg i j') (Finset.mem_univ j)
      linarith [hP_nonneg i j]
    · have hle : P i j ≤ b j := hb j ▸
        Finset.single_le_sum (fun i' _ ↦ hP_nonneg i' j) (Finset.mem_univ i)
      linarith [hP_nonneg i j]
  change InformationTheory.mutualInfo μ = _
  rw [InformationTheory.mutualInfo_def,
    MeasureTheory.Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
      μ (μ.fst.prod μ.snd) (Matrix.of P) (Matrix.of fun i j ↦ a i * b j) hπ_real hR_real hPK]
  have huniv_eq : (μ.fst.prod μ.snd).real Set.univ = μ.real Set.univ := by
    simp only [MeasureTheory.measureReal_def, MeasureTheory.measure_univ]
  rw [huniv_eq, add_sub_cancel_right, Matrix.relEntropy_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change P i j * Real.log (P i j) - P i j * Real.log (a i * b j) = _
  by_cases hP0 : P i j = 0
  · simp [hP0]
  · have hK0 : a i * b j ≠ 0 := fun h0 ↦ hP0 (hPK i j h0)
    rw [Real.log_div hP0 hK0, mul_sub]

/-- **Canonical `InformationTheory.mutualInfo` bridge**: for any finite nonempty relation `R` and
any nontrivial bipartition `bp`, the measure-theoretic mutual information of
`empiricalJointMeasure R bp` coincides with `ENNReal.ofReal (empiricalMutualInformation R bp)`. -/
theorem mutualInfo_empiricalJointMeasure_eq {n : ℕ} {R : Relation D n}
    (hne : ∃ x, R x) (bp : NontrivialBipartition n) :
    @InformationTheory.mutualInfo (bp.left → D) (bp.right → D) ⊤ ⊤ (empiricalJointMeasure R bp) =
      ENNReal.ofReal (empiricalMutualInformation R bp) := by
  exact @mutualInfo_sum_dirac_eq (bp.left → D) (bp.right → D) _ _
    ⊤ (@MeasurableSingletonClass.mk _ ⊤ fun _ ↦ trivial)
    ⊤ (@MeasurableSingletonClass.mk _ ⊤ fun _ ↦ trivial)
    (empiricalJointProb R bp) (empiricalLeftProb R bp) (empiricalRightProb R bp)
    (empiricalJointProb_nonneg R bp) (empiricalLeftProb_eq_sum R bp)
    (empiricalRightProb_eq_sum R bp) (sum_empiricalLeftProb hne bp)

end MutualInformation

end Papers.arxiv_2406_14058
