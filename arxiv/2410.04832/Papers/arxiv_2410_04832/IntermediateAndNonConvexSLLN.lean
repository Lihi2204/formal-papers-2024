module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Strong Law of
   Large Numbers for Random Sets in Banach spaces", arXiv:2410.04832,
   https://arxiv.org/abs/2410.04832v1, DOI: https://doi.org/10.1007/s13398-025-01776-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04832.FiniteDimSLLN
public import Papers.arxiv_2410_04832.ReducedFormSLLN
import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Finite-Dimensional-Expectation, Intermediate, and Non-Convex SLLN Forms and Open Problems

This module formalizes Sections 6 and 7 (`\label{form2}` and `\label{questions}`) of V. Kadets and
O. Zavarzina, *"Strong Law of Large Numbers for Random Sets in Banach spaces"*, `arXiv:2410.04832v1`
(`arXiv:2410.04832`):

1. **Section 6**: The full form of the random-set SLLN in a $B$-convex Banach
   space when all expectations $E(\Psi_n)$ lie in a common finite-dimensional subspace $Y \subset
   X$, together with the intermediate form of the SLLN for random sets whose common expectation $U$
   has finite-dimensional linear span.
2. **Section 7**: The full form of the SLLN for non-convex uniformly bounded
   multifunctions via Artstein–Kadets convexification, together with the five open problems posed by
   Kadets and Zavarzina, structural implications among them, and concrete intended-domain
   non-vacuity witnesses in $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_subset_finiteDimensional`,
  `tendsto_hausdorffDist_mean_of_isBConvex_of_subset_finiteDimensional` (in
  `Papers.arxiv_2410_04832`): full form of the SLLN for random sets in a $B$-convex Banach space
  whose expectations lie in a common finite-dimensional subspace.
- `tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_const_finiteDimensional`,
  `tendsto_hausdorffDist_mean_of_isBConvex_of_const_finiteDimensional` (in
  `Papers.arxiv_2410_04832`): intermediate form of the SLLN for random sets with common
  expectation having finite-dimensional linear span.
- `Papers.arxiv_2410_04832.closedConvexHull`,
  `Papers.arxiv_2410_04832.tendsto_hausdorffDist_mean_of_nonconvex_of_ae_normSet_le`,
  `Papers.arxiv_2410_04832.tendsto_hausdorffDist_mean_of_nonconvex`: full form of the SLLN for
  uniformly bounded non-convex multifunctions whose convexifications are independent random sets
  with expectations in a common finite-dimensional subspace.
- `Papers.arxiv_2410_04832.Problem1`, `Papers.arxiv_2410_04832.Problem2`,
  `Papers.arxiv_2410_04832.Problem3`, `Papers.arxiv_2410_04832.Problem4`,
  `Papers.arxiv_2410_04832.Problem5`: the five open questions from Section 7, plus structural
  relations `problem3_implies_problem4` and `isBConvex_of_enjoysSetIntermediateSLLN`.
- `Papers.arxiv_2410_04832.exists_nonconvex_indep_randomSet_slln_lp_two`: concrete
  intended-domain non-vacuity witness in infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

- `main.tex` (`\label{form2}`, `main.tex:502-556`):
  - `\label{thm-SLLN-form1-fdexp}` (`main.tex:511-549`):
    `tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_subset_finiteDimensional`,
    `tendsto_hausdorffDist_mean_of_isBConvex_of_subset_finiteDimensional`.
  - `\label{thm-SLLN-form2}` (`main.tex:551-556`):
    `tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_const_finiteDimensional`,
    `tendsto_hausdorffDist_mean_of_isBConvex_of_const_finiteDimensional`.
- `main.tex` (`\label{questions}`, `main.tex:565-609`):
  - `\label{thm-SLLN-form1-nonc}` (`main.tex:569-574`): `closedConvexHull`,
    `tendsto_hausdorffDist_mean_of_nonconvex_of_ae_normSet_le`,
    `tendsto_hausdorffDist_mean_of_nonconvex`.
  - `main.tex:580-582`: `Problem1`.
  - `main.tex:584-586`: `Problem2`.
  - `\label{prob 3}` (`main.tex:588-593`): `Problem3`, `problem3_implies_problem4`,
    `isBConvex_of_enjoysSetIntermediateSLLN`.
  - `\label{prob 4}` (`main.tex:597-599`): `Problem4`.
  - `\label{prob 5}` (`main.tex:602-609`): `Problem5`.

## Formalization Notes

None. Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_04832

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise
local notation "NormedSpace.IsBConvex" => PaperLib.Infratype.IsBConvex ℝ

/-! ### 1. Full Form with Finite-Dimensional Expectations and Intermediate Form -/

section FiniteDimExpectations

private lemma map_eq_zero_of_subset_ker {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (U : ClosedBoundedConvex X)
    (hU : ∀ x ∈ U, T x = 0) : U.map T = 0 := by
  refine ClosedBoundedConvex.ext ?_
  rw [ClosedBoundedConvex.coe_map, ClosedBoundedConvex.coe_zero]
  have himg : T '' (U : Set X) = {(0 : Y)} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hU x hx
    · rintro rfl
      obtain ⟨x₀, hx₀⟩ := U.nonempty
      exact ⟨x₀, hx₀, hU x₀ hx₀⟩
  rw [himg, isClosed_singleton.closure_eq]
  rfl

private lemma map_eq_self_of_subset_fix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) (U : ClosedBoundedConvex X) (hU : ∀ x ∈ U, T x = x) : U.map T = U := by
  refine ClosedBoundedConvex.ext ?_
  rw [ClosedBoundedConvex.coe_map]
  have himg : T '' (U : Set X) = (U : Set X) := by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [hU y hy]
    · intro hx
      exact ⟨x, hx, hU x hx⟩
  rw [himg, U.isClosed.closure_eq]

private lemma map_finset_sum_avg {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (n : ℕ)
    (A : ℕ → ClosedBoundedConvex X) :
    ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, A i).map T =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (A i).map T := by
  rw [ClosedBoundedConvex.map_smul]
  congr 1
  induction Finset.range n using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, ClosedBoundedConvex.map_add, ih]

private lemma normSet_map_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (A : ClosedBoundedConvex X) :
    ClosedBoundedConvex.normSet (A.map T : Set Y) ≤
      ‖T‖ * ClosedBoundedConvex.normSet (A : Set X) := by
  rw [← dist_zero_right_eq_normSet, ← dist_zero_right_eq_normSet, ← ClosedBoundedConvex.map_zero T]
  exact ClosedBoundedConvex.dist_map_le T A 0

private lemma dist_add_right_eq_normSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : ClosedBoundedConvex X) :
    dist (A + B) A = ClosedBoundedConvex.normSet (B : Set X) := by
  rw [← dist_radstromEmb, radstromEmb_add, dist_eq_norm, add_sub_cancel_left, norm_radstromEmb]

private lemma map_proj_add_eq_self_of_map_eq_singleton {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (P Q : X →L[ℝ] X) (hPQ : ∀ x, P x + Q x = x) (A : ClosedBoundedConvex X)
    {v : X} (hv : A.map Q = ClosedBoundedConvex.singleton v) :
    A.map P = A + ClosedBoundedConvex.singleton (-v) ∧ A.map P + A.map Q = A := by
  have hQ_apply : ∀ x ∈ A, Q x = v := fun x hx ↦ by
    have hmem : Q x ∈ (A.map Q : Set X) := by
      rw [ClosedBoundedConvex.coe_map]
      exact subset_closure ⟨x, hx, rfl⟩
    rw [hv, ClosedBoundedConvex.coe_singleton, Set.mem_singleton_iff] at hmem
    exact hmem
  have hmapP : A.map P = A + ClosedBoundedConvex.singleton (-v) := by
    refine ClosedBoundedConvex.ext ?_
    rw [ClosedBoundedConvex.coe_map, add_comm A, ClosedBoundedConvex.coe_singleton_add]
    have himg : P '' (A : Set X) = (Homeomorph.addLeft (-v)) '' (A : Set X) := by
      ext y
      simp only [Set.mem_image, Homeomorph.coe_addLeft]
      refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩
      · refine ⟨x, hx, ?_⟩
        have hPx : P x = x - Q x := eq_sub_of_add_eq (hPQ x)
        rw [hPx, hQ_apply x hx, sub_eq_add_neg, add_comm]
      · refine ⟨x, hx, ?_⟩
        have hPx : P x = x - Q x := eq_sub_of_add_eq (hPQ x)
        rw [hPx, hQ_apply x hx, sub_eq_add_neg, add_comm]
    rw [himg, ((Homeomorph.addLeft (-v)).isClosed_image.mpr A.isClosed).closure_eq]
    simp only [Homeomorph.coe_addLeft]
  refine ⟨hmapP, ?_⟩
  rw [hmapP, hv, add_assoc, ClosedBoundedConvex.singleton_add_singleton, neg_add_cancel,
    ClosedBoundedConvex.singleton_zero, add_zero]

/-- **Full form of the SLLN with expectations in a finite-dimensional subspace**
(`HasBochnerIntegral` form): if $X$ is a $B$-convex Banach space
and $(\Psi_n)$ is a uniformly bounded independent sequence of random sets whose expectations
$E(\Psi_n) = U_n$ all lie in a common finite-dimensional subspace $Y \subseteq X$, then
$\rho_H\left(\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega), \frac{1}{n}\sum_{i=1}^n U_i\right) \to 0$
almost surely. -/
theorem tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_subset_finiteDimensional
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hB : NormedSpace.IsBConvex X)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Submodule ℝ X} [FiniteDimensional ℝ Y]
    {Ψ : ℕ → Ω → ClosedBoundedConvex X} {U : ℕ → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    (hU : ∀ n, HasBochnerIntegral (Ψ n) (U n) μ)
    (hU_sub : ∀ n, (U n : Set X) ⊆ Y)
    {M : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i)) atTop (𝓝 0) := by
  obtain ⟨P₀, hP₀_id, _⟩ := Y.exists_projection_norm_le_finrank
  let P : X →L[ℝ] X := Y.subtypeL.comp P₀
  let Q : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - P
  have hPQ : ∀ x, P x + Q x = x := fun x ↦ by
    change P x + (x - P x) = x
    exact add_sub_cancel _ _
  have hP_id : ∀ y ∈ Y, P y = y := fun y hy ↦ by
    change Y.subtypeL (P₀ y) = y
    rw [hP₀_id ⟨y, hy⟩]
    rfl
  have hQ_zero : ∀ y ∈ Y, Q y = 0 := fun y hy ↦ by
    change y - P y = 0
    rw [hP_id y hy, sub_self]
  let Φ : ℕ → Ω → ClosedBoundedConvex X := fun n ω ↦ (Ψ n ω).map Q
  have hind_Φ : IndepRandomSets Φ μ := hind.map Q
  have hmeas_Φ : ∀ n, IsRandomSet (Φ n) := fun n ↦ (hmeas n).map Q
  have hU_Φ : ∀ n, HasBochnerIntegral (Φ n) 0 μ := fun n ↦ by
    have h0 : (U n).map Q = 0 :=
      map_eq_zero_of_subset_ker Q (U n) fun x hx ↦ hQ_zero x (hU_sub n hx)
    exact h0 ▸ (hU n).map Q
  have hint_Φ : ∀ n, IsBochnerIntegrable (Φ n) μ := fun n ↦
    isBochnerIntegrable_iff.mpr ⟨0, hU_Φ n⟩
  have hmean_Φ : ∀ n, bochnerIntegral (Φ n) μ = 0 := fun n ↦ (hU_Φ n).bochnerIntegral_eq
  have hbdd_Φ : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Φ n ω : Set X) ≤ ‖Q‖ * max M 0 := by
    intro n
    filter_upwards [hbdd n] with ω hω
    exact (normSet_map_le Q (Ψ n ω)).trans
      (mul_le_mul_of_nonneg_left (hω.trans (le_max_left M 0)) (norm_nonneg Q))
  have hae_Φ_slln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ClosedBoundedConvex.normSet
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ i ω : ClosedBoundedConvex X) : Set X))
      atTop (𝓝 0) := by
    have hs := enjoysSetReducedSLLN_of_isBConvex hB
    rw [enjoysSetReducedSLLN_def] at hs
    exact hs Ω μ Φ (‖Q‖ * max M 0) hind_Φ hmeas_Φ hint_Φ hmean_Φ hbdd_Φ
  have hae_Φ_sing : ∀ᵐ ω ∂μ, ∀ i, ∃ v : X, Φ i ω = ClosedBoundedConvex.singleton v :=
    ae_all_iff.mpr fun i ↦ ae_exists_eq_singleton_of_hasBochnerIntegral_zero (hU_Φ i)
  let ΛY : ℕ → Ω → ClosedBoundedConvex Y := fun n ω ↦ (Ψ n ω).map P₀
  have hind_ΛY : IndepRandomSets ΛY μ := hind.map P₀
  have hmeas_ΛY : ∀ n, IsRandomSet (ΛY n) := fun n ↦ (hmeas n).map P₀
  have hU_ΛY : ∀ n, HasBochnerIntegral (ΛY n) ((U n).map P₀) μ := fun n ↦ (hU n).map P₀
  have hbdd_ΛY : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (ΛY n ω : Set Y) ≤ ‖P₀‖ * max M 0 := by
    intro n
    filter_upwards [hbdd n] with ω hω
    exact (normSet_map_le P₀ (Ψ n ω)).trans
      (mul_le_mul_of_nonneg_left (hω.trans (le_max_left M 0)) (norm_nonneg P₀))
  have hae_ΛY_slln : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ΛY i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (U i).map P₀)) atTop (𝓝 0) :=
    tendsto_hausdorffDist_mean_of_finiteDimensional_of_hasBochnerIntegral
      hind_ΛY hmeas_ΛY hU_ΛY hbdd_ΛY
  filter_upwards [hae_Φ_slln, hae_Φ_sing, hae_ΛY_slln] with ω hω_Φ hω_sing hω_ΛY
  have hdecomp : ∀ i, (Ψ i ω).map P + Φ i ω = Ψ i ω := fun i ↦
    let ⟨_, hv⟩ := hω_sing i
    (map_proj_add_eq_self_of_map_eq_singleton P Q hPQ (Ψ i ω) hv).2
  have hterm1 : ∀ n : ℕ,
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Ψ i ω).map P) =
      ClosedBoundedConvex.normSet
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ i ω : ClosedBoundedConvex X) : Set X) := by
    intro n
    have hsum : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω =
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Ψ i ω).map P +
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ i ω := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (hdecomp i).symm
    rw [hsum, dist_add_right_eq_normSet]
  have hterm2 : ∀ n : ℕ,
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Ψ i ω).map P)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i) ≤
      ‖Y.subtypeL‖ *
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ΛY i ω)
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (U i).map P₀) := by
    intro n
    have hL : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Ψ i ω).map P =
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ΛY i ω).map Y.subtypeL := by
      rw [map_finset_sum_avg]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (ClosedBoundedConvex.map_comp Y.subtypeL P₀ (Ψ i ω)).symm
    have hR : (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i =
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (U i).map P₀).map Y.subtypeL := by
      rw [map_finset_sum_avg]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ClosedBoundedConvex.map_comp]
      exact (map_eq_self_of_subset_fix P (U i) fun x hx ↦ hP_id x (hU_sub i hx)).symm
    rw [hL, hR]
    exact ClosedBoundedConvex.dist_map_le Y.subtypeL _ _
  have hbound : ∀ n : ℕ,
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, U i) ≤
      ClosedBoundedConvex.normSet
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ i ω : ClosedBoundedConvex X) : Set X) +
      ‖Y.subtypeL‖ *
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ΛY i ω)
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (U i).map P₀) := fun n ↦
    (dist_triangle _ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (Ψ i ω).map P) _).trans
      (add_le_add (le_of_eq (hterm1 n)) (hterm2 n))
  have hsum_tend : Tendsto (fun n : ℕ ↦
      ClosedBoundedConvex.normSet
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Φ i ω : ClosedBoundedConvex X) : Set X) +
      ‖Y.subtypeL‖ *
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ΛY i ω)
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (U i).map P₀)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hω_Φ.add (tendsto_const_nhds.mul hω_ΛY)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ dist_nonneg) hbound

/-- **Full form of the SLLN with expectations in a finite-dimensional subspace**
(`bochnerIntegral` form). -/
theorem tendsto_hausdorffDist_mean_of_isBConvex_of_subset_finiteDimensional
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hB : NormedSpace.IsBConvex X)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Submodule ℝ X} [FiniteDimensional ℝ Y]
    {Ψ : ℕ → Ω → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    (hint : ∀ n, IsBochnerIntegrable (Ψ n) μ)
    (hU_sub : ∀ n, (bochnerIntegral (Ψ n) μ : Set X) ⊆ Y)
    {M : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) μ)) atTop (𝓝 0) :=
  tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_subset_finiteDimensional hB
    hind hmeas (fun n ↦ (hint n).hasBochnerIntegral) hU_sub hbdd

/-- **Intermediate form of the SLLN for random sets with common expectation spanning a
finite-dimensional subspace** (`HasBochnerIntegral` form). -/
theorem tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_const_finiteDimensional
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hB : NormedSpace.IsBConvex X)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ClosedBoundedConvex X} (hU_fd : FiniteDimensional ℝ (Submodule.span ℝ (U : Set X)))
    {Ψ : ℕ → Ω → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    (hU : ∀ n, HasBochnerIntegral (Ψ n) U μ)
    {M : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) U) atTop (𝓝 0) := by
  have hae :=
    tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_subset_finiteDimensional
      (Y := Submodule.span ℝ (U : Set X)) hB hind hmeas hU
      (fun _ ↦ Submodule.subset_span) hbdd
  filter_upwards [hae] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [ClosedBoundedConvex.nsmul_div_card_eq_self hn]

/-- **Intermediate form of the SLLN for random sets with common expectation spanning a
finite-dimensional subspace** (`bochnerIntegral` form). -/
theorem tendsto_hausdorffDist_mean_of_isBConvex_of_const_finiteDimensional
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hB : NormedSpace.IsBConvex X)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ClosedBoundedConvex X} (hU_fd : FiniteDimensional ℝ (Submodule.span ℝ (U : Set X)))
    {Ψ : ℕ → Ω → ClosedBoundedConvex X}
    (hind : IndepRandomSets Ψ μ) (hmeas : ∀ n, IsRandomSet (Ψ n))
    (hint : ∀ n, IsBochnerIntegrable (Ψ n) μ)
    (hmean : ∀ n, bochnerIntegral (Ψ n) μ = U)
    {M : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) U) atTop (𝓝 0) :=
  tendsto_hausdorffDist_mean_of_isBConvex_of_hasBochnerIntegral_of_const_finiteDimensional hB hU_fd
    hind hmeas (fun n ↦ hmean n ▸ (hint n).hasBochnerIntegral) hbdd

end FiniteDimExpectations

/-! ### 2. Non-Convex Full Form of the SLLN via Convexification -/

section NonConvexSLLN

/-- Closed convex hull $\overline{\mathrm{conv}}(s) \in BC(X)$ of a bounded nonempty subset
$s \subseteq X$. -/
noncomputable def closedConvexHull {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Set X) (hs_bdd : Bornology.IsBounded s) (hs_ne : s.Nonempty) : ClosedBoundedConvex X :=
  ClosedBoundedConvex.ofBoundedConvex (convexHull ℝ s) (convex_convexHull ℝ s)
    (isBounded_convexHull.mpr hs_bdd) hs_ne.convexHull

/-- Definitional unfolding of `closedConvexHull`. -/
theorem closedConvexHull_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Set X) (hs_bdd : Bornology.IsBounded s) (hs_ne : s.Nonempty) :
    closedConvexHull s hs_bdd hs_ne =
      ClosedBoundedConvex.ofBoundedConvex (convexHull ℝ s) (convex_convexHull ℝ s)
        (isBounded_convexHull.mpr hs_bdd) hs_ne.convexHull := by rfl

/-- Underlying set of `closedConvexHull s ...` is `closure (convexHull ℝ s)`. -/
@[simp]
theorem coe_closedConvexHull {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Set X) (hs_bdd : Bornology.IsBounded s) (hs_ne : s.Nonempty) :
    (closedConvexHull s hs_bdd hs_ne : Set X) = closure (convexHull ℝ s) := by
  rw [closedConvexHull_def, ClosedBoundedConvex.coe_ofBoundedConvex]

private lemma coe_finset_sum_ofBoundedConvex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} (s : Finset ι) (f : ι → Set X) (hf_conv : ∀ i, Convex ℝ (f i))
    (hf_bdd : ∀ i, Bornology.IsBounded (f i)) (hf_ne : ∀ i, (f i).Nonempty) :
    ((∑ i ∈ s, ClosedBoundedConvex.ofBoundedConvex (f i) (hf_conv i) (hf_bdd i) (hf_ne i) :
        ClosedBoundedConvex X) : Set X) = closure (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ClosedBoundedConvex.coe_zero]
    change (0 : Set X) = closure (0 : Set X)
    exact (isClosed_singleton (x := (0 : X))).closure_eq.symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ClosedBoundedConvex.coe_add, ih,
      ClosedBoundedConvex.coe_ofBoundedConvex]
    have hcl1 : closure (closure (f a) + closure (∑ i ∈ s, f i)) =
        closure (f a + closure (∑ i ∈ s, f i)) := by
      have hsub1 : f a + closure (∑ i ∈ s, f i) ⊆ closure (f a) + closure (∑ i ∈ s, f i) :=
        add_subset_add subset_closure Subset.rfl
      refine subset_antisymm ?_ (closure_mono hsub1)
      refine closure_minimal ?_ isClosed_closure
      calc closure (f a) + closure (∑ i ∈ s, f i)
          = (fun p : X × X ↦ p.1 + p.2) '' (closure (f a) ×ˢ closure (∑ i ∈ s, f i)) := by
            rw [← add_image_prod]
        _ = (fun p : X × X ↦ p.1 + p.2) '' closure (f a ×ˢ ∑ i ∈ s, f i) := by
            rw [closure_prod_eq]
        _ ⊆ closure ((fun p : X × X ↦ p.1 + p.2) '' (f a ×ˢ ∑ i ∈ s, f i)) :=
            image_closure_subset_closure_image continuous_add
        _ = closure (f a + ∑ i ∈ s, f i) := by rw [add_image_prod]
        _ ⊆ closure (f a + closure (∑ i ∈ s, f i)) :=
            closure_mono (add_subset_add Subset.rfl subset_closure)
    have hcl2 : closure (f a + closure (∑ i ∈ s, f i)) = closure (f a + ∑ i ∈ s, f i) := by
      rw [add_comm (f a) (closure _), add_comm (f a) (∑ i ∈ s, f i)]
      have hsub1 : (∑ i ∈ s, f i) + f a ⊆ closure (∑ i ∈ s, f i) + f a :=
        add_subset_add subset_closure Subset.rfl
      refine subset_antisymm ?_ (closure_mono hsub1)
      refine closure_minimal ?_ isClosed_closure
      calc closure (∑ i ∈ s, f i) + f a
          ⊆ closure (∑ i ∈ s, f i) + closure (f a) := add_subset_add Subset.rfl subset_closure
        _ = (fun p : X × X ↦ p.1 + p.2) '' (closure (∑ i ∈ s, f i) ×ˢ closure (f a)) := by
            rw [← add_image_prod]
        _ = (fun p : X × X ↦ p.1 + p.2) '' closure ((∑ i ∈ s, f i) ×ˢ f a) := by
            rw [closure_prod_eq]
        _ ⊆ closure ((fun p : X × X ↦ p.1 + p.2) '' ((∑ i ∈ s, f i) ×ˢ f a)) :=
            image_closure_subset_closure_image continuous_add
        _ = closure ((∑ i ∈ s, f i) + f a) := by rw [add_image_prod]
    exact hcl1.trans hcl2

private lemma isBounded_finset_sum {X ι : Type*} [SeminormedAddCommGroup X] (s : Finset ι)
    (f : ι → Set X) (hf : ∀ i ∈ s, Bornology.IsBounded (f i)) :
    Bornology.IsBounded (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change Bornology.IsBounded ({0} : Set X)
    exact Bornology.isBounded_singleton
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBounded_add_sets (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma nonempty_finset_sum {X ι : Type*} [AddCommMonoid X] (s : Finset ι)
    (f : ι → Set X) (hf : ∀ i ∈ s, (f i).Nonempty) :
    (∑ i ∈ s, f i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Set.Nonempty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coe_avg_closedConvexHull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (hn : n ≠ 0) (f : ℕ → Set X) (hf_bdd : ∀ i, Bornology.IsBounded (f i))
    (hf_ne : ∀ i, (f i).Nonempty) :
    (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, closedConvexHull (f i) (hf_bdd i) (hf_ne i) :
        ClosedBoundedConvex X) : Set X) =
      closure ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, convexHull ℝ (f i)) := by
  simp_rw [closedConvexHull_def]
  rw [ClosedBoundedConvex.coe_smul,
    coe_finset_sum_ofBoundedConvex (Finset.range n) (fun i ↦ convexHull ℝ (f i))
      (fun i ↦ convex_convexHull ℝ (f i)) (fun i ↦ isBounded_convexHull.mpr (hf_bdd i))
      (fun i ↦ (hf_ne i).convexHull)]
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  have himg : ∀ t : Set X,
      (Homeomorph.smulOfNeZero (n : ℝ)⁻¹ hn_ne) '' t = (n : ℝ)⁻¹ • t := fun t ↦ by
    ext x
    simp [Set.mem_smul_set]
  rw [← himg, ← himg]
  exact (Homeomorph.smulOfNeZero (n : ℝ)⁻¹ hn_ne).image_closure
    (∑ i ∈ Finset.range n, convexHull ℝ (f i))

/-- **Full form of the SLLN for non-convex multifunctions** (`a.e.` norm-bound form): if $X$ is a
$B$-convex Banach space and $\Psi_n : \Omega \to 2^X \setminus \{\emptyset\}$ are bounded
multifunctions with uniformly a.e.-bounded norm sets such that $\mathrm{conv}(\Psi_n)$ form an
independent sequence of Bochner-integrable random sets whose expectations lie in a common
finite-dimensional subspace $Y \subseteq X$, then
$\rho_H\left(\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega), \frac{1}{n}\sum_{i=1}^n
E(\mathrm{conv}(\Psi_i))\right) \to 0$ almost surely. -/
theorem tendsto_hausdorffDist_mean_of_nonconvex_of_ae_normSet_le
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hB : NormedSpace.IsBConvex X)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Submodule ℝ X} [FiniteDimensional ℝ Y]
    {Ψ : ℕ → Ω → Set X}
    (h_ne : ∀ n ω, (Ψ n ω).Nonempty)
    (h_bdd_set : ∀ n ω, Bornology.IsBounded (Ψ n ω))
    (hind : IndepRandomSets (fun n ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)) μ)
    (hmeas : ∀ n, IsRandomSet (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)))
    (hint : ∀ n, IsBochnerIntegrable
      (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)) μ)
    (hU_sub : ∀ n, (bochnerIntegral
      (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)) μ : Set X) ⊆ Y)
    {M : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψ n ω) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          bochnerIntegral (fun ω' ↦ closedConvexHull (Ψ i ω') (h_bdd_set i ω') (h_ne i ω')) μ :
          ClosedBoundedConvex X) : Set X))
      atTop (𝓝 0) := by
  let Ψc : ℕ → Ω → ClosedBoundedConvex X :=
    fun n ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)
  have hbdd_c : ∀ n, ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (Ψc n ω : Set X) ≤ max M 0 := by
    intro n
    filter_upwards [hbdd n] with ω hω
    rw [coe_closedConvexHull, ClosedBoundedConvex.normSet_closure
      (h_ne n ω).convexHull (isBounded_convexHull.mpr (h_bdd_set n ω)),
      ClosedBoundedConvex.normSet_le_iff
        (h_ne n ω).convexHull (isBounded_convexHull.mpr (h_bdd_set n ω))]
    intro x hx
    have hmem : x ∈ Metric.closedBall (0 : X) (max M 0) :=
      convexHull_min (fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (ClosedBoundedConvex.norm_le_normSet (h_bdd_set n ω) hy).trans
          (hω.trans (le_max_left M 0))) (convex_closedBall (0 : X) (max M 0)) hx
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hae_conv_slln :=
    tendsto_hausdorffDist_mean_of_isBConvex_of_subset_finiteDimensional hB hind hmeas hint hU_sub
      hbdd_c
  have hae_norm_all : ∀ᵐ ω ∂μ, ∀ n, ClosedBoundedConvex.normSet (Ψ n ω) ≤ M :=
    eventually_countable_forall.mpr hbdd
  obtain ⟨p, hp1, _, K, hK_nonneg, hconv_bound⟩ :=
    PaperLib.Infratype.exists_convexification_bound_of_isBConvex hB
  have hdecay : Tendsto (fun n : ℕ ↦ K * max M 0 * (n : ℝ) ^ (-(1 - 1 / p))) atTop (𝓝 0) := by
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    have h1 : 1 / p < 1 := (div_lt_one hp_pos).mpr hp1
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 1 / p)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hae_conv_slln, hae_norm_all] with ω hω_slln hω_norm
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      Metric.hausdorffDist
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψc i) μ :
          ClosedBoundedConvex X) : Set X) ≤
      K * max M 0 * (n : ℝ) ^ (-(1 - 1 / p)) +
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψc i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψc i) μ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    let S₁ : Set X := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω
    let S₂ : Set X := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, convexHull ℝ (Ψ i ω)
    let Uavg : ClosedBoundedConvex X :=
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψc i) μ
    have hS₁_ne : S₁.Nonempty :=
      (nonempty_finset_sum (Finset.range n) (fun i ↦ Ψ i ω) fun i _ ↦ h_ne i ω).smul_set
    have hS₂_ne : S₂.Nonempty :=
      (nonempty_finset_sum (Finset.range n) (fun i ↦ convexHull ℝ (Ψ i ω))
        fun i _ ↦ (h_ne i ω).convexHull).smul_set
    have hS₁_bdd : Bornology.IsBounded S₁ :=
      (isBounded_finset_sum (Finset.range n) (fun i ↦ Ψ i ω)
        fun i _ ↦ h_bdd_set i ω).smul₀ (n : ℝ)⁻¹
    have hS₂_bdd : Bornology.IsBounded S₂ :=
      (isBounded_finset_sum (Finset.range n) (fun i ↦ convexHull ℝ (Ψ i ω))
        fun i _ ↦ isBounded_convexHull.mpr (h_bdd_set i ω)).smul₀ (n : ℝ)⁻¹
    have htri : Metric.hausdorffDist S₁ (Uavg : Set X) ≤
        Metric.hausdorffDist S₁ S₂ + Metric.hausdorffDist S₂ (Uavg : Set X) :=
      Metric.hausdorffDist_triangle
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hS₁_ne hS₂_ne hS₁_bdd hS₂_bdd)
    have hterm1 : Metric.hausdorffDist S₁ S₂ ≤ K * max M 0 * (n : ℝ) ^ (-(1 - 1 / p)) := by
      let A : Fin n → Set X := fun i ↦ Ψ i.1 ω
      have hS₁_eq : S₁ = (n : ℝ)⁻¹ • ∑ i : Fin n, A i := by
        dsimp only [S₁, A]
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ Ψ i ω)]
      have hS₂_eq : S₂ = (n : ℝ)⁻¹ • ∑ i : Fin n, convexHull ℝ (A i) := by
        dsimp only [S₂, A]
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ convexHull ℝ (Ψ i ω))]
      rw [hS₁_eq, hS₂_eq]
      exact hconv_bound hn (le_max_right M 0) A (fun i ↦ h_ne i.1 ω) fun i x hx ↦
        (ClosedBoundedConvex.norm_le_normSet (h_bdd_set i.1 ω) hx).trans
          ((hω_norm i.1).trans (le_max_left M 0))
    have hterm2 : Metric.hausdorffDist S₂ (Uavg : Set X) =
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψc i ω) Uavg := by
      have hcl : (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψc i ω : ClosedBoundedConvex X) : Set X) =
          closure S₂ :=
        coe_avg_closedConvexHull n hn0 (fun i ↦ Ψ i ω) (fun i ↦ h_bdd_set i ω)
          (fun i ↦ h_ne i ω)
      rw [← ClosedBoundedConvex.hausdorffDist_coe, hcl,
        ← Metric.hausdorffDist_closure (s := S₂) (t := (Uavg : Set X)), Uavg.isClosed.closure_eq]
    exact htri.trans (add_le_add hterm1 (le_of_eq hterm2))
  have hsum_tend : Tendsto (fun n : ℕ ↦
      K * max M 0 * (n : ℝ) ^ (-(1 - 1 / p)) +
      dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψc i ω)
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψc i) μ)) atTop (𝓝 0) := by
    simpa only [add_zero] using hdecay.add hω_slln
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) hle_ev

/-- **Full form of the SLLN for non-convex multifunctions** (pointwise uniform ball bound form): if
$X$ is a $B$-convex Banach space and $\Psi_n : \Omega \to 2^X \setminus \{\emptyset\}$ satisfy
$\forall x \in \Psi_n(\omega), \|x\| \le M$ such that $\mathrm{conv}(\Psi_n)$ form an independent
sequence of Bochner-integrable random sets whose expectations lie in a common finite-dimensional
subspace $Y \subseteq X$, then $\rho_H\left(\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega),
\frac{1}{n}\sum_{i=1}^n E(\mathrm{conv}(\Psi_i))\right) \to 0$ almost surely. -/
theorem tendsto_hausdorffDist_mean_of_nonconvex
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hB : NormedSpace.IsBConvex X)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Submodule ℝ X} [FiniteDimensional ℝ Y]
    {Ψ : ℕ → Ω → Set X}
    (h_ne : ∀ n ω, (Ψ n ω).Nonempty)
    {M : ℝ} (hbdd : ∀ n ω, ∀ x ∈ Ψ n ω, ‖x‖ ≤ M)
    (h_bdd_set : ∀ n ω, Bornology.IsBounded (Ψ n ω) := fun n ω ↦
      (Metric.isBounded_closedBall (x := (0 : X)) (r := max M 0)).subset fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hbdd n ω x hx).trans (le_max_left M 0))
    (hind : IndepRandomSets (fun n ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)) μ)
    (hmeas : ∀ n, IsRandomSet (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)))
    (hint : ∀ n, IsBochnerIntegrable
      (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)) μ)
    (hU_sub : ∀ n, (bochnerIntegral
      (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd_set n ω) (h_ne n ω)) μ : Set X) ⊆ Y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
        (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          bochnerIntegral (fun ω' ↦ closedConvexHull (Ψ i ω') (h_bdd_set i ω') (h_ne i ω')) μ :
          ClosedBoundedConvex X) : Set X))
      atTop (𝓝 0) :=
  tendsto_hausdorffDist_mean_of_nonconvex_of_ae_normSet_le hB h_ne h_bdd_set hind hmeas hint hU_sub
    (M := max M 0) fun n ↦ Eventually.of_forall fun ω ↦
      (ClosedBoundedConvex.normSet_le_iff (h_ne n ω) (h_bdd_set n ω)).mpr fun x hx ↦
        (hbdd n ω x hx).trans (le_max_left M 0)

end NonConvexSLLN

/-! ### 3. Open Problems of Kadets and Zavarzina -/

section OpenProblems

universe w u

/-- **Open Problem 1** (`main.tex:580-582`): Does the full form of SLLN for random sets hold if
$X$ is a $B$-convex Banach space and all values $\Psi_n(\omega)$ lie in finite-dimensional
subspaces of the same finite dimension $d$? -/
def Problem1 : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    NormedSpace.IsBConvex X →
    ∀ (d : ℕ) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
      IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
      (∀ n ω, FiniteDimensional ℝ (Submodule.span ℝ (Ψ n ω : Set X)) ∧
        Module.finrank ℝ (Submodule.span ℝ (Ψ n ω : Set X)) = d) →
      (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0)

/-- Definitional unfolding of `Problem1`. -/
theorem problem1_def :
    Problem1.{w, u} =
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        NormedSpace.IsBConvex X →
        ∀ (d : ℕ) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
          IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
          (∀ n ω, FiniteDimensional ℝ (Submodule.span ℝ (Ψ n ω : Set X)) ∧
            Module.finrank ℝ (Submodule.span ℝ (Ψ n ω : Set X)) = d) →
          (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
            dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
              ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := by
  rfl

/-- **Open Problem 2** (`main.tex:584-586`): Does the full form of SLLN for random sets hold if
$X$ is a $B$-convex Banach space and all expectations $E(\Psi_n)$ span subspaces of the same finite
dimension $d$? -/
def Problem2 : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    NormedSpace.IsBConvex X →
    ∀ (d : ℕ) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
      IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
      (∀ n, FiniteDimensional ℝ (Submodule.span ℝ (bochnerIntegral (Ψ n) P : Set X)) ∧
        Module.finrank ℝ (Submodule.span ℝ (bochnerIntegral (Ψ n) P : Set X)) = d) →
      (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0)

/-- Definitional unfolding of `Problem2`. -/
theorem problem2_def :
    Problem2.{w, u} =
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        NormedSpace.IsBConvex X →
        ∀ (d : ℕ) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
          IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
          (∀ n, FiniteDimensional ℝ (Submodule.span ℝ (bochnerIntegral (Ψ n) P : Set X)) ∧
            Module.finrank ℝ (Submodule.span ℝ (bochnerIntegral (Ψ n) P : Set X)) = d) →
          (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
            dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
              ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψ i) P)) atTop (𝓝 0) := by
  rfl

/-- **Open Problem 3** (`\label{prob 3}`, `main.tex:588-593`): Does every $B$-convex Banach space
enjoy the intermediate form of SLLN for random sets without further restrictions on the common
expectation $U$? -/
def Problem3 : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    NormedSpace.IsBConvex X → EnjoysSetIntermediateSLLN.{w, u} X

/-- Definitional unfolding of `Problem3`. -/
theorem problem3_def :
    Problem3.{w, u} =
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        NormedSpace.IsBConvex X → EnjoysSetIntermediateSLLN.{w, u} X := by rfl

/-- **Open Problem 4** (`\label{prob 4}`, `main.tex:597-599`): Does the intermediate form of SLLN
for random sets hold in every $B$-convex Banach space when the common expectation $U$ is compact? -/
def Problem4 : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    NormedSpace.IsBConvex X →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : ClosedBoundedConvex X), IsCompact (U : Set X) →
      ∀ (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
        IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
        (∀ n, bochnerIntegral (Ψ n) P = U) →
        (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) U)
          atTop (𝓝 0)

/-- Definitional unfolding of `Problem4`. -/
theorem problem4_def :
    Problem4.{w, u} =
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        NormedSpace.IsBConvex X →
        ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (U : ClosedBoundedConvex X), IsCompact (U : Set X) →
          ∀ (Ψ : ℕ → Ω → ClosedBoundedConvex X) (M : ℝ),
            IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
            (∀ n, bochnerIntegral (Ψ n) P = U) →
            (∀ n, ∀ᵐ ω ∂P, ClosedBoundedConvex.normSet (Ψ n ω : Set X) ≤ M) →
            ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω) U)
              atTop (𝓝 0) := by rfl

/-- **Open Problem 5** (`\label{prob 5}`, `main.tex:602-609`): Perturbation stability of the reduced
form of SLLN: for every $B$-convex Banach space $X$ and $\varepsilon > 0$, does there exist
$\delta > 0$ such that unit-ball independent random sets with common expectation $U \subseteq
\delta B_X$ satisfy $\limsup_{n \to \infty} \|\frac{1}{n}\sum_{i=1}^n \Psi_i(\omega)\| \le
\varepsilon$ a.e.? -/
def Problem5 : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    NormedSpace.IsBConvex X →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (U : ClosedBoundedConvex X), (U : Set X) ⊆ Metric.closedBall 0 δ →
        ∀ (Ψ : ℕ → Ω → ClosedBoundedConvex X),
          IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) → (∀ n, IsBochnerIntegrable (Ψ n) P) →
          (∀ n ω, (Ψ n ω : Set X) ⊆ Metric.closedBall 0 1) →
          (∀ n, bochnerIntegral (Ψ n) P = U) →
          ∀ᵐ ω ∂P, Filter.limsup (fun n : ℕ ↦
            ClosedBoundedConvex.normSet
              (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω : ClosedBoundedConvex X) : Set X))
            atTop ≤ ε

/-- Definitional unfolding of `Problem5`. -/
theorem problem5_def :
    Problem5.{w, u} =
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        NormedSpace.IsBConvex X →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (U : ClosedBoundedConvex X), (U : Set X) ⊆ Metric.closedBall 0 δ →
            ∀ (Ψ : ℕ → Ω → ClosedBoundedConvex X),
              IndepRandomSets Ψ P → (∀ n, IsRandomSet (Ψ n)) →
              (∀ n, IsBochnerIntegrable (Ψ n) P) →
              (∀ n ω, (Ψ n ω : Set X) ⊆ Metric.closedBall 0 1) →
              (∀ n, bochnerIntegral (Ψ n) P = U) →
              ∀ᵐ ω ∂P, Filter.limsup (fun n : ℕ ↦
                ClosedBoundedConvex.normSet
                  (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω : ClosedBoundedConvex X) : Set X))
                atTop ≤ ε := by rfl

/-- `Problem3` implies `Problem4`. -/
theorem problem3_implies_problem4 : Problem3.{w, u} → Problem4.{w, u} := by
  intro h3 X _ _ _ hB Ω _ P _ U _ Ψ M hind hmeas hint hmean hbdd
  have hs := h3 X hB
  rw [enjoysSetIntermediateSLLN_def] at hs
  exact hs Ω P U Ψ M hind hmeas hint hmean hbdd

/-- Any Banach space enjoying the intermediate form of SLLN for random sets is $B$-convex. -/
theorem isBConvex_of_enjoysSetIntermediateSLLN {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (h : EnjoysSetIntermediateSLLN.{w, u} X) :
    NormedSpace.IsBConvex X :=
  isBConvex_of_enjoysSetReducedSLLN.{w, u} h.to_reduced

end OpenProblems

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness in `ℓ²(ℕ, ℝ)` -/

section LpTwoWitness

private noncomputable def witnessWeight (t : ℝ) : ℝ :=
  (max (-1 : ℝ) (min 1 t) + 1) / 2

private lemma measurable_witnessWeight : Measurable witnessWeight := by
  unfold witnessWeight
  fun_prop

private lemma witnessWeight_mem_Icc (t : ℝ) : 0 ≤ witnessWeight t ∧ witnessWeight t ≤ 1 := by
  have h1 : -1 ≤ max (-1 : ℝ) (min 1 t) := le_max_left _ _
  have h2 : max (-1 : ℝ) (min 1 t) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> simp only [witnessWeight] <;> linarith

private lemma integral_witnessWeight :
    ∫ t, witnessWeight t ∂TauCeti.Probability.rademacherMeasure = 1 / 2 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  simp [witnessWeight]

private lemma convexHull_smul_set {X : Type*} [AddCommMonoid X] [Module ℝ X] (c : ℝ) (s : Set X) :
    convexHull ℝ (c • s) = c • convexHull ℝ s := by
  have himg : ∀ t : Set X, (LinearMap.lsmul ℝ X c) '' t = c • t := fun t ↦ by
    ext x
    simp [Set.mem_smul_set]
  rw [← himg, ← himg, (LinearMap.lsmul ℝ X c).image_convexHull s]

/-- Concrete intended-domain non-vacuity witness in the infinite-dimensional $B$-convex Banach
space `lp (fun _ : ℕ ↦ ℝ) 2`: a uniformly bounded sequence of non-convex two-point random sets
whose convexifications are independent with distinct expectations lying in a $1$-dimensional
subspace $Y \subset \ell^2$, jointly satisfying all hypotheses and conclusions of both
`\label{thm-SLLN-form1-nonc}` and `\label{thm-SLLN-form1-fdexp}`. -/
theorem exists_nonconvex_indep_randomSet_slln_lp_two :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Submodule ℝ E) (_ : FiniteDimensional ℝ Y) (Ψ : ℕ → Ω → Set E)
      (h_ne : ∀ n ω, (Ψ n ω).Nonempty) (h_bdd : ∀ n ω, Bornology.IsBounded (Ψ n ω)),
      let Ψc : ℕ → Ω → ClosedBoundedConvex E :=
        fun n ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)
      NormedSpace.IsBConvex E ∧
      (∀ n ω, ∀ x ∈ Ψ n ω, ‖x‖ ≤ 1) ∧
      (∃ ω, ¬ Convex ℝ (Ψ 0 ω)) ∧
      IndepRandomSets Ψc P ∧ (∀ n, IsRandomSet (Ψc n)) ∧
      (∀ n, IsBochnerIntegrable (Ψc n) P) ∧
      (∀ n, (bochnerIntegral (Ψc n) P : Set E) ⊆ Y) ∧
      bochnerIntegral (Ψc 0) P ≠ bochnerIntegral (Ψc 1) P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        Metric.hausdorffDist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ψ i ω)
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bochnerIntegral (Ψc i) P :
            ClosedBoundedConvex E) : Set E)) atTop (𝓝 0)) := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : E := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num) 0 (1 : ℝ), norm_one]
  let Y : Submodule ℝ E := Submodule.span ℝ ({e₀} : Set E)
  have hY_fd : FiniteDimensional ℝ Y := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e₀)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let a : ℕ → ℝ := fun n ↦ if Even n then 1 / 2 else 1
  have ha_mem : ∀ n, 0 ≤ a n ∧ a n ≤ 1 := fun n ↦ by
    dsimp only [a]; split_ifs <;> norm_num
  let c : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ witnessWeight (ω n) * a n
  let Ψ : ℕ → (ℕ → ℝ) → Set E := fun n ω ↦ {0, c n ω • e₀}
  have h_ne : ∀ n ω, (Ψ n ω).Nonempty := fun n ω ↦ ⟨0, Set.mem_insert 0 _⟩
  have hc_mem : ∀ n ω, 0 ≤ c n ω ∧ c n ω ≤ 1 := fun n ω ↦ by
    have hw := witnessWeight_mem_Icc (ω n)
    have ha := ha_mem n
    exact ⟨mul_nonneg hw.1 ha.1,
      (mul_le_mul hw.2 ha.2 ha.1 zero_le_one).trans_eq (one_mul 1)⟩
  have h_norm_le : ∀ n ω, ∀ x ∈ Ψ n ω, ‖x‖ ≤ 1 := by
    rintro n ω x (rfl | hmem)
    · norm_num
    · rw [Set.mem_singleton_iff] at hmem
      rw [hmem, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (hc_mem n ω).1]
      exact (hc_mem n ω).2
  have h_bdd : ∀ n ω, Bornology.IsBounded (Ψ n ω) := fun n ω ↦
    (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h_norm_le n ω x hx
  let K₀_raw : Set E := convexHull ℝ ({0, e₀} : Set E)
  have hK₀_comp : IsCompact K₀_raw := (({0, e₀} : Set E).toFinite).isCompact_convexHull ℝ
  let K₀ : ClosedBoundedConvex E :=
    ClosedBoundedConvex.ofBoundedConvex K₀_raw (convex_convexHull ℝ _) hK₀_comp.isBounded
      (Set.insert_nonempty 0 _).convexHull
  have hK₀_coe : (K₀ : Set E) = K₀_raw := by
    rw [ClosedBoundedConvex.coe_ofBoundedConvex, hK₀_comp.isClosed.closure_eq]
  have hK₀_sub : (K₀ : Set E) ⊆ Y := by
    rw [hK₀_coe]
    refine convexHull_min ?_ Y.convex
    rintro x (rfl | hx)
    · exact Y.zero_mem
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact Submodule.subset_span (Set.mem_singleton e₀)
  have hΨc_eq : ∀ n ω, closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω) = c n ω • K₀ := by
    intro n ω
    refine ClosedBoundedConvex.ext ?_
    rw [coe_closedConvexHull, ClosedBoundedConvex.coe_smul, hK₀_coe]
    have hsmul_set : c n ω • ({0, e₀} : Set E) = Ψ n ω := by
      ext x
      simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, Ψ]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl (smul_zero _)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, smul_zero _⟩
        · exact ⟨e₀, Or.inr rfl, rfl⟩
    rw [← hsmul_set, convexHull_smul_set]
    exact (hK₀_comp.image (continuous_const_smul (c n ω))).isClosed.closure_eq
  have hc_meas : ∀ n, Measurable (c n) := fun n ↦
    (measurable_witnessWeight.comp (measurable_pi_apply n)).mul measurable_const
  have hc_ind : iIndepFun c P :=
    iIndepFun_infinitePi (X := fun n t ↦ witnessWeight t * a n)
      fun n ↦ measurable_witnessWeight.mul measurable_const
  have hind : IndepRandomSets (fun n ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) P := by
    have heq : (fun n ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) =
        fun n ω ↦ c n ω • K₀ := by
      funext n ω; exact hΨc_eq n ω
    rw [heq]
    exact IndepRandomSets.of_smul_const hc_ind (fun _ ↦ K₀)
  have hmeas : ∀ n, IsRandomSet (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) := by
    intro n
    have heq : (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) =
        fun ω ↦ c n ω • K₀ := funext (hΨc_eq n)
    rw [heq]
    exact IsRandomSet.smul_const (hc_meas n) K₀
  have hc_int : ∀ n, Integrable (c n) P := fun n ↦
    Integrable.of_mem_Icc 0 1 (hc_meas n).aemeasurable
      (Eventually.of_forall fun ω ↦ hc_mem n ω)
  have hc_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ c n ω := fun n ↦
    Eventually.of_forall fun ω ↦ (hc_mem n ω).1
  have hc_mean : ∀ n, ∫ ω, c n ω ∂P = (1 / 2) * a n := fun n ↦ by
    have heq_map : ∫ ω, witnessWeight (ω n) ∂P = 1 / 2 := by
      dsimp only [P]
      rw [← integral_map (measurable_pi_apply n).aemeasurable
        measurable_witnessWeight.aestronglyMeasurable,
        Measure.infinitePi_map_eval, integral_witnessWeight]
    calc ∫ ω, c n ω ∂P = (∫ ω, witnessWeight (ω n) ∂P) * a n := integral_mul_const _ _
      _ = (1 / 2) * a n := by rw [heq_map]
  have hint : ∀ n, IsBochnerIntegrable
      (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) P := fun n ↦ by
    have heq : (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) =
        fun ω ↦ c n ω • K₀ := funext (hΨc_eq n)
    rw [heq]
    exact isBochnerIntegrable_iff.mpr
      ⟨_, hasBochnerIntegral_smul_const_of_nonneg (hc_int n) (hc_nn n) K₀⟩
  have hE : ∀ n, bochnerIntegral (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) P =
      ((1 / 2) * a n) • K₀ := fun n ↦ by
    have heq : (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) =
        fun ω ↦ c n ω • K₀ := funext (hΨc_eq n)
    rw [heq, bochnerIntegral_smul_const_of_nonneg (hc_int n) (hc_nn n) K₀, hc_mean n]
  have hU_sub : ∀ n, (bochnerIntegral
      (fun ω ↦ closedConvexHull (Ψ n ω) (h_bdd n ω) (h_ne n ω)) P : Set E) ⊆ Y := fun n ↦ by
    rw [hE n, ClosedBoundedConvex.coe_smul]
    rintro _ ⟨x, hx, rfl⟩
    exact Y.smul_mem _ (hK₀_sub hx)
  have hne_exp : bochnerIntegral (fun ω ↦ closedConvexHull (Ψ 0 ω) (h_bdd 0 ω) (h_ne 0 ω)) P ≠
      bochnerIntegral (fun ω ↦ closedConvexHull (Ψ 1 ω) (h_bdd 1 ω) (h_ne 1 ω)) P := by
    rw [hE 0, hE 1]
    simp only [a, Nat.even_iff, Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero]
    intro heq
    have he₀_mem : e₀ ∈ (K₀ : Set E) := by
      rw [hK₀_coe]; exact subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 rfl)
    have hp_mem1 : ((1 / 2 * 1 : ℝ) • e₀) ∈
        (((1 / 2 * 1 : ℝ) • K₀ : ClosedBoundedConvex E) : Set E) := by
      rw [ClosedBoundedConvex.coe_smul]
      exact ⟨e₀, he₀_mem, rfl⟩
    have hp_mem0 : ((1 / 2 * 1 : ℝ) • e₀) ∈
        (((1 / 2 * (1 / 2) : ℝ) • K₀ : ClosedBoundedConvex E) : Set E) := heq ▸ hp_mem1
    rw [ClosedBoundedConvex.coe_smul, Set.mem_smul_set] at hp_mem0
    obtain ⟨y, hy, hy_eq⟩ := hp_mem0
    have hy_norm : ‖y‖ ≤ 1 := by
      rw [hK₀_coe] at hy
      have hK_ball : K₀_raw ⊆ Metric.closedBall (0 : E) 1 := by
        refine convexHull_min ?_ (convex_closedBall (0 : E) 1)
        rintro x (rfl | hx)
        · simp
        · rw [Set.mem_singleton_iff] at hx
          rw [hx, Metric.mem_closedBall, dist_zero_right, he₀_norm]
      simpa [Metric.mem_closedBall, dist_zero_right] using hK_ball hy
    have h1 : ‖((1 / 2 * 1 : ℝ) • e₀)‖ = 1 / 2 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num
    have h2 : ‖((1 / 2 * (1 / 2) : ℝ) • y)‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith
    rw [← hy_eq] at h1
    linarith
  have hnot_conv : ∃ ω, ¬ Convex ℝ (Ψ 0 ω) := by
    refine ⟨fun _ ↦ 1, fun hconv ↦ ?_⟩
    have h0 : (0 : E) ∈ Ψ 0 (fun _ ↦ 1) := Set.mem_insert 0 _
    have hc1 : c 0 (fun _ ↦ 1) = 1 / 2 := by
      simp [c, witnessWeight, a]
    have h1 : (1 / 2 : ℝ) • e₀ ∈ Ψ 0 (fun _ ↦ 1) := by
      rw [← hc1]
      exact Set.mem_insert_of_mem 0 rfl
    have hmid : (1 / 4 : ℝ) • e₀ ∈ Ψ 0 (fun _ ↦ 1) := by
      have hm := hconv h0 h1 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      have hm_eq : (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • e₀) = (1 / 4 : ℝ) • e₀ := by
        module
      rwa [hm_eq] at hm
    rcases Set.mem_insert_iff.mp hmid with h_eq0 | h_eq1
    · have hnorm := congrArg norm h_eq0
      rw [norm_smul, he₀_norm, mul_one, norm_zero, Real.norm_of_nonneg (by norm_num)] at hnorm
      norm_num at hnorm
    · rw [Set.mem_singleton_iff, hc1] at h_eq1
      have hsub : ((1 / 4 : ℝ) - 1 / 2) • e₀ = 0 := by
        rw [sub_smul, h_eq1, sub_self]
      have hnorm := congrArg norm hsub
      rw [norm_smul, he₀_norm, mul_one, norm_zero, Real.norm_eq_abs] at hnorm
      norm_num at hnorm
  have hslln := tendsto_hausdorffDist_mean_of_nonconvex PaperLib.Infratype.isBConvex_lp_two h_ne
    h_norm_le h_bdd hind hmeas hint hU_sub
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, Y, hY_fd, Ψ, h_ne, h_bdd,
    PaperLib.Infratype.isBConvex_lp_two, h_norm_le, hnot_conv, hind, hmeas, hint, hU_sub,
    hne_exp, hslln⟩

end LpTwoWitness

end Papers.arxiv_2410_04832
