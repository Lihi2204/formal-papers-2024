module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.Eigenfunctions
public import Papers.arxiv_2408_06492.FourierTransform
public import Papers.arxiv_2408_06492.HilbertOperators
public import Papers.arxiv_2408_06492.HilbertSpaces
public import Papers.arxiv_2408_06492.MomentsLimit
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.TriangularPoset
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unitary Fourier Transform, Spectral Equivalence, and Stationary Convergence

Construction of the unitary/isometric operator $\mathcal{U} : L^2(X_0, \mu_0)^* \to
L^2(X_0, \mu_0)^*$ (`fourierIsometry`, `fourierCLM`), the First Main Theorem
$\Delta_0 \mathcal{U}(f) = \mathcal{U}(|G|^{-1} f)$ (`thm:eqnfundamental`,
`thm:eqnfundamental:intro`), the Second Main Theorem $\mathrm{im}(\mathcal{U}) =
\ker(\Delta_0)^\perp$ (`lem:surjectivitydelta`, `lem:surjectivitydelta:intro`), the Main
Theorem (`Main Theorem`), classification of square-summable eigenfunctions
(`thm:eigenfunctions:intro`), Fourier leading-term asymptotics (`thm:leadingtermone`), spectral
equality $\sigma(\Delta_0) = \sigma(|G|^{-1})$, $L^1$ convergence $\Delta_0^N \nu \to \mu_0$, and
the `X0 p` unclosed-subspace counterexample (`lem:density`) from Sections 0, 3.1, 3.8, and 3.9 of
Nikita Lvov, *A Random Walk on the Category of Finite Abelian $p$-groups* (`arXiv:2408.06492v1`),
proved under standard Lean axioms.

## Main declarations

* **Co-moment measures and unitary transform $\mathcal{U}$**:
  `Papers.arxiv_2408_06492.coMomentFinsupp`,
  `Papers.arxiv_2408_06492.coMomentMeasureL2`,
  `Papers.arxiv_2408_06492.fourierIsometry`,
  `Papers.arxiv_2408_06492.fourierCLM`,
  `Papers.arxiv_2408_06492.fourierCLM_apply_coMomentMeasureL2`,
  `Papers.arxiv_2408_06492.eq_fourierCLM_of_apply`.
* **Diagonal operator and First Main Theorem**:
  `Papers.arxiv_2408_06492.invCardCLM`,
  `Papers.arxiv_2408_06492.lem_momentdelta`,
  `Papers.arxiv_2408_06492.exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure`,
  `Papers.arxiv_2408_06492.delta0CLM_comp_fourierCLM`,
  `Papers.arxiv_2408_06492.delta0CLM_fourierCLM_apply`.
* **Second Main Theorem, Main Theorem, spectrum, and convergence**:
  `Papers.arxiv_2408_06492.orthogonal_range_fourierCLM`,
  `Papers.arxiv_2408_06492.range_fourierCLM_eq_orthogonal_ker`,
  `Papers.arxiv_2408_06492.range_delta0CLM_le_range_fourierCLM`,
  `Papers.arxiv_2408_06492.main_theorem`,
  `Papers.arxiv_2408_06492.eigenfunction_delta0CLM_classification`,
  `Papers.arxiv_2408_06492.leading_term_pow_delta0CLM_fourier`,
  `Papers.arxiv_2408_06492.spectrum_delta0CLM_eq_spectrum_invCardCLM`,
  `Papers.arxiv_2408_06492.tendsto_pow_delta0L1_stationary`,
  `Papers.arxiv_2408_06492.counterexample_lem_density_X0`,
  `Papers.arxiv_2408_06492.nonvacuity_arxiv_2408_06492`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Introduction Main Theorem (L801–809), `\label{thm:eigenfunctions:intro}` (L1142),
  `\label{thm:eqnfundamental:intro}` (L1191), `\label{lem:surjectivitydelta:intro}` (L1206),
  and Corollary L1216.
* Section 3.1 (`\label{thm:eqnfundamental}`, Corollary L3450).
* Sections 3.8.2–3.8.4 (construction of $\mathcal{U}$ and proofs of the First and Second Main
  Theorems) and Section 3.9 (`\label{lem:density}` on `X0 p`).
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function MeasureTheory PaperLib Set
open scoped InnerProduct InnerProductSpace Topology

/-! ### 1. Co-Moment Measures and Unitary Fourier Operator $\mathcal{U}$ -/

section FourierTransformOperator

/-- Finitely supported co-moment measure $G \mapsto |\mathrm{Sur}(F, G)| / |\mathrm{Aut}(G)|$.
-/
noncomputable def coMomentFinsupp (p : ℕ) [Fact p.Prime] (F : X0 p) : X0 p →₀ ℝ :=
  Finsupp.onFinset (icFinsetX0 F)
    (fun G ↦ (surjCard p F G : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ))
    fun G hG ↦ by
      rw [mem_icFinsetX0]
      by_contra hnot
      exact hG (by rw [surjCard_eq_zero_of_not_le hnot, Nat.cast_zero, zero_div])

lemma coMomentFinsupp_def (p : ℕ) [Fact p.Prime] (F : X0 p) :
    coMomentFinsupp p F =
      Finsupp.onFinset (icFinsetX0 F)
        (fun G ↦ (surjCard p F G : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ))
        (fun G hG ↦ by
          rw [mem_icFinsetX0]
          by_contra hnot
          exact hG (by rw [surjCard_eq_zero_of_not_le hnot, Nat.cast_zero, zero_div])) := by rfl

@[simp, grind =]
lemma coMomentFinsupp_apply (p : ℕ) [Fact p.Prime] (F G : X0 p) :
    coMomentFinsupp p F G = (surjCard p F G : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ) :=
  Finsupp.onFinset_apply

lemma coMomentFinsupp_self (p : ℕ) [Fact p.Prime] (F : X0 p) :
    coMomentFinsupp p F F = 1 := by
  rw [coMomentFinsupp_apply, surjCard_self]
  exact div_self (Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos (Group0 F)).ne')

lemma coMomentFinsupp_eq_zero_of_not_le (p : ℕ) [Fact p.Prime] {F G : X0 p} (h : ¬ G ≤ F) :
    coMomentFinsupp p F G = 0 := by
  rw [coMomentFinsupp_apply, surjCard_eq_zero_of_not_le h, Nat.cast_zero, zero_div]

private lemma coMomentFinsupp_expansion (p : ℕ) [Fact p.Prime] (F : X0 p) :
    coMomentFinsupp p F =
      Finsupp.single F 1 +
        ∑ G ∈ (icFinsetX0 F).erase F, (coMomentFinsupp p F G) • Finsupp.single G 1 := by
  ext x
  rw [Finsupp.add_apply]
  have hsum : (∑ G ∈ (icFinsetX0 F).erase F,
      (coMomentFinsupp p F G • Finsupp.single G (1 : ℝ))) x =
      ∑ G ∈ (icFinsetX0 F).erase F, (coMomentFinsupp p F G • Finsupp.single G (1 : ℝ)) x :=
    map_sum (Finsupp.lapply (R := ℝ) x) _ _
  rw [hsum]
  by_cases hxF : x = F
  · subst hxF
    rw [coMomentFinsupp_self, Finsupp.single_eq_same,
      Finset.sum_eq_zero fun G hG ↦ by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hG).symm,
          smul_zero], add_zero]
  · rw [Finsupp.single_eq_of_ne hxF, zero_add]
    by_cases hx : x ∈ icFinsetX0 F
    · have hxe : x ∈ (icFinsetX0 F).erase F := Finset.mem_erase.mpr ⟨hxF, hx⟩
      rw [Finset.sum_eq_single x
        (fun G _ hGx ↦ by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hGx.symm, smul_zero])
        (fun hnot ↦ absurd hxe hnot)]
      simp
    · rw [mem_icFinsetX0] at hx
      rw [coMomentFinsupp_eq_zero_of_not_le p hx]
      exact (Finset.sum_eq_zero fun G hG ↦ by
        have hGx : x ≠ G := fun h ↦ hx (h ▸ mem_icFinsetX0.mp (Finset.mem_of_mem_erase hG))
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hGx, smul_zero]).symm

/-- Co-moment measure $\frac{\#\mathrm{Sur}(F, \cdot)}{\#\mathrm{Aut}(\cdot)}$ in
$L^2(X_0, \mu_0)^*$. -/
noncomputable def coMomentMeasureL2 (p : ℕ) [Fact p.Prime] (F : X0 p) : DualMeasureL2X0 p :=
  finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) (coMomentFinsupp p F)

lemma coMomentMeasureL2_def (p : ℕ) [Fact p.Prime] (F : X0 p) :
    coMomentMeasureL2 p F =
      finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) (coMomentFinsupp p F) := by rfl

@[simp, grind =]
lemma coMomentMeasureL2_apply (p : ℕ) [Fact p.Prime] (F G : X0 p) :
    coMomentMeasureL2 p F G =
      (surjCard p F G : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ) := by
  rw [coMomentMeasureL2_def, SimpleGraph.finsuppToWeightedL2_apply, coMomentFinsupp_apply]

/-- The co-moment measures form a basis of `X0 p →₀ ℝ`. -/
noncomputable def coMomentBasis (p : ℕ) [Fact p.Prime] :
    Module.Basis (X0 p) ℝ (X0 p →₀ ℝ) := by
  refine Module.Basis.mk
    (linearIndependent_finsupp_of_triangular
      (fun F G hne ↦ by by_contra hnot; exact hne (coMomentFinsupp_eq_zero_of_not_le p hnot))
      (fun F ↦ by rw [coMomentFinsupp_self]; exact one_ne_zero)) ?_
  intro ν _
  have hsingle : ∀ F : X0 p,
      Finsupp.single F (1 : ℝ) ∈ Submodule.span ℝ (Set.range (coMomentFinsupp p)) := fun F ↦ by
    refine (wellFounded_lt_of_icFinset (icFinsetX0 (p := p))
      (fun _ _ ↦ mem_icFinsetX0)).induction
      (C := fun F ↦ Finsupp.single F (1 : ℝ) ∈ Submodule.span ℝ (Set.range (coMomentFinsupp p)))
      F fun F ih ↦ ?_
    have hdiff : Finsupp.single F (1 : ℝ) =
        coMomentFinsupp p F -
          ∑ G ∈ (icFinsetX0 F).erase F, (coMomentFinsupp p F G) • Finsupp.single G 1 := by
      conv_rhs => lhs; rw [coMomentFinsupp_expansion p F]
      rw [add_sub_cancel_right]
    rw [hdiff]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨F, rfl⟩)
      (Submodule.sum_mem _ fun G hG ↦ Submodule.smul_mem _ _ (ih G ?_))
    rcases Finset.mem_erase.mp hG with ⟨hGF, hGic⟩
    exact lt_of_le_of_ne (mem_icFinsetX0.mp hGic) hGF
  have hν : ν = ∑ F ∈ ν.support, ν F • Finsupp.single F 1 := by
    simpa [Finsupp.sum] using (Finsupp.sum_single ν).symm
  rw [hν]
  exact Submodule.sum_mem _ fun F _ ↦ Submodule.smul_mem _ _ (hsingle F)

@[simp, grind =]
lemma coe_coMomentBasis (p : ℕ) [Fact p.Prime] :
    ⇑(coMomentBasis p) = coMomentFinsupp p :=
  Module.Basis.coe_mk _ _

private lemma inner_coMomentMeasureL2_eq_inner_scaled_moment (p : ℕ) [Fact p.Prime]
    (F₁ F₂ : X0 p) :
    ⟪coMomentMeasureL2 p F₁, coMomentMeasureL2 p F₂⟫_ℝ =
      ⟪(Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F₁,
        (Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F₂⟫_ℝ := by
  have hp : p.Prime := Fact.out
  have hc0_pos : 0 < c0 p := c0_pos hp
  have hc0_ne : c0 p ≠ 0 := hc0_pos.ne'
  have hlhs : ⟪coMomentMeasureL2 p F₁, coMomentMeasureL2 p F₂⟫_ℝ =
      (c0 p)⁻¹ * ∑' G : X0 p,
        (surjCard p F₁ G * surjCard p F₂ G : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ) := by
    rw [dualMeasureL2_inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun G ↦ ?_
    rw [coMomentMeasureL2_apply, coMomentMeasureL2_apply, mu0_apply]
    have haut : (Nat.card (Group0 G ≃+ Group0 G) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos (Group0 G)).ne'
    field_simp [hc0_ne, haut]
  have hrhs :
      ⟪(Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F₁,
        (Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F₂⟫_ℝ =
      ∑' G : X0 p,
        (surjCard p G F₁ * surjCard p G F₂ : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ) := by
    rw [real_inner_smul_left, real_inner_smul_right, dualMeasureL2_inner_eq_tsum]
    have hsq : (Real.sqrt (c0 p))⁻¹ * (Real.sqrt (c0 p))⁻¹ = (c0 p)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hc0_pos.le]
    rw [← mul_assoc, hsq, ← tsum_mul_left]
    refine tsum_congr fun G ↦ ?_
    rw [momentMeasureL2_apply, momentMeasureL2_apply, momentMeasure_apply, momentMeasure_apply,
      mu0_apply]
    have haut : (Nat.card (Group0 G ≃+ Group0 G) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos (Group0 G)).ne'
    field_simp [hc0_ne, haut]
  rw [hlhs, hrhs, ← curiousFormula_X0_tsum_eq p F₁ F₂, inv_mul_cancel_left₀ hc0_ne]

private noncomputable def fourierFinsupp (p : ℕ) [Fact p.Prime] :
    (X0 p →₀ ℝ) →ₗ[ℝ] DualMeasureL2X0 p :=
  (coMomentBasis p).constr ℝ fun F ↦ (Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F

private lemma fourierFinsupp_coMomentFinsupp (p : ℕ) [Fact p.Prime] (F : X0 p) :
    fourierFinsupp p (coMomentFinsupp p F) = (Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F := by
  rw [fourierFinsupp, ← coe_coMomentBasis p, Module.Basis.constr_basis]

private lemma inner_fourierFinsupp_eq (p : ℕ) [Fact p.Prime] (u v : X0 p →₀ ℝ) :
    ⟪fourierFinsupp p u, fourierFinsupp p v⟫_ℝ =
      ⟪finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) u,
        finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) v⟫_ℝ := by
  let b := coMomentBasis p
  have hu : u = ∑ F ∈ (b.repr u).support, (b.repr u F) • coMomentFinsupp p F := by
    have hlc := b.linearCombination_repr u
    rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_coMomentBasis] at hlc
    exact hlc.symm
  have hv : v = ∑ G ∈ (b.repr v).support, (b.repr v G) • coMomentFinsupp p G := by
    have hlc := b.linearCombination_repr v
    rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_coMomentBasis] at hlc
    exact hlc.symm
  rw [hu, hv, map_sum, map_sum, map_sum, map_sum]
  simp_rw [map_smul, fourierFinsupp_coMomentFinsupp, ← coMomentMeasureL2_def,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun F _ ↦ Finset.sum_congr rfl fun G _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    ← inner_coMomentMeasureL2_eq_inner_scaled_moment,
    real_inner_smul_left, real_inner_smul_right]

private lemma norm_fourierFinsupp_eq (p : ℕ) [Fact p.Prime] (u : X0 p →₀ ℝ) :
    ‖fourierFinsupp p u‖ = ‖finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_fourierFinsupp_eq]

/-- Unitary (linear isometric) Fourier operator $\mathcal{U} : L^2(X_0, \mu_0)^* \to
L^2(X_0, \mu_0)^*$ (`\label{lem:surjectivitydelta}`, Lemma L1157, Lemma L3361, Lemma L5059). -/
noncomputable def fourierIsometry (p : ℕ) [Fact p.Prime] :
    DualMeasureL2X0 p →ₗᵢ[ℝ] DualMeasureL2X0 p :=
  (fourierFinsupp p).extendOfIsometry
    (SimpleGraph.dense_finsuppToWeightedL2_range (fun G ↦ (Real.sqrt (mu0 p G))⁻¹)
      (fun G ↦ inv_pos.mpr (Real.sqrt_pos.mpr (mu0_pos G))))
    (norm_fourierFinsupp_eq p)

/-- Continuous linear map underlying `fourierIsometry p` (`\mathcal{U}`). -/
noncomputable def fourierCLM (p : ℕ) [Fact p.Prime] :
    DualMeasureL2X0 p →L[ℝ] DualMeasureL2X0 p :=
  (fourierIsometry p).toContinuousLinearMap

lemma fourierCLM_def (p : ℕ) [Fact p.Prime] :
    fourierCLM p = (fourierIsometry p).toContinuousLinearMap := by rfl

/-- Action of $\mathcal{U}$ on co-moment measures:
$\mathcal{U}\!\left(\frac{\#\mathrm{Sur}(F, \cdot)}{\#\mathrm{Aut}(\cdot)}\right) =
\frac{1}{\sqrt{c_0}} \mathbf{Moment}(F) = \sqrt{c_0}\frac{\#\mathrm{Sur}(\cdot,
F)}{\#\mathrm{Aut}(\cdot)}$
(Lemma L1157, Lemma L3361, L5043). -/
@[simp, grind =]
theorem fourierCLM_apply_coMomentMeasureL2 (p : ℕ) [Fact p.Prime] (F : X0 p) :
    fourierCLM p (coMomentMeasureL2 p F) = (Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F := by
  rw [fourierCLM_def, LinearIsometry.coe_toContinuousLinearMap, coMomentMeasureL2_def]
  exact ((fourierFinsupp p).extendOfIsometry_eq
    (SimpleGraph.dense_finsuppToWeightedL2_range (fun G ↦ (Real.sqrt (mu0 p G))⁻¹)
      (fun G ↦ inv_pos.mpr (Real.sqrt_pos.mpr (mu0_pos G))))
    (norm_fourierFinsupp_eq p) (coMomentFinsupp p F)).trans
    (fourierFinsupp_coMomentFinsupp p F)

/-- Pointwise evaluation of `fourierCLM p (coMomentMeasureL2 p F)` at $G \in X_0$. -/
theorem fourierCLM_apply_coMomentMeasureL2_apply (p : ℕ) [Fact p.Prime] (F G : X0 p) :
    fourierCLM p (coMomentMeasureL2 p F) G =
      Real.sqrt (c0 p) * ((surjCard p G F : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hc0_pos : 0 < c0 p := c0_pos hp
  rw [fourierCLM_apply_coMomentMeasureL2, SimpleGraph.weightedL2_apply_smul,
    momentMeasureL2_apply, momentMeasure_apply, mu0_apply]
  have hsq : (Real.sqrt (c0 p))⁻¹ * c0 p = Real.sqrt (c0 p) := by
    conv_lhs => rhs; rw [← Real.mul_self_sqrt hc0_pos.le]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc0_pos).ne', one_mul]
  calc
    (Real.sqrt (c0 p))⁻¹ * ((surjCard p G F : ℝ) * (c0 p * (Nat.card (Group0 G ≃+ Group0 G) : ℝ)⁻¹))
      = ((Real.sqrt (c0 p))⁻¹ * c0 p) *
          ((surjCard p G F : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ)) := by ring
    _ = Real.sqrt (c0 p) * ((surjCard p G F : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ)) := by
      rw [hsq]

/-- Norm preservation (isometry / unitarity) of `fourierCLM p`. -/
@[simp, grind =]
theorem norm_fourierCLM_apply (p : ℕ) [Fact p.Prime] (ν : DualMeasureL2X0 p) :
    ‖fourierCLM p ν‖ = ‖ν‖ :=
  (fourierIsometry p).norm_map ν

/-- Inner-product preservation of `fourierCLM p`. -/
@[simp, grind =]
theorem inner_fourierCLM_apply (p : ℕ) [Fact p.Prime] (ν₁ ν₂ : DualMeasureL2X0 p) :
    ⟪fourierCLM p ν₁, fourierCLM p ν₂⟫_ℝ = ⟪ν₁, ν₂⟫_ℝ :=
  (fourierIsometry p).inner_map_map ν₁ ν₂

/-- Left-inverse identity $\mathcal{U}^* \mathcal{U} = \mathrm{id}$ on $L^2(X_0, \mu_0)^*$. -/
@[simp, grind =]
theorem adjoint_fourierCLM_comp_fourierCLM (p : ℕ) [Fact p.Prime] :
    (ContinuousLinearMap.adjoint (fourierCLM p)).comp (fourierCLM p) =
      ContinuousLinearMap.id ℝ (DualMeasureL2X0 p) := by
  refine ContinuousLinearMap.ext fun ν ↦ ?_
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_fourierCLM_apply]

/-- Uniqueness of the continuous linear operator `fourierCLM p` determined by its values on
`coMomentMeasureL2 p` (Lemma L1157, Lemma L3361). -/
theorem eq_fourierCLM_of_apply (p : ℕ) [Fact p.Prime]
    (T : DualMeasureL2X0 p →L[ℝ] DualMeasureL2X0 p)
    (hT : ∀ F : X0 p, T (coMomentMeasureL2 p F) = (Real.sqrt (c0 p))⁻¹ • momentMeasureL2 p F) :
    T = fourierCLM p := by
  have hcomp : T.toLinearMap.comp (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _)) =
      fourierFinsupp p := by
    let b := coMomentBasis p
    refine b.ext fun F ↦ ?_
    rw [coe_coMomentBasis, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ← coMomentMeasureL2_def, hT F, fourierFinsupp_coMomentFinsupp]
  have hext := LinearMap.extendOfNorm_unique
    (SimpleGraph.dense_finsuppToWeightedL2_range (fun G ↦ (Real.sqrt (mu0 p G))⁻¹)
      (fun G ↦ inv_pos.mpr (Real.sqrt_pos.mpr (mu0_pos G))))
    1 (fun x ↦ by simp [norm_fourierFinsupp_eq p x]) T hcomp
  exact hext.symm

end FourierTransformOperator

/-! ### 2. Diagonal Operator $|G|^{-1}$ and the First Main Theorem -/

section FirstMainTheorem

lemma summable_invCard_sq_div (p : ℕ) [Fact p.Prime] (ν : DualMeasureL2X0 p) :
    Summable fun G : X0 p ↦ ((Nat.card (Group0 G) : ℝ)⁻¹ * ν G) ^ 2 / mu0 p G := by
  have hp : p.Prime := Fact.out
  refine (dualMeasureL2_summable_sq_div ν).of_nonneg_of_le
    (fun G ↦ div_nonneg (sq_nonneg _) (mu0_pos G).le) fun G ↦ ?_
  have hcard1 : (1 : ℝ) ≤ (Nat.card (Group0 G) : ℝ) := by
    rw [natCard_group0 hp G, Nat.cast_pow]
    exact one_le_pow₀ (Nat.one_le_cast.mpr hp.pos)
  have hinv_le : ((Nat.card (Group0 G) : ℝ)⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hcard1)
  have heq : ((Nat.card (Group0 G) : ℝ)⁻¹ * ν G) ^ 2 / mu0 p G =
      ((Nat.card (Group0 G) : ℝ)⁻¹) ^ 2 * ((ν G) ^ 2 / mu0 p G) := by ring
  rw [heq]
  exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (mu0_pos G).le) hinv_le

/-- Bounded diagonal operator $\nu \mapsto (G \mapsto |G|^{-1} \nu(G))$ on
$L^2(X_0, \mu_0)^*$. -/
noncomputable def invCardCLM (p : ℕ) [Fact p.Prime] :
    DualMeasureL2X0 p →L[ℝ] DualMeasureL2X0 p :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦ dualMeasureL2OfFun (mu0 p) (fun _ ↦ mu0_pos _)
        (fun G ↦ (Nat.card (Group0 G) : ℝ)⁻¹ * ν G) (summable_invCard_sq_div p ν)
      map_add' := fun ν₁ ν₂ ↦ by ext G; simp [mul_add]
      map_smul' := fun c ν ↦ by ext G; simp [mul_left_comm] }
    1 fun ν ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), dualMeasureL2_norm_sq_eq_tsum,
        dualMeasureL2_norm_sq_eq_tsum]
      simp_rw [dualMeasureL2OfFun_apply]
      refine (summable_invCard_sq_div p ν).tsum_le_tsum (fun G ↦ ?_)
        (dualMeasureL2_summable_sq_div ν)
      have hp : p.Prime := Fact.out
      have hcard1 : (1 : ℝ) ≤ (Nat.card (Group0 G) : ℝ) := by
        rw [natCard_group0 hp G, Nat.cast_pow]
        exact one_le_pow₀ (Nat.one_le_cast.mpr hp.pos)
      have hinv_le : ((Nat.card (Group0 G) : ℝ)⁻¹) ^ 2 ≤ 1 := by
        rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hcard1)
      have heq : ((Nat.card (Group0 G) : ℝ)⁻¹ * ν G) ^ 2 / mu0 p G =
          ((Nat.card (Group0 G) : ℝ)⁻¹) ^ 2 * ((ν G) ^ 2 / mu0 p G) := by ring
      rw [heq]
      exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (mu0_pos G).le) hinv_le

lemma invCardCLM_def (p : ℕ) [Fact p.Prime] (ν : DualMeasureL2X0 p) :
    invCardCLM p ν = dualMeasureL2OfFun (mu0 p) (fun _ ↦ mu0_pos _)
      (fun G ↦ (Nat.card (Group0 G) : ℝ)⁻¹ * ν G) (summable_invCard_sq_div p ν) := by rfl

@[simp, grind =]
lemma invCardCLM_apply (p : ℕ) [Fact p.Prime] (ν : DualMeasureL2X0 p) (G : X0 p) :
    invCardCLM p ν G = (Nat.card (Group0 G) : ℝ)⁻¹ * ν G :=
  dualMeasureL2OfFun_apply _ _ _ _ G

theorem isSelfAdjoint_invCardCLM (p : ℕ) [Fact p.Prime] : IsSelfAdjoint (invCardCLM p) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ν₁ ν₂
  simp only [ContinuousLinearMap.coe_coe, dualMeasureL2_inner_eq_tsum, invCardCLM_apply]
  exact tsum_congr fun G ↦ by ring

theorem opNorm_invCardCLM_le_one (p : ℕ) [Fact p.Prime] : ‖invCardCLM p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp, grind =]
theorem invCardCLM_unitPointMeasure (p : ℕ) [Fact p.Prime] (G : X0 p) :
    invCardCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G) =
      (Nat.card (Group0 G) : ℝ)⁻¹ • unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G := by
  ext G'
  rw [invCardCLM_apply, SimpleGraph.weightedL2_apply_smul]
  by_cases hGG' : G' = G
  · subst hGG'; simp
  · rw [unitPointMeasure_apply_of_ne (mu0 p) (fun _ ↦ mu0_pos _) hGG', mul_zero, mul_zero]

theorem opNorm_invCardCLM_eq_one (p : ℕ) [Fact p.Prime] : ‖invCardCLM p‖ = 1 := by
  refine le_antisymm (opNorm_invCardCLM_le_one p) ?_
  let u := unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) (trivialX0 p)
  have hu_norm : ‖u‖ = 1 := norm_unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) (trivialX0 p)
  have hcard : Nat.card (Group0 (trivialX0 p)) = 1 := by
    have hpart : (trivialX0 p).part.1 = 0 := by rw [trivialX0_def]; rfl
    rw [natCard_group0 Fact.out, hpart, pow_zero]
  have hfix : invCardCLM p u = u := by
    rw [invCardCLM_unitPointMeasure, hcard, Nat.cast_one, inv_one, one_smul]
  have hle := (invCardCLM p).le_opNorm u
  rwa [hfix, hu_norm, mul_one] at hle

/-- **Lemma (`\label{lem:momentdelta}`, L3505–3513)**:
$\Delta_0 \frac{\#\mathrm{Sur}(\cdot, G)}{\#\mathrm{Aut}(\cdot)} =
\frac{1}{|G|} \frac{\#\mathrm{Sur}(\cdot, G)}{\#\mathrm{Aut}(\cdot)} +
\sum_{F < G} b_F \frac{\#\mathrm{Sur}(\cdot, F)}{\#\mathrm{Aut}(\cdot)}$. -/
theorem lem_momentdelta (p : ℕ) [Fact p.Prime] (G : X0 p) :
    delta0CLM p ((c0 p)⁻¹ • momentMeasureL2 p G) =
      (Nat.card (Group0 G) : ℝ)⁻¹ • ((c0 p)⁻¹ • momentMeasureL2 p G) +
        ∑ F ∈ (icFinsetX0 G).erase G,
          probSmallDelta0 p G F • ((c0 p)⁻¹ • momentMeasureL2 p F) := by
  have h1 : delta0CLM p (momentMeasureL2 p G) = momentOpL2 p (smallDelta0Finsupp p G) := by
    simpa only [momentOpL2_single, one_smul, smallDelta0Linear_single] using
      delta0CLM_momentOpL2 p (Finsupp.single G 1)
  have hexp : smallDelta0Finsupp p G =
      probSmallDelta0 p G G • Finsupp.single G 1 +
        ∑ F ∈ (icFinsetX0 G).erase G, probSmallDelta0 p G F • Finsupp.single F 1 := by
    ext x
    rw [smallDelta0Finsupp_apply, Finsupp.add_apply]
    have hsum : (∑ F ∈ (icFinsetX0 G).erase G,
        (probSmallDelta0 p G F • Finsupp.single F (1 : ℝ))) x =
        ∑ F ∈ (icFinsetX0 G).erase G, (probSmallDelta0 p G F • Finsupp.single F (1 : ℝ)) x :=
      map_sum (Finsupp.lapply (R := ℝ) x) _ _
    rw [hsum]
    by_cases hxG : x = G
    · subst hxG
      rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        Finset.sum_eq_zero fun F hF ↦ by
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hF).symm,
            smul_zero], add_zero]
    · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hxG, smul_zero, zero_add]
      by_cases hx : x ∈ icFinsetX0 G
      · have hxe : x ∈ (icFinsetX0 G).erase G := Finset.mem_erase.mpr ⟨hxG, hx⟩
        rw [Finset.sum_eq_single x
          (fun F _ hFx ↦ by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hFx.symm, smul_zero])
          (fun hnot ↦ absurd hxe hnot)]
        simp
      · rw [mem_icFinsetX0] at hx
        rw [probSmallDelta0_eq_zero_of_not_le hx]
        exact (Finset.sum_eq_zero fun F hF ↦ by
          have hFx : x ≠ F := fun h ↦ hx (h ▸ mem_icFinsetX0.mp (Finset.mem_of_mem_erase hF))
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hFx, smul_zero]).symm
  rw [map_smul, h1, hexp, map_add, map_sum, map_smul, momentOpL2_single, one_smul,
    probSmallDelta0_self, smul_add, Finset.smul_sum]
  simp_rw [map_smul, momentOpL2_single, one_smul, smul_smul, mul_comm (c0 p)⁻¹]

private lemma span_coMomentMeasureL2_ic_eq (p : ℕ) [Fact p.Prime] (G : X0 p) :
    Submodule.span ℝ (coMomentMeasureL2 p '' {F | F ≤ G}) =
      Submodule.span ℝ (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) '' {F | F ≤ G}) :=
  span_dualMeasureL2_ic_eq_unitPointMeasure (icFinsetX0 (p := p)) (fun _ _ ↦ mem_icFinsetX0)
    (fun F B hne ↦ by
      rw [coMomentMeasureL2_apply] at hne
      by_contra hnot
      exact hne (by rw [surjCard_eq_zero_of_not_le hnot, Nat.cast_zero, zero_div]))
    (fun F ↦ by rw [coMomentMeasureL2_apply, ← coMomentFinsupp_apply,
      coMomentFinsupp_self]; exact one_ne_zero) G

private lemma span_coMomentMeasureL2_io_eq (p : ℕ) [Fact p.Prime] (G : X0 p) :
    Submodule.span ℝ (coMomentMeasureL2 p '' {F | F < G}) =
      Submodule.span ℝ (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) '' {F | F < G}) :=
  span_dualMeasureL2_io_eq_unitPointMeasure (icFinsetX0 (p := p)) (fun _ _ ↦ mem_icFinsetX0)
    (fun F B hne ↦ by
      rw [coMomentMeasureL2_apply] at hne
      by_contra hnot
      exact hne (by rw [surjCard_eq_zero_of_not_le hnot, Nat.cast_zero, zero_div]))
    (fun F ↦ by rw [coMomentMeasureL2_apply, ← coMomentFinsupp_apply,
      coMomentFinsupp_self]; exact one_ne_zero) G

/-- **Lemma (L5199–5207)**: $\mathcal{U}(1_G) \in V^{\le G}$ for every $G \in X_0$. -/
theorem fourierCLM_unitPointMeasure_mem_momentSpanLe (p : ℕ) [Fact p.Prime] (G : X0 p) :
    fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G) ∈ momentSpanLe p G := by
  have hu : unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G ∈
      Submodule.span ℝ (coMomentMeasureL2 p '' {F | F ≤ G}) := by
    rw [span_coMomentMeasureL2_ic_eq]
    exact Submodule.subset_span ⟨G, (le_rfl : G ≤ G), rfl⟩
  have him : fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G) ∈
      Submodule.map (fourierCLM p).toLinearMap
        (Submodule.span ℝ (coMomentMeasureL2 p '' {F | F ≤ G})) :=
    Submodule.mem_map_of_mem hu
  rw [Submodule.map_span] at him
  refine Submodule.span_le.mpr ?_ him
  rintro _ ⟨_, ⟨F, hFG, rfl⟩, rfl⟩
  change fourierCLM p (coMomentMeasureL2 p F) ∈ momentSpanLe p G
  rw [fourierCLM_apply_coMomentMeasureL2, momentSpanLe_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hFG, rfl⟩)

/-- **Lemma (L5237–5244)**: $\mathrm{span}\{\mathcal{U}(1_F) \mid F < G\} = V^{< G}$. -/
theorem span_fourierCLM_unitPointMeasure_io_eq (p : ℕ) [Fact p.Prime] (G : X0 p) :
    Submodule.span ℝ
        ((fun F ↦ fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F)) '' {F | F < G}) =
      momentSpanLt p G := by
  have h1 :
      Submodule.span ℝ
        ((fun F ↦ fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F)) '' {F | F < G}) =
      Submodule.map (fourierCLM p).toLinearMap
        (Submodule.span ℝ (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) '' {F | F < G})) := by
    rw [Submodule.map_span, ← Set.image_comp]; rfl
  rw [h1, ← span_coMomentMeasureL2_io_eq, Submodule.map_span, ← Set.image_comp, momentSpanLt_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨F, hFG, rfl⟩
    change fourierCLM p (coMomentMeasureL2 p F) ∈ _
    rw [fourierCLM_apply_coMomentMeasureL2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hFG, rfl⟩)
  · rintro _ ⟨F, hFG, rfl⟩
    have hc0_pos : 0 < c0 p := c0_pos Fact.out
    have hsmul : Real.sqrt (c0 p) • fourierCLM p (coMomentMeasureL2 p F) = momentMeasureL2 p F := by
      rw [fourierCLM_apply_coMomentMeasureL2, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hc0_pos).ne', one_smul]
    rw [← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hFG, rfl⟩)

/-- **Theorem (L5297–5299)**: For every $G \in X_0$, $\mathcal{U}(1_G)$ is a nonzero scalar
multiple of the eigenfunction $E_G$. -/
theorem exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure (p : ℕ) [Fact p.Prime]
    (G : X0 p) :
    ∃ c : ℝ, c ≠ 0 ∧
      fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G) = c • eigenMeasureL2 p G := by
  have hmem := (mem_momentSpanLe_ortho_momentSpanLt_iff p G
    (fourierCLM_unitPointMeasure_mem_momentSpanLe p G)).mp fun w hw ↦ by
    rw [← span_fourierCLM_unitPointMeasure_io_eq] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨F, hFG, rfl⟩
    rw [inner_fourierCLM_apply,
      (orthonormal_unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _)).2 hFG.ne']
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  rw [zero_smul] at hc
  have hnorm := congrArg norm hc
  rw [norm_fourierCLM_apply, norm_unitPointMeasure, norm_zero] at hnorm
  exact one_ne_zero hnorm.symm

/-- Global orthogonality of the eigenfunctions $E_F$: for all $F \neq G$ in `X0 p`,
$\langle E_F, E_G \rangle = 0$ (even when $F$ and $G$ are incomparable in the quotient order). -/
theorem inner_eigenMeasureL2_eq_zero_of_ne (p : ℕ) [Fact p.Prime] {F G : X0 p} (hFG : F ≠ G) :
    ⟪eigenMeasureL2 p F, eigenMeasureL2 p G⟫_ℝ = 0 := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p F
  obtain ⟨c₂, hc₂, h2⟩ := exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p G
  have heq : eigenMeasureL2 p F =
      c₁⁻¹ • fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F) := by
    rw [h1, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
  have heq2 : eigenMeasureL2 p G =
      c₂⁻¹ • fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G) := by
    rw [h2, smul_smul, inv_mul_cancel₀ hc₂, one_smul]
  rw [heq, heq2, real_inner_smul_left, real_inner_smul_right, inner_fourierCLM_apply,
    (orthonormal_unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _)).2 hFG, mul_zero, mul_zero]

/-- **First Main Theorem (`\label{thm:eqnfundamental}`,
L1191–1198, L3395–3402, L5180–5184)**:
$\Delta_0 \circ \mathcal{U} = \mathcal{U} \circ |G|^{-1}$ as bounded operators on
$L^2(X_0, \mu_0)^*$. -/
theorem delta0CLM_comp_fourierCLM (p : ℕ) [Fact p.Prime] :
    (delta0CLM p).comp (fourierCLM p) = (fourierCLM p).comp (invCardCLM p) := by
  have hdense : Dense
      (Submodule.span ℝ (Set.range (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _))) :
        Set (DualMeasureL2X0 p)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← coe_unitPointMeasureBasis]
    exact (unitPointMeasureBasis (mu0 p) (fun _ ↦ mu0_pos _)).dense_span
  refine ContinuousLinearMap.ext_on hdense fun x hx ↦ ?_
  rcases hx with ⟨G, rfl⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    invCardCLM_unitPointMeasure, map_smul]
  obtain ⟨c, _, hc⟩ := exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p G
  rw [hc, map_smul, delta0CLM_eigenMeasureL2, smul_comm]

/-- Pointwise application form of the First Main Theorem:
$\Delta_0(\mathcal{U}(\nu)) = \mathcal{U}(|G|^{-1} \nu)$ for every $\nu \in L^2(X_0, \mu_0)^*$.
-/
theorem delta0CLM_fourierCLM_apply (p : ℕ) [Fact p.Prime] (ν : DualMeasureL2X0 p) :
    delta0CLM p (fourierCLM p ν) = fourierCLM p (invCardCLM p ν) :=
  DFunLike.congr_fun (delta0CLM_comp_fourierCLM p) ν

end FirstMainTheorem

/-! ### 3. Second Main Theorem, Main Theorem, Spectrum, and Stationary Limit -/

section SecondMainTheoremAndSpectrum

private lemma finset_sum_finsupp_single_apply (p : ℕ)
    (S : Finset (X0 p)) (f : X0 p → ℝ) (x : X0 p) :
    (∑ G ∈ S, Finsupp.single G (f G)) x = if x ∈ S then f x else 0 := by
  have hsum : (∑ G ∈ S, Finsupp.single G (f G)) x = ∑ G ∈ S, (Finsupp.single G (f G)) x :=
    map_sum (Finsupp.lapply (R := ℝ) x) _ _
  rw [hsum]
  split_ifs with hx
  · rw [Finset.sum_eq_single x
      (fun G _ hGx ↦ Finsupp.single_eq_of_ne hGx.symm)
      (fun hnot ↦ absurd hx hnot), Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun G hG ↦
      Finsupp.single_eq_of_ne (fun h ↦ hx (h ▸ hG))

private lemma eq_trivialX0_of_part_fst_eq_zero {p : ℕ} {F : X0 p} (hF0 : F.part.1 = 0) :
    F = trivialX0 p := by
  have h0 : (trivialX0 p).part.1 = 0 := by rw [trivialX0_def]; rfl
  have hsigma : ∀ (a b : Σ n : ℕ, n.Partition), a.1 = 0 → b.1 = 0 → a = b := by
    rintro ⟨n, pa⟩ ⟨m, pb⟩ rfl rfl
    congr 1
    exact Subsingleton.elim (α := (0 : ℕ).Partition) pa pb
  ext1
  exact hsigma F.part (trivialX0 p).part hF0 h0

/-- The range of $\mathcal{U}$ coincides with the topological closure of
$\mathrm{span}\{E_F \mid F \in X_0\}$. -/
theorem range_fourierCLM_eq_topologicalClosure_span_eigen (p : ℕ) [Fact p.Prime] :
    LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) =
      (Submodule.span ℝ (Set.range (eigenMeasureL2 p))).topologicalClosure := by
  have hclosed : IsClosed
      (LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) :
        Set (DualMeasureL2X0 p)) := by
    change IsClosed (Set.range (fourierIsometry p))
    exact (fourierIsometry p).isometry.isClosedEmbedding.isClosed_range
  let S : Submodule ℝ (DualMeasureL2X0 p) := Submodule.span ℝ
    (Set.range fun F : X0 p ↦ fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F))
  have hspan_eq : Submodule.span ℝ (Set.range (eigenMeasureL2 p)) = S := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨F, rfl⟩
      obtain ⟨c, hc, hEq⟩ := exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p F
      have h1 : eigenMeasureL2 p F =
          c⁻¹ • fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F) := by
        rw [hEq, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)
    · rintro _ ⟨F, rfl⟩
      dsimp only
      obtain ⟨c, _, hEq⟩ := exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p F
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)
  have hdense_im :
      S.topologicalClosure =
        LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) := by
    refine le_antisymm ?_ ?_
    · rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
      refine closure_minimal (Submodule.span_le.mpr ?_) hclosed
      rintro _ ⟨F, rfl⟩
      exact ⟨unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F, rfl⟩
    · rintro _ ⟨ν, rfl⟩
      let T : Submodule ℝ (DualMeasureL2X0 p) :=
        Submodule.span ℝ (Set.range (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _)))
      have hT_closure : closure (T : Set (DualMeasureL2X0 p)) = Set.univ := by
        dsimp only [T]
        rw [← Submodule.topologicalClosure_coe, ← coe_unitPointMeasureBasis,
          (unitPointMeasureBasis (mu0 p) (fun _ ↦ mu0_pos _)).dense_span]
        rfl
      have him_sub :
          fourierCLM p '' (T : Set (DualMeasureL2X0 p)) ⊆ (S : Set (DualMeasureL2X0 p)) := by
        rintro _ ⟨x, hx, rfl⟩
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
          (fun r a _ ha ↦ by rw [map_smul]; exact S.smul_mem r ha) hx
        rintro _ ⟨F, rfl⟩
        exact Submodule.subset_span ⟨F, rfl⟩
      have hmem : fourierCLM p ν ∈ closure (S : Set (DualMeasureL2X0 p)) :=
        closure_mono him_sub (image_closure_subset_closure_image (fourierCLM p).continuous
          ⟨ν, hT_closure ▸ Set.mem_univ ν, rfl⟩)
      change fourierCLM p ν ∈ (S.topologicalClosure : Set (DualMeasureL2X0 p))
      rw [Submodule.topologicalClosure_coe]
      exact hmem
  rw [hspan_eq, hdense_im]

/-- **Lemma (L5340–5357)**: $\mathrm{im}(\mathcal{U})^\perp = \ker(\Delta_0)$ in
$L^2(X_0, \mu_0)^*$. -/
theorem orthogonal_range_fourierCLM (p : ℕ) [Fact p.Prime] :
    (LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p))ᗮ =
      LinearMap.ker (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) := by
  rw [range_fourierCLM_eq_topologicalClosure_span_eigen,
    ← orthogonal_span_eigenMeasureL2_eq_ker_delta0CLM]
  let E : Submodule ℝ (DualMeasureL2X0 p) := Submodule.span ℝ (Set.range (eigenMeasureL2 p))
  change E.topologicalClosureᗮ = Eᗮ
  refine le_antisymm (Submodule.orthogonal_le (Submodule.le_topologicalClosure E)) ?_
  intro w hw
  rw [Submodule.mem_orthogonal]
  intro u hu
  change u ∈ (E.topologicalClosure : Set (DualMeasureL2X0 p)) at hu
  rw [Submodule.topologicalClosure_coe] at hu
  have hclosed : IsClosed {x : DualMeasureL2X0 p | ⟪x, w⟫_ℝ = 0} :=
    isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
  exact closure_minimal (fun x hx ↦ (Submodule.mem_orthogonal _ _).mp hw x hx) hclosed hu

/-- **Second Main Theorem (`\label{lem:surjectivitydelta}`,
L1206–1212, L3441–3446, L5361–5376)**:
$\mathrm{im}(\mathcal{U}) = \ker(\Delta_0)^\perp$ in $L^2(X_0, \mu_0)^*$. -/
theorem range_fourierCLM_eq_orthogonal_ker (p : ℕ) [Fact p.Prime] :
    LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) =
      (LinearMap.ker (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p))ᗮ := by
  have hclosed : IsClosed
      (LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) :
        Set (DualMeasureL2X0 p)) := by
    change IsClosed (Set.range (fourierIsometry p))
    exact (fourierIsometry p).isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace
      (LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p)) :=
    hclosed.completeSpace_coe
  rw [← orthogonal_range_fourierCLM, Submodule.orthogonal_orthogonal _]

/-- **Corollary (L1216–1218)**: $\mathrm{im}(\Delta_0) \subseteq \mathrm{im}(\mathcal{U})$. -/
theorem range_delta0CLM_le_range_fourierCLM (p : ℕ) [Fact p.Prime] :
    LinearMap.range (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) ≤
      LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) := by
  rw [range_fourierCLM_eq_orthogonal_ker]
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro k hk
  change ⟪k, delta0CLM p x⟫_ℝ = 0
  have hk0 : delta0CLM p k = 0 := LinearMap.mem_ker.mp hk
  rw [← (isSelfAdjoint_delta0CLM p).isSymmetric.apply_clm, hk0, inner_zero_left]

/-- **Main Theorem (Introduction, L801–809)**:
There is an explicit isometric (unitary onto its image) operator `fourierCLM p` on
$L^2(X_0, \mu_0)^*$ such that:
1. $\mathrm{im}(\Delta_0) \subseteq \mathrm{im}(\mathcal{U})$, and
2. `(delta0CLM p).comp (fourierCLM p) = (fourierCLM p).comp (invCardCLM p)`
   (equivalently $\mathcal{U}^* \Delta_0 \mathcal{U} = |G|^{-1}$). -/
theorem main_theorem (p : ℕ) [Fact p.Prime] :
    Isometry (fourierCLM p) ∧
      LinearMap.range (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) ≤
        LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) ∧
      (delta0CLM p).comp (fourierCLM p) = (fourierCLM p).comp (invCardCLM p) ∧
      (ContinuousLinearMap.adjoint (fourierCLM p)).comp ((delta0CLM p).comp (fourierCLM p)) =
        invCardCLM p := by
  refine ⟨(fourierIsometry p).isometry, range_delta0CLM_le_range_fourierCLM p,
    delta0CLM_comp_fourierCLM p, ?_⟩
  rw [delta0CLM_comp_fourierCLM, ← ContinuousLinearMap.comp_assoc,
    adjoint_fourierCLM_comp_fourierCLM, ContinuousLinearMap.id_comp]

private theorem finite_natCard_eq_x0 (p N : ℕ) [Fact p.Prime] :
    Set.Finite {G : X0 p | Nat.card (Group0 G) = N} := by
  have hp : p.Prime := Fact.out
  let emb : (Σ k : Fin (N + 1), k.val.Partition) → X0 p := fun s ↦ ⟨⟨s.1.val, s.2⟩⟩
  refine (Set.finite_range emb).subset fun F (hF : Nat.card (Group0 F) = N) ↦ ?_
  rw [natCard_group0 hp F] at hF
  have hn_le_pow : F.part.1 ≤ p ^ F.part.1 := (Nat.lt_pow_self hp.one_lt (n := F.part.1)).le
  exact ⟨⟨⟨F.part.1, Nat.lt_succ_of_le (hn_le_pow.trans hF.le)⟩, F.part.2⟩, rfl⟩

/-- **Theorem (`\label{thm:eigenfunctions:intro}`, L1142–1145)**:
Any square-summable eigenfunction $\nu \in L^2(X_0, \mu_0)^*$ of $\Delta_0$ either lies in
$\ker(\Delta_0)$ or is a finite linear combination of the eigenfunctions $E_F$. -/
theorem eigenfunction_delta0CLM_classification (p : ℕ) [Fact p.Prime]
    {ν : DualMeasureL2X0 p} {lam : ℝ} (hν : delta0CLM p ν = lam • ν) :
    ν ∈ LinearMap.ker (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) ∨
      ∃ (S : Finset (X0 p)) (a : X0 p → ℝ), ν = ∑ F ∈ S, a F • eigenMeasureL2 p F := by
  by_cases hlam : lam = 0
  · left
    rw [LinearMap.mem_ker]
    change delta0CLM p ν = 0
    rw [hν, hlam, zero_smul]
  · right
    have hmem :
        ν ∈ LinearMap.range (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) :=
      ⟨lam⁻¹ • ν, by
        change delta0CLM p (lam⁻¹ • ν) = ν
        rw [map_smul, hν, smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩
    obtain ⟨f, hf⟩ := range_delta0CLM_le_range_fourierCLM p hmem
    change fourierCLM p f = ν at hf
    have hinv : invCardCLM p f = lam • f := by
      apply (fourierIsometry p).injective
      change fourierCLM p (invCardCLM p f) = fourierCLM p (lam • f)
      rw [← delta0CLM_fourierCLM_apply, map_smul, hf, hν]
    have hsupp : ∀ G : X0 p, f G ≠ 0 → (Nat.card (Group0 G) : ℝ)⁻¹ = lam := fun G hG ↦ by
      have hG_eq := congrArg (fun v : DualMeasureL2X0 p ↦ v G) hinv
      rw [invCardCLM_apply, SimpleGraph.weightedL2_apply_smul] at hG_eq
      exact mul_right_cancel₀ hG hG_eq
    let S : Finset (X0 p) := (finite_natCard_eq_x0 p (Nat.floor lam⁻¹)).toFinset
    have hf_supp : ∀ G : X0 p, G ∉ S → f G = 0 := fun G hGS ↦ by
      by_contra hG0
      have hlam_eq : (Nat.card (Group0 G) : ℝ)⁻¹ = lam := hsupp G hG0
      have hcard_eq : (Nat.card (Group0 G) : ℝ) = lam⁻¹ := by
        rw [← hlam_eq, inv_inv]
      have hnat_eq : Nat.card (Group0 G) = Nat.floor lam⁻¹ := by
        rw [← Nat.floor_natCast (R := ℝ) (Nat.card (Group0 G)), hcard_eq]
      exact hGS ((Set.Finite.mem_toFinset _).mpr hnat_eq)
    have hf_exp : f = ∑ G ∈ S,
        (f G / Real.sqrt (mu0 p G)) • unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G := by
      ext x
      have hsum : (∑ G ∈ S,
          ((f G / Real.sqrt (mu0 p G)) • unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G)) x =
          ∑ G ∈ S,
            ((f G / Real.sqrt (mu0 p G)) • unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G) x := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert G s hG ih =>
          rw [Finset.sum_insert hG, Finset.sum_insert hG, SimpleGraph.weightedL2_apply_add, ih]
      rw [hsum]
      by_cases hx : x ∈ S
      · rw [Finset.sum_eq_single x
          (fun G _ hGx ↦ by
            rw [SimpleGraph.weightedL2_apply_smul,
              unitPointMeasure_apply_of_ne (mu0 p) (fun _ ↦ mu0_pos _) hGx.symm, mul_zero])
          (fun hnot ↦ absurd hx hnot),
          SimpleGraph.weightedL2_apply_smul, unitPointMeasure_apply_self,
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr (mu0_pos x)).ne']
      · rw [hf_supp x hx]
        exact (Finset.sum_eq_zero fun G hG ↦ by
          have hGx : x ≠ G := fun h ↦ hx (h ▸ hG)
          rw [SimpleGraph.weightedL2_apply_smul,
            unitPointMeasure_apply_of_ne (mu0 p) (fun _ ↦ mu0_pos _) hGx, mul_zero]).symm
    let c : X0 p → ℝ := fun G ↦
      (exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p G).choose
    have hc : ∀ G : X0 p,
        fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) G) =
          c G • eigenMeasureL2 p G := fun G ↦
      (exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p G).choose_spec.2
    refine ⟨S, fun G ↦ (f G / Real.sqrt (mu0 p G)) * c G, ?_⟩
    rw [← hf]
    conv_lhs => rw [hf_exp, map_sum]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [map_smul, hc G, smul_smul]

/-- **Theorem (`\label{thm:leadingtermone}`, L3638–3644)**:
For any finitely supported measure $\nu$ on $X_0$, there exist $T = p^m \in \mathbb{N}$ ($1 \le T$)
and $a \in L^2(X_0, \mu_0)^*$ supported on $\{F \in X_0 \mid |F| = T\}$ (with $a \neq 0$ and
$\langle \mathcal{U}(a), \nu \rangle > 0$ whenever $\nu \neq 0$) such that
$\Delta_0^k \nu = T^{-k} \mathcal{U}(a) + o(T^{-k})$. -/
theorem leading_term_pow_delta0CLM_fourier (p : ℕ) [Fact p.Prime] (ν : X0 p →₀ ℝ) :
    ∃ (T : ℕ) (a : DualMeasureL2X0 p), 0 < T ∧ (∃ m : ℕ, T = p ^ m) ∧
      (∀ F : X0 p, a F ≠ 0 → Nat.card (Group0 F) = T) ∧
      (ν ≠ 0 → a ≠ 0 ∧
        0 < ⟪fourierCLM p a, finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν⟫_ℝ) ∧
      Tendsto (fun k : ℕ ↦ (T : ℝ) ^ k •
        ((delta0CLM p) ^ k) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν))
        atTop (𝓝 (fourierCLM p a)) ∧
      Tendsto (fun k : ℕ ↦ (T : ℝ) ^ k *
        ‖((delta0CLM p) ^ k) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ν) -
          ((T : ℝ)⁻¹) ^ k • fourierCLM p a‖) atTop (𝓝 0) := by
  classical
  by_cases hν : ν = 0
  · subst hν; exact ⟨1, 0, one_pos, ⟨0, (pow_zero p).symm⟩,
      fun F hF ↦ absurd (SimpleGraph.weightedL2_apply_zero F) hF, fun h ↦ absurd rfl h,
      by simp, by simp⟩
  · obtain ⟨T, S, coeff, hT_pos, hS_card, hne, htend, ho⟩ := leading_term_pow_delta0CLM p ν
    obtain ⟨⟨F₀, hF₀⟩, hcoeff_ne⟩ := hne hν
    let c := fun F ↦ (exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p F).choose
    let a := ∑ F ∈ S, (coeff F * (c F)⁻¹) • unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F
    have ha_eq : fourierCLM p a = ∑ F ∈ S, coeff F • eigenMeasureL2 p F :=
      (map_sum _ _ _).trans <| Finset.sum_congr rfl fun F _ ↦ by
        have ⟨h1, h2⟩ : c F ≠ 0 ∧ fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) F) =
            c F • eigenMeasureL2 p F :=
          (exists_smul_eigenMeasureL2_eq_fourierCLM_unitPointMeasure p F).choose_spec
        rw [map_smul, h2, smul_smul, mul_assoc, inv_mul_cancel₀ h1, mul_one]
    have hinner :=
      ha_eq.symm ▸ inner_leading_term_pos_of_ne_zero p hν ⟨F₀, hF₀⟩ hcoeff_ne hS_card htend
    refine ⟨T, a, hT_pos, ⟨F₀.part.1, (hS_card F₀ hF₀).symm.trans (natCard_group0 Fact.out F₀)⟩,
      fun F hF ↦ hS_card F <| not_not.mp fun hFS ↦ hF <| Finset.sum_induction _
        (fun v : DualMeasureL2X0 p ↦ v F = 0)
        (fun _ _ hx hy ↦ by rw [SimpleGraph.weightedL2_apply_add, hx, hy, add_zero])
        (SimpleGraph.weightedL2_apply_zero F) fun G hG ↦ by
          rw [SimpleGraph.weightedL2_apply_smul,
            unitPointMeasure_apply_of_ne _ _ (by rintro rfl; exact hFS hG), mul_zero],
      fun _ ↦ ⟨fun h0 ↦ by simp [h0] at hinner, hinner⟩, ha_eq ▸ htend, ha_eq ▸ ho⟩

private lemma mem_spectrum_of_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {μ : ℝ} {v : E} (hv : v ≠ 0) (hTv : T v = μ • v) :
    μ ∈ spectrum ℝ T := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h0 : (algebraMap ℝ (E →L[ℝ] E) μ - T) v = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, one_apply_eq_self, hTv]
  have h1 : (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E))
      ((algebraMap ℝ (E →L[ℝ] E) μ - T) v) = v := by
    have hmul : (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * ↑u) v = v := by
      rw [Units.inv_mul, one_apply_eq_self]
    rw [mul_apply_eq_comp, hu] at hmul
    exact hmul
  rw [h0, map_zero] at h1
  exact hv h1.symm

private lemma zero_mem_spectrum_of_eigenvectors {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E →L[ℝ] E) {p : ℕ} (hp : p.Prime) (v : ℕ → E)
    (hv_norm : ∀ n : ℕ, ‖v n‖ = 1) (hTv : ∀ n : ℕ, T (v n) = ((p : ℝ) ^ n)⁻¹ • v n) :
    (0 : ℝ) ∈ spectrum ℝ T := by
  by_contra h0
  rw [spectrum.mem_iff, not_not, map_zero, zero_sub] at h0
  obtain ⟨u, hu⟩ := h0.neg
  rw [neg_neg] at hu
  have hnorm : ∀ n : ℕ, (p : ℝ) ^ n ≤ ‖((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ := fun n ↦ by
    have hv_eq : v n = ((p : ℝ) ^ n)⁻¹ • (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (v n)) := by
      have hmul : (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * ↑u) (v n) = v n := by
        rw [Units.inv_mul, one_apply_eq_self]
      rw [mul_apply_eq_comp, hu, hTv n, map_smul] at hmul
      exact hmul.symm
    have hn := congrArg norm hv_eq
    rw [hv_norm n, norm_smul, Real.norm_of_nonneg (by positivity)] at hn
    have hle := (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)).le_opNorm (v n)
    rw [hv_norm n, mul_one] at hle
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp.pos) n
    calc
      (p : ℝ) ^ n = (p : ℝ) ^ n * 1 := (mul_one _).symm
      _ = (p : ℝ) ^ n * (((p : ℝ) ^ n)⁻¹ *
          ‖(((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (v n))‖) := by rw [hn]
      _ = ‖(((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (v n))‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      _ ≤ ‖((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ := hle
  obtain ⟨n, hn⟩ :=
    pow_unbounded_of_one_lt ‖((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ (Nat.one_lt_cast.mpr hp.one_lt)
  linarith [hnorm n]

private lemma zero_mem_spectrum_invCardCLM (p : ℕ) [Fact p.Prime] :
    (0 : ℝ) ∈ spectrum ℝ (invCardCLM p) := by
  have hp : p.Prime := Fact.out
  refine zero_mem_spectrum_of_eigenvectors (invCardCLM p) hp
    (fun n : ℕ ↦
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _)
        (classOf0 p (ZMod (p ^ n)) (IsAddPGroup.of_card (Nat.card_zmod (p ^ n)))))
    (fun _ ↦ norm_unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) _)
    fun n ↦ ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let Gn : X0 p := classOf0 p (ZMod (p ^ n)) (IsAddPGroup.of_card (Nat.card_zmod (p ^ n)))
  obtain ⟨e⟩ := nonempty_addEquiv_group0_classOf0 p (ZMod (p ^ n))
    (IsAddPGroup.of_card (Nat.card_zmod (p ^ n)))
  have hcard : Nat.card (Group0 Gn) = p ^ n :=
    (Nat.card_congr e.toEquiv).trans (Nat.card_zmod (p ^ n))
  change invCardCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) Gn) =
    ((p : ℝ) ^ n)⁻¹ • unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) Gn
  rw [invCardCLM_unitPointMeasure, hcard, Nat.cast_pow]

private lemma mul_eq_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : E →L[ℝ] E} (h : S * T = 1) (x : E) : S (T x) = x := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun h x

/-- **Corollary (L3450–3452)**: The operators $\Delta_0$ and $|G|^{-1}$ on
$L^2(X_0, \mu_0)^*$ have the same spectrum. -/
theorem spectrum_delta0CLM_eq_spectrum_invCardCLM (p : ℕ) [Fact p.Prime] :
    spectrum ℝ (delta0CLM p) = spectrum ℝ (invCardCLM p) := by
  ext μ
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · by_contra hnot
    have hμ0 : μ ≠ 0 := fun h0 ↦ hnot (h0 ▸ zero_mem_spectrum_invCardCLM p)
    rw [spectrum.mem_iff, not_not] at hnot
    obtain ⟨uD, huD⟩ := hnot
    let A := DualMeasureL2X0 p →L[ℝ] DualMeasureL2X0 p
    let RD : A := ((uD⁻¹ : Aˣ) : A)
    have hRD_left : RD * (algebraMap ℝ A μ - invCardCLM p) = 1 := by
      rw [← huD]; exact Units.inv_mul uD
    have hRD_right : (algebraMap ℝ A μ - invCardCLM p) * RD = 1 := by
      rw [← huD]; exact Units.mul_inv uD
    let U : A := fourierCLM p
    let Ustar : A := ContinuousLinearMap.adjoint U
    have hUstarU : Ustar * U = 1 := adjoint_fourierCLM_comp_fourierCLM p
    have hTk : ∀ y : DualMeasureL2X0 p,
        delta0CLM p (y - U (Ustar y)) = 0 := fun y ↦ by
      change (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) (y - U (Ustar y)) = 0
      rw [← LinearMap.mem_ker, ← orthogonal_range_fourierCLM, Submodule.mem_orthogonal]
      rintro _ ⟨a, rfl⟩
      change ⟪U a, y - U (Ustar y)⟫_ℝ = 0
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right U a y,
        inner_fourierCLM_apply, sub_self]
    let RT : A := U * RD * Ustar + μ⁻¹ • (1 - U * Ustar)
    have hleft : RT * (algebraMap ℝ A μ - delta0CLM p) = 1 := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      rw [one_apply_eq_self]
      have hTy : delta0CLM p y = U (invCardCLM p (Ustar y)) := by
        have hk := hTk y
        rw [map_sub, sub_eq_zero] at hk
        exact hk.trans (delta0CLM_fourierCLM_apply p (Ustar y))
      have h1 : (algebraMap ℝ A μ - delta0CLM p) y =
          U ((algebraMap ℝ A μ - invCardCLM p) (Ustar y)) + μ • (y - U (Ustar y)) := by
        rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hTy,
          sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, smul_sub]
        abel
      have hUstar_apply : Ustar ((algebraMap ℝ A μ - delta0CLM p) y) =
          (algebraMap ℝ A μ - invCardCLM p) (Ustar y) := by
        rw [h1, map_add, map_smul, mul_eq_one_apply hUstarU, map_sub, mul_eq_one_apply hUstarU,
          sub_self, smul_zero, add_zero]
      change (U * RD * Ustar + μ⁻¹ • (1 - U * Ustar)) ((algebraMap ℝ A μ - delta0CLM p) y) = y
      rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hUstar_apply,
        mul_eq_one_apply hRD_left]
      have hproj : (1 - U * Ustar) ((algebraMap ℝ A μ - delta0CLM p) y) =
          μ • (y - U (Ustar y)) := by
        rw [sub_apply, one_apply_eq_self, mul_apply_eq_comp, hUstar_apply, h1]
        abel
      rw [smul_apply, hproj, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      abel
    have hright : (algebraMap ℝ A μ - delta0CLM p) * RT = 1 := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      rw [one_apply_eq_self]
      change (algebraMap ℝ A μ - delta0CLM p) (U (RD (Ustar y)) + μ⁻¹ • (y - U (Ustar y))) = y
      rw [map_add, map_smul]
      have hA : (algebraMap ℝ A μ - delta0CLM p) (U (RD (Ustar y))) = U (Ustar y) := by
        rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
          show U = fourierCLM p from rfl, delta0CLM_fourierCLM_apply, ← map_smul, ← map_sub]
        have hD : μ • RD (Ustar y) - invCardCLM p (RD (Ustar y)) = Ustar y := by
          simpa only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
            using mul_eq_one_apply hRD_right (Ustar y)
        rw [hD]
      have hB : (algebraMap ℝ A μ - delta0CLM p) (y - U (Ustar y)) = μ • (y - U (Ustar y)) := by
        simp only [sub_apply, Algebra.algebraMap_eq_smul_one,
          smul_apply, one_apply_eq_self, hTk y, sub_zero]
      rw [hA, hB, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      abel
    exact (spectrum.mem_iff.mp hμ) ⟨⟨algebraMap ℝ A μ - delta0CLM p, RT, hright, hleft⟩, rfl⟩
  · by_contra hnot
    have hμ0 : μ ≠ 0 := fun h0 ↦ by
      have h0T : (0 : ℝ) ∈ spectrum ℝ (delta0CLM p) := by
        have hp : p.Prime := Fact.out
        refine zero_mem_spectrum_of_eigenvectors (delta0CLM p) hp
          (fun n : ℕ ↦
            have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
            fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _)
              (classOf0 p (ZMod (p ^ n)) (IsAddPGroup.of_card (Nat.card_zmod (p ^ n))))))
          (fun _ ↦ by rw [norm_fourierCLM_apply, norm_unitPointMeasure])
          fun n ↦ ?_
        have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
        let Gn : X0 p := classOf0 p (ZMod (p ^ n)) (IsAddPGroup.of_card (Nat.card_zmod (p ^ n)))
        obtain ⟨e⟩ := nonempty_addEquiv_group0_classOf0 p (ZMod (p ^ n))
          (IsAddPGroup.of_card (Nat.card_zmod (p ^ n)))
        have hcard : Nat.card (Group0 Gn) = p ^ n :=
          (Nat.card_congr e.toEquiv).trans (Nat.card_zmod (p ^ n))
        change delta0CLM p (fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) Gn)) =
          ((p : ℝ) ^ n)⁻¹ • fourierCLM p (unitPointMeasure (mu0 p) (fun _ ↦ mu0_pos _) Gn)
        rw [delta0CLM_fourierCLM_apply, invCardCLM_unitPointMeasure, map_smul, hcard, Nat.cast_pow]
      exact hnot (h0 ▸ h0T)
    rw [spectrum.mem_iff, not_not] at hnot
    obtain ⟨uT, huT⟩ := hnot
    let A := DualMeasureL2X0 p →L[ℝ] DualMeasureL2X0 p
    let RT : A := ((uT⁻¹ : Aˣ) : A)
    have hRT_left : RT * (algebraMap ℝ A μ - delta0CLM p) = 1 := by
      rw [← huT]; exact Units.inv_mul uT
    have hRT_right : (algebraMap ℝ A μ - delta0CLM p) * RT = 1 := by
      rw [← huT]; exact Units.mul_inv uT
    let U : A := fourierCLM p
    let Ustar : A := ContinuousLinearMap.adjoint U
    have hUstarU : Ustar * U = 1 := adjoint_fourierCLM_comp_fourierCLM p
    have hRT_range : ∀ f : DualMeasureL2X0 p,
        RT (U f) ∈ LinearMap.range (U : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p) := fun f ↦ by
      change RT (U f) ∈ LinearMap.range (fourierCLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p)
      rw [range_fourierCLM_eq_orthogonal_ker, Submodule.mem_orthogonal]
      intro k hk
      have hk' : delta0CLM p k = 0 := LinearMap.mem_ker.mp hk
      have hUk : (algebraMap ℝ A μ - delta0CLM p) k = μ • k := by
        simp [Algebra.algebraMap_eq_smul_one, one_apply_eq_self, hk']
      have hRTk : RT k = μ⁻¹ • k := by
        have h1 := mul_eq_one_apply hRT_left k
        rw [hUk, map_smul] at h1
        calc
          RT k = μ⁻¹ • (μ • RT k) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
          _ = μ⁻¹ • k := by rw [h1]
      have hRT_sa : IsSelfAdjoint RT := by
        rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro x y
        have hx : μ • RT x - delta0CLM p (RT x) = x := by
          simpa only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
            using mul_eq_one_apply hRT_right x
        have hy : μ • RT y - delta0CLM p (RT y) = y := by
          simpa only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
            using mul_eq_one_apply hRT_right y
        calc
          ⟪RT x, y⟫_ℝ = ⟪RT x, μ • RT y - delta0CLM p (RT y)⟫_ℝ := by rw [hy]
          _ = μ * ⟪RT x, RT y⟫_ℝ - ⟪RT x, delta0CLM p (RT y)⟫_ℝ := by
              rw [inner_sub_right, real_inner_smul_right]
          _ = μ * ⟪RT x, RT y⟫_ℝ - ⟪delta0CLM p (RT x), RT y⟫_ℝ := by
              rw [(isSelfAdjoint_delta0CLM p).isSymmetric.apply_clm]
          _ = ⟪μ • RT x - delta0CLM p (RT x), RT y⟫_ℝ := by
              rw [inner_sub_left, real_inner_smul_left]
          _ = ⟪x, RT y⟫_ℝ := by rw [hx]
      rw [← hRT_sa.isSymmetric.apply_clm, hRTk, real_inner_smul_left]
      have hUf :
          U f ∈ (LinearMap.ker (delta0CLM p : DualMeasureL2X0 p →ₗ[ℝ] DualMeasureL2X0 p))ᗮ := by
        rw [← range_fourierCLM_eq_orthogonal_ker]; exact ⟨f, rfl⟩
      rw [(Submodule.mem_orthogonal _ _).mp hUf k hk, mul_zero]
    let RD : A := Ustar * RT * U
    have hRD_left : RD * (algebraMap ℝ A μ - invCardCLM p) = 1 := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [one_apply_eq_self, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
      have hcomm : U ((algebraMap ℝ A μ - invCardCLM p) f) =
          (algebraMap ℝ A μ - delta0CLM p) (U f) := by
        simp only [sub_apply, Algebra.algebraMap_eq_smul_one,
          smul_apply, one_apply_eq_self, map_sub, map_smul]
        rw [show U = fourierCLM p from rfl, delta0CLM_fourierCLM_apply p]
      rw [hcomm, mul_eq_one_apply hRT_left (U f), mul_eq_one_apply hUstarU]
    have hRD_right : (algebraMap ℝ A μ - invCardCLM p) * RD = 1 := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [one_apply_eq_self]
      apply (fourierIsometry p).injective
      change U (((algebraMap ℝ A μ - invCardCLM p) * (Ustar * RT * U)) f) = U f
      rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
      obtain ⟨g, hg⟩ := hRT_range f
      change U g = RT (U f) at hg
      have hUUstar : U (Ustar (RT (U f))) = RT (U f) := by
        rw [← hg, mul_eq_one_apply hUstarU]
      have hcomm : U ((algebraMap ℝ A μ - invCardCLM p) (Ustar (RT (U f)))) =
          (algebraMap ℝ A μ - delta0CLM p) (U (Ustar (RT (U f)))) := by
        simp only [sub_apply, Algebra.algebraMap_eq_smul_one,
          smul_apply, one_apply_eq_self, map_sub, map_smul]
        rw [show U = fourierCLM p from rfl, delta0CLM_fourierCLM_apply p]
      rw [hcomm, hUUstar, mul_eq_one_apply hRT_right (U f)]
    exact (spectrum.mem_iff.mp hμ) ⟨⟨algebraMap ℝ A μ -
      invCardCLM p, RD, hRD_right, hRD_left⟩, rfl⟩

private lemma smallDeltaEigen_trivialX0 (p : ℕ) [Fact p.Prime] :
    smallDeltaEigen p (trivialX0 p) = Finsupp.single (trivialX0 p) 1 := by
  rw [smallDeltaEigen_expansion]
  have hempty : (icFinsetX0 (trivialX0 p)).erase (trivialX0 p) = ∅ := by
    rw [Finset.erase_eq_empty_iff]
    right
    ext F
    simp only [mem_icFinsetX0, Finset.mem_singleton]
    refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
    have hcard : Nat.card (Group0 F) ≤ Nat.card (Group0 (trivialX0 p)) := natCard_le_of_le hle
    have hpart : (trivialX0 p).part.1 = 0 := by rw [trivialX0_def]; rfl
    rw [natCard_group0 Fact.out F, natCard_group0 Fact.out (trivialX0 p), hpart, pow_zero] at hcard
    have hF0 : F.part.1 = 0 := by
      by_contra hne
      have hp1 : 1 < p ^ F.part.1 := one_lt_pow₀ (Fact.out : p.Prime).one_lt hne
      omega
    exact eq_trivialX0_of_part_fst_eq_zero hF0
  rw [hempty, Finset.sum_empty, add_zero]

private lemma eigenMeasureL2_trivialX0 (p : ℕ) [Fact p.Prime] :
    eigenMeasureL2 p (trivialX0 p) = stationaryMeasureX0 p := by
  rw [eigenMeasureL2_def, smallDeltaEigen_trivialX0, momentOpL2_single, one_smul]
  ext G
  rw [momentMeasureL2_apply, momentMeasure_trivialX0, stationaryMeasureX0_apply]

private lemma tsum_eigenMeasureL2_eq_zero_of_ne (p : ℕ) [Fact p.Prime] {F : X0 p}
    (hF : F ≠ trivialX0 p) :
    (∑' G : X0 p, eigenMeasureL2 p F G) = 0 := by
  have hinner := inner_eigenMeasureL2_eq_zero_of_ne p hF.symm
  rw [eigenMeasureL2_trivialX0, dualMeasureL2_inner_eq_tsum] at hinner
  refine (tsum_congr fun G ↦ ?_).trans hinner
  rw [stationaryMeasureX0_apply, mul_div_cancel_left₀ _ (mu0_pos G).ne']

private lemma tsum_momentOpL1_eq_sum (p : ℕ) [Fact p.Prime] (η : X0 p →₀ ℝ) :
    (∑' G : X0 p, (momentOpL1 p η) G) = ∑ G ∈ η.support, η G := by
  change (∑' G : X0 p, (momentOpL1 p η) G) = η.sum (fun _ x ↦ x)
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add]
    have hadd : (∑' G : X0 p, (momentOpL1 p f + momentOpL1 p g) G) =
        (∑' G : X0 p, (momentOpL1 p f) G) + (∑' G : X0 p, (momentOpL1 p g) G) := by
      simp_rw [lp.coeFn_add, Pi.add_apply]
      exact (measureL1_summable _).tsum_add (measureL1_summable _)
    rw [hadd, hf, hg, ← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  | single B c =>
    simp only [momentOpL1_single, lp.coeFn_smul, Pi.smul_apply, momentMeasureL1_apply,
      smul_eq_mul, tsum_mul_left, (hasSum_momentMeasure_one B).tsum_eq, mul_one,
      Finsupp.sum_single_index]

/-- **Convergence to the Cohen–Lenstra measure in $L^1(X_0)$** (ergodic corollary of
`leading_term_pow_delta0CLM` and `opNorm_delta0L1_le_one`): for every probability measure
$\nu \in L^1(X_0)$, $\lim_{N \to \infty} \|\Delta_0^N \nu - \mu_0\|_{L^1} = 0$. -/
theorem tendsto_pow_delta0L1_stationary (p : ℕ) [Fact p.Prime] {ν : MeasureL1 (X0 p)}
    (hν_nonneg : ∀ G : X0 p, 0 ≤ ν G) (hν_sum : HasSum ν 1) :
    Tendsto (fun N : ℕ ↦ ((delta0L1 p) ^ N) ν) atTop
      (𝓝 (dualMeasureL2ToL1X0 p (stationaryMeasureX0 p))) := by
  classical
  have hfin_prob : ∀ η : X0 p →₀ ℝ, (∑ G ∈ η.support, η G) = 1 →
      Tendsto (fun N : ℕ ↦ ((delta0L1 p) ^ N) (finsuppToMeasureL1 (X0 p) η)) atTop
        (𝓝 (dualMeasureL2ToL1X0 p (stationaryMeasureX0 p))) := by
    intro η hη_sum
    let b := triangularBasis (icFinsetX0 (p := p)) (fun _ _ ↦ mem_icFinsetX0)
      (smallDelta0Linear p) (smallDeltaDiag p)
    let a := b.repr η
    have hη_exp : η = ∑ F ∈ a.support, a F • smallDeltaEigen p F := by
      have hlc := b.linearCombination_repr η
      rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_triangularBasis] at hlc
      simp_rw [← smallDeltaEigen_def] at hlc
      exact hlc.symm
    have h_a0 : a (trivialX0 p) = 1 := by
      have hsum_η : (∑ G ∈ η.support, η G) =
          ∑ F ∈ a.support, a F * (∑' G : X0 p, eigenMeasureL2 p F G) := by
        have hL2 : momentOpL2 p η = ∑ F ∈ a.support, a F • eigenMeasureL2 p F := by
          conv_lhs => rw [hη_exp, map_sum]
          exact Finset.sum_congr rfl fun F _ ↦ by rw [map_smul, eigenMeasureL2_def]
        have htsum_eq : (∑' G : X0 p, (dualMeasureL2ToL1X0 p (momentOpL2 p η)) G) =
            ∑ G ∈ η.support, η G := by
          rw [dualMeasureL2ToL1CLM_momentOpL2, tsum_momentOpL1_eq_sum]
        rw [← htsum_eq, hL2, map_sum]
        have hsumm_term : ∀ F ∈ a.support,
            Summable fun G : X0 p ↦ (dualMeasureL2ToL1X0 p (a F • eigenMeasureL2 p F)) G :=
          fun F _ ↦ measureL1_summable _
        have htsum_sum : (∑' G : X0 p,
            (∑ F ∈ a.support, dualMeasureL2ToL1X0 p (a F • eigenMeasureL2 p F)) G) =
            ∑ F ∈ a.support,
              ∑' G : X0 p, (dualMeasureL2ToL1X0 p (a F • eigenMeasureL2 p F)) G := by
          have hfn : (fun G : X0 p ↦
              (∑ F ∈ a.support, dualMeasureL2ToL1X0 p (a F • eigenMeasureL2 p F)) G) =
              fun G ↦ ∑ F ∈ a.support, (dualMeasureL2ToL1X0 p (a F • eigenMeasureL2 p F)) G := by
            ext G
            induction a.support using Finset.induction_on with
            | empty => simp
            | insert F s hF ih =>
              rw [Finset.sum_insert hF, Finset.sum_insert hF, lp.coeFn_add, Pi.add_apply, ih]
          rw [hfn]
          exact Summable.tsum_finsetSum hsumm_term
        rw [htsum_sum]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun G ↦ ?_
        rw [dualMeasureL2ToL1X0_apply, SimpleGraph.weightedL2_apply_smul]
      rw [hη_sum] at hsum_η
      by_cases ha0 : trivialX0 p ∈ a.support
      · have hsingle : (∑ F ∈ a.support, a F * (∑' G : X0 p, eigenMeasureL2 p F G)) =
            a (trivialX0 p) * (∑' G : X0 p, eigenMeasureL2 p (trivialX0 p) G) :=
          Finset.sum_eq_single (trivialX0 p)
            (fun F _ hF0 ↦ by rw [tsum_eigenMeasureL2_eq_zero_of_ne p hF0, mul_zero])
            (fun hnot ↦ absurd ha0 hnot)
        rw [hsingle, eigenMeasureL2_trivialX0] at hsum_η
        have htsum_stat : (∑' G : X0 p, stationaryMeasureX0 p G) = 1 := by
          simpa only [stationaryMeasureX0_apply] using (hasSum_mu0_one p).tsum_eq
        rw [htsum_stat, mul_one] at hsum_η
        exact hsum_η.symm
      · have hzero : (∑ F ∈ a.support, a F * (∑' G : X0 p, eigenMeasureL2 p F G)) = 0 :=
          Finset.sum_eq_zero fun F hF ↦ by
            have hne : F ≠ trivialX0 p := fun h ↦ ha0 (h ▸ hF)
            rw [tsum_eigenMeasureL2_eq_zero_of_ne p hne, mul_zero]
        rw [hzero] at hsum_η
        exact absurd hsum_η one_ne_zero
    have hL2_lim :
        Tendsto
          (fun N : ℕ ↦
            ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) η))
          atTop (𝓝 (stationaryMeasureX0 p)) := by
      have hseq : ∀ N : ℕ,
          ((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) η) =
            ∑ F ∈ insert (trivialX0 p) a.support,
              (a F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N) •
                trivLiftL2 p N (smallDeltaEigen p F) := fun N ↦ by
        rw [pow_delta0CLM_finsupp p N η]
        have hpow_eta : (smallDelta0Linear p ^ N) η =
            ∑ F ∈ insert (trivialX0 p) a.support,
              (a F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N) • smallDeltaEigen p F := by
          have h1 := pow_apply_eq_sum_triangularBasis (icFinsetX0 (p := p))
            (fun _ _ ↦ mem_icFinsetX0) (smallDelta0Linear p) (smallDeltaDiag p)
            (smallDelta0Linear_triangular p).1 (smallDelta0Linear_triangular p).2.1
            (fun _ _ h ↦ (smallDelta0Linear_triangular p).2.2 h) η N
          simp only [smallDeltaDiag_def, ← smallDeltaEigen_def] at h1
          rw [h1]
          by_cases ha0 : trivialX0 p ∈ a.support
          · rw [Finset.insert_eq_of_mem ha0]
          · rw [Finset.sum_insert ha0, Finsupp.notMem_support_iff.mp ha0, zero_mul, zero_smul,
              zero_add]
        rw [hpow_eta, map_sum]
        refine Finset.sum_congr rfl fun F _ ↦ map_smul _ _ _
      have hterm : ∀ F : X0 p,
          Tendsto
            (fun N : ℕ ↦
              (a F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N) •
                trivLiftL2 p N (smallDeltaEigen p F))
            atTop (𝓝 (if F = trivialX0 p then stationaryMeasureX0 p else 0)) := fun F ↦ by
        by_cases hF : F = trivialX0 p
        · subst hF
          have hcard : Nat.card (Group0 (trivialX0 p)) = 1 := by
            have hpart : (trivialX0 p).part.1 = 0 := by rw [trivialX0_def]; rfl
            rw [natCard_group0 Fact.out, hpart, pow_zero]
          simp only [↓reduceIte, h_a0, hcard, Nat.cast_one, inv_one, one_pow, mul_one, one_smul]
          rw [← eigenMeasureL2_trivialX0, eigenMeasureL2_def]
          exact tendsto_trivLiftL2 p (smallDeltaEigen p (trivialX0 p))
        · simp only [hF, ↓reduceIte]
          have hp : p.Prime := Fact.out
          have hcard1 : 1 < Nat.card (Group0 F) := by
            rw [natCard_group0 hp F]
            have hF0 : F.part.1 ≠ 0 := fun h0 ↦ hF (eq_trivialX0_of_part_fst_eq_zero h0)
            exact one_lt_pow₀ hp.one_lt hF0
          have hinv_lt : (Nat.card (Group0 F) : ℝ)⁻¹ < 1 :=
            inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hcard1)
          have hpow : Tendsto (fun N : ℕ ↦ ((Nat.card (Group0 F) : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt
          have hcoeff : Tendsto (fun N : ℕ ↦ a F * ((Nat.card (Group0 F) : ℝ)⁻¹) ^ N)
              atTop (𝓝 0) := by
            simpa only [mul_zero] using (tendsto_const_nhds (x := a F)).mul hpow
          simpa only [zero_smul] using hcoeff.smul (tendsto_trivLiftL2 p (smallDeltaEigen p F))
      have hsum :
          Tendsto
            (fun N : ℕ ↦
              ∑ F ∈ insert (trivialX0 p) a.support,
                (a F * (Nat.card (Group0 F) : ℝ)⁻¹ ^ N) •
                  trivLiftL2 p N (smallDeltaEigen p F))
            atTop
            (𝓝 (∑ F ∈ insert (trivialX0 p) a.support,
              if F = trivialX0 p then stationaryMeasureX0 p else 0)) := by
        induction (insert (trivialX0 p) a.support) using Finset.induction_on with
        | empty => simp
        | insert F s hF ih =>
          simpa only [Finset.sum_insert hF] using (hterm F).add ih
      have hsum_eq :
          (∑ F ∈ insert (trivialX0 p) a.support,
            if F = trivialX0 p then stationaryMeasureX0 p else 0) =
          stationaryMeasureX0 p := by
        rw [Finset.sum_eq_single (trivialX0 p)
          (fun F _ hF0 ↦ ite_eq_right hF0)
          (fun hnot ↦ absurd (Finset.mem_insert_self _ _) hnot), ite_eq_left rfl]
      exact (hsum_eq ▸ hsum).congr fun N ↦ (hseq N).symm
    have hL1_lim : Tendsto
        (fun N : ℕ ↦ dualMeasureL2ToL1X0 p
          (((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) η)))
        atTop (𝓝 (dualMeasureL2ToL1X0 p (stationaryMeasureX0 p))) :=
      (dualMeasureL2ToL1X0 p).continuous.tendsto _ |>.comp hL2_lim
    refine hL1_lim.congr fun N ↦ ?_
    induction N with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
      ext G
      rw [dualMeasureL2ToL1X0_apply, SimpleGraph.finsuppToWeightedL2_apply,
        finsuppToMeasureL1_apply]
    | succ N ih =>
      have hcomm := DFunLike.congr_fun (delta0L1_comp_dualMeasureL2ToL1 p)
        (((delta0CLM p) ^ N) (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) η))
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [pow_succ', mul_apply_eq_comp, ← hcomm, ih, pow_succ', mul_apply_eq_comp]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hν_sum (ε / 3) hε3
  have hS_dist : ‖(∑ G ∈ S, ν G) - 1‖ < ε / 3 := by
    rw [Real.norm_eq_abs]; simpa only [Real.dist_eq] using hS S le_rfl
  rw [Real.norm_eq_abs, abs_lt] at hS_dist
  let s : ℝ := ∑ G ∈ S, ν G
  have hs_le : s ≤ 1 := by
    rw [← hν_sum.tsum_eq]
    exact hν_sum.summable.sum_le_tsum S fun G _ ↦ hν_nonneg G
  have hs_gt : 1 - ε / 3 < s := by linarith [hS_dist.1]
  let η : X0 p →₀ ℝ :=
    (∑ G ∈ S, Finsupp.single G (ν G)) + Finsupp.single (trivialX0 p) (1 - s)
  have hη_sum : (∑ G ∈ η.support, η G) = 1 := by
    have h1 : (∑ G ∈ η.support, η G) = ∑ G ∈ insert (trivialX0 p) S, η G := by
      refine Finset.sum_subset (fun G hG ↦ ?_) (fun G _ hG ↦ Finsupp.notMem_support_iff.mp hG)
      rw [Finsupp.mem_support_iff] at hG
      by_contra hnot
      have hG0 : G ≠ trivialX0 p := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
      have hGS : G ∉ S := fun h ↦ hnot (Finset.mem_insert_of_mem h)
      exact hG (by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hG0, add_zero,
        finset_sum_finsupp_single_apply, ite_eq_right hGS])
    rw [h1]
    have h2 : (∑ G ∈ insert (trivialX0 p) S, η G) = (∑ G ∈ S, ν G) + (1 - s) := by
      have hadd : ∀ f g : X0 p →₀ ℝ,
          (∑ G ∈ insert (trivialX0 p) S, (f + g) G) =
          (∑ G ∈ insert (trivialX0 p) S, f G) + (∑ G ∈ insert (trivialX0 p) S, g G) :=
        fun f g ↦ Finset.sum_add_distrib
      rw [show η = (∑ G ∈ S, Finsupp.single G (ν G)) +
        Finsupp.single (trivialX0 p) (1 - s) from rfl, hadd]
      congr 1
      · have hS_sub : S ⊆ insert (trivialX0 p) S := Finset.subset_insert _ _
        rw [← Finset.sum_subset hS_sub fun G _ hGS ↦ by
          rw [finset_sum_finsupp_single_apply, ite_eq_right hGS]]
        exact Finset.sum_congr rfl fun G hG ↦ by
          rw [finset_sum_finsupp_single_apply, ite_eq_left hG]
      · rw [Finset.sum_eq_single (trivialX0 p)
          (fun G _ hG0 ↦ Finsupp.single_eq_of_ne hG0)
          (fun hnot ↦ absurd (Finset.mem_insert_self _ _) hnot),
          Finsupp.single_eq_same]
    rw [h2]
    change s + (1 - s) = 1
    ring
  have hnorm_diff : ‖ν - finsuppToMeasureL1 (X0 p) η‖ < 2 * (ε / 3) := by
    rw [measureL1_norm_eq_tsum]
    have hle1 : (∑' G : X0 p, |(ν - finsuppToMeasureL1 (X0 p) η) G|) ≤
        (∑' G : X0 p, |ν G - (∑ x ∈ S, Finsupp.single x (ν x)) G|) + (1 - s) := by
      have hsumm1 : Summable fun G : X0 p ↦ |ν G - (∑ x ∈ S, Finsupp.single x (ν x)) G| := by
        refine (measureL1_summable_abs ν).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun G ↦ ?_
        rw [finset_sum_finsupp_single_apply]
        split_ifs
        · simp
        · rw [sub_zero]
      have hsumm2 : Summable fun G : X0 p ↦ |(Finsupp.single (trivialX0 p) (1 - s)) G| :=
        summable_of_ne_finset_zero (s := {trivialX0 p}) fun G hG ↦ by
          rw [Finsupp.single_eq_of_ne (Finset.mem_singleton.not.mp hG), abs_zero]
      have htsum2 : (∑' G : X0 p, |(Finsupp.single (trivialX0 p) (1 - s)) G|) = 1 - s := by
        rw [tsum_eq_single (trivialX0 p) (fun G hG ↦ by simp [hG]),
          Finsupp.single_eq_same, abs_of_nonneg (sub_nonneg.mpr hs_le)]
      rw [← htsum2, ← hsumm1.tsum_add hsumm2]
      refine (measureL1_summable_abs _).tsum_le_tsum (fun G ↦ ?_) (hsumm1.add hsumm2)
      rw [lp.coeFn_sub, Pi.sub_apply, finsuppToMeasureL1_apply]
      have hsplit : ν G - η G =
          (ν G - (∑ x ∈ S, Finsupp.single x (ν x)) G) -
            (Finsupp.single (trivialX0 p) (1 - s)) G := by
        simp only [η, Finsupp.add_apply]; ring
      rw [hsplit]
      exact abs_sub _ _
    have htsum_compl : (∑' G : X0 p, |ν G - (∑ x ∈ S, Finsupp.single x (ν x)) G|) = 1 - s := by
      have hterm : ∀ G : X0 p,
          |ν G - (∑ x ∈ S, Finsupp.single x (ν x)) G| =
          ν G - if G ∈ S then ν G else 0 := fun G ↦ by
        rw [finset_sum_finsupp_single_apply]
        split_ifs
        · simp
        · rw [sub_zero, abs_of_nonneg (hν_nonneg G)]
      simp_rw [hterm]
      have hsumm_ite : Summable fun G : X0 p ↦ if G ∈ S then ν G else 0 :=
        summable_of_ne_finset_zero (s := S) fun G hG ↦ ite_eq_right hG
      rw [hν_sum.summable.tsum_sub hsumm_ite, hν_sum.tsum_eq,
        tsum_eq_sum (s := S) fun G hG ↦ ite_eq_right hG,
        Finset.sum_congr rfl fun G hG ↦ ite_eq_left hG]
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hfin_prob η hη_sum) (ε / 3) hε3
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hpow_norm : ‖((delta0L1 p) ^ N) (ν - finsuppToMeasureL1 (X0 p) η)‖ ≤
      ‖ν - finsuppToMeasureL1 (X0 p) η‖ := by
    have hop : ∀ k : ℕ, ‖(delta0L1 p) ^ k‖ ≤ 1 := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_apply_eq_self, one_mul]
      | succ k ih =>
        rw [pow_succ']
        exact ((delta0L1 p).opNorm_comp_le _).trans
          (by nlinarith [norm_nonneg (delta0L1 p), opNorm_delta0L1_le_one p,
            norm_nonneg ((delta0L1 p) ^ k), ih])
    simpa only [one_mul] using ((delta0L1 p) ^ N).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hop N) (norm_nonneg _))
  calc
    dist (((delta0L1 p) ^ N) ν) (dualMeasureL2ToL1X0 p (stationaryMeasureX0 p))
      = ‖((delta0L1 p) ^ N) (ν - finsuppToMeasureL1 (X0 p) η) +
          (((delta0L1 p) ^ N) (finsuppToMeasureL1 (X0 p) η) -
            dualMeasureL2ToL1X0 p (stationaryMeasureX0 p))‖ := by
        rw [dist_eq_norm, map_sub]; congr 1; abel
    _ ≤ ‖((delta0L1 p) ^ N) (ν - finsuppToMeasureL1 (X0 p) η)‖ +
          ‖((delta0L1 p) ^ N) (finsuppToMeasureL1 (X0 p) η) -
            dualMeasureL2ToL1X0 p (stationaryMeasureX0 p)‖ := norm_add_le _ _
    _ ≤ ‖ν - finsuppToMeasureL1 (X0 p) η‖ +
          dist (((delta0L1 p) ^ N) (finsuppToMeasureL1 (X0 p) η))
            (dualMeasureL2ToL1X0 p (stationaryMeasureX0 p)) := by
        rw [dist_eq_norm]; exact add_le_add hpow_norm le_rfl
    _ < 2 * (ε / 3) + ε / 3 := add_lt_add hnorm_diff (hN₀ N hN)
    _ = ε := by ring

/-- **Counterexample to unclosed finite-codimension density on `X0 p`**
(`\label{lem:density}`, Section 3.9, L5622–5625): there exists an unclosed codimension-$1$
subspace $W \le L^2(X_0, \mu_0)^*$ whose finitely supported elements are not dense in $W$. -/
theorem counterexample_lem_density_X0 (p : ℕ) [Fact p.Prime] :
    ∃ W : Submodule ℝ (DualMeasureL2X0 p),
      Module.Finite ℝ (DualMeasureL2X0 p ⧸ W) ∧
      Module.finrank ℝ (DualMeasureL2X0 p ⧸ W) = 1 ∧
      ¬ Dense {w : W | (w : DualMeasureL2X0 p) ∈
        Set.range (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _))} ∧
      ¬ ((W : Set (DualMeasureL2X0 p)) ⊆
        closure ((W : Set (DualMeasureL2X0 p)) ∩
          Set.range (finsuppToDualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _)))) :=
  exists_finite_codim_not_dense_finsupp_inter (fun G ↦ (Real.sqrt (mu0 p G))⁻¹)
    (fun G ↦ inv_pos.mpr (Real.sqrt_pos.mpr (mu0_pos G)))

/-- Unconditional non-vacuity witness instantiating the canonical state spaces, operators, and
main spectral identity at $p = 2$, $k = 1$. -/
theorem nonvacuity_arxiv_2408_06492 :
    ∃ (G : X0 2) (H : Xk 2 1),
      0 < mu0 2 G ∧
      0 < muk 2 1 H ∧
      Isometry (fourierCLM 2) ∧
      (delta0CLM 2).comp (fourierCLM 2) = (fourierCLM 2).comp (invCardCLM 2) ∧
      LinearMap.range (fourierCLM 2 : DualMeasureL2X0 2 →ₗ[ℝ] DualMeasureL2X0 2) =
        (LinearMap.ker (delta0CLM 2 : DualMeasureL2X0 2 →ₗ[ℝ] DualMeasureL2X0 2))ᗮ ∧
      spectrum ℝ (delta0CLM 2) = spectrum ℝ (invCardCLM 2) :=
  ⟨trivialX0 2, ⟨trivialX0 2⟩, mu0_pos (trivialX0 2), muk_pos ⟨trivialX0 2⟩,
    (fourierIsometry 2).isometry, delta0CLM_comp_fourierCLM 2,
    range_fourierCLM_eq_orthogonal_ker 2, spectrum_delta0CLM_eq_spectrum_invCardCLM 2⟩

end SecondMainTheoremAndSpectrum

end Papers.arxiv_2408_06492
