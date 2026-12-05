module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.Approximation.KharshiladzeLozinski
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Papers.arxiv_2403_09378.LagrangeBases

import Mathlib.Topology.Instances.Matrix

/-!
# Nodal, Segmental, and Combined Nodal-Segmental Interpolation Operators

Formalizes the combined nodal-segmental polynomial interpolation projector `\Pi_r(\mathcal{A})`,
hybrid `(A3)` decomposition, nodal specialization, shrinking-segment continuity, projector
idempotence, and the Kharshiladze–Lozinski operator-norm lower bound from Ludovico Bruni Bruno and
Wolfgang Erb, *The Fekete problem in segmental polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.supportProjectorPoly`, `Papers.arxiv_2403_09378.supportProjector`:
  the combined nodal-segmental polynomial interpolation operator `\Pi_r(\mathcal{A})` on
  `C(Set.Icc (-1 : ℝ) 1, ℝ)`, with nodal specialization (`supportProjector_nodeSupports`) and
  hybrid `(A3)` expansion (`supportProjector_eq_nodal_add_segmental`).
* `Papers.arxiv_2403_09378.tendsto_vandermondeSupport`,
  `Papers.arxiv_2403_09378.tendsto_eval_lagrangeSupport`: shrinking-segment and endpoint
  continuity of Vandermonde matrices and Lagrange cardinal functions.
* `Papers.arxiv_2403_09378.supportProjector_apply_self`,
  `Papers.arxiv_2403_09378.supportProjector_comp_self`: projector idempotence.
* `Papers.arxiv_2403_09378.kharshiladze_lozinski_supportProjector`: logarithmic lower bound
  `2 / π^2 * log(r - 1) - 1 / 2 ≤ ‖supportProjector A‖`.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Kharshiladze–Lozinski lower bound `\eqref{eq:lowerboundLeb}` (`main.tex:155-157`):
  `kharshiladze_lozinski_supportProjector`.
* Interpolation operators and `\eqref{eq:hybridinterp}` (`main.tex:168-270`):
  `supportProjector`, `supportProjector_apply_of_isPureSegmental`,
  `supportProjector_eq_nodal_add_segmental`, `supportProjector_nodeSupports`.
* Shrinking-segment continuity (`\label{prop:allshrinking}`, `main.tex:272-278`):
  `tendsto_vandermondeSupport`, `tendsto_vandermondeSupportReplace`,
  `tendsto_eval_lagrangeSupport`.
* Projection idempotence (`\label{prop:avgprojector}`, `main.tex:282-284`):
  `avg_supportProjector`, `supportProjector_toContinuousMapOn`,
  `supportProjector_apply_self`, `supportProjector_comp_self`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

/-- Combined nodal-segmental interpolating polynomial
`\Pi_r(\mathcal{A}) f = \sum_{i=1}^r \left(\frac{1}{|a_i|} \int_{a_i} f\right) \ell_{a_i}`. -/
def supportProjectorPoly {r : ℕ} (A : Fin r → Support)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ[X] :=
  ∑ i : Fin r, Polynomial.C ((A i).avg f) * lagrangeSupport A i

theorem supportProjectorPoly_def {r : ℕ} (A : Fin r → Support)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    supportProjectorPoly A f =
      ∑ i : Fin r, Polynomial.C ((A i).avg f) * lagrangeSupport A i := by rfl

/-- The interpolating polynomial `supportProjectorPoly A f` has degree at most `r - 1`. -/
theorem supportProjectorPoly_mem_degreeLE {r : ℕ} (A : Fin r → Support)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    supportProjectorPoly A f ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
  rw [supportProjectorPoly_def]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (lagrangeSupport_mem_degreeLE A i)

/-- Combined nodal-segmental interpolation operator
`\Pi_r(\mathcal{A}) : C([-1, 1], \mathbb{R}) \to C([-1, 1], \mathbb{R})`. -/
def supportProjector {r : ℕ} (A : Fin r → Support) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (supportProjectorPoly A f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
      map_add' := fun f g ↦ by
        ext x
        simp [supportProjectorPoly_def, (A _).avg_add, Polynomial.eval_finsetSum, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext x
        simp [supportProjectorPoly_def, (A _).avg_smul, Polynomial.eval_finsetSum, mul_assoc,
          Finset.mul_sum] }
    (∑ i : Fin r, ‖(lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖)
    fun f ↦ by
      refine ContinuousMap.norm_le _ (mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg f)) |>.mpr fun x ↦ ?_
      rw [Real.norm_eq_abs]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, supportProjectorPoly_def,
        Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      calc |∑ i : Fin r, (A i).avg f * (lagrangeSupport A i).eval x.1|
          ≤ ∑ i : Fin r, |(A i).avg f * (lagrangeSupport A i).eval x.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin r, |(A i).avg f| * |(lagrangeSupport A i).eval x.1| := by
            refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin r, ‖f‖ * ‖(lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ((A i).abs_avg_le_norm f) ?_
              (abs_nonneg _) (norm_nonneg f)
            exact ContinuousMap.norm_coe_le_norm
              ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
        _ = (∑ i : Fin r, ‖(lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) *
              ‖f‖ := by
            rw [← Finset.mul_sum, mul_comm]

theorem supportProjector_def {r : ℕ} (A : Fin r → Support)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    supportProjector A f =
      (supportProjectorPoly A f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by rfl

@[simp]
theorem supportProjector_apply {r : ℕ} (A : Fin r → Support)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : Set.Icc (-1 : ℝ) 1) :
    supportProjector A f x = ∑ i : Fin r, (A i).avg f * (lagrangeSupport A i).eval x.1 := by
  simp [supportProjector_def, supportProjectorPoly_def, Polynomial.eval_finsetSum]

/-- Pure-segmental representation
`\Pi_r(\mathcal{S}) f(x) = \sum_i (\int_{s_i} f) \widehat{\ell}_{s_i}(x)`. -/
theorem supportProjector_apply_of_isPureSegmental {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (x : Set.Icc (-1 : ℝ) 1) :
    supportProjector S f x =
      ∑ i : Fin r, (S i).rawIntegral f * (lagrangeSegment S i).eval x.1 := by
  rw [supportProjector_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangeSupport_eq_length_mul_lagrangeSegment hS hunis i, Polynomial.eval_mul,
    Polynomial.eval_C, (S i).rawIntegral_eq_length_mul_avg]
  ring

/-- Class `(A3)` hybrid decomposition of `\Pi_r(\mathcal{A}) f(x)` into nodal evaluations and
unnormalized segmental integrals. -/
theorem supportProjector_eq_nodal_add_segmental {r : ℕ} (A : Fin r → Support)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : Set.Icc (-1 : ℝ) 1) :
    let _ := Classical.decPred fun i : Fin r ↦ (A i).IsNode
    supportProjector A f x =
      (∑ i ∈ Finset.univ.filter (fun i ↦ (A i).IsNode),
        f ⟨(A i).left, (A i).left_mem_Icc⟩ * (lagrangeSupport A i).eval x.1) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (A i).IsNode),
        (A i).rawIntegral f * (((A i).length)⁻¹ * (lagrangeSupport A i).eval x.1)) := by
  classical
  rw [supportProjector_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin r ↦ (A i).IsNode)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : (A i).IsNode := (Finset.mem_filter.mp hi).2
    rw [(A i).avg_of_isNode hni f]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnot : ¬ (A i).IsNode := (Finset.mem_filter.mp hi).2
    have hsi : (A i).IsSegment := ((A i).isNode_or_isSegment).resolve_left hnot
    rw [(A i).avg_of_isSegment hsi f]
    ring

/-- On pure pairwise-distinct nodes `\xi`, `supportProjector` coincides with
`Lagrange.nodalProjector (-1) 1 ξ hξ`. -/
theorem supportProjector_nodeSupports {r : ℕ} (hr : 1 ≤ r) {ξ : Fin r → ℝ}
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective ξ) :
    let e : Fin r ≃ Fin ((r - 1) + 1) := finCongr (by omega)
    supportProjector (nodeSupports ξ hξ) =
      Lagrange.nodalProjector (-1) 1 (ξ ∘ e.symm) (fun j ↦ hξ (e.symm j)) := by
  intro e
  ext f x
  rw [supportProjector_apply, Lagrange.nodalProjector_apply]
  simp_rw [nodeSupports_apply, Support.avg_node, lagrangeSupport_nodeSupports hξ hinj]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have hbas : Lagrange.basis Finset.univ ξ (e.symm j) =
      Lagrange.basis Finset.univ (ξ ∘ e.symm) j := by
    have hinj' : Function.Injective (ξ ∘ e.symm) := hinj.comp e.symm.injective
    apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.image ξ Finset.univ)
    · have hcard : (Finset.image ξ Finset.univ).card = r := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hd1 : (Lagrange.basis Finset.univ ξ (e.symm j)).degree < r := by
        refine (Lagrange.degree_basis hinj.injOn (Finset.mem_univ _)).trans_lt ?_
        rw [Finset.card_fin]
        exact_mod_cast Nat.sub_lt hr zero_lt_one
      have hd2 : (Lagrange.basis Finset.univ (ξ ∘ e.symm) j).degree < r := by
        refine (Lagrange.degree_basis hinj'.injOn (Finset.mem_univ _)).trans_lt ?_
        rw [Finset.card_fin]
        exact_mod_cast (show (r - 1 + 1) - 1 < r by omega)
      rw [hcard]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hd1 hd2)
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      by_cases hij : i = e.symm j
      · subst hij
        rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ _)]
        simpa using (Lagrange.eval_basis_self hinj'.injOn (Finset.mem_univ j)).symm
      · have hij' : e i ≠ j := fun h ↦ hij (by rw [← h, e.symm_apply_apply])
        rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ _)]
        have heq_y : ξ i = (ξ ∘ e.symm) (e i) := by simp
        rw [heq_y, Lagrange.eval_basis_of_ne (Ne.symm hij') (Finset.mem_univ (e i))]
  rw [hbas]

/-- Continuity of `vandermondeSupport B A` with respect to support endpoints. -/
theorem tendsto_vandermondeSupport {r : ℕ} {ι : Type*} {l : Filter ι}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {An : ι → Fin r → Support} {A : Fin r → Support}
    (hleft : ∀ i, Filter.Tendsto (fun n ↦ (An n i).left) l (nhds (A i).left))
    (hright : ∀ i, Filter.Tendsto (fun n ↦ (An n i).right) l (nhds (A i).right)) :
    Filter.Tendsto (fun n ↦ vandermondeSupport B (An n)) l (nhds (vandermondeSupport B A)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [vandermondeSupport_apply]
  exact Support.tendsto_avg (hleft i) (hright i)
    ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))

/-- Continuity of `vandermondeSupportReplace B A k x` with respect to support endpoints. -/
theorem tendsto_vandermondeSupportReplace {r : ℕ} {ι : Type*} {l : Filter ι}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {An : ι → Fin r → Support} {A : Fin r → Support}
    (hleft : ∀ i, Filter.Tendsto (fun n ↦ (An n i).left) l (nhds (A i).left))
    (hright : ∀ i, Filter.Tendsto (fun n ↦ (An n i).right) l (nhds (A i).right))
    (k : Fin r) (x : ℝ) :
    Filter.Tendsto (fun n ↦ vandermondeSupportReplace B (An n) k x) l
      (nhds (vandermondeSupportReplace B A k x)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [vandermondeSupportReplace_apply]
  split_ifs
  · exact tendsto_const_nhds
  · exact Support.tendsto_avg (hleft i) (hright i)
      ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))

/-- Shrinking-segment / endpoint convergence of normalized Lagrange cardinal functions
`\lim_{n \to \infty} \ell_{a_k^{(n)}}(x) = \ell_{a_k}(x)`. -/
theorem tendsto_eval_lagrangeSupport {r : ℕ} {ι : Type*} {l : Filter ι}
    {An : ι → Fin r → Support} {A : Fin r → Support} (hA : IsUnisolvent A)
    (hleft : ∀ i, Filter.Tendsto (fun n ↦ (An n i).left) l (nhds (A i).left))
    (hright : ∀ i, Filter.Tendsto (fun n ↦ (An n i).right) l (nhds (A i).right))
    (k : Fin r) (x : ℝ) :
    Filter.Tendsto (fun n ↦ (lagrangeSupport (An n) k).eval x) l
      (nhds ((lagrangeSupport A k).eval x)) := by
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let B₀ := monomialBasis hr
  have hdet_ne : (vandermondeSupport B₀ A).det ≠ 0 :=
    (isUnisolvent_iff_det_vandermondeSupport_ne_zero B₀ A).mp hA
  simp_rw [eval_lagrangeSupport_eq_det_div B₀ _ k x]
  have hnum : Filter.Tendsto (fun n ↦ (vandermondeSupportReplace B₀ (An n) k x).det) l
      (nhds (vandermondeSupportReplace B₀ A k x).det) :=
    (continuous_id.matrix_det.tendsto _).comp
      (tendsto_vandermondeSupportReplace B₀ hleft hright k x)
  have hden : Filter.Tendsto (fun n ↦ (vandermondeSupport B₀ (An n)).det) l
      (nhds (vandermondeSupport B₀ A).det) :=
    (continuous_id.matrix_det.tendsto _).comp
      (tendsto_vandermondeSupport B₀ hleft hright)
  exact hnum.div hden hdet_ne

/-- Interpolation identity `(A i).avg (\Pi_r(\mathcal{A}) f) = (A i).avg f` for unisolvent `A`. -/
theorem avg_supportProjector {r : ℕ} {A : Fin r → Support} (hA : IsUnisolvent A)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i : Fin r) :
    (A i).avg (supportProjector A f) = (A i).avg f := by
  have hmap : supportProjector A f =
      ∑ k : Fin r, ((A k).avg f) •
        ((lagrangeSupport A k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
    ext x
    simp [supportProjector_apply]
  rw [hmap, (A i).avg_finsetSum]
  simp_rw [(A i).avg_smul, avg_lagrangeSupport hA i]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hik : i ≠ k := hki.symm
    simp [hik]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Polynomial reproduction: for `1 ≤ r` and unisolvent `A`, `\Pi_r(\mathcal{A})` acts as the
identity on `Polynomial.degreeLE ℝ (r - 1 : ℕ)`. -/
theorem supportProjector_toContinuousMapOn {r : ℕ} (_hr : 1 ≤ r) {A : Fin r → Support}
    (hA : IsUnisolvent A) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ)) :
    supportProjector A (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  have hpoly_eq : supportProjectorPoly A (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = p := by
    have hdiff_mem :
        supportProjectorPoly A (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) - p ∈
          Polynomial.degreeLE ℝ (r - 1 : ℕ) :=
      Submodule.sub_mem _ (supportProjectorPoly_mem_degreeLE A _) hp
    have hdiff_zero :
        supportProjectorPoly A (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) - p = 0 := by
      refine (isUnisolvent_iff A).mp hA _ hdiff_mem fun i ↦ ?_
      have hsub_cm :
          (supportProjectorPoly A (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) - p).toContinuousMapOn
            (Set.Icc (-1 : ℝ) 1) =
          supportProjector A (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) -
             p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
        ext x
        simp [supportProjector_def]
      rw [hsub_cm, (A i).avg_sub, avg_supportProjector hA, sub_self]
    exact sub_eq_zero.mp hdiff_zero
  rw [supportProjector_def, hpoly_eq]

/-- Projector idempotence `\Pi_r(\mathcal{A})(\Pi_r(\mathcal{A}) f) = \Pi_r(\mathcal{A}) f`. -/
theorem supportProjector_apply_self {r : ℕ} {A : Fin r → Support} (hA : IsUnisolvent A)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    supportProjector A (supportProjector A f) = supportProjector A f := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · ext x
    simp
  · rw [supportProjector_def A f]
    exact supportProjector_toContinuousMapOn hr_pos hA (supportProjectorPoly_mem_degreeLE A f)

/-- Operator-level idempotence
`\Pi_r(\mathcal{A}) \circ \Pi_r(\mathcal{A}) = \Pi_r(\mathcal{A})`. -/
theorem supportProjector_comp_self {r : ℕ} {A : Fin r → Support} (hA : IsUnisolvent A) :
    (supportProjector A).comp (supportProjector A) = supportProjector A := by
  ext f x
  exact congrArg (fun g ↦ g x) (supportProjector_apply_self hA f)

/-- Kharshiladze–Lozinski operator-norm lower bound `\eqref{eq:lowerboundLeb}`: for `2 ≤ r` and
any unisolvent support family `A : Fin r → Support`,
`2 / π^2 * log(r - 1) - 1 / 2 ≤ ‖supportProjector A‖`. -/
theorem kharshiladze_lozinski_supportProjector {r : ℕ} (hr : 2 ≤ r) {A : Fin r → Support}
    (hA : IsUnisolvent A) :
    2 / Real.pi ^ 2 * Real.log ((r : ℝ) - 1) - 1 / 2 ≤ ‖supportProjector A‖ := by
  have hr1 : 1 ≤ r := by omega
  have hkl := Approximation.kharshiladze_lozinski_Icc_neg_one_one (r - 1) (supportProjector A)
    (fun f ↦ ⟨supportProjectorPoly A f, supportProjectorPoly_mem_degreeLE A f,
      supportProjector_def A f⟩)
    (fun p hp ↦ supportProjector_toContinuousMapOn hr1 hA hp)
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simp [Nat.cast_sub hr1]
  rwa [hcast] at hkl

end Papers.arxiv_2403_09378
