module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2402_06744.KuramotoLandscape
public import Papers.arxiv_2402_06744.RandomGeometricGraph

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Sampled, Prefix, and Poissonized Kuramoto Energies and De-Poissonization

Sampled, prefix, and Poissonized Kuramoto energy carriers on circle random geometric graphs,
sample-energy expectation, exact single-vertex neighbor-sum decomposition, global circle-Lipschitz
cosine bounds, and finite-`n` / asymptotic de-Poissonization in `L^1` and in probability for
De Vita, Fernández Bonder, and Groisman, *The energy landscape of the Kuramoto model in random
geometric graphs in a circle* (`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

- `sampledPhaseVec`, `sampledPhaseVec_def`, `sampledPhaseVec_apply`,
  `measurable_sampledPhaseVec_of_measurable`, `measurable_sampledPhaseVec`.
- `edgeTerm`, `edgeTerm_def`, `edgeTerm_symm`, `edgeTerm_nonneg`, `edgeTerm_le_two`,
  `measurable_edgeTerm_comp`.
- `sampleKuramotoEnergy`, `sampleKuramotoEnergy_def`, `measurable_sampleKuramotoEnergy`,
  `integrable_sampleKuramotoEnergy`, `integral_sampleKuramotoEnergy`,
  `sampleKuramotoEnergy_comp_equiv`, `sampleKuramotoEnergy_sortedCircleSample`.
- `prefixKuramotoEnergy`, `prefixKuramotoEnergy_def`, `prefixKuramotoEnergy_self`,
  `measurable_prefixKuramotoEnergy`.
- `PoissonCircleSpace`, `poissonProcessMeasure`, `poissonProcessMeasure_def`,
  `instIsProbabilityMeasurePoissonProcessMeasure`, `poissonKuramotoEnergy`,
  `poissonKuramotoEnergy_def`, `measurable_poissonKuramotoEnergy`, `poissonVertexSum`,
  `poissonVertexSum_def`, `poissonKuramotoEnergy_eq_half_sum_poissonVertexSum`.
- `derivSqSup`, `derivSqSup_def`, `one_sub_cos_le_sq_div_two`,
  `sq_div_two_sub_one_add_cos_le_pow_four`, `abs_sub_le_sqrt_derivSqSup_mul`,
  `one_sub_cos_sub_angleRep_le`, `integral_edgeTerm_right_le`, `integral_edgeTerm_prod_le`,
  `integral_sq_edgeTerm_prod_le`,
  `integral_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy_le`,
  `tendsto_integral_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy`,
  `tendsto_measureReal_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy`.

## Source correspondence

- `main_arxiv.tex`, lines 267, 375–416, 475–482.

## Formalization Notes

- Line 481 omits the unordered-edge factor `1 / 2` when expressing `\mathsf E(u)` in terms of
  `\label{Zin}`: since `\mathsf E(u)` carries prefactor `\frac{\pi}{2 n^2 \varepsilon_n^3}` while
  `Z_i^n` carries `\frac{\pi}{n \varepsilon_n^3}`, the exact identity is
  `\mathsf E(u) = \frac{1}{2n} \sum_{i=0}^{\mathsf N - 1} Z_i^n`
  (`poissonKuramotoEnergy_eq_half_sum_poissonVertexSum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset ODE
open scoped ENNReal NNReal Topology ProbabilityTheory


/-- Sampled phase vector `(u (angleRep (ω 0)), …, u (angleRep (ω (n - 1))))` in
`EuclideanSpace ℝ (Fin n)`. -/
def sampledPhaseVec {n : ℕ} (u : ℝ → ℝ) (ω : Fin n → AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u (angleRep (ω i))

/-- Definitional unfolding of `sampledPhaseVec`. -/
theorem sampledPhaseVec_def {n : ℕ} (u : ℝ → ℝ) (ω : Fin n → AddCircle (2 * Real.pi)) :
    sampledPhaseVec u ω = WithLp.toLp 2 fun i ↦ u (angleRep (ω i)) := by rfl

@[simp, grind =]
theorem sampledPhaseVec_apply {n : ℕ} (u : ℝ → ℝ) (ω : Fin n → AddCircle (2 * Real.pi))
    (i : Fin n) : sampledPhaseVec u ω i = u (angleRep (ω i)) := by rfl

/-- Measurability of `sampledPhaseVec u` when `u : ℝ → ℝ` is Borel-measurable. -/
@[fun_prop]
theorem measurable_sampledPhaseVec_of_measurable {n : ℕ} {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (sampledPhaseVec u :
      (Fin n → AddCircle (2 * Real.pi)) → EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp <|
    measurable_pi_iff.mpr fun i ↦
      hu.comp (measurable_angleRep.comp (measurable_pi_apply i))

/-- Measurability of `sampledPhaseVec u` when `u` is continuous on `[0, 2 * π]`. -/
theorem measurable_sampledPhaseVec {n : ℕ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    Measurable (sampledPhaseVec u :
      (Fin n → AddCircle (2 * Real.pi)) → EuclideanSpace ℝ (Fin n)) := by
  let g : AddCircle (2 * Real.pi) → Set.Icc (0 : ℝ) (2 * Real.pi) :=
    fun x ↦ ⟨angleRep x, Set.Ico_subset_Icc_self (angleRep_mem_Ico x)⟩
  have hm := (continuousOn_iff_continuous_domRestrict.mp hu).measurable.comp
    (Measurable.subtype_mk measurable_angleRep : Measurable g)
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp <|
    measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)



local notation "Circle2Pi" => AddCircle (2 * Real.pi)

private lemma measurable_comp_angleRep {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    Measurable (fun x : Circle2Pi ↦ u (angleRep x)) := by
  let g : Circle2Pi → Set.Icc (0 : ℝ) (2 * Real.pi) :=
    fun x ↦ ⟨angleRep x, Set.Ico_subset_Icc_self (angleRep_mem_Ico x)⟩
  exact (continuousOn_iff_continuous_domRestrict.mp hu).measurable.comp
    (Measurable.subtype_mk measurable_angleRep : Measurable g)

/-- Single-edge circle Kuramoto interaction term `(1 - cos (u (angleRep y) - u (angleRep x)))`
on `{dist x y < r}` and `0` otherwise. -/
def edgeTerm (r : ℝ) (u : ℝ → ℝ) (x y : Circle2Pi) : ℝ :=
  @ite ℝ (dist x y < r) (Classical.propDecidable _)
    (1 - Real.cos (u (angleRep y) - u (angleRep x))) 0

/-- Definitional unfolding of `edgeTerm`. -/
theorem edgeTerm_def (r : ℝ) (u : ℝ → ℝ) (x y : Circle2Pi) :
    edgeTerm r u x y =
      @ite ℝ (dist x y < r) (Classical.propDecidable _)
        (1 - Real.cos (u (angleRep y) - u (angleRep x))) 0 := by rfl

/-- Symmetry of `edgeTerm` in its two circle arguments. -/
theorem edgeTerm_symm (r : ℝ) (u : ℝ → ℝ) (x y : Circle2Pi) :
    edgeTerm r u x y = edgeTerm r u y x := by
  dsimp only [edgeTerm]
  rw [dist_comm, show u (angleRep x) - u (angleRep y) =
    -(u (angleRep y) - u (angleRep x)) by ring, Real.cos_neg]

/-- Nonnegativity of `edgeTerm`. -/
theorem edgeTerm_nonneg (r : ℝ) (u : ℝ → ℝ) (x y : Circle2Pi) : 0 ≤ edgeTerm r u x y := by
  dsimp only [edgeTerm]; split_ifs
  · linarith [Real.cos_le_one (u (angleRep y) - u (angleRep x))]
  · exact le_rfl

/-- Uniform upper bound `edgeTerm r u x y ≤ 2`. -/
theorem edgeTerm_le_two (r : ℝ) (u : ℝ → ℝ) (x y : Circle2Pi) : edgeTerm r u x y ≤ 2 := by
  dsimp only [edgeTerm]; split_ifs
  · linarith [Real.neg_one_le_cos (u (angleRep y) - u (angleRep x))]
  · norm_num

/-- Measurability of `edgeTerm` composed with measurable circle-valued maps. -/
theorem measurable_edgeTerm_comp {α : Type*} [MeasurableSpace α] (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) {f g : α → Circle2Pi}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ edgeTerm r u (f a) (g a)) := by
  classical
  have hm_u := measurable_comp_angleRep hu
  exact Measurable.ite (measurableSet_lt (hf.dist hg) measurable_const)
    (measurable_const.sub (Real.continuous_cos.measurable.comp ((hm_u.comp hg).sub (hm_u.comp hf))))
    measurable_const

/-- Sampled Kuramoto energy of `u : ℝ → ℝ` on the open-ball geometric graph of
`ω : Fin n → AddCircle (2 * Real.pi)` at radius `r` and coupling scale `kuramotoScale n r`. -/
def sampleKuramotoEnergy (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (ω : Fin n → Circle2Pi) : ℝ :=
  kuramotoEnergy (openGeometricGraph ω r)
    (kuramotoScale n r) (sampledPhaseVec u ω)

/-- Definitional unfolding of `sampleKuramotoEnergy`. -/
theorem sampleKuramotoEnergy_def (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (ω : Fin n → Circle2Pi) :
    sampleKuramotoEnergy n r u ω =
      kuramotoEnergy (openGeometricGraph ω r)
        (kuramotoScale n r) (sampledPhaseVec u ω) := by rfl

@[simp, grind =]
theorem sampleKuramotoEnergy_zero_left (r : ℝ) (u : ℝ → ℝ) (ω : Fin 0 → Circle2Pi) :
    sampleKuramotoEnergy 0 r u ω = 0 := by simp [sampleKuramotoEnergy_def, kuramotoEnergy_def]

/-- `sampleKuramotoEnergy n r u ω` is nonnegative whenever `0 ≤ r`. -/
theorem sampleKuramotoEnergy_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (u : ℝ → ℝ)
    (ω : Fin n → Circle2Pi) : 0 ≤ sampleKuramotoEnergy n r u ω :=
  kuramotoEnergy_nonneg _ (kuramotoScale_nonneg n hr) _

private lemma sampleKuramotoEnergy_eq_sum_edgeTerm (n : ℕ) (r : ℝ) (u : ℝ → ℝ)
    (ω : Fin n → Circle2Pi) :
    sampleKuramotoEnergy n r u ω =
      (kuramotoScale n r / 2) *
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then edgeTerm r u (ω i) (ω j) else 0 := by
  classical
  rw [sampleKuramotoEnergy_def, kuramotoEnergy_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j <;>
      simp [openGeometricGraph_adj, hij, edgeTerm, sampledPhaseVec_apply]

/-- Measurability of `sampleKuramotoEnergy n r u` when `u` is continuous on `[0, 2 * π]`. -/
theorem measurable_sampleKuramotoEnergy (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    Measurable (sampleKuramotoEnergy n r u) := by
  rw [funext (sampleKuramotoEnergy_eq_sum_edgeTerm n r u)]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ ?_)
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    exact measurable_edgeTerm_comp r hu (measurable_pi_apply i) (measurable_pi_apply j)

private lemma integrable_ite_edgeTerm_circleSampleMeasure (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) (i j : Fin n) :
    Integrable (fun ω : Fin n → Circle2Pi ↦
      if i ≠ j then edgeTerm r u (ω i) (ω j) else 0) (circleSampleMeasure n) := by
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    exact (integrable_const (2 : ℝ)).mono'
      (measurable_edgeTerm_comp r hu (measurable_pi_apply i)
        (measurable_pi_apply j)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (edgeTerm_nonneg r u _ _)]; exact edgeTerm_le_two r u _ _)

/-- `sampleKuramotoEnergy n r u` is integrable under `circleSampleMeasure n` when `u` is continuous
on `[0, 2 * π]`. -/
theorem integrable_sampleKuramotoEnergy (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    Integrable (sampleKuramotoEnergy n r u) (circleSampleMeasure n) := by
  rw [funext (sampleKuramotoEnergy_eq_sum_edgeTerm n r u)]
  exact (integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦
      integrable_ite_edgeTerm_circleSampleMeasure n r hu i j).const_mul _

/-- Exact expectation of `sampleKuramotoEnergy n r u` under `circleSampleMeasure n` in terms of the
double Haar integral of the single-edge interaction kernel. -/
theorem integral_sampleKuramotoEnergy (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    ∫ ω, sampleKuramotoEnergy n r u ω ∂circleSampleMeasure n =
      (kuramotoScale n r / 2) * ((n : ℝ) * ((n : ℝ) - 1)) *
        ∫ q : Circle2Pi × Circle2Pi,
          (if dist q.1 q.2 < r then
            1 - Real.cos (u (angleRep q.2) - u (angleRep q.1))
          else 0) ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  let I_pair : ℝ := ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
    ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)
  change _ = (kuramotoScale n r / 2) * ((n : ℝ) * ((n : ℝ) - 1)) * I_pair
  have hm_et := measurable_edgeTerm_comp r hu measurable_fst measurable_snd
  have hpair : ∀ {i j : Fin n}, i ≠ j →
      ∫ ω, edgeTerm r u (ω i) (ω j) ∂circleSampleMeasure n = I_pair := fun {i j} hij ↦ by
    have hmp : MeasurePreserving (fun ω : Fin n → Circle2Pi ↦ (ω i, ω j)) (circleSampleMeasure n)
        ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) := by
      rw [circleSampleMeasure_def, uniformSampleMeasure_def]
      exact TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ AddCircle.haarAddCircle) hij
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hm_et.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])
  simp_rw [sampleKuramotoEnergy_eq_sum_edgeTerm]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_ite_edgeTerm_circleSampleMeasure n r hu i j]
  have hrow : ∀ i : Fin n, (∫ ω, (∑ j : Fin n, if i ≠ j then edgeTerm r u (ω i) (ω j) else 0)
      ∂circleSampleMeasure n) = ((n : ℝ) - 1) * I_pair := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ integrable_ite_edgeTerm_circleSampleMeasure n r hu i j,
      ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, integral_zero, add_zero]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [hij, not_false_eq_true, ↓reduceIte]; exact hpair hij]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_of_lt i.isLt), Nat.cast_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `sampleKuramotoEnergy` is invariant under permuting the sample indices by `τ : Equiv.Perm`. -/
theorem sampleKuramotoEnergy_comp_equiv (n : ℕ) (r : ℝ) (u : ℝ → ℝ)
    (ω : Fin n → Circle2Pi) (τ : Equiv.Perm (Fin n)) :
    sampleKuramotoEnergy n r u (ω ∘ τ) = sampleKuramotoEnergy n r u ω := by
  rw [sampleKuramotoEnergy_eq_sum_edgeTerm, sampleKuramotoEnergy_eq_sum_edgeTerm]; congr 1
  exact Fintype.sum_equiv τ _ _ fun i ↦ Fintype.sum_equiv τ _ _ fun j ↦ by simp [τ.injective.ne_iff]

/-- Counterclockwise sorting preserves `sampleKuramotoEnergy`. -/
@[simp, grind =]
theorem sampleKuramotoEnergy_sortedCircleSample (n : ℕ) (r : ℝ) (u : ℝ → ℝ)
    (ω : Fin n → Circle2Pi) :
    sampleKuramotoEnergy n r u (sortedCircleSample ω) = sampleKuramotoEnergy n r u ω := by
  rw [sortedCircleSample_def]; exact sampleKuramotoEnergy_comp_equiv n r u ω (circleSortPerm ω)

/-- Prefix Kuramoto energy on the first `k` vertices of an infinite sequence
`x : ℕ → AddCircle (2 * Real.pi)`, normalized by the `n`-particle scale `kuramotoScale n r`. -/
def prefixKuramotoEnergy (n k : ℕ) (r : ℝ) (u : ℝ → ℝ) (x : ℕ → Circle2Pi) : ℝ :=
  kuramotoEnergy (openGeometricGraph (fun i : Fin k ↦ x i.val) r)
    (kuramotoScale n r) (sampledPhaseVec u (fun i : Fin k ↦ x i.val))

/-- Definitional unfolding of `prefixKuramotoEnergy`. -/
theorem prefixKuramotoEnergy_def (n k : ℕ) (r : ℝ) (u : ℝ → ℝ) (x : ℕ → Circle2Pi) :
    prefixKuramotoEnergy n k r u x =
      kuramotoEnergy (openGeometricGraph (fun i : Fin k ↦ x i.val) r)
        (kuramotoScale n r) (sampledPhaseVec u (fun i : Fin k ↦ x i.val)) := by rfl

@[simp, grind =]
theorem prefixKuramotoEnergy_zero_right (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (x : ℕ → Circle2Pi) :
    prefixKuramotoEnergy n 0 r u x = 0 := by simp [prefixKuramotoEnergy_def, kuramotoEnergy_def]

/-- At `k = n`, `prefixKuramotoEnergy n n r u x` coincides with `sampleKuramotoEnergy` on the
first `n` coordinates of `x`. -/
@[simp, grind =]
theorem prefixKuramotoEnergy_self (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (x : ℕ → Circle2Pi) :
    prefixKuramotoEnergy n n r u x = sampleKuramotoEnergy n r u (fun i : Fin n ↦ x i.val) := by rfl

private lemma prefixKuramotoEnergy_eq_sum_range (n k : ℕ) (r : ℝ) (u : ℝ → ℝ) (x : ℕ → Circle2Pi) :
    prefixKuramotoEnergy n k r u x =
      (kuramotoScale n r / 2) *
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          if i ≠ j then edgeTerm r u (x i) (x j) else 0 := by
  classical
  rw [prefixKuramotoEnergy_def, kuramotoEnergy_def]; congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [openGeometricGraph_adj, hij, Fin.val_ne_of_ne hij, edgeTerm,
        sampledPhaseVec_apply]

/-- Measurability of `prefixKuramotoEnergy n k r u` when `u` is continuous on `[0, 2 * π]`. -/
theorem measurable_prefixKuramotoEnergy (n k : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    Measurable (prefixKuramotoEnergy n k r u) := by
  rw [funext (prefixKuramotoEnergy_eq_sum_range n k r u)]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ ?_)
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    exact measurable_edgeTerm_comp r hu (measurable_pi_apply i) (measurable_pi_apply j)

/-- Sample space coupling a primary Poisson count and i.i.d. uniform circle sequence with a
countable family of independent fallback Poisson-circle copies. -/
abbrev PoissonCircleSpace : Type :=
  (ℕ × (ℕ → Circle2Pi)) × (ℕ → ℕ × (ℕ → Circle2Pi))

/-- Probability law on `PoissonCircleSpace` at Poisson intensity `n : ℕ`, pairing
`(poissonMeasure n).prod infiniteCircleMeasure` with independent fallback copies of the same law. -/
def poissonProcessMeasure (n : ℕ) : Measure PoissonCircleSpace :=
  ((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ (poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure)

/-- Definitional unfolding of `poissonProcessMeasure`. -/
theorem poissonProcessMeasure_def (n : ℕ) :
    poissonProcessMeasure n =
      ((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure).prod
        (Measure.infinitePi fun _ : ℕ ↦
          (poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure) := by rfl

/-- `poissonProcessMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasurePoissonProcessMeasure (n : ℕ) :
    IsProbabilityMeasure (poissonProcessMeasure n) := by
  rw [poissonProcessMeasure_def]; infer_instance

/-- Poissonized Kuramoto energy evaluating `prefixKuramotoEnergy` on the primary Poisson vertex set
of size `p.1.1`. -/
def poissonKuramotoEnergy (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (p : PoissonCircleSpace) : ℝ :=
  prefixKuramotoEnergy n p.1.1 r u p.1.2

/-- Definitional unfolding of `poissonKuramotoEnergy`. -/
theorem poissonKuramotoEnergy_def (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (p : PoissonCircleSpace) :
    poissonKuramotoEnergy n r u p = prefixKuramotoEnergy n p.1.1 r u p.1.2 := by rfl

@[simp, grind =]
theorem poissonKuramotoEnergy_zero_left (r : ℝ) (u : ℝ → ℝ) (p : PoissonCircleSpace) :
    poissonKuramotoEnergy 0 r u p = 0 := by
  simp [poissonKuramotoEnergy_def, prefixKuramotoEnergy_def, kuramotoScale_def]

/-- Measurability of `poissonKuramotoEnergy n r u` when `u` is continuous on `[0, 2 * π]`. -/
theorem measurable_poissonKuramotoEnergy (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    Measurable (poissonKuramotoEnergy n r u) := by
  have hm : Measurable (fun q : ℕ × (ℕ → Circle2Pi) ↦ prefixKuramotoEnergy n q.1 r u q.2) :=
    measurable_from_prod_countable_right fun k ↦ measurable_prefixKuramotoEnergy n k r hu
  exact hm.comp measurable_fst

/-- Rescaled single-vertex neighbor sum on `PoissonCircleSpace`, using the primary Poisson process
when `i < p.1.1` and the `i`-th independent fallback copy `p.2 i` when `p.1.1 ≤ i`. -/
def poissonVertexSum (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (i : ℕ) (p : PoissonCircleSpace) : ℝ :=
  if i < p.1.1 then
    (Real.pi / ((n : ℝ) * r ^ 3)) *
      ∑ j ∈ (Finset.range p.1.1).erase i,
        @ite ℝ (dist (p.1.2 i) (p.1.2 j) < r) (Classical.propDecidable _)
          (1 - Real.cos (u (angleRep (p.1.2 j)) - u (angleRep (p.1.2 i)))) 0
  else
    (Real.pi / ((n : ℝ) * r ^ 3)) *
      ∑ m ∈ Finset.range (p.2 i).1,
        @ite ℝ (dist ((p.2 i).2 0) ((p.2 i).2 (m + 1)) < r) (Classical.propDecidable _)
          (1 - Real.cos
            (u (angleRep ((p.2 i).2 (m + 1))) -
              u (angleRep ((p.2 i).2 0)))) 0

/-- Definitional unfolding of `poissonVertexSum`. -/
theorem poissonVertexSum_def (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (i : ℕ) (p : PoissonCircleSpace) :
    poissonVertexSum n r u i p =
      if i < p.1.1 then
        (Real.pi / ((n : ℝ) * r ^ 3)) *
          ∑ j ∈ (Finset.range p.1.1).erase i,
            @ite ℝ (dist (p.1.2 i) (p.1.2 j) < r) (Classical.propDecidable _)
              (1 - Real.cos
                (u (angleRep (p.1.2 j)) - u (angleRep (p.1.2 i)))) 0
      else
        (Real.pi / ((n : ℝ) * r ^ 3)) *
          ∑ m ∈ Finset.range (p.2 i).1,
            @ite ℝ (dist ((p.2 i).2 0) ((p.2 i).2 (m + 1)) < r) (Classical.propDecidable _)
              (1 - Real.cos
                (u (angleRep ((p.2 i).2 (m + 1))) -
                  u (angleRep ((p.2 i).2 0)))) 0 := by rfl

@[simp, grind =]
theorem poissonVertexSum_zero_left (r : ℝ) (u : ℝ → ℝ) (i : ℕ) (p : PoissonCircleSpace) :
    poissonVertexSum 0 r u i p = 0 := by simp [poissonVertexSum_def]

/-- Evaluation of `poissonVertexSum` in the active regime `i < p.1.1`. -/
theorem poissonVertexSum_of_lt (n : ℕ) (r : ℝ) (u : ℝ → ℝ) {i : ℕ} {p : PoissonCircleSpace}
    (hi : i < p.1.1) :
    poissonVertexSum n r u i p =
      (Real.pi / ((n : ℝ) * r ^ 3)) *
        ∑ j ∈ (Finset.range p.1.1).erase i,
          @ite ℝ (dist (p.1.2 i) (p.1.2 j) < r) (Classical.propDecidable _)
            (1 - Real.cos
              (u (angleRep (p.1.2 j)) - u (angleRep (p.1.2 i)))) 0 := by
  rw [poissonVertexSum_def]; simp [hi]

/-- Evaluation of `poissonVertexSum` in the fallback regime `p.1.1 ≤ i`. -/
theorem poissonVertexSum_of_le (n : ℕ) (r : ℝ) (u : ℝ → ℝ) {i : ℕ} {p : PoissonCircleSpace}
    (hi : p.1.1 ≤ i) :
    poissonVertexSum n r u i p =
      (Real.pi / ((n : ℝ) * r ^ 3)) *
        ∑ m ∈ Finset.range (p.2 i).1,
          @ite ℝ (dist ((p.2 i).2 0) ((p.2 i).2 (m + 1)) < r) (Classical.propDecidable _)
            (1 - Real.cos
              (u (angleRep ((p.2 i).2 (m + 1))) -
                u (angleRep ((p.2 i).2 0)))) 0 := by
  rw [poissonVertexSum_def]; simp [not_lt.mpr hi]

/-- **Exact decomposition of the Poissonized Kuramoto energy into single-vertex sums**: for `n ≠ 0`,
`poissonKuramotoEnergy n r u p` equals `(1 / (2 * n))` times the sum of `poissonVertexSum` over
`i ∈ Finset.range p.1.1`. -/
theorem poissonKuramotoEnergy_eq_half_sum_poissonVertexSum {n : ℕ} (hn : n ≠ 0) (r : ℝ)
    (u : ℝ → ℝ) (p : PoissonCircleSpace) :
    poissonKuramotoEnergy n r u p =
      (1 / (2 * (n : ℝ))) * ∑ i ∈ Finset.range p.1.1, poissonVertexSum n r u i p := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [poissonKuramotoEnergy_def, prefixKuramotoEnergy_eq_sum_range, kuramotoScale_def]
  have hact : ∑ i ∈ Finset.range p.1.1, poissonVertexSum n r u i p =
      (Real.pi / ((n : ℝ) * r ^ 3)) * ∑ i ∈ Finset.range p.1.1,
        ∑ j ∈ (Finset.range p.1.1).erase i, edgeTerm r u (p.1.2 i) (p.1.2 j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [poissonVertexSum_of_lt n r u (Finset.mem_range.mp hi)]; rfl
  have hpref : Real.pi / ((n : ℝ) ^ 2 * r ^ 3) / 2 =
      1 / (2 * (n : ℝ)) * (Real.pi / ((n : ℝ) * r ^ 3)) := by
    by_cases hr : r = 0 <;> [simp [hr]; field_simp [hnR, hr]]
  rw [hact, ← mul_assoc, hpref]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_erase_add (Finset.range p.1.1) _ hi]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]

/-! ### 2. Global circle-Lipschitz cosine bound, de-Poissonization, and continuum kernel limit -/

/-- Supremum of `(derivWithin u (Set.Icc 0 (2 * π)) t) ^ 2` over `t ∈ [0, 2 * π]`. -/
def derivSqSup (u : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ (derivWithin u (Set.Icc 0 (2 * Real.pi)) t) ^ 2) '' Set.Icc 0 (2 * Real.pi))

/-- Definitional unfolding of `derivSqSup`. -/
theorem derivSqSup_def (u : ℝ → ℝ) :
    derivSqSup u =
      sSup ((fun t ↦ (derivWithin u (Set.Icc 0 (2 * Real.pi)) t) ^ 2) ''
        Set.Icc 0 (2 * Real.pi)) := by rfl

/-- `derivSqSup u` is nonnegative when `u` is `C^1` on `[0, 2 * π]`. -/
theorem derivSqSup_nonneg {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi))) :
    0 ≤ derivSqSup u := by
  have hcont := (hu.continuousOn_derivWithin (uniqueDiffOn_Icc Real.two_pi_pos) le_rfl).pow 2
  exact (sq_nonneg (derivWithin u (Set.Icc 0 (2 * Real.pi)) 0)).trans <|
    le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      (Set.mem_image_of_mem _ ⟨le_rfl, Real.two_pi_pos.le⟩)

@[simp]
theorem derivSqSup_const (c : ℝ) : derivSqSup (fun _ ↦ c) = 0 := by
  rw [derivSqSup_def]
  have himg : ((fun t ↦ (derivWithin (fun _ : ℝ ↦ c) (Set.Icc 0 (2 * Real.pi)) t) ^ 2) ''
      Set.Icc 0 (2 * Real.pi)) = {0} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨t, _, rfl⟩; simp, fun hy ↦ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by simp [hy]⟩⟩
  rw [himg, csSup_singleton]

/-- For a linear function `x ↦ a * x`, `derivSqSup` equals `a ^ 2`. -/
@[simp]
theorem derivSqSup_mul_id (a : ℝ) : derivSqSup (fun x : ℝ ↦ a * x) = a ^ 2 := by
  rw [derivSqSup_def]
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      derivWithin (fun x : ℝ ↦ a * x) (Set.Icc 0 (2 * Real.pi)) t = a := fun t ht ↦ by
    simpa using (((hasDerivAt_id t).const_mul a).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc Real.two_pi_pos t ht)
  have himg : ((fun t ↦ (derivWithin (fun x : ℝ ↦ a * x) (Set.Icc 0 (2 * Real.pi)) t) ^ 2) ''
      Set.Icc 0 (2 * Real.pi)) = {a ^ 2} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨t, ht, rfl⟩; rw [hd t ht],
      fun hy ↦ ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by rw [hy, hd 0 ⟨le_rfl, Real.two_pi_pos.le⟩]⟩⟩
  rw [himg, csSup_singleton]

/-- Elementary quadratic upper bound `1 - cos θ ≤ θ ^ 2 / 2`. -/
theorem one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h2 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith [Real.sin_sq (θ / 2)]

/-- Quartic Taylor remainder bound `θ ^ 2 / 2 - (1 - cos θ) ≤ θ ^ 4 / 8`. -/
theorem sq_div_two_sub_one_add_cos_le_pow_four (θ : ℝ) :
    θ ^ 2 / 2 - (1 - Real.cos θ) ≤ θ ^ 4 / 8 := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 3 / 2 - (t - Real.sin t)
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (3 * t ^ 2 / 2 - (1 - Real.cos t)) t := fun t ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 2) (3 * t ^ 2 / 2) t := by
      simpa using (hasDerivAt_pow 3 t).div_const 2
    exact hp.sub ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
    (fun t ↦ (hφ_d t).differentiableAt) fun t ↦ by
      rw [(hφ_d t).deriv]; linarith [one_sub_cos_le_sq_div_two t, sq_nonneg t]
  let s : ℝ := |θ / 2|
  have h0 : 0 ≤ φ s := by simpa [φ] using hφ_mono (abs_nonneg (θ / 2))
  have habs_sin : |Real.sin s| = |Real.sin (θ / 2)| := by
    dsimp only [s]
    rcases le_or_gt 0 (θ / 2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.sin_neg, abs_neg]
  have hsin_le : s - |Real.sin (θ / 2)| ≤ s ^ 3 / 2 := by
    have hle := le_abs_self (Real.sin s); rw [habs_sin] at hle; dsimp only [φ] at h0; linarith
  have hsum_le : s + |Real.sin (θ / 2)| ≤ 2 * s := by linarith [Real.abs_sin_le_abs (x := θ / 2)]
  have hprod : s ^ 2 - Real.sin (θ / 2) ^ 2 ≤ s ^ 4 := by
    calc s ^ 2 - Real.sin (θ / 2) ^ 2
        = (s - |Real.sin (θ / 2)|) * (s + |Real.sin (θ / 2)|) := by
          rw [← sq_abs (Real.sin (θ / 2))]; ring
      _ ≤ (s ^ 3 / 2) * (2 * s) :=
          mul_le_mul hsin_le hsum_le (by positivity) (by dsimp only [s]; positivity)
      _ = s ^ 4 := by ring
  have hs_sq : s ^ 2 = (θ / 2) ^ 2 := sq_abs (θ / 2)
  have hs4 : s ^ 4 = (θ / 2) ^ 4 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = (θ / 2) ^ 4 := by rw [hs_sq]; ring
  have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
  linarith [Real.sin_sq (θ / 2)]

/-- Mean-value Lipschitz bound on `[0, 2 * π]` in terms of `√(derivSqSup u)`. -/
theorem abs_sub_le_sqrt_derivSqSup_mul {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi)) (hb : b ∈ Set.Icc 0 (2 * Real.pi)) :
    |u b - u a| ≤ Real.sqrt (derivSqSup u) * |b - a| := by
  let I := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hbdd := (isCompact_Icc.image_of_continuousOn
    ((hu.continuousOn_derivWithin (uniqueDiffOn_Icc Real.two_pi_pos) le_rfl).pow 2)).bddAbove
  have hd : ∀ t ∈ I, HasDerivWithinAt u (derivWithin u I t) I t :=
    fun t ht ↦ (hu.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hbound : ∀ t ∈ I, ‖derivWithin u I t‖ ≤ Real.sqrt (derivSqSup u) := fun t ht ↦ by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_csSup hbdd (Set.mem_image_of_mem _ ht))
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc _ _) ha hb

/-- **Global circle-Lipschitz cosine bound**: if `u` is `C^1` on `[0, 2 * π]` and satisfies
`Circle.exp (u (2 * π)) = Circle.exp (u 0)`, then for all `x, y : AddCircle (2 * Real.pi)`,
`1 - cos (u (angleRep y) - u (angleRep x)) ≤ (1 / 2) * derivSqSup u * dist x y ^ 2`. -/
theorem one_sub_cos_sub_angleRep_le {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) (x y : Circle2Pi) :
    1 - Real.cos (u (angleRep y) - u (angleRep x)) ≤
      (1 / 2) * derivSqSup u * dist x y ^ 2 := by
  let I := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hL_sq : Real.sqrt (derivSqSup u) ^ 2 = derivSqSup u := Real.sq_sqrt (derivSqSup_nonneg hu)
  suffices hmain : ∀ x' y' : Circle2Pi, angleRep x' ≤ angleRep y' →
      1 - Real.cos (u (angleRep y') - u (angleRep x')) ≤
        (1 / 2) * derivSqSup u * dist x' y' ^ 2 by
    rcases le_total (angleRep x) (angleRep y) with hxy | hyx
    · exact hmain x y hxy
    · have hswap := hmain y x hyx
      rwa [dist_comm y x, show u (angleRep x) - u (angleRep y) =
        -(u (angleRep y) - u (angleRep x)) by ring, Real.cos_neg] at hswap
  intro x' y' hle
  set a := angleRep x'; set b := angleRep y'
  have ha_Ico := angleRep_mem_Ico x'; have hb_Ico := angleRep_mem_Ico y'
  have ha_I : a ∈ I := Set.Ico_subset_Icc_self ha_Ico
  have hb_I : b ∈ I := Set.Ico_subset_Icc_self hb_Ico
  by_cases hpi : b - a ≤ Real.pi
  · have hdist : dist x' y' = b - a := by
      rw [dist_comm, dist_eq_norm, show y' - x' = ((b - a : ℝ) : Circle2Pi) by
        rw [← coe_angleRep x', ← coe_angleRep y', ← QuotientAddGroup.mk_sub],
        (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
      · exact abs_of_nonneg (sub_nonneg.mpr hle)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos Real.two_pi_pos]; linarith
    have hmvt := abs_sub_le_sqrt_derivSqSup_mul hu ha_I hb_I
    rw [abs_of_nonneg (sub_nonneg.mpr hle), ← hdist] at hmvt
    have hsq : (u b - u a) ^ 2 ≤ derivSqSup u * dist x' y' ^ 2 := by
      calc (u b - u a) ^ 2 = |u b - u a| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (derivSqSup u) * dist x' y') ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmvt 2
        _ = derivSqSup u * dist x' y' ^ 2 := by rw [mul_pow, hL_sq]
    linarith [one_sub_cos_le_sq_div_two (u b - u a)]
  · push Not at hpi
    set δ : ℝ := a + (2 * Real.pi - b)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith [ha_Ico.1, hb_Ico.2]
    have hdist : dist x' y' = δ := by
      have hxy : x' - y' = ((δ : ℝ) : Circle2Pi) := by
        rw [← coe_angleRep x', ← coe_angleRep y', ← QuotientAddGroup.mk_sub,
          show (δ : ℝ) = (a - b) + 2 * Real.pi by dsimp only [δ]; ring,
          QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      rw [dist_eq_norm, hxy, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
      · exact abs_of_nonneg hδ_nn
      · rw [abs_of_nonneg hδ_nn, abs_of_pos Real.two_pi_pos]; dsimp only [δ]; linarith
    let θ : ℝ := (u a - u 0) + (u (2 * Real.pi) - u b)
    have hexp_eq : Circle.exp (u a - u b) = Circle.exp θ := by
      dsimp only [θ]
      rw [Circle.exp_add, Circle.exp_sub, Circle.exp_sub, Circle.exp_sub, hper,
        div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; group
    have hcos_eq : Real.cos (u b - u a) = Real.cos θ := by
      have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) hexp_eq
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
      rw [show u b - u a = -(u a - u b) by ring, Real.cos_neg, hre]
    have hmvt1 := abs_sub_le_sqrt_derivSqSup_mul hu ⟨le_rfl, Real.two_pi_pos.le⟩ ha_I
    have hmvt2 := abs_sub_le_sqrt_derivSqSup_mul hu hb_I ⟨Real.two_pi_pos.le, le_rfl⟩
    rw [sub_zero, abs_of_nonneg ha_Ico.1] at hmvt1
    rw [show |2 * Real.pi - b| = 2 * Real.pi - b from
      abs_of_nonneg (by linarith [hb_Ico.2])] at hmvt2
    have hθ_le : |θ| ≤ Real.sqrt (derivSqSup u) * dist x' y' := by
      calc |θ| ≤ |u a - u 0| + |u (2 * Real.pi) - u b| := abs_add_le _ _
        _ ≤ Real.sqrt (derivSqSup u) * a + Real.sqrt (derivSqSup u) * (2 * Real.pi - b) :=
              add_le_add hmvt1 hmvt2
        _ = Real.sqrt (derivSqSup u) * dist x' y' := by rw [hdist]; dsimp only [δ]; ring
    have hsq : θ ^ 2 ≤ derivSqSup u * dist x' y' ^ 2 := by
      calc θ ^ 2 = |θ| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (derivSqSup u) * dist x' y') ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ_le 2
        _ = derivSqSup u * dist x' y' ^ 2 := by rw [mul_pow, hL_sq]
    rw [hcos_eq]; linarith [one_sub_cos_le_sq_div_two θ]

/-! #### De-Poissonization bounds -/

private lemma edgeTerm_le_mul_indicator_ball {r : ℝ} (_hr : 0 ≤ r) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) (x y : Circle2Pi) :
    edgeTerm r u x y ≤
      (1 / 2) * derivSqSup u * r ^ 2 * (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y := by
  have hM_nn : 0 ≤ derivSqSup u := derivSqSup_nonneg hu
  have hmem : y ∈ Metric.ball x r ↔ dist x y < r := by rw [Metric.mem_ball, dist_comm]
  dsimp only [edgeTerm]; split_ifs with hd
  · rw [Set.indicator_of_mem (hmem.mpr hd), mul_one]
    exact (one_sub_cos_sub_angleRep_le hu hper x y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd.le 2) (by positivity))
  · rw [Set.indicator_of_notMem (mt hmem.mp hd), mul_zero]

/-- Single-slice Haar integral bound on `edgeTerm r u x`. -/
theorem integral_edgeTerm_right_le {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) (x : Circle2Pi) :
    ∫ y, edgeTerm r u x y ∂(AddCircle.haarAddCircle : Measure Circle2Pi) ≤
      derivSqSup u * r ^ 3 / (2 * Real.pi) := by
  have hm := measurable_edgeTerm_comp r hu.continuousOn (measurable_const (a := x)) measurable_id
  have hint : Integrable (fun y : Circle2Pi ↦ edgeTerm r u x y) AddCircle.haarAddCircle :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (edgeTerm_nonneg r u x y)]; exact edgeTerm_le_two r u x y)
  have hint_ind : Integrable ((Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)))
      (AddCircle.haarAddCircle : Measure Circle2Pi) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const (hs := measure_ne_top _ _))
  calc ∫ y, edgeTerm r u x y ∂(AddCircle.haarAddCircle : Measure Circle2Pi)
      ≤ ∫ y, (1 / 2) * derivSqSup u * r ^ 2 * (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(AddCircle.haarAddCircle : Measure Circle2Pi) :=
        integral_mono hint (hint_ind.const_mul _)
          (edgeTerm_le_mul_indicator_ball hr.1.le hu hper x)
    _ = derivSqSup u * r ^ 3 / (2 * Real.pi) := by
        rw [integral_const_mul, integral_indicator_const _ Metric.isOpen_ball.measurableSet,
          smul_eq_mul, mul_one, haarAddCircle_real_ball x ⟨hr.1.le, hr.2⟩]; ring

/-- Double Haar product integral bound on `edgeTerm r u`. -/
theorem integral_edgeTerm_prod_le {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
        ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) ≤
      derivSqSup u * r ^ 3 / (2 * Real.pi) := by
  have hm := measurable_edgeTerm_comp r hu.continuousOn measurable_fst measurable_snd
  have hint : Integrable (fun q : Circle2Pi × Circle2Pi ↦ edgeTerm r u q.1 q.2)
      ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (edgeTerm_nonneg r u q.1 q.2)]; exact edgeTerm_le_two r u q.1 q.2)
  rw [integral_prod _ hint]
  exact (integral_mono hint.integral_prod_left (integrable_const _)
    fun x ↦ integral_edgeTerm_right_le hr hu hper x).trans_eq (by simp)

/-- Double Haar product integral bound on `(edgeTerm r u) ^ 2`. -/
theorem integral_sq_edgeTerm_prod_le {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    ∫ q : Circle2Pi × Circle2Pi, (edgeTerm r u q.1 q.2) ^ 2
        ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) ≤
      derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi) := by
  have hM_nn : 0 ≤ derivSqSup u := derivSqSup_nonneg hu
  have hm := (measurable_edgeTerm_comp r hu.continuousOn measurable_fst measurable_snd).pow_const 2
  have hint : Integrable (fun q : Circle2Pi × Circle2Pi ↦ (edgeTerm r u q.1 q.2) ^ 2)
      ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) :=
    (integrable_const (4 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [edgeTerm_nonneg r u q.1 q.2, edgeTerm_le_two r u q.1 q.2])
  have hslice : ∀ x : Circle2Pi, ∫ y, (edgeTerm r u x y) ^ 2
      ∂(AddCircle.haarAddCircle : Measure Circle2Pi) ≤
      derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi) := fun x ↦ by
    have hm_y := (measurable_edgeTerm_comp r hu.continuousOn
      (measurable_const (a := x)) measurable_id).pow_const 2
    have hint_y : Integrable (fun y : Circle2Pi ↦ (edgeTerm r u x y) ^ 2) AddCircle.haarAddCircle :=
      (integrable_const (4 : ℝ)).mono' hm_y.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [edgeTerm_nonneg r u x y, edgeTerm_le_two r u x y])
    have hint_ind : Integrable ((Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)))
        (AddCircle.haarAddCircle : Measure Circle2Pi) :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const (hs := measure_ne_top _ _))
    calc ∫ y, (edgeTerm r u x y) ^ 2 ∂(AddCircle.haarAddCircle : Measure Circle2Pi)
        ≤ ∫ y, ((1 / 4) * derivSqSup u ^ 2 * r ^ 4) *
            (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(AddCircle.haarAddCircle : Measure Circle2Pi) := by
          refine integral_mono hint_y (hint_ind.const_mul _) fun y ↦ ?_
          have hb := edgeTerm_le_mul_indicator_ball hr.1.le hu hper x y
          have hmem : y ∈ Metric.ball x r ↔ dist x y < r := by rw [Metric.mem_ball, dist_comm]
          by_cases hy : y ∈ Metric.ball x r
          · rw [Set.indicator_of_mem hy, mul_one] at hb ⊢
            exact (pow_le_pow_left₀ (edgeTerm_nonneg r u x y) hb 2).trans_eq (by ring)
          · rw [Set.indicator_of_notMem hy, mul_zero] at hb ⊢
            have h0 : edgeTerm r u x y = 0 := le_antisymm hb (edgeTerm_nonneg r u x y)
            simp [h0]
      _ = derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi) := by
          rw [integral_const_mul, integral_indicator_const _ Metric.isOpen_ball.measurableSet,
            smul_eq_mul, mul_one, haarAddCircle_real_ball x ⟨hr.1.le, hr.2⟩]; ring
  rw [integral_prod _ hint]
  exact (integral_mono hint.integral_prod_left (integrable_const _) hslice).trans_eq (by simp)

private lemma prefixKuramotoEnergy_mono_and_sub_le {n a b : ℕ} (hab : a ≤ b) {r : ℝ}
    (hr : 0 ≤ r) (u : ℝ → ℝ) (x : ℕ → Circle2Pi) :
    prefixKuramotoEnergy n a r u x ≤ prefixKuramotoEnergy n b r u x ∧
      prefixKuramotoEnergy n b r u x - prefixKuramotoEnergy n a r u x ≤
        kuramotoScale n r *
          ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b,
            if i ≠ j then edgeTerm r u (x i) (x j) else 0 := by
  let G : ℕ → ℕ → ℝ := fun i j ↦ if i ≠ j then edgeTerm r u (x i) (x j) else 0
  have hG_nn : ∀ i j, 0 ≤ G i j := fun i j ↦ by
    dsimp only [G]; split_ifs <;> [exact edgeTerm_nonneg r u _ _; exact le_rfl]
  have hG_symm : ∀ i j, G i j = G j i := fun i j ↦ by
    by_cases h : i = j
    · subst h; simp [G]
    · simp only [G, h, Ne.symm h, ne_eq, not_false_eq_true, ↓reduceIte, edgeTerm_symm]
  have hscale_nn : 0 ≤ kuramotoScale n r := kuramotoScale_nonneg n hr
  have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab]
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 a b
  have hs_out : ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, G i j =
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, G i j) +
        ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, G i j := by
    rw [← Finset.sum_union hdisj, ← hunion]
  have hs_in : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, G i j =
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, G i j) +
        ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ico a b, G i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_union hdisj, ← hunion]
  have hsplit : (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, G i j) -
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, G i j) =
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ico a b, G i j) +
        ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, G i j := by linarith
  have hdiff_nn : 0 ≤ (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, G i j) -
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, G i j) := by
    rw [hsplit]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hG_nn _ _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hG_nn _ _)
  have hswap_le : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.Ico a b, G i j ≤
      ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, G i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc ∑ i ∈ Finset.range a, G i j = ∑ i ∈ Finset.range a, G j i :=
          Finset.sum_congr rfl fun i _ ↦ hG_symm i j
      _ ≤ ∑ i ∈ Finset.range b, G j i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ hG_nn _ _
  rw [prefixKuramotoEnergy_eq_sum_range, prefixKuramotoEnergy_eq_sum_range]
  change _ ≤ _ ∧ (kuramotoScale n r / 2) * (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, G i j) -
      (kuramotoScale n r / 2) * (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, G i j) ≤ _
  refine ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiff_nn) (by positivity), ?_⟩
  have hdiff_le : (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, G i j) -
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, G i j) ≤
      2 * ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, G i j := by linarith
  nlinarith

private lemma integrable_abs_prefixKuramotoEnergy_sub (n : ℕ) {r : ℝ} (hr : 0 ≤ r) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    Integrable (fun q : ℕ × (ℕ → Circle2Pi) ↦
      |prefixKuramotoEnergy n q.1 r u q.2 - prefixKuramotoEnergy n n r u q.2|)
      ((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure) := by
  have hm1 : Measurable (fun q : ℕ × (ℕ → Circle2Pi) ↦ prefixKuramotoEnergy n q.1 r u q.2) :=
    measurable_from_prod_countable_right fun k ↦ measurable_prefixKuramotoEnergy n k r hu
  have hm := continuous_abs.measurable.comp
    (hm1.sub ((measurable_prefixKuramotoEnergy n n r hu).comp measurable_snd))
  have hscale_nn : 0 ≤ kuramotoScale n r := kuramotoScale_nonneg n hr
  have hk_sq : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure (n : ℝ≥0)) := by
    simpa [Real.rpow_two] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) (p := 2) (by norm_num)
  have hdom : Integrable
      (fun q : ℕ × (ℕ → Circle2Pi) ↦ kuramotoScale n r * ((q.1 : ℝ) ^ 2 + (n : ℝ) ^ 2))
      ((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure) :=
    ((hk_sq.add (integrable_const ((n : ℝ) ^ 2))).const_mul _).comp_fst infiniteCircleMeasure
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have hbd : ∀ k : ℕ, |prefixKuramotoEnergy n k r u q.2| ≤
      kuramotoScale n r * (k : ℝ) ^ 2 := fun k ↦ by
    have hnn : 0 ≤ prefixKuramotoEnergy n k r u q.2 := kuramotoEnergy_nonneg _ hscale_nn _
    rw [abs_of_nonneg hnn, prefixKuramotoEnergy_eq_sum_range]
    have hs : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        if i ≠ j then edgeTerm r u (q.2 i) (q.2 j) else 0) ≤ 2 * (k : ℝ) ^ 2 := by
      calc _ ≤ ∑ _i ∈ Finset.range k, ∑ _j ∈ Finset.range k, (2 : ℝ) := by
            gcongr with i _ j _; split_ifs <;> [exact edgeTerm_le_two _ _ _ _; norm_num]
        _ = 2 * (k : ℝ) ^ 2 := by simp; ring
    nlinarith
  linarith [abs_sub (prefixKuramotoEnergy n q.1 r u q.2) (prefixKuramotoEnergy n n r u q.2),
    hbd q.1, hbd n]

private lemma integral_abs_prefixKuramotoEnergy_sub_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    ∫ x, |prefixKuramotoEnergy n k r u x - prefixKuramotoEnergy n n r u x|
        ∂infiniteCircleMeasure ≤
      (derivSqSup u / (2 * (n : ℝ) ^ 2)) * (((n : ℝ) + (k : ℝ)) * |(k : ℝ) - (n : ℝ)|) := by
  let a := min k n; let b := max k n
  have hab : a ≤ b := min_le_max
  have hM_nn : 0 ≤ derivSqSup u := derivSqSup_nonneg hu
  let G : ℕ → ℕ → (ℕ → Circle2Pi) → ℝ :=
    fun i j x ↦ if i ≠ j then edgeTerm r u (x i) (x j) else 0
  have hG_int : ∀ i j, Integrable (G i j) infiniteCircleMeasure := fun i j ↦ by
    by_cases hij : i = j
    · simp [G, hij]
    · have hm : Measurable (G i j) := by
        simp only [G, hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact measurable_edgeTerm_comp r hu.continuousOn
          (measurable_pi_apply i) (measurable_pi_apply j)
      exact (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        simp only [G, hij, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Real.norm_of_nonneg (edgeTerm_nonneg r u _ _)]; exact edgeTerm_le_two r u _ _)
  have hG_exp : ∀ i j, ∫ x, G i j x ∂infiniteCircleMeasure ≤
      derivSqSup u * r ^ 3 / (2 * Real.pi) := fun i j ↦ by
    by_cases hij : i = j
    · simp only [G, hij, ne_eq, not_true_eq_false, ↓reduceIte, integral_zero]
      have hr_pos := hr.1; positivity
    · simp only [G, hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmap : infiniteCircleMeasure.map (fun x : ℕ → Circle2Pi ↦ (x i, x j)) =
          (AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle := by
        rw [infiniteCircleMeasure_def]; exact Measure.infinitePi_map_eval_prod hij
      have hm_p := (measurable_pi_apply (X := fun _ : ℕ ↦ Circle2Pi) i).prodMk
        (measurable_pi_apply j)
      have hm_et := measurable_edgeTerm_comp r hu.continuousOn measurable_fst measurable_snd
      have heq : ∫ q, edgeTerm r u q.1 q.2
            ∂(infiniteCircleMeasure.map fun x : ℕ → Circle2Pi ↦ (x i, x j)) =
          ∫ x, edgeTerm r u (x i) (x j) ∂infiniteCircleMeasure :=
        integral_map hm_p.aemeasurable (by rw [hmap]; exact hm_et.aestronglyMeasurable)
      rw [hmap] at heq; rw [← heq]; exact integral_edgeTerm_prod_le hr hu hper
  have habs_le : ∀ x : ℕ → Circle2Pi,
      |prefixKuramotoEnergy n k r u x - prefixKuramotoEnergy n n r u x| ≤
        kuramotoScale n r * ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, G i j x := fun x ↦ by
    rcases le_total k n with hkn | hnk
    · have ⟨hmono, hsub⟩ := prefixKuramotoEnergy_mono_and_sub_le (n := n) hkn hr.1.le u x
      dsimp only [a, b]
      rw [min_eq_left hkn, max_eq_right hkn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
      exact hsub
    · have ⟨hmono, hsub⟩ := prefixKuramotoEnergy_mono_and_sub_le (n := n) hnk hr.1.le u x
      dsimp only [a, b]
      rw [min_eq_right hnk, max_eq_left hnk, abs_of_nonneg (sub_nonneg.mpr hmono)]; exact hsub
  have hint_rhs : Integrable
      (fun x ↦ kuramotoScale n r * ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, G i j x)
      infiniteCircleMeasure :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hG_int i j).const_mul _
  have hm_lhs := continuous_abs.measurable.comp
    ((measurable_prefixKuramotoEnergy n k r hu.continuousOn).sub
      (measurable_prefixKuramotoEnergy n n r hu.continuousOn))
  have hint_lhs := hint_rhs.mono' hm_lhs.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using habs_le x)
  calc ∫ x, |prefixKuramotoEnergy n k r u x - prefixKuramotoEnergy n n r u x| ∂infiniteCircleMeasure
      ≤ ∫ x, kuramotoScale n r *
          ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, G i j x ∂infiniteCircleMeasure :=
        integral_mono hint_lhs hint_rhs habs_le
    _ = kuramotoScale n r *
          ∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.range b, ∫ x, G i j x ∂infiniteCircleMeasure := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hG_int i j]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hG_int i j
    _ ≤ kuramotoScale n r *
          ∑ _i ∈ Finset.Ico a b, ∑ _j ∈ Finset.range b,
            (derivSqSup u * r ^ 3 / (2 * Real.pi)) := by
        gcongr with i _ j _ <;> [exact kuramotoScale_nonneg n hr.1.le; exact hG_exp i j]
    _ = (derivSqSup u / (2 * (n : ℝ) ^ 2)) * (((b - a : ℕ) : ℝ) * (b : ℝ)) := by
        simp only [Finset.sum_const, Nat.card_Ico, Finset.card_range, nsmul_eq_mul,
          kuramotoScale_def]
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hnR, hr.1.ne', Real.pi_ne_zero]
    _ ≤ (derivSqSup u / (2 * (n : ℝ) ^ 2)) * (((n : ℝ) + (k : ℝ)) * |(k : ℝ) - (n : ℝ)|) := by
        have hba_eq : ((b - a : ℕ) : ℝ) = |(k : ℝ) - (n : ℝ)| := by
          rw [Nat.cast_sub hab]
          rcases le_total k n with hkn | hnk
          · have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
            simp [a, b, min_eq_left hkn, max_eq_right hkn, abs_of_nonpos (sub_nonpos.mpr hk_le)]
          · have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
            simp [a, b, min_eq_right hnk, max_eq_left hnk, abs_of_nonneg (sub_nonneg.mpr hn_le)]
        have hb_le : (b : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
          exact_mod_cast max_le (Nat.le_add_left k n) (Nat.le_add_right n k)
        rw [hba_eq, mul_comm |((k : ℝ) - (n : ℝ))| (b : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb_le (abs_nonneg _)) (by positivity)

/-- **Explicit finite-`n` de-Poissonization `L^1` error bound**: for `1 ≤ n`, `r ∈ (0, π]`, and
`C^1` circle-compatible `u`, the expected absolute deviation between `poissonKuramotoEnergy` and
`prefixKuramotoEnergy n n` is at most `(3 / (2 * √n)) * derivSqSup u`. -/
theorem integral_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy_le
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    ∫ p, |poissonKuramotoEnergy n r u p - prefixKuramotoEnergy n n r u p.1.2|
        ∂poissonProcessMeasure n ≤
      (3 / (2 * Real.sqrt (n : ℝ))) * derivSqSup u := by
  have hdiff_int := integrable_abs_prefixKuramotoEnergy_sub n hr.1.le hu.continuousOn
  have hfst : MeasurePreserving Prod.fst (poissonProcessMeasure n)
      ((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure) := by
    rw [poissonProcessMeasure_def]; exact measurePreserving_fst
  have hlhs_eq : ∫ p, |poissonKuramotoEnergy n r u p - prefixKuramotoEnergy n n r u p.1.2|
      ∂poissonProcessMeasure n =
      ∫ q, |prefixKuramotoEnergy n q.1 r u q.2 - prefixKuramotoEnergy n n r u q.2|
        ∂((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure) := by
    change ∫ p, (fun q : ℕ × (ℕ → Circle2Pi) ↦
        |prefixKuramotoEnergy n q.1 r u q.2 - prefixKuramotoEnergy n n r u q.2|) (Prod.fst p)
        ∂poissonProcessMeasure n = _
    rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable
      (by rw [hfst.map_eq]; exact hdiff_int.aestronglyMeasurable)]
  rw [hlhs_eq, integral_prod _ hdiff_int]
  let ν := poissonMeasure (n : ℝ≥0); set s := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hM_nn : 0 ≤ derivSqSup u := derivSqSup_nonneg hu
  have hk2_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν := by
    simpa [Real.rpow_two] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) (p := 2) (by norm_num)
  have hk1_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := by
    simpa using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) (p := 1) zero_le_one
  let Q : ℕ → ℝ := fun k ↦ (1 + (n : ℝ)) * (k : ℝ) ^ 2 +
    ((2 * (n : ℝ) - 2 * (n : ℝ) ^ 2) * (k : ℝ) + ((n : ℝ) ^ 2 + (n : ℝ) ^ 3))
  have hQ_int : Integrable Q ν :=
    (hk2_int.const_mul _).add ((hk1_int.const_mul _).add (integrable_const _))
  have hpwise : ∀ k : ℕ, ((n : ℝ) + (k : ℝ)) * |(k : ℝ) - (n : ℝ)| ≤ Q k / (2 * s) := fun k ↦ by
    rw [show Q k = ((n : ℝ) + (k : ℝ)) ^ 2 + (n : ℝ) * ((k : ℝ) - (n : ℝ)) ^ 2 by
      dsimp only [Q]; ring, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (((n : ℝ) + (k : ℝ)) - s * |(k : ℝ) - (n : ℝ)|),
      sq_abs ((k : ℝ) - (n : ℝ)), hs_sq]
  have hprod_int : Integrable (fun k : ℕ ↦ ((n : ℝ) + (k : ℝ)) * |(k : ℝ) - (n : ℝ)|) ν :=
    (hQ_int.div_const (2 * s)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun k ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpwise k)
  have hm2 : ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν = (n : ℝ) ^ 2 + (n : ℝ) := by
    have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure (n : ℝ≥0)
    rwa [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h
  have hm1 : ∫ k : ℕ, (k : ℝ) ∂ν = (n : ℝ) :=
    TauCeti.Probability.integral_natCast_poissonMeasure (n : ℝ≥0)
  have hAB : Integrable (fun k : ℕ ↦ (2 * (n : ℝ) - 2 * (n : ℝ) ^ 2) * (k : ℝ) +
      ((n : ℝ) ^ 2 + (n : ℝ) ^ 3)) ν := (hk1_int.const_mul _).add (integrable_const _)
  have hQ_val : ∫ k : ℕ, Q k ∂ν = 5 * (n : ℝ) ^ 2 + (n : ℝ) := by
    dsimp only [Q]
    rw [integral_add (hk2_int.const_mul _) hAB,
      integral_add (hk1_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hm2, hm1]
    ring
  have hprod_le : ∫ k : ℕ, ((n : ℝ) + (k : ℝ)) * |(k : ℝ) - (n : ℝ)| ∂ν ≤
      3 * (n : ℝ) ^ 2 / s := by
    calc ∫ k : ℕ, ((n : ℝ) + (k : ℝ)) * |(k : ℝ) - (n : ℝ)| ∂ν
        ≤ ∫ k : ℕ, Q k / (2 * s) ∂ν := integral_mono hprod_int (hQ_int.div_const _) hpwise
      _ = (5 * (n : ℝ) ^ 2 + (n : ℝ)) / (2 * s) := by rw [integral_div, hQ_val]
      _ ≤ 3 * (n : ℝ) ^ 2 / s := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [div_le_div_iff₀ (by positivity) hs_pos]; nlinarith
  calc ∫ k : ℕ, (∫ x, |prefixKuramotoEnergy n k r u x - prefixKuramotoEnergy n n r u x|
          ∂infiniteCircleMeasure) ∂ν
      ≤ ∫ k : ℕ, (derivSqSup u / (2 * (n : ℝ) ^ 2)) *
          (((n : ℝ) + (k : ℝ)) * |(k : ℝ) - (n : ℝ)|) ∂ν :=
        integral_mono hdiff_int.integral_prod_left (hprod_int.const_mul _)
          fun k ↦ integral_abs_prefixKuramotoEnergy_sub_le hn k hr hu hper
    _ ≤ (derivSqSup u / (2 * (n : ℝ) ^ 2)) * (3 * (n : ℝ) ^ 2 / s) := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (3 / (2 * s)) * derivSqSup u := by field_simp [hn_pos.ne', hs_pos.ne']

/-- **De-Poissonization `L^1` convergence**: under `n * ε_n ^ 2 → 0` and
`n * ε_n / log n → +∞`, the expected absolute difference between `poissonKuramotoEnergy` and
`prefixKuramotoEnergy n n` converges to `0`. -/
theorem tendsto_integral_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy
    {ε : ℕ → ℝ} (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    Tendsto (fun n : ℕ ↦
      ∫ p, |poissonKuramotoEnergy n (ε n) u p - prefixKuramotoEnergy n n (ε n) u p.1.2|
        ∂poissonProcessMeasure n) atTop (𝓝 0) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro b
    refine eventually_atTop.mpr ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ ?_⟩
    exact (le_max_left b 0).trans ((Real.le_sqrt (le_max_right b 0) (by positivity)).mpr
      ((Nat.le_ceil _).trans (by exact_mod_cast hn)))
  have hbound0 : Tendsto (fun n : ℕ ↦ (3 / (2 * Real.sqrt (n : ℝ))) * derivSqSup u)
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      ((tendsto_inv_atTop_zero.comp (hsqrt_atTop.const_mul_atTop two_pos)).const_mul 3).mul_const
        (derivSqSup u)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos)] with n hn hpos hlt
  exact integral_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy_le hn ⟨hpos, hlt.le⟩ hu hper

/-- **De-Poissonization in-probability convergence**: under `n * ε_n ^ 2 → 0` and
`n * ε_n / log n → +∞`, `poissonKuramotoEnergy n (ε n) u p - prefixKuramotoEnergy n n (ε n) u p.1.2`
converges to `0` in `(poissonProcessMeasure n)`-probability. -/
theorem tendsto_measureReal_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy
    {ε : ℕ → ℝ} (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (poissonProcessMeasure n).real
      {p | δ ≤ |poissonKuramotoEnergy n (ε n) u p - prefixKuramotoEnergy n n (ε n) u p.1.2|})
      atTop (𝓝 0) := by
  have hL1 : Tendsto (fun n : ℕ ↦ (∫ p,
      |poissonKuramotoEnergy n (ε n) u p - prefixKuramotoEnergy n n (ε n) u p.1.2|
        ∂poissonProcessMeasure n) / δ) atTop (𝓝 0) := by
    simpa using (tendsto_integral_abs_poissonKuramotoEnergy_sub_prefixKuramotoEnergy
      hε_sq hε_log hu hper).div_const δ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_of_regime hε_log] with n hpos
  let Y : PoissonCircleSpace → ℝ :=
    fun p ↦ |poissonKuramotoEnergy n (ε n) u p - prefixKuramotoEnergy n n (ε n) u p.1.2|
  have hY_meas : Measurable Y :=
    continuous_abs.measurable.comp ((measurable_poissonKuramotoEnergy n (ε n) hu.continuousOn).sub
      ((measurable_prefixKuramotoEnergy n n (ε n) hu.continuousOn).comp
        (measurable_snd.comp measurable_fst)))
  have hfst : MeasurePreserving Prod.fst (poissonProcessMeasure n)
      ((poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure) := by
    rw [poissonProcessMeasure_def]; exact measurePreserving_fst
  have hbase_int := integrable_abs_prefixKuramotoEnergy_sub n hpos.le hu.continuousOn
  have hY_int : Integrable Y (poissonProcessMeasure n) :=
    (hfst.integrable_comp hbase_int.aestronglyMeasurable).mpr hbase_int
  have hmarkov : poissonProcessMeasure n {p | ENNReal.ofReal δ ≤ ENNReal.ofReal (Y p)} ≤
      (∫⁻ p, ENNReal.ofReal (Y p) ∂poissonProcessMeasure n) / ENNReal.ofReal δ :=
    meas_ge_le_lintegral_div hY_meas.aemeasurable.ennreal_ofReal
      (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top
  rw [measureReal_def, show {p : PoissonCircleSpace | δ ≤ Y p} =
      {p | ENNReal.ofReal δ ≤ ENNReal.ofReal (Y p)} from
    Set.ext fun p ↦ (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hδ.le) ?_
  rwa [ENNReal.ofReal_div_of_pos hδ,
    ofReal_integral_eq_lintegral_ofReal hY_int (ae_of_all _ fun _ ↦ abs_nonneg _)]


end Papers.arxiv_2402_06744
