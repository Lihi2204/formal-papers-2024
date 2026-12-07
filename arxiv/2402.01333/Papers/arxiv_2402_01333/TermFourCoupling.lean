module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v2),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.SkorokhodRepresentation
public import PaperLib.Probability.FunctionalLimit.MeyerZheng
public import Papers.arxiv_2402_01333.GeneratorConvergence

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Meyer–Zheng Pseudopath Convergence, Skorokhod Coupling, and Uniform Term-Four Vanishing

This module completes Section 3.5 of *The Moran model with random resampling
rates* (`arXiv:2402.01333v2`) under standard Lean axioms:

1. **Fisher–Wright finite-dimensional identification and `L²` increment bound**: identifies
   `semigroupFidiExpect (fwSemigroup hD) ν_init` with the multi-time product expectations of
   `fwProcess hD ν_init` under `fwPathLaw hD ν_init`, and proves `𝔼[(S(t) - S(s))^2] ≤ 2 D |t - s|`.
2. **Quenched finite-dimensional and Meyer–Zheng pseudopath convergence**: under `AssumptionOne`,
   almost surely in `R`, weak convergence of `Š^N(0)` to `ν_init` implies finite-dimensional and
   Meyer–Zheng pseudopath convergence of `driftAlignedProcessIcc` to `fwProcess`.
3. **Skorokhod coupling and window-averaging uniform-on-compacts Term 4**: couples the pseudopath
   laws on `(unitInterval, volume)`, reconstructs jointly measurable trajectories via
   `evalFromPseudopath`, deduces `L²(λ)` convergence, and upgrades to uniform-on-compacts `L²`,
   `L¹`, and `ℓ²(ℕ)` convergence (Lemma 3.1, Term 4).

## Main declarations

* `Papers.arxiv_2402_01333.semigroupFidiExpect_fwSemigroup_eq_integral_fwProcess`,
  `Papers.arxiv_2402_01333.semigroupFidiExpect_fwSemigroup_sort_eq_integral_fwProcess`,
  `Papers.arxiv_2402_01333.integral_sq_sub_fwProcess_le`.
* `Papers.arxiv_2402_01333.ae_tendsto_fidi_driftAlignedProcessIcc`,
  `Papers.arxiv_2402_01333.ae_tendstoInDistribution_pseudopath_driftAlignedProcessIcc`.
* `Papers.arxiv_2402_01333.ae_exists_coupling_tendstoUniformlyOn_term4`.

## Source correspondence

`main.tex`, Section 3.1 (`\label{fourlemma}`, Term 4) and
Section 3.5 (`\label{sec:L4}`, lines 1075–1118).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology Matrix BoundedContinuousFunction

/-! ### 1. Fisher–Wright semigroup finite-dimensional bridge and two-time `L²` bound -/

section SemigroupToProcessFidi

private lemma semigroupChain_append_pair_local {E : Type*} [TopologicalSpace E] [CompactSpace E]
    (S : ContractionSemigroup C(E, ℝ)) (init : List (ℝ≥0 × C(E, ℝ))) (δ₁ δ₂ : ℝ≥0)
    (f₁ f₂ : C(E, ℝ)) :
    semigroupChain S (init ++ [(δ₁, f₁), (δ₂, f₂)]) =
      semigroupChain S (init ++ [(δ₁, f₁ * S δ₂ f₂)]) := by
  induction init with
  | nil => simp
  | cons p rest ih => rcases p with ⟨a, g⟩; simp [ih]

/-- Identification of `semigroupFidiExpect (fwSemigroup hD) ν₀` with the finite-dimensional
product expectation of `fwProcess hD ν₀` under `fwPathLaw hD ν₀` along any monotone time tuple. -/
theorem semigroupFidiExpect_fwSemigroup_eq_integral_fwProcess {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) :
    ∀ (m : ℕ) {t : Fin m → ℝ≥0}, Monotone t → ∀ (h : Fin m → C(unitInterval, ℝ)),
      semigroupFidiExpect (fwSemigroup hD) ν₀ m t h =
        ∫ ω, (∏ i, h i (fwProcess hD ν₀ (t i) ω)) ∂(fwPathLaw hD ν₀)
  | 0, t, _, h => by simp [semigroupFidiExpect_zero]
  | 1, t, _, h => by
    rw [semigroupFidiExpect_succ]
    simp only [List.ofFn_zero, semigroupChain_nil, mul_one, fwSemigroup_apply, Fin.prod_univ_one]
    exact (integral_fwProcess_one_time hD ν₀ (t 0) (h 0)).symm
  | k + 2, t, ht, h => by
    rw [integral_prod_fwProcess_succ hD ν₀ ht h]
    let t' : Fin (k + 1) → ℝ≥0 := fun i ↦ t i.castSucc
    let h' : Fin (k + 1) → C(unitInterval, ℝ) := fun i ↦ h i.castSucc
    have ht'_mono : Monotone t' := fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    let u₀ : ℝ≥0 := t (Fin.last (k + 1)) - t (Fin.castSucc (Fin.last k))
    let F_end : C(unitInterval, ℝ) := fwOp hD u₀ (h (Fin.last (k + 1)))
    let h_mod : Fin (k + 1) → C(unitInterval, ℝ) :=
      Function.update h' (Fin.last k) (h' (Fin.last k) * F_end)
    have hprod_eq (ω : ℝ≥0 → unitInterval) :
        (∏ i : Fin (k + 1), h i.castSucc (fwProcess hD ν₀ (t i.castSucc) ω)) *
          F_end (fwProcess hD ν₀ (t (Fin.castSucc (Fin.last k))) ω) =
        ∏ i : Fin (k + 1), h_mod i (fwProcess hD ν₀ (t' i) ω) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      dsimp only [h_mod, t', h']
      rw [Function.update_self, ContinuousMap.mul_apply, mul_assoc]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
    simp_rw [show ∀ ω, (∏ i : Fin (k + 1), h i.castSucc (fwProcess hD ν₀ (t i.castSucc) ω)) *
        fwOp hD (t (Fin.last (k + 1)) - t (Fin.castSucc (Fin.last k))) (h (Fin.last (k + 1)))
          (fwProcess hD ν₀ (t (Fin.castSucc (Fin.last k))) ω) =
        ∏ i : Fin (k + 1), h_mod i (fwProcess hD ν₀ (t' i) ω) from hprod_eq]
    rw [← semigroupFidiExpect_fwSemigroup_eq_integral_fwProcess hD ν₀ (k + 1) ht'_mono h_mod,
      semigroupFidiExpect_succ, semigroupFidiExpect_succ]
    congr 1; funext x; congr 1
    have hF_sem : F_end = fwSemigroup hD u₀ (h (Fin.last (k + 1))) := by rw [fwSemigroup_apply]
    cases k with
    | zero =>
      have ht_last : Fin.last (0 + 1) = 1 := rfl
      simp only [List.ofFn_zero, List.ofFn_succ, semigroupChain_nil, semigroupChain_cons, mul_one,
        t', h_mod, Fin.last_zero, Function.update_self, h', Fin.castSucc_zero, u₀,
        Fin.succ_zero_eq_one, hF_sem, ht_last]
    | succ j =>
      have h0 : h_mod 0 = h 0 := by
        dsimp only [h_mod, h']
        rw [Function.update_of_ne (by intro heq; simpa using congrArg Fin.val heq),
          Fin.castSucc_zero]
      rw [h0]; congr 1; congr 1
      rw [List.ofFn_succ', List.ofFn_succ', List.ofFn_succ', List.concat_eq_append,
        List.concat_eq_append, List.concat_eq_append, List.append_assoc]
      have hinit_list : (List.ofFn fun i : Fin j ↦
            (t' i.castSucc.succ - t' i.castSucc.castSucc, h_mod i.castSucc.succ)) =
          List.ofFn fun i : Fin j ↦
            (t i.castSucc.castSucc.succ - t i.castSucc.castSucc.castSucc,
              h i.castSucc.castSucc.succ) :=
        congrArg List.ofFn (funext fun i ↦ Prod.ext
          (by dsimp only [t']; rw [← Fin.succ_castSucc])
          (by dsimp only [h_mod, h']
              have hne : i.castSucc.succ ≠ Fin.last (j + 1) := by
                rw [← Fin.succ_last]
                exact (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i)).ne
              rw [Function.update_of_ne hne, ← Fin.succ_castSucc]))
      have hpair₁ : (t' (Fin.last j).succ - t' (Fin.last j).castSucc,
          h_mod (Fin.last j).succ) =
          (t (Fin.last j).castSucc.succ - t (Fin.last j).castSucc.castSucc,
            h (Fin.last j).castSucc.succ * F_end) := Prod.ext
        (by dsimp only [t']; rw [← Fin.succ_castSucc])
        (by dsimp only [h_mod, h']
            rw [Fin.succ_last, Function.update_self, ← Fin.succ_last, ← Fin.succ_castSucc])
      have hpair₂ : (t (Fin.last (j + 1)).succ - t (Fin.last (j + 1)).castSucc,
          h (Fin.last (j + 1)).succ) = (u₀, h (Fin.last (j + 2))) := Prod.ext
        (by dsimp only [u₀]; rw [Fin.succ_last]) (by rw [Fin.succ_last])
      rw [hinit_list, hpair₁, hpair₂, hF_sem]
      exact semigroupChain_append_pair_local (fwSemigroup hD) _ _ _ _ _

/-- Sorting-permutation version of `semigroupFidiExpect_fwSemigroup_eq_integral_fwProcess` for
arbitrary (not necessarily monotone) time tuples `t : Fin m → ℝ≥0`. -/
theorem semigroupFidiExpect_fwSemigroup_sort_eq_integral_fwProcess {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (m : ℕ) (t : Fin m → ℝ≥0)
    (h : Fin m → C(unitInterval, ℝ)) :
    semigroupFidiExpect (fwSemigroup hD) ν₀ m (t ∘ Tuple.sort t) (h ∘ Tuple.sort t) =
      ∫ ω, (∏ i, h i (fwProcess hD ν₀ (t i) ω)) ∂(fwPathLaw hD ν₀) := by
  rw [semigroupFidiExpect_fwSemigroup_eq_integral_fwProcess hD ν₀ m (Tuple.monotone_sort t)
    (h ∘ Tuple.sort t)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    Equiv.prod_comp (Tuple.sort t) fun i ↦ h i (fwProcess hD ν₀ (t i) ω))

private lemma integral_sq_sub_fwProcess_le_of_le {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ((fwProcess hD ν₀ t ω : ℝ) - (fwProcess hD ν₀ s ω : ℝ)) ^ 2 ∂(fwPathLaw hD ν₀) ≤
      2 * D * ((t : ℝ) - (s : ℝ)) := by
  let idMap : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let sqMap : C(unitInterval, ℝ) := idMap * idMap
  let δ : ℝ≥0 := t - s
  have hsδ : s + δ = t := add_tsub_cancel_of_le hst
  have hint_one (u : ℝ≥0) (F : C(unitInterval, ℝ)) :
      Integrable (fun ω ↦ F (fwProcess hD ν₀ u ω)) (fwPathLaw hD ν₀) :=
    Integrable.of_bound
      (F.continuous.measurable.comp (measurable_fwProcess_apply hD ν₀ u)).aestronglyMeasurable
      ‖F‖ (Eventually.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm F _)
  have hint_prod : Integrable
      (fun ω ↦ idMap (fwProcess hD ν₀ s ω) * idMap (fwProcess hD ν₀ t ω)) (fwPathLaw hD ν₀) :=
    Integrable.of_bound
      (((idMap.continuous.measurable.comp (measurable_fwProcess_apply hD ν₀ s)).mul
        (idMap.continuous.measurable.comp
          (measurable_fwProcess_apply hD ν₀ t)))).aestronglyMeasurable
      (‖idMap‖ * ‖idMap‖) (Eventually.of_forall fun _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm idMap _)
          (ContinuousMap.norm_coe_le_norm idMap _) (norm_nonneg _) (norm_nonneg _))
  have hexp_eq : ∫ ω, ((fwProcess hD ν₀ t ω : ℝ) - (fwProcess hD ν₀ s ω : ℝ)) ^ 2
        ∂(fwPathLaw hD ν₀) =
      (∫ ω, sqMap (fwProcess hD ν₀ t ω) ∂(fwPathLaw hD ν₀) -
        2 * ∫ ω, idMap (fwProcess hD ν₀ s ω) * idMap (fwProcess hD ν₀ t ω) ∂(fwPathLaw hD ν₀)) +
        ∫ ω, sqMap (fwProcess hD ν₀ s ω) ∂(fwPathLaw hD ν₀) := by
    have hpt : (fun ω ↦ ((fwProcess hD ν₀ t ω : ℝ) - (fwProcess hD ν₀ s ω : ℝ)) ^ 2) =
        fun ω ↦ (sqMap (fwProcess hD ν₀ t ω) -
          2 * (idMap (fwProcess hD ν₀ s ω) * idMap (fwProcess hD ν₀ t ω))) +
          sqMap (fwProcess hD ν₀ s ω) := by
      funext ω; simp only [sqMap, idMap, ContinuousMap.mul_apply, ContinuousMap.coe_mk]; ring
    rw [hpt,
      integral_add (f := fun ω ↦ sqMap (fwProcess hD ν₀ t ω) -
          2 * (idMap (fwProcess hD ν₀ s ω) * idMap (fwProcess hD ν₀ t ω)))
        (g := fun ω ↦ sqMap (fwProcess hD ν₀ s ω))
        ((hint_one t sqMap).sub (hint_prod.const_mul 2)) (hint_one s sqMap),
      integral_sub (f := fun ω ↦ sqMap (fwProcess hD ν₀ t ω))
        (g := fun ω ↦ 2 * (idMap (fwProcess hD ν₀ s ω) * idMap (fwProcess hD ν₀ t ω)))
        (hint_one t sqMap) (hint_prod.const_mul 2),
      integral_const_mul]
  rw [hexp_eq, integral_fwProcess_one_time hD ν₀ t sqMap,
    integral_fwProcess_two_time hD ν₀ hst idMap idMap,
    integral_fwProcess_one_time hD ν₀ s sqMap,
    show fwOp hD t sqMap = fwOp hD s (fwOp hD δ sqMap) by
      rw [← hsδ, fwOp_add, ContinuousLinearMap.comp_apply]]
  let G : C(unitInterval, ℝ) :=
    (fwOp hD δ sqMap - (2 : ℝ) • (idMap * fwOp hD δ idMap)) + sqMap
  have hcont_int (F : C(unitInterval, ℝ)) : Integrable F (ν₀ : Measure unitInterval) :=
    Integrable.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm F x)
  have hlin : (∫ x, fwOp hD s (fwOp hD δ sqMap) x ∂(ν₀ : Measure unitInterval) -
      2 * ∫ x, fwOp hD s (idMap * fwOp hD δ idMap) x ∂(ν₀ : Measure unitInterval)) +
      ∫ x, fwOp hD s sqMap x ∂(ν₀ : Measure unitInterval) =
      ∫ x, fwOp hD s G x ∂(ν₀ : Measure unitInterval) := by
    have hmap : fwOp hD s G =
        (fwOp hD s (fwOp hD δ sqMap) - (2 : ℝ) • fwOp hD s (idMap * fwOp hD δ idMap)) +
          fwOp hD s sqMap := by simp only [G, map_add, map_sub, map_smul]
    rw [hmap]
    change _ = ∫ x, ((fwOp hD s (fwOp hD δ sqMap) x -
      2 * fwOp hD s (idMap * fwOp hD δ idMap) x) + fwOp hD s sqMap x) ∂(ν₀ : Measure unitInterval)
    rw [integral_add
      (f := fun x ↦ fwOp hD s (fwOp hD δ sqMap) x - 2 * fwOp hD s (idMap * fwOp hD δ idMap) x)
      (g := fun x ↦ fwOp hD s sqMap x)
      ((hcont_int _).sub ((hcont_int (fwOp hD s (idMap * fwOp hD δ idMap))).const_mul 2))
      (hcont_int _),
      integral_sub (f := fun x ↦ fwOp hD s (fwOp hD δ sqMap) x)
        (g := fun x ↦ 2 * fwOp hD s (idMap * fwOp hD δ idMap) x)
        (hcont_int _) ((hcont_int _).const_mul 2),
      integral_const_mul]
  rw [hlin]
  set c : ℝ := 2 * D * ((t : ℝ) - (s : ℝ))
  have hδ_coe : (δ : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  have hG_le (y : unitInterval) : G y ≤ c := by
    have hm2 : fwOp hD δ sqMap y = fwPolyMoment D δ 2 (y : ℝ) := by
      rw [fwOp_apply, ← integral_pow_fwKernel hD δ y 2]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sqMap, idMap, sq])
    have hm1 : fwOp hD δ idMap y = fwPolyMoment D δ 1 (y : ℝ) := by
      rw [fwOp_apply, ← integral_pow_fwKernel hD δ y 1]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [idMap])
    have hGy : G y = fwPolyMoment D δ 2 (y : ℝ) -
        2 * (y : ℝ) * fwPolyMoment D δ 1 (y : ℝ) + (y : ℝ) ^ 2 := by
      simp only [G, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.mul_apply, smul_eq_mul, hm2, hm1, sqMap, idMap, ContinuousMap.coe_mk]
      ring
    have hcent := fwPolyMoment_centered_two_le hD δ (y : ℝ)
    rw [hGy]; dsimp only [c]; rw [← hδ_coe]
    nlinarith [δ.coe_nonneg, hcent]
  have hfw_le (x : unitInterval) : fwOp hD s G x ≤ c := by
    have hnn := fwOp_nonneg hD s (f := c • (1 : C(unitInterval, ℝ)) - G)
      (fun y ↦ by simp [sub_nonneg, hG_le y]) x
    rw [map_sub, map_smul, fwOp_one, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one] at hnn
    linarith
  exact (integral_mono (hcont_int _) (integrable_const c) hfw_le).trans_eq (by simp)

/-- Two-time `L²` increment bound for `fwProcess`:
for all `s, t : ℝ≥0`, `𝔼[(S(t) - S(s))^2] ≤ 2 D |t - s|`. -/
theorem integral_sq_sub_fwProcess_le {D : ℝ} (hD : 0 ≤ D)
    (ν₀ : ProbabilityMeasure unitInterval) (s t : ℝ≥0) :
    ∫ ω, ((fwProcess hD ν₀ t ω : ℝ) - (fwProcess hD ν₀ s ω : ℝ)) ^ 2 ∂(fwPathLaw hD ν₀) ≤
      2 * D * |(t : ℝ) - (s : ℝ)| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    exact integral_sq_sub_fwProcess_le_of_le hD ν₀ hst
  · rw [show (fun ω ↦ ((fwProcess hD ν₀ t ω : ℝ) - (fwProcess hD ν₀ s ω : ℝ)) ^ 2) =
        fun ω ↦ ((fwProcess hD ν₀ s ω : ℝ) - (fwProcess hD ν₀ t ω : ℝ)) ^ 2 from
        funext fun _ ↦ by ring,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    exact integral_sq_sub_fwProcess_le_of_le hD ν₀ hts

end SemigroupToProcessFidi

/-! ### 2. Quenched finite-dimensional and Meyer–Zheng pseudopath convergence -/

section FidiAndMeyerZheng

/-- **Quenched finite-dimensional convergence of `driftAlignedProcessIcc` to `fwProcess`**:
under `AssumptionOne μ r`, almost surely in `R`, for any sequence of initial Moran laws `μ₀` and
any limiting initial law `ν_init` such that `Š^N(0) → ν_init` weakly, all finite-dimensional
distributions of `driftAlignedProcessIcc` converge to those of `fwProcess`. -/
theorem ae_tendsto_fidi_driftAlignedProcessIcc {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        (ν_init : ProbabilityMeasure unitInterval),
        (∀ f : C(unitInterval, ℝ),
          Tendsto (fun N ↦ ∫ ω, f (driftAlignedProcessIcc r N R 0 ω) ∂(moranLaw N R (μ₀ N)))
            atTop (𝓝 (∫ s, f s ∂(ν_init : Measure unitInterval)))) →
        ∀ (m : ℕ) (t : Fin m → ℝ≥0) (f : Fin m → C(unitInterval, ℝ)),
          Tendsto
            (fun N ↦ ∫ ω, (∏ i, f i (driftAlignedProcessIcc r N R (t i) ω))
              ∂(moranLaw N R (μ₀ N)))
            atTop
            (𝓝 (∫ ω, (∏ i, f i (fwProcess (diffusionConst_pos h).le ν_init (t i) ω))
              ∂(fwPathLaw (diffusionConst_pos h).le ν_init))) := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  have hD : 0 ≤ diffusionConst μ r := (diffusionConst_pos h).le
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_empDiffusionConst h,
    ae_tendsto_sumInvSqRate_div_nat h, ae_tendsto_intervalIntegral_generator_error h]
    with R hR_range hDN hinv_div hint_err
  intro μ₀ _ ν_init hinit m t f
  suffices hshift : Tendsto
      (fun N ↦ ∫ ω, (∏ i, f i (driftAlignedProcessIcc r (N + 1) R (t i) ω))
        ∂(moranLaw (N + 1) R (μ₀ (N + 1))))
      atTop
      (𝓝 (∫ ω, (∏ i, f i (fwProcess hD ν_init (t i) ω)) ∂(fwPathLaw hD ν_init))) by
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  rw [← semigroupFidiExpect_fwSemigroup_sort_eq_integral_fwProcess hD ν_init m t f]
  have hR_nn : ∀ N, ∀ i < N + 1, 0 ≤ R i := fun _ i _ ↦
    let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
  let P_shift : ∀ N, Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) :=
    fun N ↦ moranLaw (N + 1) R (μ₀ (N + 1))
  have _ : ∀ N, IsProbabilityMeasure (P_shift N) := fun N ↦
    isProbabilityMeasure_moranLaw (hR_nn N) (μ₀ (N + 1))
  let Y_shift : ∀ N, ℝ≥0 → ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) → (ℕ → ℝ) :=
    fun N ↦ moranCoordProcess r (N + 1) R
  let η_shift : ℕ → (ℕ → ℝ) → unitInterval := fun N ↦ driftAlignedScalarIcc r (N + 1) R
  have hYη_meas (N : ℕ) : Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig (N + 1))) ↦
      η_shift N (Y_shift N p.1 p.2)) := by
    simpa only [Y_shift, η_shift, ← driftAlignedProcessIcc_def, Function.uncurry_def] using
      measurable_driftAlignedProcessIcc r (N + 1) R
  have hres := lemma_3_2_fidi_convergence_L1 P_shift Y_shift η_shift hYη_meas
    (fwSemigroup hD) (hasCore_fwSemigroup_poly hD) ν_init
    (fun F ↦ by
      dsimp only [P_shift, Y_shift, η_shift]
      simp_rw [← driftAlignedProcessIcc_def]
      exact (tendsto_add_atTop_iff_nat 1).mpr (hinit F))
    (fun ψ hψ T ↦ ?_) m t f
  · simpa only [P_shift, Y_shift, η_shift, ← driftAlignedProcessIcc_def] using hres
  obtain ⟨p, rfl⟩ := (mem_unitIntervalPolySubmodule_iff ψ).mp hψ
  let g : ℝ → ℝ := fun x ↦ p.eval x
  have hg_C3 : ContDiff ℝ 3 g := by
    have hsum : g = fun x : ℝ ↦ ∑ i ∈ p.support, p.coeff i * x ^ i :=
      funext fun x ↦ p.eval_eq_sum
    rw [hsum]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have hg_d1 : deriv g = fun x ↦ p.derivative.eval x :=
    funext fun x ↦ (p.hasDerivAt x).deriv
  have hg_d2 : deriv (deriv g) = fun x ↦ p.derivative.derivative.eval x := by
    rw [hg_d1]; exact funext fun x ↦ (p.derivative.hasDerivAt x).deriv
  have hd2_cont : Continuous (deriv (deriv g)) := by
    rw [hg_d2]; exact p.derivative.derivative.continuous
  have hd3_cont : Continuous (iteratedDeriv 3 g) := hg_C3.continuous_iteratedDeriv 3 (by decide)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont.continuousOn
  obtain ⟨B₃, hB₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hd3_cont.continuousOn
  set B₂' := max B₂ 0
  set B₃' := max B₃ 0
  have hB₂' : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (deriv g) x| ≤ B₂' := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hB₂ x hx).trans (le_max_left _ _)
  have hB₃' : ∀ x ∈ Icc (-1 : ℝ) 2, |iteratedDeriv 3 g x| ≤ B₃' := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hB₃ x hx).trans (le_max_left _ _)
  obtain ⟨M_D, hM_D⟩ := (hDN.abs.bddAbove_range).exists_ge 0
  obtain ⟨M_I, hM_I⟩ := (hinv_div.abs.bddAbove_range).exists_ge 0
  let ψ_N : ℕ → (ℕ → ℝ) → ℝ := fun N y ↦ g (driftAlignedScalar r (N + 1) R y)
  let g_N : ℕ → (ℕ → ℝ) → ℝ := fun N y ↦ macroGenerator r (N + 1) R (ψ_N N) y
  set M_g : ℝ := M_D * B₂' + (M_D ^ 3 * B₃' / 3) * M_I
  have hψ_eq : ∀ N u ω,
      ψ_N N (Y_shift N u ω) = (p.toContinuousMapOn unitInterval) (η_shift N (Y_shift N u ω)) :=
    fun N u ω ↦ by
      dsimp only [ψ_N, g, Y_shift, η_shift]
      rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        coe_driftAlignedScalarIcc_of_inStateBox hr_pos hr_inj (by omega) (fun i _ ↦ hR_range i)
          (inStateBox_moranCoordProcess r (N + 1) R u ω)]
  refine ⟨ψ_N, g_N, M_g,
    fun N u _ ↦ by
      simpa only [P_shift, Y_shift, moranCoordProcess_def] using
        integrable_comp_moranPath (hR_nn N) (μ₀ (N + 1))
          (fun σ ↦ ψ_N N (configCoord r (N + 1) R σ)) u,
    fun u _ ↦ by simp [hψ_eq],
    fun N ↦ by
      simpa only [Y_shift, moranCoordProcess_def, Function.comp_def] using
        (Measurable.of_discrete
          (f := fun σ ↦ g_N N (configCoord r (N + 1) R σ))).comp (measurable_moranPath (N + 1)),
    fun N u _ ↦ by
      simpa only [P_shift, Y_shift, moranCoordProcess_def] using
        integrable_comp_moranPath (hR_nn N) (μ₀ (N + 1))
          (fun σ ↦ g_N N (configCoord r (N + 1) R σ)) u,
    fun N u _ ↦ ?_,
    ?_,
    fun k ts s₁ s₂ hts hs₁₂ _ f_past ↦ ?_⟩
  · have hDN_le : empDiffusionConst r (N + 1) R ≤ M_D :=
      (le_abs_self _).trans (hM_D.2 _ ⟨N + 1, rfl⟩)
    have hDN_nn := empDiffusionConst_nonneg (fun k ↦ (hr_pos k).le) (N + 1) R
    have hI_le : sumInvSqRate r (N + 1) R / ((N + 1 : ℕ) : ℝ) ≤ M_I :=
      (le_abs_self _).trans (hM_I.2 _ ⟨N + 1, rfl⟩)
    have hM_D0 : 0 ≤ M_D := hM_D.1
    have hint_abs : Integrable (fun ω ↦ |g_N N (Y_shift N u ω)|) (P_shift N) := by
      simpa only [P_shift, Y_shift, moranCoordProcess_def] using
        (integrable_comp_moranPath (hR_nn N) (μ₀ (N + 1))
          (fun σ ↦ g_N N (configCoord r (N + 1) R σ)) u).abs
    refine (integral_mono hint_abs (integrable_const M_g) fun ω ↦ ?_).trans_eq (by simp)
    have h1 := abs_macroGenerator_comp_driftAlignedScalar_le hr_pos hr_inj (by omega)
      (fun i _ ↦ hR_range i) hg_C3 hB₂' hB₃'
      (inStateBox_moranCoordProcess r (N + 1) R u ω)
    have hrem : ((empDiffusionConst r (N + 1) R) ^ 3 * B₃' / (3 * ((N + 1 : ℕ) : ℝ))) *
        sumInvSqRate r (N + 1) R ≤ (M_D ^ 3 * B₃' / 3) * M_I := by
      rw [show ((empDiffusionConst r (N + 1) R) ^ 3 * B₃' / (3 * ((N + 1 : ℕ) : ℝ))) *
          sumInvSqRate r (N + 1) R =
        ((empDiffusionConst r (N + 1) R) ^ 3 * B₃' / 3) *
          (sumInvSqRate r (N + 1) R / ((N + 1 : ℕ) : ℝ)) by ring]
      exact mul_le_mul
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hDN_nn hDN_le 3) (le_max_right _ _))
          (by norm_num))
        hI_le (div_nonneg (sumInvSqRate_nonneg _ _ _) (Nat.cast_nonneg _)) (by positivity)
    have hg1 : empDiffusionConst r (N + 1) R * B₂' ≤ M_D * B₂' :=
      mul_le_mul_of_nonneg_right hDN_le (le_max_right _ _)
    dsimp only [g_N, ψ_N, Y_shift, M_g]; linarith
  · have hlim := (tendsto_add_atTop_iff_nat 1).mpr (hint_err μ₀ hg_C3 T)
    refine hlim.congr fun N ↦ intervalIntegral.integral_congr fun u _ ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hgen_eq : (fwSemigroup hD).toStronglyContinuousSemigroup.generator
        ⟨p.toContinuousMapOn unitInterval,
          (hasCore_fwSemigroup_poly hD).le_domain hψ⟩ (η_shift N (Y_shift N u.toNNReal ω)) =
        diffusionConst μ r * driftAlignedProcess r (N + 1) R u.toNNReal ω *
          (1 - driftAlignedProcess r (N + 1) R u.toNNReal ω) *
          deriv (deriv g) (driftAlignedProcess r (N + 1) R u.toNNReal ω) := by
      have hdom : (fwSemigroup hD).toStronglyContinuousSemigroup.generator
          ⟨p.toContinuousMapOn unitInterval,
            (hasCore_fwSemigroup_poly hD).le_domain hψ⟩ =
          (fwSemigroup hD).toStronglyContinuousSemigroup.generator
          ⟨p.toContinuousMapOn unitInterval, poly_mem_domain_fwSemigroup hD p⟩ := rfl
      rw [hdom, generator_fwSemigroup_poly hD p, hg_d2]
      dsimp only [Y_shift, η_shift]
      rw [← driftAlignedProcessIcc_def,
        coe_driftAlignedProcessIcc hr_pos hr_inj (by omega) (fun i _ ↦ hR_range i)]
    have hpt_eq :
        |macroGenerator r (N + 1) R (fun z ↦ g (driftAlignedScalar r (N + 1) R z))
            (moranCoordProcess r (N + 1) R u.toNNReal ω) -
          diffusionConst μ r * driftAlignedProcess r (N + 1) R u.toNNReal ω *
            (1 - driftAlignedProcess r (N + 1) R u.toNNReal ω) *
            deriv (deriv g) (driftAlignedProcess r (N + 1) R u.toNNReal ω)| =
        |g_N N (Y_shift N u.toNNReal ω) -
          (fwSemigroup hD).toStronglyContinuousSemigroup.generator
            ⟨p.toContinuousMapOn unitInterval, (hasCore_fwSemigroup_poly hD).le_domain hψ⟩
            (η_shift N (Y_shift N u.toNNReal ω))| := by
      rw [hgen_eq]
    exact hpt_eq
  · refine tendsto_const_nhds.congr fun N ↦ ?_
    have hQ := isMarkovGenerator_moranGenerator (hR_nn N)
    have hdyn := integral_mul_dynkin_uniformizedCTMC_eq_zero (moranGenerator (N + 1) R) hQ
      (μ₀ (N + 1)) ts hts hs₁₂
      (fun i σ ↦ f_past i (η_shift N (configCoord r (N + 1) R σ)))
      (fun σ ↦ ψ_N N (configCoord r (N + 1) R σ))
    have hinter : (moranGenerator (N + 1) R *ᵥ fun σ ↦ ψ_N N (configCoord r (N + 1) R σ)) =
        fun σ ↦ g_N N (configCoord r (N + 1) R σ) :=
      funext (moranGenerator_mulVec_comp_configCoord hr_inj (by omega)
        (fun i _ ↦ hR_range i) (ψ_N N))
    rw [hinter] at hdyn
    have hdyn' : ∫ ω, (∏ i, f_past i (η_shift N (Y_shift N (ts i) ω))) *
        (ψ_N N (Y_shift N s₂ ω) - ψ_N N (Y_shift N s₁ ω) -
          ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y_shift N u.toNNReal ω)) ∂(P_shift N) = 0 := by
      simpa only [P_shift, Y_shift, moranLaw_of_nonneg (hR_nn N), moranCoordProcess_def,
        moranPath_def] using hdyn
    exact hdyn'.symm

/-- **Quenched Meyer–Zheng pseudopath convergence**: under `AssumptionOne μ r`, almost surely in
`R`, initial weak convergence of `Š^N(0)` to `ν_init` implies weak convergence of the Meyer–Zheng
pseudopaths of `driftAlignedProcessIcc` to the pseudopath of `fwProcess`. -/
theorem ae_tendstoInDistribution_pseudopath_driftAlignedProcessIcc {μ : PMF ℕ} {r : ℕ → ℝ}
    (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∃ (hR_nn : ∀ i, 0 ≤ R i),
        ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
          (ν_init : ProbabilityMeasure unitInterval),
          (∀ f : C(unitInterval, ℝ),
            Tendsto (fun N ↦ ∫ ω, f (driftAlignedProcessIcc r N R 0 ω) ∂(moranLaw N R (μ₀ N)))
              atTop (𝓝 (∫ s, f s ∂(ν_init : Measure unitInterval)))) →
          let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N)) := fun N ↦
            isProbabilityMeasure_moranLaw (fun i _ ↦ hR_nn i) (μ₀ N)
          TendstoInDistribution
            (fun N ω ↦ pseudopath (driftAlignedProcessIcc r N R · ω)
              ((measurable_driftAlignedProcessIcc r N R).comp
                (measurable_id.prodMk measurable_const)).aemeasurable)
            atTop
            (fun ω ↦ pseudopath (fwProcess (diffusionConst_pos h).le ν_init · ω)
              ((measurable_fwProcess (diffusionConst_pos h).le ν_init).comp
                (measurable_id.prodMk measurable_const)).aemeasurable)
            (fun N ↦ moranLaw N R (μ₀ N))
            (fwPathLaw (diffusionConst_pos h).le ν_init) := by
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_fidi_driftAlignedProcessIcc h]
    with R hR_range hfidi
  refine ⟨fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (h.pos k).le, fun μ₀ _ ν_init hinit ↦ ?_⟩
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (h.pos k).le
  let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N)) := fun N ↦
    isProbabilityMeasure_moranLaw (fun i _ ↦ hR_nn i) (μ₀ N)
  exact tendstoInDistribution_pseudopath_of_fidi
    (μ := fun N ↦ moranLaw N R (μ₀ N))
    (fun N ↦ measurable_driftAlignedProcessIcc r N R)
    (measurable_fwProcess (diffusionConst_pos h).le ν_init)
    (hfidi μ₀ ν_init hinit)

end FidiAndMeyerZheng

/-! ### 3. Skorokhod coupling and window-averaging uniform-on-compacts Term 4 -/

section SkorokhodAndTermFour

private def dyadIdx (k : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊(t : ℝ) * (2 : ℝ) ^ k⌋₊

private def dyadPt (k m : ℕ) : ℝ≥0 :=
  ⟨((m : ℝ) + 1) / (2 : ℝ) ^ k, by positivity⟩

private lemma dyadPt_dyadIdx_bounds (k : ℕ) (t : ℝ≥0) :
    t < dyadPt k (dyadIdx k t) ∧
      (dyadPt k (dyadIdx k t) : ℝ) ≤ (t : ℝ) + (1 / 2 : ℝ) ^ k := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt : (t : ℝ) * (2 : ℝ) ^ k < ((dyadIdx k t : ℝ) + 1) :=
    Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ k)
  have hle : (dyadIdx k t : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ k :=
    Nat.floor_le (mul_nonneg t.coe_nonneg h2k.le)
  refine ⟨NNReal.coe_lt_coe.mp ?_, ?_⟩
  · change (t : ℝ) < ((dyadIdx k t : ℝ) + 1) / (2 : ℝ) ^ k
    rwa [lt_div_iff₀ h2k]
  · change ((dyadIdx k t : ℝ) + 1) / (2 : ℝ) ^ k ≤ (t : ℝ) + (1 / 2 : ℝ) ^ k
    rw [div_le_iff₀ h2k, add_mul, one_div, inv_pow, inv_mul_cancel₀ h2k.ne']
    linarith

private def rcEvalReal (ψ : ProbabilityMeasure (ℝ≥0 × unitInterval)) (t : ℝ≥0) : ℝ :=
  max 0 (min 1 (Filter.limsup (fun k ↦ evalFromPseudopath ψ (dyadPt k (dyadIdx k t))) atTop))

private irreducible_def rcEvalIcc
    (ψ : ProbabilityMeasure (ℝ≥0 × unitInterval)) (t : ℝ≥0) : unitInterval :=
  ⟨rcEvalReal ψ t, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma measurable_rcEvalReal :
    Measurable (fun p : ℝ≥0 × ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ rcEvalReal p.2 p.1) := by
  have hstep (k : ℕ) : Measurable
      (fun p : ℝ≥0 × ProbabilityMeasure (ℝ≥0 × unitInterval) ↦
        evalFromPseudopath p.2 (dyadPt k (dyadIdx k p.1))) := by
    have hg : Measurable
        (fun q : ℕ × ProbabilityMeasure (ℝ≥0 × unitInterval) ↦
          evalFromPseudopath q.2 (dyadPt k q.1)) :=
      measurable_from_prod_countable_right fun m ↦ measurable_evalFromPseudopath (dyadPt k m)
    have hidx : Measurable
        (fun p : ℝ≥0 × ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ dyadIdx k p.1) :=
      Nat.measurable_floor.comp ((measurable_subtype_coe.comp measurable_fst).mul_const _)
    exact hg.comp (hidx.prodMk measurable_snd)
  exact measurable_const.max ((measurable_const (a := (1 : ℝ))).min (Measurable.limsup hstep))

private lemma measurable_rcEvalIcc :
    Measurable (fun p : ℝ≥0 × ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ rcEvalIcc p.2 p.1) := by
  simp_rw [rcEvalIcc_def]
  exact measurable_rcEvalReal.subtype_mk

private lemma rcEvalIcc_pseudopath {w : ℝ≥0 → unitInterval}
    (hw : AEMeasurable w expNNRealMeasure) (hrc : IsRightContinuous w) (t : ℝ≥0) :
    rcEvalIcc (pseudopath w hw) t = w t := by
  apply Subtype.ext
  rw [rcEvalIcc_def]
  change rcEvalReal (pseudopath w hw) t = (w t : ℝ)
  have h12 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hdyad_lim : Tendsto (fun k ↦ dyadPt k (dyadIdx k t)) atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦
      (dyadPt_dyadIdx_bounds k t).1⟩
    rw [← NNReal.tendsto_coe]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h12.const_add (t : ℝ))
      (fun k ↦ (NNReal.coe_lt_coe.mpr (dyadPt_dyadIdx_bounds k t).1).le)
      (fun k ↦ (dyadPt_dyadIdx_bounds k t).2)
  have hw_lim : Tendsto (fun k ↦ (w (dyadPt k (dyadIdx k t)) : ℝ)) atTop (𝓝 (w t : ℝ)) :=
    (continuous_subtype_val.continuousAt.comp_continuousWithinAt (hrc t)).tendsto.comp hdyad_lim
  have hev : (fun k ↦ evalFromPseudopath (pseudopath w hw) (dyadPt k (dyadIdx k t))) =
      fun k ↦ (w (dyadPt k (dyadIdx k t)) : ℝ) :=
    funext fun k ↦ evalFromPseudopath_pseudopath hw hrc _
  rw [rcEvalReal, hev, hw_lim.limsup_eq, min_eq_right (w t).2.2, max_eq_right (w t).2.1]

private def GoodCont (ψ : ProbabilityMeasure (ℝ≥0 × unitInterval)) : Prop :=
  ∀ (K m : ℕ), ∃ (l : ℕ), ∀ (k₁ m₁ k₂ m₂ : ℕ),
    (dyadPt k₁ m₁ : ℝ) ≤ (K : ℝ) + 1 → (dyadPt k₂ m₂ : ℝ) ≤ (K : ℝ) + 1 →
      |(dyadPt k₁ m₁ : ℝ) - (dyadPt k₂ m₂ : ℝ)| ≤ 1 / ((l : ℝ) + 1) →
        |evalFromPseudopath ψ (dyadPt k₁ m₁) - evalFromPseudopath ψ (dyadPt k₂ m₂)| ≤
          1 / ((m : ℝ) + 1)

private lemma measurableSet_goodCont :
    MeasurableSet {ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) | GoodCont ψ} := by
  have hsingle (K m l k₁ m₁ k₂ m₂ : ℕ) :
      MeasurableSet {ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) |
        (dyadPt k₁ m₁ : ℝ) ≤ (K : ℝ) + 1 → (dyadPt k₂ m₂ : ℝ) ≤ (K : ℝ) + 1 →
          |(dyadPt k₁ m₁ : ℝ) - (dyadPt k₂ m₂ : ℝ)| ≤ 1 / ((l : ℝ) + 1) →
            |evalFromPseudopath ψ (dyadPt k₁ m₁) - evalFromPseudopath ψ (dyadPt k₂ m₂)| ≤
              1 / ((m : ℝ) + 1)} := by
    by_cases hp : (dyadPt k₁ m₁ : ℝ) ≤ (K : ℝ) + 1 ∧ (dyadPt k₂ m₂ : ℝ) ≤ (K : ℝ) + 1 ∧
        |(dyadPt k₁ m₁ : ℝ) - (dyadPt k₂ m₂ : ℝ)| ≤ 1 / ((l : ℝ) + 1)
    · have heq : {ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) |
          (dyadPt k₁ m₁ : ℝ) ≤ (K : ℝ) + 1 → (dyadPt k₂ m₂ : ℝ) ≤ (K : ℝ) + 1 →
            |(dyadPt k₁ m₁ : ℝ) - (dyadPt k₂ m₂ : ℝ)| ≤ 1 / ((l : ℝ) + 1) →
              |evalFromPseudopath ψ (dyadPt k₁ m₁) - evalFromPseudopath ψ (dyadPt k₂ m₂)| ≤
                1 / ((m : ℝ) + 1)} =
          {ψ | |evalFromPseudopath ψ (dyadPt k₁ m₁) - evalFromPseudopath ψ (dyadPt k₂ m₂)| ≤
            1 / ((m : ℝ) + 1)} := by
        ext ψ; simp only [mem_ofPred_eq]
        exact ⟨fun h ↦ h hp.1 hp.2.1 hp.2.2, fun h _ _ _ ↦ h⟩
      rw [heq]
      exact measurableSet_le (((measurable_evalFromPseudopath _).sub
        (measurable_evalFromPseudopath _)).norm) measurable_const
    · have heq : {ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) |
          (dyadPt k₁ m₁ : ℝ) ≤ (K : ℝ) + 1 → (dyadPt k₂ m₂ : ℝ) ≤ (K : ℝ) + 1 →
            |(dyadPt k₁ m₁ : ℝ) - (dyadPt k₂ m₂ : ℝ)| ≤ 1 / ((l : ℝ) + 1) →
              |evalFromPseudopath ψ (dyadPt k₁ m₁) - evalFromPseudopath ψ (dyadPt k₂ m₂)| ≤
                1 / ((m : ℝ) + 1)} = univ := by
        ext ψ; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hp
      rw [heq]; exact MeasurableSet.univ
  have heq : {ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) | GoodCont ψ} =
      ⋂ K : ℕ, ⋂ m : ℕ, ⋃ l : ℕ, ⋂ k₁ : ℕ, ⋂ m₁ : ℕ, ⋂ k₂ : ℕ, ⋂ m₂ : ℕ,
        {ψ | (dyadPt k₁ m₁ : ℝ) ≤ (K : ℝ) + 1 → (dyadPt k₂ m₂ : ℝ) ≤ (K : ℝ) + 1 →
          |(dyadPt k₁ m₁ : ℝ) - (dyadPt k₂ m₂ : ℝ)| ≤ 1 / ((l : ℝ) + 1) →
            |evalFromPseudopath ψ (dyadPt k₁ m₁) - evalFromPseudopath ψ (dyadPt k₂ m₂)| ≤
              1 / ((m : ℝ) + 1)} := by ext ψ; simp [GoodCont]
  rw [heq]
  exact MeasurableSet.iInter fun K ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun l ↦
    MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun m₁ ↦ MeasurableSet.iInter fun k₂ ↦
      MeasurableSet.iInter fun m₂ ↦ hsingle K m l k₁ m₁ k₂ m₂

private def contEvalIcc (ψ : ProbabilityMeasure (ℝ≥0 × unitInterval)) (t : ℝ≥0) : unitInterval :=
  by classical exact if GoodCont ψ then rcEvalIcc ψ t else 0

private lemma measurable_contEvalIcc :
    Measurable (fun p : ℝ≥0 × ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ contEvalIcc p.2 p.1) := by
  classical
  exact Measurable.ite (measurableSet_goodCont.preimage measurable_snd) measurable_rcEvalIcc
    measurable_const

private lemma goodCont_pseudopath_of_continuous {w : ℝ≥0 → unitInterval} (hw : Continuous w) :
    GoodCont (pseudopath w hw.measurable.aemeasurable) := by
  have hrc : IsRightContinuous w := fun t ↦ hw.continuousAt.continuousWithinAt
  intro K m
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ≥0) ⟨(K : ℝ) + 1, by positivity⟩)
    (continuous_subtype_val.comp hw).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc
    (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨l, fun k₁ m₁ k₂ m₂ hk₁ hk₂ hdist ↦ ?_⟩
  rw [evalFromPseudopath_pseudopath hw.measurable.aemeasurable hrc,
    evalFromPseudopath_pseudopath hw.measurable.aemeasurable hrc]
  have hm₁ : dyadPt k₁ m₁ ∈ Icc (0 : ℝ≥0) ⟨(K : ℝ) + 1, by positivity⟩ :=
    ⟨bot_le, NNReal.coe_le_coe.mp hk₁⟩
  have hm₂ : dyadPt k₂ m₂ ∈ Icc (0 : ℝ≥0) ⟨(K : ℝ) + 1, by positivity⟩ :=
    ⟨bot_le, NNReal.coe_le_coe.mp hk₂⟩
  have hlt : dist (dyadPt k₁ m₁) (dyadPt k₂ m₂) < δ := by
    rw [NNReal.dist_eq]; exact hdist.trans_lt hl
  exact (Real.dist_eq _ _ ▸ hδ (dyadPt k₁ m₁) hm₁ (dyadPt k₂ m₂) hm₂ hlt).le

private lemma contEvalIcc_pseudopath {w : ℝ≥0 → unitInterval} (hw : Continuous w) (t : ℝ≥0) :
    contEvalIcc (pseudopath w hw.measurable.aemeasurable) t = w t := by
  classical
  have hg := goodCont_pseudopath_of_continuous hw
  change (if GoodCont _ then rcEvalIcc _ t else 0) = w t
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h]
  exact rcEvalIcc_pseudopath hw.measurable.aemeasurable
    (fun s ↦ hw.continuousAt.continuousWithinAt) t

private lemma tendsto_eval_dyad_of_goodCont {ψ : ProbabilityMeasure (ℝ≥0 × unitInterval)}
    (hψ : GoodCont ψ) (t : ℝ≥0) :
    Tendsto (fun k ↦ evalFromPseudopath ψ (dyadPt k (dyadIdx k t))) atTop
      (𝓝 (rcEvalReal ψ t)) := by
  let K : ℕ := ⌊(t : ℝ)⌋₊ + 1
  have htK : (t : ℝ) ≤ (K : ℝ) := by
    dsimp only [K]; push_cast; linarith [Nat.lt_floor_add_one (t : ℝ)]
  have h12 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hcauchy : CauchySeq (fun k ↦ evalFromPseudopath ψ (dyadPt k (dyadIdx k t))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨l, hl⟩ := hψ K m
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp h12) (1 / (2 * ((l : ℝ) + 1))) (by positivity)
    refine ⟨N₀, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    have hb₁ := dyadPt_dyadIdx_bounds k₁ t
    have hb₂ := dyadPt_dyadIdx_bounds k₂ t
    have hpow₁ : (1 / 2 : ℝ) ^ k₁ < 1 / (2 * ((l : ℝ) + 1)) := by
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
        using hN₀ k₁ hk₁
    have hpow₂ : (1 / 2 : ℝ) ^ k₂ < 1 / (2 * ((l : ℝ) + 1)) := by
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
        using hN₀ k₂ hk₂
    have h1_le : (1 / 2 : ℝ) ^ k₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2_le : (1 / 2 : ℝ) ^ k₂ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hd_diff : |(dyadPt k₁ (dyadIdx k₁ t) : ℝ) - (dyadPt k₂ (dyadIdx k₂ t) : ℝ)| ≤
        1 / ((l : ℝ) + 1) := by
      have h1l := NNReal.coe_lt_coe.mpr hb₁.1
      have h2l := NNReal.coe_lt_coe.mpr hb₂.1
      have h2_half : 1 / (2 * ((l : ℝ) + 1)) + 1 / (2 * ((l : ℝ) + 1)) = 1 / ((l : ℝ) + 1) := by
        field_simp; ring
      rw [abs_le]; constructor <;> linarith [hb₁.2, hb₂.2, hpow₁, hpow₂, h2_half]
    have hev_le := hl k₁ (dyadIdx k₁ t) k₂ (dyadIdx k₂ t)
      (by linarith [hb₁.2]) (by linarith [hb₂.2]) hd_diff
    rw [Real.dist_eq]; exact hev_le.trans_lt hm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun k ↦
    (evalFromPseudopath_mem_Icc ψ _).1)
  have hL1 : L ≤ 1 := le_of_tendsto hL (Eventually.of_forall fun k ↦
    (evalFromPseudopath_mem_Icc ψ _).2)
  have hrc : rcEvalReal ψ t = L := by
    rw [rcEvalReal, hL.limsup_eq, min_eq_right hL1, max_eq_right hL0]
  rwa [hrc]

private lemma continuous_contEvalIcc (ψ : ProbabilityMeasure (ℝ≥0 × unitInterval)) :
    Continuous (contEvalIcc ψ) := by
  classical
  by_cases hψ : GoodCont ψ
  · have heq : contEvalIcc ψ = rcEvalIcc ψ := funext fun t ↦ by simp [contEvalIcc, hψ]
    rw [heq, continuous_iff_continuousAt]
    intro t₀
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff (f := rcEvalIcc ψ)).mpr ?_
    change ContinuousAt (fun t ↦ (rcEvalIcc ψ t : ℝ)) t₀
    simp_rw [rcEvalIcc_def]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    let K : ℕ := ⌊(t₀ : ℝ)⌋₊ + 2
    have ht₀K : (t₀ : ℝ) + 1 ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.lt_floor_add_one (t₀ : ℝ)]
    obtain ⟨l, hl⟩ := hψ K m
    refine ⟨min 1 (1 / (2 * ((l : ℝ) + 1))), by positivity, fun t ht ↦ ?_⟩
    have hdist_lt1 : |(t : ℝ) - (t₀ : ℝ)| < 1 :=
      (NNReal.dist_eq t t₀ ▸ ht).trans_le (min_le_left _ _)
    have hdist_ltl : |(t : ℝ) - (t₀ : ℝ)| < 1 / (2 * ((l : ℝ) + 1)) :=
      (NNReal.dist_eq t t₀ ▸ ht).trans_le (min_le_right _ _)
    have htK : (t : ℝ) ≤ (K : ℝ) := by rw [abs_lt] at hdist_lt1; linarith
    have h12 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hdiff_lim := (tendsto_eval_dyad_of_goodCont hψ t).sub
      (tendsto_eval_dyad_of_goodCont hψ t₀)
    have hev_le : ∀ᶠ k in atTop,
        |evalFromPseudopath ψ (dyadPt k (dyadIdx k t)) -
          evalFromPseudopath ψ (dyadPt k (dyadIdx k t₀))| ≤ 1 / ((m : ℝ) + 1) := by
      filter_upwards [eventually_atTop.mpr
        ((Metric.tendsto_atTop.mp h12) (1 / (4 * ((l : ℝ) + 1))) (by positivity))] with k hk
      have hpow : (1 / 2 : ℝ) ^ k < 1 / (4 * ((l : ℝ) + 1)) := by
        simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)] using hk
      have hpow1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb := dyadPt_dyadIdx_bounds k t
      have hb₀ := dyadPt_dyadIdx_bounds k t₀
      have hbl := NNReal.coe_lt_coe.mpr hb.1
      have hb₀l := NNReal.coe_lt_coe.mpr hb₀.1
      refine hl k (dyadIdx k t) k (dyadIdx k t₀)
        (by linarith [hb.2]) (by linarith [hb₀.2]) ?_
      have h4_eq : 1 / (4 * ((l : ℝ) + 1)) + 1 / (4 * ((l : ℝ) + 1)) +
          1 / (2 * ((l : ℝ) + 1)) = 1 / ((l : ℝ) + 1) := by field_simp; ring
      rw [abs_le]; have hdl := abs_lt.mp hdist_ltl
      constructor <;> linarith [hb.2, hb₀.2, hdl.1, hdl.2, h4_eq]
    have hlim_abs := hdiff_lim.abs
    have hbound : |rcEvalReal ψ t - rcEvalReal ψ t₀| ≤ 1 / ((m : ℝ) + 1) :=
      le_of_tendsto hlim_abs hev_le
    rw [Real.dist_eq]; exact hbound.trans_lt hm
  · have heq : contEvalIcc ψ = fun _ ↦ 0 := funext fun t ↦ by simp [contEvalIcc, hψ]
    rw [heq]; exact continuous_const

private lemma ae_eq_of_map_eq_and_forall_mem {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure unitInterval} {X : Ω → E} {Y : unitInterval → E}
    (hX : Measurable X) (hY : Measurable Y) (hmap : Q.map Y = P.map X)
    {S : Set E} (hS : MeasurableSet S) (hall : ∀ ω, X ω ∈ S) :
    ∀ᵐ u ∂Q, Y u ∈ S := by
  rw [ae_iff, show {u | Y u ∉ S} = Y ⁻¹' Sᶜ from rfl, ← Measure.map_apply hY hS.compl, hmap,
    Measure.map_apply hX hS.compl, show X ⁻¹' Sᶜ = ∅ by ext ω; simp [hall ω], measure_empty]

private lemma integrable_sq_sub_icc {X Y : unitInterval → unitInterval}
    (hX : Measurable X) (hY : Measurable Y) :
    Integrable (fun u : unitInterval ↦ ((X u : ℝ) - (Y u : ℝ)) ^ 2) :=
  Integrable.of_bound
    (((continuous_subtype_val.measurable.comp hX).sub
      (continuous_subtype_val.measurable.comp hY)).pow_const 2).aestronglyMeasurable
    1 (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(X u).2.1, (X u).2.2, (Y u).2.1, (Y u).2.2])

private lemma integrable_abs_sub_icc {X Y : unitInterval → unitInterval}
    (hX : Measurable X) (hY : Measurable Y) :
    Integrable (fun u : unitInterval ↦ |(X u : ℝ) - (Y u : ℝ)|) :=
  Integrable.of_bound
    (((continuous_subtype_val.measurable.comp hX).sub
      (continuous_subtype_val.measurable.comp hY)).norm).aestronglyMeasurable
    1 (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.mpr ⟨by linarith [(X u).2.1, (Y u).2.2], by linarith [(X u).2.2, (Y u).2.1]⟩)

private lemma tendstoUniformlyOn_sq_term4_window {S_tilde_N : ℕ → ℝ≥0 → unitInterval → unitInterval}
    {S_tilde : ℝ≥0 → unitInterval → unitInterval}
    (hSN_meas : ∀ N, Measurable (Function.uncurry (S_tilde_N N)))
    (hS_meas : Measurable (Function.uncurry S_tilde))
    {M_D D : ℝ} (hM_D0 : 0 ≤ M_D) (hD : 0 ≤ D)
    (hinc_N : ∀ {N : ℕ}, 1 ≤ N → ∀ (s t : ℝ≥0),
      ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde_N N s u : ℝ)) ^ 2 ≤
        2 * M_D * |(t : ℝ) - (s : ℝ)|)
    (hinc_fw : ∀ (s t : ℝ≥0),
      ∫ u : unitInterval, ((S_tilde t u : ℝ) - (S_tilde s u : ℝ)) ^ 2 ≤
        2 * D * |(t : ℝ) - (s : ℝ)|)
    (hL2_time : Tendsto (fun N ↦ ∫ u : unitInterval,
      (∫ w, ((S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)) ^ 2 ∂expNNRealMeasure)) atTop (𝓝 0))
    {K : Set ℝ≥0} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N t ↦ ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2)
      (fun _ ↦ 0) atTop K := by
  let hSN_t (N : ℕ) (t : ℝ≥0) : Measurable (S_tilde_N N t) :=
    (hSN_meas N).comp (measurable_const.prodMk measurable_id)
  let hS_t (t : ℝ≥0) : Measurable (S_tilde t) :=
    hS_meas.comp (measurable_const.prodMk measurable_id)
  let J : ℕ → ℝ≥0 → ℝ := fun N t ↦
    ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2
  have hJ_nn (N : ℕ) (t : ℝ≥0) : 0 ≤ J N t := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ_fubini (N : ℕ) :
      ∫ w, J N w ∂expNNRealMeasure =
        ∫ u : unitInterval,
          ∫ w, ((S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)) ^ 2 ∂expNNRealMeasure := by
    have hprod_int : Integrable
        (Function.uncurry fun w (u : unitInterval) ↦
          ((S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)) ^ 2)
        (expNNRealMeasure.prod (volume : Measure unitInterval)) :=
      Integrable.of_bound
        (((continuous_subtype_val.measurable.comp (hSN_meas N)).sub
          (continuous_subtype_val.measurable.comp hS_meas)).pow_const 2).aestronglyMeasurable
        1 (Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [(S_tilde_N N p.1 p.2).2.1, (S_tilde_N N p.1 p.2).2.2,
            (S_tilde p.1 p.2).2.1, (S_tilde p.1 p.2).2.2])
    exact MeasureTheory.integral_integral_swap hprod_int
  obtain ⟨T_max, hT_max⟩ := bddAbove_def.mp hK.bddAbove
  set C_inc : ℝ := max 1 (6 * (M_D + D))
  have hC_pos : 0 < C_inc := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ≥0 := ⟨min 1 (ε / (4 * C_inc)),
    le_min zero_le_one (div_nonneg hε.le (by linarith [hC_pos]))⟩
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by
    dsimp only [δ]; exact lt_min one_pos (div_pos hε (by positivity))
  have hCδ : C_inc * (δ : ℝ) ≤ ε / 4 := by
    calc C_inc * (δ : ℝ) ≤ C_inc * (ε / (4 * C_inc)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = ε / 4 := by field_simp [hC_pos.ne']
  set α : ℝ := Real.exp (-(T_max : ℝ)) * (1 - Real.exp (-(δ : ℝ)))
  have h1exp_pos : 0 < 1 - Real.exp (-(δ : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hα_pos : 0 < α := mul_pos (Real.exp_pos _) h1exp_pos
  have hJ_int_tend : Tendsto (fun N ↦ ∫ w, J N w ∂expNNRealMeasure) atTop (𝓝 0) := by
    simp_rw [hJ_fubini]; exact hL2_time
  filter_upwards [eventually_ge_atTop 1,
    eventually_atTop.mpr ((Metric.tendsto_atTop.mp hJ_int_tend) (α * ε / 6) (by positivity))]
    with N hN hJN t htK
  have ht_le : t ≤ T_max := hT_max t htK
  let It : Set ℝ≥0 := Ico t (t + δ)
  have hmeas_It : expNNRealMeasure.real It =
      Real.exp (-(t : ℝ)) * (1 - Real.exp (-(δ : ℝ))) := by
    rw [expNNRealMeasure_real_Ico le_self_add, NNReal.coe_add, neg_add, Real.exp_add]; ring
  have hα_le : α ≤ expNNRealMeasure.real It := by
    rw [hmeas_It]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr ht_le))) h1exp_pos.le
  have hIt_pos : 0 < expNNRealMeasure.real It := lt_of_lt_of_le hα_pos hα_le
  have hpt_w : ∀ w ∈ It, J N t ≤ C_inc * (δ : ℝ) + 3 * J N w := by
    intro w hw
    have htw_le : |(t : ℝ) - (w : ℝ)| ≤ (δ : ℝ) := by
      have h1 := NNReal.coe_le_coe.mpr hw.1
      have h2 : (w : ℝ) < (t : ℝ) + (δ : ℝ) := by
        simpa only [NNReal.coe_add] using NNReal.coe_lt_coe.mpr hw.2
      rw [abs_le]; constructor <;> linarith
    have htri_int : J N t ≤
        3 * (∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde_N N w u : ℝ)) ^ 2) +
          3 * J N w +
          3 * (∫ u : unitInterval, ((S_tilde w u : ℝ) - (S_tilde t u : ℝ)) ^ 2) := by
      have h1_int := integrable_sq_sub_icc (hSN_t N t) (hSN_t N w)
      have h2_int := integrable_sq_sub_icc (hSN_t N w) (hS_t w)
      have h3_int := integrable_sq_sub_icc (hS_t w) (hS_t t)
      have hsum_int := ((h1_int.const_mul 3).add (h2_int.const_mul 3)).add (h3_int.const_mul 3)
      refine (integral_mono (integrable_sq_sub_icc (hSN_t N t) (hS_t t)) hsum_int
        fun u ↦ ?_).trans_eq ?_
      · dsimp only [Pi.add_apply]
        set a := (S_tilde_N N t u : ℝ) - (S_tilde_N N w u : ℝ)
        set b := (S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)
        set c := (S_tilde w u : ℝ) - (S_tilde t u : ℝ)
        have habc : (S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ) = a + b + c := by
          dsimp only [a, b, c]; ring
        rw [habc]; nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
      · dsimp only [J]
        calc (∫ u : unitInterval,
            3 * ((S_tilde_N N t u : ℝ) - (S_tilde_N N w u : ℝ)) ^ 2 +
              3 * ((S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)) ^ 2 +
              3 * ((S_tilde w u : ℝ) - (S_tilde t u : ℝ)) ^ 2)
            = (∫ u : unitInterval,
                3 * ((S_tilde_N N t u : ℝ) - (S_tilde_N N w u : ℝ)) ^ 2 +
                  3 * ((S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)) ^ 2) +
                (∫ u : unitInterval, 3 * ((S_tilde w u : ℝ) - (S_tilde t u : ℝ)) ^ 2) :=
              integral_add ((h1_int.const_mul 3).add (h2_int.const_mul 3)) (h3_int.const_mul 3)
          _ = (∫ u : unitInterval, 3 * ((S_tilde_N N t u : ℝ) - (S_tilde_N N w u : ℝ)) ^ 2) +
                (∫ u : unitInterval, 3 * ((S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)) ^ 2) +
                (∫ u : unitInterval, 3 * ((S_tilde w u : ℝ) - (S_tilde t u : ℝ)) ^ 2) := by
              rw [integral_add (h1_int.const_mul 3) (h2_int.const_mul 3)]
          _ = 3 * (∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde_N N w u : ℝ)) ^ 2) +
                3 * (∫ u : unitInterval, ((S_tilde_N N w u : ℝ) - (S_tilde w u : ℝ)) ^ 2) +
                3 * (∫ u : unitInterval, ((S_tilde w u : ℝ) - (S_tilde t u : ℝ)) ^ 2) := by
              rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hb1 := (hinc_N hN w t).trans (mul_le_mul_of_nonneg_left htw_le (by positivity))
    have hb3 := (hinc_fw t w).trans
      (mul_le_mul_of_nonneg_left (abs_sub_comm (t : ℝ) (w : ℝ) ▸ htw_le) (by positivity))
    have hC_ge : 6 * (M_D + D) ≤ C_inc := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hC_ge hδ_pos.le]
  have hJ_meas : Measurable (J N) :=
    (((continuous_subtype_val.measurable.comp (hSN_meas N)).sub
      (continuous_subtype_val.measurable.comp hS_meas)).pow_const
        2).stronglyMeasurable.integral_prod_right.measurable
  have hJ_exp_int : Integrable (J N) expNNRealMeasure :=
    integrable_of_bounded_expNNRealMeasure hJ_meas.aestronglyMeasurable (C := (1 : ℝ)) fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hJ_nn N w)]
      exact (integral_mono (integrable_sq_sub_icc (hSN_t N w) (hS_t w)) (integrable_const (1 : ℝ))
        fun u ↦ by nlinarith [(S_tilde_N N w u).2.1, (S_tilde_N N w u).2.2,
          (S_tilde w u).2.1, (S_tilde w u).2.2]).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
  have havg : expNNRealMeasure.real It * J N t ≤
      expNNRealMeasure.real It * (C_inc * (δ : ℝ)) + 3 * ∫ w, J N w ∂expNNRealMeasure := by
    have hset := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      ((integrableOn_const (measure_ne_top _ _)).add (hJ_exp_int.integrableOn.const_mul 3))
      measurableSet_Ico fun w hw ↦ show (fun _ ↦ J N t) w ≤
        (fun _ ↦ C_inc * (δ : ℝ)) w + (fun y ↦ 3 * J N y) w from hpt_w w hw
    change (∫ _ in It, J N t ∂expNNRealMeasure) ≤
      (∫ w in It, ((fun _ ↦ C_inc * (δ : ℝ)) w + 3 * J N w) ∂expNNRealMeasure) at hset
    rw [setIntegral_const, smul_eq_mul,
      integral_add (integrableOn_const (measure_ne_top _ _))
        (hJ_exp_int.integrableOn.const_mul 3),
      setIntegral_const, smul_eq_mul, integral_const_mul] at hset
    have hle_univ : ∫ w in It, J N w ∂expNNRealMeasure ≤ ∫ w, J N w ∂expNNRealMeasure :=
      setIntegral_le_integral hJ_exp_int (Eventually.of_forall fun w ↦ hJ_nn N w)
    linarith
  have hJN_nn : 0 ≤ ∫ w, J N w ∂expNNRealMeasure := integral_nonneg fun w ↦ hJ_nn N w
  have hJN_lt : ∫ w, J N w ∂expNNRealMeasure < α * ε / 6 := by
    simpa [Real.dist_eq, abs_of_nonneg hJN_nn] using hJN
  have hdiv : J N t ≤ C_inc * (δ : ℝ) + 3 * (∫ w, J N w ∂expNNRealMeasure) / α := by
    have h1 : J N t ≤ C_inc * (δ : ℝ) +
        3 * (∫ w, J N w ∂expNNRealMeasure) / expNNRealMeasure.real It := by
      rw [← le_div_iff₀' hIt_pos] at havg
      exact havg.trans_eq (by field_simp [hIt_pos.ne'])
    have hdiv_le : 3 * (∫ w, J N w ∂expNNRealMeasure) / expNNRealMeasure.real It ≤
        3 * (∫ w, J N w ∂expNNRealMeasure) / α :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hJN_nn) hα_pos hα_le
    linarith [h1, hdiv_le]
  change dist 0 (J N t) < ε
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hJ_nn N t)]
  have hterm2 : 3 * (∫ w, J N w ∂expNNRealMeasure) / α < ε / 2 := by
    rw [div_lt_iff₀ hα_pos]; linarith
  linarith

private lemma tendstoUniformlyOn_abs_and_lp_of_sq
    {μ : PMF ℕ} {S_tilde_N : ℕ → ℝ≥0 → unitInterval → unitInterval}
    {S_tilde : ℝ≥0 → unitInterval → unitInterval}
    (hSN_meas : ∀ N, Measurable (Function.uncurry (S_tilde_N N)))
    (hS_meas : Measurable (Function.uncurry S_tilde))
    {K : Set ℝ≥0}
    (hJ_unif : TendstoUniformlyOn
      (fun N t ↦ ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2)
      (fun _ ↦ 0) atTop K) :
    TendstoUniformlyOn
      (fun N t ↦ ∫ u : unitInterval, |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|)
      (fun _ ↦ 0) atTop K ∧
    TendstoUniformlyOn
      (fun N t ↦ ∫ u : unitInterval,
        ‖(S_tilde_N N t u : ℝ) • rateWeightLp μ - (S_tilde t u : ℝ) • rateWeightLp μ‖)
      (fun _ ↦ 0) atTop K := by
  let hSN_t (N : ℕ) (t : ℝ≥0) : Measurable (S_tilde_N N t) :=
    (hSN_meas N).comp (measurable_const.prodMk measurable_id)
  let hS_t (t : ℝ≥0) : Measurable (S_tilde t) :=
    hS_meas.comp (measurable_const.prodMk measurable_id)
  have hL1_unif : TendstoUniformlyOn
      (fun N t ↦ ∫ u : unitInterval, |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|)
      (fun _ ↦ 0) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hJ_unif) (ε ^ 2) (sq_pos_of_pos hε)]
      with N hN t htK
    have hJt : (∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2) < ε ^ 2 := by
      have hN' := hN t htK
      rwa [Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hN'
    set m : ℝ := ∫ u : unitInterval, |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|
    have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
    have hJ_int := integrable_sq_sub_icc (hSN_t N t) (hS_t t)
    have habs_int := integrable_abs_sub_icc (hSN_t N t) (hS_t t)
    have hcs : m ^ 2 ≤ ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2 := by
      have hvar : 0 ≤ ∫ u : unitInterval,
          (|(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)| - m) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun u : unitInterval ↦
            (|(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)| - m) ^ 2) =
          fun u ↦ (((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2 -
            2 * m * |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|) + m ^ 2 :=
        funext fun u ↦ by rw [← sq_abs ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ))]; ring
      rw [hexp, integral_add (f := fun u : unitInterval ↦
          ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2 -
            2 * m * |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|)
          (g := fun _ ↦ m ^ 2) (hJ_int.sub (habs_int.const_mul (2 * m)))
          (integrable_const (m ^ 2)),
        integral_sub (f := fun u : unitInterval ↦ ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2)
          (g := fun u : unitInterval ↦ 2 * m * |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|)
          hJ_int (habs_int.const_mul (2 * m)),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
      nlinarith
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hm_nn]
    exact lt_of_not_ge fun hge ↦ by nlinarith [hcs, hJt]
  refine ⟨hL1_unif, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hL1_unif) ε hε] with N hN t htK
  have hL1t : (∫ u : unitInterval, |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|) < ε := by
    have hN' := hN t htK
    rwa [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hN'
  have hpt (u : unitInterval) :
      ‖(S_tilde_N N t u : ℝ) • rateWeightLp μ - (S_tilde t u : ℝ) • rateWeightLp μ‖ ≤
        |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)| := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_rateWeightLp_le_one μ)
  have hfun_eq : (fun u : unitInterval ↦
      ‖(S_tilde_N N t u : ℝ) • rateWeightLp μ - (S_tilde t u : ℝ) • rateWeightLp μ‖) =
      fun u ↦ |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)| * ‖rateWeightLp μ‖ :=
    funext fun u ↦ by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hnorm_int : Integrable (fun u : unitInterval ↦
      ‖(S_tilde_N N t u : ℝ) • rateWeightLp μ - (S_tilde t u : ℝ) • rateWeightLp μ‖) := by
    rw [hfun_eq]
    exact (integrable_abs_sub_icc (hSN_t N t) (hS_t t)).mul_const _
  rw [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (integral_mono hnorm_int (integrable_abs_sub_icc (hSN_t N t) (hS_t t)) hpt).trans_lt hL1t

private lemma coupling_l2_time_tendsto_of_pseudopath
    {Y : ℕ → unitInterval → ProbabilityMeasure (ℝ≥0 × unitInterval)}
    {Y₀ : unitInterval → ProbabilityMeasure (ℝ≥0 × unitInterval)}
    {S_tilde_N : ℕ → ℝ≥0 → unitInterval → unitInterval}
    {S_tilde : ℝ≥0 → unitInterval → unitInterval}
    (hSN_meas : ∀ N, Measurable (Function.uncurry (S_tilde_N N)))
    (hS_meas : Measurable (Function.uncurry S_tilde))
    (hS_cont : ∀ u, Continuous (fun t ↦ S_tilde t u))
    (hY_ae : ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun N ↦ Y N u) atTop (𝓝 (Y₀ u)))
    (hae_rc : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ N,
      pseudopath (fun t ↦ S_tilde_N N t u)
        ((hSN_meas N).comp (measurable_id.prodMk measurable_const)).aemeasurable = Y N u)
    (hae_cont : ∀ᵐ u ∂(volume : Measure unitInterval),
      pseudopath (fun t ↦ S_tilde t u) (hS_cont u).measurable.aemeasurable = Y₀ u) :
    Tendsto (fun N ↦ ∫ u : unitInterval,
      (∫ t, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2 ∂expNNRealMeasure))
      atTop (𝓝 0) := by
  have hae_u : ∀ᵐ u ∂(volume : Measure unitInterval),
      Tendsto (fun N ↦ ∫ t, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2 ∂expNNRealMeasure)
        atTop (𝓝 0) := by
    filter_upwards [hY_ae, hae_rc, hae_cont] with u hYu hrc_u hcont_u
    refine tendsto_integral_sq_sub_of_tendsto_pseudopath
      (fun N ↦ ((hSN_meas N).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      (hS_cont u) ?_
    simpa only [hrc_u, hcont_u] using hYu
  have hjoint_sq (N : ℕ) : Measurable (fun p : ℝ≥0 × unitInterval ↦
      ((S_tilde_N N p.1 p.2 : ℝ) - (S_tilde p.1 p.2 : ℝ)) ^ 2) :=
    ((continuous_subtype_val.measurable.comp (hSN_meas N)).sub
      (continuous_subtype_val.measurable.comp hS_meas)).pow_const 2
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (hjoint_sq N).stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
    (integrable_const 1)
    (fun N ↦ Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hint : Integrable
          (fun t ↦ ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2) expNNRealMeasure :=
        integrable_of_bounded_expNNRealMeasure
          ((hjoint_sq N).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (C := (1 : ℝ)) fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [(S_tilde_N N t u).2.1, (S_tilde_N N t u).2.2,
              (S_tilde t u).2.1, (S_tilde t u).2.2]
      exact (integral_mono hint (integrable_const (1 : ℝ)) fun t ↦ by
        nlinarith [(S_tilde_N N t u).2.1, (S_tilde_N N t u).2.2,
          (S_tilde t u).2.1, (S_tilde t u).2.2]).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
    hae_u

private lemma map_rcEvalIcc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → unitInterval} (hX : Measurable (Function.uncurry X))
    (hrc : ∀ ω, IsRightContinuous (X · ω))
    {Y : unitInterval → ProbabilityMeasure (ℝ≥0 × unitInterval)} (hY : Measurable Y)
    (hY_law : (volume : Measure unitInterval).map Y =
      P.map fun ω ↦ pseudopath (X · ω)
        (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :
    (volume : Measure unitInterval).map (fun u t ↦ rcEvalIcc (Y u) t) =
      P.map (fun ω t ↦ X t ω) := by
  have hrc_pi : Measurable
      (fun ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ fun t : ℝ≥0 ↦ rcEvalIcc ψ t) := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    have hpair : Measurable
        (fun ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ (t, ψ)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using measurable_rcEvalIcc.comp hpair
  have hΨ : Measurable (fun ω ↦ pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :=
    measurable_pseudopath_of_uncurry hX
  have h1 : (volume : Measure unitInterval).map (fun u t ↦ rcEvalIcc (Y u) t) =
      ((volume : Measure unitInterval).map Y).map (fun ψ t ↦ rcEvalIcc ψ t) :=
    (Measure.map_map hrc_pi hY).symm
  have hfun : ((fun ψ t ↦ rcEvalIcc ψ t) ∘ fun ω ↦ pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) = fun ω t ↦ X t ω :=
    funext fun ω ↦ funext fun t ↦ rcEvalIcc_pseudopath _ (hrc ω) t
  rw [h1, hY_law, Measure.map_map hrc_pi hΨ, hfun]

private lemma map_contEvalIcc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → unitInterval} (hX : Measurable (Function.uncurry X))
    (hcont : ∀ ω, Continuous (X · ω))
    {Y : unitInterval → ProbabilityMeasure (ℝ≥0 × unitInterval)} (hY : Measurable Y)
    (hY_law : (volume : Measure unitInterval).map Y =
      P.map fun ω ↦ pseudopath (X · ω)
        (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :
    (volume : Measure unitInterval).map (fun u t ↦ contEvalIcc (Y u) t) =
      P.map (fun ω t ↦ X t ω) := by
  have hcont_pi : Measurable
      (fun ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ fun t : ℝ≥0 ↦ contEvalIcc ψ t) := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    have hpair : Measurable
        (fun ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) ↦ (t, ψ)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using measurable_contEvalIcc.comp hpair
  have hΨ : Measurable (fun ω ↦ pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :=
    measurable_pseudopath_of_uncurry hX
  have h1 : (volume : Measure unitInterval).map (fun u t ↦ contEvalIcc (Y u) t) =
      ((volume : Measure unitInterval).map Y).map (fun ψ t ↦ contEvalIcc ψ t) :=
    (Measure.map_map hcont_pi hY).symm
  have hfun : ((fun ψ t ↦ contEvalIcc ψ t) ∘ fun ω ↦ pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) = fun ω t ↦ X t ω := by
    funext ω t
    have hcongr : pseudopath (X · ω)
        (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable =
        pseudopath (X · ω) (hcont ω).measurable.aemeasurable :=
      pseudopath_congr_ae _ _ (Eventually.of_forall fun _ ↦ rfl)
    change contEvalIcc (pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) t = X t ω
    rw [hcongr]; exact contEvalIcc_pseudopath (hcont ω) t
  rw [h1, hY_law, Measure.map_map hcont_pi hΨ, hfun]

private lemma ae_pseudopath_rcEvalIcc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → unitInterval} (hX : Measurable (Function.uncurry X))
    (hrc : ∀ ω, IsRightContinuous (X · ω))
    {Y : unitInterval → ProbabilityMeasure (ℝ≥0 × unitInterval)} (hY : Measurable Y)
    (hY_law : (volume : Measure unitInterval).map Y =
      P.map fun ω ↦ pseudopath (X · ω)
        (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :
    ∀ᵐ u ∂(volume : Measure unitInterval),
      pseudopath (fun t ↦ rcEvalIcc (Y u) t)
        ((measurable_rcEvalIcc.comp (measurable_fst.prodMk (hY.comp measurable_snd))).comp
          (measurable_id.prodMk measurable_const)).aemeasurable = Y u := by
  have hΨ : Measurable (fun ω ↦ pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :=
    measurable_pseudopath_of_uncurry hX
  have hΦ : Measurable (fun ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) ↦
      pseudopath (rcEvalIcc ψ)
        (measurable_rcEvalIcc.comp (measurable_id.prodMk measurable_const)).aemeasurable) :=
    measurable_pseudopath_of_uncurry measurable_rcEvalIcc
  have hmem := ae_eq_of_map_eq_and_forall_mem hΨ hY hY_law
    (measurableSet_eq_fun hΦ measurable_id) fun ω ↦
      pseudopath_congr_ae _ _ (Eventually.of_forall fun t ↦ rcEvalIcc_pseudopath _ (hrc ω) t)
  filter_upwards [hmem] with u hu
  exact (pseudopath_congr_ae _ _ (Eventually.of_forall fun _ ↦ rfl)).trans hu

private lemma ae_pseudopath_contEvalIcc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → unitInterval} (hX : Measurable (Function.uncurry X))
    (hcont : ∀ ω, Continuous (X · ω))
    {Y : unitInterval → ProbabilityMeasure (ℝ≥0 × unitInterval)} (hY : Measurable Y)
    (hY_law : (volume : Measure unitInterval).map Y =
      P.map fun ω ↦ pseudopath (X · ω)
        (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :
    ∀ᵐ u ∂(volume : Measure unitInterval),
      pseudopath (fun t ↦ contEvalIcc (Y u) t)
        ((measurable_contEvalIcc.comp (measurable_fst.prodMk (hY.comp measurable_snd))).comp
          (measurable_id.prodMk measurable_const)).aemeasurable = Y u := by
  have hΨ : Measurable (fun ω ↦ pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :=
    measurable_pseudopath_of_uncurry hX
  have hΦ : Measurable (fun ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) ↦
      pseudopath (contEvalIcc ψ)
        (measurable_contEvalIcc.comp (measurable_id.prodMk measurable_const)).aemeasurable) :=
    measurable_pseudopath_of_uncurry measurable_contEvalIcc
  have hmem := ae_eq_of_map_eq_and_forall_mem hΨ hY hY_law
    (measurableSet_eq_fun hΦ measurable_id) fun ω ↦ by
      have hcongr : pseudopath (X · ω)
          (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable =
          pseudopath (X · ω) (hcont ω).measurable.aemeasurable :=
        pseudopath_congr_ae _ _ (Eventually.of_forall fun _ ↦ rfl)
      exact (pseudopath_congr_ae _ _ (Eventually.of_forall fun t ↦ by
        rw [hcongr]; exact contEvalIcc_pseudopath (hcont ω) t)).trans hcongr.symm
  filter_upwards [hmem] with u hu
  exact (pseudopath_congr_ae _ _ (Eventually.of_forall fun _ ↦ rfl)).trans hu

private lemma coupling_sq_inc_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → unitInterval} {S_cop : ℝ≥0 → unitInterval → unitInterval}
    (hS_cop : Measurable (Function.uncurry S_cop))
    (hX : ∀ q, Measurable (X q))
    (hlaw : (volume : Measure unitInterval).map (fun u t ↦ S_cop t u) = P.map (fun ω t ↦ X t ω))
    {C : ℝ} {s t : ℝ≥0}
    (hbd : ∫ ω, ((X t ω : ℝ) - (X s ω : ℝ)) ^ 2 ∂P ≤ C) :
    ∫ u : unitInterval, ((S_cop t u : ℝ) - (S_cop s u : ℝ)) ^ 2 ≤ C := by
  let φ : (ℝ≥0 → unitInterval) → ℝ := fun path ↦ ((path t : ℝ) - (path s : ℝ)) ^ 2
  have hφ : Measurable φ :=
    ((continuous_subtype_val.measurable.comp (measurable_pi_apply t)).sub
      (continuous_subtype_val.measurable.comp (measurable_pi_apply s))).pow_const 2
  have hpath_u : Measurable (fun u : unitInterval ↦ fun q : ℝ≥0 ↦ S_cop q u) :=
    measurable_pi_iff.mpr fun q ↦ by
      simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
        hS_cop.comp (measurable_const.prodMk measurable_id)
  have hpath_ω : Measurable (fun ω : Ω ↦ fun q : ℝ≥0 ↦ X q ω) :=
    measurable_pi_iff.mpr hX
  have heq : (∫ u : unitInterval, φ (fun q ↦ S_cop q u)) =
      ∫ ω, φ (fun q ↦ X q ω) ∂P := by
    rw [← integral_map hpath_u.aemeasurable hφ.aestronglyMeasurable, hlaw,
      integral_map hpath_ω.aemeasurable hφ.aestronglyMeasurable]
  exact heq.le.trans hbd

private lemma exists_coupling_term4_fixed {μ : PMF ℕ} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {R : ℕ → ℝ} (hR_range : ∀ i, R i ∈ Set.range r)
    (hDN : Tendsto (fun N ↦ empDiffusionConst r N R) atTop (𝓝 (diffusionConst μ r)))
    (hD : 0 ≤ diffusionConst μ r) (μ₀ : ∀ N, Measure (MoranConfig N))
    [∀ N, IsProbabilityMeasure (μ₀ N)]
    [∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N))]
    (ν_init : ProbabilityMeasure unitInterval)
    (hMZ :
      TendstoInDistribution
        (fun N ω ↦ pseudopath (driftAlignedProcessIcc r N R · ω)
          ((measurable_driftAlignedProcessIcc r N R).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
        atTop
        (fun ω ↦ pseudopath (fwProcess hD ν_init · ω)
          ((measurable_fwProcess hD ν_init).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
        (fun N ↦ moranLaw N R (μ₀ N)) (fwPathLaw hD ν_init)) :
    ∃ (S_tilde_N : ℕ → ℝ≥0 → unitInterval → unitInterval)
      (S_tilde : ℝ≥0 → unitInterval → unitInterval),
      (∀ N, Measurable (Function.uncurry (S_tilde_N N))) ∧
      Measurable (Function.uncurry S_tilde) ∧
      (∀ u, Continuous (fun t ↦ S_tilde t u)) ∧
      (∀ N, (volume : Measure unitInterval).map (fun u t ↦ S_tilde_N N t u) =
        (moranLaw N R (μ₀ N)).map (fun ω t ↦ driftAlignedProcessIcc r N R t ω)) ∧
      (volume : Measure unitInterval).map (fun u t ↦ S_tilde t u) =
        (fwPathLaw hD ν_init).map (fun ω t ↦ fwProcess hD ν_init t ω) ∧
      Tendsto (fun N ↦ ∫ u : unitInterval,
        (∫ t, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2 ∂expNNRealMeasure))
        atTop (𝓝 0) ∧
      ∀ ⦃K : Set ℝ≥0⦄, IsCompact K →
        TendstoUniformlyOn
          (fun N t ↦ ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2)
          (fun _ ↦ 0) atTop K ∧
        TendstoUniformlyOn
          (fun N t ↦ ∫ u : unitInterval, |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|)
          (fun _ ↦ 0) atTop K ∧
        TendstoUniformlyOn
          (fun N t ↦ ∫ u : unitInterval,
            ‖(S_tilde_N N t u : ℝ) • rateWeightLp μ - (S_tilde t u : ℝ) • rateWeightLp μ‖)
          (fun _ ↦ 0) atTop K := by
  obtain ⟨Y, Y₀, hY_meas, hY₀_meas, hY_law, hY₀_law, hY_ae⟩ :=
    exists_ae_tendsto_of_tendsto_probabilityMeasure_nnreal_prod_unitInterval hMZ.tendsto
  let S_tilde_N : ℕ → ℝ≥0 → unitInterval → unitInterval := fun N t u ↦ rcEvalIcc (Y N u) t
  let S_tilde : ℝ≥0 → unitInterval → unitInterval := fun t u ↦ contEvalIcc (Y₀ u) t
  have hSN_meas (N : ℕ) : Measurable (Function.uncurry (S_tilde_N N)) := by
    simpa only [Function.uncurry_def, Function.comp_def] using
      measurable_rcEvalIcc.comp (measurable_fst.prodMk ((hY_meas N).comp measurable_snd))
  have hS_meas : Measurable (Function.uncurry S_tilde) := by
    simpa only [Function.uncurry_def, Function.comp_def] using
      measurable_contEvalIcc.comp (measurable_fst.prodMk (hY₀_meas.comp measurable_snd))
  have hS_cont (u : unitInterval) : Continuous (fun t ↦ S_tilde t u) :=
    continuous_contEvalIcc (Y₀ u)
  have hlaw_N (N : ℕ) := map_rcEvalIcc_eq (measurable_driftAlignedProcessIcc r N R)
    (isRightContinuous_driftAlignedProcessIcc r N R) (hY_meas N) (hY_law N)
  have hlaw_fw := map_contEvalIcc_eq (measurable_fwProcess hD ν_init)
    (continuous_fwProcess hD ν_init) hY₀_meas hY₀_law
  have hae_rc : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ N,
      pseudopath (fun t ↦ S_tilde_N N t u)
        ((hSN_meas N).comp (measurable_id.prodMk measurable_const)).aemeasurable = Y N u :=
    ae_all_iff.mpr fun N ↦ ae_pseudopath_rcEvalIcc_eq (measurable_driftAlignedProcessIcc r N R)
      (isRightContinuous_driftAlignedProcessIcc r N R) (hY_meas N) (hY_law N)
  have hae_cont : ∀ᵐ u ∂(volume : Measure unitInterval),
      pseudopath (fun t ↦ S_tilde t u) (hS_cont u).measurable.aemeasurable = Y₀ u := by
    filter_upwards [ae_pseudopath_contEvalIcc_eq (measurable_fwProcess hD ν_init)
      (continuous_fwProcess hD ν_init) hY₀_meas hY₀_law] with u hu
    exact (pseudopath_congr_ae _ _ (Eventually.of_forall fun _ ↦ rfl)).trans hu
  have hL2_time_tendsto := coupling_l2_time_tendsto_of_pseudopath
    hSN_meas hS_meas hS_cont hY_ae hae_rc hae_cont
  obtain ⟨M_D, hM_D⟩ := (hDN.abs.bddAbove_range).exists_ge 0
  have hinc_N {N : ℕ} (hN : 1 ≤ N) (s t : ℝ≥0) :
      ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde_N N s u : ℝ)) ^ 2 ≤
        2 * M_D * |(t : ℝ) - (s : ℝ)| := by
    have hDN_le : empDiffusionConst r N R ≤ M_D := (le_abs_self _).trans (hM_D.2 _ ⟨N, rfl⟩)
    exact coupling_sq_inc_of_map_eq (hSN_meas N) (measurable_driftAlignedProcessIcc_eval r N R)
      (hlaw_N N) ((integral_sq_sub_driftAlignedProcessIcc_le hr_pos hr_inj hN
        (fun i _ ↦ hR_range i) (μ₀ N) s t).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDN_le zero_le_two) (abs_nonneg _)))
  have hinc_fw (s t : ℝ≥0) :
      ∫ u : unitInterval, ((S_tilde t u : ℝ) - (S_tilde s u : ℝ)) ^ 2 ≤
        2 * diffusionConst μ r * |(t : ℝ) - (s : ℝ)| :=
    coupling_sq_inc_of_map_eq hS_meas (measurable_fwProcess_apply hD ν_init) hlaw_fw
      (integral_sq_sub_fwProcess_le hD ν_init s t)
  refine ⟨S_tilde_N, S_tilde, hSN_meas, hS_meas, hS_cont, ?_, ?_, hL2_time_tendsto, ?_⟩
  · intro N
    simpa only [S_tilde_N] using hlaw_N N
  · simpa only [S_tilde] using hlaw_fw
  · intro K hK
    have hJ_unif := tendstoUniformlyOn_sq_term4_window hSN_meas hS_meas hM_D.1 hD
      hinc_N hinc_fw hL2_time_tendsto hK
    obtain ⟨hL1_unif, hl2_unif⟩ := tendstoUniformlyOn_abs_and_lp_of_sq hSN_meas hS_meas hJ_unif
    exact ⟨hJ_unif, hL1_unif, hl2_unif⟩

/-- **Skorokhod coupling and window-averaging uniform-on-compacts Term 4**:
under `AssumptionOne μ r`, almost surely in `R`, for any initial Moran configurations whose
`Š^N(0)` laws converge weakly to `ν_init`, there exist coupled processes `S_tilde_N` and `S_tilde`
on `(unitInterval, volume)` having exact path laws on `ℝ≥0 → unitInterval`, converging in
`L²(volume × expNNRealMeasure)`, and satisfying uniform-on-compacts convergence in `L²`, `L¹`, and
`ℓ²(ℕ)` (`rateWeightLp μ`, Lemma 3.1 Term 4). -/
theorem ae_exists_coupling_tendstoUniformlyOn_term4 {μ : PMF ℕ} {r : ℕ → ℝ}
    (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        (ν_init : ProbabilityMeasure unitInterval),
        (∀ f : C(unitInterval, ℝ),
          Tendsto (fun N ↦ ∫ ω, f (driftAlignedProcessIcc r N R 0 ω) ∂(moranLaw N R (μ₀ N)))
            atTop (𝓝 (∫ s, f s ∂(ν_init : Measure unitInterval)))) →
        ∃ (S_tilde_N : ℕ → ℝ≥0 → unitInterval → unitInterval)
          (S_tilde : ℝ≥0 → unitInterval → unitInterval),
          (∀ N, Measurable (Function.uncurry (S_tilde_N N))) ∧
          Measurable (Function.uncurry S_tilde) ∧
          (∀ u, Continuous (fun t ↦ S_tilde t u)) ∧
          (∀ N, (volume : Measure unitInterval).map (fun u t ↦ S_tilde_N N t u) =
            (moranLaw N R (μ₀ N)).map (fun ω t ↦ driftAlignedProcessIcc r N R t ω)) ∧
          (volume : Measure unitInterval).map (fun u t ↦ S_tilde t u) =
            (fwPathLaw (diffusionConst_pos h).le ν_init).map
              (fun ω t ↦ fwProcess (diffusionConst_pos h).le ν_init t ω) ∧
          Tendsto (fun N ↦ ∫ u : unitInterval,
            (∫ t, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2 ∂expNNRealMeasure))
            atTop (𝓝 0) ∧
          ∀ ⦃K : Set ℝ≥0⦄, IsCompact K →
            TendstoUniformlyOn
              (fun N t ↦ ∫ u : unitInterval, ((S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)) ^ 2)
              (fun _ ↦ 0) atTop K ∧
            TendstoUniformlyOn
              (fun N t ↦ ∫ u : unitInterval, |(S_tilde_N N t u : ℝ) - (S_tilde t u : ℝ)|)
              (fun _ ↦ 0) atTop K ∧
            TendstoUniformlyOn
              (fun N t ↦ ∫ u : unitInterval,
                ‖(S_tilde_N N t u : ℝ) • rateWeightLp μ -
                  (S_tilde t u : ℝ) • rateWeightLp μ‖)
              (fun _ ↦ 0) atTop K := by
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_empDiffusionConst h,
    ae_tendstoInDistribution_pseudopath_driftAlignedProcessIcc h]
    with R hR_range hDN ⟨hR_nn, hMZ_all⟩ μ₀ _ ν_init hinit
  let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N)) := fun N ↦
    isProbabilityMeasure_moranLaw (fun i _ ↦ hR_nn i) (μ₀ N)
  exact exists_coupling_term4_fixed h.pos h.injective hR_range hDN
    (diffusionConst_pos h).le μ₀ ν_init (hMZ_all μ₀ ν_init hinit)

end SkorokhodAndTermFour

end Papers.arxiv_2402_01333
