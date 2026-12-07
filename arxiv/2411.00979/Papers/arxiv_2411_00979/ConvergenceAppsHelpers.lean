module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Shared Application Helpers (`arXiv:2411.00979`)

Shared compactness, continuity, differentiability, and interior-positivity helpers (`AppHelpers`)
for the Section 4 application convergence modules: finite-sum and product-space continuity
(`continuous_sum_univ`, `continuous_sumPair`), box compactness (`isCompact_box_vec`), weighted
quadratic and entropic differentiability (`differentiableAt_weighted_half_sq`,
`differentiableAt_shiftedNegEntropy_fst`, `differentiableAt_shiftedNegEntropy_snd`), Euclidean
linear-functional splitting (`linear_decomp_sum_euclidean`), and interior positivity of entropic
proximal minimizers (`pos_of_isMinOn_shiftedNegEntropy_add_linear`).

## Source correspondence

Read against `main.tex` (`sec:apps`, lines 679–921,
`arXiv:2411.00979v2`).
-/

public section

open Filter ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section AppHelpers

lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

lemma continuous_sumPair (d n : ℕ) :
    Continuous (fun q : (Fin d → ℝ) × (Fin n → ℝ) ↦
      (WithLp.toLp 2 (Sum.elim q.1 q.2) : EuclideanSpace ℝ (Fin d ⊕ Fin n))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ⊕ Fin n ↦ ℝ)).comp (continuous_pi fun x ↦ match x with
    | .inl j => (continuous_apply j).comp continuous_fst
    | .inr i => (continuous_apply i).comp continuous_snd)

lemma isCompact_box_vec (k : ℕ) : IsCompact { z : Fin k → ℝ | ∀ j, |z j| ≤ 1 } := by
  have h : { z : Fin k → ℝ | ∀ j, |z j| ≤ 1 } =
      Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := by
    ext z; simp only [Set.mem_ofPred_eq, abs_le, Set.mem_univ_pi, Set.mem_Icc]
  rw [h]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma differentiableAt_weighted_half_sq {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (fun u : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ∑ k, w k * u k ^ 2) x := by
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ ∑ k, w k * u k ^ 2)
      (∑ k, (w k * (2 * x k)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k) x :=
    HasFDerivAt.fun_sum fun k _ ↦ by
      simpa [smul_smul, mul_assoc] using ((hasDerivAt_pow 2 (x k)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k).hasFDerivAt).const_mul (w k)
  exact (hsum.const_mul (1 / 2 : ℝ)).differentiableAt

lemma differentiableAt_shiftedNegEntropy_fst {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hw : ∀ j : Fin d, w (.inl j) ≠ 0) :
    DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      GameTheory.shiftedNegEntropy (fun j ↦ u (.inl j))) w := by
  have hfn : (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      GameTheory.shiftedNegEntropy (fun j ↦ u (.inl j))) = fun u ↦
      (∑ j : Fin d, u (.inl j) * Real.log (u (.inl j))) +
        Real.log (Fintype.card (Fin d) : ℝ) := by
    ext u; simp [GameTheory.shiftedNegEntropy_apply]
  rw [hfn]
  have hs : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      ∑ j : Fin d, u (.inl j) * Real.log (u (.inl j)))
      (∑ j : Fin d, (Real.log (w (.inl j)) + 1) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inl j)) w :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ u (.inl j))
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inl j)) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inl j)).hasFDerivAt
      exact (Real.hasDerivAt_mul_log (hw j)).comp_hasFDerivAt w hp
  exact (hs.add_const _).differentiableAt

lemma differentiableAt_shiftedNegEntropy_snd {d n : ℕ}
    {w : EuclideanSpace ℝ (Fin d ⊕ Fin n)} (hw : ∀ i : Fin n, w (.inr i) ≠ 0) :
    DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      GameTheory.shiftedNegEntropy (fun i ↦ u (.inr i))) w := by
  have hfn : (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      GameTheory.shiftedNegEntropy (fun i ↦ u (.inr i))) = fun u ↦
      (∑ i : Fin n, u (.inr i) * Real.log (u (.inr i))) +
        Real.log (Fintype.card (Fin n) : ℝ) := by
    ext u; simp [GameTheory.shiftedNegEntropy_apply]
  rw [hfn]
  have hs : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦
      ∑ i : Fin n, u (.inr i) * Real.log (u (.inr i)))
      (∑ i : Fin n, (Real.log (w (.inr i)) + 1) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)) w :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d ⊕ Fin n) ↦ u (.inr i))
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d ⊕ Fin n) (.inr i)).hasFDerivAt
      exact (Real.hasDerivAt_mul_log (hw i)).comp_hasFDerivAt w hp
  exact (hs.add_const _).differentiableAt

lemma linear_decomp_sum_euclidean {d n : ℕ}
    (L : EuclideanSpace ℝ (Fin d ⊕ Fin n) →L[ℝ] ℝ) :
    ∃ (cz : Fin d → ℝ) (cy : Fin n → ℝ), ∀ u : EuclideanSpace ℝ (Fin d ⊕ Fin n),
      L u = (∑ j : Fin d, cz j * u (.inl j)) + ∑ i : Fin n, cy i * u (.inr i) := by
  let eL : Fin d → EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
    fun j ↦ WithLp.toLp 2 (Sum.elim (Pi.single j 1) 0)
  let eR : Fin n → EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
    fun i ↦ WithLp.toLp 2 (Sum.elim 0 (Pi.single i 1))
  refine ⟨fun j ↦ L (eL j), fun i ↦ L (eR i), fun u ↦ ?_⟩
  have hu : u = (∑ j : Fin d, u (.inl j) • eL j) + ∑ i : Fin n, u (.inr i) • eR i := by
    ext (k | r) <;> simp [eL, eR, Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma pos_of_isMinOn_shiftedNegEntropy_add_linear {m : ℕ} {w : Fin m → ℝ}
    (c : Fin m → ℝ) (hw : IsProbDist w)
    (hmin : IsMinOn (fun u ↦ GameTheory.shiftedNegEntropy u + ∑ i, c i * u i)
      { u : Fin m → ℝ | IsProbDist u } w) :
    ∀ i : Fin m, 0 < w i := by
  intro i₀; by_contra hle
  have hw0 : w i₀ = 0 := le_antisymm (not_lt.mp hle) (hw.nonneg i₀)
  obtain ⟨i₁, hi₁⟩ := hw.exists_pos
  set a : ℝ := w i₁
  have hne : i₀ ≠ i₁ := fun h ↦ by subst h; linarith
  let t₀ : ℝ := min (a / 2) (Real.exp (Real.log (a / 2) - (c i₀ - c i₁) - 2))
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hi₁) (Real.exp_pos _)
  have ht₀_le : t₀ ≤ a / 2 := min_le_left _ _
  let u : ℝ → Fin m → ℝ := fun t i ↦ if i = i₀ then t else if i = i₁ then a - t else w i
  have hu_mem : u t₀ ∈ { v : Fin m → ℝ | IsProbDist v } := by
    refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [u]; split_ifs with h1 h2
      · exact ht₀_pos.le
      · linarith
      · exact hw.nonneg i
    · have hdiff : ∑ i : Fin m, (u t₀ i - w i) = 0 := by
        have hterm (i : Fin m) :
            u t₀ i - w i = (if i = i₀ then t₀ else 0) + (if i = i₁ then -t₀ else 0) := by
          dsimp only [u]; by_cases h1 : i = i₀
          · subst h1; simp [hw0, hne]
          · by_cases h2 : i = i₁
            · subst h2; simp [h1, a]
            · simp [h1, h2]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          add_neg_cancel]
      rw [Finset.sum_sub_distrib] at hdiff; linarith [hw.sum_eq_one]
  let h : ℝ → ℝ := fun t ↦ t * Real.log t + (a - t) * Real.log (a - t) + (c i₀ - c i₁) * t
  have hle0 : h 0 ≤ h t₀ := by
    have hval : (GameTheory.shiftedNegEntropy (u t₀) + ∑ i, c i * u t₀ i) -
        (GameTheory.shiftedNegEntropy w + ∑ i, c i * w i) = h t₀ - h 0 := by
      simp only [GameTheory.shiftedNegEntropy_apply, h, zero_mul, sub_zero, zero_add]
      have hterm (i : Fin m) :
          (u t₀ i * Real.log (u t₀ i) + c i * u t₀ i) - (w i * Real.log (w i) + c i * w i) =
            (if i = i₀ then t₀ * Real.log t₀ + c i₀ * t₀ else 0) +
            (if i = i₁ then (a - t₀) * Real.log (a - t₀) + c i₁ * (a - t₀) -
              (a * Real.log a + c i₁ * a) else 0) := by
        dsimp only [u]; by_cases h1 : i = i₀
        · subst h1; simp [hw0, hne]
        · by_cases h2 : i = i₁
          · subst h2; simp [h1, a]
          · simp [h1, h2]
      have hl : (∑ i, u t₀ i * Real.log (u t₀ i) + Real.log (Fintype.card (Fin m)) +
          ∑ i, c i * u t₀ i) - (∑ i, w i * Real.log (w i) + Real.log (Fintype.card (Fin m)) +
          ∑ i, c i * w i) =
          ∑ i, ((u t₀ i * Real.log (u t₀ i) + c i * u t₀ i) -
            (w i * Real.log (w i) + c i * w i)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      rw [hl]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hm : GameTheory.shiftedNegEntropy w + ∑ i, c i * w i ≤
        GameTheory.shiftedNegEntropy (u t₀) + ∑ i, c i * u t₀ i := hmin hu_mem
    linarith [hm, hval]
  have hcont : Continuous h :=
    (Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).add
      (continuous_const.mul continuous_id)
  let h' : ℝ → ℝ := fun s ↦ Real.log s - Real.log (a - s) + (c i₀ - c i₁)
  have hderiv : ∀ s ∈ Set.Ioo 0 t₀, HasDerivAt h (h' s) s := fun s hs ↦ by
    have hs0 : s ≠ 0 := hs.1.ne'
    have has0 : a - s ≠ 0 := by linarith [hs.2, ht₀_le]
    have d1 := Real.hasDerivAt_mul_log hs0
    have d2 := (Real.hasDerivAt_mul_log has0).comp s ((hasDerivAt_id s).const_sub a)
    have d3 := (hasDerivAt_id s).const_mul (c i₀ - c i₁)
    convert (d1.add d2).add d3 using 1
    · funext t; dsimp only [h]; simp only [Pi.add_apply, Function.comp_apply, id_eq]
    · dsimp only [h']; ring
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope h h' ht₀_pos hcont.continuousOn hderiv
  have hslope_nn : 0 ≤ h' s := by rw [hslope]; exact div_nonneg (sub_nonneg.mpr hle0) (by linarith)
  have hs_lt_exp : s < Real.exp (Real.log (a / 2) - (c i₀ - c i₁) - 2) :=
    hs.2.trans_le (min_le_right _ _)
  have hlog1 : Real.log s < Real.log (a / 2) - (c i₀ - c i₁) - 2 :=
    (Real.log_lt_iff_lt_exp hs.1).mpr hs_lt_exp
  have hlog2 : Real.log (a / 2) < Real.log (a - s) :=
    Real.log_lt_log (half_pos hi₁) (by linarith [hs.2, ht₀_le])
  dsimp only [h'] at hslope_nn; linarith

end AppHelpers

end Papers.arxiv_2411_00979
