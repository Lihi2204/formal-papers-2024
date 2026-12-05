module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zheng, Leo L. Duan, Arkaprava Roy,
   "Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning
   Forest", arXiv:2409.19129, https://arxiv.org/abs/2409.19129. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.19129/README.md.
-/

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2409_19129.Asymptotics
public import Papers.arxiv_2409_19129.BSFModel
public import Papers.arxiv_2409_19129.Notation
public import Papers.arxiv_2409_19129.ObjectValuedExamples
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_19129.Consistency
import Papers.arxiv_2409_19129.DeterminantRatios
import Papers.arxiv_2409_19129.LaplacianSpectrum
import Papers.arxiv_2409_19129.PairwiseTails
import Papers.arxiv_2409_19129.SingleRatio
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Object-Valued Theorem 4.4 Errata Disproofs (`arXiv:2409.19129`, Section 4.1)

Formalizes the cluster determinant upper bound `symmClusterDet_le_card_mul`, the singleton
posterior identity `bsfPosterior_bot`, and standard-Lean-axioms counterexamples refuting two
discrepancies in Theorem 4.4 (`thm:General_Mixture_Consistency`, `main_bj.tex` L712–727,
L1815–1883) from Yu Zheng, Leo L. Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based
Clustering: Robust Clustering using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`):

* **Erratum 3a (`L716`, `L1819`)**: literal threshold `ρ_lit n = (δ n * lam n * ζ n)⁻¹`
  inverts `ζ(σ_n)`, allowing `∫ bsfMisclusterProb → 1` under all standing and local hypotheses
  (`thm_General_Mixture_Consistency_literal_disproof`, `*_not_forall`, `*_not_consistent`).
* **Erratum 3b (`L721–722`, `L1855`, `L1868`)**: even with repaired `ρ n = ζ n / (δ n * lam n)`,
  replacing `ν_n` by `ν = liminf ν_n` in `(v)` allows `∫ bsfMisclusterProb → 1` when `ν_n ↑ ν`
  slowly (`thm_General_Mixture_Consistency_liminf_gap_disproof`, `*_not_forall`,
  `*_not_consistent`).

See `ObjectValuedExamples.lean` for the repaired Theorem 4.4 and corollaries.
-/

public section

open Bundle Filter Manifold MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Finset Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2409_19129

section ErratumHelpers

private lemma riemannian_real_dist_eq (x y : ℝ) :
    (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y).toReal = dist x y :=
  (TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist 𝓘(ℝ, ℝ) x y).symm

private lemma riemannian_real_symm (x y : ℝ) :
    (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y).toReal =
      (Manifold.riemannianEDist 𝓘(ℝ, ℝ) y x).toReal := by
  simp only [riemannian_real_dist_eq, dist_comm]

private lemma riemannian_real_meas : Measurable (Function.uncurry fun x y : ℝ ↦
    (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y).toReal) :=
  measurable_riemannianGeoDist_of_assump3 𝓘(ℝ, ℝ) satisfiesAssump3_real

private lemma satisfiesAssump1_const_one {𝒴 : ℕ → Type*} :
    SatisfiesAssump1 (fun n (_ : 𝒴 n) ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
  (satisfiesAssump1_iff _ _).mpr ⟨1, zero_lt_one, 1, zero_lt_one,
    Eventually.of_forall fun _ _ ↦ by norm_num⟩

private lemma nat_cast_le_four_pow (n : ℕ) : (n : ℝ) ≤ (4 : ℝ) ^ n :=
  (Nat.cast_le.mpr Nat.lt_two_pow_self.le).trans
    (by exact_mod_cast (pow_le_pow_left₀ (by norm_num) (by norm_num) n : (2 : ℝ) ^ n ≤ 4 ^ n))

private lemma fin_two_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (k : Fin 2) : P k := by
  rcases k with ⟨_ | _ | _, hk⟩ <;> [exact h0; exact h1; exact absurd hk (by omega)]

private lemma oraclePartition_mod_two_sameCluster (n : ℕ) (s t : Fin n) :
    sameClusterPartition (oraclePartition (fun i ↦ i % 2) n) s t ↔
      (⟨s.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨t.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
  rw [sameClusterPartition_oraclePartition_iff]; simp [Fin.ext_iff]

private lemma oraclePartition_mod_two_image_eq {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.image (fun i : Fin n ↦ i.1 % 2) = ({0, 1} : Finset ℕ) := by
  ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨i, _⟩ ↦ by have := Nat.mod_lt i.1 (by decide : 0 < 2); omega,
    fun hk ↦ hk.elim (fun h ↦ ⟨⟨0, by omega⟩, h.symm⟩) (fun h ↦ ⟨⟨1, by omega⟩, h.symm⟩)⟩

private lemma oraclePartition_mod_two_card_eq_two {n : ℕ} (hn : 2 ≤ n) :
    (oraclePartition (fun i ↦ i % 2) n).parts.card = 2 := by
  rw [← oracleClusterCount_def, oracleClusterCount_eq_card_image,
    oraclePartition_mod_two_image_eq hn]; decide

private lemma asympLe_oracle_mod_two {ρ : ℕ → ℝ} (h : ∀ n, (4 : ℝ) ^ n ≤ ρ n) :
    ∃ ι₀ > 0, AsympLe (fun n ↦ (((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) +
      1 + ι₀) ^ n) ρ :=
  ⟨1 / 2, by norm_num, 1, zero_lt_one, (eventually_ge_atTop 2).mono fun n hn ↦ by
    dsimp only; rw [one_mul, oraclePartition_mod_two_card_eq_two hn]
    exact (pow_le_pow_left₀ (by positivity) (by norm_num) n).trans (h n)⟩

private lemma satisfiesAssump2_oraclePartition_mod_two :
    SatisfiesAssump2 (fun n ↦ (oraclePartition (fun i ↦ i % 2) n).parts.card) := by
  rw [satisfiesAssump2_iff, littleO_iff]
  exact ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
    ((eventually_ge_atTop 2).mono fun n hn ↦ by
      dsimp only [Function.comp_def]; rw [oraclePartition_mod_two_card_eq_two hn]; norm_num)

private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {g : α → ℝ} (hm : Measurable g) (hb : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    Integrable g ν := Integrable.of_bound hm.aestronglyMeasurable 1
  (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]; exact (hb y).2)

private lemma bsfMisclusterProb_real_meas_mem_Icc {n : ℕ} {ζ σ lam : ℝ}
    (hζ : 0 < ζ) (hlam : 0 < lam) (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    let d_g : ℝ → ℝ → ℝ := fun x y ↦ (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y).toReal
    let Z : (Fin n → ℝ) → ℝ := fun y ↦
      bsfMisclusterProb (fun _ ↦ (1 : ℝ)) (fun s t ↦ gaussianBSFKernel ζ σ d_g (y s) (y t))
        lam P₀
    Measurable Z ∧ ∀ y : Fin n → ℝ, 0 ≤ Z y ∧ Z y ≤ 1 := by
  intro d_g Z
  refine ⟨bsf_comp_measurable (r := fun _ ↦ (1 : ℝ)) measurable_const
    (measurable_uncurry_gaussianBSFKernel ζ σ riemannian_real_meas) lam P₀, fun y ↦ ?_⟩
  cases n with
  | zero =>
    have hsub : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 0)))).erase P₀ =
        ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ Finset.ne_of_mem_erase hP
      (Finpartition.ext (Finset.ext fun A ↦ ⟨fun hA ↦ Fin.elim0 (P.nonempty_of_mem_parts hA).choose,
        fun hA ↦ Fin.elim0 (P₀.nonempty_of_mem_parts hA).choose⟩))
    simp only [Z, bsfMisclusterProb_def, hsub, Finset.sum_empty]; exact ⟨le_rfl, zero_le_one⟩
  | succ k =>
    have _ : Nonempty (Fin (k + 1)) := ⟨0⟩
    exact bsf_comp_mem_Icc (r := fun _ ↦ (1 : ℝ)) (C₁ := 1) (δ := 1) zero_lt_one zero_lt_one
      hlam (fun _ ↦ by norm_num) (gaussianBSFKernel_symm ζ σ riemannian_real_symm)
      (fun x₁ x₂ ↦ (gaussianBSFKernel_pos hζ σ d_g x₁ x₂).le) P₀ y

private lemma not_tendsto_zero_and_not_isClusteringConsistent_of_tendsto_one
    (μ : ∀ n, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, (Fin n → ℝ) → ℝ) (hmeas : ∀ n, Measurable (Z n))
    (hbnd : ∀ n y, 0 ≤ Z n y ∧ Z n y ≤ 1)
    (htend1 : Tendsto (fun n ↦ ∫ y, Z n y ∂(μ n)) atTop (nhds 1)) :
    ¬ Tendsto (fun n ↦ ∫ y, Z n y ∂(μ n)) atTop (nhds 0) ∧ ¬ IsClusteringConsistent μ Z :=
  ⟨fun h0 ↦ one_ne_zero (tendsto_nhds_unique htend1 h0), fun hc ↦ one_ne_zero (tendsto_nhds_unique
    htend1 ((isClusteringConsistent_iff_expectation_tendsto_zero μ Z hmeas hbnd).mp hc))⟩

end ErratumHelpers

/-! ### 1. Determinant Upper Bound and Singleton-Partition Posterior -/

section MatrixAndPosteriorBounds

/-- Uniform upper bound on `symmClusterDet f A`: if `f` is symmetric, off-diagonal nonnegative,
and bounded above by `M > 0` on distinct pairs, then `symmClusterDet f A ≤ (|A| * M) ^ (|A| - 1)`.
-/
theorem symmClusterDet_le_card_mul {α : Type*} [DecidableEq α] {f : α → α → ℝ} {M : ℝ}
    (hM : 0 < M) (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j)
    (hf_le : ∀ i j, i ≠ j → f i j ≤ M) (A : Finset α) :
    symmClusterDet f A ≤ ((A.card : ℝ) * M) ^ (A.card - 1) := by
  by_cases hA : A.Nonempty
  · have _ : Nonempty A := hA.coe_sort; rw [symmClusterDet_of_nonempty f hA]
    let m : ℝ := (A.card : ℝ); have hm_pos : 0 < m := Nat.cast_pos.mpr hA.card_pos
    let Lf := weightLapMatrix (fun i j : A ↦ f i.1 j.1)
    let LΔ := weightLapMatrix (fun i j : A ↦ M - f i.1 j.1)
    let LM := weightLapMatrix (fun _ _ : A ↦ M)
    have hsum : LM = Lf + LΔ := by
      ext i j; dsimp only [LM, Lf, LΔ]; by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, weightLapMatrix_apply_same, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [Matrix.add_apply, weightLapMatrix_apply_ne _ hij]; ring
    have hdet_le : (Lf + m⁻¹ • allOnesMatrix A ℝ).det ≤ (LM + m⁻¹ • allOnesMatrix A ℝ).det := by
      rw [show LM + m⁻¹ • allOnesMatrix A ℝ = (Lf + m⁻¹ • allOnesMatrix A ℝ) + LΔ by
        rw [hsum]; abel]
      exact det_le_det_add_of_posSemidef (posSemidef_weightLapMatrix_add_smul_allOnes
        (fun i j ↦ hf_symm i.1 j.1)
        (fun i j hij ↦ hf_nonneg i.1 j.1 (fun h ↦ hij (Subtype.ext h)))
        (inv_nonneg.mpr hm_pos.le)) (posSemidef_weightLapMatrix (fun i j ↦ by rw [hf_symm i.1 j.1])
        fun i j hij ↦ sub_nonneg.mpr (hf_le i.1 j.1 (fun h ↦ hij (Subtype.ext h))))
    let D : Matrix A A ℝ := (m * M) • (1 : Matrix A A ℝ)
    have hmM_pos : 0 < m * M := mul_pos hm_pos hM
    have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (by
      simp only [D, Matrix.det_smul, Matrix.det_one, mul_one]; exact (pow_pos hmM_pos _).ne'.isUnit)
    have hLM_split : LM + m⁻¹ • allOnesMatrix A ℝ =
        D + Matrix.vecMulVec (fun _ ↦ m⁻¹ - M) (fun _ ↦ 1) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, mul_one, D, LM]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, weightLapMatrix_apply_same, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul, Nat.cast_sub hA.card_pos, Nat.cast_one]; dsimp only [m]; ring
      · rw [Matrix.one_apply_ne hij, weightLapMatrix_apply_ne _ hij]; ring
    have hD_inv : D⁻¹ *ᵥ (fun _ : A ↦ m⁻¹ - M) = fun _ ↦ (m * M)⁻¹ * (m⁻¹ - M) := by
      have hD_mul : D *ᵥ (fun _ : A ↦ (m * M)⁻¹ * (m⁻¹ - M)) = fun _ ↦ m⁻¹ - M := by
        ext i; dsimp only [D]; rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hmM_pos.ne', one_mul]
      rw [← hD_mul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit), Matrix.one_mulVec]
    have hfactor : 1 + (fun _ : A ↦ (1 : ℝ)) ⬝ᵥ (D⁻¹ *ᵥ (fun _ ↦ m⁻¹ - M)) = (m * M)⁻¹ := by
      rw [hD_inv]; simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
      change 1 + m * ((m * M)⁻¹ * (m⁻¹ - M)) = (m * M)⁻¹; field_simp [hm_pos.ne', hM.ne']; ring
    rw [hLM_split, matrix_determinant_lemma hD_unit, hfactor] at hdet_le
    simp only [D, Matrix.det_smul, Fintype.card_coe, Matrix.det_one, mul_one] at hdet_le
    refine hdet_le.trans_eq ?_; conv_lhs => rw [← Nat.sub_add_cancel hA.card_pos, pow_succ,
      mul_assoc, mul_inv_cancel₀ hmM_pos.ne', mul_one]
  · rw [symmClusterDet_def, ite_eq_right_iff.mpr fun h ↦ absurd h hA,
      Finset.not_nonempty_iff_eq_empty.mp hA]; simp

/-- Exact formula for `bsfPosterior r f lam ⊥` on the discrete singleton partition `⊥`. -/
theorem bsfPosterior_bot {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) :
    bsfPosterior r f lam (⊥ : Finpartition (Finset.univ : Finset α)) =
      ((Fintype.card α).factorial : ℝ) * lam ^ Fintype.card α * (∏ i : α, r i) /
        bsfTotalWeightLabeled r f lam := by
  rw [bsfPosterior_def, bsfUnnormWeight_def, Finpartition.parts_bot, Finset.card_map,
    Finset.card_univ, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, symmClusterWeight_singleton]; ring

private theorem bsfPosterior_le_factorial_div {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ} (hlam : 0 < lam) (hr : ∀ i, 0 < r i)
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j)
    (P Q : Finpartition (Finset.univ : Finset α)) (hQ_pos : 0 < bsfUnnormWeight r f lam Q) :
    bsfPosterior r f lam P ≤
      ((P.parts.card.factorial : ℝ) / (Q.parts.card.factorial : ℝ)) *
        (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam Q) := by
  have hden := (div_le_one (bsfTotalWeightLabeled_pos hlam hr hf_symm hf_nonneg)).mp
    (by simpa only [bsfPosterior_def] using
      bsfPosterior_le_one hlam.le (fun i ↦ (hr i).le) hf_symm hf_nonneg Q)
  rw [bsfPosterior_def]
  refine (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
    (bsfUnnormWeight_nonneg hlam.le (fun i ↦ (hr i).le) hf_symm hf_nonneg P))
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hQ_pos) hden).trans_eq ?_
  field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos Q.parts.card)).ne', hQ_pos.ne']

end MatrixAndPosteriorBounds

/-! ### 2. Erratum 3a: Literal `ρ_lit` Disproof (`thm_General_Mixture_Consistency_literal_disproof`)
-/

section Erratum3a

/-- **Erratum 3a (`main_bj.tex` L716, L1819)**: literal Theorem 4.4 with
`ρ_lit n := (δ n * lam n * ζ n)⁻¹` fails on `M = 𝒴 = ℝ`. With `K = 2`,
`G n 0 = gaussianReal 0 1`, `G n 1 = gaussianReal (16 ^ n) 1`, `r ≡ 1`, `δ = lam ≡ 1`,
`σ_n = 4 ^ n`, and `ζ_n = (√(2π) σ_n)⁻¹`, all six literal hypotheses `(i)–(vi)` hold while
`∫ bsfMisclusterProb → 1` (`≠ 0`) and `¬ IsClusteringConsistent`. -/
theorem thm_General_Mixture_Consistency_literal_disproof :
    let P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) :=
      fun n ↦ oraclePartition (fun i ↦ i % 2) n
    let z : ∀ n, Fin n → Fin 2 := fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    let G : ∀ _n : ℕ, Fin 2 → Measure ℝ :=
      fun n k ↦ if k = 0 then gaussianReal 0 1 else gaussianReal ((16 : ℝ) ^ n) 1
    let μ_cl : ∀ _n : ℕ, Fin 2 → ℝ := fun n k ↦ if k = 0 then 0 else (16 : ℝ) ^ n
    let D_min : ℕ → ℝ := fun n ↦ (16 : ℝ) ^ n
    let r : ∀ _n : ℕ, ℝ → ℝ := fun _ _ ↦ 1
    let δ : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun _ ↦ 1
    let σ : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ n
    let ζ : ℕ → ℝ := fun n ↦ (Real.sqrt (2 * Real.pi) * σ n)⁻¹
    let ρ_lit : ℕ → ℝ := fun n ↦ (δ n * lam n * ζ n)⁻¹
    let ν_seq : ℕ → ℝ := fun _ ↦ 2
    let C : ℝ := 1 / 2
    let ν : ℝ := 2
    let d_g : ℝ → ℝ → ℝ := fun x y ↦ (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y).toReal
    let μ : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i)
    SatisfiesAssump3 𝓘(ℝ, ℝ) (id : ℝ → ℝ) ∧
    (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) ∧
    (∀ n k, TauCeti.IsFrechetBarycenter 2 (G n k) (μ_cl n k) ∧
      ∀ w : ℝ, TauCeti.IsFrechetBarycenter 2 (G n k) w → w = μ_cl n k) ∧
    (∀ᶠ n in Filter.atTop, 0 < D_min n) ∧
    (∀ n (k ℓ : Fin 2), k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ)) ∧
    SatisfiesAssump1 r δ ∧ SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) ∧
    (∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n) ρ_lit) ∧
    0 < C ∧ 0 < ν ∧ ν ≤ Filter.liminf ν_seq Filter.atTop ∧
    (∀ n (k : Fin 2) {R : ℝ}, 0 ≤ R →
      (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n))) ∧
    LittleO (fun n ↦ (Real.log n) ^ (2 / ν)) (fun n ↦ (σ n) ^ 2 * Real.log (ρ_lit n)) ∧
    LittleO (fun n ↦ (σ n) ^ 2 * Real.log (ρ_lit n)) (fun n ↦ (D_min n) ^ 2) ∧
    Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      atTop (nhds 1) ∧
    ¬ Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      atTop (nhds 0) ∧
    ¬ IsClusteringConsistent μ (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n)) := by
  intro P₀ z G μ_cl D_min r δ lam σ ζ ρ_lit ν_seq C ν d_g μ
  let Z : ∀ n, (Fin n → ℝ) → ℝ := fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
    (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hρ_eq : ∀ n, ρ_lit n = Real.sqrt (2 * Real.pi) * (4 : ℝ) ^ n := fun n ↦ by
    dsimp only [ρ_lit, δ, lam, ζ, σ]; rw [one_mul, one_mul, inv_inv]
  have hlog_ρ_ge : ∀ n ≥ 1, (1 : ℝ) ≤ Real.log (ρ_lit n) := fun n hn ↦ by
    rw [hρ_eq n, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans
        (((pow_one 4).symm.le.trans (pow_le_pow_right₀ (by norm_num) hn)).trans
          (le_mul_of_one_le_left (by positivity) hsqrt_ge1)))
  have hσ_sq : ∀ n, (σ n) ^ 2 = (16 : ℝ) ^ n := fun n ↦ by
    dsimp only [σ]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 16 : ℝ) ^ n) atTop (nhds 0) :=
    (tendsto_pow_mul_geom 1 (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).congr fun _ ↦ by
      rw [pow_one]
  have hv_o : LittleO (fun n ↦ (Real.log n) ^ (2 / ν)) (fun n ↦ (σ n) ^ 2 * Real.log (ρ_lit n)) :=
    littleO_iff.mpr (squeeze_zero'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ by have := hlog_ρ_ge n hn; dsimp [ν]; positivity)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        rw [show (2 : ℝ) / ν = 1 by dsimp [ν]; norm_num, Real.rpow_one]
        have hlogn := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hn)).trans
          (by linarith : (n : ℝ) - 1 ≤ n)
        have hden : (16 : ℝ) ^ n ≤ (σ n) ^ 2 * Real.log (ρ_lit n) := by
          rw [hσ_sq]; exact le_mul_of_one_le_right (by positivity) (hlog_ρ_ge n hn)
        exact (div_le_div₀ (Nat.cast_nonneg n) hlogn (by positivity) hden).trans_eq
          (by rw [one_div, inv_pow, div_eq_mul_inv])) hq_lim)
  have hvi_o : LittleO (fun n ↦ (σ n) ^ 2 * Real.log (ρ_lit n)) (fun n ↦ (D_min n) ^ 2) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (2 * Real.pi)) * (1 / 16 : ℝ) ^ n)
        atTop (nhds 0) := by simpa only [pow_zero, one_mul, mul_zero] using
      (tendsto_pow_mul_geom 0 (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).const_mul _
    have hsum : Tendsto (fun n : ℕ ↦
        Real.log (Real.sqrt (2 * Real.pi)) * (1 / 16 : ℝ) ^ n +
          Real.log 4 * ((n : ℝ) * (1 / 16 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using h0.add (hq_lim.const_mul (Real.log 4))
    refine littleO_iff.mpr (hsum.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_))
    have hlog_eq : Real.log (ρ_lit n) =
        Real.log (Real.sqrt (2 * Real.pi)) + (n : ℝ) * Real.log 4 := by
      rw [hρ_eq n, Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
        Real.log_pow]
    dsimp only; rw [hσ_sq, show (D_min n) ^ 2 = (16 : ℝ) ^ n * (16 : ℝ) ^ n by
      dsimp only [D_min]; ring, hlog_eq, mul_div_mul_left _ _ (by positivity), one_div, inv_pow,
      div_eq_mul_inv]; ring
  have hZ_mm : ∀ n, Measurable (Z n) ∧ ∀ y, 0 ≤ Z n y ∧ Z n y ≤ 1 := fun n ↦
    bsfMisclusterProb_real_meas_mem_Icc (by dsimp only [ζ, σ]; positivity) zero_lt_one (P₀ n)
  have htend1 : Tendsto (fun n ↦ ∫ y, Z n y ∂(μ n)) atTop (nhds 1) := by
    have hlow : ∀ᶠ n : ℕ in atTop,
        1 - (2 : ℝ) / (n.factorial : ℝ) ≤ ∫ y, Z n y ∂(μ n) ∧ ∫ y, Z n y ∂(μ n) ≤ 1 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hζ_pos : 0 < ζ n := by dsimp only [ζ, σ]; positivity
      have hF_int := integrable_of_mem_Icc (μ n) (hZ_mm n).1 (hZ_mm n).2
      have hpw : ∀ y : Fin n → ℝ, 1 - (2 : ℝ) / (n.factorial : ℝ) ≤ Z n y := fun y ↦ by
        let f : Fin n → Fin n → ℝ := fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)
        have hf_symm :=
          fun s t ↦ gaussianBSFKernel_symm (ζ n) (σ n) riemannian_real_symm (y s) (y t)
        have hf_pos := fun s t ↦ gaussianBSFKernel_pos hζ_pos (σ n) d_g (y s) (y t)
        have hf_le : ∀ s t, s ≠ t → f s t ≤ ζ n := fun s t _ ↦ by
          dsimp [f]; rw [gaussianBSFKernel_apply]
          exact mul_le_of_le_one_right hζ_pos.le (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        have hZ_ne := (bsfTotalWeightLabeled_pos zero_lt_one (fun _ ↦ zero_lt_one) hf_symm
          (fun s t _ ↦ (hf_pos s t).le)).ne'
        have hbot_uw : bsfUnnormWeight (fun _ ↦ (1 : ℝ)) f 1
            (⊥ : Finpartition (Finset.univ : Finset (Fin n))) = 1 := by
          simp [bsfUnnormWeight_def, symmClusterWeight_singleton]
        have hpost := bsfPosterior_le_factorial_div zero_lt_one (fun _ ↦ zero_lt_one) hf_symm
          (fun s t _ ↦ (hf_pos s t).le) (P₀ n) ⊥ (by rw [hbot_uw]; exact zero_lt_one)
        have hnζ : (n : ℝ) * ζ n ≤ 1 := by
          dsimp only [ζ, σ]; rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact (nat_cast_le_four_pow n).trans (le_mul_of_one_le_left (by positivity) hsqrt_ge1)
        have hw_le : bsfUnnormWeight (fun _ ↦ (1 : ℝ)) f 1 (P₀ n) ≤ 1 := by
          rw [bsfUnnormWeight_const_root 1 f 1 (P₀ n), one_mul, one_pow, one_mul]
          refine Finset.prod_le_one₀ (fun A _ ↦ symmClusterDet_nonneg hf_symm
            (fun s t _ ↦ (hf_pos s t).le) A) fun A _ ↦ (symmClusterDet_le_card_mul hζ_pos
              hf_symm (fun s t _ ↦ (hf_pos s t).le) hf_le A).trans (pow_le_one₀ (by positivity)
              ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
                (by simpa [Finset.card_univ] using A.card_le_univ)) hζ_pos.le).trans hnζ))
        rw [hbot_uw, Finpartition.parts_bot, Finset.card_map, Finset.card_univ, Fintype.card_fin,
          oraclePartition_mod_two_card_eq_two hn, show (2 : ℕ).factorial = 2 by decide, div_one]
          at hpost
        change 1 - (2 : ℝ) / (n.factorial : ℝ) ≤ bsfMisclusterProb (fun _ ↦ (1 : ℝ)) f 1 (P₀ n)
        rw [bsfPosterior_compl_eq_one_sub hZ_ne (P₀ n)]
        linarith [hpost.trans (mul_le_of_le_one_right (by positivity) hw_le)]
      exact ⟨by simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using
          integral_mono (integrable_const _) hF_int hpw,
        by simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using
          integral_mono hF_int (integrable_const (1 : ℝ)) fun y ↦ ((hZ_mm n).2 y).2⟩
    have hlim_low : Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ) / (n.factorial : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (squeeze_zero'
        (Eventually.of_forall fun _ ↦ by positivity) (eventually_ge_atTop 1 |>.mono fun n hn ↦
          div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hn)
            (Nat.cast_le.mpr (Nat.self_le_factorial n)))
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds
      (hlow.mono fun _ h ↦ h.1) (hlow.mono fun _ h ↦ h.2)
  have ⟨hne0, hnot_cons⟩ := not_tendsto_zero_and_not_isClusteringConsistent_of_tendsto_one
    μ Z (fun n ↦ (hZ_mm n).1) (fun n ↦ (hZ_mm n).2) htend1
  refine ⟨satisfiesAssump3_real, oraclePartition_mod_two_sameCluster,
    fun n k ↦ by fin_cases k <;> simp [G, μ_cl, isFrechetBarycenter_gaussianReal_iff],
    Eventually.of_forall (fun n ↦ by dsimp [D_min]; positivity),
    fun n k ℓ hne ↦ by fin_cases k <;> fin_cases ℓ <;>
      first | exact absurd rfl hne | simp [μ_cl, D_min, Real.dist_eq],
    satisfiesAssump1_const_one, satisfiesAssump2_oraclePartition_mod_two,
    asympLe_oracle_mod_two (ρ := ρ_lit) fun n ↦ by
      rw [hρ_eq n]; exact le_mul_of_one_le_left (by positivity) hsqrt_ge1,
    by norm_num, by norm_num, by simp [ν_seq, ν], fun n k R hR ↦ by
      rw [show -C * R ^ (ν_seq n) = -R ^ 2 / 2 by dsimp [C, ν_seq]; rw [Real.rpow_two]; ring]
      fin_cases k <;> [simpa [G, μ_cl] using measureReal_gaussianReal_abs_sub_gt_le_exp 0 hR;
        simpa [G, μ_cl] using measureReal_gaussianReal_abs_sub_gt_le_exp ((16 : ℝ) ^ n) hR],
    hv_o, hvi_o, htend1, hne0, hnot_cons⟩

/-- Universal-quantifier negation form (expectation) of Erratum 3a: literally taking
`ρ_lit n = (δ n * lam n * ζ n)⁻¹` renders Theorem 4.4 false under all standing and local
hypotheses. -/
theorem thm_General_Mixture_Consistency_literal_not_forall :
    ¬ (∀ (𝒴 E H M : Type) [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
      [SecondCountableTopology 𝒴] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M]
      [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsRiemannianManifold I M] (ι : 𝒴 → M), SatisfiesAssump3 I ι →
      ∀ (K : ℕ → ℕ) (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
        (z : ∀ n, Fin n → Fin (K n)),
      (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) →
      ∀ (G : ∀ n, Fin (K n) → Measure 𝒴) [∀ n k, IsProbabilityMeasure (G n k)]
        (μ_cl : ∀ n, Fin (K n) → 𝒴) (D_min : ℕ → ℝ),
      (∀ n k, TauCeti.IsFrechetBarycenter 2 (G n k) (μ_cl n k) ∧
        ∀ w : 𝒴, TauCeti.IsFrechetBarycenter 2 (G n k) w → w = μ_cl n k) →
      (∀ᶠ n in Filter.atTop, 0 < D_min n) →
      (∀ n k ℓ, k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ)) →
      ∀ (r : ℕ → 𝒴 → ℝ) (δ lam ζ σ : ℕ → ℝ), SatisfiesAssump1 r δ →
      (∀ n, Measurable (r n)) → SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) →
      (∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n) →
      (∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n)
        (fun n ↦ (δ n * lam n * ζ n)⁻¹)) →
      ∀ (C ν : ℝ) (ν_seq : ℕ → ℝ), 0 < C → 0 < ν → ν ≤ Filter.liminf ν_seq Filter.atTop →
      (∀ n k {R : ℝ}, 0 ≤ R →
        (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n))) →
      LittleO (fun n ↦ (Real.log n) ^ (2 / ν))
        (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * ζ n)⁻¹) →
      LittleO (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * ζ n)⁻¹)
        (fun n ↦ (D_min n) ^ 2) →
      Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
          (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
        (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦ G n (z n i))) Filter.atTop (nhds 0)) := by
  intro hlit
  obtain ⟨hA3, hz, hF, hDp, hDb, hA1, hA2, hiii, hC, hν, hνl, hiv, hv, hvi, _, hne0, _⟩ :=
    thm_General_Mixture_Consistency_literal_disproof
  have hProb : ∀ (n : ℕ) (k : Fin 2), IsProbabilityMeasure
      (if k = 0 then gaussianReal 0 1 else gaussianReal ((16 : ℝ) ^ n) 1) := fun _ k ↦ by
    split_ifs <;> infer_instance
  exact hne0 (@hlit ℝ ℝ ℝ ℝ _ _ _ _ _ _ _ 𝓘(ℝ, ℝ) _ _ _ _ id hA3 (fun _ ↦ 2)
    (fun n ↦ oraclePartition (fun i ↦ i % 2) n) (fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
    hz _ hProb (fun n k ↦ if k = 0 then 0 else (16 : ℝ) ^ n) (fun n ↦ (16 : ℝ) ^ n) hF hDp hDb
    (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun n ↦ (Real.sqrt (2 * Real.pi) * (4 : ℝ) ^ n)⁻¹)
    (fun n ↦ (4 : ℝ) ^ n) hA1 (fun _ ↦ measurable_const) hA2
    (Eventually.of_forall fun n ↦ ⟨zero_lt_one, zero_lt_one, by positivity, by positivity⟩)
    hiii (1 / 2) 2 (fun _ ↦ 2) hC hν hνl hiv hv hvi)

/-- Universal-quantifier negation form (`IsClusteringConsistent`) of Erratum 3a. -/
theorem thm_General_Mixture_Consistency_literal_not_consistent :
    ¬ (∀ (𝒴 E H M : Type) [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
      [SecondCountableTopology 𝒴] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M]
      [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsRiemannianManifold I M] (ι : 𝒴 → M), SatisfiesAssump3 I ι →
      ∀ (K : ℕ → ℕ) (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
        (z : ∀ n, Fin n → Fin (K n)),
      (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) →
      ∀ (G : ∀ n, Fin (K n) → Measure 𝒴) [∀ n k, IsProbabilityMeasure (G n k)]
        (μ_cl : ∀ n, Fin (K n) → 𝒴) (D_min : ℕ → ℝ),
      (∀ n k, TauCeti.IsFrechetBarycenter 2 (G n k) (μ_cl n k) ∧
        ∀ w : 𝒴, TauCeti.IsFrechetBarycenter 2 (G n k) w → w = μ_cl n k) →
      (∀ᶠ n in Filter.atTop, 0 < D_min n) →
      (∀ n k ℓ, k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ)) →
      ∀ (r : ℕ → 𝒴 → ℝ) (δ lam ζ σ : ℕ → ℝ), SatisfiesAssump1 r δ →
      (∀ n, Measurable (r n)) → SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) →
      (∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n) →
      (∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n)
        (fun n ↦ (δ n * lam n * ζ n)⁻¹)) →
      ∀ (C ν : ℝ) (ν_seq : ℕ → ℝ), 0 < C → 0 < ν → ν ≤ Filter.liminf ν_seq Filter.atTop →
      (∀ n k {R : ℝ}, 0 ≤ R →
        (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n))) →
      LittleO (fun n ↦ (Real.log n) ^ (2 / ν))
        (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * ζ n)⁻¹) →
      LittleO (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * ζ n)⁻¹)
        (fun n ↦ (D_min n) ^ 2) →
      IsClusteringConsistent (fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i))
        (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
          (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
            (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
          (lam n) (P₀ n))) := by
  intro hlit
  obtain ⟨hA3, hz, hF, hDp, hDb, hA1, hA2, hiii, hC, hν, hνl, hiv, hv, hvi, _, _, hnc⟩ :=
    thm_General_Mixture_Consistency_literal_disproof
  have hProb : ∀ (n : ℕ) (k : Fin 2), IsProbabilityMeasure
      (if k = 0 then gaussianReal 0 1 else gaussianReal ((16 : ℝ) ^ n) 1) := fun _ k ↦ by
    split_ifs <;> infer_instance
  exact hnc (@hlit ℝ ℝ ℝ ℝ _ _ _ _ _ _ _ 𝓘(ℝ, ℝ) _ _ _ _ id hA3 (fun _ ↦ 2)
    (fun n ↦ oraclePartition (fun i ↦ i % 2) n) (fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
    hz _ hProb (fun n k ↦ if k = 0 then 0 else (16 : ℝ) ^ n) (fun n ↦ (16 : ℝ) ^ n) hF hDp hDb
    (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun n ↦ (Real.sqrt (2 * Real.pi) * (4 : ℝ) ^ n)⁻¹)
    (fun n ↦ (4 : ℝ) ^ n) hA1 (fun _ ↦ measurable_const) hA2
    (Eventually.of_forall fun n ↦ ⟨zero_lt_one, zero_lt_one, by positivity, by positivity⟩)
    hiii (1 / 2) 2 (fun _ ↦ 2) hC hν hνl hiv hv hvi)

end Erratum3a

/-! ### 3. Erratum 3b: `liminf ν_n` Gap Disproof
(`thm_General_Mixture_Consistency_liminf_gap_disproof`) -/

section Erratum3b

private lemma log_and_log_log_of_hundred_le {n : ℕ} (hn : 100 ≤ n) :
    (3 : ℝ) < Real.log (n : ℝ) ∧ (1 : ℝ) < Real.log (Real.log (n : ℝ)) := by
  have hexp3 : Real.exp (3 : ℝ) < 100 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num))
      (Real.exp_pos 1).le (by norm_num)).trans (by norm_num : (3 : ℝ) ^ 3 < 100)
  have h1 : (3 : ℝ) < Real.log (n : ℝ) := ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
    hexp3).trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  exact ⟨h1, (Real.lt_log_iff_exp_lt (by linarith)).mpr
    ((Real.exp_one_lt_d9.trans (by norm_num)).trans h1)⟩

private noncomputable def threeDiracMeasure (p R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal (p / 2) • Measure.dirac R +
    ENNReal.ofReal (p / 2) • Measure.dirac (-R)

private lemma frechetPower_dirac_two (μ₁ w : ℝ) :
    TauCeti.frechetPower 2 (Measure.dirac μ₁) w = ENNReal.ofReal ((w - μ₁) ^ 2) := by
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((w - x) ^ 2)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow 2)).measurable
  have heq (x : ℝ) : edist w x ^ ((2 : ℝ≥0∞).toReal) = ENNReal.ofReal ((w - x) ^ 2) := by
    rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), Real.dist_eq, Real.rpow_two, sq_abs]
  simp_rw [TauCeti.frechetPower_def, heq, lintegral_dirac' _ hm]

private lemma isFrechetBarycenter_two_unique_of_power {ν : Measure ℝ} {c d : ℝ} (hd : 0 ≤ d)
    (hpow : ∀ w : ℝ, TauCeti.frechetPower 2 ν w = ENNReal.ofReal ((w - c) ^ 2 + d)) :
    TauCeti.IsFrechetBarycenter 2 ν c ∧ ∀ w : ℝ, TauCeti.IsFrechetBarycenter 2 ν w → w = c := by
  have hm : ∀ w : ℝ, AEMeasurable (fun x : ℝ ↦ edist w x) ν :=
    fun _ ↦ (continuous_const.edist continuous_id).measurable.aemeasurable
  have hfin : TauCeti.frechetRadius 2 ν c ≠ ⊤ := fun htop ↦ by
    have hp := TauCeti.frechetRadius_rpow_eq_frechetPower
      (p := 2) (by norm_num) (by norm_num) (hm c)
    rw [htop, show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num,
      ENNReal.top_rpow_of_pos (by norm_num), hpow c] at hp
    exact ENNReal.top_ne_ofReal hp
  have hiff (w : ℝ) : TauCeti.IsFrechetBarycenter 2 ν w ↔ w = c := by
    rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le
      (p := 2) (by norm_num) (by norm_num) hm]
    simp_rw [hpow]
    refine ⟨fun ⟨_, m⟩ ↦ ?_, fun hw ↦ by
      rw [hw]; exact ⟨hfin, fun u ↦ ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u - c)])⟩⟩
    have h0 := m c; rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  exact ⟨(hiff c).mpr rfl, fun w hw ↦ (hiff w).mp hw⟩

private lemma isFrechetBarycenter_threeDirac_unique {p R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TauCeti.IsFrechetBarycenter 2 (threeDiracMeasure p R) 0 ∧
      ∀ w : ℝ, TauCeti.IsFrechetBarycenter 2 (threeDiracMeasure p R) w → w = 0 := by
  refine isFrechetBarycenter_two_unique_of_power (mul_nonneg hp0 (sq_nonneg R)) fun w ↦ ?_
  simp only [threeDiracMeasure, TauCeti.frechetPower_def, lintegral_add_measure,
    lintegral_smul_measure, smul_eq_mul]
  simp_rw [← TauCeti.frechetPower_def, frechetPower_dirac_two]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp1), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma isFrechetBarycenter_dirac_unique (μ₁ : ℝ) :
    TauCeti.IsFrechetBarycenter 2 (Measure.dirac μ₁) μ₁ ∧
      ∀ w : ℝ, TauCeti.IsFrechetBarycenter 2 (Measure.dirac μ₁) w → w = μ₁ :=
  isFrechetBarycenter_two_unique_of_power le_rfl fun w ↦ by rw [frechetPower_dirac_two, add_zero]

private lemma threeDiracMeasure_props {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hR : 0 < R) :
    IsProbabilityMeasure (threeDiracMeasure p R) ∧ threeDiracMeasure p R ({0, R, -R} : Set ℝ) = 1 ∧
    threeDiracMeasure p R ({R}ᶜ : Set ℝ) = ENNReal.ofReal (1 - p / 2) ∧
    threeDiracMeasure p R ({0}ᶜ : Set ℝ) = ENNReal.ofReal p := by
  have hmS : MeasurableSet ({0, R, -R} : Set ℝ) := (measurableSet_singleton _).union
    ((measurableSet_singleton _).union (measurableSet_singleton _))
  have heval (S : Set ℝ) (hS : MeasurableSet S) : threeDiracMeasure p R S =
      ENNReal.ofReal (1 - p) * S.indicator 1 0 + ENNReal.ofReal (p / 2) * S.indicator 1 R +
        ENNReal.ofReal (p / 2) * S.indicator 1 (-R) := by
    simp only [threeDiracMeasure, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  have hprob : IsProbabilityMeasure (threeDiracMeasure p R) := isProbabilityMeasure_iff.mpr (by
    rw [heval _ MeasurableSet.univ]; simp_rw [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith)
      (by linarith), show 1 - p + p / 2 + p / 2 = 1 by ring, ENNReal.ofReal_one])
  have _ := hprob
  refine ⟨hprob, (prob_compl_eq_zero_iff hmS).mp (by rw [heval _ hmS.compl]; simp), ?_, ?_⟩
  · rw [heval _ (measurableSet_singleton _).compl,
      Set.indicator_of_mem (fun h ↦ by linarith [Set.mem_singleton_iff.mp h]),
      Set.indicator_of_notMem (by simp : R ∉ ({R}ᶜ : Set ℝ)),
      Set.indicator_of_mem (fun h ↦ by linarith [Set.mem_singleton_iff.mp h])]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  · rw [heval _ (measurableSet_singleton _).compl,
      Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ ({0}ᶜ : Set ℝ)),
      Set.indicator_of_mem (fun h ↦ by linarith [Set.mem_singleton_iff.mp h]),
      Set.indicator_of_mem (fun h ↦ by linarith [Set.mem_singleton_iff.mp h])]
    simp only [Pi.one_apply, mul_one, mul_zero, zero_add]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

private lemma threeDiracMeasure_tail {p R₀ νn R : ℝ} (hp0 : 0 ≤ p) (hR₀ : 0 < R₀) (hR : 0 ≤ R)
    (hp_eq : p = Real.exp (-R₀ ^ νn)) (hν1 : 0 < νn) :
    (threeDiracMeasure p R₀).real {x | R < dist x 0} ≤ Real.exp (-R ^ νn) := by
  let S : Set ℝ := {x : ℝ | R < dist x 0}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
  rw [threeDiracMeasure, Measure.real, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS,
    Measure.dirac_apply' _ hS, Set.indicator_of_notMem (by simp [S, not_lt.mpr hR]), mul_zero,
    zero_add]
  rcases lt_or_ge R R₀ with hlt | hge
  · rw [Set.indicator_of_mem (by simpa [S, Real.dist_eq, abs_of_pos hR₀] using hlt),
      Set.indicator_of_mem (by simpa [S, Real.dist_eq, abs_of_pos hR₀] using hlt),
      Pi.one_apply, Pi.one_apply, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith),
      show p / 2 + p / 2 = p by ring, ENNReal.toReal_ofReal hp0, hp_eq]
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow hR hlt.le hν1.le))
  · rw [Set.indicator_of_notMem (by simpa [S, Real.dist_eq, abs_of_pos hR₀] using hge),
      Set.indicator_of_notMem (by simpa [S, Real.dist_eq, abs_of_pos hR₀] using hge),
      mul_zero, add_zero, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

private lemma measure_pi_even_subset {n : ℕ} (G₀ G₁ : Measure ℝ)
    [IsProbabilityMeasure G₀] [IsProbabilityMeasure G₁] (U : Set ℝ) :
    (Measure.pi fun i : Fin n ↦ if i.1 % 2 = 0 then G₀ else G₁)
      (Set.univ.pi fun i : Fin n ↦ if i.1 % 2 = 0 then U else Set.univ) =
      (G₀ U) ^ (Finset.univ.filter (fun i : Fin n ↦ i.1 % 2 = 0)).card := by
  have _ : ∀ i : Fin n, IsProbabilityMeasure (if i.1 % 2 = 0 then G₀ else G₁) :=
    fun i ↦ by split_ifs <;> assumption
  rw [Measure.pi_pi]
  let V₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 % 2 = 0)
  trans ∏ i : Fin n, if i ∈ V₀ then G₀ U else 1
  · exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i.1 % 2 = 0 <;> simp [V₀, hi]
  · rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma liminfGap_p_lower {n : ℕ}
    (hnN : Nat.ceil (Real.exp (Real.exp (19200 ^ 2))) + 100 ≤ n) :
    (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      Real.exp (-(10 * Real.sqrt (Real.log n * Real.log (Real.log n))) ^
        (2 - 1 / Real.sqrt (Real.log (Real.log n)))) := by
  have hn : 100 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let L := Real.log (n : ℝ); let LL := Real.log L; let t := Real.sqrt LL
  let νn : ℝ := 2 - 1 / t; let Rn : ℝ := 10 * Real.sqrt (L * LL)
  have hLL_ge : (19200 : ℝ) ^ 2 ≤ LL := by
    have hN : Real.exp (Real.exp (19200 ^ 2)) ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp (19200 ^ 2))) ≤ n))
    have h1 : Real.exp (19200 ^ 2) ≤ L := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN
    simpa only [LL, Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have ht_ge : 19200 ≤ t :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19200)).symm ▸ Real.sqrt_le_sqrt hLL_ge
  have ht_pos : 0 < t := by linarith
  obtain ⟨_, hLL_gt1⟩ := log_and_log_log_of_hundred_le hn
  have hL_pos : 0 < L := by linarith
  have hLL_eq : LL = t ^ 2 := (Real.sq_sqrt (zero_le_one.trans hLL_gt1.le)).symm
  have hexp_t : LL * Real.exp (-t / 2) ≤ 48 / t := by
    have h3 := pow_div_factorial_le_exp (by positivity : 0 ≤ t / 2) 3
    rw [show (3 : ℕ).factorial = 6 by decide] at h3
    rw [hLL_eq, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) h3).trans_eq
      (by field_simp [ht_pos.ne']; ring)
  have hR_eq : Rn ^ νn = 10 ^ νn * (LL ^ (νn / 2) * Real.exp (-t / 2)) * L := by
    have hLr : L ^ (-1 / (2 * t)) = Real.exp (-t / 2) := by
      rw [Real.rpow_def_of_pos hL_pos, show Real.log L = t ^ 2 from hLL_eq]
      congr 1; field_simp [ht_pos.ne']
    dsimp only [Rn]
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * νn = νn / 2 by ring,
      Real.mul_rpow hL_pos.le (zero_le_one.trans hLL_gt1.le),
      show νn / 2 = 1 + (-1 / (2 * t)) by dsimp only [νn]; ring,
      Real.rpow_add hL_pos, Real.rpow_one, hLr]; ring
  have hR_nu : Rn ^ νn ≤ (1 / 4) * L := by
    have h10 : (10 : ℝ) ^ νn ≤ 100 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show νn ≤ 2 by dsimp only [νn]; linarith [div_nonneg zero_le_one ht_pos.le])).trans_eq
      (by norm_num)
    have hLL_p : LL ^ (νn / 2) ≤ LL := (Real.rpow_le_rpow_of_exponent_le hLL_gt1.le
      (show νn / 2 ≤ 1 by dsimp only [νn]; linarith [div_nonneg zero_le_one ht_pos.le])).trans_eq
      (Real.rpow_one LL)
    have h1 : 10 ^ νn * (LL ^ (νn / 2) * Real.exp (-t / 2)) ≤ 100 * (48 / t) :=
      (mul_le_mul h10 (mul_le_mul_of_nonneg_right hLL_p (Real.exp_pos _).le)
        (by positivity) (by norm_num)).trans (mul_le_mul_of_nonneg_left hexp_t (by norm_num))
    rw [hR_eq]; exact mul_le_mul_of_nonneg_right
      (h1.trans (by rw [mul_div_assoc', div_le_iff₀ ht_pos]; linarith)) hL_pos.le
  rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  exact Real.exp_le_exp.mpr (by change -(1 / 4 : ℝ) * L ≤ -Rn ^ νn; linarith)

private lemma liminfGap_posterior_le_on_good {n : ℕ} (hn : 100 ≤ n) (R σ ζ : ℝ)
    (hR_pos : 0 < R) (hR_sq : R ^ 2 = 100 * (Real.log n * Real.log (Real.log n)))
    (hσ_sq : σ ^ 2 = (Real.log n * Real.log (Real.log n)) / (n * Real.log 4)) (hζ_pos : 0 < ζ)
    {y : Fin n → ℝ} (hy0 : ∀ i : Fin n, i.1 % 2 = 0 → y i ∈ ({0, R, -R} : Set ℝ))
    (hyR : ∃ i : Fin n, i.1 % 2 = 0 ∧ y i = R) (hy_zero : ∃ j : Fin n, j.1 % 2 = 0 ∧ y j = 0) :
    let P₀ := oraclePartition (fun i ↦ i % 2) n
    let f : Fin n → Fin n → ℝ := fun s t ↦
      gaussianBSFKernel ζ σ (fun x₁ x₂ ↦ (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x₁ x₂).toReal)
        (y s) (y t)
    bsfPosterior (fun _ ↦ (1 : ℝ)) f ((4 : ℝ)⁻¹ ^ n * ζ) P₀ ≤
      (n : ℝ) * (4 : ℝ)⁻¹ ^ (49 * n) * Real.exp 1 := by
  intro P₀ f; have hn2 : 2 ≤ n := by omega
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_symm : ∀ s t, f s t = f t s :=
    fun s t ↦ gaussianBSFKernel_symm ζ σ riemannian_real_symm (y s) (y t)
  have hf_pos : ∀ s t, 0 < f s t := fun s t ↦ gaussianBSFKernel_pos hζ_pos σ _ (y s) (y t)
  let V₀ := Finset.univ.filter (fun i : Fin n ↦ i.1 % 2 = 0)
  let V₁ := Finset.univ.filter (fun i : Fin n ↦ i.1 % 2 = 1)
  have hV₀_ne : V₀.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hV₁_ne : V₁.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdisj01 : Disjoint V₀ V₁ := Finset.disjoint_left.mpr fun i h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hP₀_parts : P₀.parts = {V₀, V₁} := by
    change (oraclePartition (fun i ↦ i % 2) n).parts = {V₀, V₁}
    rw [oraclePartition_parts, oraclePartition_mod_two_image_eq hn2, Finset.image_insert,
      Finset.image_singleton]
  let Qparts := (({R, 0, -R} : Finset ℝ).image (fun c ↦ V₀.filter fun i ↦ y i = c)).erase ∅
  have hQ_exists : ∀ a ∈ V₀, ∃! A ∈ Qparts, a ∈ A := fun a ha ↦ by
    have hc : y a ∈ ({R, 0, -R} : Finset ℝ) := by
      rcases hy0 a (Finset.mem_filter.mp ha).2 with h | h | h <;> rw [h] <;> simp
    refine ⟨V₀.filter fun i ↦ y i = y a, ⟨Finset.mem_erase.mpr ⟨Finset.ne_empty_of_mem
      (Finset.mem_filter.mpr ⟨ha, rfl⟩), Finset.mem_image.mpr ⟨y a, hc, rfl⟩⟩,
      Finset.mem_filter.mpr ⟨ha, rfl⟩⟩, fun B ⟨hBQ, haB⟩ ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hBQ).2 with ⟨c, _, rfl⟩
    rw [← (Finset.mem_filter.mp haB).2]
  let Q : Finpartition V₀ := Finpartition.ofExistsUnique Qparts (fun _ hA _ hi ↦ by
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hA).2 with ⟨_, _, rfl⟩
    exact (Finset.mem_filter.mp hi).1) hQ_exists (Finset.notMem_erase _ _)
  have hpart : ∀ c ∈ ({R, 0, -R} : Finset ℝ), (∃ i : Fin n, i.1 % 2 = 0 ∧ y i = c) →
      (V₀.filter fun i ↦ y i = c) ∈ Q.parts := fun c hc ⟨i, hi, hyi⟩ ↦ Finset.mem_erase.mpr
    ⟨Finset.ne_empty_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hyi⟩), Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
  have hQ_card_ge2 : 2 ≤ Q.parts.card := by
    have hne : (V₀.filter fun i ↦ y i = R) ≠ (V₀.filter fun i ↦ y i = 0) := fun h ↦ by
      obtain ⟨i₀, hi₀, hyi₀⟩ := hyR
      linarith [(Finset.mem_filter.mp (h ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩, hyi₀⟩)).2]
    simpa [Finset.card_pair hne] using Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨hpart R (by simp) hyR, Finset.singleton_subset_iff.mpr (hpart 0 (by simp) hy_zero)⟩)
  have hQ_card_le3 : Q.parts.card ≤ 3 :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (Finset.card_image_le.trans Finset.card_le_three)
  let P' : Finpartition (Finset.univ : Finset (Fin n)) :=
    Finpartition.ofExistsUnique (insert V₁ Q.parts) (fun _ _ ↦ Finset.subset_univ _)
      (fun a _ ↦ by
        by_cases ha0 : a.1 % 2 = 0
        · obtain ⟨A, ⟨hAQ, haA⟩, huniq⟩ :=
            hQ_exists a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩)
          exact ⟨A, ⟨Finset.mem_insert_of_mem hAQ, haA⟩, fun B ⟨hBP, haB⟩ ↦
            (Finset.mem_insert.mp hBP).elim (fun h ↦ absurd (Finset.mem_filter.mp (h ▸ haB)).2
              (by omega)) (fun hBQ ↦ huniq B ⟨hBQ, haB⟩)⟩
        · exact ⟨V₁, ⟨Finset.mem_insert_self _ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega⟩⟩, fun B ⟨hBP, haB⟩ ↦ (Finset.mem_insert.mp hBP).elim id
              (fun hBQ ↦ absurd (Finset.mem_filter.mp (Q.le hBQ haB)).2 ha0)⟩)
      (fun hbot ↦ (Finset.mem_insert.mp hbot).elim (fun h ↦ hV₁_ne.ne_empty h.symm)
        (Q.ne_empty · rfl))
  have hV₁_notMem : V₁ ∉ Q.parts := fun hmem ↦
    Finset.disjoint_left.mp hdisj01 (Q.le hmem hV₁_ne.choose_spec) hV₁_ne.choose_spec
  have hQ_part_eq : ∀ u : V₀, Q.part u.1 = V₀.filter fun i ↦ y i = y u.1 := fun u ↦ by
    rcases Finset.mem_image.mp (Finset.mem_erase.mp (Q.part_mem.mpr u.2)).2 with ⟨c, _, hc⟩
    have hu : u.1 ∈ V₀.filter fun i ↦ y i = c := by rw [hc]; exact Q.mem_part u.2
    rw [← hc, ← (Finset.mem_filter.mp hu).2]
  let ε : ℝ := ζ * (4 : ℝ)⁻¹ ^ (50 * n); let Q' := subPartition Q
  have _ : Nonempty V₀ := hV₀_ne.coe_sort
  have hbetween_Q' : ∀ s t : V₀, ¬ sameClusterPartition Q' s t → f s.1 t.1 ≤ ε := fun s t hnot ↦ by
    have hne : y s.1 ≠ y t.1 := fun heq ↦
      hnot ((sameClusterPartition_subPartition_iff Q s t).mpr (by
        rw [hQ_part_eq s, hQ_part_eq t, heq]))
    have hR_le : R ≤ dist (y s.1) (y t.1) := by
      rw [Real.dist_eq]
      rcases hy0 s.1 (Finset.mem_filter.mp s.2).2 with h | h | h <;>
        rcases hy0 t.1 (Finset.mem_filter.mp t.2).2 with h' | h' | h' <;>
        rw [h, h'] at hne ⊢ <;> first | exact absurd rfl hne |
          exact le_abs.mpr (Or.inl (by linarith)) | exact le_abs.mpr (Or.inr (by linarith))
    obtain ⟨_, _⟩ := log_and_log_log_of_hundred_le hn
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hratio : R ^ 2 / (2 * σ ^ 2) = ((50 * n : ℕ) : ℝ) * Real.log 4 := by
      rw [hR_sq, hσ_sq]; push_cast
      field_simp [(by linarith : (0 : ℝ) < Real.log n).ne',
        (by linarith : (0 : ℝ) < Real.log (Real.log n)).ne', hlog4.ne', hn_pos.ne']; ring
    have hexp_le : -((Manifold.riemannianEDist 𝓘(ℝ, ℝ) (y s.1) (y t.1)).toReal ^ 2) /
        (2 * σ ^ 2) ≤ -(((50 * n : ℕ) : ℝ) * Real.log 4) := by
      rw [riemannian_real_dist_eq, neg_div, ← hratio]
      exact neg_le_neg
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hR_pos.le hR_le 2) (by positivity))
    dsimp only [f, ε]; rw [gaussianBSFKernel_apply]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_le).trans_eq
      (by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow])) hζ_pos.le
  have hwithin_Q' : ∀ s t : V₀, sameClusterPartition Q' s t → s ≠ t → ζ ≤ f s.1 t.1 :=
    fun s t hsc _ ↦ by
      have hmem : s.1 ∈ V₀.filter fun i ↦ y i = y t.1 := by
        rw [← hQ_part_eq t, ← (sameClusterPartition_subPartition_iff Q s t).mp hsc]
        exact Q.mem_part s.2
      have heq : y s.1 = y t.1 := (Finset.mem_filter.mp hmem).2
      dsimp only [f]; rw [gaussianBSFKernel_apply, heq, riemannian_real_dist_eq, dist_self]; simp
  have hdet := det_ratio_le_exp_of_between_le_within Q' (f := fun i j : V₀ ↦ f i.1 j.1)
    (fun s t ↦ hf_symm s.1 t.1) (fun s t _ ↦ (hf_pos s.1 t.1).le)
    (by dsimp only [ε]; positivity) hζ_pos hbetween_Q' hwithin_Q'
  rw [Fintype.card_coe, ← symmClusterDet_of_nonempty f hV₀_ne, prod_clusterDet_subPartition,
    Finset.prod_congr rfl (fun W _ ↦ clusterDet_eq_symmClusterDet f W),
    subPartition_parts_card] at hdet
  let lam : ℝ := (4 : ℝ)⁻¹ ^ n * ζ; have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hP'_uw_pos := bsfUnnormWeight_pos hlam_pos (fun _ ↦ zero_lt_one) (r := fun _ ↦ (1 : ℝ))
    (f := f) (P := P') fun _ _ ↦ symmClusterDet_pos_of_pos hf_symm (fun s t _ ↦ hf_pos s t) _
  have hP'_card : P'.parts.card = Q.parts.card + 1 := Finset.card_insert_of_notMem hV₁_notMem
  have hpost_le : bsfPosterior (fun _ ↦ 1) f lam P₀ ≤
      bsfUnnormWeight (fun _ ↦ 1) f lam P₀ / bsfUnnormWeight (fun _ ↦ 1) f lam P' :=
    (bsfPosterior_le_factorial_div hlam_pos (fun _ ↦ zero_lt_one) hf_symm
      (fun s t _ ↦ (hf_pos s t).le) P₀ P' hP'_uw_pos).trans
      (mul_le_of_le_one_left (div_nonneg (bsfUnnormWeight_nonneg hlam_pos.le
        (fun _ ↦ zero_le_one) hf_symm (fun s t _ ↦ (hf_pos s t).le) P₀) hP'_uw_pos.le)
        (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le (by
          rw [oraclePartition_mod_two_card_eq_two hn2, hP'_card]; omega)) (by positivity)))
  have hw_ratio : bsfUnnormWeight (fun _ ↦ 1) f lam P₀ / bsfUnnormWeight (fun _ ↦ 1) f lam P' =
      lam⁻¹ ^ (Q.parts.card - 1) * (symmClusterDet f V₀ / ∏ W ∈ Q.parts, symmClusterDet f W) := by
    have hne01 : V₀ ≠ V₁ := fun h ↦
      Finset.disjoint_left.mp hdisj01 hV₀_ne.choose_spec (h ▸ hV₀_ne.choose_spec)
    rw [bsfUnnormWeight_const_root, bsfUnnormWeight_const_root, one_mul, hP₀_parts,
      Finset.prod_pair hne01, ← hP₀_parts, oraclePartition_mod_two_card_eq_two hn2, hP'_card,
      show P'.parts = insert V₁ Q.parts from rfl, Finset.prod_insert hV₁_notMem]
    have hdet1 : symmClusterDet f V₁ ≠ 0 :=
      (symmClusterDet_pos_of_pos hf_symm (fun s t _ ↦ hf_pos s t) V₁).ne'
    have hdetQ : (∏ W ∈ Q.parts, symmClusterDet f W) ≠ 0 :=
      (Finset.prod_pos fun W _ ↦ symmClusterDet_pos_of_pos hf_symm (fun s t _ ↦ hf_pos s t) W).ne'
    rw [show lam ^ (Q.parts.card + 1) = lam ^ 2 * lam ^ (Q.parts.card - 1) by
      rw [← pow_add, show 2 + (Q.parts.card - 1) = Q.parts.card + 1 by omega], inv_pow]
    field_simp [hlam_pos.ne', hdet1, hdetQ]
  have hV₀_le_n : (V₀.card : ℝ) ≤ n :=
    Nat.cast_le.mpr (by simpa [Finset.card_univ] using V₀.card_le_univ)
  have hpow_le1 : ((V₀.card : ℝ) * (lam⁻¹ * ε)) ^ (Q.parts.card - 1) ≤
      (n : ℝ) * (4 : ℝ)⁻¹ ^ (49 * n) := by
    have hle : lam⁻¹ * ε = (4 : ℝ)⁻¹ ^ (49 * n) := by
      dsimp only [lam, ε]; rw [mul_inv, ← inv_pow, inv_inv, show 50 * n = n + 49 * n by omega,
        pow_add]; field_simp [hζ_pos.ne']; rw [← mul_pow]; norm_num
    have h2 : (n : ℝ) * (4 : ℝ)⁻¹ ^ (49 * n) ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact (nat_cast_le_four_pow n).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [hle]; exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hV₀_le_n (by positivity)) _).trans
      (pow_le_self_of_le_one (by positivity) h2 (by omega))
  have hexp_le1 : Real.exp ((ε / ζ) * ((Q.parts.card - 1 : ℕ) * (V₀.card : ℝ))) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    rw [show ε / ζ = (4 : ℝ)⁻¹ ^ (50 * n) by dsimp only [ε]; field_simp [hζ_pos.ne']]
    have h4_50 : ((Q.parts.card - 1 : ℕ) : ℝ) * (V₀.card : ℝ) ≤ (4 : ℝ) ^ (50 * n) := calc
      ((Q.parts.card - 1 : ℕ) : ℝ) * (V₀.card : ℝ) ≤ 2 * (n : ℝ) := mul_le_mul
        (by exact_mod_cast (by omega : Q.parts.card - 1 ≤ 2)) hV₀_le_n
        (Nat.cast_nonneg _) (by positivity)
      _ ≤ 2 * (4 : ℝ) ^ n := by linarith [nat_cast_le_four_pow n]
      _ ≤ (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
      _ ≤ (4 : ℝ) ^ (50 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_left h4_50 (by positivity)).trans_eq
      (by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow])
  calc bsfPosterior (fun _ ↦ 1) f lam P₀ ≤ _ := hpost_le
    _ = _ := hw_ratio
    _ ≤ lam⁻¹ ^ (Q.parts.card - 1) * (((V₀.card : ℝ) * ε) ^ (Q.parts.card - 1) *
          Real.exp ((ε / ζ) * ((Q.parts.card - 1 : ℕ) * (V₀.card : ℝ)))) :=
        mul_le_mul_of_nonneg_left hdet (by positivity)
    _ = ((V₀.card : ℝ) * (lam⁻¹ * ε)) ^ (Q.parts.card - 1) *
          Real.exp ((ε / ζ) * ((Q.parts.card - 1 : ℕ) * (V₀.card : ℝ))) := by
        rw [mul_pow, ← mul_assoc, mul_assoc (lam⁻¹ ^ (Q.parts.card - 1)), ← mul_pow]; ring
    _ ≤ _ := mul_le_mul hpow_le1 hexp_le1 (Real.exp_pos _).le (by positivity)

private noncomputable def liminfGapNuSeq (n : ℕ) : ℝ :=
  if n < 100 then 2 else 2 - 1 / Real.sqrt (Real.log (Real.log n))

private noncomputable def liminfGapSigma (n : ℕ) : ℝ :=
  Real.sqrt ((Real.log (max n 100) * Real.log (Real.log (max n 100))) /
    ((max n 1 : ℝ) * Real.log 4))

private noncomputable def liminfGapZeta (n : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * liminfGapSigma n)⁻¹

private noncomputable def liminfGapLam (n : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ n * liminfGapZeta n

private lemma liminfGap_params_pos :
    ∀ᶠ n in Filter.atTop,
      (0 : ℝ) < 1 ∧ 0 < liminfGapLam n ∧ 0 < liminfGapZeta n ∧ 0 < liminfGapSigma n :=
  Eventually.of_forall fun n ↦ by
    obtain ⟨h3, h1⟩ : (3 : ℝ) < Real.log (max (n : ℝ) 100) ∧
        (1 : ℝ) < Real.log (Real.log (max (n : ℝ) 100)) := by
      have h := log_and_log_log_of_hundred_le (le_max_right n 100); push_cast at h; exact h
    have h3' : 0 < Real.log (max (n : ℝ) 100) := by linarith
    have h1' : 0 < Real.log (Real.log (max (n : ℝ) 100)) := by linarith
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hm1 : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hσ : 0 < liminfGapSigma n := by
      dsimp only [liminfGapSigma]; exact Real.sqrt_pos.mpr (by positivity)
    have hζ : 0 < liminfGapZeta n := by dsimp only [liminfGapZeta]; positivity
    exact ⟨zero_lt_one, by dsimp only [liminfGapLam]; positivity, hζ, hσ⟩

/-- **Erratum 3b (`main_bj.tex` L721–722, `L1855`, `L1868`)**: even after repairing
`ρ n := ζ n / (δ n * lam n)`, replacing `ν_n` in `(iv)` by `ν := liminf ν_n` in `(v)`
(`(log n) ^ (2 / ν) / [σ_n^2 log ρ_n] = o(1)`) remains false when `ν_n` approaches `ν` slowly
from below (`∫ bsfMisclusterProb → 1`). -/
theorem thm_General_Mixture_Consistency_liminf_gap_disproof :
    let P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) :=
      fun n ↦ oraclePartition (fun i ↦ i % 2) n
    let z : ∀ n, Fin n → Fin 2 := fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    let ν : ℝ := 2
    let ν_seq : ℕ → ℝ := fun n ↦
      if n < 100 then 2 else 2 - 1 / Real.sqrt (Real.log (Real.log n))
    let R_seq : ℕ → ℝ := fun n ↦
      10 * Real.sqrt (Real.log (max n 100) * Real.log (Real.log (max n 100)))
    let p_seq : ℕ → ℝ := fun n ↦ Real.exp (-(R_seq n) ^ (ν_seq n))
    let G : ∀ _n : ℕ, Fin 2 → Measure ℝ := fun n k ↦
      if k = 0 then ENNReal.ofReal (1 - p_seq n) • Measure.dirac 0 +
        ENNReal.ofReal (p_seq n / 2) • Measure.dirac (R_seq n) +
        ENNReal.ofReal (p_seq n / 2) • Measure.dirac (-R_seq n)
      else Measure.dirac (Real.exp n)
    let μ_cl : ∀ _n : ℕ, Fin 2 → ℝ := fun n k ↦ if k = 0 then 0 else Real.exp n
    let D_min : ℕ → ℝ := fun n ↦ Real.exp n
    let r : ∀ _n : ℕ, ℝ → ℝ := fun _ _ ↦ 1
    let δ : ℕ → ℝ := fun _ ↦ 1
    let σ : ℕ → ℝ := fun n ↦
      Real.sqrt ((Real.log (max n 100) * Real.log (Real.log (max n 100))) /
        ((max n 1 : ℝ) * Real.log 4))
    let ζ : ℕ → ℝ := fun n ↦ (Real.sqrt (2 * Real.pi) * σ n)⁻¹
    let lam : ℕ → ℝ := fun n ↦ (4 : ℝ)⁻¹ ^ n * ζ n
    let ρ : ℕ → ℝ := fun n ↦ ζ n / (δ n * lam n)
    let C : ℝ := 1
    let d_g : ℝ → ℝ → ℝ := fun x y ↦ (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y).toReal
    let μ : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i)
    SatisfiesAssump3 𝓘(ℝ, ℝ) (id : ℝ → ℝ) ∧
    (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) ∧
    (∀ n k, IsProbabilityMeasure (G n k)) ∧
    (∀ n k, TauCeti.IsFrechetBarycenter 2 (G n k) (μ_cl n k) ∧
      ∀ w : ℝ, TauCeti.IsFrechetBarycenter 2 (G n k) w → w = μ_cl n k) ∧
    (∀ᶠ n in Filter.atTop, 0 < D_min n) ∧
    (∀ n (k ℓ : Fin 2), k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ)) ∧
    SatisfiesAssump1 r δ ∧ SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) ∧
    (∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n) ρ) ∧
    0 < C ∧ 0 < ν ∧ ν ≤ Filter.liminf ν_seq Filter.atTop ∧
    (∀ n (k : Fin 2) {R : ℝ}, 0 ≤ R →
      (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n))) ∧
    LittleO (fun n ↦ (Real.log n) ^ (2 / ν)) (fun n ↦ (σ n) ^ 2 * Real.log (ρ n)) ∧
    LittleO (fun n ↦ (σ n) ^ 2 * Real.log (ρ n)) (fun n ↦ (D_min n) ^ 2) ∧
    Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      atTop (nhds 1) ∧
    ¬ Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      atTop (nhds 0) ∧
    ¬ IsClusteringConsistent μ (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n)) := by
  intro P₀ z ν ν_seq R_seq p_seq G μ_cl D_min r δ σ ζ lam ρ C d_g μ
  let Z : ∀ n, (Fin n → ℝ) → ℝ := fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
    (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)) (lam n) (P₀ n)
  have hlog_max : ∀ n : ℕ, 3 < Real.log (max (n : ℝ) 100) ∧
      1 < Real.log (Real.log (max (n : ℝ) 100)) := fun n ↦ by
    have h := log_and_log_log_of_hundred_le (le_max_right n 100); push_cast at h; exact h
  have hR_pos : ∀ n : ℕ, 10 < R_seq n := fun n ↦ by
    obtain ⟨h3, h1⟩ := hlog_max n
    have hsq : 1 < Real.sqrt (Real.log (max (n : ℝ) 100) * Real.log (Real.log (max (n : ℝ) 100))) :=
      Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
    dsimp only [R_seq]; linarith
  have hν_bnd : ∀ n, 1 < ν_seq n ∧ ν_seq n ≤ 2 := fun n ↦ by
    dsimp only [ν_seq]; split_ifs with hn
    · norm_num
    · have hsq : 1 < Real.sqrt (Real.log (Real.log n)) := Real.sqrt_one.symm ▸
        Real.sqrt_lt_sqrt zero_le_one (log_and_log_log_of_hundred_le (not_lt.mp hn)).2
      have hinv := (div_lt_one (by linarith)).mpr hsq
      have hnn : 0 ≤ 1 / Real.sqrt (Real.log (Real.log n)) := by positivity
      exact ⟨by linarith, by linarith⟩
  have hp_bnd : ∀ n, 0 < p_seq n ∧ p_seq n < 1 / 2 := fun n ↦ by
    have hpow : 1 < (R_seq n) ^ (ν_seq n) :=
      Real.one_lt_rpow (by linarith [hR_pos n]) (by linarith [(hν_bnd n).1])
    have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    exact ⟨Real.exp_pos _, (Real.exp_lt_exp.mpr (by linarith)).trans hexp1⟩
  have hG_eq0 : ∀ n, G n 0 = threeDiracMeasure (p_seq n) (R_seq n) := fun n ↦ by
    dsimp only [G, threeDiracMeasure]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hG0_props (n : ℕ) := threeDiracMeasure_props (R := R_seq n)
    (hp_bnd n).1 (hp_bnd n).2 (by linarith [hR_pos n])
  have hProbG : ∀ n k, IsProbabilityMeasure (G n k) := fun n ↦ fin_two_cases
    (by rw [hG_eq0]; exact (hG0_props n).1) (by
      dsimp only [G]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      exact Measure.dirac.isProbabilityMeasure)
  have hσ_pos : ∀ n, 0 < σ n := fun n ↦ by
    obtain ⟨h3, h1⟩ := hlog_max n; have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hm1 : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    dsimp only [σ]; exact Real.sqrt_pos.mpr (by positivity)
  have hζ_pos : ∀ n, 0 < ζ n := fun n ↦ by have := hσ_pos n; dsimp only [ζ]; positivity
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by have := hζ_pos n; dsimp only [lam]; positivity
  have hρ_eq : ∀ n, ρ n = (4 : ℝ) ^ n := fun n ↦ by
    dsimp only [ρ, δ, lam]; rw [one_mul, inv_pow]; field_simp [(hζ_pos n).ne']
  have hσ_sq_rho : ∀ n ≥ 100, (σ n) ^ 2 * Real.log (ρ n) = Real.log n * Real.log (Real.log n) :=
    fun n hn ↦ by
      have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      obtain ⟨_, _⟩ := log_and_log_log_of_hundred_le hn
      have hσ_sq :
          (σ n) ^ 2 = (Real.log n * Real.log (Real.log n)) / ((n : ℝ) * Real.log 4) := by
        dsimp only [σ]
        rw [max_eq_left (by exact_mod_cast hn), max_eq_left (by exact_mod_cast (by omega : 1 ≤ n)),
          Real.sq_sqrt (by positivity)]
      rw [hσ_sq, hρ_eq n, Real.log_pow]
      field_simp [hlog4.ne', (Nat.cast_pos.mpr (by omega : 0 < n)).ne']
  have hv_o : LittleO (fun n ↦ (Real.log n) ^ (2 / ν)) (fun n ↦ (σ n) ^ 2 * Real.log (ρ n)) :=
    littleO_iff.mpr ((tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) :
      Tendsto (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ))) atTop (nhds 0)).congr'
      (eventually_ge_atTop 100 |>.mono fun n hn ↦ by
        have hlogn : 0 < Real.log (n : ℝ) := by linarith [(log_and_log_log_of_hundred_le hn).1]
        dsimp only; rw [show (2 : ℝ) / ν = 1 by dsimp only [ν]; norm_num, Real.rpow_one,
          hσ_sq_rho n hn]; field_simp [hlogn.ne']))
  have hvi_o : LittleO (fun n ↦ (σ n) ^ 2 * Real.log (ρ n)) (fun n ↦ (D_min n) ^ 2) := by
    refine littleO_iff.mpr ?_
    refine squeeze_zero' (eventually_ge_atTop 100 |>.mono fun n hn ↦ ?_)
      (eventually_ge_atTop 100 |>.mono fun n hn ↦ ?_)
      (tendsto_pow_mul_geom 2 (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    · rw [hσ_sq_rho n hn]; obtain ⟨h3, h1⟩ := log_and_log_log_of_hundred_le hn
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    · rw [hσ_sq_rho n hn]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      obtain ⟨h3, h1⟩ := log_and_log_log_of_hundred_le hn
      have hl1 : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have hl2 : Real.log (Real.log (n : ℝ)) ≤ n :=
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans hl1
      have hexp_ge : (2 : ℝ) ^ n ≤ (D_min n) ^ 2 :=
        ((pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) n).trans_eq
          (by rw [← Real.exp_nat_mul, mul_one])).trans
          (by have := one_le_exp (Nat.cast_nonneg n); dsimp only [D_min]; nlinarith)
      exact (div_le_div₀ (sq_nonneg _)
        (by rw [sq]; exact mul_le_mul hl1 hl2 (by linarith) hn_pos.le)
        (by positivity) hexp_ge).trans_eq (by rw [one_div, inv_pow, div_eq_mul_inv])
  have hZ_mm : ∀ n, Measurable (Z n) ∧ ∀ y, 0 ≤ Z n y ∧ Z n y ≤ 1 := fun n ↦
    bsfMisclusterProb_real_meas_mem_Icc (hζ_pos n) (hlam_pos n) (P₀ n)
  have htend1 : Tendsto (fun n ↦ ∫ y, Z n y ∂(μ n)) atTop (nhds 1) := by
    have htail_comp : Tendsto (fun n : ℕ ↦
        (Real.exp (-(1 / 8 : ℝ) * Real.sqrt n) + Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ n) +
          (n : ℝ) * (4 : ℝ)⁻¹ ^ (49 * n) * Real.exp 1) atTop (nhds 0) := by
      have h1 := tendsto_pow_mul_exp_neg_sqrt 0 (by norm_num : (0 : ℝ) < 1 / 8)
      have hsq2_gt1 : 1 < Real.sqrt 2 :=
        Real.sqrt_one.symm ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
      have h2 := (tendsto_pow_mul_geom 0 (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)).le
        (inv_lt_one_of_one_lt₀ hsq2_gt1)).const_mul (Real.sqrt 2)
      have hq49 : ((4 : ℝ)⁻¹ ^ 49) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1) (by norm_num : 49 ≠ 0)
      have h3 := (tendsto_pow_mul_geom 1 (by positivity) hq49).const_mul (Real.exp 1)
      simpa only [pow_zero, one_mul, mul_zero, add_zero] using
        (h1.add h2).add (h3.congr fun n ↦ by rw [pow_one, ← pow_mul]; ring)
    have hpost_0 : Tendsto (fun n ↦ ∫ y, 1 - Z n y ∂(μ n)) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦
          integral_nonneg fun y ↦ sub_nonneg.mpr ((hZ_mm n).2 y).2) ?_ htail_comp
      filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp (Real.exp (19200 ^ 2))) + 100)] with
        n hnN
      have hn : 100 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hp_lower : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ p_seq n := by
        dsimp only [p_seq, R_seq, ν_seq]
        rw [max_eq_left (by exact_mod_cast hn : (100 : ℝ) ≤ n),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)]
        exact liminfGap_p_lower hnN
      let V₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 % 2 = 0)
      have hV₀_ge : n / 2 ≤ V₀.card := by
        have hinj : Function.Injective (fun k : Fin (n / 2) ↦
            (⟨2 * k.1, by have := k.isLt; omega⟩ : Fin n)) :=
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
        have himg : (Finset.univ : Finset (Fin (n / 2))).image
            (fun k : Fin (n / 2) ↦ (⟨2 * k.1, by have := k.isLt; omega⟩ : Fin n)) ⊆ V₀ :=
          Finset.image_subset_iff.mpr fun k _ ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mul_mod_right 2 k.1⟩
        simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card himg
      have _ := (hG0_props n).1; have _ : IsProbabilityMeasure (G n 1) := hProbG n 1
      have hμ_eq : μ n = Measure.pi fun i : Fin n ↦
          if i.1 % 2 = 0 then threeDiracMeasure (p_seq n) (R_seq n) else G n 1 := by
        dsimp only [μ]; congr 1; ext i; by_cases hi : i.1 % 2 = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, show z n i = 0 from Fin.ext hi, hG_eq0]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, show z n i = 1 from
            Fin.ext (by have := Nat.mod_lt i.1 (by decide : 0 < 2); dsimp [z]; omega)]
      let S₀ : Set ℝ := {0, R_seq n, -R_seq n}
      let A : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ if i.1 % 2 = 0 then S₀ else Set.univ
      let B₁ := Set.univ.pi fun i : Fin n ↦ if i.1 % 2 = 0 then ({R_seq n}ᶜ : Set ℝ) else Set.univ
      let B₂ := Set.univ.pi fun i : Fin n ↦ if i.1 % 2 = 0 then ({0}ᶜ : Set ℝ) else Set.univ
      let E := A ∩ (B₁ᶜ ∩ B₂ᶜ)
      have hpi_meas : ∀ S : Set ℝ, MeasurableSet S → MeasurableSet
          (Set.univ.pi fun i : Fin n ↦ if i.1 % 2 = 0 then S else Set.univ) := fun S hS ↦
        MeasurableSet.univ_pi fun i ↦ by split_ifs <;> [exact hS; exact MeasurableSet.univ]
      have hA_meas : MeasurableSet A := hpi_meas S₀ ((measurableSet_singleton _).union
        ((measurableSet_singleton _).union (measurableSet_singleton _)))
      have hE_meas : MeasurableSet E := hA_meas.inter
        ((hpi_meas _ (measurableSet_singleton _).compl).compl.inter
          (hpi_meas _ (measurableSet_singleton _).compl).compl)
      have hAc_zero : (μ n).real Aᶜ = 0 := by
        rw [Measure.real, (prob_compl_eq_zero_iff hA_meas).mpr
          (by rw [hμ_eq, measure_pi_even_subset, (hG0_props n).2.1, one_pow]), ENNReal.toReal_zero]
      have hB1_le : (μ n).real B₁ ≤ Real.exp (-(1 / 8 : ℝ) * Real.sqrt n) := by
        rw [Measure.real, show (μ n) B₁ = (ENNReal.ofReal (1 - p_seq n / 2)) ^ V₀.card by
          rw [hμ_eq, measure_pi_even_subset, (hG0_props n).2.2.1],
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith [(hp_bnd n).2])]
        have h1m : 1 - p_seq n / 2 ≤ Real.exp (-(p_seq n / 2)) := by
          linarith [Real.add_one_le_exp (-(p_seq n / 2))]
        refine ((pow_le_pow_left₀ (by linarith [(hp_bnd n).2]) h1m _).trans_eq
          (by rw [← Real.exp_nat_mul])).trans (Real.exp_le_exp.mpr ?_)
        have hV4 : (n : ℝ) / 4 ≤ V₀.card := (div_le_iff₀ (by norm_num)).mpr
          ((by exact_mod_cast (by omega : n ≤ n / 2 * 4) : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 4).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hV₀_ge) (by norm_num)))
        have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) * n := by
          rw [Real.sqrt_eq_rpow]
          nth_rw 3 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        have hprod : (1 / 8 : ℝ) * Real.sqrt n ≤ (p_seq n / 2) * V₀.card := by
          calc (1 / 8 : ℝ) * Real.sqrt n
              ≤ (1 / 8 : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * n) :=
                mul_le_mul_of_nonneg_left hsqrt (by norm_num)
            _ = ((n : ℝ) ^ (-(1 / 4 : ℝ)) / 2) * ((n : ℝ) / 4) := by ring
            _ ≤ (p_seq n / 2) * V₀.card :=
                mul_le_mul (by linarith) hV4 (by positivity) (by positivity)
        linarith
      have hB2_le : (μ n).real B₂ ≤ Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ n := by
        rw [Measure.real, show (μ n) B₂ = (ENNReal.ofReal (p_seq n)) ^ V₀.card by
          rw [hμ_eq, measure_pi_even_subset, (hG0_props n).2.2.2],
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (hp_bnd n).1.le]
        have hsq2 : (Real.sqrt 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num))
        calc (p_seq n) ^ V₀.card ≤ (1 / 2 : ℝ) ^ (n / 2) := (pow_le_pow_left₀ (hp_bnd n).1.le
              (hp_bnd n).2.le _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hV₀_ge)
          _ = ((Real.sqrt 2)⁻¹) ^ (2 * (n / 2)) := by
              rw [pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]
          _ ≤ ((Real.sqrt 2)⁻¹) ^ (n - 1) := pow_le_pow_of_le_one (by positivity) hsq2 (by omega)
          _ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ n := by
              conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ', ← mul_assoc,
                mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
      have hEc_le : (μ n).real Eᶜ ≤
          Real.exp (-(1 / 8 : ℝ) * Real.sqrt n) + Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ n := by
        have hsub : Eᶜ ⊆ Aᶜ ∪ (B₁ ∪ B₂) := fun y hy ↦ by
          by_cases hyA : y ∈ A
          · right; by_cases hy1 : y ∈ B₁
            · exact Or.inl hy1
            · by_cases hy2 : y ∈ B₂
              · exact Or.inr hy2
              · exact absurd ⟨hyA, hy1, hy2⟩ hy
          · exact Or.inl hyA
        linarith [measureReal_mono (μ := μ n) hsub, measureReal_union_le (μ := μ n) Aᶜ (B₁ ∪ B₂),
          measureReal_union_le (μ := μ n) B₁ B₂]
      have hgood : ∀ y ∈ E, 1 - Z n y ≤ (n : ℝ) * (4 : ℝ)⁻¹ ^ (49 * n) * Real.exp 1 :=
        fun y ⟨hyA, hyB1, hyB2⟩ ↦ by
          have hy0 : ∀ i : Fin n, i.1 % 2 = 0 → y i ∈ S₀ := fun i hi ↦ by
            have := hyA i (Set.mem_univ _); dsimp only at this
            rwa [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at this
          have hyR : ∃ i : Fin n, i.1 % 2 = 0 ∧ y i = R_seq n := by
            by_contra hno; exact hyB1 fun i _ ↦ by
              dsimp only; split_ifs with hi
              · exact fun h ↦ hno ⟨i, hi, h⟩
              · trivial
          have hy_zero : ∃ j : Fin n, j.1 % 2 = 0 ∧ y j = 0 := by
            by_contra hno; exact hyB2 fun i _ ↦ by
              dsimp only; split_ifs with hi
              · exact fun h ↦ hno ⟨i, hi, h⟩
              · trivial
          obtain ⟨_, _⟩ := log_and_log_log_of_hundred_le hn
          have hm1 : max (n : ℝ) 100 = n := max_eq_left (by exact_mod_cast hn)
          have hR_sq : (R_seq n) ^ 2 = 100 * (Real.log n * Real.log (Real.log n)) := by
            dsimp only [R_seq]; rw [hm1, mul_pow, Real.sq_sqrt (by positivity)]; ring
          have hσ_sq :
              (σ n) ^ 2 = (Real.log n * Real.log (Real.log n)) / ((n : ℝ) * Real.log 4) := by
            dsimp only [σ]; rw [hm1, max_eq_left (by exact_mod_cast (by omega : 1 ≤ n)),
              Real.sq_sqrt (div_nonneg (by positivity)
                (mul_nonneg hn_pos.le (Real.log_pos (by norm_num)).le))]
          have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          let f : Fin n → Fin n → ℝ := fun s t ↦ gaussianBSFKernel (ζ n) (σ n) d_g (y s) (y t)
          have hZ_ne := (bsfTotalWeightLabeled_pos (hlam_pos n) (fun _ ↦ zero_lt_one)
            (fun s t ↦ gaussianBSFKernel_symm (ζ n) (σ n) riemannian_real_symm (y s) (y t))
            (fun s t _ ↦ (gaussianBSFKernel_pos (hζ_pos n) (σ n) d_g (y s) (y t)).le)).ne'
          rw [show 1 - Z n y = bsfPosterior (fun _ ↦ (1 : ℝ)) f (lam n) (P₀ n) by
            dsimp only [Z, f]; rw [show (fun i ↦ r n (y i)) = fun _ ↦ (1 : ℝ) by rfl,
              bsfPosterior_compl_eq_one_sub hZ_ne (P₀ n)]; ring]
          exact liminfGap_posterior_le_on_good hn (R_seq n) (σ n) (ζ n)
            (by linarith [hR_pos n]) hR_sq hσ_sq (hζ_pos n) hy0 hyR hy_zero
      have hint := integral_le_mul_measureReal_compl_add (P := μ n) hE_meas
        (measurable_const.sub (hZ_mm n).1).aestronglyMeasurable
        (M := 1) (ε := (n : ℝ) * (4 : ℝ)⁻¹ ^ (49 * n) * Real.exp 1)
        (by positivity) (fun y ↦ sub_nonneg.mpr ((hZ_mm n).2 y).2)
        (fun y ↦ by simp only [Pi.sub_apply]; linarith [((hZ_mm n).2 y).1]) hgood
      simp only [Pi.sub_apply] at hint; linarith
    refine (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpost_0 :
        Tendsto (fun n ↦ 1 - ∫ y, 1 - Z n y ∂(μ n)) atTop (nhds 1)).congr fun n ↦ ?_
    have _ : ∀ i : Fin n, IsProbabilityMeasure (G n (z n i)) := fun i ↦ hProbG n (z n i)
    rw [integral_sub (integrable_const 1) (integrable_of_mem_Icc (μ n) (hZ_mm n).1 (hZ_mm n).2),
      integral_const, smul_eq_mul, probReal_univ, one_mul]; ring
  have ⟨hne0, hnot_cons⟩ := not_tendsto_zero_and_not_isClusteringConsistent_of_tendsto_one
    μ Z (fun n ↦ (hZ_mm n).1) (fun n ↦ (hZ_mm n).2) htend1
  refine ⟨satisfiesAssump3_real, oraclePartition_mod_two_sameCluster, hProbG, fun n ↦ fin_two_cases
      (by rw [hG_eq0]; dsimp only [μ_cl]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact isFrechetBarycenter_threeDirac_unique (hp_bnd n).1.le (by linarith [(hp_bnd n).2]))
      (by dsimp only [G, μ_cl]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
          exact isFrechetBarycenter_dirac_unique (Real.exp n)),
    Eventually.of_forall (fun n ↦ by dsimp only [D_min]; exact Real.exp_pos n),
    fun n k ℓ hne ↦ by fin_cases k <;> fin_cases ℓ <;>
      first | exact absurd rfl hne | simp [μ_cl, D_min, Real.dist_eq, abs_of_pos (Real.exp_pos n)],
    satisfiesAssump1_const_one, satisfiesAssump2_oraclePartition_mod_two,
    asympLe_oracle_mod_two fun n ↦ by rw [hρ_eq n], by norm_num, by norm_num, ?_,
    fun n ↦ fin_two_cases (fun {R} hR ↦ by
        rw [hG_eq0]; dsimp only [μ_cl, C]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, neg_one_mul]
        exact threeDiracMeasure_tail (hp_bnd n).1.le (by linarith [hR_pos n]) hR rfl
          (by linarith [(hν_bnd n).1]))
      (fun {R} hR ↦ by
        have hS : MeasurableSet {x : ℝ | R < dist x (Real.exp n)} :=
          measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
        dsimp only [G, μ_cl]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), Measure.real,
          Measure.dirac_apply' _ hS, Set.indicator_of_notMem (by simp [not_lt.mpr hR]),
          ENNReal.toReal_zero]; exact (Real.exp_pos _).le),
    hv_o, hvi_o, htend1, hne0, hnot_cons⟩
  have hinv0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (Real.log (Real.log (n : ℝ)))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  exact ((by simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hinv0 :
    Tendsto (fun n : ℕ ↦ 2 - 1 / Real.sqrt (Real.log (Real.log (n : ℝ))))
      atTop (nhds 2)).congr' (eventually_ge_atTop 100 |>.mono fun n hn ↦ by
    dsimp only [ν_seq]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn)])).liminf_eq.symm.le

/-- Universal-quantifier negation form (expectation) of Erratum 3b: even with repaired
`ρ n = ζ n / (δ n * lam n)`, using `ν := liminf ν_n` in condition `(v)` fails when `ν_n ↑ ν`
slowly from below. -/
theorem thm_General_Mixture_Consistency_liminf_gap_not_forall :
    ¬ (∀ (𝒴 E H M : Type) [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
      [SecondCountableTopology 𝒴] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M]
      [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsRiemannianManifold I M] (ι : 𝒴 → M), SatisfiesAssump3 I ι →
      ∀ (K : ℕ → ℕ) (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
        (z : ∀ n, Fin n → Fin (K n)),
      (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) →
      ∀ (G : ∀ n, Fin (K n) → Measure 𝒴) [∀ n k, IsProbabilityMeasure (G n k)]
        (μ_cl : ∀ n, Fin (K n) → 𝒴) (D_min : ℕ → ℝ),
      (∀ n k, TauCeti.IsFrechetBarycenter 2 (G n k) (μ_cl n k) ∧
        ∀ w : 𝒴, TauCeti.IsFrechetBarycenter 2 (G n k) w → w = μ_cl n k) →
      (∀ᶠ n in Filter.atTop, 0 < D_min n) →
      (∀ n k ℓ, k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ)) →
      ∀ (r : ℕ → 𝒴 → ℝ) (δ lam ζ σ : ℕ → ℝ), SatisfiesAssump1 r δ →
      (∀ n, Measurable (r n)) → SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) →
      (∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n) →
      (∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n)
        (fun n ↦ ζ n / (δ n * lam n))) →
      ∀ (C ν : ℝ) (ν_seq : ℕ → ℝ), 0 < C → 0 < ν → ν ≤ Filter.liminf ν_seq Filter.atTop →
      (∀ n k {R : ℝ}, 0 ≤ R →
        (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n))) →
      LittleO (fun n ↦ (Real.log n) ^ (2 / ν))
        (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n))) →
      LittleO (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))
        (fun n ↦ (D_min n) ^ 2) →
      Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
          (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
        (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦ G n (z n i))) Filter.atTop (nhds 0)) := by
  intro hlit
  obtain ⟨hA3, hz, hProb, hF, hDp, hDb, hA1, hA2, hiii, hC, hν, hνl, hiv, hv, hvi, _, hne0, _⟩ :=
    thm_General_Mixture_Consistency_liminf_gap_disproof
  exact hne0 (@hlit ℝ ℝ ℝ ℝ _ _ _ _ _ _ _ 𝓘(ℝ, ℝ) _ _ _ _ id hA3 (fun _ ↦ 2)
    (fun n ↦ oraclePartition (fun i ↦ i % 2) n) (fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
    hz _ hProb (fun n k ↦ if k = 0 then 0 else Real.exp n) (fun n ↦ Real.exp n) hF hDp hDb
    (fun _ _ ↦ 1) (fun _ ↦ 1) liminfGapLam liminfGapZeta liminfGapSigma hA1
    (fun _ ↦ measurable_const) hA2 liminfGap_params_pos hiii 1 2 liminfGapNuSeq
    hC hν hνl hiv hv hvi)

/-- Universal-quantifier negation form (`IsClusteringConsistent`) of Erratum 3b. -/
theorem thm_General_Mixture_Consistency_liminf_gap_not_consistent :
    ¬ (∀ (𝒴 E H M : Type) [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
      [SecondCountableTopology 𝒴] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M]
      [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsRiemannianManifold I M] (ι : 𝒴 → M), SatisfiesAssump3 I ι →
      ∀ (K : ℕ → ℕ) (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
        (z : ∀ n, Fin n → Fin (K n)),
      (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) →
      ∀ (G : ∀ n, Fin (K n) → Measure 𝒴) [∀ n k, IsProbabilityMeasure (G n k)]
        (μ_cl : ∀ n, Fin (K n) → 𝒴) (D_min : ℕ → ℝ),
      (∀ n k, TauCeti.IsFrechetBarycenter 2 (G n k) (μ_cl n k) ∧
        ∀ w : 𝒴, TauCeti.IsFrechetBarycenter 2 (G n k) w → w = μ_cl n k) →
      (∀ᶠ n in Filter.atTop, 0 < D_min n) →
      (∀ n k ℓ, k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ)) →
      ∀ (r : ℕ → 𝒴 → ℝ) (δ lam ζ σ : ℕ → ℝ), SatisfiesAssump1 r δ →
      (∀ n, Measurable (r n)) → SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) →
      (∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n) →
      (∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n)
        (fun n ↦ ζ n / (δ n * lam n))) →
      ∀ (C ν : ℝ) (ν_seq : ℕ → ℝ), 0 < C → 0 < ν → ν ≤ Filter.liminf ν_seq Filter.atTop →
      (∀ n k {R : ℝ}, 0 ≤ R →
        (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n))) →
      LittleO (fun n ↦ (Real.log n) ^ (2 / ν))
        (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n))) →
      LittleO (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))
        (fun n ↦ (D_min n) ^ 2) →
      IsClusteringConsistent (fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i))
        (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
          (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
            (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
          (lam n) (P₀ n))) := by
  intro hlit
  obtain ⟨hA3, hz, hProb, hF, hDp, hDb, hA1, hA2, hiii, hC, hν, hνl, hiv, hv, hvi, _, _, hnc⟩ :=
    thm_General_Mixture_Consistency_liminf_gap_disproof
  exact hnc (@hlit ℝ ℝ ℝ ℝ _ _ _ _ _ _ _ 𝓘(ℝ, ℝ) _ _ _ _ id hA3 (fun _ ↦ 2)
    (fun n ↦ oraclePartition (fun i ↦ i % 2) n) (fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
    hz _ hProb (fun n k ↦ if k = 0 then 0 else Real.exp n) (fun n ↦ Real.exp n) hF hDp hDb
    (fun _ _ ↦ 1) (fun _ ↦ 1) liminfGapLam liminfGapZeta liminfGapSigma hA1
    (fun _ ↦ measurable_const) hA2 liminfGap_params_pos hiii 1 2 liminfGapNuSeq
    hC hν hνl hiv hv hvi)

end Erratum3b

end Papers.arxiv_2409_19129
