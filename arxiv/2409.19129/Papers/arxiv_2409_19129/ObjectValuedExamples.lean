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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_19129.Consistency
import Papers.arxiv_2409_19129.ConsistencyExp
import Papers.arxiv_2409_19129.PairwiseTails
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Object-Valued Consistency and Riemannian Examples (`arXiv:2409.19129`, Section 4.1)

Formalizes Assumption 3 (`assmp:mani`, `L704–707`), the repaired Theorem 4.4
(`thm:General_Mixture_Consistency`, `L712–727`, `L1815–1883`) and its Remark 9 / subcritical /
parameter-existence (`L729–733`) corollaries, and a concrete two-cluster Gaussian joint non-vacuity
witness on `ℝ` (`IsRiemannianManifold 𝓘(ℝ, ℝ) ℝ`) from Yu Zheng, Leo L. Duan, and Arkaprava Roy,
*"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning
Forest"* (`arXiv:2409.19129`, `CC0 1.0`). All results are proved under standard Lean axioms.

See `ObjectValuedErrata.lean` for the companion counterexamples refuting the literal threshold
`ρ_lit` (`L716`) and the literal `liminf ν_n` exponent (`L721–722`).

## Main declarations

* `SatisfiesAssump3`, `satisfiesAssump3_def`, `satisfiesAssump3_iff`, `satisfiesAssump3_real`,
  `measurable_riemannianGeoDist_of_assump3`: Assumption 3 (`assmp:mani`).
* `clustering_consistency_objectValued_repaired`, `isClusteringConsistent_objectValued_repaired`:
  repaired Theorem 4.4 under `ρ n = ζ n / (δ n * lam n)` and condition `(v')`.
* `clustering_consistency_objectValued_of_eventually_ge`,
  `isClusteringConsistent_objectValued_of_eventually_ge`: Remark 9 specialization (`ν ≤ ν_n`).
* `clustering_consistency_objectValued_of_subcritical`,
  `isClusteringConsistent_objectValued_of_subcritical`: subcritical corollary for arbitrary
  `0 < ν ≤ liminf ν_n`.
* `exists_params_clustering_consistency_objectValued`: parameter-existence corollary (`L729`).
* `objectValued_consistency_witness`: concrete two-cluster joint non-vacuity witness.
-/

public section

open Bundle Filter Manifold MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Finset NNReal ENNReal Topology

namespace Papers.arxiv_2409_19129

/-! ### 1. Assumption 3 (`assmp:mani`) and Shared Helpers -/

section Assumption3

/-- Assumption 3 (`assmp:mani`): bi-Lipschitz embedding `ι : 𝒴 → M` into a Riemannian manifold
`(M, g)` with geodesic distance `(Manifold.riemannianEDist I (ι x) (ι y)).toReal`. -/
def SatisfiesAssump3 {𝒴 E H M : Type*} [PseudoMetricSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (ι : 𝒴 → M) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ x y : 𝒴,
    c * dist x y ≤ (Manifold.riemannianEDist I (ι x) (ι y)).toReal ∧
      (Manifold.riemannianEDist I (ι x) (ι y)).toReal ≤ C * dist x y

/-- Definitional expansion of `SatisfiesAssump3`. -/
theorem satisfiesAssump3_def {𝒴 E H M : Type*} [PseudoMetricSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (ι : 𝒴 → M) :
    SatisfiesAssump3 I ι =
      (∃ c > 0, ∃ C > 0, ∀ x y : 𝒴,
        c * dist x y ≤ (Manifold.riemannianEDist I (ι x) (ι y)).toReal ∧
          (Manifold.riemannianEDist I (ι x) (ι y)).toReal ≤ C * dist x y) := by rfl

/-- Characterization of `SatisfiesAssump3`. -/
@[simp, grind =]
theorem satisfiesAssump3_iff {𝒴 E H M : Type*} [PseudoMetricSpace 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (ι : 𝒴 → M) :
    SatisfiesAssump3 I ι ↔
      ∃ c > 0, ∃ C > 0, ∀ x y : 𝒴,
        c * dist x y ≤ (Manifold.riemannianEDist I (ι x) (ι y)).toReal ∧
          (Manifold.riemannianEDist I (ι x) (ι y)).toReal ≤ C * dist x y := Iff.rfl

/-- `ℝ` with the identity embedding satisfies `SatisfiesAssump3`. -/
theorem satisfiesAssump3_real : SatisfiesAssump3 𝓘(ℝ, ℝ) (id : ℝ → ℝ) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun x y ↦ by
    simp [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist 𝓘(ℝ, ℝ) x y]⟩

/-- Under `SatisfiesAssump3`, the pulled-back Riemannian geodesic distance is jointly measurable. -/
theorem measurable_riemannianGeoDist_of_assump3 {𝒴 E H M : Type*} [PseudoMetricSpace 𝒴]
    [MeasurableSpace 𝒴] [BorelSpace 𝒴] [SecondCountableTopology 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {ι : 𝒴 → M} (hAssump3 : SatisfiesAssump3 I ι) :
    Measurable (Function.uncurry fun x y : 𝒴 ↦
      (Manifold.riemannianEDist I (ι x) (ι y)).toReal) := by
  obtain ⟨_, _, C_M, hCM, hbilip⟩ := (satisfiesAssump3_iff I ι).mp hAssump3
  have hLip : LipschitzWith ⟨C_M, hCM.le⟩ ι := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]; exact (hbilip x y).2
  have heq : (Function.uncurry fun x y : 𝒴 ↦ (Manifold.riemannianEDist I (ι x) (ι y)).toReal) =
      fun p : 𝒴 × 𝒴 ↦ dist (ι p.1) (ι p.2) := by
    ext ⟨x, y⟩; exact (TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I _ _).symm
  rw [heq]; exact (continuous_dist.comp ((hLip.continuous.comp continuous_fst).prodMk
    (hLip.continuous.comp continuous_snd))).measurable

end Assumption3

section SharedHelpers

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

private lemma two_le_card_parts_of_not_sameCluster {n : ℕ}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {s t : Fin n}
    (h : ¬ sameClusterPartition P₀ s t) : 2 ≤ P₀.parts.card := by
  have hpos : 1 ≤ P₀.parts.card :=
    Finset.card_pos.mpr ⟨P₀.part s, P₀.part_mem.mpr (Finset.mem_univ s)⟩
  by_contra hlt; obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (by omega : P₀.parts.card = 1)
  exact h (sameClusterPartition_iff.mpr ((Finset.mem_singleton.mp
    (hB ▸ P₀.part_mem.mpr (Finset.mem_univ s))).trans
    (Finset.mem_singleton.mp (hB ▸ P₀.part_mem.mpr (Finset.mem_univ t))).symm))

private lemma isClusteringConsistent_gaussianBSF_of_tendsto {𝒴 : ℕ → Type*}
    [∀ n, MeasurableSpace (𝒴 n)] {μ : ∀ n, Measure (Fin n → 𝒴 n)}
    [∀ n, IsProbabilityMeasure (μ n)] {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {r : ∀ n, 𝒴 n → ℝ} {d : ∀ n, 𝒴 n → 𝒴 n → ℝ} {δ lam ζ σ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ) (hr_meas : ∀ n, Measurable (r n))
    (hd_symm : ∀ n x y, d n x y = d n y x) (hd_meas : ∀ n, Measurable (Function.uncurry (d n)))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
    (htend : Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      atTop (nhds 0)) :
    IsClusteringConsistent μ (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n)) := by
  obtain ⟨C₁, hC₁, _, _, hr_ev⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  refine isClusteringConsistent_of_expectation_tendsto_zero μ _
    (fun n ↦ bsf_comp_measurable (hr_meas n)
      (measurable_uncurry_gaussianBSFKernel (ζ n) (σ n) (hd_meas n)) (lam n) (P₀ n)) ?_ htend
  filter_upwards [eventually_ge_atTop 1, hpos, hr_ev] with n hn ⟨hδ, hlam, hζ, _⟩ hr y
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1)
    (fun x₁ x₂ ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) x₁ x₂)
    (fun x₁ x₂ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) x₁ x₂).le) (P₀ n) y

end SharedHelpers

/-! ### 2. Repaired Theorem 4.4 (`thm:General_Mixture_Consistency`) and Corollaries -/

section RepairedTheorem44

private lemma eventually_le_of_lt_liminf {ν_seq : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hba : b < a)
    (hlim : a ≤ Filter.liminf ν_seq Filter.atTop) : ∀ᶠ n in Filter.atTop, b ≤ ν_seq n := by
  let S : Set ℝ := {x : ℝ | ∀ᶠ n in Filter.atTop, x ≤ ν_seq n}
  rw [Filter.liminf_eq] at hlim; have hs_pos : 0 < sSup S := ha.trans_le hlim
  have hs_ne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hs_pos; linarith
  have hs_bdd : BddAbove S := by
    by_contra h; rw [Real.sSup_of_not_bddAbove h] at hs_pos; linarith
  obtain ⟨_, hxS, hbx⟩ := exists_lt_of_lt_csSup hs_ne (hba.trans_le hlim)
  exact hxS.mono fun _ hn ↦ hbx.le.trans hn

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log n := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (by exact_mod_cast hn))

private lemma littleO_rpow_of_eventually_ge {ν₀ : ℝ} {ν_seq : ℕ → ℝ} {b : ℕ → ℝ}
    (hν₀ : 0 < ν₀) (hν_ge : ∀ᶠ n in Filter.atTop, ν₀ ≤ ν_seq n)
    (hb : LittleO (fun n ↦ (Real.log n) ^ (2 / ν₀)) b) :
    LittleO (fun n ↦ (Real.log n) ^ (2 / ν_seq n)) b := by
  refine hb.of_eventually_abs_le ?_
  filter_upwards [eventually_ge_atTop 3, hν_ge] with n hn hle
  have h1 := one_le_log_of_three_le hn
  simp only [abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log n) _)]
  exact Real.rpow_le_rpow_of_exponent_le h1
    (by rw [div_le_div_iff₀ (hν₀.trans_le hle) hν₀]; nlinarith)

private lemma two_mul_exp_neg_rpow_le_two_div_cube {C ν₀ ν_n R : ℝ} {n : ℕ}
    (hn : 3 ≤ n) (hC : 0 < C) (hν₀ : 0 < ν₀) (hν_n : ν₀ ≤ ν_n) (hR : 0 ≤ R)
    (hsq : (max 1 (3 / C)) ^ (2 / ν₀) * (Real.log n) ^ (2 / ν_n) ≤ R ^ 2) :
    2 * Real.exp (-C * R ^ ν_n) ≤ 2 / (n : ℝ) ^ 3 := by
  let Q : ℝ := max 1 (3 / C); have hQ1 : 1 ≤ Q := le_max_left _ _
  have hν_n_pos : 0 < ν_n := hν₀.trans_le hν_n; have h1 := one_le_log_of_three_le hn
  have hQ_rpow : Q ^ (2 / ν_n) ≤ Q ^ (2 / ν₀) := Real.rpow_le_rpow_of_exponent_le hQ1
    (by rw [div_le_div_iff₀ hν_n_pos hν₀]; nlinarith)
  let u := (Q * Real.log n) ^ (1 / ν_n)
  have hu_sq : u ^ 2 ≤ R ^ 2 := by
    have heq : u ^ 2 = Q ^ (2 / ν_n) * (Real.log n) ^ (2 / ν_n) := by
      dsimp only [u]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        one_div_mul_eq_div, Real.mul_rpow (by linarith) (by positivity)]
    exact heq.le.trans ((mul_le_mul_of_nonneg_right hQ_rpow (by positivity)).trans hsq)
  have hu_le : u ≤ R := by by_contra h; push Not at h; nlinarith
  have hrpow_le : Q * Real.log n ≤ R ^ ν_n :=
    (by dsimp only [u]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν_n_pos.ne',
      Real.rpow_one] : Q * Real.log n = u ^ ν_n).le.trans
      (Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hu_le hν_n_pos.le)
  have h3_le : 3 * Real.log n ≤ C * R ^ ν_n :=
    ((mul_le_mul_of_nonneg_right (by rw [← div_le_iff₀' hC]; exact le_max_right _ _ : 3 ≤ C * Q)
      (by positivity)).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hrpow_le hC.le)
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith : -C * R ^ ν_n ≤ -3 * Real.log n)) zero_le_two).trans_eq
    (by rw [show -3 * Real.log n = -(((3 : ℕ) : ℝ) * Real.log n) by norm_num, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < n)), div_eq_mul_inv])

private lemma littleO_two_div_cube_inv_sq :
    LittleO (fun n : ℕ ↦ 2 / (n : ℝ) ^ 3) (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
  littleO_iff.mpr ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ by dsimp only; field_simp [(Nat.cast_pos.mpr hn).ne']))

private lemma clustering_consistency_objectValued_aux {𝒴 E H M : Type*} [PseudoMetricSpace 𝒴]
    [MeasurableSpace 𝒴] [BorelSpace 𝒴] [SecondCountableTopology 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {ι : 𝒴 → M} (hAssump3 : SatisfiesAssump3 I ι) {K : ℕ → ℕ}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))} {z : ∀ n, Fin n → Fin (K n)}
    (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
    {G : ∀ n, Fin (K n) → Measure 𝒴} [hProb : ∀ n k, IsProbabilityMeasure (G n k)]
    {μ_cl : ∀ n, Fin (K n) → 𝒴} {D_min : ℕ → ℝ}
    (hD_pos : ∀ᶠ n in Filter.atTop, 2 ≤ (P₀ n).parts.card → 0 < D_min n)
    (hD_bound : ∀ n (k ℓ : Fin (K n)), k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ))
    {r : ℕ → 𝒴 → ℝ} {δ lam ζ σ : ℕ → ℝ} (hAssump1 : SatisfiesAssump1 r δ)
    (hr_meas : ∀ n, Measurable (r n)) (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
    (hiii : ∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n)
      (fun n ↦ ζ n / (δ n * lam n)))
    {C ν₀ : ℝ} {ν_seq : ℕ → ℝ} (hC : 0 < C) (hν₀ : 0 < ν₀)
    (hν_ev : ∀ᶠ n in Filter.atTop, ν₀ ≤ ν_seq n)
    (hiv : ∀ n (k : Fin (K n)) {R : ℝ}, 0 ≤ R →
      (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n)))
    (hv' : LittleO (fun n ↦ (Real.log n) ^ (2 / ν_seq n))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n))))
    (hvi : LittleO (fun n ↦ if 2 ≤ (P₀ n).parts.card then
      (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)) else 0) (fun n ↦ (D_min n) ^ 2)) :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
        (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
      (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦ G n (z n i))) Filter.atTop (nhds 0) := by
  let d_g : 𝒴 → 𝒴 → ℝ := fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal
  let ρ : ℕ → ℝ := fun n ↦ ζ n / (δ n * lam n)
  let a' : ℕ → ℝ := fun n ↦ 24 * (σ n) ^ 2 * Real.log (ρ n)
  let μ : ∀ n, Measure (Fin n → 𝒴) := fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i)
  obtain ⟨c_M, hcM, C_M, _, hbilip⟩ := (satisfiesAssump3_iff I ι).mp hAssump3
  have ⟨ι₀, hι₀, Cρ, hCρ, hρ_ev⟩ := hiii
  have hprod_pos : ∀ᶠ n in atTop, 0 < (σ n) ^ 2 * Real.log (ρ n) := by
    have hev := eventually_mul_pow_geom_lt 0 (c := 2 * Cρ) (q := (2 + ι₀)⁻¹) (M := 1)
      (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) zero_lt_one
    filter_upwards [eventually_ge_atTop 1, hpos, hρ_ev, hev] with n hn ⟨_, _, _, hσ⟩ hρn hlt
    have hK₁ : 1 ≤ (P₀ n).parts.card :=
      Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
    have h2pow : (2 + ι₀) ^ n ≤ Cρ * ρ n := (pow_le_pow_left₀ (by positivity)
      (by have : (1 : ℝ) ≤ (P₀ n).parts.card := Nat.one_le_cast.mpr hK₁; linarith) n).trans hρn
    simp only [pow_zero, one_mul, inv_pow] at hlt
    rw [← div_eq_mul_inv, div_lt_one (pow_pos (by linarith) n)] at hlt
    exact mul_pos (sq_pos_of_pos hσ) ((Real.log_pos one_lt_two).trans_le
      (Real.log_le_log (by norm_num) (by nlinarith [hlt.le.trans h2pow])))
  have hlogρ_nn : ∀ᶠ n in atTop, 0 ≤ Real.log (ρ n) :=
    (hpos.and hprod_pos).mono fun n ⟨⟨_, _, _, hσ⟩, hp⟩ ↦
      (mul_pos_iff_of_pos_left (sq_pos_of_pos hσ)).mp hp |>.le
  let Q : ℝ := max 1 (3 / C); have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hv_ev : ∀ {κ : ℝ}, 0 < κ → ∀ᶠ n : ℕ in atTop,
      Q ^ (2 / ν₀) * (Real.log n) ^ (2 / ν_seq n) ≤ κ * ((σ n) ^ 2 * Real.log (ρ n)) :=
    fun hκ ↦ (hv'.eventually_le hprod_pos (div_pos hκ (Real.rpow_pos_of_pos hQ_pos _))).mono
      fun n hn ↦ (mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hQ_pos _).le).trans_eq
        (by dsimp only [ρ]; field_simp [(Real.rpow_pos_of_pos hQ_pos _).ne'])
  have htail_ev : ∀ n (k : Fin n) {R : ℝ}, 0 ≤ R →
      (μ n).real {y | R < dist (y k) (μ_cl n (z n k))} ≤ Real.exp (-C * R ^ ν_seq n) :=
    fun n k {R} hR ↦ by
      rw [measureReal_dist_gt_eq_of_hasLaw (hasLaw_eval_measurePi _ k)]; exact hiv _ _ hR
  have hpBetween : ∃ pBetween : ℕ → ℝ, (∀ n, 0 ≤ pBetween n) ∧
      LittleO pBetween (fun n ↦ 1 / (n : ℝ) ^ 2) ∧ ∀ᶠ n in atTop, ∀ s t : Fin n,
      ¬ sameClusterPartition (P₀ n) s t →
      (μ n).real {y | d_g (y s) (y t) ^ 2 < a' n} ≤ pBetween n := by
    refine ⟨fun n ↦ 2 / (n : ℝ) ^ 3, fun _ ↦ by positivity, littleO_two_div_cube_inv_sq, ?_⟩
    have hvi_ev := (littleO_iff.mp hvi).eventually
      (gt_mem_nhds (lt_min (by positivity : 0 < c_M ^ 2 / 96) (by positivity : (0 : ℝ) < 1 / 16)))
    filter_upwards [eventually_ge_atTop 3, hpos, hlogρ_nn, hν_ev, hD_pos, hvi_ev,
      hv_ev zero_lt_one] with n hn _ hlogρ hνn hDn_imp hlt_εB hsq_B s t hnot
    have hK2 := two_le_card_parts_of_not_sameCluster hnot; have hDn := hDn_imp hK2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hK2 h] at hlt_εB
    have hsig_le := ((div_lt_iff₀ (sq_pos_of_pos hDn)).mp hlt_εB).le
    have h1 := hsig_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    have h2 := hsig_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have ha_sqrt : Real.sqrt (a' n / c_M ^ 2) ≤ D_min n / 2 :=
      (Real.sqrt_le_sqrt ((div_le_iff₀ (sq_pos_of_pos hcM)).mpr (by dsimp [a']; linarith))).trans_eq
        (Real.sqrt_sq (by linarith))
    have hsub := riemannian_setOf_dist_comp_sq_lt_subset (Ω := Fin n → 𝒴) I hcM
      (fun x₁ x₂ ↦ (hbilip x₁ x₂).1) (fun y ↦ y s) (fun y ↦ y t) (a := a' n)
    have htail := metric_betweenCluster_dist_sq_tail_le_quarter (P := μ n) (X₁ := fun y ↦ y s)
      (X₂ := fun y ↦ y t) (a := a' n / c_M ^ 2) (C := C) (ν := ν_seq n)
      (hD_bound n (z n s) (z n t) (fun h ↦ hnot ((hz n s t).mpr h))) ha_sqrt
      (htail_ev n s (by positivity)) (htail_ev n t (by positivity))
    exact (measureReal_mono hsub).trans (htail.trans
      (two_mul_exp_neg_rpow_le_two_div_cube hn hC hν₀ hνn (by positivity) (by linarith)))
  have hpWithin : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 → ∃ pWithin : ℕ → ℝ, (∀ n, 0 ≤ pWithin n) ∧
      LittleO pWithin (fun n ↦ 1 / (n : ℝ) ^ 2) ∧ ∀ᶠ n in atTop, ∀ s t : Fin n,
      sameClusterPartition (P₀ n) s t → s ≠ t →
      (μ n).real {y | 2 * η * (σ n) ^ 2 * Real.log (ρ n) < d_g (y s) (y t) ^ 2} ≤ pWithin n := by
    intro η hη _
    refine ⟨fun n ↦ 2 / (n : ℝ) ^ 3, fun _ ↦ by positivity, littleO_two_div_cube_inv_sq, ?_⟩
    filter_upwards [eventually_ge_atTop 3, hpos, hlogρ_nn, hν_ev,
      hv_ev (by positivity : 0 < η / (2 * C_M ^ 2))] with n hn _ hlogρ hνn hsq_W s t hsc _
    have hb_nn : 0 ≤ 2 * η * (σ n) ^ 2 * Real.log (ρ n) / C_M ^ 2 := by positivity
    have hR_sq : (Real.sqrt (2 * η * (σ n) ^ 2 * Real.log (ρ n) / C_M ^ 2) / 2) ^ 2 =
        (η / (2 * C_M ^ 2)) * ((σ n) ^ 2 * Real.log (ρ n)) := by
      rw [div_pow, Real.sq_sqrt hb_nn]; ring
    have hsub := riemannian_setOf_lt_dist_comp_sq_subset (Ω := Fin n → 𝒴) I ‹_›
      (fun x₁ x₂ ↦ (hbilip x₁ x₂).2) (fun y ↦ y s) (fun y ↦ y t)
      (b := 2 * η * (σ n) ^ 2 * Real.log (ρ n))
    have htail := metric_withinCluster_dist_sq_tail_le (P := μ n) (X₁ := fun y ↦ y s)
      (X₂ := fun y ↦ y t) (μ := μ_cl n (z n s)) (C := C) (ν := ν_seq n) hb_nn
      (htail_ev n s (by positivity))
      (by rw [(hz n s t).mp hsc]; exact htail_ev n t (by positivity))
    exact (measureReal_mono hsub).trans (htail.trans (two_mul_exp_neg_rpow_le_two_div_cube hn hC
      hν₀ hνn (by positivity) (hsq_W.trans_eq hR_sq.symm)))
  exact clustering_consistency_gaussianBSF_exp μ P₀ r (fun _ ↦ d_g) δ lam ζ σ hAssump1 hAssump2
    hpos (fun _ x₁ x₂ ↦ by
      simp_rw [d_g, ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]
      rw [dist_comm])
    hr_meas (fun _ ↦ measurable_riemannianGeoDist_of_assump3 I hAssump3) hiii a'
    (hpos.mono fun n ⟨_, _, _, hσ⟩ _ ↦ by dsimp [a']; field_simp [hσ.ne']; linarith)
    hpBetween hpWithin

section RepairedTheorem44Public

variable {𝒴 E H M : Type*} [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
  [SecondCountableTopology 𝒴] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {ι : 𝒴 → M} (hAssump3 : SatisfiesAssump3 I ι) {K : ℕ → ℕ}
  {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))} {z : ∀ n, Fin n → Fin (K n)}
  (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
  {G : ∀ n, Fin (K n) → Measure 𝒴} [hProb : ∀ n k, IsProbabilityMeasure (G n k)]
  {μ_cl : ∀ n, Fin (K n) → 𝒴} {D_min : ℕ → ℝ}
  (hD_pos : ∀ᶠ n in Filter.atTop, 2 ≤ (P₀ n).parts.card → 0 < D_min n)
  (hD_bound : ∀ n (k ℓ : Fin (K n)), k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ))
  {r : ℕ → 𝒴 → ℝ} {δ lam ζ σ : ℕ → ℝ} (hAssump1 : SatisfiesAssump1 r δ)
  (hr_meas : ∀ n, Measurable (r n)) (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
  (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
  (hiii : ∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n)
    (fun n ↦ ζ n / (δ n * lam n))) {C ν : ℝ} {ν_seq : ℕ → ℝ} (hC : 0 < C) (hν : 0 < ν)
  (hiv : ∀ n (k : Fin (K n)) {R : ℝ}, 0 ≤ R →
    (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n)))
  (hvi : LittleO (fun n ↦ if 2 ≤ (P₀ n).parts.card then
    (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)) else 0) (fun n ↦ (D_min n) ^ 2))
include hAssump3 hz hProb hD_pos hD_bound hAssump1 hr_meas hAssump2 hpos hiii hC hν hiv hvi

/-- **Repaired Theorem 4.4** (`thm:General_Mixture_Consistency`, expectation form): object-valued
Gaussian-BSF clustering consistency under `ρ n := ζ n / (δ n * lam n)` and condition `(v')`
`(log n) ^ (2 / ν_n) = o(σ_n ^ 2 log ρ_n)` with `0 < ν ≤ liminf ν_n`. -/
theorem clustering_consistency_objectValued_repaired
    (hν_lim : ν ≤ Filter.liminf ν_seq Filter.atTop)
    (hv' : LittleO (fun n ↦ (Real.log n) ^ (2 / ν_seq n))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))) :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
        (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
      (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦ G n (z n i))) Filter.atTop (nhds 0) :=
  clustering_consistency_objectValued_aux I hAssump3 hz hD_pos hD_bound hAssump1 hr_meas hAssump2
    hpos hiii hC (half_pos hν) (eventually_le_of_lt_liminf hν (half_lt_self hν) hν_lim) hiv hv' hvi

/-- In-probability (`IsClusteringConsistent`) form of
`clustering_consistency_objectValued_repaired`. -/
theorem isClusteringConsistent_objectValued_repaired
    (hν_lim : ν ≤ Filter.liminf ν_seq Filter.atTop)
    (hv' : LittleO (fun n ↦ (Real.log n) ^ (2 / ν_seq n))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))) :
    IsClusteringConsistent (fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i))
      (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
          (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
        (lam n) (P₀ n)) :=
  isClusteringConsistent_gaussianBSF_of_tendsto hAssump1 hr_meas (fun _ _ _ ↦ by
      simp_rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]; rw [dist_comm])
    (fun _ ↦ measurable_riemannianGeoDist_of_assump3 I hAssump3) hpos
    (clustering_consistency_objectValued_repaired I hAssump3 hz hD_pos hD_bound hAssump1 hr_meas
      hAssump2 hpos hiii hC hν hiv hvi hν_lim hv')

/-- Corollary of repaired Theorem 4.4 when `ν ≤ ν_seq n` eventually (including constant
`ν_seq ≡ ν` in Remark 9): the literal condition `(v)` with exponent `2 / ν` suffices. -/
theorem clustering_consistency_objectValued_of_eventually_ge
    (hν_ge : ∀ᶠ n in Filter.atTop, ν ≤ ν_seq n)
    (hv : LittleO (fun n ↦ (Real.log n) ^ (2 / ν))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))) :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
        (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
      (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦ G n (z n i))) Filter.atTop (nhds 0) :=
  clustering_consistency_objectValued_aux I hAssump3 hz hD_pos hD_bound hAssump1 hr_meas hAssump2
    hpos hiii hC hν hν_ge hiv (littleO_rpow_of_eventually_ge hν hν_ge hv) hvi

/-- In-probability (`IsClusteringConsistent`) form of
`clustering_consistency_objectValued_of_eventually_ge`. -/
theorem isClusteringConsistent_objectValued_of_eventually_ge
    (hν_ge : ∀ᶠ n in Filter.atTop, ν ≤ ν_seq n)
    (hv : LittleO (fun n ↦ (Real.log n) ^ (2 / ν))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))) :
    IsClusteringConsistent (fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i))
      (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
          (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
        (lam n) (P₀ n)) :=
  isClusteringConsistent_gaussianBSF_of_tendsto hAssump1 hr_meas (fun _ _ _ ↦ by
      simp_rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]; rw [dist_comm])
    (fun _ ↦ measurable_riemannianGeoDist_of_assump3 I hAssump3) hpos
    (clustering_consistency_objectValued_of_eventually_ge I hAssump3 hz hD_pos hD_bound hAssump1
      hr_meas hAssump2 hpos hiii hC hν hiv hvi hν_ge hv)

/-- Subcritical corollary of repaired Theorem 4.4 for arbitrary `ν_seq` with
`0 < ν ≤ liminf ν_n`: assuming `(v)` at any `0 < ν' < ν` suffices. -/
theorem clustering_consistency_objectValued_of_subcritical
    (hν_lim : ν ≤ Filter.liminf ν_seq Filter.atTop)
    (hv_sub : ∃ ν' < ν, 0 < ν' ∧ LittleO (fun n ↦ (Real.log n) ^ (2 / ν'))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))) :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
        (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
      (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦ G n (z n i))) Filter.atTop (nhds 0) :=
  let ⟨_, hν'_lt, hν'_pos, hv'⟩ := hv_sub
  clustering_consistency_objectValued_repaired I hAssump3 hz hD_pos hD_bound hAssump1 hr_meas
    hAssump2 hpos hiii hC hν hiv hvi hν_lim
    (littleO_rpow_of_eventually_ge hν'_pos (eventually_le_of_lt_liminf hν hν'_lt hν_lim) hv')

/-- In-probability (`IsClusteringConsistent`) form of
`clustering_consistency_objectValued_of_subcritical`. -/
theorem isClusteringConsistent_objectValued_of_subcritical
    (hν_lim : ν ≤ Filter.liminf ν_seq Filter.atTop)
    (hv_sub : ∃ ν' < ν, 0 < ν' ∧ LittleO (fun n ↦ (Real.log n) ^ (2 / ν'))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)))) :
    IsClusteringConsistent (fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i))
      (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n)
          (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
        (lam n) (P₀ n)) :=
  let ⟨_, hν'_lt, hν'_pos, hv'⟩ := hv_sub
  isClusteringConsistent_objectValued_repaired I hAssump3 hz hD_pos hD_bound hAssump1 hr_meas
    hAssump2 hpos hiii hC hν hiv hvi hν_lim
    (littleO_rpow_of_eventually_ge hν'_pos (eventually_le_of_lt_liminf hν hν'_lt hν_lim) hv')

end RepairedTheorem44Public

/-- Parameter-existence corollary (`main_bj.tex` `L729`): under Assumptions 1–3, positive root
scale `δ_n`, uniform tail rate `ν ≤ ν_n`, positive kernel normalizer `ζ n s > 0`, and
`D_min n / (log n) ^ (1 / ν) → ∞`, there exist positive `(lam_n, σ_n)` achieving both expected
and in-probability object-valued clustering consistency. -/
theorem exists_params_clustering_consistency_objectValued {𝒴 E H M : Type*}
    [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴] [SecondCountableTopology 𝒴]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [PseudoMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {ι : 𝒴 → M} (hAssump3 : SatisfiesAssump3 I ι) {K : ℕ → ℕ}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))} {z : ∀ n, Fin n → Fin (K n)}
    (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
    {G : ∀ n, Fin (K n) → Measure 𝒴} [∀ n k, IsProbabilityMeasure (G n k)]
    {μ_cl : ∀ n, Fin (K n) → 𝒴} {D_min : ℕ → ℝ}
    (hD_bound : ∀ n (k ℓ : Fin (K n)), k ≠ ℓ → D_min n ≤ dist (μ_cl n k) (μ_cl n ℓ))
    {r : ℕ → 𝒴 → ℝ} {δ : ℕ → ℝ} (hAssump1 : SatisfiesAssump1 r δ)
    (hr_meas : ∀ n, Measurable (r n)) (hδ_pos : ∀ᶠ n in Filter.atTop, 0 < δ n)
    (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
    {C ν : ℝ} {ν_seq : ℕ → ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hν_ge : ∀ᶠ n in Filter.atTop, ν ≤ ν_seq n)
    (hiv : ∀ n (k : Fin (K n)) {R : ℝ}, 0 ≤ R →
      (G n k).real {x | R < dist x (μ_cl n k)} ≤ Real.exp (-C * R ^ (ν_seq n)))
    (ζ : ℕ → ℝ → ℝ) (hζ : ∀ n s, 0 < s → 0 < ζ n s)
    (hsep : Filter.Tendsto (fun n ↦ D_min n / (Real.log n) ^ (1 / ν)) atTop atTop) :
    ∃ lam σ : ℕ → ℝ, (∀ᶠ n in Filter.atTop, 0 < lam n ∧ 0 < σ n) ∧
      Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n (σ n)) (σ n)
          (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
        (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦ G n (z n i))) Filter.atTop (nhds 0) ∧
      IsClusteringConsistent (fun n ↦ Measure.pi fun i : Fin n ↦ G n (z n i))
        (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
          (fun s t ↦ gaussianBSFKernel (ζ n (σ n)) (σ n)
            (fun x₁ x₂ ↦ (Manifold.riemannianEDist I (ι x₁) (ι x₂)).toReal) (y s) (y t))
          (lam n) (P₀ n)) := by
  let K₀ : ℕ → ℕ := fun n ↦ (P₀ n).parts.card
  let T : ℕ → ℝ := fun n ↦ D_min n / (Real.log n) ^ (1 / ν)
  let σ : ℕ → ℝ := fun n ↦
    Real.sqrt ((D_min n * (Real.log n) ^ (1 / ν)) / ((n : ℝ) * Real.log ((K₀ n : ℝ) + 2)))
  let lam : ℕ → ℝ := fun n ↦ (δ n)⁻¹ * (((K₀ n : ℝ) + 2) ^ n)⁻¹ * ζ n (σ n)
  have hlogK_pos : ∀ n, 0 < Real.log ((K₀ n : ℝ) + 2) := fun n ↦
    Real.log_pos (by have : (0 : ℝ) ≤ K₀ n := Nat.cast_nonneg _; linarith)
  have hT_pos : ∀ᶠ n in Filter.atTop, 0 < T n := hsep.eventually_gt_atTop 0
  have hD_pos : ∀ᶠ n in Filter.atTop, 0 < D_min n := by
    filter_upwards [eventually_ge_atTop 3, hT_pos] with n hn3 hTn
    have hlog : 0 < (Real.log (n : ℝ)) ^ (1 / ν) :=
      Real.rpow_pos_of_pos (by linarith [one_le_log_of_three_le hn3]) (1 / ν)
    exact (div_pos_iff_of_pos_right hlog).mp hTn
  have hpos_all : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n (σ n) ∧ 0 < σ n := by
    filter_upwards [eventually_ge_atTop 3, hδ_pos, hD_pos] with n hn3 hδn hDn
    have hlog_pos : 0 < (Real.log (n : ℝ)) ^ (1 / ν) :=
      Real.rpow_pos_of_pos (by linarith [one_le_log_of_three_le hn3]) (1 / ν)
    have hσn : 0 < σ n := Real.sqrt_pos.mpr (div_pos (mul_pos hDn hlog_pos)
      (mul_pos (Nat.cast_pos.mpr (by omega)) (hlogK_pos n)))
    have hζn := hζ n (σ n) hσn
    exact ⟨hδn, by dsimp only [lam]; positivity, hζn, hσn⟩
  have hρ_eq : ∀ᶠ n in Filter.atTop, ζ n (σ n) / (δ n * lam n) = ((K₀ n : ℝ) + 2) ^ n := by
    filter_upwards [hpos_all] with n ⟨hδn, _, hζn, _⟩
    have hK_ne : ((K₀ n : ℝ) + 2) ^ n ≠ 0 := (pow_pos (by positivity : 0 < (K₀ n : ℝ) + 2) n).ne'
    dsimp only [lam]; field_simp [hδn.ne', hζn.ne', hK_ne]
  have hiii : ∃ ι₀ > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι₀) ^ n)
      (fun n ↦ ζ n (σ n) / (δ n * lam n)) :=
    ⟨1, zero_lt_one, 1, zero_lt_one, hρ_eq.mono fun n hn ↦ by
      dsimp only; rw [hn, one_mul]; exact le_of_eq (by dsimp only [K₀]; ring)⟩
  have hprod_eq : ∀ᶠ n in Filter.atTop,
      (σ n) ^ 2 * Real.log (ζ n (σ n) / (δ n * lam n)) = D_min n * (Real.log n) ^ (1 / ν) := by
    filter_upwards [eventually_ge_atTop 3, hD_pos, hρ_eq] with n hn3 hDn hρn
    have hlog_nn : 0 ≤ (Real.log (n : ℝ)) ^ (1 / ν) :=
      Real.rpow_nonneg (by linarith [one_le_log_of_three_le hn3]) (1 / ν)
    have hden : 0 < (n : ℝ) * Real.log ((K₀ n : ℝ) + 2) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (hlogK_pos n)
    rw [hρn, Real.log_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hDn.le hlog_nn) hden.le)]
    field_simp [hden.ne', (hlogK_pos n).ne']
  have hT_inv : Filter.Tendsto (fun n ↦ (T n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsep
  have hv : LittleO (fun n ↦ (Real.log n) ^ (2 / ν))
      (fun n ↦ (σ n) ^ 2 * Real.log (ζ n (σ n) / (δ n * lam n))) := by
    rw [littleO_iff]; refine hT_inv.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hD_pos, hprod_eq] with n hn3 hDn hpeq
    have hlogn : 0 < Real.log (n : ℝ) := by linarith [one_le_log_of_three_le hn3]
    have hrpow_pos : 0 < (Real.log n) ^ (1 / ν) := Real.rpow_pos_of_pos hlogn _
    have hsq_rpow : (Real.log n) ^ (2 / ν) = (Real.log n) ^ (1 / ν) * (Real.log n) ^ (1 / ν) := by
      rw [← Real.rpow_add hlogn, show 1 / ν + 1 / ν = 2 / ν by ring]
    rw [hpeq, hsq_rpow]; dsimp only [T]; field_simp [hDn.ne', hrpow_pos.ne']
  have hvi_base : LittleO (fun n ↦ (σ n) ^ 2 * Real.log (ζ n (σ n) / (δ n * lam n)))
      (fun n ↦ (D_min n) ^ 2) := by
    rw [littleO_iff]; refine hT_inv.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hD_pos, hprod_eq] with n hn3 hDn hpeq
    rw [hpeq]; dsimp only [T]; field_simp [hDn.ne']
  have hvi : LittleO (fun n ↦ if 2 ≤ (P₀ n).parts.card then
      (σ n) ^ 2 * Real.log (ζ n (σ n) / (δ n * lam n)) else 0) (fun n ↦ (D_min n) ^ 2) :=
    hvi_base.of_eventually_abs_le (Eventually.of_forall fun _ ↦ by
      split_ifs <;> first | exact le_rfl | (rw [abs_zero]; exact abs_nonneg _))
  exact ⟨lam, σ, hpos_all.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2.2⟩,
    clustering_consistency_objectValued_of_eventually_ge I hAssump3 hz
      (hD_pos.mono fun _ hn _ ↦ hn) hD_bound hAssump1 hr_meas hAssump2 hpos_all hiii hC hν hiv
      hvi hν_ge hv,
    isClusteringConsistent_objectValued_of_eventually_ge I hAssump3 hz
      (hD_pos.mono fun _ hn _ ↦ hn) hD_bound hAssump1 hr_meas hAssump2 hpos_all hiii hC hν hiv
      hvi hν_ge hv⟩

end RepairedTheorem44

/-! ### 3. Joint Non-Vacuity Witness -/

section Witness

/-- Concrete joint non-vacuity witness for repaired Theorem 4.4 on `M = 𝒴 = ℝ` with
`G n 0 = N(0, 1)`, `G n 1 = N(n, 1)`, `σ_n = 1`, and `lam n = (√(2π))⁻¹ * 4⁻ⁿ`. -/
theorem objectValued_consistency_witness :
    let d_g : ℝ → ℝ → ℝ := fun x y ↦ (Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y).toReal
    let lam : ℕ → ℝ := fun n ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (4 : ℝ)⁻¹ ^ n
    let P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) :=
      fun n ↦ oraclePartition (fun i ↦ i % 2) n
    let μ : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun i : Fin n ↦
      if i.1 % 2 = 0 then gaussianReal 0 1 else gaussianReal (n : ℝ) 1
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun _ ↦ (1 : ℝ))
      (fun s t ↦ gaussianBSFKernel (Real.sqrt (2 * Real.pi))⁻¹ 1 d_g (y s) (y t))
      (lam n) (P₀ n) ∂(μ n)) Filter.atTop (nhds 0) ∧
    IsClusteringConsistent μ (fun n y ↦ bsfMisclusterProb (fun _ ↦ (1 : ℝ))
      (fun s t ↦ gaussianBSFKernel (Real.sqrt (2 * Real.pi))⁻¹ 1 d_g (y s) (y t))
      (lam n) (P₀ n)) := by
  intro d_g lam P₀ μ
  let z : ∀ n, Fin n → Fin 2 := fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  let G : ∀ _n : ℕ, Fin 2 → Measure ℝ :=
    fun n k ↦ if k = 0 then gaussianReal 0 1 else gaussianReal (n : ℝ) 1
  let μ_cl : ∀ _n : ℕ, Fin 2 → ℝ := fun n k ↦ if k = 0 then 0 else (n : ℝ)
  let ζ : ℕ → ℝ := fun _ ↦ (Real.sqrt (2 * Real.pi))⁻¹
  have hρ_eq : ∀ n, ζ n / (1 * lam n) = (4 : ℝ) ^ n := fun n ↦ by
    dsimp [ζ, lam]; rw [one_mul, inv_pow]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  have hpos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < 1 ∧ 0 < lam n ∧ 0 < ζ n ∧ (0 : ℝ) < 1 :=
    Eventually.of_forall fun n ↦ ⟨zero_lt_one, by dsimp [lam]; positivity,
      by dsimp [ζ]; positivity, zero_lt_one⟩
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hv : LittleO (fun n ↦ (Real.log n) ^ (2 / (2 : ℝ)))
      (fun n ↦ (1 : ℝ) ^ 2 * Real.log (ζ n / (1 * lam n))) := by
    refine littleO_iff.mpr (squeeze_zero' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        rw [div_self two_ne_zero, Real.rpow_one, hρ_eq, Real.log_pow, one_pow, one_mul]
        exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (by positivity))
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hlog := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)).trans
          (by linarith : Real.sqrt n - 1 ≤ Real.sqrt n)
        rw [div_self two_ne_zero, Real.rpow_one, hρ_eq, Real.log_pow, one_pow, one_mul,
          show Real.log (n : ℝ) = 2 * Real.log (Real.sqrt n) by
            rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ← Real.log_pow, Real.sq_sqrt hn_pos.le]]
        dsimp only [Function.comp_def]
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog zero_le_two)
          (by positivity)).trans_eq ?_
        field_simp [hlog4.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        rw [Real.sq_sqrt hn_pos.le])
      ((tendsto_const_nhds (x := 2 / Real.log 4)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
  have hvi : LittleO (fun n ↦ if 2 ≤ (P₀ n).parts.card then
      (1 : ℝ) ^ 2 * Real.log (ζ n / (1 * lam n)) else 0) (fun n ↦ (n : ℝ) ^ 2) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log 4) / (n : ℝ) ^ 2) atTop (nhds 0) :=
      (by simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 4) :
        Tendsto (fun n : ℕ ↦ Real.log 4 * (n : ℝ)⁻¹) atTop (nhds 0)).congr'
        ((eventually_ge_atTop 1).mono fun n hn ↦ by
          dsimp only; field_simp [(Nat.cast_pos.mpr hn).ne'])
    refine (littleO_iff.mpr hlim).of_eventually_abs_le (Eventually.of_forall fun n ↦ ?_)
    rw [hρ_eq n, Real.log_pow, one_pow, one_mul]
    split_ifs <;> [exact le_rfl; exact (abs_nonneg _).trans_eq' abs_zero.symm]
  have ht := clustering_consistency_objectValued_of_eventually_ge 𝓘(ℝ, ℝ) satisfiesAssump3_real
    oraclePartition_mod_two_sameCluster (G := G) (μ_cl := μ_cl) (D_min := fun n ↦ (n : ℝ))
    ((eventually_ge_atTop 1).mono fun n hn _ ↦ Nat.cast_pos.mpr hn)
    (fun n k ℓ hne ↦ by fin_cases k <;> fin_cases ℓ <;>
      first | exact absurd rfl hne
            | simp [μ_cl, Real.dist_eq, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    satisfiesAssump1_const_one (fun _ ↦ measurable_const) satisfiesAssump2_oraclePartition_mod_two
    hpos (asympLe_oracle_mod_two fun n ↦ by rw [hρ_eq n]) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2)
    (fun n k R hR ↦ by
      rw [show -(1 / 2 : ℝ) * R ^ (2 : ℝ) = -R ^ 2 / 2 by rw [Real.rpow_two]; ring]
      fin_cases k <;> [simpa [G, μ_cl] using measureReal_gaussianReal_abs_sub_gt_le_exp 0 hR;
        simpa [G, μ_cl] using measureReal_gaussianReal_abs_sub_gt_le_exp (n : ℝ) hR])
    hvi (Eventually.of_forall fun _ ↦ le_rfl) hv
  have hμ_eq : ∀ n, (Measure.pi fun i : Fin n ↦ G n (z n i)) = μ n := fun n ↦ by
    dsimp only [μ]; congr 1; ext i; dsimp only [G, z]
    by_cases hi : i.1 % 2 = 0 <;> simp [Fin.ext_iff, hi]
  have ht' : Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun _ ↦ (1 : ℝ))
      (fun s t ↦ gaussianBSFKernel (Real.sqrt (2 * Real.pi))⁻¹ 1 d_g (y s) (y t))
      (lam n) (P₀ n) ∂(μ n)) Filter.atTop (nhds 0) :=
    ht.congr fun n ↦ by dsimp only [ζ, d_g]; rw [hμ_eq n]; rfl
  exact ⟨ht', isClusteringConsistent_gaussianBSF_of_tendsto satisfiesAssump1_const_one
    (fun _ ↦ measurable_const) (fun _ ↦ riemannian_real_symm) (fun _ ↦ riemannian_real_meas)
    hpos ht'⟩

end Witness

end Papers.arxiv_2409_19129
